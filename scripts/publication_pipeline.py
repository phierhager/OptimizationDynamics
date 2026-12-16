"""Authenticate publication approvals and reconcile archival records into a public catalogue."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import time
import urllib.error
from collections.abc import Callable
from pathlib import Path
from typing import TypeVar, cast

from bibtex import parse
from public_snapshot import read_file
from result_publication import build_catalogue, prepare_release
from result_registry import (
    ROOT,
    Json,
    approval_marker,
    author_account,
    digest,
    git,
    load,
    load_intents,
    publication_authorized,
    readiness,
    remote_json,
    validate,
    verify_remote_reviews,
    write_json,
)
from zenodo_results import (
    ZenodoClient,
    personal_client,
    publish_intent,
    result_revision,
    stage_release,
)

T = TypeVar("T")


def publisher_approved(reviews: Json, intent: Json) -> bool:
    """Require approval by the person whose personal account owns the staged draft."""
    publisher = intent.get("publisher")
    return bool(publisher) and any(
        review["subject_sha256"] == digest(intent)
        and review["scope"] == "doi_publication"
        and review["decision"] in {"approved", "attested"}
        and review["reviewer"] == publisher
        for review in reviews["reviews"]
    )


def reconcile_publications(root: Path) -> int:
    """Discover already-public versions using known intents, without a private credential."""
    catalogue, reviews, policy, publications = (
        load(root, name) for name in ("catalogue", "reviews", "policy", "publications")
    )
    validate(root, catalogue, reviews, policy, publications)
    observed = {p.get("intent_sha256") for p in publications["publications"]}
    added = 0
    for intent in load_intents(root)["intents"]:
        intent_hash = digest(intent)
        if intent_hash in observed:
            continue
        record = next(r for r in catalogue["results"] if r["id"] == intent["result_id"])
        rev = record["revisions"][intent["version"] - 1]
        record_id = intent["reserved_doi"].rsplit(".", 1)[1]
        try:
            public = retry(lambda: remote_json(f"https://zenodo.org/api/records/{record_id}"))  # noqa: B023
        except urllib.error.HTTPError as error:
            if error.code == 404:
                continue  # A reserved private draft is not a published record.
            raise
        if public.get("doi") != intent["reserved_doi"]:
            raise ValueError("Public record differs from the actually reserved version DOI")
        publication = {
            "result_id": record["id"],
            "version": rev["version"],
            "doi": public["doi"],
            "concept_doi": public.get("conceptdoi"),
            "record_url": public["links"].get("self_html", public["links"].get("html")),
            "published_date": public["metadata"]["publication_date"],
            "archive_sha256": intent["archive_sha256"],
            "metadata_sha256": intent["metadata_sha256"],
            "intent_sha256": intent_hash,
        }
        if not publication_authorized(rev, reviews, policy, record["id"], intent_hash):
            # This records an observable publication, never an inferred human approval.
            publication["authorization_status"] = "external_publication_observed"
        candidate = {
            "schema_version": 1,
            "publications": [*publications["publications"], publication],
        }
        validate(root, catalogue, reviews, policy, candidate)
        retry(lambda: verify_remote_reviews(root, catalogue, reviews, candidate))  # noqa: B023
        publications = candidate
        write_json(root / "registry/publications.json", publications)
        added += 1
    return added


def staging_candidates(root: Path) -> dict[str, set[str]]:
    """Select attributable, unstaged outputs under explicitly opted-in personal profiles."""
    if os.environ.get("RESULT_REGISTRY_LEDGER_PENDING") == "true":
        return {}
    opted = {
        a.strip()
        for a in os.environ.get("RESULT_REGISTRY_AUTO_STAGE_PUBLISHERS", "").split(",")
        if a.strip()
    }
    catalogue, publications, policy = (
        load(root, n) for n in ("catalogue", "publications", "policy")
    )
    claimed = {(p["result_id"], p["version"]) for p in publications["publications"]}
    claimed.update((i["result_id"], i["version"]) for i in load_intents(root)["intents"])
    bibliography = {entry.key for entry in parse(read_file(root, "docs/references.bib").decode())}
    selected: dict[str, set[str]] = {}
    for record in catalogue["results"]:
        rev = record["revisions"][-1]
        if (
            record["lifecycle"] != "active"
            or (record["id"], rev["version"]) in claimed
            or readiness(rev, bibliography)
        ):
            continue
        explicit = record.get("archival_publisher")
        if explicit:
            if explicit not in opted:
                continue
            if (
                not author_account(rev, explicit)
                and explicit not in policy["reviewers"]["doi_publication"]
            ):
                raise ValueError(
                    "The selected archival publisher has no scholarly publication authority"
                )
            publisher = explicit
        else:
            accounts = {a.get("github") for a in rev["authors"]} & opted
            if len(accounts) != 1:
                continue  # Ambiguous publishers require an explicit metadata choice.
            publisher = str(accounts.pop())
        selected.setdefault(publisher, set()).add(record["id"])
    return selected


def auto_stage(root: Path, output: Path, client: ZenodoClient) -> int:
    """Prepare and upload authorized private drafts; final publication always awaits approval."""
    if os.environ.get("ZENODO_AUTO_STAGE") != "true":
        return 0
    ids = staging_candidates(root).get(client.publisher or "", set())
    if not ids:
        return 0
    catalogue, reviews, policy, publications = (
        load(root, n) for n in ("catalogue", "reviews", "policy", "publications")
    )
    validate(root, catalogue, reviews, policy, publications)
    date = dt.datetime.now(dt.UTC).date().isoformat()
    run = os.environ.get("GITHUB_RUN_NUMBER", "0")
    if not run.isdecimal():
        raise ValueError("The research preparation run number must be numeric")
    prepare_release(
        root,
        output,
        catalogue,
        reviews,
        policy,
        publications=publications,
        version=f"results-v0.{date.replace('-', '')}.{run}",
        date=date,
        ids=ids,
    )
    for identifier in sorted(ids):
        stage_release(root, output, identifier, client)
    return len(ids)


def publication_plan(root: Path) -> Json:
    """Select authenticated personal publishers without loading any Zenodo credential."""
    reconcile_publications(root)
    catalogue, reviews, policy, publications = (
        load(root, name) for name in ("catalogue", "reviews", "policy", "publications")
    )
    validate(root, catalogue, reviews, policy, publications)
    retry(lambda: verify_remote_reviews(root, catalogue, reviews, publications))
    published = {p.get("intent_sha256") for p in publications["publications"]}
    publishers = set(staging_candidates(root))
    for intent in load_intents(root)["intents"]:
        record = next(r for r in catalogue["results"] if r["id"] == intent["result_id"])
        if digest(intent) in published or record["lifecycle"] == "withdrawn":
            continue
        _, rev = result_revision(catalogue, intent["result_id"], intent["version"])
        if publisher_approved(reviews, intent) and publication_authorized(
            rev, reviews, policy, intent["result_id"], digest(intent)
        ):
            publishers.add(intent["publisher"])
    return {"include": [{"publisher": account} for account in sorted(publishers)]}


def retry(operation: Callable[[], T], attempts: int = 3) -> T:
    """Retry bounded transient failures; mutations must reconcile remote state before retrying."""
    for attempt in range(attempts):
        try:
            return operation()
        except (OSError, ValueError) as error:
            transient = (
                isinstance(error, OSError)
                and (
                    not isinstance(error, urllib.error.HTTPError)
                    or error.code in {429, 500, 502, 503, 504}
                )
            ) or bool(re.search(r"HTTP (429|500|502|503|504)\b", str(error)))
            if not transient or attempt + 1 == attempts:
                raise
            time.sleep(2**attempt)
    raise AssertionError("Unreachable retry state")


def intent_commit(root: Path, intent: Json) -> str:
    """Find a reachable immutable source snapshot containing the exact staged object."""
    for commit in git(
        root, "rev-list", "HEAD", "--", "registry/publication-intents.json"
    ).splitlines():
        snapshot = json.loads(git(root, "show", f"{commit}:registry/publication-intents.json"))
        if intent in snapshot["intents"]:
            return commit
    raise ValueError("Commit the staged publication intent before requesting approval")


def ingest_approval(root: Path, comment_id: int) -> int:
    """Read the authenticated GitHub comment, never trusting an event body's identity or text."""
    catalogue, reviews, policy = (load(root, name) for name in ("catalogue", "reviews", "policy"))
    repo = catalogue["repository"].removeprefix("https://github.com/")
    actual = remote_json(f"https://api.github.com/repos/{repo}/issues/comments/{comment_id}")
    if actual["user"].get("type") != "User":
        raise ValueError("Publication approval requires an authenticated human account")
    expected_url = (
        rf"https://github\.com/{re.escape(repo)}/(?:issues|pull)/[0-9]+#issuecomment-{comment_id}"
    )
    if not re.fullmatch(expected_url, actual["html_url"]):
        raise ValueError("Approval comment belongs to another repository")
    lines = {line.strip() for line in actual["body"].splitlines()}
    added = 0
    for intent in load_intents(root)["intents"]:
        _, rev = result_revision(catalogue, intent["result_id"], intent["version"])
        review = {
            "result_id": intent["result_id"],
            "version": intent["version"],
            "scope": "doi_publication",
            "authority": "publication_approval",
            "decision": "approved",
            "reviewer": actual["user"]["login"],
            "date": dt.datetime.fromisoformat(actual["created_at"].replace("Z", "+00:00"))
            .date()
            .isoformat(),
            "subject_sha256": digest(intent),
            "reviewed_commit": intent_commit(root, intent),
            "evidence": actual["html_url"],
        }
        review["attestation"] = approval_marker(review)
        if review["attestation"] not in lines:
            continue
        if not publication_authorized(
            rev, {"reviews": [review]}, policy, intent["result_id"], digest(intent)
        ):
            raise ValueError("This account has no publication authority for the credited result")
        if not any(
            r["evidence"] == review["evidence"] and r["subject_sha256"] == review["subject_sha256"]
            for r in reviews["reviews"]
        ):
            reviews["reviews"].append(review)
            added += 1
    if not added and not any(r["evidence"] == actual["html_url"] for r in reviews["reviews"]):
        raise ValueError("Comment does not approve any committed publication intent")
    # Persist only structured scholarly consent evidence, never the surrounding discussion.
    write_json(root / "registry/reviews.json", reviews)
    return added


def discover_approvals(root: Path) -> int:
    """Recover approvals after runner or ledger-push loss, using authenticated comment inventory."""
    catalogue = load(root, "catalogue")
    repo = catalogue["repository"].removeprefix("https://github.com/")
    hashes = {digest(item) for item in load_intents(root)["intents"]}
    if not hashes:
        return 0
    added = 0
    for page in range(1, 101):
        rows = cast(
            object,
            remote_json(
                f"https://api.github.com/repos/{repo}/issues/comments?per_page=100&page={page}"
            ),
        )
        if not isinstance(rows, list):
            raise ValueError("GitHub did not return the approval comment inventory")
        for row in rows:
            body = row.get("body", "")
            if (
                "Result-Registry-Publication-Approval:" in body
                and any(f"sha256:{key}" in body for key in hashes)
                and row.get("user", {}).get("type") == "User"
            ):
                try:
                    added += ingest_approval(root, int(row["id"]))
                except ValueError:
                    # Public comments by unauthorized accounts confer no authority.
                    # Existing recorded approvals are authenticated separately before publication.
                    continue
        if len(rows) < 100:
            return added
    raise ValueError("Approval inventory exceeds the safe scan limit; reconcile its pagination")


def reconcile(
    root: Path,
    *,
    client: ZenodoClient | None,
    output: Path,
    status_path: Path,
    publish: bool = True,
) -> Json:
    """Resume approved deposits, verify bytes and generate citations without duplicates."""
    reconcile_publications(root)
    catalogue, reviews, policy, publications = (
        load(root, name) for name in ("catalogue", "reviews", "policy", "publications")
    )
    status: Json = {"schema_version": 1, "results": [], "catalogue": "pending"}
    write_json(status_path, status)
    try:
        validate(root, catalogue, reviews, policy, publications)
        retry(lambda: verify_remote_reviews(root, catalogue, reviews, publications))
    except (OSError, ValueError):
        status["catalogue"] = "verification_failed"
        write_json(status_path, status)
        raise
    failed = False
    for intent in load_intents(root)["intents"]:
        key = digest(intent)
        record = next(r for r in catalogue["results"] if r["id"] == intent["result_id"])
        rev = record["revisions"][intent["version"] - 1]
        state = "awaiting_approval"
        approved = publication_authorized(rev, reviews, policy, intent["result_id"], key)
        existing = any(p.get("intent_sha256") == key for p in publications["publications"])
        if existing:
            state = "published_archive_verified"
        elif record["lifecycle"] == "withdrawn":
            state = "withdrawn"
        elif approved:
            if not publisher_approved(reviews, intent):
                state = "awaiting_publisher_approval"
            elif not publish:
                state = "approved_unpublished"
            elif client is not None and client.publisher != intent["publisher"]:
                state = "awaiting_personal_publisher"
            elif client is None:
                state = "approved_credential_required"
                failed = True
            else:
                try:
                    retry(lambda: publish_intent(root, key, client))  # noqa: B023
                    state = "published_archive_verified"
                except (OSError, ValueError):
                    # The remote publish may have succeeded; preserve observed ledgers.
                    # The next run reads the submitted draft and avoids duplicate publication.
                    state = "reconciliation_required"
                    failed = True
        status["results"].append(
            {
                "result_id": intent["result_id"],
                "version": intent["version"],
                "intent_sha256": key,
                "state": state,
            }
        )
        write_json(status_path, status)
    publications = load(root, "publications")
    try:
        verification = retry(lambda: verify_remote_reviews(root, catalogue, reviews, publications))
        build_catalogue(
            root,
            output,
            catalogue,
            reviews,
            policy,
            publications=publications,
            verification=verification,
        )
        status["catalogue"] = "generated"
        write_json(output / "publication-status.json", status)
        write_json(root / ".lake/build/published-result-verification.json", verification)
    except (OSError, ValueError):
        failed = True
        status["catalogue"] = "verification_failed"
    write_json(status_path, status)
    if failed:
        raise ValueError(f"Publication reconciliation needs attention; see {status_path}")
    return status


def main() -> None:
    """Run trusted repository code with credentials supplied through environment secrets."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--comment-id", type=int)
    parser.add_argument("--stage-directory", type=Path)
    parser.add_argument("--discover-approvals", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument(
        "--plan", action="store_true", help="Prepare a personal-publisher job matrix"
    )
    parser.add_argument("--status", type=Path, default=ROOT / ".lake/build/publication-status.json")
    parser.add_argument(
        "--verify-only", action="store_true", help="Never publish; verify existing public records"
    )
    args = parser.parse_args()
    if args.comment_id:
        try:
            ingest_approval(ROOT, args.comment_id)
        except ValueError as error:
            if os.environ.get(
                "RESULT_REGISTRY_LEDGER_PENDING"
            ) != "true" or "does not approve any committed publication intent" not in str(error):
                raise
            print("Approval will be re-evaluated after its staged intent is synchronized.")
    if args.discover_approvals:
        retry(lambda: discover_approvals(ROOT))
    if not args.output:
        parser.error("--output is required")
    if args.plan:
        write_json(args.output, publication_plan(ROOT))
        return
    client = None if args.verify_only else personal_client()
    if args.stage_directory and client is not None:
        auto_stage(ROOT, args.stage_directory, client)
    reconcile(
        ROOT,
        client=client,
        output=args.output,
        status_path=args.status,
        publish=not args.verify_only,
    )


if __name__ == "__main__":
    main()
