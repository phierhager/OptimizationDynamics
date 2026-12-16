"""Authenticate publication approvals and reconcile archival records into a public catalogue."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import time
from collections.abc import Callable
from pathlib import Path
from typing import TypeVar, cast

from result_publication import build_catalogue
from result_registry import (
    ROOT,
    Json,
    approval_marker,
    digest,
    git,
    load,
    load_intents,
    publication_authorized,
    remote_json,
    validate,
    verify_remote_reviews,
    write_json,
)
from zenodo_results import ZenodoClient, personal_client, publish_intent, result_revision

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


def publication_plan(root: Path) -> Json:
    """Select authenticated personal publishers without loading any Zenodo credential."""
    catalogue, reviews, policy, publications = (
        load(root, name) for name in ("catalogue", "reviews", "policy", "publications")
    )
    validate(root, catalogue, reviews, policy, publications)
    retry(lambda: verify_remote_reviews(root, catalogue, reviews, publications))
    published = {p.get("intent_sha256") for p in publications["publications"]}
    publishers = set()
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
            transient = isinstance(error, OSError) or bool(
                re.search(r"HTTP (429|500|502|503|504)\b", str(error))
            )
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
        ingest_approval(ROOT, args.comment_id)
    if args.discover_approvals:
        retry(lambda: discover_approvals(ROOT))
    if not args.output:
        parser.error("--output is required")
    if args.plan:
        write_json(args.output, publication_plan(ROOT))
        return
    client = None if args.verify_only else personal_client()
    reconcile(
        ROOT,
        client=client,
        output=args.output,
        status_path=args.status,
        publish=not args.verify_only,
    )


if __name__ == "__main__":
    main()
