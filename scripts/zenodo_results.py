"""Stage real Zenodo deposits and publish only explicitly approved, checksum-bound intents."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import sys
import urllib.error
import urllib.request
import zipfile
from pathlib import Path
from typing import cast
from urllib.parse import quote, urlsplit

from bibtex import parse
from public_snapshot import read_file
from result_publication import subprocess_archive, zenodo_metadata
from result_registry import (
    ROOT,
    Json,
    assurance,
    digest,
    load,
    load_intents,
    publication_authorized,
    readiness,
    subject,
    validate,
    verify_remote_reviews,
    write_json,
)


class NoCredentialRedirect(urllib.request.HTTPRedirectHandler):
    """Prevent a server redirect from forwarding a bearer credential to another destination."""

    def redirect_request(self, *args: object, **kwargs: object) -> None:
        """Require API calls to complete on their explicitly selected HTTPS endpoint."""
        raise ValueError("Zenodo API redirected; no credential was forwarded")


class ZenodoClient:
    """Use a securely supplied production credential without putting it in URLs or logs."""

    def __init__(
        self, token: str, *, publisher: str | None = None, account_id: int | None = None
    ) -> None:
        """Create a client only when an actual access token is available."""
        self.token = token.strip()
        if not self.token:
            raise ValueError("Configure ZENODO_ACCESS_TOKEN securely in the environment")
        self.opener = urllib.request.build_opener(NoCredentialRedirect())
        self.publisher = publisher
        self.account_id = account_id

    def check_owner(self, draft: Json) -> None:
        """Check the deposit owner against the selected personal credential profile."""
        if not self.publisher or self.account_id is None or draft.get("owner") != self.account_id:
            raise ValueError(
                "Zenodo deposit owner differs from the selected personal publisher profile"
            )

    @staticmethod
    def target(path: str) -> str:
        """Restrict credential use to production Zenodo over HTTPS."""
        candidate = urlsplit(path)
        url = (
            path
            if candidate.scheme or candidate.netloc
            else "https://zenodo.org/api/" + path.lstrip("/")
        )
        parsed = urlsplit(url)
        if (
            parsed.scheme != "https"
            or parsed.hostname != "zenodo.org"
            or parsed.port not in {None, 443}
            or parsed.username
        ):
            raise ValueError("Zenodo credentials may be used only on the intended HTTPS origin")
        return url

    def request(
        self,
        path: str,
        *,
        method: str = "GET",
        payload: Json | None = None,
        content: bytes | None = None,
    ) -> Json:
        """Make one bounded authenticated API request, redacting errors before reporting them."""
        headers = {
            "Authorization": "Bearer " + self.token,
            "Accept": "application/json",
            "User-Agent": "OptimizationDynamics-result-registry/1.0",
        }
        if payload is not None:
            content = json.dumps(payload).encode()
            headers["Content-Type"] = "application/json"
        elif content is not None:
            headers["Content-Type"] = "application/octet-stream"
        request = urllib.request.Request(
            self.target(path), data=content, method=method, headers=headers
        )
        # Source archives can outlast the metadata-request timeout on a slow upload.
        timeout = 300 if content is not None and payload is None else 60
        try:
            with self.opener.open(request, timeout=timeout) as response:
                raw = response.read()
                return cast(Json, json.loads(raw)) if raw else {}
        except urllib.error.HTTPError as error:
            message = error.read(4000).decode(errors="replace").replace(self.token, "[redacted]")
            raise ValueError(f"Zenodo {method} returned HTTP {error.code}: {message}") from None

    def uploaded_sha256(self, url: str, size: int) -> str:
        """Read the actual private draft file back before any irreversible publication."""
        if not 0 < size <= 2 * 1024**3:
            raise ValueError("Invalid draft archive size")
        request = urllib.request.Request(
            self.target(url),
            headers={
                "Authorization": "Bearer " + self.token,
                "User-Agent": "OptimizationDynamics-result-registry/1.0",
            },
        )
        checksum, received = hashlib.sha256(), 0
        with self.opener.open(request, timeout=60) as response:
            while chunk := response.read(256 * 1024):
                received += len(chunk)
                if received > size:
                    raise ValueError("Draft archive is larger than expected")
                checksum.update(chunk)
        if received != size:
            raise ValueError("Draft archive was truncated")
        return checksum.hexdigest()

    def matching_deposits(self, identifier: str, metadata_hash: str) -> list[Json]:
        """Recover owned deposits after receipt loss, without depending on public indexing."""
        matches: list[Json] = []
        for page in range(1, 101):
            rows = cast(object, self.request(f"deposit/depositions?size=100&page={page}"))
            if not isinstance(rows, list):
                raise ValueError("Zenodo did not return the owned deposit inventory")
            owners = {row.get("owner") for row in rows if isinstance(row.get("owner"), int)}
            if self.account_id is None and len(owners) == 1:
                self.account_id = owners.pop()
            for row in rows:
                metadata = row.get("metadata", {})
                if identifier in metadata.get("keywords", []) and metadata_hash in metadata.get(
                    "description", ""
                ):
                    matches.append(row)
            if len(rows) < 100:
                return matches
        raise ValueError(
            "Owned deposit inventory exceeds the safe scan limit; reconcile before staging"
        )


def registry_state(root: Path) -> tuple[Json, Json, Json, Json]:
    """Load complete metadata and validate both recorded and actual human evidence."""
    catalogue, reviews, policy, publications = (
        load(root, name) for name in ("catalogue", "reviews", "policy", "publications")
    )
    validate(root, catalogue, reviews, policy, publications)
    verify_remote_reviews(root, catalogue, reviews, publications)
    return catalogue, reviews, policy, publications


def result_revision(
    catalogue: Json, identifier: str, version: int | None = None
) -> tuple[Json, Json]:
    """Resolve a permanent identity and a specific immutable revision."""
    record = next(record for record in catalogue["results"] if record["id"] == identifier)
    rev = record["revisions"][-1] if version is None else record["revisions"][version - 1]
    if record["lifecycle"] != "active":
        raise ValueError("A withdrawn result cannot be published")
    return record, rev


def draft_file(draft: Json, filename: str) -> Json:
    """Identify the uniquely named theorem archive on the actual Zenodo draft."""
    files = [
        file for file in draft.get("files", []) if file.get("filename", file.get("key")) == filename
    ]
    if len(files) != 1 or len(draft.get("files", [])) != 1:
        raise ValueError("Zenodo draft does not contain exactly the intended theorem archive")
    return cast(Json, files[0])


def file_download(file: Json) -> str:
    """Use the file URL supplied by Zenodo rather than constructing a storage path."""
    value = file["links"].get("download", file["links"].get("content", file["links"].get("self")))
    if not isinstance(value, str):
        raise ValueError("Zenodo did not provide an archive download URL")
    return value


def new_version_draft(
    client: ZenodoClient, previous_publication: Json, identifier: str, rev: Json
) -> Json:
    """Resume or create an owned concept revision without duplicating a private draft."""
    previous_id = previous_publication["record_url"].rsplit("/", 1)[1]
    previous = client.request(f"deposit/depositions/{previous_id}")
    latest_draft = previous.get("links", {}).get("latest_draft")
    if latest_draft:
        # The newversion response or receipt may have been lost before metadata seeding.
        draft = client.request(latest_draft)
        if draft.get("submitted") or str(draft["id"]) == previous_id:
            latest_draft = None
        elif identifier not in draft.get("metadata", {}).get("keywords", []) or draft[
            "metadata"
        ].get("version") not in {str(previous_publication["version"]), str(rev["version"])}:
            raise ValueError("An unrelated draft exists for this concept; reconcile before staging")
    if not latest_draft:
        previous = client.request(
            f"deposit/depositions/{previous_id}/actions/newversion", method="POST"
        )
        draft = client.request(previous["links"]["latest_draft"])
    return draft


def stage_release(root: Path, release: Path, identifier: str, client: ZenodoClient) -> Json:
    """Upload a private, independently checkable draft and record its real reserved DOI."""
    catalogue, reviews, policy, publications = registry_state(root)
    if not client.publisher:
        raise ValueError("Staging requires the personal publisher login")
    record, rev = result_revision(catalogue, identifier)
    entries = {entry.key: entry for entry in parse(read_file(root, "docs/references.bib").decode())}
    if readiness(rev, set(entries)):
        raise ValueError("Complete verified citation and attribution metadata before staging")
    if any(
        p["result_id"] == identifier and p["version"] == rev["version"]
        for p in publications["publications"]
    ):
        raise ValueError("This revision already has a published DOI")
    manifest = json.loads(read_file(release, "manifest.json"))
    item = next(item for item in manifest["results"] if item["id"] == identifier)
    if item["version"] != rev["version"] or item["metadata_sha256"] != subject(record, rev):
        raise ValueError("Release archive does not match the verified theorem revision")
    filename = f"{identifier}-v{rev['version']}.zip"
    if item["archive"] != filename:
        raise ValueError("Release archive name differs from the permanent result identity")
    content = read_file(release, filename)
    checksum = hashlib.sha256(content).hexdigest()
    if checksum != item["archive_sha256"]:
        raise ValueError("Release archive changed after preparation")
    intents = load_intents(root)
    existing = next(
        (
            intent
            for intent in intents["intents"]
            if intent["result_id"] == identifier and intent["version"] == rev["version"]
        ),
        None,
    )
    if existing:
        if existing.get("publisher") != client.publisher or (
            client.account_id is not None and existing.get("zenodo_owner_id") != client.account_id
        ):
            raise ValueError("This revision was staged by another personal publisher profile")
        if existing["archive_sha256"] != checksum:
            raise ValueError("A staged revision is immutable; prepare a new result revision")
        return cast(Json, existing)
    metadata = json.loads(read_file(release, f"{identifier}-zenodo.json"))
    expected_metadata = zenodo_metadata(
        catalogue["repository"],
        policy,
        record,
        rev,
        manifest["prepared_date"],
        publication=None,
        review_status=assurance(record, rev, reviews, policy),
        bibliography=entries,
        prior_doi=next(
            (
                p["doi"]
                for p in sorted(
                    publications["publications"], key=lambda item: item["version"], reverse=True
                )
                if p["result_id"] == identifier
            ),
            None,
        ),
    )
    if metadata != expected_metadata:
        raise ValueError("Prepared Zenodo metadata differs from the recorded research object")
    with zipfile.ZipFile(io.BytesIO(content)) as archive:
        if len(archive.namelist()) != len(set(archive.namelist())):
            raise ValueError("Prepared archive has duplicate entries")
        checksums = {
            name: checksum
            for checksum, name in (
                line.split("  ", 1)
                for line in archive.read("checksums.sha256").decode().splitlines()
            )
        }
        payloads = set(archive.namelist()) - {"checksums.sha256"}
        if set(checksums) != payloads or any(
            hashlib.sha256(archive.read(name)).hexdigest() != checksums[name] for name in payloads
        ):
            raise ValueError("Prepared archive's internal file checksums do not match")
        expected_result = {"id": record["id"], "introduced": record["introduced"], "revision": rev}
        if (
            json.loads(archive.read("result.json")) != expected_result
            or json.loads(archive.read(".zenodo.json")) != metadata
        ):
            raise ValueError("Prepared archive contains different theorem or citation metadata")
        if archive.read("source.tar") != subprocess_archive(root, rev["proof"]["commit"]):
            raise ValueError("Prepared archive does not contain the immutable proof source closure")
    prior = sorted(
        (p for p in publications["publications"] if p["result_id"] == identifier),
        key=lambda p: p["version"],
    )
    previous_publication = prior[-1] if prior else None
    checkpoint = release / f"{identifier}-stage-receipt.json"
    if checkpoint.exists():
        receipt = json.loads(checkpoint.read_text())
        if receipt["archive_sha256"] != checksum or receipt["metadata_sha256"] != subject(
            record, rev
        ):
            raise ValueError("Existing staging receipt belongs to a different archive")
        deposition_id = receipt["deposition_id"]
        draft = client.request(f"deposit/depositions/{deposition_id}")
    else:
        recovered = client.matching_deposits(identifier, subject(record, rev))
        if len(recovered) > 1:
            raise ValueError("Multiple deposits match this revision; reconcile them before staging")
        if recovered:
            draft = client.request(f"deposit/depositions/{recovered[0]['id']}")
            if draft.get("submitted"):
                raise ValueError(
                    "This revision is already published; reconcile its publication ledger"
                )
        elif previous_publication:
            previous_id = previous_publication["record_url"].rsplit("/", 1)[1]
            public = client.request(f"records/{previous_id}")
            owners = {str(owner["id"]) for owner in public.get("owners", [])}
            if owners and str(client.account_id) not in owners:
                # Another person's new revision gets its own concept, linked by permanent ID
                # and the explicit isNewVersionOf relation. Never borrow the earlier owner's token.
                draft = client.request(
                    "deposit/depositions",
                    method="POST",
                    payload={"metadata": dict(metadata, prereserve_doi=True)},
                )
                previous_publication = None
            else:
                draft = new_version_draft(client, previous_publication, identifier, rev)
        else:
            # Seed identity atomically with creation so a lost response remains discoverable.
            draft = client.request(
                "deposit/depositions",
                method="POST",
                payload={"metadata": dict(metadata, prereserve_doi=True)},
            )
        deposition_id = draft["id"]
        write_json(
            checkpoint,
            {
                "deposition_id": deposition_id,
                "archive_sha256": checksum,
                "metadata_sha256": subject(record, rev),
            },
        )
    if client.account_id is None:
        owner = draft.get("owner")
        if not isinstance(owner, int) or isinstance(owner, bool) or owner < 1:
            raise ValueError("Zenodo did not identify the authenticated draft owner")
        client.account_id = owner
    client.check_owner(draft)
    if draft.get("submitted"):
        raise ValueError("The staging receipt refers to an already published record")
    # A new Zenodo version inherits its predecessor's file. Remove that copy from the
    # private new draft only; never modify the published predecessor.
    if previous_publication:
        previous_filename = f"{identifier}-v{previous_publication['version']}.zip"
        for old_file in draft.get("files", []):
            if old_file.get("filename", old_file.get("key")) == previous_filename:
                client.request(
                    f"deposit/depositions/{deposition_id}/files/{quote(str(old_file['id']))}",
                    method="DELETE",
                )
    metadata["prereserve_doi"] = True
    draft = client.request(
        f"deposit/depositions/{deposition_id}", method="PUT", payload={"metadata": metadata}
    )
    reserved = draft["metadata"].get("prereserve_doi", {}).get("doi")
    if not isinstance(reserved, str) or not reserved.startswith("10.5281/zenodo."):
        raise ValueError("Zenodo has not actually reserved a production DOI")
    bucket = client.target(draft["links"]["bucket"])
    uploaded = next(
        (f for f in draft.get("files", []) if f.get("filename", f.get("key")) == filename), None
    )
    already_matches = (
        uploaded is not None
        and client.uploaded_sha256(file_download(uploaded), len(content)) == checksum
    )
    if not already_matches:
        print(
            f"Uploading {len(content)} archive bytes to private draft {deposition_id}...",
            flush=True,
        )
        client.request(bucket.rstrip("/") + "/" + quote(filename), method="PUT", content=content)
    draft = client.request(f"deposit/depositions/{deposition_id}")
    print("Reading back the actual private archive for SHA-256 verification...", flush=True)
    deposited = draft_file(draft, filename)
    if client.uploaded_sha256(file_download(deposited), len(content)) != checksum:
        raise ValueError("Actual staged archive bytes differ from the approved release")
    intent = {
        "publisher": client.publisher,
        "zenodo_owner_id": client.account_id,
        "result_id": identifier,
        "version": rev["version"],
        "deposition_id": deposition_id,
        "reserved_doi": reserved,
        "deposit_url": draft["links"]["html"],
        "archive_filename": filename,
        "archive_sha256": checksum,
        "metadata_sha256": subject(record, rev),
        "deposition_metadata_sha256": digest(draft["metadata"]),
        "source_commit": manifest["source_commit"],
        "prepared_date": manifest["prepared_date"],
    }
    intents["intents"].append(intent)
    write_json(root / "registry/publication-intents.json", intents)
    write_json(release / f"{identifier}-staged-metadata.json", draft["metadata"])
    print(f"Staged private draft {deposition_id}; reserved DOI {reserved}; approval pending.")
    marker = (
        f"Result-Registry-Publication-Approval: doi_publication {identifier} "
        f"v{rev['version']} sha256:{digest(intent)}"
    )
    print("To approve this exact archival publication and attribution, post:\n" + marker)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with Path(summary).open("a") as report:
            report.write(
                f"## Staged scholarly output\n\n{identifier} v{rev['version']}\n\n"
                f"Draft: {intent['deposit_url']}\n\nReserved DOI: `{reserved}`\n\n"
                f"Archive SHA-256: `{checksum}`\n\n"
                "Inspect the staged metadata and archive in the workflow artifact. "
                "To approve archival publication and attribution, post the exact marker "
                "as an issue or PR comment. This does not certify originality.\n\n"
                f"```text\n{marker}\n```\n"
            )
    return intent


def publish_intent(root: Path, intent_hash: str, client: ZenodoClient) -> Json:
    """Publish the exact human-approved deposit, then independently verify its public bytes."""
    catalogue, reviews, policy, publications = registry_state(root)
    intent = next(
        intent for intent in load_intents(root)["intents"] if digest(intent) == intent_hash
    )
    record, rev = result_revision(catalogue, intent["result_id"], intent["version"])
    if not publication_authorized(rev, reviews, policy, record["id"], intent_hash):
        raise ValueError(
            "Explicit human approval of this exact reserved DOI and archive is required"
        )
    existing = next(
        (p for p in publications["publications"] if p.get("intent_sha256") == intent_hash), None
    )
    if existing:
        return cast(Json, existing)
    if (
        intent.get("publisher") != client.publisher
        or (client.account_id is not None and intent.get("zenodo_owner_id") != client.account_id)
        or not client.publisher
    ):
        raise ValueError(
            "Publication requires the personal credential profile bound to this intent"
        )
    if not any(
        r["subject_sha256"] == intent_hash
        and r["reviewer"] == client.publisher
        and r["scope"] == "doi_publication"
        and r["decision"] in {"approved", "attested"}
        for r in reviews["reviews"]
    ):
        raise ValueError("The personal publisher must approve the exact archive and attribution")
    client.account_id = intent["zenodo_owner_id"]
    deposition_id = intent["deposition_id"]
    draft = client.request(f"deposit/depositions/{deposition_id}")
    client.check_owner(draft)
    if not draft.get("submitted"):
        if digest(draft["metadata"]) != intent["deposition_metadata_sha256"]:
            raise ValueError("Zenodo metadata changed after publication approval")
        file = draft_file(draft, intent["archive_filename"])
        size = file.get("filesize", file.get("size"))
        if not isinstance(size, int) or isinstance(size, bool):
            raise ValueError("Zenodo did not report a valid draft archive size")
        if client.uploaded_sha256(file_download(file), size) != intent["archive_sha256"]:
            raise ValueError("Zenodo archive bytes changed after publication approval")
        client.request(f"deposit/depositions/{deposition_id}/actions/publish", method="POST")
    record_id = intent["reserved_doi"].rsplit(".", 1)[1]
    public = client.request(f"records/{record_id}")
    if public.get("doi") != intent["reserved_doi"]:
        raise ValueError("Zenodo did not publish the actually reserved version DOI")
    record_url = public["links"].get("self_html", public["links"].get("html"))
    if not isinstance(record_url, str):
        raise ValueError("Zenodo did not provide its public record landing page")
    publication = {
        "result_id": record["id"],
        "version": rev["version"],
        "doi": public["doi"],
        "concept_doi": public.get("conceptdoi"),
        "record_url": record_url,
        "published_date": public["metadata"]["publication_date"],
        "archive_sha256": intent["archive_sha256"],
        "metadata_sha256": subject(record, rev),
        "intent_sha256": intent_hash,
    }
    publications["publications"].append(publication)
    # Record the observed publication even if a later network failure interrupts verification.
    write_json(root / "registry/publications.json", publications)
    validate(root, catalogue, reviews, policy, publications)
    verification = verify_remote_reviews(root, catalogue, reviews, publications)
    write_json(root / ".lake/build/published-result-verification.json", verification)
    print(
        f"Published and verified {record['id']} v{rev['version']}: https://doi.org/{public['doi']}"
    )
    return publication


def personal_client() -> ZenodoClient:
    """Load only the selected person's credential profile; never infer a repository owner."""
    publisher = os.environ.get("ZENODO_PUBLISHER", "")
    owner = os.environ.get("ZENODO_ACCOUNT_ID", "")
    if not re.fullmatch(r"[A-Za-z0-9-]+", publisher):
        raise ValueError("Configure the authenticated ZENODO_PUBLISHER login")
    if owner and (not owner.isdecimal() or int(owner) < 1):
        raise ValueError("ZENODO_ACCOUNT_ID must be the actual numeric account identifier")
    if (profile := os.environ.get("ZENODO_PROFILE_LOGIN")) and profile != publisher:
        raise ValueError("The personal credential profile belongs to another publisher")
    return ZenodoClient(
        os.environ.get("ZENODO_ACCESS_TOKEN", ""),
        publisher=publisher,
        account_id=int(owner) if owner else None,
    )


def main(argv: list[str] | None = None) -> int:
    """Stage a reviewed archive or publish a separately approved exact intent."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("stage", "publish"))
    parser.add_argument("--release", type=Path)
    parser.add_argument("--id")
    parser.add_argument("--intent-sha256")
    args = parser.parse_args(argv)
    try:
        client = personal_client()
        if args.command == "stage":
            if args.release is None or not args.id:
                raise ValueError("stage requires --release and --id")
            intent = stage_release(ROOT, args.release.resolve(), args.id, client)
            print("Publication intent SHA-256:", digest(intent))
        else:
            if not args.intent_sha256:
                raise ValueError("publish requires the exact --intent-sha256")
            publish_intent(ROOT, args.intent_sha256, client)
    except (OSError, ValueError, TypeError, KeyError, StopIteration, zipfile.BadZipFile) as error:
        print(f"Zenodo result: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
