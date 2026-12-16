"""Maintain permanent, reviewed mathematical result identities independently of papers."""

from __future__ import annotations

import argparse
import copy
import datetime as dt
import hashlib
import json
import os
import re
import subprocess
import sys
import tomllib
import urllib.request
import uuid
from pathlib import Path
from typing import Any, cast

from bibtex import parse
from public_snapshot import read_file

ROOT = Path(__file__).resolve().parent.parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SCOPES = ("novelty", "attribution")
Json = dict[str, Any]


def canonical(value: object) -> bytes:
    """Encode a reproducible UTF-8 JSON value for fingerprints and review subjects."""
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def digest(value: object) -> str:
    """Hash canonical JSON, with no dependence on object key order."""
    return hashlib.sha256(canonical(value)).hexdigest()


def write_json(path: Path, value: object) -> None:
    """Write human-reviewable, deterministic JSON."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def schema_check(value: object, schema: Json, location: str = "$") -> None:
    """Validate the JSON Schema subset used by this registry, rejecting unknown fields."""
    if "anyOf" in schema:
        for choice in schema["anyOf"]:
            try:
                schema_check(value, choice, location)
            except ValueError:
                continue
            return
        raise ValueError(f"{location}: does not match any permitted schema")
    if "enum" in schema and not any(
        type(value) is type(item) and value == item for item in schema["enum"]
    ):
        raise ValueError(f"{location}: expected one of {schema['enum']}")
    kind = schema.get("type")
    types = {"object": dict, "array": list, "string": str, "integer": int, "null": type(None)}
    if kind and (not isinstance(value, types[kind]) or (kind == "integer" and type(value) is bool)):
        raise ValueError(f"{location}: expected {kind}")
    if isinstance(value, dict):
        missing = set(schema.get("required", [])) - value.keys()
        extra = value.keys() - schema.get("properties", {}).keys()
        if missing or (extra and schema.get("additionalProperties") is False):
            raise ValueError(f"{location}: missing {sorted(missing)}, unknown {sorted(extra)}")
        for key, item in value.items():
            if key in schema.get("properties", {}):
                schema_check(item, schema["properties"][key], f"{location}.{key}")
    elif isinstance(value, list):
        for index, item in enumerate(value):
            schema_check(item, schema["items"], f"{location}[{index}]")
    elif isinstance(value, str):
        if len(value.strip()) < schema.get("minLength", 0):
            raise ValueError(f"{location}: must not be blank")
        if "pattern" in schema and not re.fullmatch(schema["pattern"], value):
            raise ValueError(f"{location}: invalid format")
        if schema.get("format") == "date":
            date = dt.date.fromisoformat(value)
            if date.isoformat() != value or date > dt.datetime.now(dt.UTC).date():
                raise ValueError(f"{location}: expected a real, nonfuture ISO date")
    elif type(value) is int and value < schema.get("minimum", value):
        raise ValueError(f"{location}: below minimum")


def load(root: Path, name: str) -> Json:
    """Read and validate a registry document against its published schema."""

    def unique_keys(pairs: list[tuple[str, Any]]) -> Json:
        result: Json = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key {key!r} in {name}")
            result[key] = value
        return result

    data = json.loads(read_file(root, f"registry/{name}.json"), object_pairs_hook=unique_keys)
    schema = json.loads(read_file(root, f"registry/schemas/{name}.schema.json"))
    schema_check(data, schema, name)
    return cast(Json, data)


def git(root: Path, *args: str) -> str:
    """Run Git with argument boundaries preserved."""
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()


def commit_file(root: Path, commit: str, path: str) -> bytes:
    """Read immutable Git bytes, rejecting path traversal via the shared path validator."""
    if not re.fullmatch(r"OptimizationDynamics/[A-Za-z0-9_/]+\.lean", path):
        raise ValueError(f"Invalid immutable source path {path!r}")
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=root)


def commit_date(root: Path, commit: str) -> str:
    """Use the public commit's committer date, without asserting mathematical priority."""
    return (
        dt.datetime.fromisoformat(git(root, "show", "-s", "--format=%cI", commit))
        .astimezone(dt.UTC)
        .date()
        .isoformat()
    )


def extract(root: Path) -> Json:
    """Build and axiom-audit actual Lean modules before extracting their elaborated types."""
    protected = [
        "OptimizationDynamics",
        "OptimizationDynamics.lean",
        "lean-toolchain",
        "lake-manifest.json",
    ]
    if git(root, "diff", "HEAD", "--", *protected) or git(
        root, "ls-files", "--others", "--exclude-standard", "--", *protected
    ):
        raise ValueError("Commit mathematical sources and pinned dependencies before extraction")
    for command in (
        ["lake", "build", "--wfail", "+OptimizationDynamics.All", "audit", "results"],
        ["lake", "exe", "audit"],
    ):
        subprocess.run(command, cwd=root, check=True, stdout=sys.stderr)
    output = subprocess.check_output(["lake", "exe", "results"], cwd=root, text=True)
    data: Json = json.loads(output[output.index("{") :])
    if data["format"] != "lean-expr-v1":
        raise ValueError("Unsupported Lean statement representation")
    data["commit"] = git(root, "rev-parse", "HEAD")
    data["toolchain"] = read_file(root, "lean-toolchain").decode().strip()
    titles = tomllib.loads(read_file(root, "docs/literature_names.toml").decode())["results"]
    if data["toolchain"] != f"leanprover/lean4:v{data['lean_version']}":
        raise ValueError("Extractor runtime does not match the pinned Lean toolchain")
    for row in data["results"]:
        row["title"] = titles.get(row["decl"], row["decl"].split(".")[-1].replace("_", " "))
        if set(row["axioms"]) - STANDARD_AXIOMS:
            raise ValueError(f"Forbidden axioms in {row['decl']}")
        row["path"] = row["module"].replace(".", "/") + ".lean"
        row["source_sha256"] = hashlib.sha256(read_file(root, row["path"])).hexdigest()
        row["statement_fingerprint"] = digest(
            {
                "algorithm": data["format"],
                "toolchain": data["toolchain"],
                "expression": row.pop("expression"),
            }
        )
        row["axioms"] = sorted(row["axioms"])
    return data


def introduction(root: Path, row: Json) -> Json:
    """Locate the first matching declaration token in the public defining path's history."""
    source = read_file(root, row["path"]).decode()
    section = "\n".join(source.splitlines()[row["line"] - 1 : row["end_line"]])
    declaration = re.search(r"\b(?:theorem|lemma)\s+([^\s({:]+)", section)
    if not declaration:
        raise ValueError(f"Cannot identify source declaration token for {row['decl']}")
    token = declaration[1]
    pattern = re.compile(r"\b(?:theorem|lemma)\s+" + re.escape(token) + r"(?=[\s({:])")
    for commit in git(root, "log", "--reverse", "--format=%H", "--", row["path"]).splitlines():
        contents = commit_file(root, commit, row["path"]).decode()
        if pattern.search(contents):
            return {
                "commit": commit,
                "date": commit_date(root, commit),
                "path": row["path"],
                "declaration_token": token,
                "scope": "first-matching-declaration-in-public-path-history",
            }
    raise ValueError(f"No introduction found for {row['decl']}")


def revision(row: Json, evidence: Json, version: int, previous: Json | None = None) -> Json:
    """Create a new immutable statement revision with approvals initially pending."""
    meta = (
        copy.deepcopy(previous)
        if previous
        else {
            "title": row.get("title", row["decl"].split(".")[-1].replace("_", " ")),
            "statement": row["docstring"],
            "assumptions": [],
            "authors": [],
            "classification": "unassessed",
            "novelty": {"assessment": "", "literature": [], "searches": [], "limitations": ""},
        }
    )
    meta.update(
        {
            "version": version,
            "formal_statement": row["formal_statement"],
            "statement_fingerprint": row["statement_fingerprint"],
            "fingerprint_algorithm": evidence["format"],
            "proof": {
                "commit": evidence["commit"],
                "path": row["path"],
                "line": row["line"],
                "end_line": row["end_line"],
                "source_sha256": row["source_sha256"],
                "declaration": row["decl"],
                "toolchain": evidence["toolchain"],
                "axioms": row["axioms"],
                "status": "kernel-checked",
            },
            "provenance": {
                key: row.get(key, "") for key in ("kind", "key", "locator", "relation", "note")
            },
        }
    )
    return meta


def sync(root: Path, catalogue: Json, evidence: Json, *, revisions: bool = False) -> int:
    """Allocate permanent identities once; only explicitly append changed statement revisions."""
    records = {name: record for record in catalogue["results"] for name in record["bindings"]}
    added = 0
    for row in sorted(evidence["results"], key=lambda entry: entry["decl"]):
        record = records.get(row["decl"])
        if record is None:
            first = introduction(root, row)
            identifier = uuid.uuid5(
                uuid.NAMESPACE_URL, f"{catalogue['repository']}:{first['commit']}:{row['decl']}"
            )
            record = {
                "id": f"ODR-{identifier.hex}",
                "introduced": first,
                "current_declaration": row["decl"],
                "bindings": [row["decl"]],
                "lifecycle": "active",
                "replacement_id": None,
                "withdrawal_reason": "",
                "revisions": [revision(row, evidence, 1)],
            }
            catalogue["results"].append(record)
            added += 1
        elif record["current_declaration"] != row["decl"]:
            continue  # Historical/deprecated aliases retain their existing identity.
        elif record["revisions"][-1]["statement_fingerprint"] != row["statement_fingerprint"]:
            if not revisions:
                raise ValueError(
                    f"Statement changed for {record['id']}; review and use sync --revise"
                )
            previous = record["revisions"][-1]
            record["revisions"].append(revision(row, evidence, previous["version"] + 1, previous))
    catalogue["results"].sort(key=lambda record: record["id"])
    return added


def subject(record: Json, rev: Json) -> str:
    """Bind novelty and attribution reviews to exact identity, history and revision metadata."""
    return digest({"id": record["id"], "introduced": record["introduced"], "revision": rev})


def orcid_valid(value: str) -> bool:
    """Check the ISO 7064 MOD 11-2 ORCID checksum, including terminal X."""
    digits = value.rsplit("/", 1)[-1].replace("-", "")
    if not re.fullmatch(r"\d{15}[\dX]", digits):
        return False
    total = 0
    for digit in digits[:-1]:
        total = (total + int(digit)) * 2
    remainder = (12 - total % 11) % 11
    return digits[-1] == ("X" if remainder == 10 else str(remainder))


def readiness(rev: Json, bibliography: set[str]) -> list[str]:
    """Explain what is missing before a revision can be cited as reviewed research."""
    missing = []
    for key in ("statement", "assumptions", "authors"):
        if not rev[key]:
            missing.append(key)
    if rev["classification"] == "unassessed":
        missing.append("classification")
    novelty = rev["novelty"]
    if not novelty["assessment"] or not novelty["limitations"] or not novelty["searches"]:
        missing.append("documented literature search, comparison and limitations")
    if (
        rev["classification"]
        in {
            "novel_generalization",
            "original_proof",
            "literature_formalization",
        }
        and not novelty["literature"]
    ):
        missing.append("identified prior result")
    if any(entry["key"] not in bibliography for entry in novelty["literature"]):
        missing.append("valid bibliography keys")
    roles = {role for author in rev["authors"] for role in author["roles"]}
    if not roles:
        missing.append("authorship roles")
    if (
        rev["classification"] in {"new_result", "novel_generalization"}
        and "mathematical-author" not in roles
    ):
        missing.append("mathematical authorship")
    if rev["classification"] == "original_proof" and "proof-author" not in roles:
        missing.append("proof authorship")
    if rev["classification"] == "literature_formalization" and "formalizer" not in roles:
        missing.append("formalizer attribution")
    return missing


def approved(record: Json, rev: Json, reviews: Json, policy: Json) -> bool:
    """Require both explicit scopes and reject contradictory or stale review subjects."""
    matches = [
        review
        for review in reviews["reviews"]
        if review["result_id"] == record["id"]
        and review["version"] == rev["version"]
        and review["subject_sha256"] == subject(record, rev)
        and review["scope"] in SCOPES
    ]
    return all(
        any(
            review["scope"] == scope
            and review["decision"] == "approved"
            and review["reviewer"] in policy["reviewers"][scope]
            for review in matches
        )
        for scope in SCOPES
    ) and not any(review["decision"] == "rejected" for review in matches)


def validate(
    root: Path,
    catalogue: Json,
    reviews: Json,
    policy: Json,
    publications: Json,
    *,
    evidence: Json | None = None,
) -> None:
    """Validate references, evidence, checksums and immutable provenance before rendering."""
    for name, value in (
        ("catalogue", catalogue),
        ("reviews", reviews),
        ("policy", policy),
        ("publications", publications),
    ):
        schema = json.loads(read_file(root, f"registry/schemas/{name}.schema.json"))
        schema_check(value, schema, name)
    bibliography = {entry.key for entry in parse(read_file(root, "docs/references.bib").decode())}
    indexed: dict[tuple[str, int], tuple[Json, Json]] = {}
    identities: set[str] = set()
    bindings: set[str] = set()
    identical_trees: dict[str, bool] = {}
    live = {row["decl"]: row for row in evidence["results"]} if evidence else None
    for record in catalogue["results"]:
        rid = record["id"]
        if rid in identities or not record["revisions"] or not record["bindings"]:
            raise ValueError(f"Duplicate identity or empty revision/binding history: {rid}")
        identities.add(rid)
        if record["current_declaration"] not in record["bindings"]:
            raise ValueError(f"{rid}: current declaration must be in binding history")
        if len(set(record["bindings"])) != len(record["bindings"]) or bindings.intersection(
            record["bindings"]
        ):
            raise ValueError(f"{rid}: a declaration belongs to multiple identities")
        bindings.update(record["bindings"])
        if record["lifecycle"] == "withdrawn" and not record["withdrawal_reason"].strip():
            raise ValueError(f"{rid}: withdrawal requires a reason; retain the identity")
        first = record["introduced"]
        if commit_date(root, first["commit"]) != first["date"]:
            raise ValueError(f"{rid}: introduction date differs from the public Git commit")
        intro_source = commit_file(root, first["commit"], first["path"]).decode()
        if not re.search(
            r"\b(?:theorem|lemma)\s+" + re.escape(first["declaration_token"]) + r"(?=[\s({:])",
            intro_source,
        ):
            raise ValueError(f"{rid}: introduction evidence lacks the declaration token")
        for number, rev in enumerate(record["revisions"], 1):
            if number != rev["version"]:
                raise ValueError(f"{rid}: revisions must be consecutively numbered from 1")
            indexed[rid, number] = (record, rev)
            proof = rev["proof"]
            source = commit_file(root, proof["commit"], proof["path"])
            if hashlib.sha256(source).hexdigest() != proof["source_sha256"]:
                raise ValueError(
                    f"{rid} v{number}: source hash differs from immutable proof commit"
                )
            if not 1 <= proof["line"] <= proof["end_line"] <= len(source.splitlines()):
                raise ValueError(f"{rid}: invalid proof range")
            if set(proof["axioms"]) - STANDARD_AXIOMS:
                raise ValueError(f"{rid}: forbidden axiom dependency")
            for author in rev["authors"]:
                if author["orcid"] and not orcid_valid(author["orcid"]):
                    raise ValueError(f"{rid}: invalid ORCID checksum")
                if not author["roles"] or len(set(author["roles"])) != len(author["roles"]):
                    raise ValueError(f"{rid}: missing or duplicate authorship roles")
            names = [(a["given_names"], a["family_names"]) for a in rev["authors"]]
            orcids = [a["orcid"] for a in rev["authors"] if a["orcid"]]
            if len(set(names)) != len(names) or len(set(orcids)) != len(orcids):
                raise ValueError(f"{rid}: duplicate author or ORCID")
            for entry in rev["novelty"]["literature"]:
                if entry["key"] not in bibliography:
                    raise ValueError(f"{rid}: unknown bibliography key {entry['key']}")
            if approved(record, rev, reviews, policy) and (missing := readiness(rev, bibliography)):
                raise ValueError(
                    f"{rid} v{number}: approval cannot bypass missing {', '.join(missing)}"
                )
        if live is not None and record["lifecycle"] == "active":
            row = live.get(record["current_declaration"])
            if row is None:
                raise ValueError(
                    f"{rid}: declaration missing; bind its new name or withdraw the result"
                )
            if row["statement_fingerprint"] != record["revisions"][-1]["statement_fingerprint"]:
                raise ValueError(f"{rid}: statement drift; create and review a new revision")
            latest = record["revisions"][-1]
            proof_commit = latest["proof"]["commit"]
            assert evidence is not None
            if proof_commit not in identical_trees:
                identical_trees[proof_commit] = not git(
                    root,
                    "diff",
                    proof_commit,
                    evidence["commit"],
                    "--",
                    "OptimizationDynamics",
                    "OptimizationDynamics.lean",
                    "lean-toolchain",
                    "lake-manifest.json",
                )
            if identical_trees[proof_commit] and (
                row["formal_statement"] != latest["formal_statement"]
                or row["axioms"] != latest["proof"]["axioms"]
            ):
                raise ValueError(f"{rid}: formal statement or axiom evidence differs from Lean")
    if live is not None and (unregistered := live.keys() - bindings):
        raise ValueError(f"New theorem candidates need registry sync: {sorted(unregistered)}")
    for record in catalogue["results"]:
        if record["replacement_id"] is not None and (
            record["replacement_id"] not in identities or record["replacement_id"] == record["id"]
        ):
            raise ValueError(f"{record['id']}: invalid replacement identity")
    review_keys: set[tuple[str, int, str, str, str, str]] = set()
    for review in reviews["reviews"]:
        key = review["result_id"], review["version"]
        review_key = (
            *key,
            review["scope"],
            review["subject_sha256"],
            review["reviewer"],
            review["evidence"],
        )
        if key not in indexed or review_key in review_keys:
            raise ValueError("Unknown result revision or duplicate/conflicting review")
        review_keys.add(review_key)
        if review["reviewer"] not in policy["reviewers"][review["scope"]]:
            raise ValueError("Review is not from a configured reviewer for this scope")
        if not re.fullmatch(
            re.escape(catalogue["repository"]) + r"/pull/\d+#pullrequestreview-\d+",
            review["evidence"],
        ):
            raise ValueError("Review evidence must identify an exact review in this repository")
    seen_dois: set[str] = set()
    seen_versions: set[tuple[str, int]] = set()
    concept_owners: dict[str, str] = {}
    result_concepts: dict[str, str] = {}
    for publication in publications["publications"]:
        key = publication["result_id"], publication["version"]
        if key not in indexed or key in seen_versions or publication["doi"] in seen_dois:
            raise ValueError("Unknown or duplicate result DOI/version")
        seen_versions.add(key)
        seen_dois.add(publication["doi"])
        record, rev = indexed[key]
        if publication["metadata_sha256"] != subject(record, rev) or not approved(
            record, rev, reviews, policy
        ):
            raise ValueError("DOI record must match approved theorem metadata")
        if (
            publication["record_url"]
            != "https://zenodo.org/records/" + publication["doi"].split(".")[-1]
        ):
            raise ValueError("DOI must match the published Zenodo record")
        if publication["concept_doi"] == publication["doi"]:
            raise ValueError("A version DOI and concept DOI must be distinct")
        if concept := publication["concept_doi"]:
            owner = concept_owners.setdefault(concept, publication["result_id"])
            previous_concept = result_concepts.setdefault(publication["result_id"], concept)
            if owner != publication["result_id"] or previous_concept != concept:
                raise ValueError("A concept DOI must identify exactly one result across versions")
        if not any(
            r["result_id"] == key[0]
            and r["version"] == key[1]
            and r["scope"] == "doi_publication"
            and r["decision"] == "approved"
            and r["subject_sha256"] == digest(publication)
            for r in reviews["reviews"]
        ):
            raise ValueError(
                "DOI publication requires separate approval of the exact publication record"
            )
    if seen_dois.intersection(concept_owners):
        raise ValueError("A concept DOI cannot also be used as a version DOI")


def preserve_history(previous: Json, current: Json, previous_reviews: Json) -> None:
    """Protect identities, proof revisions, and approved research metadata from rewrites."""
    records = {record["id"]: record for record in current["results"]}
    for old in previous["results"]:
        if old["id"] not in records:
            raise ValueError(f"Permanent identity was deleted: {old['id']}")
        new = records[old["id"]]
        if new["introduced"] != old["introduced"] or not set(old["bindings"]) <= set(
            new["bindings"]
        ):
            raise ValueError(f"Introduction or binding history was rewritten: {old['id']}")
        if len(new["revisions"]) < len(old["revisions"]):
            raise ValueError("An immutable result revision was removed")
        for before, after in zip(old["revisions"], new["revisions"], strict=False):
            for key in (
                "version",
                "formal_statement",
                "statement_fingerprint",
                "fingerprint_algorithm",
                "proof",
                "provenance",
            ):
                if before[key] != after[key]:
                    raise ValueError(f"Immutable {key} changed for {old['id']}; append a revision")
            if before != after and any(
                r["result_id"] == old["id"]
                and r["version"] == before["version"]
                and r["decision"] == "approved"
                and r["subject_sha256"] == subject(old, before)
                for r in previous_reviews["reviews"]
            ):
                raise ValueError("Approved revision metadata changed; append a new revision")


def remote_json(url: str) -> Json:
    """Read public review/DOI evidence with a bounded timeout and no write operations."""
    headers = {"Accept": "application/json", "User-Agent": "OptimizationDynamics-result-registry"}
    if url.startswith("https://api.github.com/") and (token := os.environ.get("GITHUB_TOKEN")):
        headers["Authorization"] = f"Bearer {token}"
    request = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(request, timeout=30) as response:
        return cast(Json, json.load(response))


def verify_remote_reviews(root: Path, catalogue: Json, reviews: Json, publications: Json) -> None:
    """Authenticate recorded approvals against GitHub and published DOI metadata against Zenodo."""
    policy = load(root, "policy")
    for review in reviews["reviews"]:
        review_id = review["evidence"].rsplit("-", 1)[1]
        pr = review["evidence"].split("/pull/", 1)[1].split("#", 1)[0]
        repo = catalogue["repository"].removeprefix("https://github.com/")
        actual = remote_json(f"https://api.github.com/repos/{repo}/pulls/{pr}/reviews/{review_id}")
        expected = "APPROVED" if review["decision"] == "approved" else "CHANGES_REQUESTED"
        current = next(r for r in catalogue["results"] if r["id"] == review["result_id"])
        current_rev = current["revisions"][review["version"] - 1]
        effective = (
            review["subject_sha256"] == subject(current, current_rev)
            and approved(current, current_rev, reviews, policy)
            and current["lifecycle"] == "active"
        )
        dismissed_history = actual["state"] == "DISMISSED" and not effective
        if (
            actual["user"]["login"] != review["reviewer"]
            or (actual["state"] != expected and not dismissed_history)
            or actual["commit_id"] != review["reviewed_commit"]
        ):
            raise ValueError("Recorded approval differs from the actual GitHub review")
        marker = (
            f"Result-Registry-Review: {review['scope']} {review['result_id']} "
            f"v{review['version']} sha256:{review['subject_sha256']}"
        )
        if marker not in [line.strip() for line in actual.get("body", "").splitlines()]:
            raise ValueError(
                "GitHub review does not explicitly approve the recorded scope and hash"
            )
        submitted = dt.datetime.fromisoformat(actual["submitted_at"].replace("Z", "+00:00"))
        if submitted.astimezone(dt.UTC).date().isoformat() != review["date"]:
            raise ValueError("Review date differs from the authenticated GitHub submission")
        snapshot = json.loads(
            git(root, "show", f"{review['reviewed_commit']}:registry/catalogue.json")
        )
        match = next(r for r in snapshot["results"] if r["id"] == review["result_id"])
        if review["scope"] == "doi_publication":
            ledger = json.loads(
                git(root, "show", f"{review['reviewed_commit']}:registry/publications.json")
            )
            publication = next(
                p
                for p in ledger["publications"]
                if (p["result_id"], p["version"]) == (review["result_id"], review["version"])
            )
            expected_hash = digest(publication)
        else:
            expected_hash = subject(match, match["revisions"][review["version"] - 1])
        if expected_hash != review["subject_sha256"]:
            raise ValueError("GitHub review did not cover this exact metadata subject")
    for publication in publications["publications"]:
        record_id = publication["record_url"].rsplit("/", 1)[1]
        actual = remote_json(f"https://zenodo.org/api/records/{record_id}")
        if actual.get("doi") != publication["doi"] or actual.get("submitted") is False:
            raise ValueError("DOI has not been confirmed by the public Zenodo record")
        registered = next(r for r in catalogue["results"] if r["id"] == publication["result_id"])
        rev = registered["revisions"][publication["version"] - 1]
        metadata = actual["metadata"]
        if (
            registered["id"] not in metadata.get("keywords", [])
            or metadata.get("version") != str(publication["version"])
            or metadata.get("title") != rev["title"]
            or subject(registered, rev) not in metadata.get("description", "")
        ):
            raise ValueError("Zenodo DOI belongs to different theorem metadata")
        if metadata.get("publication_date") != publication["published_date"] or (
            publication["concept_doi"] is not None
            and actual.get("conceptdoi") != publication["concept_doi"]
        ):
            raise ValueError("Publication date or concept DOI differs from the public record")


def main(argv: list[str] | None = None) -> int:
    """Extract, validate, bind, render, or prepare reviewed research result releases."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "command",
        choices=("sync", "validate", "build", "bind", "revise", "review-digest", "prepare-release"),
    )
    parser.add_argument(
        "--revise",
        action="store_true",
        help="append changed statement revisions; previous revisions stay immutable",
    )
    parser.add_argument(
        "--verify", action="store_true", help="rebuild Lean and compare fresh verification evidence"
    )
    parser.add_argument("--check-remote-reviews", action="store_true")
    parser.add_argument(
        "--base", help="Git ref used to protect previously assigned identities and revisions"
    )
    parser.add_argument("--id", help="permanent result ID (bind / review-digest)")
    parser.add_argument("--declaration", help="new fully qualified Lean name (bind)")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--release-version")
    parser.add_argument("--release-date")
    parser.add_argument(
        "--ids", help="comma-separated result IDs; default: all approved active results"
    )
    args = parser.parse_args(argv)
    try:
        catalogue, reviews, policy, publications = (
            load(ROOT, name) for name in ("catalogue", "reviews", "policy", "publications")
        )
        evidence = (
            extract(ROOT)
            if args.verify or args.command in {"sync", "bind", "revise", "prepare-release"}
            else None
        )
        if args.command == "sync":
            assert evidence is not None
            added = sync(ROOT, catalogue, evidence, revisions=args.revise)
            validate(ROOT, catalogue, reviews, policy, publications, evidence=evidence)
            write_json(ROOT / "registry/catalogue.json", catalogue)
            print(f"Registry: allocated {added} IDs; {len(catalogue['results'])} results.")
        elif args.command in {"bind", "revise"}:
            if not args.id or evidence is None:
                raise ValueError("bind/revise requires --id")
            record = next(r for r in catalogue["results"] if r["id"] == args.id)
            declaration = args.declaration or record["current_declaration"]
            if args.command == "bind" and not args.declaration:
                raise ValueError("bind requires --declaration")
            row = next(r for r in evidence["results"] if r["decl"] == declaration)
            if (
                row["statement_fingerprint"] != record["revisions"][-1]["statement_fingerprint"]
                and not args.revise
                and args.command != "revise"
            ):
                raise ValueError(
                    "Binding has a different statement; review it and use bind --revise"
                )
            if args.command == "revise" or args.revise:
                previous = record["revisions"][-1]
                record["revisions"].append(
                    revision(row, evidence, previous["version"] + 1, previous)
                )
            record["current_declaration"] = declaration
            if declaration not in record["bindings"]:
                record["bindings"].append(declaration)
            validate(ROOT, catalogue, reviews, policy, publications, evidence=evidence)
            write_json(ROOT / "registry/catalogue.json", catalogue)
        else:
            validate(ROOT, catalogue, reviews, policy, publications, evidence=evidence)
        if args.base:
            for name in ("catalogue", "reviews", "publications"):
                exists = subprocess.run(
                    ["git", "cat-file", "-e", f"{args.base}:registry/{name}.json"],
                    cwd=ROOT,
                    capture_output=True,
                    check=False,
                )
                if exists.returncode and name == "catalogue":
                    break  # First introduction of this infrastructure.
                if exists.returncode:
                    raise ValueError(f"Base history lacks {name}")
                old = json.loads(git(ROOT, "show", f"{args.base}:registry/{name}.json"))
                if name == "catalogue":
                    previous = old
                elif name == "reviews":
                    preserve_history(previous, catalogue, old)
                    if any(item not in reviews["reviews"] for item in old["reviews"]):
                        raise ValueError("Review audit history was removed or rewritten")
                elif any(item not in publications["publications"] for item in old["publications"]):
                    raise ValueError("Published DOI history was removed or rewritten")
        if args.check_remote_reviews or args.command == "prepare-release":
            verify_remote_reviews(ROOT, catalogue, reviews, publications)
        if args.command == "review-digest":
            record = next(r for r in catalogue["results"] if r["id"] == args.id)
            print(subject(record, record["revisions"][-1]))
        elif args.command in {"build", "prepare-release"}:
            if args.output is None:
                raise ValueError("Choose a fresh --output directory")
            from result_publication import build_catalogue, prepare_release  # noqa: PLC0415

            if args.command == "build":
                build_catalogue(
                    ROOT, args.output, catalogue, reviews, policy, publications=publications
                )
            else:
                if not args.release_version or not args.release_date:
                    raise ValueError("Supply an actual --release-version and --release-date")
                prepare_release(
                    ROOT,
                    args.output,
                    catalogue,
                    reviews,
                    policy,
                    publications=publications,
                    version=args.release_version,
                    date=args.release_date,
                    ids=set(args.ids.split(",")) if args.ids else None,
                )
        print("Registry validation passed.")
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        StopIteration,
        subprocess.CalledProcessError,
    ) as error:
        print(f"Result registry: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
