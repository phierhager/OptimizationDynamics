"""Exercise durable citations, real Git evidence, and approval and publication failure cases."""

import copy
import datetime as dt
import hashlib
import io
import json
import shutil
import subprocess
import time
import urllib.error
import urllib.request
import zipfile
from email.message import Message
from pathlib import Path

import pytest
import yaml  # type: ignore[import-untyped]

import publication_pipeline as pipeline
import result_registry as registry
import zenodo_results as zenodo_api
from bibtex import parse
from build_site import verify_project_links
from result_publication import (
    bibtex,
    build_catalogue,
    cff,
    citation_metadata,
    identifier,
    prepare_release,
    proof_url,
    theorem_page,
)
from result_registry import (
    ROOT,
    Json,
    digest,
    has_human_novelty_review,
    load,
    orcid_valid,
    preserve_history,
    readiness,
    schema_check,
    subject,
    sync,
    validate,
    verify_remote_reviews,
    write_json,
)

Candidate = tuple[Path, Json, Json, Json, Json, Json]


def commit(root: Path, message: str) -> str:
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Registry fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "-qm",
            message,
        ],
        cwd=root,
        check=True,
    )
    return registry.git(root, "rev-parse", "HEAD")


@pytest.fixture
def candidate(tmp_path: Path) -> Candidate:
    root = tmp_path / "source"
    (root / "OptimizationDynamics").mkdir(parents=True)
    (root / "docs").mkdir()
    shutil.copytree(ROOT / "registry/schemas", root / "registry/schemas")
    shutil.copytree(ROOT / "site", root / "site")
    (root / "scripts").mkdir()
    for helper in ("Results.lean", "verify_result_archive.py"):
        shutil.copyfile(ROOT / "scripts" / helper, root / "scripts" / helper)
    for name in ("catalogue", "reviews", "policy", "publications"):
        data = load(ROOT, name)
        if name == "catalogue":
            data["results"] = []
            data["repository"] = "https://github.com/example-researcher/OptimizationDynamics"
        elif name == "reviews":
            data["reviews"] = []
        elif name == "publications":
            data["publications"] = []
        elif name == "policy":
            data["reviewers"] = {key: ["example-researcher"] for key in data["reviewers"]}
        write_json(root / "registry" / f"{name}.json", data)
    (root / "docs/references.bib").write_text(
        "@misc{fixture2000, title={Fixture source}, author={Fixture}, year={2000}}\n"
    )
    (root / "LICENSE").write_text("Fixture license only\n")
    source = b"theorem test_result (n : Nat) : n = n := rfl\n"
    (root / "OptimizationDynamics/Test.lean").write_bytes(source)
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    sha = commit(root, "Fixture public theorem")
    row = {
        "decl": "OptimizationDynamics.test_result",
        "kind": "original",
        "note": "",
        "path": "OptimizationDynamics/Test.lean",
        "line": 1,
        "end_line": 1,
        "module": "OptimizationDynamics.Test",
        "docstring": "Every natural number equals itself.",
        "formal_statement": "∀ (n : Nat), n = n",
        "axioms": [],
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "statement_fingerprint": digest(["fixture-expression"]),
        "type_constants": [],
    }
    row.update(registry.semantic_signature(row, {}, []))
    evidence = {
        "commit": sha,
        "toolchain": "leanprover/lean4:v4.34.1",
        "format": "lean-expr-v1",
        "results": [row],
    }
    catalogue, reviews, policy, publications = (
        load(root, name) for name in ("catalogue", "reviews", "policy", "publications")
    )
    assert sync(root, catalogue, evidence) == 1
    return root, catalogue, reviews, policy, publications, evidence


def clear_metadata(catalogue: Json, reviews: Json) -> tuple[Json, Json]:
    record = catalogue["results"][0]
    rev = record["revisions"][0]
    rev.update(
        title="Fixture result",
        assumptions=["n is a natural number."],
        classification="new_result",
        authors=[
            {
                "given_names": "Fixture",
                "family_names": "Person",
                "orcid": None,
                "roles": ["mathematical-author", "formalizer"],
                "evidence": "Fixture-only explicit attribution.",
            }
        ],
        novelty={
            "assessment": "Fixture-only review; no real mathematical novelty claimed.",
            "literature": [],
            "searches": [
                {
                    "source": "Fixture index",
                    "query": "fixture query",
                    "date": "2000-01-01",
                    "url": "https://example.invalid/search",
                }
            ],
            "limitations": "Fixture metadata, never a real research publication.",
        },
    )
    for scope in ("novelty", "attribution"):
        reviews["reviews"].append(
            {
                "result_id": record["id"],
                "version": 1,
                "scope": scope,
                "decision": "approved",
                "reviewer": "example-researcher",
                "date": "2000-01-01",
                "subject_sha256": subject(record, rev),
                "reviewed_commit": rev["proof"]["commit"],
                "evidence": catalogue["repository"] + "/pull/1#pullrequestreview-1",
            }
        )
    return record, rev


def test_original_tag_does_not_establish_novelty_or_authorship(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record = catalogue["results"][0]
    rev = record["revisions"][0]
    assert rev["classification"] == "unassessed"
    assert rev["authors"] == []
    assert not has_human_novelty_review(record, rev, reviews, policy)
    assert {"authors", "assumptions"} <= set(readiness(rev, set()))
    assert rev["novelty"]["confidence"] == "unassessed"
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)


def test_rename_and_file_move_preserve_identity_and_immutable_proof(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    previous = copy.deepcopy(catalogue)
    record = catalogue["results"][0]
    old_url = proof_url(catalogue["repository"], record["revisions"][0])
    target = "OptimizationDynamics.renamed_result"
    record["bindings"].append(target)
    record["current_declaration"] = target
    (root / "OptimizationDynamics/Test.lean").rename(root / "OptimizationDynamics/Moved.lean")
    evidence["results"][0]["decl"] = target
    evidence["results"][0]["path"] = "OptimizationDynamics/Moved.lean"
    assert sync(root, catalogue, evidence) == 0
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    preserve_history(previous, catalogue, reviews)
    assert record["id"] == previous["results"][0]["id"]
    assert record["revisions"] == previous["results"][0]["revisions"]
    assert proof_url(catalogue["repository"], record["revisions"][0]) == old_url


def test_deprecated_provenance_alias_does_not_allocate_a_second_identity(
    candidate: Candidate,
) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record = catalogue["results"][0]
    old = record["current_declaration"]
    record["bindings"].append("OptimizationDynamics.new_name")
    record["current_declaration"] = "OptimizationDynamics.new_name"
    new = {**evidence["results"][0], "decl": record["current_declaration"]}
    evidence["results"].append(new)
    assert evidence["results"][0]["decl"] == old
    assert sync(root, catalogue, evidence) == 0
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)


def test_proposition_instance_keeps_source_identity_and_history(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    path = root / "OptimizationDynamics/Test.lean"
    source = b"instance test_complete : CompleteSpace Real := inferInstance\n"
    path.write_bytes(source)
    source_commit = commit(root, "Fixture named proposition instance")
    row = {
        **evidence["results"][0],
        "decl": "OptimizationDynamics.test_complete",
        "docstring": "The real numbers are complete.",
        "formal_statement": "CompleteSpace Real",
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "statement_fingerprint": digest("fixture-completeness-proposition"),
    }
    row.update(registry.semantic_signature(row, {}, []))
    instance_evidence = {**evidence, "commit": source_commit, "results": [row]}
    assert sync(root, catalogue, instance_evidence) == 1
    record = next(r for r in catalogue["results"] if r["current_declaration"] == row["decl"])
    assert record["introduced"]["commit"] == source_commit
    assert record["introduced"]["declaration_token"] == "test_complete"
    validate(root, catalogue, reviews, policy, publications)
    before = copy.deepcopy(catalogue)
    assert sync(root, catalogue, instance_evidence) == 0
    preserve_history(before, catalogue, reviews)
    validate(root, catalogue, reviews, policy, publications)


@pytest.mark.parametrize("keyword", ["theorem", "lemma", "instance"])
def test_introduction_excludes_narrative_and_earlier_comment_mentions(
    candidate: Candidate, keyword: str
) -> None:
    root, _, _, _, _, evidence = candidate
    path = root / "OptimizationDynamics/Test.lean"
    mentions = (
        "/- theorem actual_result : True := trivial\n"
        "   /- instance actual_result : CompleteSpace Real := inferInstance -/ -/\n"
        "-- lemma actual_result : True := trivial\n"
        'def narrative : String := "escaped \\" theorem actual_result : True"\n'
        'def rawNarrative : String := r##"bare " theorem actual_result : True"##\n'
        "def quote : Char := '\"'\n"
    )
    path.write_text(mentions)
    comment_commit = commit(root, "Fixture declaration mentions without a declaration")
    declaration = (
        "instance actual_result : CompleteSpace Real := inferInstance\n"
        if keyword == "instance"
        else f"{keyword} actual_result : True := trivial\n"
    )
    source = mentions + "/-- The theorem constructs a checked object. -/\n" + declaration
    path.write_text(source)
    source_commit = commit(root, "Fixture actual named declaration")
    row = {
        **evidence["results"][0],
        "decl": "OptimizationDynamics.actual_result",
        "line": len(mentions.splitlines()) + 1,
        "end_line": len(source.splitlines()),
    }
    first = registry.introduction(root, row)
    assert first["declaration_token"] == "actual_result"
    assert first["commit"] == source_commit != comment_commit
    assert len(registry.lean_declaration_code(source).splitlines()) == len(source.splitlines())


def test_statement_change_requires_new_revision_and_reviews(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = clear_metadata(catalogue, reviews)
    before = copy.deepcopy(catalogue)
    assert has_human_novelty_review(record, rev, reviews, policy)
    evidence["results"][0]["statement_fingerprint"] = digest("changed type")
    evidence["results"][0].update(registry.semantic_signature(evidence["results"][0], {}, []))
    with pytest.raises(ValueError, match="Statement changed"):
        sync(root, catalogue, evidence)
    sync(root, catalogue, evidence, revisions=True)
    assert record["revisions"][0] == before["results"][0]["revisions"][0]
    assert not has_human_novelty_review(record, record["revisions"][1], reviews, policy)
    preserve_history(before, catalogue, reviews)
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)


@pytest.mark.parametrize("mutation", ["delete", "proof", "statement", "introduction", "bindings"])
def test_history_rejects_rewrites(candidate: Candidate, mutation: str) -> None:
    _, catalogue, reviews, _, _, _ = candidate
    before = copy.deepcopy(catalogue)
    record = catalogue["results"][0]
    if mutation == "delete":
        catalogue["results"].clear()
    elif mutation == "proof":
        record["revisions"][0]["proof"]["commit"] = "a" * 40
    elif mutation == "statement":
        record["revisions"][0]["formal_statement"] = "False"
    elif mutation == "introduction":
        record["introduced"]["date"] = "2000-01-01"
    else:
        record["bindings"].clear()
    with pytest.raises(ValueError):
        preserve_history(before, catalogue, reviews)


def test_approved_metadata_cannot_be_silently_edited(candidate: Candidate) -> None:
    _, catalogue, reviews, policy, _, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    before = copy.deepcopy(catalogue)
    rev["assumptions"].append("An extra assumption")
    assert not has_human_novelty_review(record, rev, reviews, policy)
    with pytest.raises(ValueError, match="Approved revision"):
        preserve_history(before, catalogue, reviews)


@pytest.mark.parametrize(
    "mutation, message",
    [
        ("orcid", "ORCID"),
        ("axiom", "forbidden"),
        ("proof_hash", "source hash"),
        ("range", "proof range"),
        ("duplicate_id", "Duplicate identity"),
        ("unknown_field", "unknown"),
        ("unknown_reviewer", "configured reviewer"),
        ("unknown_bibliography", "bibliography"),
        ("forged_type", "differs from Lean"),
    ],
)
def test_validation_rejects_invalid_evidence(
    candidate: Candidate, mutation: str, message: str
) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = clear_metadata(catalogue, reviews)
    if mutation == "orcid":
        rev["authors"][0]["orcid"] = "https://orcid.org/0009-0009-9503-5090"
    elif mutation == "axiom":
        rev["proof"]["axioms"] = ["sorryAx"]
    elif mutation == "proof_hash":
        rev["proof"]["source_sha256"] = "0" * 64
    elif mutation == "range":
        rev["proof"]["end_line"] = 99999
    elif mutation == "duplicate_id":
        catalogue["results"].append(copy.deepcopy(record))
    elif mutation == "unknown_field":
        rev["journal"] = "Invented publication"
    elif mutation == "unknown_reviewer":
        reviews["reviews"][0]["reviewer"] = "unapproved-reviewer"
    elif mutation == "unknown_bibliography":
        rev["novelty"]["literature"] = [
            {
                "key": "unknown2000",
                "locator": "Theorem 1",
                "relationship": "extends",
                "comparison": "Fixture",
            }
        ]
    else:
        rev["formal_statement"] = "False"
    with pytest.raises(ValueError, match=message):
        validate(root, catalogue, reviews, policy, publications, evidence=evidence)


def test_optional_novelty_review_is_separate_from_attribution_and_citation(
    candidate: Candidate,
) -> None:
    _, catalogue, reviews, policy, _, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    one_review = {"reviews": reviews["reviews"][:1]}
    assert has_human_novelty_review(record, rev, one_review, policy)
    assert readiness(rev, set()) == []
    reviews["reviews"][0]["decision"] = "rejected"
    assert not has_human_novelty_review(record, rev, reviews, policy)
    assert registry.assurance(record, rev, reviews, policy) == "contested"
    assert readiness(rev, set()) == []


def test_orcid_checksums_and_nonfuture_dates() -> None:
    assert orcid_valid("https://orcid.org/0009-0009-9503-509X")
    assert not orcid_valid("https://orcid.org/0009-0009-9503-5090")
    with pytest.raises(ValueError):
        schema_check("2999-01-01", {"type": "string", "format": "date"})


def test_citations_have_independent_identity_and_no_fabricated_publication(
    candidate: Candidate,
) -> None:
    _, catalogue, reviews, policy, _, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    metadata = citation_metadata(catalogue["repository"], policy, record, rev, None)
    assert metadata["type"] == "document"
    assert metadata["id"].startswith("urn:uuid:")
    assert metadata["id"].endswith("#v1")
    assert "DOI" not in metadata and "issued" not in metadata
    text = bibtex(metadata, record, rev)
    (entry,) = parse(text)
    assert entry.type == "misc"
    assert not {"journal", "doi", "year"}.intersection(entry.fields)
    assert yaml.safe_load(cff(metadata, rev))["identifiers"][0]["value"] == identifier(record, rev)


def test_catalogue_links_escaping_search_and_approval_status(
    candidate: Candidate, tmp_path: Path
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record = catalogue["results"][0]
    record["revisions"][0]["statement"] = '</script><img src=x onerror="bad()">'
    draft = tmp_path / "draft-site"
    build_catalogue(root, draft, catalogue, reviews, policy, publications=publications)
    version_page = draft / record["id"] / "v1.html"
    assert "&lt;/script&gt;&lt;img" in version_page.read_text()
    assert not list(draft.rglob("*.cff"))
    assert json.loads((draft / "results.csl.json").read_text()) == []
    assert json.loads((draft / "search.json").read_text())[0]["status"] == "automated_assessment"
    clear_metadata(catalogue, reviews)
    final = tmp_path / "reviewed-site"
    build_catalogue(root, final, catalogue, reviews, policy, publications=publications)
    verify_project_links(final, {p.relative_to(final).as_posix() for p in final.rglob("*.html")})
    assert len(list(final.rglob("*.cff"))) == 1
    assert "application/ld+json" in (final / record["id"] / "v1.html").read_text()


def test_release_rejects_unreviewed_results(candidate: Candidate, tmp_path: Path) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    with pytest.raises(ValueError, match="No citation-ready"):
        prepare_release(
            root,
            tmp_path / "release",
            catalogue,
            reviews,
            policy,
            publications=publications,
            version="results-v1.0.0",
            date="2000-01-01",
        )
    assert not (tmp_path / "release").exists()


def test_research_release_is_reproducible_self_contained_and_publication_pending(
    candidate: Candidate, tmp_path: Path
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    write_json(root / "registry/catalogue.json", catalogue)
    write_json(root / "registry/reviews.json", reviews)
    commit(root, "Fixture approved metadata")
    first, second = tmp_path / "release1", tmp_path / "release2"
    for output in (first, second):
        prepare_release(
            root,
            output,
            catalogue,
            reviews,
            policy,
            publications=publications,
            version="results-v1.0.0",
            date="2000-01-01",
        )
    (a,) = first.glob("*.zip")
    (b,) = second.glob("*.zip")
    assert a.read_bytes() == b.read_bytes()
    manifest = json.loads((first / "manifest.json").read_text())
    assert manifest["results"][0]["archive_sha256"] == hashlib.sha256(a.read_bytes()).hexdigest()
    assert manifest["results"][0]["doi"] is None
    assert json.loads((first / "publication-approval.json").read_text())["decision"] == "pending"
    with zipfile.ZipFile(a) as archive:
        assert {
            "source.tar",
            "result.json",
            "citation.bib",
            ".zenodo.json",
            "reviews.json",
            "VERIFY.txt",
            "checksums.sha256",
        } <= set(archive.namelist())
        zenodo = json.loads(archive.read(".zenodo.json"))
        assert "doi" not in zenodo
        assert zenodo["upload_type"] == "publication" and zenodo["publication_type"] == "other"
        assert zenodo["keywords"][0] == record["id"]
        checksums = {
            name: checksum
            for checksum, name in (
                line.split("  ", 1)
                for line in archive.read("checksums.sha256").decode().splitlines()
            )
        }
        assert set(checksums) == set(archive.namelist()) - {"checksums.sha256"}
        assert all(
            hashlib.sha256(archive.read(name)).hexdigest() == sha for name, sha in checksums.items()
        )
        assert (
            json.loads(archive.read("result.json"))["revision"]["proof"]["commit"]
            == rev["proof"]["commit"]
        )


def test_remote_review_rejects_forged_review_author(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch
) -> None:
    root, catalogue, reviews, _, publications, _ = candidate
    clear_metadata(catalogue, reviews)
    monkeypatch.setattr(
        registry,
        "remote_json",
        lambda _: {"user": {"login": "someone-else"}, "state": "APPROVED", "commit_id": "0" * 40},
    )
    with pytest.raises(ValueError, match="actual GitHub review"):
        verify_remote_reviews(root, catalogue, reviews, publications)


def test_doi_requires_separate_publication_approval(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = clear_metadata(catalogue, reviews)
    publications["publications"] = [
        {
            "result_id": record["id"],
            "version": 1,
            "doi": "10.5281/zenodo.123",
            "concept_doi": "10.5281/zenodo.100",
            "record_url": "https://zenodo.org/records/123",
            "published_date": "2000-01-01",
            "archive_sha256": "0" * 64,
            "metadata_sha256": subject(record, rev),
        }
    ]
    with pytest.raises(ValueError, match="separate approval"):
        validate(root, catalogue, reviews, policy, publications, evidence=evidence)


@pytest.mark.parametrize("mutation", [None, "scope", "date", "subject"])
def test_remote_review_authenticates_scope_date_and_exact_committed_subject(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch, mutation: str | None
) -> None:
    root, catalogue, reviews, _, publications, _ = candidate
    clear_metadata(catalogue, reviews)
    write_json(root / "registry/catalogue.json", catalogue)
    reviewed_commit = commit(root, "Fixture metadata available for review")
    for review in reviews["reviews"]:
        review["reviewed_commit"] = reviewed_commit
    if mutation == "subject":
        reviews["reviews"][0]["subject_sha256"] = "0" * 64
    markers = "\n".join(
        f"Result-Registry-Review: {r['scope']} {r['result_id']} "
        f"v{r['version']} sha256:{r['subject_sha256']}"
        for r in reviews["reviews"]
    )
    actual = {
        "user": {"login": "example-researcher"},
        "state": "APPROVED",
        "commit_id": reviewed_commit,
        "body": markers,
        "submitted_at": "2000-01-01T10:00:00Z",
    }
    if mutation == "scope":
        actual["body"] = "An unrelated approving review."
    elif mutation == "date":
        actual["submitted_at"] = "2000-01-02T10:00:00Z"
    monkeypatch.setattr(registry, "remote_json", lambda _: actual)
    if mutation is None:
        verify_remote_reviews(root, catalogue, reviews, publications)
    else:
        with pytest.raises(ValueError):
            verify_remote_reviews(root, catalogue, reviews, publications)


def test_refactor_with_same_structural_type_keeps_the_old_proof_snapshot(
    candidate: Candidate,
) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    before = copy.deepcopy(catalogue)
    source = root / "OptimizationDynamics/Test.lean"
    source.write_text("theorem test_result (k : Nat) : k = k := rfl\n")
    evidence["commit"] = commit(root, "Fixture alpha-equivalent binder refactor")
    evidence["results"][0]["formal_statement"] = "∀ (k : Nat), k = k"
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    assert catalogue == before


def author_attested(catalogue: Json, reviews: Json) -> tuple[Json, Json]:
    record, rev = clear_metadata(catalogue, reviews)
    rev["authors"][0]["github"] = "example-researcher"
    reviews["reviews"] = []
    for scope in ("novelty", "attribution"):
        reviews["reviews"].append(
            {
                "result_id": record["id"],
                "version": rev["version"],
                "scope": scope,
                "authority": "author_attestation",
                "decision": "attested",
                "reviewer": "example-researcher",
                "date": "2000-01-01",
                "subject_sha256": subject(record, rev),
                "reviewed_commit": rev["proof"]["commit"],
                "evidence": catalogue["repository"] + "/pull/1#issuecomment-1",
                "attestation": "Fixture-only explicit author declaration: " + scope,
            }
        )
    return record, rev


def test_solo_author_attestation_is_citable_with_transparent_assurance(
    candidate: Candidate, tmp_path: Path
) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = author_attested(catalogue, reviews)
    policy["reviewers"]["novelty"] = []
    policy["reviewers"]["attribution"] = []
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    assert registry.assurance(record, rev, reviews, policy) == "author_attested"
    out = tmp_path / "attested"
    build_catalogue(root, out, catalogue, reviews, policy, publications=publications)
    page = (out / record["id"] / "v1.html").read_text()
    assert "author&#x27;s novelty opinion recorded" in page
    assert "Fixture-only explicit author declaration" in page
    assert reviews["reviews"][0]["evidence"] in page
    metadata = json.loads((out / record["id"] / "v1.csl.json").read_text())
    assert "author_attested" in metadata["note"]
    assert "author_attested" in (out / record["id"] / "v1.cff").read_text()


def test_author_cannot_be_misrepresented_as_independent_reviewer(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    rev["authors"][0]["github"] = "example-researcher"
    for review in reviews["reviews"]:
        review["subject_sha256"] = subject(record, rev)
    assert registry.assurance(record, rev, reviews, policy) == "automated_assessment"
    with pytest.raises(ValueError, match="disclosed as author attestation"):
        validate(root, catalogue, reviews, policy, publications)


@pytest.mark.parametrize(
    "mutation", ["wrong_role", "empty_text", "wrong_evidence", "wrong_decision"]
)
def test_author_attestation_requires_explicit_credited_author(
    candidate: Candidate, mutation: str
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    _, rev = author_attested(catalogue, reviews)
    if mutation == "wrong_role":
        rev["authors"][0]["roles"] = ["formalizer"]
    elif mutation == "empty_text":
        reviews["reviews"][0]["attestation"] = " "
    elif mutation == "wrong_evidence":
        reviews["reviews"][0]["evidence"] = catalogue["repository"] + "/pull/1#pullrequestreview-1"
    else:
        reviews["reviews"][0]["decision"] = "approved"
    with pytest.raises(ValueError):
        validate(root, catalogue, reviews, policy, publications)


def test_attestation_withdrawal_and_metadata_changes_invalidate_clearance(
    candidate: Candidate,
) -> None:
    _, catalogue, reviews, policy, _, _ = candidate
    record, rev = author_attested(catalogue, reviews)
    before = copy.deepcopy(catalogue)
    assert has_human_novelty_review(record, rev, reviews, policy)
    reviews["reviews"].append(
        {
            **reviews["reviews"][0],
            "decision": "withdrawn",
            "evidence": catalogue["repository"] + "/pull/1#issuecomment-2",
        }
    )
    assert not has_human_novelty_review(record, rev, reviews, policy)
    reviews["reviews"].pop()
    rev["title"] += " changed"
    assert not has_human_novelty_review(record, rev, reviews, policy)
    with pytest.raises(ValueError, match="Approved revision"):
        preserve_history(before, catalogue, reviews)


@pytest.mark.parametrize("mutation", [None, "actor", "text", "marker", "url", "date", "subject"])
def test_authenticate_actual_author_comment(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch, mutation: str | None
) -> None:
    root, catalogue, reviews, _, publications, _ = candidate
    author_attested(catalogue, reviews)
    write_json(root / "registry/catalogue.json", catalogue)
    sha = commit(root, "Fixture exact subject for author attestation")
    for review in reviews["reviews"]:
        review["reviewed_commit"] = sha
    body = "\n".join(
        r["attestation"]
        + "\n"
        + f"Result-Registry-Attestation: {r['scope']} {r['result_id']} "
        + f"v1 sha256:{r['subject_sha256']}"
        for r in reviews["reviews"]
    )
    actual = {
        "user": {"login": "example-researcher"},
        "html_url": reviews["reviews"][0]["evidence"],
        "body": body,
        "created_at": "2000-01-01T10:00:00Z",
    }
    if mutation == "actor":
        actual["user"] = {"login": "impostor"}
    elif mutation == "text":
        actual["body"] = body.replace("Fixture-only", "Something else")
    elif mutation == "marker":
        actual["body"] = body.replace(
            "Result-Registry-Attestation:", "A general approving comment:"
        )
    elif mutation == "url":
        actual["html_url"] = catalogue["repository"] + "/pull/2#issuecomment-1"
    elif mutation == "date":
        actual["created_at"] = "2000-01-02T10:00:00Z"
    elif mutation == "subject":
        reviews["reviews"][0]["subject_sha256"] = "0" * 64
        actual["body"] = body.replace(
            subject(catalogue["results"][0], catalogue["results"][0]["revisions"][0]), "0" * 64
        )
    monkeypatch.setattr(registry, "remote_json", lambda _: actual)
    if mutation is None:
        assert verify_remote_reviews(root, catalogue, reviews, publications) == []
    else:
        with pytest.raises(ValueError):
            verify_remote_reviews(root, catalogue, reviews, publications)


def test_reachable_definition_and_upstream_changes_require_new_revision(
    candidate: Candidate,
) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record = catalogue["results"][0]
    row = evidence["results"][0]
    row["type_constants"] = ["OptimizationDynamics.outer"]
    graph = {
        "OptimizationDynamics.outer": {
            "fingerprint": digest("outer body"),
            "dependencies": ["OptimizationDynamics.inner"],
        },
        "OptimizationDynamics.inner": {
            "fingerprint": digest("old inner body"),
            "dependencies": ["OptimizationDynamics.outer"],
        },
        "OptimizationDynamics.unrelated": {"fingerprint": digest("irrelevant"), "dependencies": []},
    }
    pins = [
        {
            "package": "mathlib",
            "url": "https://github.com/leanprover-community/mathlib4",
            "commit": "a" * 40,
        }
    ]
    row.update(registry.semantic_signature(row, graph, pins))
    sync(root, catalogue, evidence, revisions=True)
    bare_type = row["statement_fingerprint"]
    graph["OptimizationDynamics.unrelated"]["fingerprint"] = digest("irrelevant edit")
    assert (
        registry.semantic_signature(row, graph, pins)["semantic_fingerprint"]
        == row["semantic_fingerprint"]
    )
    graph["OptimizationDynamics.inner"]["fingerprint"] = digest("new inner body")
    row.update(registry.semantic_signature(row, graph, pins))
    assert row["statement_fingerprint"] == bare_type
    with pytest.raises(ValueError, match="semantics"):
        validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    with pytest.raises(ValueError, match="Statement changed"):
        sync(root, catalogue, evidence)
    sync(root, catalogue, evidence, revisions=True)
    assert len(record["revisions"]) == 3
    pins[0]["commit"] = "b" * 40
    assert (
        registry.semantic_signature(row, graph, pins)["semantic_fingerprint"]
        != row["semantic_fingerprint"]
    )
    del graph["OptimizationDynamics.inner"]
    with pytest.raises(ValueError, match="Incomplete"):
        registry.semantic_signature(row, graph, pins)


class ArchiveResponse(io.BytesIO):
    def __init__(self, content: bytes, url: str) -> None:
        super().__init__(content)
        self.url = url

    def geturl(self) -> str:
        return self.url


@pytest.mark.parametrize(
    "mutation", [None, "truncated", "oversized", "redirect", "origin", "port", "size_type"]
)
def test_deposited_archive_hash_uses_actual_bounded_bytes(
    monkeypatch: pytest.MonkeyPatch, mutation: str | None
) -> None:
    content = b"actual archive bytes"
    url = "https://zenodo.org/api/records/123/files/test.zip/content"
    final = url
    size: int = len(content)
    if mutation == "truncated":
        size += 1
    elif mutation == "oversized":
        size -= 1
    elif mutation == "redirect":
        final = "https://elsewhere.invalid/file.zip"
    elif mutation == "origin":
        url = "http://zenodo.org/file.zip"
    elif mutation == "port":
        url = "https://zenodo.org:444/file.zip"
    elif mutation == "size_type":
        size = True
    monkeypatch.setattr(
        urllib.request, "urlopen", lambda *args, **kwargs: ArchiveResponse(content, final)
    )
    if mutation is None:
        assert registry.archive_sha256(url, size) == hashlib.sha256(content).hexdigest()
    else:
        with pytest.raises(ValueError):
            registry.archive_sha256(url, size)


def flaky_urlopen(
    monkeypatch: pytest.MonkeyPatch, failures: list[Exception], response: object
) -> list[float]:
    """Make urlopen raise each failure in turn and then answer; return the requested timeouts."""
    timeouts: list[float] = []

    def urlopen(request: urllib.request.Request, timeout: float) -> object:
        timeouts.append(timeout)
        if failures:
            raise failures.pop(0)
        return response

    monkeypatch.setattr(urllib.request, "urlopen", urlopen)
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    return timeouts


def test_remote_reads_survive_slow_or_briefly_failing_services(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    url = "https://zenodo.org/api/records/123"
    server_error = urllib.error.HTTPError(url, 503, "Unavailable", Message(), None)
    timeouts = flaky_urlopen(
        monkeypatch, [TimeoutError("The read operation timed out"), server_error], io.BytesIO(b"{}")
    )
    assert registry.remote_json(url) == {}
    assert timeouts == [registry.TIMEOUT] * 3

    content = b"actual archive bytes"
    flaky_urlopen(monkeypatch, [TimeoutError()], ArchiveResponse(content, url))
    assert registry.archive_sha256(url, len(content)) == hashlib.sha256(content).hexdigest()


@pytest.mark.parametrize("persistent", [True, False])
def test_remote_reads_fail_on_missing_records_and_persistent_outages(
    monkeypatch: pytest.MonkeyPatch, persistent: bool
) -> None:
    url = "https://zenodo.org/api/records/123"
    failure = (
        TimeoutError("The read operation timed out")
        if persistent
        else urllib.error.HTTPError(url, 404, "Not Found", Message(), None)
    )
    timeouts = flaky_urlopen(monkeypatch, [failure] * 10, io.BytesIO(b"{}"))
    with pytest.raises(OSError):
        registry.remote_json(url)
    assert len(timeouts) == (3 if persistent else 1)


def published_fixture(record: Json, rev: Json) -> tuple[Json, Json]:
    publication = {
        "result_id": record["id"],
        "version": 1,
        "doi": "10.5281/zenodo.123",
        "concept_doi": "10.5281/zenodo.100",
        "record_url": "https://zenodo.org/records/123",
        "published_date": "2000-01-01",
        "archive_sha256": digest("fixture bytes"),
        "metadata_sha256": subject(record, rev),
    }
    public = {
        "doi": publication["doi"],
        "conceptdoi": publication["concept_doi"],
        "metadata": {
            "keywords": [record["id"]],
            "version": "1",
            "title": rev["title"],
            "description": publication["metadata_sha256"],
            "publication_date": "2000-01-01",
            "creators": [
                {
                    "name": a["family_names"] + ", " + a["given_names"],
                    **({"orcid": a["orcid"]} if a["orcid"] else {}),
                }
                for a in rev["authors"]
            ],
        },
        "files": [
            {
                "key": record["id"] + "-v1.zip",
                "size": 100,
                "links": {"content": "https://zenodo.org/records/123/files/fixture.zip/content"},
            }
        ],
    }
    return publication, public


def test_correct_zenodo_metadata_cannot_conceal_wrong_archive(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    reviews["reviews"] = []
    publication, actual = published_fixture(record, rev)
    publications["publications"].append(publication)
    monkeypatch.setattr(
        registry, "resolve_public_doi", lambda *args: "https://zenodo.org/doi/fixture"
    )
    monkeypatch.setattr(registry, "remote_json", lambda _: actual)
    monkeypatch.setattr(registry, "archive_sha256", lambda *args: "0" * 64)
    with pytest.raises(ValueError, match="archive bytes"):
        verify_remote_reviews(root, catalogue, reviews, publications)
    monkeypatch.setattr(registry, "archive_sha256", lambda *args: publication["archive_sha256"])
    report = verify_remote_reviews(root, catalogue, reviews, publications)
    assert report[0]["status"] == "published-archive-verified"
    _, _ = clear_metadata(catalogue, reviews)
    without = theorem_page(
        catalogue["repository"],
        policy,
        record,
        rev,
        reviews,
        publications=publications,
        bibliography=set(),
    )
    assert "has not been performed" in without
    with_report = theorem_page(
        catalogue["repository"],
        policy,
        record,
        rev,
        reviews,
        publications=publications,
        bibliography=set(),
        verification=report[0],
    )
    assert "Deposited archive bytes independently verified" in with_report


class FakeZenodo(zenodo_api.ZenodoClient):
    def __init__(self) -> None:
        super().__init__("fixture-only-secret", publisher="example-researcher", account_id=456)
        self.calls: list[tuple[str, str]] = []
        self.content = b""
        self.corrupt_bytes = False
        self.public_owner = 456
        self.new_id = 123
        self.draft: Json = {
            "id": 123,
            "owner": 456,
            "submitted": False,
            "metadata": {},
            "files": [],
            "links": {
                "bucket": "https://zenodo.org/api/files/fixture-bucket",
                "html": "https://zenodo.org/deposit/123",
            },
        }

    def request(
        self,
        path: str,
        *,
        method: str = "GET",
        payload: Json | None = None,
        content: bytes | None = None,
    ) -> Json:
        self.calls.append((method, path))
        if method == "POST" and path == "deposit/depositions":
            self.draft["id"] = self.new_id
        if method == "POST" and path.endswith("/actions/newversion"):
            self.draft["id"] = 124
            self.draft["submitted"] = False
            return {"links": {"latest_draft": "https://zenodo.org/api/deposit/depositions/124"}}
        if method == "DELETE":
            self.draft["files"] = []
        elif method == "POST" and path.endswith("/actions/publish"):
            self.draft["submitted"] = True
        elif method == "PUT" and content is not None:
            self.content = content
            self.draft["files"] = [
                {
                    "filename": path.rsplit("/", 1)[1],
                    "filesize": len(content),
                    "links": {"download": path},
                }
            ]
        elif method == "PUT" and payload is not None:
            self.draft["metadata"] = copy.deepcopy(payload["metadata"])
            self.draft["metadata"]["prereserve_doi"] = {"doi": f"10.5281/zenodo.{self.draft['id']}"}
        if path.startswith("records/"):
            return {
                "doi": f"10.5281/zenodo.{self.draft['id']}",
                "conceptdoi": "10.5281/zenodo.100",
                "owners": [{"id": self.public_owner}],
                "links": {"self_html": f"https://zenodo.org/records/{self.draft['id']}"},
                "metadata": copy.deepcopy(self.draft["metadata"]),
            }
        return copy.deepcopy(self.draft)

    def matching_deposits(self, identifier: str, metadata_hash: str) -> list[Json]:
        return []

    def uploaded_sha256(self, url: str, size: int) -> str:
        self.calls.append(("DOWNLOAD", url))
        assert size == len(self.content)
        return "0" * 64 if self.corrupt_bytes else hashlib.sha256(self.content).hexdigest()


def prepared_attested_release(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[Path, Json, Json, Json, Json, FakeZenodo]:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = author_attested(catalogue, reviews)
    write_json(root / "registry/catalogue.json", catalogue)
    write_json(root / "registry/reviews.json", reviews)
    commit(root, "Fixture attested research metadata")
    release = tmp_path / "attested-release"
    prepare_release(
        root,
        release,
        catalogue,
        reviews,
        policy,
        publications=publications,
        version="results-v1.0.0",
        date="2000-01-01",
    )
    monkeypatch.setattr(zenodo_api, "verify_remote_reviews", lambda *args: [])
    monkeypatch.setattr(pipeline, "reconcile_publications", lambda *args: 0)
    return release, record, rev, reviews, policy, FakeZenodo()


def authorize_intent(root: Path, intent: Json, reviews: Json) -> None:
    reviews["reviews"].append(
        {
            **reviews["reviews"][0],
            "scope": "doi_publication",
            "subject_sha256": digest(intent),
            "attestation": "Fixture explicit permission to publish the exact DOI and archive.",
            "evidence": "https://github.com/example-researcher/OptimizationDynamics/pull/1#issuecomment-2",
        }
    )
    write_json(root / "registry/reviews.json", reviews)


def test_zenodo_lifecycle_reserves_real_draft_doi_and_requires_separate_approval(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, rev, reviews, policy, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    assert intent["reserved_doi"] == "10.5281/zenodo.123"
    assert intent["archive_sha256"] == hashlib.sha256(client.content).hexdigest()
    assert any(method == "DOWNLOAD" for method, _ in client.calls)
    assert zenodo_api.stage_release(root, release, record["id"], client) == intent
    assert (
        sum(method == "POST" and path == "deposit/depositions" for method, path in client.calls)
        == 1
    )
    with pytest.raises(ValueError, match="Explicit human approval"):
        zenodo_api.publish_intent(root, digest(intent), client)
    assert not client.draft["submitted"]
    authorize_intent(root, intent, reviews)
    publication = zenodo_api.publish_intent(root, digest(intent), client)
    assert client.draft["submitted"]
    assert publication["intent_sha256"] == digest(intent)
    assert publication["doi"] == intent["reserved_doi"]
    assert load(root, "publications")["publications"] == [publication]
    zenodo_api.publish_intent(root, digest(intent), client)
    assert sum(path.endswith("/actions/publish") for _, path in client.calls) == 1
    assert registry.publication_authorized(rev, reviews, policy, record["id"], digest(intent))
    assert not registry.publication_authorized(rev, reviews, policy, record["id"], "0" * 64)


@pytest.mark.parametrize("mutation", ["metadata", "bytes", "extra_file"])
def test_zenodo_rechecks_private_draft_after_publication_approval(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, mutation: str
) -> None:
    root = candidate[0]
    release, record, _, reviews, _, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    authorize_intent(root, intent, reviews)
    if mutation == "metadata":
        client.draft["metadata"]["title"] = "Changed after approval"
    elif mutation == "bytes":
        client.corrupt_bytes = True
    else:
        client.draft["files"].append({"filename": "unexpected.zip"})
    with pytest.raises(ValueError):
        zenodo_api.publish_intent(root, digest(intent), client)
    assert not client.draft["submitted"]
    assert not any(path.endswith("/actions/publish") for _, path in client.calls)


def test_staging_recovers_the_same_private_draft_after_checksum_failure(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    client.corrupt_bytes = True
    with pytest.raises(ValueError, match="staged archive bytes"):
        zenodo_api.stage_release(root, release, record["id"], client)
    assert (release / (record["id"] + "-stage-receipt.json")).is_file()
    assert registry.load_intents(root)["intents"] == []
    client.corrupt_bytes = False
    zenodo_api.stage_release(root, release, record["id"], client)
    assert (
        sum(method == "POST" and path == "deposit/depositions" for method, path in client.calls)
        == 1
    )


def test_tampered_release_metadata_is_rejected_before_creating_a_draft(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    metadata_path = release / (record["id"] + "-zenodo.json")
    metadata = json.loads(metadata_path.read_text())
    metadata["creators"] = [{"name": "Invented author"}]
    write_json(metadata_path, metadata)
    with pytest.raises(ValueError, match="recorded research object"):
        zenodo_api.stage_release(root, release, record["id"], client)
    assert client.calls == []


@pytest.mark.parametrize(
    "url",
    [
        "http://zenodo.org/api/records",
        "https://zenodo.org.evil.invalid/api",
        "//elsewhere.invalid/api",
        "https://zenodo.org:444/api",
        "https://user@zenodo.org/api",
    ],
)
def test_zenodo_credentials_are_restricted_to_production_https_origin(url: str) -> None:
    with pytest.raises(ValueError, match="intended HTTPS origin"):
        zenodo_api.ZenodoClient.target(url)


def test_zenodo_error_redacts_the_access_token(monkeypatch: pytest.MonkeyPatch) -> None:
    client = zenodo_api.ZenodoClient("fixture-private-token")

    def rejected(*args: object, **kwargs: object) -> None:
        raise urllib.error.HTTPError(
            "https://zenodo.org/api/test",
            400,
            "bad request",
            Message(),
            io.BytesIO(b"request failed: fixture-private-token"),
        )

    monkeypatch.setattr(client.opener, "open", rejected)
    with pytest.raises(ValueError, match=r"HTTP 400: request failed: \[redacted\]") as caught:
        client.request("test")
    assert "fixture-private-token" not in str(caught.value)
    with pytest.raises(ValueError, match="no credential was forwarded"):
        zenodo_api.NoCredentialRedirect().redirect_request()


def test_citation_and_archiving_need_no_novelty_certification(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    rev["authors"][0]["github"] = "example-researcher"
    rev["classification"] = "unassessed"
    rev["novelty"].update(
        confidence="low",
        assessment_method="Automated fixture assessment, not human certification",
        potential_contribution="Uncertain extension; may be routine.",
    )
    reviews["reviews"] = []
    assert readiness(rev, set()) == []
    assert not has_human_novelty_review(record, rev, reviews, policy)
    write_json(root / "registry/catalogue.json", catalogue)
    write_json(root / "registry/reviews.json", reviews)
    commit(root, "Fixture verified result with uncertain novelty")
    release = tmp_path / "uncertain-release"
    prepare_release(
        root,
        release,
        catalogue,
        reviews,
        policy,
        publications=publications,
        version="results-v1.0.0",
        date="2000-01-01",
    )
    monkeypatch.setattr(zenodo_api, "verify_remote_reviews", lambda *args: [])
    client = FakeZenodo()
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    with pytest.raises(ValueError, match="Explicit human approval"):
        zenodo_api.publish_intent(root, digest(intent), client)
    reviews["reviews"] = [
        {
            "result_id": record["id"],
            "version": rev["version"],
            "scope": "doi_publication",
            "authority": "publication_approval",
            "decision": "approved",
            "reviewer": "example-researcher",
            "date": "2000-01-01",
            "subject_sha256": digest(intent),
            "reviewed_commit": rev["proof"]["commit"],
            "evidence": catalogue["repository"] + "/pull/1#issuecomment-2",
            "attestation": "Approve archival publication and attribution of this exact archive; "
            "no novelty certification.",
        }
    ]
    write_json(root / "registry/reviews.json", reviews)
    publication = zenodo_api.publish_intent(root, digest(intent), client)
    assert publication["doi"] == intent["reserved_doi"]
    assert registry.assurance(record, rev, reviews, policy) == "automated_assessment"
    output = tmp_path / "uncertain-catalogue"
    build_catalogue(
        root,
        output,
        catalogue,
        reviews,
        policy,
        publications={"schema_version": 1, "publications": [publication]},
    )
    assert (output / record["id"] / "v1.bib").exists()
    page = (output / record["id"] / "v1.html").read_text()
    assert "no human novelty review" in page
    assert "Confidence: <strong>low</strong>" in page
    assert "no novelty certification" in page
    indexed = json.loads((output / "search.json").read_text())[0]
    assert indexed["doi"] == publication["doi"]
    assert publication["doi"] in indexed["text"]
    exported = json.loads((output / record["id"] / "v1.json").read_text())
    assert exported["publication"] == publication


def test_citable_revision_is_frozen_without_a_novelty_review(candidate: Candidate) -> None:
    _, catalogue, reviews, _, _, _ = candidate
    _, rev = clear_metadata(catalogue, reviews)
    reviews["reviews"] = []
    before = copy.deepcopy(catalogue)
    rev["statement"] += " a silent edit"
    with pytest.raises(ValueError, match="citation-ready"):
        preserve_history(before, catalogue, reviews)


def test_automated_metadata_prepares_hypotheses_and_uncertainty_without_authorship(
    candidate: Candidate,
) -> None:
    root, catalogue, _, _, _, evidence = candidate
    row = evidence["results"][0]
    row["parameters"] = [{"role": "parameter", "name": "n", "type": "Nat"}]
    row["conclusion"] = "n = n"
    rev = catalogue["results"][0]["revisions"][0]
    registry.prepare_metadata(catalogue["repository"], rev, row)
    assert rev["assumptions"] == ["Parameter n: Nat"]
    assert rev["readable_metadata"]["source"] == "automated"
    assert rev["authors"] == []
    assert "not evidence" in rev["novelty"]["assessment"]
    assert "No external literature search" in rev["novelty"]["limitations"]
    assert rev["novelty"]["confidence"] == "unassessed"
    before = copy.deepcopy(catalogue)
    sync(root, catalogue, evidence)
    assert catalogue == before


@pytest.mark.parametrize("other_owner", [False, True])
def test_zenodo_new_revision_uses_same_concept_and_only_edits_new_private_draft(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, other_owner: bool
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = author_attested(catalogue, reviews)
    previous, _ = published_fixture(record, rev)
    publications["publications"] = [previous]
    reviews["reviews"].append(
        {**reviews["reviews"][0], "scope": "doi_publication", "subject_sha256": digest(previous)}
    )
    new = copy.deepcopy(rev)
    new["version"] = 2
    record["revisions"].append(new)
    for scope in ("novelty", "attribution"):
        reviews["reviews"].append(
            {
                **reviews["reviews"][0],
                "scope": scope,
                "version": 2,
                "subject_sha256": subject(record, new),
            }
        )
    for name, value in [
        ("catalogue", catalogue),
        ("reviews", reviews),
        ("publications", publications),
    ]:
        write_json(root / "registry" / (name + ".json"), value)
    commit(root, "Fixture second revision of published result")
    release = tmp_path / "version2-release"
    prepare_release(
        root,
        release,
        catalogue,
        reviews,
        policy,
        publications=publications,
        version="results-v1.1.0",
        date="2000-01-01",
    )
    monkeypatch.setattr(zenodo_api, "verify_remote_reviews", lambda *args: [])
    client = FakeZenodo()
    if other_owner:
        client.public_owner = 999
        client.new_id = 125
    else:
        client.draft["files"] = [{"id": "inherited", "filename": record["id"] + "-v1.zip"}]
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    if other_owner:
        assert intent["reserved_doi"] == "10.5281/zenodo.125"
        assert not any(path.endswith("/actions/newversion") for _, path in client.calls)
        assert {
            "identifier": previous["doi"],
            "relation": "isNewVersionOf",
            "scheme": "doi",
        } in client.draft["metadata"]["related_identifiers"]
    else:
        assert intent["reserved_doi"] == "10.5281/zenodo.124"
        assert ("POST", "deposit/depositions/123/actions/newversion") in client.calls
        assert ("DELETE", "deposit/depositions/124/files/inherited") in client.calls
    assert not any(
        method == "DELETE" and path.startswith("deposit/depositions/123/")
        for method, path in client.calls
    )
    assert len(client.draft["files"]) == 1
    assert client.draft["files"][0]["filename"].endswith("-v2.zip")


@pytest.mark.parametrize("mutation", [None, "actor", "marker", "text", "intent"])
def test_authenticate_publication_and_attribution_consent_without_novelty_review(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch, mutation: str | None
) -> None:
    root, catalogue, reviews, _, publications, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    rev["authors"][0]["github"] = "example-researcher"
    intent = {
        "result_id": record["id"],
        "version": 1,
        "deposition_id": 123,
        "reserved_doi": "10.5281/zenodo.123",
        "deposit_url": "https://zenodo.org/deposit/123",
        "archive_filename": record["id"] + "-v1.zip",
        "archive_sha256": "a" * 64,
        "metadata_sha256": subject(record, rev),
        "deposition_metadata_sha256": "b" * 64,
        "source_commit": rev["proof"]["commit"],
        "prepared_date": "2000-01-01",
    }
    write_json(
        root / "registry/publication-intents.json", {"schema_version": 1, "intents": [intent]}
    )
    write_json(root / "registry/catalogue.json", catalogue)
    sha = commit(root, "Fixture concrete draft ready for final consent")
    text = "Approve this exact archive and attribution; I do not certify mathematical novelty."
    review = {
        "result_id": record["id"],
        "version": 1,
        "scope": "doi_publication",
        "authority": "publication_approval",
        "decision": "approved",
        "reviewer": "example-researcher",
        "date": "2000-01-01",
        "subject_sha256": digest(intent),
        "reviewed_commit": sha,
        "evidence": catalogue["repository"] + "/pull/1#issuecomment-2",
        "attestation": text,
    }
    reviews["reviews"] = [review]
    body = (
        text
        + "\n"
        + f"Result-Registry-Publication-Approval: doi_publication {record['id']} "
        + f"v1 sha256:{digest(intent)}"
    )
    actual = {
        "user": {"login": "example-researcher"},
        "body": body,
        "created_at": "2000-01-01T10:00:00Z",
        "html_url": review["evidence"],
    }
    if mutation == "actor":
        actual["user"] = {"login": "someone-else"}
    elif mutation == "marker":
        actual["body"] = text
    elif mutation == "text":
        actual["body"] = body.replace("Approve", "Not the exact approval")
    elif mutation == "intent":
        intent["archive_sha256"] = "c" * 64
        write_json(
            root / "registry/publication-intents.json", {"schema_version": 1, "intents": [intent]}
        )
        review["subject_sha256"] = digest(intent)
        actual["body"] = (
            text
            + "\n"
            + f"Result-Registry-Publication-Approval: doi_publication {record['id']} "
            + f"v1 sha256:{digest(intent)}"
        )
    monkeypatch.setattr(registry, "remote_json", lambda _: actual)
    if mutation is None:
        assert verify_remote_reviews(root, catalogue, reviews, publications) == []
    else:
        with pytest.raises((ValueError, StopIteration, subprocess.CalledProcessError)):
            verify_remote_reviews(root, catalogue, reviews, publications)


def test_optional_author_opinion_can_disclose_unassessed_novelty(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = author_attested(catalogue, reviews)
    rev["classification"] = "unassessed"
    for review in reviews["reviews"]:
        review["subject_sha256"] = subject(record, rev)
    validate(root, catalogue, reviews, policy, publications)
    assert registry.assurance(record, rev, reviews, policy) == "author_attested"
    assert readiness(rev, set()) == []


def test_automated_novelty_confidence_has_no_review_ceiling(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = clear_metadata(catalogue, reviews)
    reviews["reviews"] = []
    rev["readable_metadata"] = {
        "source": "automated",
        "method": "Compiled statement rendering",
        "limitations": "Formal type is authoritative.",
    }
    rev["novelty"].update(confidence="high", assessment_method="Automated full-text comparison")
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    assert registry.assurance(record, rev, reviews, policy) == "automated_assessment"
    page = theorem_page(
        catalogue["repository"],
        policy,
        record,
        rev,
        reviews,
        publications=publications,
        bibliography={"fixture2000"},
    )
    assert "<strong>high</strong>" in page
    assert not readiness(rev, {"fixture2000"})


def test_scholarly_projection_preserves_archival_hash_and_rejects_rewrites(
    candidate: Candidate,
) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    reviews["reviews"] = []
    write_json(root / "registry/catalogue.json", catalogue)
    source_commit = commit(root, "Fixture scholarly metadata")
    previous = copy.deepcopy(catalogue)
    original_hash = subject(record, rev)
    public = registry.scholarly_revision(rev)
    public["metadata_origin"] = {"commit": source_commit, "subject_sha256": original_hash}
    record["revisions"][0] = public
    validate(root, catalogue, reviews, policy, publications)
    preserve_history(previous, catalogue, reviews)
    assert subject(record, public) == original_hash
    for field in ("statement", "title", "classification"):
        changed = copy.deepcopy(catalogue)
        changed["results"][0]["revisions"][0][field] += " altered"
        with pytest.raises(ValueError):
            validate(root, changed, reviews, policy, publications)
    public["authors"][0]["family_names"] = "Other"
    with pytest.raises(ValueError, match="metadata origin"):
        validate(root, catalogue, reviews, policy, publications)


def test_lost_staging_receipt_recovers_draft_without_duplicate_deposit(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    write_json(root / "registry/publication-intents.json", {"schema_version": 1, "intents": []})
    (release / f"{record['id']}-stage-receipt.json").unlink()
    monkeypatch.setattr(client, "matching_deposits", lambda *args: [copy.deepcopy(client.draft)])
    assert zenodo_api.stage_release(root, release, record["id"], client) == intent
    assert (
        sum(method == "POST" and path == "deposit/depositions" for method, path in client.calls)
        == 1
    )
    write_json(root / "registry/publication-intents.json", {"schema_version": 1, "intents": []})
    (release / f"{record['id']}-stage-receipt.json").unlink()
    monkeypatch.setattr(client, "matching_deposits", lambda *args: [client.draft, client.draft])
    with pytest.raises(ValueError, match="Multiple deposits"):
        zenodo_api.stage_release(root, release, record["id"], client)


def test_publication_pipeline_reconciles_lost_publish_response_and_retry(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, reviews, _, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    authorize_intent(root, intent, reviews)
    monkeypatch.setattr(pipeline, "verify_remote_reviews", lambda *args: [])
    monkeypatch.setattr(time, "sleep", lambda seconds: None)
    original_request = client.request

    def lose_response(
        path: str, *, method: str = "GET", payload: Json | None = None, content: bytes | None = None
    ) -> Json:
        result = original_request(path, method=method, payload=payload, content=content)
        if path.endswith("/actions/publish"):
            raise OSError("Fixture lost response after remote publication")
        return result

    monkeypatch.setattr(client, "request", lose_response)
    status = pipeline.reconcile(
        root, client=client, output=tmp_path / "catalogue", status_path=tmp_path / "status.json"
    )
    assert status["results"][0]["state"] == "published_archive_verified"
    assert len(load(root, "publications")["publications"]) == 1
    pipeline.reconcile(
        root, client=None, output=tmp_path / "catalogue-retry", status_path=tmp_path / "status.json"
    )
    assert sum(path.endswith("/actions/publish") for _, path in client.calls) == 1
    assert "10.5281/zenodo.123" in (tmp_path / "catalogue/index.html").read_text()


def test_pipeline_ingests_only_authenticated_exact_human_approval(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, rev, _reviews, _, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    commit(root, "Fixture committed staged intent")
    marker = (
        f"Result-Registry-Publication-Approval: doi_publication {record['id']} "
        f"v{rev['version']} sha256:{digest(intent)}"
    )
    actual = {
        "user": {"login": "example-researcher", "type": "User"},
        "html_url": candidate[1]["repository"] + "/issues/1#issuecomment-456",
        "body": marker,
        "created_at": "2000-01-01T00:00:00Z",
    }
    monkeypatch.setattr(pipeline, "remote_json", lambda url: actual)
    actual["user"]["type"] = "Bot"
    with pytest.raises(ValueError, match="human"):
        pipeline.ingest_approval(root, 456)
    actual["user"]["type"] = "User"
    actual["user"]["login"] = "unauthorized-user"
    with pytest.raises(ValueError, match="authority"):
        pipeline.ingest_approval(root, 456)
    actual["user"]["login"] = "example-researcher"
    actual["body"] += "\nAdministrative prose must not be copied."
    assert pipeline.ingest_approval(root, 456) == 1
    assert pipeline.ingest_approval(root, 456) == 0
    stored = load(root, "reviews")["reviews"][-1]
    assert stored["attestation"] == marker
    assert "Administrative" not in json.dumps(stored)


def test_publication_workflow_uses_trusted_code_and_single_pages_publisher() -> None:
    workflow = yaml.safe_load((ROOT / ".github/workflows/publication.yml").read_text())
    assert "issue_comment" in workflow[True]
    assert workflow["concurrency"]["cancel-in-progress"] is False
    checkout = workflow["jobs"]["plan"]["steps"][0]
    assert checkout["with"]["ref"] == "${{ github.event.repository.default_branch }}"
    publishers = [
        p
        for p in (ROOT / ".github/workflows").glob("*.yml")
        if "actions/deploy-pages@" in p.read_text()
    ]
    assert len(publishers) == 1


def test_approval_discovery_recovers_committed_intent_after_lost_ledger_push(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, rev, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    commit(root, "Fixture staged intent")
    body = (
        f"Result-Registry-Publication-Approval: doi_publication {record['id']} "
        f"v{rev['version']} sha256:{digest(intent)}"
    )
    comment = {
        "id": 789,
        "user": {"login": "example-researcher", "type": "User"},
        "html_url": candidate[1]["repository"] + "/pull/1#issuecomment-789",
        "body": body,
        "created_at": "2000-01-01T00:00:00Z",
    }
    monkeypatch.setattr(pipeline, "remote_json", lambda url: [comment] if "?" in url else comment)
    assert pipeline.discover_approvals(root) == 1
    assert pipeline.discover_approvals(root) == 0
    assert load(root, "reviews")["reviews"][-1]["attestation"] == body


def test_source_archive_excludes_administrative_documents(candidate: Candidate) -> None:
    import tarfile  # noqa: PLC0415

    from result_publication import subprocess_archive  # noqa: PLC0415

    root = candidate[0]
    (root / "docs/review-notes.md").write_text("Fixture administrative material")
    sha = commit(root, "Fixture source closure")
    archive = subprocess_archive(root, sha)
    with tarfile.open(fileobj=io.BytesIO(archive)) as source:
        names = source.getnames()
        assert "OptimizationDynamics/Test.lean" in names
        assert "LICENSE" in names
        assert not any(name.startswith("docs/") or name.startswith("registry/") for name in names)


def test_public_doi_resolver_rejects_another_archival_record(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class Response:
        status = 200

        def __enter__(self) -> "Response":
            return self

        def __exit__(self, *args: object) -> None:
            pass

        def geturl(self) -> str:
            return "https://zenodo.org/records/999"

    monkeypatch.setattr(urllib.request, "urlopen", lambda *args, **kwargs: Response())
    with pytest.raises(ValueError, match=r"exact|recorded archival version"):
        registry.resolve_public_doi("10.5281/zenodo.123", "https://zenodo.org/records/123")


def test_multiple_authors_and_custom_contributor_roles(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = clear_metadata(catalogue, reviews)
    reviews["reviews"] = []
    rev["authors"].append(
        {
            "given_names": "Another",
            "family_names": "Researcher",
            "orcid": None,
            "github": "another-researcher",
            "roles": ["research-software-engineer"],
            "evidence": "Credited contribution in structured result metadata.",
        }
    )
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    review = {
        "result_id": record["id"],
        "version": rev["version"],
        "scope": "doi_publication",
        "authority": "publication_approval",
        "decision": "approved",
        "reviewer": "another-researcher",
        "subject_sha256": "a" * 64,
    }
    assert registry.publication_authorized(
        rev, {"reviews": [review]}, policy, record["id"], "a" * 64
    )
    metadata = citation_metadata(catalogue["repository"], policy, record, rev, None)
    assert len(metadata["author"]) == 2


def test_scholarly_content_audit_catches_generated_session_narrative(tmp_path: Path) -> None:
    from check_scholarly_content import audit  # noqa: PLC0415

    (tmp_path / "index.html").write_text("<p>" + " ".join(["first", "theorem"]) + "</p>")
    assert audit(tmp_path, generated=True)
    (tmp_path / "index.html").write_text(
        "<p>Permanent result ID; automated novelty confidence: high.</p>"
    )
    assert not audit(tmp_path, generated=True)


def test_credited_author_cannot_implicitly_use_shared_zenodo_credential(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, reviews, policy, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    policy["reviewers"]["doi_publication"] = []
    write_json(root / "registry/policy.json", policy)
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    authorize_intent(root, intent, reviews)
    monkeypatch.setattr(pipeline, "verify_remote_reviews", lambda *args: [])
    client.publisher = "another-researcher"
    status = pipeline.reconcile(
        root,
        client=client,
        output=tmp_path / "catalogue-restricted",
        status_path=tmp_path / "status.json",
    )
    assert status["results"][0]["state"] == "awaiting_personal_publisher"
    assert not any(path.endswith("/actions/publish") for _, path in client.calls)
    assert pipeline.publisher_approved(reviews, intent)


def test_personal_publisher_plan_never_selects_another_authors_credentials(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, reviews, _, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    authorize_intent(root, intent, reviews)
    monkeypatch.setattr(pipeline, "verify_remote_reviews", lambda *args: [])
    assert pipeline.publication_plan(root) == {"include": [{"publisher": "example-researcher"}]}
    foreign = copy.deepcopy(intent)
    foreign["publisher"] = "another-researcher"
    assert not pipeline.publisher_approved(reviews, foreign)
    client.publisher = "another-researcher"
    with pytest.raises(ValueError, match="personal credential profile"):
        zenodo_api.publish_intent(root, digest(intent), client)
    assert not any(path.endswith("/actions/publish") for _, path in client.calls)


def test_personal_profile_rejects_another_zenodo_owner_before_upload(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    client.draft["owner"] = 999
    with pytest.raises(ValueError, match="deposit owner"):
        zenodo_api.stage_release(root, release, record["id"], client)
    assert not client.content


def test_personal_profiles_have_no_shared_workflow_token() -> None:
    workflow = yaml.safe_load((ROOT / ".github/workflows/publication.yml").read_text())
    assert "ZENODO" not in json.dumps(workflow["jobs"]["plan"])
    assert "ZENODO" not in json.dumps(workflow["jobs"]["catalogue"])
    assert workflow["jobs"]["publish"]["environment"] == "zenodo-${{ matrix.publisher }}"
    for path in (ROOT / ".github/workflows").glob("*.yml"):
        assert "secrets.ZENODO_ACCESS_TOKEN" not in path.read_text()


@pytest.mark.parametrize("already_published", [False, True])
def test_withdrawal_preserves_archived_citations_without_publishing_candidates(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, already_published: bool
) -> None:
    root = candidate[0]
    release, record, _, reviews, _, client = prepared_attested_release(
        candidate, tmp_path, monkeypatch
    )
    intent = zenodo_api.stage_release(root, release, record["id"], client)
    authorize_intent(root, intent, reviews)
    if already_published:
        publication = zenodo_api.publish_intent(root, digest(intent), client)
    catalogue = load(root, "catalogue")
    catalogue["results"][0].update(lifecycle="withdrawn", withdrawal_reason="Fixture withdrawal")
    write_json(root / "registry/catalogue.json", catalogue)
    monkeypatch.setattr(pipeline, "verify_remote_reviews", lambda *args: [])
    assert pipeline.publication_plan(root) == {"include": []}
    calls = len(client.calls)
    status = pipeline.reconcile(
        root,
        client=client,
        output=tmp_path / "withdrawn-catalogue",
        status_path=tmp_path / "withdrawn-status.json",
    )
    expected = "published_archive_verified" if already_published else "withdrawn"
    assert status["results"][0]["state"] == expected
    assert len(client.calls) == calls
    if already_published:
        assert zenodo_api.publish_intent(root, digest(intent), client) == publication
        page = tmp_path / "withdrawn-catalogue" / record["id"] / "v1.html"
        assert publication["doi"] in page.read_text()
        assert "Fixture withdrawal" in page.read_text()


@pytest.fixture
def source_locator_candidate(
    candidate: Candidate,
    request: pytest.FixtureRequest,
) -> tuple[Candidate, Json]:
    root, catalogue, _, _, _, evidence = candidate
    path = root / "OptimizationDynamics/Test.lean"
    mentions = (
        "/-- A theorem for natural numbers; theorem audited_result is discussed here. -/\n"
        'def narrative : String := "theorem audited_result : True"\n'
        'def rawNote : String := r##"lemma audited_result : True"##\n'
    )
    path.write_text(mentions)
    narrative_commit = commit(root, "Fixture narrative before the named declaration")
    if getattr(request, "param", False):
        path.unlink()
        commit(root, "Fixture deletion before the actual code declaration")
    source = (
        mentions + "namespace OptimizationDynamics\n"
        "/-- The actual named natural-number identity. -/\n"
        "theorem audited_result (n : Nat) : n = n := rfl\n"
        "end OptimizationDynamics\n"
    )
    path.write_text(source)
    proof_commit = commit(root, "Fixture actual audited declaration")
    row = evidence["results"][0]
    row.update(
        decl="OptimizationDynamics.audited_result",
        line=len(mentions.splitlines()) + 2,
        end_line=len(source.splitlines()) - 1,
        source_sha256=hashlib.sha256(source.encode()).hexdigest(),
    )
    evidence["commit"] = proof_commit
    catalogue["results"] = []
    sync(root, catalogue, evidence)
    record = catalogue["results"][0]
    record["introduced"].update(
        commit=narrative_commit,
        date=registry.commit_date(root, narrative_commit),
        declaration_token="for",
    )
    ledger = {
        "schema_version": 1,
        "addenda": [
            {
                "result_id": record["id"],
                "proof_revision": 1,
                "original_introduction": copy.deepcopy(record["introduced"]),
                "proof": copy.deepcopy(record["revisions"][0]["proof"]),
                "history_commit": proof_commit,
                "audited_introduction": {
                    "commit": proof_commit,
                    "date": registry.commit_date(root, proof_commit),
                    "path": row["path"],
                    "declaration_token": "audited_result",
                    "scope": "first-matching-code-declaration-in-public-path-history",
                },
                "audited_on": registry.commit_date(root, proof_commit),
                "method": "lean-code-source-audit-v1",
            }
        ],
    }
    return candidate, ledger


def test_source_locator_addendum_keeps_original_record_and_ignores_narrative(
    source_locator_candidate: tuple[Candidate, Json],
) -> None:
    (root, catalogue, reviews, policy, publications, evidence), ledger = source_locator_candidate
    before = registry.canonical(catalogue)
    record = catalogue["results"][0]
    before_subject = subject(record, record["revisions"][0])
    registry.validate_source_evidence(root, catalogue, ledger)
    write_json(root / "registry/source-evidence.json", ledger)
    validate(root, catalogue, reviews, policy, publications, evidence=evidence)
    assert registry.load_source_evidence(root) == ledger
    assert ledger["addenda"][0]["audited_introduction"]["commit"] != record["introduced"]["commit"]
    assert registry.canonical(catalogue) == before
    assert subject(record, record["revisions"][0]) == before_subject
    assert record["introduced"]["declaration_token"] == "for"


@pytest.mark.parametrize(
    "mutation",
    [
        "unknown-id",
        "revision",
        "original",
        "proof-hash",
        "proof-range",
        "token",
        "path",
        "date",
        "before-evidence",
        "method",
        "unknown-field",
        "duplicate",
        "comment-commit",
        "anchor-before-proof",
    ],
)
def test_source_locator_rejects_forged_or_conflicting_evidence(
    source_locator_candidate: tuple[Candidate, Json],
    mutation: str,
) -> None:
    (root, catalogue, _, _, _, _), ledger = source_locator_candidate
    entry = ledger["addenda"][0]
    if mutation == "unknown-id":
        entry["result_id"] = "ODR-" + "0" * 32
    elif mutation == "revision":
        entry["proof_revision"] = 2
    elif mutation == "original":
        entry["original_introduction"]["declaration_token"] = "different"
    elif mutation == "proof-hash":
        entry["proof"]["source_sha256"] = "0" * 64
    elif mutation == "proof-range":
        entry["proof"]["line"] += 1
    elif mutation == "token":
        entry["audited_introduction"]["declaration_token"] = "for"
    elif mutation == "path":
        entry["audited_introduction"]["path"] = "OptimizationDynamics/Other.lean"
    elif mutation == "date":
        entry["audited_introduction"]["date"] = "1900-01-01"
    elif mutation == "before-evidence":
        entry["audited_on"] = "1900-01-01"
    elif mutation == "method":
        entry["method"] = "human-novelty-review"
    elif mutation == "unknown-field":
        entry["reviewer"] = "invented-review"
    elif mutation == "duplicate":
        ledger["addenda"].append(copy.deepcopy(entry))
    elif mutation == "comment-commit":
        entry["audited_introduction"].update(
            commit=entry["original_introduction"]["commit"],
            date=entry["original_introduction"]["date"],
        )
    else:
        entry["history_commit"] = entry["original_introduction"]["commit"]
    with pytest.raises(ValueError):
        registry.validate_source_evidence(root, catalogue, ledger)


@pytest.mark.parametrize("mutation", ["hash", "range", "binding"])
def test_source_locator_independently_checks_immutable_source_and_binding(
    source_locator_candidate: tuple[Candidate, Json],
    mutation: str,
) -> None:
    (root, catalogue, _, _, _, _), ledger = source_locator_candidate
    record = catalogue["results"][0]
    entry = ledger["addenda"][0]
    if mutation == "hash":
        record["revisions"][0]["proof"]["source_sha256"] = "0" * 64
    elif mutation == "range":
        record["revisions"][0]["proof"]["end_line"] = 1000
    else:
        record["bindings"] = ["Other.unrelated"]
    entry["proof"] = copy.deepcopy(record["revisions"][0]["proof"])
    with pytest.raises(ValueError):
        registry.validate_source_evidence(root, catalogue, ledger)


def test_source_locator_history_is_anchored_and_rejects_a_later_code_occurrence(
    source_locator_candidate: tuple[Candidate, Json],
) -> None:
    (root, catalogue, _, _, _, _), ledger = source_locator_candidate
    path = root / "OptimizationDynamics/Test.lean"
    path.write_text(path.read_text() + "-- Later unrelated source edit.\n")
    later = commit(root, "Fixture later code occurrence")
    registry.validate_source_evidence(root, catalogue, ledger)
    forged = copy.deepcopy(ledger)
    forged["addenda"][0]["history_commit"] = later
    forged["addenda"][0]["audited_introduction"].update(
        commit=later, date=registry.commit_date(root, later)
    )
    with pytest.raises(ValueError, match="first code occurrence"):
        registry.validate_source_evidence(root, catalogue, forged)
    path.write_text("-- The current source has moved; immutable proof remains available.\n")
    commit(root, "Fixture changed current path")
    registry.validate_source_evidence(root, catalogue, ledger)


@pytest.mark.parametrize("source_locator_candidate", [True], indirect=True)
def test_source_locator_skips_deleted_paths_before_actual_code(
    source_locator_candidate: tuple[Candidate, Json],
) -> None:
    (root, catalogue, _, _, _, _), ledger = source_locator_candidate
    registry.validate_source_evidence(root, catalogue, ledger)


@pytest.mark.parametrize("mutation", ["delete", "rewrite", "prepend", "reorder"])
def test_source_locator_history_is_append_only(
    source_locator_candidate: tuple[Candidate, Json],
    mutation: str,
) -> None:
    _, ledger = source_locator_candidate
    other = copy.deepcopy(ledger["addenda"][0])
    other["result_id"] = "ODR-" + "0" * 32
    previous = copy.deepcopy(ledger)
    previous["addenda"].append(other)
    current = copy.deepcopy(previous)
    registry.preserve_source_evidence(ledger, previous)
    if mutation == "delete":
        current["addenda"].pop()
    elif mutation == "rewrite":
        current["addenda"][0]["audited_on"] = "1900-01-01"
    elif mutation == "prepend":
        current["addenda"].insert(0, copy.deepcopy(other))
    else:
        current["addenda"].reverse()
    with pytest.raises(ValueError, match="history"):
        registry.preserve_source_evidence(previous, current)


@pytest.mark.parametrize("deletion", ["empty", "missing"])
def test_cli_base_protects_source_locator_evidence_even_when_optional(
    source_locator_candidate: tuple[Candidate, Json],
    monkeypatch: pytest.MonkeyPatch,
    deletion: str,
) -> None:
    (root, catalogue, _, _, _, _), ledger = source_locator_candidate
    write_json(root / "registry/catalogue.json", catalogue)
    write_json(root / "registry/publication-intents.json", {"schema_version": 1, "intents": []})
    target = root / "registry/source-evidence.json"
    write_json(target, ledger)
    baseline = commit(root, "Fixture committed audited evidence")
    monkeypatch.setattr(registry, "ROOT", root)
    assert registry.main(["validate", "--base", baseline]) == 0
    if deletion == "empty":
        write_json(target, {"schema_version": 1, "addenda": []})
    else:
        target.unlink()
    assert registry.main(["validate", "--base", baseline]) == 1


def test_source_locator_rendering_exports_separate_evidence_and_preserves_citations(
    source_locator_candidate: tuple[Candidate, Json],
    tmp_path: Path,
) -> None:
    (root, catalogue, reviews, policy, publications, _), ledger = source_locator_candidate
    record, rev = clear_metadata(catalogue, reviews)
    before, after = tmp_path / "before", tmp_path / "after"
    originals = {
        name: (root / "registry" / name).read_bytes()
        for name in ("catalogue.json", "reviews.json", "publications.json", "policy.json")
    }
    frozen_subject = subject(record, rev)
    build_catalogue(root, before, catalogue, reviews, policy, publications=publications)
    write_json(root / "registry/source-evidence.json", ledger)
    build_catalogue(root, after, catalogue, reviews, policy, publications=publications)
    directory = after / record["id"]
    html = (directory / "v1.html").read_text()
    assert "Audited declaration locator" in html and "Retained historical token" in html
    assert "audited_result" in html and "immutable proof v1" in html
    assert "not mathematical priority" in html and ledger["addenda"][0]["history_commit"] in html
    assert json.loads((after / "source-evidence.json").read_text()) == ledger
    assert json.loads((directory / "source-evidence.json").read_text()) == ledger
    for name in (
        "catalogue.json",
        "results.bib",
        "results.csl.json",
        "reviews.json",
        "publications.json",
    ):
        assert (before / name).read_bytes() == (after / name).read_bytes()
    for name in ("v1.json", "v1.bib", "v1.csl.json", "v1.cff"):
        assert (before / record["id"] / name).read_bytes() == (directory / name).read_bytes()
    assert subject(record, rev) == frozen_subject
    for name, data in originals.items():
        assert (root / "registry" / name).read_bytes() == data


def test_source_locator_loading_rejects_duplicate_json_keys_and_empty_invalid_schema(
    candidate: Candidate,
) -> None:
    root = candidate[0]
    assert registry.load_source_evidence(root) == {"schema_version": 1, "addenda": []}
    path = root / "registry/source-evidence.json"
    path.write_text('{"schema_version":1,"schema_version":1,"addenda":[]}')
    with pytest.raises(ValueError, match="Duplicate JSON key"):
        registry.load_source_evidence(root)
    with pytest.raises(ValueError):
        registry.validate_source_evidence(
            root, candidate[1], {"schema_version": True, "addenda": []}
        )


@pytest.mark.parametrize("selector", ["--id", "--ids"])
def test_cli_source_audit_appends_git_evidence_without_changing_scholarly_records(
    source_locator_candidate: tuple[Candidate, Json],
    monkeypatch: pytest.MonkeyPatch,
    selector: str,
) -> None:
    (root, catalogue, _, _, _, _), expected = source_locator_candidate
    write_json(root / "registry/catalogue.json", catalogue)
    write_json(root / "registry/publication-intents.json", {"schema_version": 1, "intents": []})
    retained = {path: path.read_bytes() for path in (root / "registry").glob("*.json")}
    record = catalogue["results"][0]
    before_subject = subject(record, record["revisions"][0])
    monkeypatch.setattr(registry, "ROOT", root)
    selected = record["id"] if selector == "--id" else f" {record['id']}, {record['id']} "
    assert registry.main(["audit-source", selector, selected]) == 0
    actual = registry.load_source_evidence(root)
    assert len(actual["addenda"]) == 1
    for key, value in expected["addenda"][0].items():
        if key != "audited_on":
            assert actual["addenda"][0][key] == value
    assert actual["addenda"][0]["audited_on"] == dt.datetime.now(dt.UTC).date().isoformat()
    for path, data in retained.items():
        assert path.read_bytes() == data
    assert subject(record, record["revisions"][0]) == before_subject


@pytest.mark.parametrize("selection", ["none", "unknown", "both"])
def test_cli_source_audit_rejects_invalid_selection_without_writing(
    source_locator_candidate: tuple[Candidate, Json],
    monkeypatch: pytest.MonkeyPatch,
    selection: str,
) -> None:
    (root, catalogue, _, _, _, _), _ = source_locator_candidate
    write_json(root / "registry/catalogue.json", catalogue)
    monkeypatch.setattr(registry, "ROOT", root)
    rid = catalogue["results"][0]["id"]
    if selection == "none":
        options: list[str] = []
    elif selection == "unknown":
        options = ["--ids", f"{rid},ODR-{'0' * 32}"]
    else:
        options = ["--id", rid, "--ids", rid]
    assert registry.main(["audit-source", *options]) == 1
    assert not (root / "registry/source-evidence.json").exists()


def test_cli_repeated_source_audit_retains_literal_bytes_and_history_anchor(
    source_locator_candidate: tuple[Candidate, Json],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    (root, catalogue, _, _, _, _), ledger = source_locator_candidate
    write_json(root / "registry/catalogue.json", catalogue)
    write_json(root / "registry/publication-intents.json", {"schema_version": 1, "intents": []})
    target = root / "registry/source-evidence.json"
    retained = json.dumps(ledger, separators=(",", ":")).encode()
    target.write_bytes(retained)
    baseline = commit(root, "Fixture immutable audit snapshot")
    (root / "docs/later.md").write_text("Later unrelated documentation.\n")
    later = commit(root, "Fixture new history after source audit")
    assert later != ledger["addenda"][0]["history_commit"]
    monkeypatch.setattr(registry, "ROOT", root)
    assert (
        registry.main(["audit-source", "--id", catalogue["results"][0]["id"], "--base", baseline])
        == 0
    )
    assert target.read_bytes() == retained


def test_catalogue_gzip_roundtrip_and_git_show_fallback(candidate: Candidate) -> None:
    root, catalogue, _, _, _, _ = candidate
    legacy = root / "registry/catalogue.json"
    write_json(legacy, catalogue)
    registry.write_catalogue(root, catalogue)
    gz = root / "registry/catalogue.json.gz"
    assert gz.exists()
    assert not legacy.exists()
    first_bytes = gz.read_bytes()
    registry.write_catalogue(root, catalogue)
    assert gz.read_bytes() == first_bytes
    assert registry.load(root, "catalogue") == catalogue
    ref = commit(root, "Fixture gzipped catalogue")
    assert registry.git_show_catalogue(root, ref) == catalogue
    assert registry.git_show_catalogue(root, "nonexistent-ref") is None
