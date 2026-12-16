"""Exercise durable citations, real Git evidence, and approval and publication failure cases."""

import copy
import hashlib
import json
import shutil
import subprocess
import zipfile
from pathlib import Path

import pytest
import yaml  # type: ignore[import-untyped]

import result_registry as registry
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
)
from result_registry import (
    ROOT,
    Json,
    approved,
    digest,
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
    for name in ("catalogue", "reviews", "policy", "publications"):
        data = load(ROOT, name)
        if name == "catalogue":
            data["results"] = []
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
    }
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
                "reviewer": "phierhager",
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
    assert not approved(record, rev, reviews, policy)
    assert {"authors", "assumptions", "classification"} <= set(readiness(rev, set()))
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


def test_statement_change_requires_new_revision_and_reviews(candidate: Candidate) -> None:
    root, catalogue, reviews, policy, publications, evidence = candidate
    record, rev = clear_metadata(catalogue, reviews)
    before = copy.deepcopy(catalogue)
    assert approved(record, rev, reviews, policy)
    evidence["results"][0]["statement_fingerprint"] = digest("changed type")
    with pytest.raises(ValueError, match="Statement changed"):
        sync(root, catalogue, evidence)
    sync(root, catalogue, evidence, revisions=True)
    assert record["revisions"][0] == before["results"][0]["revisions"][0]
    assert not approved(record, record["revisions"][1], reviews, policy)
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
    assert not approved(record, rev, reviews, policy)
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
        ("fake_author_approval", "cannot bypass"),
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
    elif mutation == "fake_author_approval":
        rev["authors"] = []
        for review in reviews["reviews"]:
            review["subject_sha256"] = subject(record, rev)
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


def test_both_approval_scopes_are_required_and_rejections_block(candidate: Candidate) -> None:
    _, catalogue, reviews, policy, _, _ = candidate
    record, rev = clear_metadata(catalogue, reviews)
    one_review = {"reviews": reviews["reviews"][:1]}
    assert not approved(record, rev, one_review, policy)
    reviews["reviews"][0]["decision"] = "rejected"
    assert not approved(record, rev, reviews, policy)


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
    assert json.loads((draft / "search.json").read_text())[0]["status"] == "candidate"
    clear_metadata(catalogue, reviews)
    final = tmp_path / "reviewed-site"
    build_catalogue(root, final, catalogue, reviews, policy, publications=publications)
    verify_project_links(final, {p.relative_to(final).as_posix() for p in final.rglob("*.html")})
    assert len(list(final.rglob("*.cff"))) == 1
    assert "application/ld+json" in (final / record["id"] / "v1.html").read_text()


def test_release_rejects_unreviewed_results(candidate: Candidate, tmp_path: Path) -> None:
    root, catalogue, reviews, policy, publications, _ = candidate
    with pytest.raises(ValueError, match="No approved"):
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
        } <= set(archive.namelist())
        zenodo = json.loads(archive.read(".zenodo.json"))
        assert "doi" not in zenodo
        assert zenodo["upload_type"] == "publication" and zenodo["publication_type"] == "other"
        assert zenodo["keywords"][0] == record["id"]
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
        "user": {"login": "phierhager"},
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
