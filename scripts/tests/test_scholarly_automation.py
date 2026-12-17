"""Exercise public reconciliation, authorized staging and protected data synchronization."""
# ruff: noqa: F811

import copy
import hashlib
import json
import subprocess
import urllib.error
from email.message import Message
from pathlib import Path

import pytest
from test_result_registry import (  # noqa: F401
    Candidate,
    candidate,
    commit,
    prepared_attested_release,
)

import publication_pipeline as pipeline
import result_registry as registry
import sync_scholarly_ledgers as ledger_sync
import verify_deployed_site as live_site
from build_api import inputs_fingerprint
from public_snapshot import verified_current
from result_registry import Json, load, write_json
from zenodo_results import stage_release

PUBLIC_RECONCILE = pipeline.reconcile_publications


@pytest.mark.parametrize("corrupt", [False, True])
def test_public_import_needs_no_private_credential_and_never_fabricates_approval(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, corrupt: bool
) -> None:
    root = candidate[0]
    release, record, rev, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    intent = stage_release(root, release, record["id"], client)
    write_json(root / "registry/reviews.json", {"schema_version": 1, "reviews": []})
    public = client.request("records/123")
    public["files"] = [
        {
            "key": intent["archive_filename"],
            "size": len(client.content),
            "links": {"content": "https://zenodo.org/records/123/files/archive/content"},
        }
    ]
    monkeypatch.delenv("ZENODO_ACCESS_TOKEN", raising=False)
    monkeypatch.setattr(pipeline, "remote_json", lambda url: public)
    monkeypatch.setattr(registry, "remote_json", lambda url: public)
    monkeypatch.setattr(
        registry,
        "archive_sha256",
        lambda *args: "0" * 64 if corrupt else hashlib.sha256(client.content).hexdigest(),
    )
    monkeypatch.setattr(
        registry, "resolve_public_doi", lambda *args: "https://zenodo.org/doi/fixture"
    )
    monkeypatch.setattr(pipeline, "verify_remote_reviews", registry.verify_remote_reviews)
    if corrupt:
        with pytest.raises(ValueError, match="archive bytes"):
            PUBLIC_RECONCILE(root)
        assert load(root, "publications")["publications"] == []
    else:
        assert PUBLIC_RECONCILE(root) == 1
        assert PUBLIC_RECONCILE(root) == 0
        publication = load(root, "publications")["publications"][0]
        assert publication["metadata_sha256"] == registry.subject(record, rev)
        assert publication["authorization_status"] == "external_publication_observed"
        assert load(root, "reviews")["reviews"] == []
    assert not any(path.endswith("/actions/publish") for _, path in client.calls)


def test_public_private_draft_not_found_is_not_retried_as_publication(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    release, record, _, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    stage_release(root, release, record["id"], client)
    calls = []

    def absent(url: str) -> Json:
        calls.append(url)
        raise urllib.error.HTTPError(url, 404, "Private draft", Message(), None)

    monkeypatch.setattr(pipeline, "remote_json", absent)
    assert PUBLIC_RECONCILE(root) == 0
    assert len(calls) == 1
    assert load(root, "publications")["publications"] == []


def test_automatic_staging_requires_personal_opt_in_and_explicit_ambiguity_resolution(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    _, record, _, _, _, client = prepared_attested_release(candidate, tmp_path, monkeypatch)
    assert pipeline.staging_candidates(root) == {}
    monkeypatch.setenv("RESULT_REGISTRY_AUTO_STAGE_PUBLISHERS", "example-researcher")
    assert pipeline.staging_candidates(root) == {"example-researcher": {record["id"]}}
    assert pipeline.auto_stage(root, tmp_path / "not-authorized", client) == 0
    monkeypatch.setenv("ZENODO_AUTO_STAGE", "true")
    assert pipeline.auto_stage(root, tmp_path / "automatic-draft", client) == 1
    assert pipeline.staging_candidates(root) == {}
    assert not client.draft["submitted"]
    assert not any(path.endswith("/actions/publish") for _, path in client.calls)


def test_multiple_opted_authors_do_not_silently_select_a_publisher(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    prepared_attested_release(candidate, tmp_path, monkeypatch)
    catalogue = load(root, "catalogue")
    record = catalogue["results"][0]
    extra = copy.deepcopy(record["revisions"][0]["authors"][0])
    extra.update(given_names="Another", family_names="Researcher", github="another-researcher")
    record["revisions"][0]["authors"].append(extra)
    write_json(root / "registry/catalogue.json", catalogue)
    monkeypatch.setenv(
        "RESULT_REGISTRY_AUTO_STAGE_PUBLISHERS", "example-researcher,another-researcher"
    )
    assert pipeline.staging_candidates(root) == {}
    record["archival_publisher"] = "another-researcher"
    write_json(root / "registry/catalogue.json", catalogue)
    assert pipeline.staging_candidates(root) == {"another-researcher": {record["id"]}}
    monkeypatch.setenv("RESULT_REGISTRY_LEDGER_PENDING", "true")
    assert pipeline.staging_candidates(root) == {}


def test_ledger_union_preserves_observations_and_rejects_conflicting_archive_bytes() -> None:
    before: Json = {
        "schema_version": 1,
        "intents": [{"result_id": "fixture", "version": 1, "archive_sha256": "a"}],
    }
    after: Json = {
        "schema_version": 1,
        "intents": [{"result_id": "fixture", "version": 2, "archive_sha256": "b"}],
    }
    merged = ledger_sync.merge_rows("publication-intents", before, after)
    assert len(merged["intents"]) == 2
    conflict = copy.deepcopy(before)
    conflict["intents"][0]["archive_sha256"] = "other"
    with pytest.raises(ValueError, match="Conflicting immutable"):
        ledger_sync.merge_rows("publication-intents", before, conflict)


def test_ledger_sync_refuses_non_scholarly_changes(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    monkeypatch.setenv("GITHUB_ACTIONS", "true")
    (root / "OptimizationDynamics/Test.lean").write_text(
        "Fixture change must never enter a data sync"
    )
    with pytest.raises(ValueError, match="outside the scholarly data allowlist"):
        ledger_sync.sync(root, "main")


def test_verified_documentation_allows_observed_ledgers_but_not_uncommitted_code(
    candidate: Candidate,
) -> None:
    root = candidate[0]
    before = verified_current(root)
    write_json(
        root / "registry/publications.json",
        {"schema_version": 1, "publications": [{"fixture": True}]},
    )
    assert verified_current(root) == before
    (root / "OptimizationDynamics/Test.lean").write_text("Uncommitted mathematics")
    with pytest.raises(ValueError, match="clean committed"):
        verified_current(root)


def test_api_cache_changes_only_with_documented_inputs(tmp_path: Path) -> None:
    root = tmp_path / "api"
    root.mkdir()
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    paths = [
        "OptimizationDynamics.lean",
        "OptimizationDynamics/Example.lean",
        "OptimizationDynamicsTest/Example.lean",
        "scripts/KnowledgeGraph.lean",
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.lean",
        "docbuild/lakefile.toml",
        "docbuild/lake-manifest.json",
        "docs/references.bib",
        "scripts/build_api.py",
    ]
    for name in paths:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("Fixture input")
    project = 'repository = "https://github.com/o/r"\nversion = "1.0.0"\n'
    (root / "docs/project.toml").write_text(f'[project]\n{project}[site]\nlead = "Lead"\n')
    commit(root, "Fixture API input pins")
    key = inputs_fingerprint(root)

    def changed(name: str, text: str) -> bool:
        (root / name).write_text(text)
        commit(root, f"Change {name}")
        return inputs_fingerprint(root) != key

    # Not documented: the knowledge graph exporter, tests and site text.
    assert not changed("scripts/KnowledgeGraph.lean", "Changed exporter")
    assert not changed("OptimizationDynamicsTest/Example.lean", "Changed test")
    assert not changed("docs/project.toml", f'[project]\n{project}[site]\nlead = "New lead"\n')
    # Documented: library modules, pins and source-link fields.
    assert changed("OptimizationDynamics/Example.lean", "Changed mathematical source")
    key = inputs_fingerprint(root)
    assert changed("lake-manifest.json", "Changed pin")
    key = inputs_fingerprint(root)
    assert changed("docs/project.toml", f"[project]\n{project.replace('o/r', 'o/s')}")


def test_live_site_verification_requires_both_academic_docs_and_permanent_registry(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    names = {
        "index.html",
        "mathematics.html",
        "results.html",
        "sources.html",
        "registry/index.html",
        "registry/catalogue.json",
    }
    files = dict.fromkeys(names, b"Fixture public content")
    manifest = json.dumps(
        {
            "source_commit": "a" * 40,
            "checks": sorted(names),
            "files": {name: hashlib.sha256(data).hexdigest() for name, data in files.items()},
        }
    ).encode()
    expected = hashlib.sha256(manifest).hexdigest()

    def fetch(url: str, limit: int) -> bytes:
        if "site-manifest.json" in url:
            return manifest
        name = url.split("/project/", 1)[1].split("?", 1)[0]
        return files[name]

    monkeypatch.setattr(live_site, "fetch", fetch)
    assert live_site.verify("https://example.invalid/project/", expected) == len(names)
    files["registry/index.html"] = b"Different live catalogue"
    with pytest.raises(ValueError, match="Live file differs"):
        live_site.verify("https://example.invalid/project/", expected)


def test_protected_branch_uses_checked_queue_without_force_push_or_retry_churn(
    candidate: Candidate, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    prepared_attested_release(candidate, tmp_path, monkeypatch)
    write_json(root / "registry/publication-intents.json", {"schema_version": 1, "intents": []})
    commit(root, "Fixture complete ledger schema")
    command = ledger_sync.command
    command(root, "git", "branch", "-M", "main")
    remote = tmp_path / "remote.git"
    command(root, "git", "init", "--bare", str(remote))
    command(root, "git", "remote", "add", "origin", str(remote))
    command(root, "git", "push", "origin", "main")
    hook = remote / "hooks/update"
    hook.write_text('#!/bin/sh\nif [ "$1" = "refs/heads/main" ]; then exit 1; fi\nexit 0\n')
    hook.chmod(0o755)
    reviews = load(root, "reviews")
    row = dict(
        reviews["reviews"][0], evidence=candidate[1]["repository"] + "/issues/1#issuecomment-999"
    )
    reviews["reviews"].append(row)
    write_json(root / "registry/reviews.json", reviews)
    monkeypatch.setenv("GITHUB_ACTIONS", "true")
    calls: list[tuple[str, ...]] = []
    queue: list[Json] = []

    def run(root: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
        calls.append(args)
        if args[0] != "gh":
            return command(root, *args, check=check)
        output = ""
        if args[1:3] == ("pr", "list"):
            output = json.dumps(queue)
        elif args[1:3] == ("pr", "view"):
            output = json.dumps({"files": [{"path": "registry/reviews.json"}]})
        elif args[1] == "api":
            output = json.dumps({"check_runs": []})
        elif args[1:3] == ("pr", "create"):
            queue.append(
                {
                    "number": 1,
                    "url": "https://example.invalid/pull/1",
                    "isCrossRepository": False,
                    "headRefOid": "a" * 40,
                }
            )
        return subprocess.CompletedProcess(args, 0, stdout=output, stderr="")

    monkeypatch.setattr(ledger_sync, "command", run)
    assert ledger_sync.sync(root, "main") == "queued_for_protected_merge"
    queued_head = command(root, "git", "rev-parse", "origin/" + ledger_sync.BRANCH).stdout
    command(root, "git", "reset", "--hard", "origin/main")
    write_json(root / "registry/reviews.json", reviews)
    assert ledger_sync.sync(root, "main") == "queued_for_protected_merge"
    assert command(root, "git", "rev-parse", "origin/" + ledger_sync.BRANCH).stdout == queued_head
    assert sum(args[:3] == ("gh", "workflow", "run") for args in calls) == 2
    assert not any("--force" in arg or "--admin" in arg for args in calls for arg in args)


@pytest.mark.parametrize(
    "conclusion,official,merged",
    [
        (None, True, False),
        ("failure", True, False),
        ("success", False, False),
        ("success", True, True),
    ],
)
def test_data_queue_merges_only_after_official_required_ci_succeeds(
    candidate: Candidate,
    monkeypatch: pytest.MonkeyPatch,
    conclusion: str | None,
    official: bool,
    merged: bool,
) -> None:
    root = candidate[0]
    queue = [{"number": 1, "url": "https://example.invalid/pull/1", "headRefOid": "a" * 40}]
    monkeypatch.setattr(ledger_sync, "queued_pr", lambda root: queue[0] if queue else None)
    calls: list[tuple[str, ...]] = []

    def run(root: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
        calls.append(args)
        data: Json
        if args[:3] == ("gh", "pr", "view"):
            data = {"files": [{"path": "registry/publications.json"}]}
        elif args[:2] == ("gh", "api") and "--method" not in args:
            data = {
                "check_runs": [
                    {
                        "name": name,
                        "status": "completed" if conclusion else "in_progress",
                        "conclusion": conclusion,
                        "app": {"slug": "github-actions" if official else "other"},
                    }
                    for name in [
                        "Python tooling (ruff, mypy --strict, pytest)",
                        "Lean (build, lint, test, audit, imports, citations)",
                        "registry",
                    ]
                ]
            }
        else:
            queue.clear()
            data = {}
        return subprocess.CompletedProcess(args, 0, stdout=json.dumps(data), stderr="")

    monkeypatch.setattr(ledger_sync, "command", run)
    assert ledger_sync.resume(root) is not merged
    assert any("--method" in args and "PUT" in args for args in calls) is merged
    if merged:
        assert any("sha=" + "a" * 40 in args for args in calls)
    assert not any("--admin" in args or "--auto" in args for args in calls)


def test_concurrent_queue_update_cannot_merge_using_checks_for_an_earlier_head(
    candidate: Candidate, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = candidate[0]
    checked = "a" * 40
    moved = "b" * 40
    branch = {"head": checked, "merged": False}
    monkeypatch.setattr(
        ledger_sync,
        "queued_pr",
        lambda root: {
            "number": 1,
            "url": "https://example.invalid/pull/1",
            "headRefOid": branch["head"],
        },
    )
    requests = []

    def run(root: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
        if args[:3] == ("gh", "pr", "view"):
            data: Json = {"files": [{"path": "registry/publications.json"}]}
        elif "--method" in args:
            requests.append(args)
            assert f"sha={checked}" in args
            assert f"sha={moved}" not in args
            assert branch["head"] == moved
            return subprocess.CompletedProcess(args, 1, stdout="", stderr="HTTP 409: head changed")
        else:
            data = {
                "check_runs": [
                    {
                        "name": name,
                        "status": "completed",
                        "conclusion": "success",
                        "app": {"slug": "github-actions"},
                    }
                    for name in [
                        "Python tooling (ruff, mypy --strict, pytest)",
                        "Lean (build, lint, test, audit, imports, citations)",
                        "registry",
                    ]
                ]
            }
            branch["head"] = moved
        return subprocess.CompletedProcess(args, 0, stdout=json.dumps(data), stderr="")

    monkeypatch.setattr(ledger_sync, "command", run)
    assert ledger_sync.resume(root)
    assert len(requests) == 1
    assert branch["merged"] is False
