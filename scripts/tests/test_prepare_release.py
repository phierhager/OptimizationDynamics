import json
import subprocess
import tomllib
from pathlib import Path
from typing import Any

import pytest

from prepare_release import record_review, write_release_receipt
from public_snapshot import RECEIPT, digest, verify_receipt


@pytest.fixture
def candidate(tmp_path: Path) -> Path:
    root = tmp_path / "snapshot"
    (root / "docs").mkdir(parents=True)
    (root / "LICENSE").write_text("Fixture license\n", encoding="utf-8")
    (root / "README.md").write_text("Candidate\n", encoding="utf-8")
    (root / "docs/project.toml").write_text(
        '[project]\nversion = "0.1.0"\nrepository = "example/OptimizationDynamics"\n'
        'license = "Apache-2.0"\n',
        encoding="utf-8",
    )
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    subprocess.run(["git", "add", "LICENSE", "README.md", "docs"], cwd=root, check=True)
    (root / "internal.md").write_text("Untracked fixture notes\n", encoding="utf-8")
    return root


def load_review(candidate: Path, tmp_path: Path) -> dict[str, Any]:
    path = tmp_path / "review.toml"
    assert record_review(candidate, path) == 3
    return tomllib.loads(path.read_text(encoding="utf-8"))


def fixture_clearance(review: dict[str, Any]) -> None:
    review["release"].update(
        license_approval="fixture approval", release_approval="fixture approval"
    )
    for entry in review["files"]:
        entry.update(disclosure="public", evidence="fixture evidence", approval="fixture approval")


def test_record_leaves_every_file_unreviewed(candidate: Path, tmp_path: Path) -> None:
    review = load_review(candidate, tmp_path)
    assert review["release"]["license_approval"] == ""
    assert review["release"]["release_approval"] == ""
    assert [entry["path"] for entry in review["files"]] == [
        "LICENSE",
        "README.md",
        "docs/project.toml",
    ]
    for entry in review["files"]:
        assert entry["disclosure"] == "unreviewed"
        assert entry["sha256"] == digest((candidate / entry["path"]).read_bytes())
    with pytest.raises(ValueError, match="explicit recorded approval"):
        write_release_receipt(candidate, review)
    assert not (candidate / RECEIPT).exists()


def test_receipt_requires_complete_file_approval(candidate: Path, tmp_path: Path) -> None:
    review = load_review(candidate, tmp_path)
    fixture_clearance(review)
    review["files"][0]["approval"] = ""
    with pytest.raises(ValueError, match="LICENSE has not been cleared"):
        write_release_receipt(candidate, review)
    assert not (candidate / RECEIPT).exists()


def test_receipt_verifies_exact_bytes_and_excludes_private_notes(
    candidate: Path, tmp_path: Path
) -> None:
    review = load_review(candidate, tmp_path)
    fixture_clearance(review)
    output = write_release_receipt(candidate, review)
    contents = output.read_text(encoding="utf-8")
    assert set(json.loads(contents)) == {"repository", "version", "files"}
    assert "fixture approval" not in contents
    assert "fixture evidence" not in contents
    assert "internal.md" not in contents
    assert verify_receipt(candidate) == ("0.1.0", "example/OptimizationDynamics")
    with pytest.raises(FileExistsError):
        write_release_receipt(candidate, review)


def test_changed_content_requires_a_new_review(candidate: Path, tmp_path: Path) -> None:
    review = load_review(candidate, tmp_path)
    fixture_clearance(review)
    (candidate / "README.md").write_text("Changed\n", encoding="utf-8")
    with pytest.raises(ValueError, match=r"README\.md changed after review"):
        write_release_receipt(candidate, review)
    assert not (candidate / RECEIPT).exists()


def test_private_license_does_not_authorize_a_receipt(candidate: Path, tmp_path: Path) -> None:
    project = candidate / "docs/project.toml"
    contents = project.read_text(encoding="utf-8").replace("Apache-2.0", "All rights reserved")
    project.write_text(contents, encoding="utf-8")
    review = load_review(candidate, tmp_path)
    fixture_clearance(review)
    with pytest.raises(ValueError, match="approved public license"):
        write_release_receipt(candidate, review)
    assert not (candidate / RECEIPT).exists()
