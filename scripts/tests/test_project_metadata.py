import shutil
from pathlib import Path

import pytest

import project_metadata as pm

ROOT = Path(__file__).resolve().parents[2]
SOURCES = ("docs/project.toml", "lean-toolchain", "lake-manifest.json")
COPIES = ("CITATION.cff", "lakefile.lean", "README.md")


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    for name in (*SOURCES, *COPIES):
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, tmp_path / name)
    return tmp_path


def test_repository_copies_match_their_sources() -> None:
    assert pm.check(ROOT) == []


def test_version_bump_and_toolchain_upgrade_are_propagated(repo: Path) -> None:
    project = repo / "docs/project.toml"
    old = pm.read_facts(repo)
    project.write_text(
        project.read_text().replace(f'version = "{old.version}"', 'version = "9.8.7"', 1)
    )
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.99.0-rc2\n")
    problems = pm.check(repo)
    assert any(p.startswith("CITATION.cff") for p in problems)
    assert any(p.startswith("lakefile.lean") for p in problems)
    assert any(p.startswith("README.md") for p in problems)

    assert set(pm.sync(repo)) == set(COPIES)
    assert pm.check(repo) == []
    citation = (repo / "CITATION.cff").read_text()
    assert 'version: "9.8.7"' in citation
    assert f'url: "https://github.com/{old.repository}/releases/tag/v9.8.7"' in citation
    assert 'version := v!"9.8.7"' in (repo / "lakefile.lean").read_text()
    readme = (repo / "README.md").read_text()
    assert "[![Lean v4.99.0-rc2](https://img.shields.io/badge/Lean-v4.99.0--rc2-315b88)]" in readme
    assert pm.sync(repo) == []


def test_malformed_sources_are_rejected(repo: Path) -> None:
    (repo / "lean-toolchain").write_text("nightly\n")
    with pytest.raises(ValueError, match="Lean release"):
        pm.read_facts(repo)
