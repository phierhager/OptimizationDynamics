"""Tests for parallel shard execution and SQLite merging in build_api.py."""

from __future__ import annotations

import json
import sqlite3
import sys
from pathlib import Path
from unittest.mock import patch

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import build_api


def _make_shard(path: Path, modules: list[str], schema_ver: str = "1") -> None:
    conn = sqlite3.connect(str(path))
    try:
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS modules (
              name TEXT PRIMARY KEY,
              source_url TEXT
            );
            CREATE TABLE IF NOT EXISTS schema_meta (
              key TEXT PRIMARY KEY,
              value TEXT
            );
            """
        )
        conn.execute(
            "INSERT OR REPLACE INTO schema_meta (key, value) VALUES (?, ?)",
            ("version", schema_ver),
        )
        for mod in modules:
            conn.execute(
                "INSERT OR REPLACE INTO modules (name, source_url) VALUES (?, ?)",
                (mod, f"https://example/{mod}.lean"),
            )
        conn.commit()
    finally:
        conn.close()


def test_parse_null_env_preserves_equals() -> None:
    env = build_api.parse_null_env(b"PATH=/a:/b\0FLAGS=x=1=y\0\0EMPTY=\0")
    assert env == {"PATH": "/a:/b", "FLAGS": "x=1=y", "EMPTY": ""}


def test_partition_modules_balanced_and_ordered() -> None:
    mods = ["A", "B", "C", "D", "E"]
    assert build_api.partition_modules(mods, 2) == [["A", "B", "C"], ["D", "E"]]
    assert build_api.partition_modules(mods, 10) == [["A"], ["B"], ["C"], ["D"], ["E"]]
    assert build_api.partition_modules([], 4) == []


def test_merge_sqlite_shards_combines_all_tables(tmp_path: Path) -> None:
    s0 = tmp_path / "api-docs-0.db"
    s1 = tmp_path / "api-docs-1.db"
    out = tmp_path / "api-docs.db"
    _make_shard(s0, ["Mod.A", "Mod.B"])
    _make_shard(s1, ["Mod.C"])

    build_api.merge_sqlite_shards([s0, s1], out)

    conn = sqlite3.connect(str(out))
    try:
        rows = conn.execute("SELECT name FROM modules ORDER BY name").fetchall()
        meta = conn.execute("SELECT key, value FROM schema_meta").fetchall()
    finally:
        conn.close()
    assert rows == [("Mod.A",), ("Mod.B",), ("Mod.C",)]
    assert meta == [("version", "1")]


def test_build_api_runs_single_with_captured_env_and_merges(tmp_path: Path) -> None:
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs/project.toml").write_text(
        '[project]\nrepository = "o/r"\nversion = "0.1.0"\n', encoding="utf-8"
    )
    (tmp_path / "docs/references.bib").write_text("", encoding="utf-8")
    (tmp_path / "docbuild").mkdir()
    fake_tool = "/usr/bin/fake-doc-gen4"
    commands: list[tuple[list[str], dict[str, str] | None]] = []

    def fake_run(cmd: list[str], cwd: Path, check: bool, env: dict[str, str] | None = None) -> None:
        del cwd, check
        commands.append((cmd, env))
        if len(cmd) >= 2 and cmd[1] == "single":
            build_dir = Path(cmd[3])
            shard_path = build_dir / cmd[5]
            _make_shard(shard_path, [cmd[4]])

    with (
        patch.object(build_api, "scan_imports", return_value={"M.A", "M.B", "M.C"}),
        patch.object(build_api, "inputs_fingerprint", return_value="abc123"),
        patch("subprocess.run", side_effect=fake_run),
        patch(
            "subprocess.check_output",
            side_effect=[json.dumps(fake_tool).encode(), b"LEAN_PATH=/fake\0"],
        ) as mock_co,
    ):
        build_api.build_api(tmp_path, preview=True, jobs=2)

    assert mock_co.call_count == 2
    assert mock_co.call_args_list[1].args[0] == ["lake", "env", "printenv", "-0"]

    single_cmds = [cmd for cmd, _ in commands if len(cmd) >= 2 and cmd[1] == "single"]
    assert len(single_cmds) == 3
    assert all(cmd[0] == fake_tool for cmd in single_cmds)
    assert all(env == {"LEAN_PATH": "/fake"} for cmd, env in commands if cmd[0] == fake_tool)

    output = tmp_path / build_api.API_OUTPUT
    assert (output / "release-build.json").is_file()
    assert not (output / "api-docs.db").exists()
    assert not list(output.glob("api-docs-*.db"))


def test_default_jobs_validates_env(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("DOCGEN_JOBS", "0")
    with pytest.raises(ValueError, match="DOCGEN_JOBS"):
        build_api.default_jobs()
    monkeypatch.setenv("DOCGEN_JOBS", "3")
    assert build_api.default_jobs() == 3
