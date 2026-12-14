from pathlib import Path

import pytest

from lean_headers import LEAN_HEADER
from pin_statements import CHUNK, read_names, render, render_parts


def test_read_names(tmp_path: Path) -> None:
    f = tmp_path / "pinned.txt"
    f.write_text("# comment\nA.b  # trailing\n\nC.d\n", encoding="utf-8")
    assert read_names(f) == ["A.b", "C.d"]


def test_read_names_rejects_duplicates(tmp_path: Path) -> None:
    f = tmp_path / "pinned.txt"
    f.write_text("A.b\nA.b\n", encoding="utf-8")
    with pytest.raises(SystemExit):
        read_names(f)


def test_render() -> None:
    out = render(["A.b"], ["@A.b : True"])
    assert "/--\ninfo: @A.b : True\n-/\n#guard_msgs (whitespace := lax) in\n#check @A.b\n" in out
    assert out.startswith(f"{LEAN_HEADER}import OptimizationDynamics.All\n")


def test_render_parts_chunks() -> None:
    names = [f"A.n{i}" for i in range(CHUNK + 3)]
    msgs = [f"@{n} : True" for n in names]
    parts = render_parts(names, msgs)
    assert list(parts) == ["Part01.lean", "Part02.lean"]
    assert parts["Part01.lean"].count("#check @") == CHUNK
    assert parts["Part02.lean"].count("#check @") == 3
    assert "part 2" in parts["Part02.lean"]
