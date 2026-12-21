from pathlib import Path

from check_duplication import (
    ALLOWED_TYPE_COLLISIONS,
    find_duplicates,
    main,
    scan_lean_source,
    scan_library,
    strip_nested_block_comments,
)


def test_strip_nested_block_comments_preserves_lines_and_strings() -> None:
    src = '/- outer /- nested\ncomment -/ end -/\ndef keep := "/- not comment -/"\n'
    out = strip_nested_block_comments(src)
    lines = out.splitlines()
    assert len(lines) == 3
    assert lines[2] == 'def keep := "/- not comment -/"'


def test_scan_handles_unicode_identifiers_namespaces_and_exclusions() -> None:
    src = """
namespace OptimizationDynamics.Demo
section Helpers
def coordPullbackₗᵢ := 1
def coordPullback := 2
private def hidden := 3
local def localOnly := 4
theorem someThm : True := trivial
structure Box where
  x : Nat
/-- doc with `def fake := 0` -/
end Helpers
def _root_.TopLevelDef := 5
end OptimizationDynamics.Demo
"""
    decls = scan_lean_source(src, "Demo.lean")
    fqns = [d.fqn for d in decls]
    assert fqns == [
        "OptimizationDynamics.Demo.coordPullbackₗᵢ",
        "OptimizationDynamics.Demo.coordPullback",
        "OptimizationDynamics.Demo.Box",
        "TopLevelDef",
    ]
    assert decls[2].kind == "structure"


def test_find_duplicates_and_type_collision_allowlist() -> None:
    a = scan_lean_source("namespace A\nstructure Foo where\ndef bar := 1\nend A\n", "A.lean")
    b = scan_lean_source("namespace B\nstructure Foo where\nend B\n", "B.lean")
    c = scan_lean_source("namespace A\ndef bar := 2\nend A\n", "C.lean")
    dup_fqns, all_coll, unexpected = find_duplicates(
        a + b + c,
        allowed_type_collisions={"Foo": frozenset({"A.Foo", "B.Foo"})},
    )
    assert list(dup_fqns.keys()) == ["A.bar"]
    assert list(all_coll.keys()) == ["Foo"]
    assert unexpected == {}

    _, _, strict_unexpected = find_duplicates(
        a + b,
        allowed_type_collisions={"Foo": frozenset({"A.Foo", "B.Foo"})},
        strict=True,
    )
    assert list(strict_unexpected.keys()) == ["Foo"]


def test_cli_check_passes_on_clean_tree_and_fails_on_duplicate(tmp_path: Path) -> None:
    lib = tmp_path / "OptimizationDynamics"
    lib.mkdir()
    (lib / "One.lean").write_text("namespace X\ndef alpha := 1\nend X\n", encoding="utf-8")
    (lib / "Two.lean").write_text("namespace X\ndef beta := 2\nend X\n", encoding="utf-8")
    assert main(["--root", str(lib), "--check"]) == 0

    (lib / "Two.lean").write_text("namespace X\ndef alpha := 2\nend X\n", encoding="utf-8")
    assert main(["--root", str(lib), "--check"]) == 1


def test_repository_has_no_duplicate_fqns_or_unexpected_type_collisions() -> None:
    repo_lib = Path(__file__).resolve().parents[2] / "OptimizationDynamics"
    decls = scan_library(repo_lib)
    assert len(decls) > 3000
    dup_fqns, all_coll, unexpected = find_duplicates(
        decls,
        allowed_type_collisions=ALLOWED_TYPE_COLLISIONS,
    )
    assert dup_fqns == {}
    assert unexpected == {}
    assert set(all_coll.keys()).issubset(ALLOWED_TYPE_COLLISIONS.keys())
