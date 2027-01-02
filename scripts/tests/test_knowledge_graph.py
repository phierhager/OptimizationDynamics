import json
import math
import random
import shutil
from array import array
from pathlib import Path
from typing import Any

import pytest

import knowledge_graph as kg
from graph_layout import Circle, TreeNode, enclose, pack_tree, spiral, spiral_radius
from project_metadata import MATHLIB_DOCS

ROOT = Path(__file__).resolve().parents[2]

PROJECT_TOML = """
[project]
title = "Test library"
repository = "owner/test"

[[topics]]
id = "core"
title = "Core"
summary = "The core."
declarations = ["OptimizationDynamics.Op.bound", "OptimizationDynamics.absent"]
"""

BIB = """
@book{src2026,
  title = {A source},
  author = {A. Author},
  year = {2026},
  url = {https://example.org/source}
}
"""

PROJECT_SOURCE = "\n".join(
    [
        "structure Op where",
        "  value : Nat",
        "",
        "/-- A bound; see `le_refl` and `Op.zero`. -/",
        "theorem Op.bound : True := trivial",
        "def Op.zero : Op := ⟨0⟩",
        "theorem Op.cited : True := trivial",
    ]
)


def row(name: str, kind: str, module: str, t: list[str], v: list[str], **data: Any) -> str:
    return json.dumps({"n": name, "k": kind, "m": module, "t": t, "v": v, **data})


def decode(blob: bytes, offset: int) -> tuple[list[tuple[int, int]], int]:
    """Mirror of the viewer's decoder for one adjacency list."""

    def read(position: int) -> tuple[int, int]:
        value, shift = 0, 0
        while True:
            byte = blob[position]
            position += 1
            value |= (byte & 0x7F) << shift
            shift += 7
            if byte < 0x80:
                return value, position

    length, offset = read(offset)
    entries, previous = [], 0
    for _ in range(length):
        value, offset = read(offset)
        previous += value >> 3
        entries.append((previous, value & 7))
    return entries, offset


@pytest.fixture
def library(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    root = tmp_path / "repo"
    (root / "docs").mkdir(parents=True)
    shutil.copyfile(ROOT / kg.CONFIG, root / kg.CONFIG)
    (root / "docs/project.toml").write_text(PROJECT_TOML)
    (root / "docs/references.bib").write_text(BIB)
    manifest = {
        "name": "OptimizationDynamics",
        "packagesDir": ".lake/packages",
        "packages": [
            {
                "name": "mathlib",
                "url": "https://github.com/leanprover-community/mathlib4",
                "rev": "f" * 40,
            }
        ],
    }
    (root / "lake-manifest.json").write_text(json.dumps(manifest))
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
    (root / "OptimizationDynamics").mkdir()
    (root / "OptimizationDynamics/Core.lean").write_text(PROJECT_SOURCE)
    mathlib = root / ".lake/packages/mathlib/Mathlib/Order"
    mathlib.mkdir(parents=True)
    (mathlib / "Basic.lean").write_text("-- upstream\n")
    monkeypatch.setattr(
        kg,
        "registry_records",
        lambda _root: {
            "OptimizationDynamics.Op.bound": {
                "id": "R1",
                "lifecycle": "active",
                "doi": "10.0/test",
            }
        },
    )
    project = "OptimizationDynamics.Core"
    lines = [
        row("Mathlib.le", "definition", "Mathlib.Order.Basic", [], [], doc="A `relation`."),
        row("Mathlib.le_refl", "theorem", "Mathlib.Order.Basic", ["Mathlib.le"], []),
        row("OptimizationDynamics.Op", "structure", project, [], [], r=[1, 2]),
        row(
            "OptimizationDynamics.Op.bound",
            "theorem",
            project,
            ["OptimizationDynamics.Op"],
            ["Mathlib.le_refl"],
            r=[4, 5],
            doc="A bound; see `Mathlib.le_refl` and `Op.zero`.",
            prov={"kind": "cite", "key": "src2026", "decl": "x"},
            main=True,
        ),
        row("OptimizationDynamics.Op.zero", "definition", project, [], [], r=[6, 6]),
        row(
            "OptimizationDynamics.Op.cited",
            "theorem",
            project,
            [],
            [],
            r=[7, 7],
            prov={"kind": "cite", "key": "src2026"},
        ),
    ]
    (root / "export.jsonl").write_text("\n".join(lines) + "\n")
    return root


def edges_of(
    data: Path, meta: Any
) -> dict[str, tuple[list[tuple[int, int]], list[tuple[int, int]]]]:
    names = (data / "names.txt").read_text(encoding="utf-8").splitlines()
    result = {}
    for start, path in zip(meta["edge_shards"], meta["edge_paths"], strict=True):
        blob = (data / path).read_bytes()
        offset, node = 0, start
        while offset < len(blob):
            outgoing, offset = decode(blob, offset)
            incoming, offset = decode(blob, offset)
            result[names[node]] = (outgoing, incoming)
            node += 1
    return result


def test_build_separates_verified_dependencies_from_inferred_relationships(
    library: Path,
) -> None:
    data = library / "out"
    meta = kg.build(library, library / "export.jsonl", data, revision="a" * 40)
    names = (data / "names.txt").read_text(encoding="utf-8").splitlines()
    node = {name: i for i, name in enumerate(names)}
    edges = edges_of(data, meta)
    assert len(edges) == meta["count"] == 6

    def targets(name: str) -> set[tuple[str, str]]:
        return {(names[t], kg.EDGE_KINDS[k][0]) for t, k in edges[name][0]}

    bound = "OptimizationDynamics.Op.bound"
    # Verified: exactly the exported statement and proof dependencies.
    assert {e for e in targets(bound) if e[1] in ("statement", "proof")} == {
        ("OptimizationDynamics.Op", "statement"),
        ("Mathlib.le_refl", "proof"),
    }
    # Inferred: documentation mention resolved in the namespace, never duplicating a verified
    # edge (`Mathlib.le_refl` is a proof dependency, so its mention adds nothing).
    assert ("OptimizationDynamics.Op.zero", "mention") in targets(bound)
    assert ("Mathlib.le_refl", "mention") not in targets(bound)
    assert ("OptimizationDynamics.Op", "namespace") in targets("OptimizationDynamics.Op.zero")
    # Shared literature: a star around the main result.
    assert targets("OptimizationDynamics.Op.cited") == {
        (bound, "source"),
        ("OptimizationDynamics.Op", "namespace"),
    }
    # Incoming lists mirror outgoing ones.
    for name, (outgoing, _) in edges.items():
        for target, kind in outgoing:
            assert (node[name], kind) in edges[names[target]][1]
    verified = {k["id"]: k["verified"] for k in meta["edge_kinds"]}
    assert verified == {
        "statement": True,
        "proof": True,
        "mention": False,
        "source": False,
        "namespace": False,
    }
    counts = {k["id"]: k["count"] for k in meta["edge_kinds"]}
    assert counts["statement"] == 2 and counts["proof"] == 1

    # Node table: float32 positions, module indices, kinds, flags and ranks.
    raw = (data / "nodes.bin").read_bytes()
    count, width = meta["count"], meta["module_index_bytes"]
    assert len(raw) == count * (8 + width + 3)
    flags = raw[count * (8 + width) + count : count * (8 + width) + 2 * count]
    bits = meta["flags"]
    assert flags[node[bound]] & bits["project"]
    assert flags[node[bound]] & bits["registry"] and flags[node[bound]] & bits["doi"]
    assert flags[node[bound]] & bits["main"] and flags[node[bound]] & bits["topic"]
    assert flags[node[bound]] & bits["cited"]
    assert not flags[node["Mathlib.le"]] & bits["project"]
    assert meta["topics"][0]["nodes"] == [node[bound]]
    assert meta["topics"][0]["missing"] == ["OptimizationDynamics.absent"]
    assert meta["sources"]["src2026"]["year"] == "2026"

    # Project records (with their Lean source) and quoted upstream documentation are apart.
    details: dict[str, Any] = {}
    for start, path in zip(meta["detail_shards"], meta["detail_paths"], strict=True):
        group = path.split("/")[0]
        for offset, record in enumerate(json.loads((data / path).read_text())):
            details[names[start + offset]] = (group, record)
    assert details["Mathlib.le"] == (kg.UPSTREAM, {"doc": "A `relation`."})
    group, record = details[bound]
    assert group == "details"
    assert (
        record["src"]
        == "/-- A bound; see `le_refl` and `Op.zero`. -/\ntheorem Op.bound : True := trivial"
    )
    assert record["reg"]["id"] == "R1"
    assert "decl" not in record["prov"]
    package = meta["packages"][meta["modules"][0][6]]
    assert package["rev"] in ("a" * 40, "f" * 40)
    assert meta["docs"] == {"project": None, "registry": None, "external": MATHLIB_DOCS}

    with pytest.raises(ValueError, match="fresh"):
        kg.build(library, library / "export.jsonl", data)


def test_active_registry_results_must_be_in_the_graph(
    library: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(
        kg, "registry_records", lambda _root: {"Gone.result": {"lifecycle": "active"}}
    )
    with pytest.raises(ValueError, match=r"Gone\.result"):
        kg.build(library, library / "export.jsonl", library / "out")
    assert not (library / "out").exists()


def test_historical_registry_bindings_may_be_absent(
    library: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(
        kg,
        "registry_records",
        lambda _root: {
            "Old.name": {"lifecycle": "active", "historical": True},
            "OptimizationDynamics.Op.bound": {
                "id": "R1",
                "urn": "urn:od:R1",
                "version": 1,
                "title": "Bound",
                "statement": "True",
                "assumptions": [],
                "lifecycle": "active",
                "status": "kernel-checked",
                "confidence": "not_claimed",
                "introduced": "2026-01-01",
                "proof_commit": "a" * 40,
                "page": "registry/R1/v1.html",
            },
        },
    )
    kg.build(library, library / "export.jsonl", library / "out")
    assert (library / "out/meta.json").is_file()


def test_site_section_links_the_api_and_registry(library: Path) -> None:
    site = library / "site-out"
    (library / "site/graph").mkdir(parents=True)
    for name in kg.ASSETS:
        shutil.copyfile(ROOT / "site/graph" / name, library / "site/graph" / name)
    body = kg.site_section(library, library / "export.jsonl", site, "b" * 40)
    assert 'data-base="graph/"' in body and 'src="graph/graph.js"' in body
    meta = json.loads((site / "graph/data/meta.json").read_text())
    assert meta["docs"]["project"] == "api/" and meta["docs"]["registry"] == ""
    assert (site / "graph/graph.js").is_file() and (site / "graph/graph.css").is_file()
    report = kg.summary(meta)
    assert "6 declarations in 2 modules" in report
    assert "- Used in the statement: 2 (verified)" in report
    assert "- Shares a literature source: 1 (inferred)" in report


@pytest.mark.parametrize(
    ("lines", "message"),
    [
        ([row("A", "theorem", "M", [], []), row("A", "theorem", "M", [], [])], "duplicate"),
        ([row("A", "lemma", "M", [], [])], "unknown"),
        ([row("A", "theorem", "M", ["B"], [])], "non-node"),
        ([], "empty"),
    ],
)
def test_malformed_exports_are_rejected(tmp_path: Path, lines: list[str], message: str) -> None:
    path = tmp_path / "export.jsonl"
    path.write_text("".join(line + "\n" for line in lines))
    with pytest.raises(ValueError, match=message):
        kg.read_export(path)


def test_adjacency_encoding_round_trips() -> None:
    entries = array("Q", [5 * 8 + 1, 0 * 8 + 0, 300 * 8 + 4, 5 * 8 + 1, 70000 * 8 + 2])
    blob = bytearray()
    kg.encode_adjacency(entries, blob)
    kg.encode_adjacency(array("Q"), blob)
    first, offset = decode(bytes(blob), 0)
    assert first == [(0, 0), (5, 1), (300, 4), (70000, 2)]
    assert decode(bytes(blob), offset) == ([], len(blob))


def test_shards_respect_budget_and_group_boundaries(tmp_path: Path) -> None:
    writer = kg.ShardWriter(tmp_path, ".json", budget=12)
    for node, group in enumerate(["a", "a", "a", "b", "b"]):
        writer.add(node, b'"xxxx"', group)
    writer.close()
    assert writer.starts == [0, 2, 3]
    assert writer.paths == ["a/0000.json", "a/0001.json", "b/0002.json"]
    assert json.loads((tmp_path / "b/0002.json").read_text()) == ["xxxx", "xxxx"]


def test_mentions_resolve_like_lean_namespaces() -> None:
    names = {"A.B.f": 1, "A.g": 2, "h": 3}
    assert kg.resolve_mention("f", "A.B.thm", names) == 1
    assert kg.resolve_mention("g", "A.B.thm", names) == 2
    assert kg.resolve_mention("h", "A.B.thm", names) == 3
    assert kg.resolve_mention("f", "A.thm", names) is None
    assert kg.resolve_mention("x ≤ y", "A.thm", names) is None


def test_configuration_drives_the_exporter() -> None:
    config = kg.load_config(ROOT)
    args = config.exporter_args()
    assert args[:2] == ["--root", config.roots[0]]
    assert "--detail" in args and config.project in config.detail
    assert kg.label("FixedPoint", {}) == "Fixed point"
    assert kg.label("Mathlib.Data.NNReal", {}) == "NNReal"
    assert kg.label("Mathlib.CStarAlgebra", {}) == "CStarAlgebra"
    assert kg.label("Mathlib", {"Mathlib": "mathlib"}) == "mathlib"


def test_circle_packing_is_disjoint_and_enclosed() -> None:
    rng = random.Random(7)
    root = TreeNode("")
    for d in range(6):
        directory = TreeNode(f"D{d}", root)
        root.children.append(directory)
        for m in range(rng.randint(1, 30)):
            directory.children.append(
                TreeNode(f"D{d}.M{m}", directory, weight=rng.randint(1, 400), module=m)
            )
    pack_tree(root, lambda _a, _b: 0.0)
    for node in root.walk():
        children = node.children
        for i, a in enumerate(children):
            gap = math.dist((a.circle.x, a.circle.y), (node.circle.x, node.circle.y))
            assert gap + a.circle.r <= node.circle.r + 1e-6
            for b in children[i + 1 :]:
                distance = math.dist((a.circle.x, a.circle.y), (b.circle.x, b.circle.y))
                assert distance >= a.circle.r + b.circle.r - 1e-6
        if node.is_leaf:
            points = spiral(int(node.weight))
            assert max(math.hypot(x, y) for x, y in points) < node.circle.r


def test_enclosing_circle_and_spiral() -> None:
    circles = [Circle(1, 0, 0), Circle(1, 4, 0), Circle(0.5, 2, 3)]
    outer = enclose(circles, random.Random(1))
    for c in circles:
        assert math.dist((c.x, c.y), (outer.x, outer.y)) + c.r <= outer.r + 1e-9
    points = spiral(500)
    assert len(set(points)) == 500
    assert max(math.hypot(x, y) for x, y in points) < spiral_radius(500)
