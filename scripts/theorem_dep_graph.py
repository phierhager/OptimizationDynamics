#!/usr/bin/env python3
"""Build and verify the OptimizationDynamics module and theorem dependency DAG (27.19).

Parses imports and theorem tags (`@[main_result]`, `@[convergence]`, `@[complexity]`) across
`OptimizationDynamics/**/*.lean`, verifies that the import graph is a DAG (zero strongly
connected components of size > 1), computes topological layers, longest dependency depth,
and fan-in/fan-out hubs, and optionally writes JSON or a Markdown report with a Mermaid diagram.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(OptimizationDynamics(?:\.[A-Za-z0-9_']+)+)\b",
    re.MULTILINE,
)
ATTR_RE = re.compile(r"@\[(?:main_result|convergence|complexity)\b")
DECL_RE = re.compile(
    r"^\s*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)


def module_name_from_path(root: Path, path: Path) -> str:
    """Return the dotted Lean module name for `path` relative to `root`."""
    rel = path.relative_to(root).with_suffix("")
    return ".".join(rel.parts)


def parse_lean_file(path: Path) -> tuple[list[str], int]:
    """Return sorted imported modules and tagged-result count for a Lean file."""
    text = path.read_text(encoding="utf-8")
    imports = sorted(set(IMPORT_RE.findall(text)))
    tagged_count = len(ATTR_RE.findall(text))
    return imports, tagged_count


def analyze_graph(nodes: list[str], edges: dict[str, list[str]]) -> dict[str, Any]:
    """Analyze a directed dependency graph (`edges[u]` lists modules `u` imports).

    Returns topological layers, SCC cycle report, depth, and fan-in / fan-out hubs.
    """
    node_set = set(nodes)
    clean_edges = {u: sorted(v for v in set(edges.get(u, [])) if v in node_set) for u in nodes}

    # Reverse adjacency: dependents[v] = modules that import v
    dependents: dict[str, list[str]] = defaultdict(list)
    indeg: dict[str, int] = {u: len(clean_edges[u]) for u in nodes}
    for u, deps in clean_edges.items():
        for v in deps:
            dependents[v].append(u)

    queue = deque(sorted(u for u, d in indeg.items() if d == 0))
    topo_order: list[str] = []
    depth: dict[str, int] = {}

    while queue:
        u = queue.popleft()
        topo_order.append(u)
        depth[u] = 0 if not clean_edges[u] else 1 + max(depth[v] for v in clean_edges[u])
        for w in dependents[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                queue.append(w)

    cycle_nodes = sorted(node_set - set(topo_order))
    is_dag = len(cycle_nodes) == 0

    layers: dict[int, list[str]] = defaultdict(list)
    for u in topo_order:
        layers[depth[u]].append(u)

    fan_in = sorted(((u, len(dependents[u])) for u in nodes), key=lambda kv: (-kv[1], kv[0]))
    fan_out = sorted(((u, len(clean_edges[u])) for u in nodes), key=lambda kv: (-kv[1], kv[0]))

    edge_count = sum(len(v) for v in clean_edges.values())
    max_depth = max(depth.values(), default=0)

    return {
        "node_count": len(nodes),
        "edge_count": edge_count,
        "is_dag": is_dag,
        "cycle_nodes": cycle_nodes,
        "max_depth": max_depth,
        "layer_sizes": {str(k): len(layers[k]) for k in sorted(layers)},
        "top_fan_in": [{"module": u, "dependents": c} for u, c in fan_in[:10]],
        "top_fan_out": [{"module": u, "imports": c} for u, c in fan_out[:10]],
        "topo_order": topo_order,
    }


def section_of(mod: str) -> str:
    """Return the top-level section prefix (first two dotted components) of `mod`."""
    parts = mod.split(".")
    if len(parts) >= 2:
        return ".".join(parts[:2])
    return mod


def build_section_mermaid(
    edges: dict[str, list[str]],
    tagged_by_mod: dict[str, int],
) -> str:
    """Render a section-level Mermaid flowchart from module dependency edges."""
    sec_tagged: dict[str, int] = defaultdict(int)
    sec_mods: dict[str, int] = defaultdict(int)
    sec_edges: set[tuple[str, str]] = set()
    for u, deps in edges.items():
        su = section_of(u)
        sec_mods[su] += 1
        sec_tagged[su] += tagged_by_mod.get(u, 0)
        for v in deps:
            if v not in edges:
                continue
            sv = section_of(v)
            if su not in {sv, "OptimizationDynamics.All"}:
                sec_edges.add((sv, su))

    def nid(s: str) -> str:
        return re.sub(r"[^A-Za-z0-9_]", "_", s)

    lines = ["```mermaid", "flowchart LR"]
    for s in sorted(sec_mods):
        if s == "OptimizationDynamics.All":
            continue
        short = s.removeprefix("OptimizationDynamics.")
        lines.append(f'  {nid(s)}["{short} ({sec_mods[s]} mods, {sec_tagged[s]} tagged)"]')
    for sv, su in sorted(sec_edges):
        lines.append(f"  {nid(sv)} --> {nid(su)}")
    lines.append("```")
    return "\n".join(lines)


def scan_repo(repo_root: Path) -> tuple[dict[str, list[str]], dict[str, int]]:
    """Scan all Lean files under `OptimizationDynamics/` for imports and tags."""
    pkg_dir = repo_root / "OptimizationDynamics"
    edges: dict[str, list[str]] = {}
    tagged: dict[str, int] = {}
    for path in sorted(pkg_dir.rglob("*.lean")):
        mod = module_name_from_path(repo_root, path)
        deps, count = parse_lean_file(path)
        edges[mod] = deps
        tagged[mod] = count
    return edges, tagged


def main(argv: list[str] | None = None) -> int:
    """Run the dependency DAG analyzer and checker CLI."""
    parser = argparse.ArgumentParser(description="Analyze OptimizationDynamics dependency DAG.")
    parser.add_argument("--root", type=Path, default=Path(), help="Repository root.")
    parser.add_argument("--json", type=Path, default=None, help="Write JSON summary to file.")
    parser.add_argument("--mermaid", type=Path, default=None, help="Write Mermaid graph doc.")
    parser.add_argument(
        "--check-dag",
        action="store_true",
        help="Exit non-zero if any import cycle is detected.",
    )
    args = parser.parse_args(argv)

    edges, tagged = scan_repo(args.root.resolve())
    report = analyze_graph(sorted(edges), edges)
    report["total_tagged_results"] = sum(tagged.values())

    if args.json is not None:
        args.json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.mermaid is not None:
        mermaid = build_section_mermaid(edges, tagged)
        args.mermaid.write_text(mermaid + "\n", encoding="utf-8")

    print(
        f"Theorem dependency graph: {report['node_count']} modules, "
        f"{report['edge_count']} edges, max_depth={report['max_depth']}, "
        f"is_dag={report['is_dag']}, tagged={report['total_tagged_results']}"
    )
    if args.check_dag and not report["is_dag"]:
        print(f"ERROR: cycles detected involving {report['cycle_nodes']}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
