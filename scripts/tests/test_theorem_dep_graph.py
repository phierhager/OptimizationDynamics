"""Unit tests for scripts/theorem_dep_graph.py (27.19)."""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import theorem_dep_graph as tdg


def test_analyze_dag_properties() -> None:
    edges = {
        "OptimizationDynamics.A": [],
        "OptimizationDynamics.B": ["OptimizationDynamics.A"],
        "OptimizationDynamics.C": ["OptimizationDynamics.A", "OptimizationDynamics.B"],
    }
    report = tdg.analyze_graph(sorted(edges), edges)
    assert report["is_dag"] is True
    assert report["cycle_nodes"] == []
    assert report["node_count"] == 3
    assert report["edge_count"] == 3
    assert report["max_depth"] == 2
    assert report["topo_order"] == [
        "OptimizationDynamics.A",
        "OptimizationDynamics.B",
        "OptimizationDynamics.C",
    ]
    assert report["top_fan_in"][0] == {"module": "OptimizationDynamics.A", "dependents": 2}


def test_analyze_detects_cycle() -> None:
    edges = {
        "OptimizationDynamics.A": ["OptimizationDynamics.B"],
        "OptimizationDynamics.B": ["OptimizationDynamics.A"],
        "OptimizationDynamics.Leaf": [],
    }
    report = tdg.analyze_graph(sorted(edges), edges)
    assert report["is_dag"] is False
    assert report["cycle_nodes"] == ["OptimizationDynamics.A", "OptimizationDynamics.B"]


def test_mermaid_renders_sections() -> None:
    edges = {
        "OptimizationDynamics.Meta.Taxonomy": [],
        "OptimizationDynamics.Unification.CostRewardBridge": ["OptimizationDynamics.Meta.Taxonomy"],
    }
    tagged = {
        "OptimizationDynamics.Meta.Taxonomy": 0,
        "OptimizationDynamics.Unification.CostRewardBridge": 9,
    }
    out = tdg.build_section_mermaid(edges, tagged)
    assert out.startswith("```mermaid")
    assert "OptimizationDynamics_Meta --> OptimizationDynamics_Unification" in out
    assert "9 tagged" in out


def test_repo_import_graph_is_dag() -> None:
    repo_root = Path(__file__).resolve().parents[2]
    edges, tagged = tdg.scan_repo(repo_root)
    report = tdg.analyze_graph(sorted(edges), edges)
    assert report["is_dag"] is True
    assert report["node_count"] >= 100
    assert sum(tagged.values()) > 0
