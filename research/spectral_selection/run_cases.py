"""Produce small and moderate exact certificates, without benchmark clocks."""

from __future__ import annotations

import json
from fractions import Fraction as Q
from pathlib import Path

from instances import make, rounding_witness
from selection import solve, solve_at
from verify import verify_case


def run() -> dict:
    cases = [
        solve(make(n, kind), Q(1, 32))
        for n in (7, 12, 48, 192, 512)
        for kind in ("one-cluster", "two-clusters")
    ]
    for reward, penalty in (("0", "1"), ("1/2", "0"), ("1/2", "1")):
        instance = {
            "name": f"coincident-{reward}-{penalty}",
            "anchor": ["0", "0"],
            "points": [["0", "0"], ["0", "0"]],
            "rewards": [reward, reward],
            "penalty": penalty,
        }
        cases.append(solve(instance, Q(1, 100)))
    for n in (1, 2, 3, 4):
        cases.append(solve_at(rounding_witness(3, n, 16), n, 16))
    for case in cases:
        verify_case(case)
    return {
        "date": "2026-12-16",
        "base_research_commit": "3d261bb",
        "scope": "epsilon-optimal selections and intentionally coarse rounding-loss witnesses",
        "cases": cases,
    }


if __name__ == "__main__":
    folder = Path(__file__).parent / "results"
    folder.mkdir(exist_ok=True)
    (folder / "selection.json").write_text(json.dumps(run(), indent=2) + "\n")
