"""Compact PEP intervals backed by fixed periodic/geometric bound theorems.

No graph, flow, LP or explicit probability table is constructed. Exact rational
expansion is a separate, bounded operation. The per-certificate checker reuses
the universal theorem library; kernel replay is a separately charged setup.
"""

from __future__ import annotations

import json
from pathlib import Path

PROTOCOL = "geometric-analytic-interval-v1"
THEOREMS = {
    "lower": "OptimizationDynamics.ScalarPerturbation.Periodic.regret_lower_bound",
    "upper": "OptimizationDynamics.ScalarPerturbation.Geometric.expected_regret_le_closed",
}


def construct(horizon: int, accuracy_bits: int | None = None) -> dict:
    if type(horizon) is not int or horizon < 3 or len(str(horizon)) > 1024:
        raise ValueError("a horizon >=3 with at most 1024 decimal digits is required")
    block, residue = divmod(horizon - 3, 3)
    numerator, extra, threshold = ((13, 3, 3), (7, 2, 2), (5, 2, 1))[residue]
    exponent = block + extra
    maximum_bits = exponent - threshold
    bits = maximum_bits if accuracy_bits is None else accuracy_bits
    if type(bits) is not int or not 0 <= bits <= maximum_bits:
        raise ValueError("the analytic interval misses the requested dyadic width")
    center = 3 * horizon - (5 if horizon % 2 == 0 else 4)
    return {
        "protocol": PROTOCOL,
        "horizon": str(horizon),
        "game": "fixed scalar; unit endpoint losses; left ties; public action feedback",
        "learner_law": {"name": "bilateral-geometric-cap", "depth_cap": str(horizon - 1)},
        "lower": {"numerator": str(center), "denominator": 6},
        "upper": {
            "center_numerator": str(center),
            "center_denominator": 6,
            "correction_numerator": numerator,
            "correction_odd_denominator": 3,
            "correction_power_two": str(exponent),
        },
        "accuracy_bits": str(bits),
        "theorems": dict(THEOREMS),
        "resources": {
            "law_atoms_if_expanded": str(2 * horizon),
            "upper_denominator_bits_if_expanded": str(exponent + 1),
            "explicit_state_records": 0,
            "explicit_weight_records": 0,
            "integer_horizon_bits": horizon.bit_length(),
            "integer_exponent_bits": exponent.bit_length(),
        },
    }


def run() -> dict:
    from verify_geometric_pep import verify_case

    horizons = (*range(3, 65), 128, 512, 10_000, 10**9, 10**100)
    cases = [construct(t) for t in horizons]
    for case in cases:
        verify_case(case)
    return {
        "date": "2026-12-16",
        "base_research_commit": "a78868b",
        "scope": "theorem-dependent symbolic interval certificates, not new exact minimax values",
        "theory_cost_scope": "universal proof compilation/replay is separate from each certificate",
        "cases": cases,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "geometric_pep.json"
    target.write_text(json.dumps(run(), indent=2) + "\n")
