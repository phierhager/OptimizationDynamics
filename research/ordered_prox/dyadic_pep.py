"""Bit-minimal ordinary dyadic enclosures of the geometric PEP interval.

The actor never expands the geometric remainder. Both endpoints and the
common denominator are ordinary integers, rather than symbolic real numbers.
The fixed optimization theorems are reused; this does not find exact minimax
values. The independent checker does not use this precision-selection rule.
"""

from __future__ import annotations

import json
from pathlib import Path

from geometric_pep import construct as symbolic_interval

PROTOCOL = "geometric-dyadic-enclosure-v1"
MAX_OUTPUT_BITS = 4096


def construct(horizon: int, accuracy_bits: int) -> dict:
    # The retained capsule caps every decimal natural at 1024 digits. Leave
    # room for its center and 2*T fields; do not alter its frozen interface.
    if type(horizon) is not int or horizon < 3 or len(str(horizon)) > 1023:
        raise ValueError("a horizon >=3 with at most 1023 decimal digits is required")
    if type(accuracy_bits) is not int or not 0 <= accuracy_bits <= MAX_OUTPUT_BITS:
        raise ValueError("explicit output requires 0..4096 accuracy bits")
    capsule = symbolic_interval(horizon, accuracy_bits)
    block, residue = divmod(horizon - 3, 3)
    if accuracy_bits == 0:
        guard = horizon in (3, 5, 7)
    else:
        guard = (residue == 1 and accuracy_bits == block) or (
            residue == 2 and accuracy_bits == block + 1
        )
    precision = accuracy_bits + int(guard)
    denominator = 1 << precision
    center = int(capsule["lower"]["numerator"])
    lower = center * denominator // 6
    upper = lower + (1 << (precision - accuracy_bits))
    return {
        "protocol": PROTOCOL,
        "analytic_interval": capsule,
        "grid_precision_bits": precision,
        "lower_numerator": str(lower),
        "upper_numerator": str(upper),
        "denominator": str(denominator),
    }


def run() -> dict:
    from verify_dyadic_pep import verify_case

    cases = []
    for horizon in range(3, 257):
        maximum = int(symbolic_interval(horizon)["accuracy_bits"])
        for bits in sorted({0, min(8, maximum), max(0, maximum - 1), maximum}):
            cases.append(construct(horizon, bits))
    for horizon in (10**9, 10**100, 10**1000):
        for bits in (0, 8, 64, 4096):
            cases.append(construct(horizon, bits))
    for case in cases:
        verify_case(case)
    return {
        "date": "2026-12-16",
        "base_research_commit": "069ff9c",
        "scope": "minimal common dyadic grid enclosing the two fixed analytic bounds",
        "cases": cases,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "dyadic_pep.json"
    target.write_text(json.dumps(run(), indent=2) + "\n")
