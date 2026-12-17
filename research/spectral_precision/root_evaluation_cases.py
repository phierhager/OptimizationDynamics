"""Earlier path workloads and two predeclared shared-square-factor controls."""

from __future__ import annotations

from fractions import Fraction as Q

from placements import integral_circle
from squared_cases import make_case as earlier_case

BACKENDS = ("expanded-gmp", "geometric-gmp", "arithmetic-gmp")
DECISIONS = ("squared-eight", "squared-uniform")
POLICIES = (*DECISIONS, *(f"{b}:{d}" for b in BACKENDS for d in DECISIONS))
SHARED_POLICIES = ("gaussian-primitive", "gaussian-oriented")
CASE_COUNT = 16


def policies_for(index: int) -> tuple:
    """Retain both earlier shared-scalar routes where their precision cap permits."""
    return (*POLICIES, *SHARED_POLICIES) if index in (12, 13) else POLICIES


def make_case(index: int) -> tuple[dict, Q]:
    """Retain the twelve prior cases and charge the full transformed inputs."""
    if 0 <= index < 12:
        return earlier_case(index)
    if index not in (12, 13, 14, 15):
        raise ValueError("unknown root-evaluation workload")
    factors, height = ((3, 1024), (4, 4096))[(index - 12) % 2]
    case = integral_circle(factors)
    real = (1 << height) + 1

    def transform(point: list) -> list[str]:
        x, y = map(int, point)
        return [str(real * x - y), str(x + real * y)]

    return {
        "name": f"{case['name']}-g{height}" + ("-fine" if index >= 14 else ""),
        "anchor": transform(case["anchor"]),
        "points": [transform(p) for p in case["points"]],
    }, Q(1, 64 * (1 << height) if index >= 14 else 64)
