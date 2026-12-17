"""Predeclared common-scalar workloads with ordinary, fine and excess accuracy."""

from __future__ import annotations

from fractions import Fraction as Q

from placements import integral_circle

METHODS = ("expanded-python", "expanded-gmp", "arithmetic-gmp", "rational-auto")
BASE_POLICIES = (*METHODS, "path-arithmetic-uniform")
LEGACY_POLICIES = ("gaussian-primitive", "gaussian-oriented")
HEIGHTS = (8, 128, 1024, 4096)
CASE_COUNT = 26


def policies_for(index: int) -> tuple:
    """Keep earlier numerical routes wherever their unchanged 512-bit cap permits."""
    legacy = index in (24, 25) or index < 12 or index % 3 == 0
    return (*BASE_POLICIES, *LEGACY_POLICIES) if legacy else BASE_POLICIES


def make_case(index: int) -> tuple[dict, Q]:
    """Expose failed filters and exact/zero shortcuts alongside high-magnitude inputs."""
    if index == 25:
        return {"name": "shared-zero-4", "anchor": [0, 0], "points": [[0, 0]] * 3}, Q(1, 64)
    if not 0 <= index <= 24:
        raise ValueError("unknown shared-scalar workload")
    if index == 24:
        height, factors, accuracy = 4096, 4, "exact"
    else:
        height, factors = HEIGHTS[index // 6], 3 + (index // 3) % 2
        accuracy = ("ordinary", "fine", "excess")[index % 3]
    case = integral_circle(factors)
    real, imag = (1 << height) + 1, int(accuracy != "exact")

    def transform(point: list) -> list[str]:
        x, y = map(int, point)
        return [str(real * x - imag * y), str(imag * x + real * y)]

    precision = 0 if accuracy == "ordinary" else height if accuracy == "fine" else 2 * height
    return {
        "name": f"shared-{case['name']}-g{height}-{accuracy}",
        "anchor": transform(case["anchor"]),
        "points": [transform(p) for p in case["points"]],
    }, Q(1, 64 * (1 << precision))
