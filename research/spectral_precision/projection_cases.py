"""Fixed projection controls and coprime large-coordinate Gaussian factors."""

from __future__ import annotations

from fractions import Fraction as Q

from gaussian_cases import make_case as earlier_case

POLICIES = (
    "content-oriented",
    "joint",
    "projected-distance",
    "projected-real-gcd",
    "projected-gaussian",
    "projected-gram",
)


def make_case(index: int) -> tuple[dict, Q]:
    if 0 <= index < 4:
        return earlier_case(index)
    if index in (4, 5, 6):
        bits = (128, 512, 2048)[index - 4]
        base, _ = earlier_case(3)
        ar, ai = (1 << bits) + 1, 3 * (1 << bits) - 1

        def transform(p: list) -> list:
            x, y = map(Q, p)
            return [str(ar * x - ai * y), str(ar * y + ai * x)]

        return {
            "name": f"radical-circle-32-coprime-g{bits}",
            "anchor": transform(base["anchor"]),
            "points": [transform(p) for p in base["points"]],
        }, Q(1, 64)
    if index in (7, 8):
        return earlier_case(index - 3)
    raise ValueError("unknown projection workload")
