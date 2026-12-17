"""Fixed earlier inputs plus high-multiplicity integer-band near ties."""

from __future__ import annotations

from fractions import Fraction as Q

from robust_cases import POLICIES as EARLIER_POLICIES
from robust_cases import make_case as earlier_case

POLICIES = (*EARLIER_POLICIES, "squared-word", "squared-eight", "squared-zero", "squared-uniform")


def make_case(index: int) -> tuple[dict, Q]:
    """Return the complete fixed comparison cohort, without timing-dependent selection."""
    if 0 <= index < 10:
        return earlier_case(index)
    if index not in (10, 11):
        raise ValueError("unknown squared-comparison workload")
    height, copies, offset = ((1024, 32, 1), (4096, 128, 7))[index - 10]
    x = (1 << height) + offset
    return {
        "name": f"integer-band-runners-H{height}-n{2 * copies}",
        "anchor": [0, 0],
        "points": [[str(x), 1]] * copies + [[str(x), 2]] * copies,
    }, Q(1, 64 * x)
