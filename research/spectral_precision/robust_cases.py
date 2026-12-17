"""Fixed previous workloads plus two irrational endpoint-separation controls."""

from __future__ import annotations

from fractions import Fraction as Q

from selection_cases import make_case as earlier_case

POLICIES = (
    "direct-physical",
    "uniform-one",
    "word-gap",
    "halfopen-word",
    "robust-word",
    "robust-eight",
    "robust-zero",
)


def make_case(index: int) -> tuple[dict, Q]:
    if 0 <= index < 7:
        return earlier_case(index)
    if index not in (7, 8):
        raise ValueError("unknown robust comparison workload")
    height = (16, 128)[index - 7]
    x = 1 << height
    return {
        "name": f"irrational-runner-H{height}",
        "anchor": [0, 0],
        "points": [[str(x), 1], [str(x), 2]],
    }, Q(1, 64 * x)
