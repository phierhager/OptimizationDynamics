"""Declared frame and orientation controls, including arithmetic rejection cases."""

from __future__ import annotations

from fractions import Fraction as Q

from cases import make_case as previous_case
from placements import integral_circle

POLICIES = ("uniform", "witness", "oriented-uniform", "primitive", "oriented")


def rotated_circle(factors: int, reanchor: bool = False) -> dict:
    base = integral_circle(factors)

    def rotate(point: list) -> list:
        x, y = map(Q, point)
        return [str(x - y), str(x + y)]

    points = [rotate(base["anchor"]), *(rotate(p) for p in base["points"])]
    if reanchor:
        anchor = min(points, key=lambda p: tuple(map(Q, p)))
        points.remove(anchor)
    else:
        anchor = points.pop(0)
    return {
        "name": f"radical-circle-{len(points) + 1}-{'reanchored' if reanchor else 'inherited'}",
        "anchor": anchor,
        "points": points,
    }


def make_case(index: int) -> tuple[dict, Q]:
    if 0 <= index < 4:
        return rotated_circle(3 + index // 2, bool(index % 2)), Q(1, 1 << 80)
    if index in (4, 5):
        return previous_case(index)
    raise ValueError("unknown Gaussian normalization workload")
