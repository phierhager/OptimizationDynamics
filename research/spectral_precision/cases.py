"""Declared arithmetic and adverse precision workloads on a common quota engine."""

from __future__ import annotations

import random
from fractions import Fraction as Q

from placements import integral_circle, pell_polygon


def make_case(index: int) -> tuple[dict, Q]:
    if 0 <= index < 3:
        return integral_circle(index + 3), Q(1, 1 << 80)
    if index == 3:
        return {
            "name": "mixed-right-triangle",
            "anchor": ["0", "0"],
            "points": [["1", "0"], ["3", "0"], ["0", "4"]],
        }, Q(1, 1 << 80)
    if index == 4:
        return pell_polygon(2, 5)["instance"], Q(1, 64)
    if index == 5:
        rng, points = random.Random(2618), []
        while len(points) < 16:
            point = [str(rng.randrange(1, 19)), str(rng.randrange(-12, 13))]
            if point not in points:
                points.append(point)
        return {"name": "integer-cloud-16", "anchor": ["0", "0"], "points": points}, Q(1, 64)
    raise ValueError("unknown workload")
