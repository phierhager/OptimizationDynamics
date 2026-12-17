"""Prospective irregular, scaled, tied and Pell decision-precision inputs."""

from __future__ import annotations

import math
import random
from fractions import Fraction as Q

from gaussian_frames import hull

POLICIES = ("direct-physical", "uniform-one", "uniform-two", "adaptive-gap", "word-gap")


def polygon(size: int, seed: int) -> dict:
    rng = random.Random(seed)
    angles = [2 * math.pi * (i + rng.uniform(-0.21, 0.21)) / size for i in range(size)]
    points = [(round(4096 * math.cos(a)), round(4096 * math.sin(a))) for a in angles]
    boundary = hull(points)
    if len(boundary) != size:
        raise ArithmeticError("irregular fixture lost a strict vertex")
    anchor = boundary[0]
    return {
        "name": f"irregular-{size}-s{seed}",
        "anchor": list(anchor),
        "points": [list(p) for p in boundary[1:]],
    }


def multiply(instance: dict, bits: int) -> dict:
    ar, ai = (1 << bits) + 1, 3 * (1 << bits) - 1

    def image(point):
        x, y = point
        return [str(ar * x - ai * y), str(ar * y + ai * x)]

    return {
        "name": instance["name"] + f"-g{bits}",
        "anchor": image(instance["anchor"]),
        "points": [image(p) for p in instance["points"]],
    }


def make_case(index: int) -> tuple[dict, Q]:
    if index == 0:
        return polygon(16, 2201), Q(1, 64)
    if index == 1:
        return polygon(32, 2202), Q(1, 64)
    if index in (2, 3, 4):
        return multiply(polygon(32, 2202), (128, 1024, 4096)[index - 2]), Q(1, 64)
    if index == 5:
        return multiply(
            {
                "name": "square-irrational-ties",
                "anchor": [0, 0],
                "points": [[2, 0], [2, 2], [0, 2]],
            },
            128,
        ), Q(1, 64)
    if index == 6:
        x, y = 1, 0
        for _ in range(5):
            x, y = 3 * x + 4 * y, 2 * x + 3 * y
        return {"name": "pell-runner-x3363", "anchor": [0, 0], "points": [[y, y], [x, 0]]}, Q(
            1, 64 * x
        )
    raise ValueError("unknown selection-precision input")
