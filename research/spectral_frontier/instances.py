"""Deterministic synthetic count-frontier cases, including coalesced cells."""

from __future__ import annotations

import random
from fractions import Fraction as Q


def cloud(size: int, seed: int, weighted: bool = False) -> dict:
    rng = random.Random(seed)
    sites = []
    while len(sites) < size:
        point = rng.randrange(-8, 9), rng.randrange(-8, 9)
        if point != (0, 0) and point not in sites:
            sites.append(point)
    points = []
    for i, (x, y) in enumerate(sites):
        count = 3 + (i * 7 % 19) if weighted else 1
        for j in range(count):
            jitter = Q(j % 5 - 2, 2048) if weighted else Q()
            points.append([str(Q(x) + jitter), str(Q(y) - jitter)])
    return {
        "name": f"{'weighted' if weighted else 'cloud'}-{size}-{seed}",
        "anchor": ["0", "0"],
        "points": points,
    }


def make_case(index: int) -> tuple[dict, Q]:
    size, seed, weighted = (
        (12, 17, False),
        (20, 17, False),
        (28, 17, False),
        (16, 29, True),
        (24, 29, True),
        (32, 29, True),
    )[index]
    return cloud(size, seed, weighted), Q(1, 16)


def cases() -> list[tuple[dict, Q]]:
    return [make_case(index) for index in range(6)]
