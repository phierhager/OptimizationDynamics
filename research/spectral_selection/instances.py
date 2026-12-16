"""Deterministic dyadic point/reward families; synthetic, not application data."""

from __future__ import annotations

import math
import random
from fractions import Fraction as Q

from geometry import generators, polygon


def rounding_witness(size: int, resolution: int, bits: int) -> dict:
    """A collinear family attaining n*(2N-1) capacity-rounding gap quanta."""
    coefficients = [-gx for gx, _ in generators(polygon(resolution))]
    denominator = math.lcm(*(a.denominator for a in coefficients))
    step = Q(denominator - 1, 1 << bits)
    reward = Q(denominator - 2 * resolution + 1, 1 << bits)
    return {
        "name": f"rounding-witness-{size}-{resolution}-{bits}",
        "anchor": ["0", "0"],
        "points": [[str((i + 1) * step), "0"] for i in range(size)],
        "rewards": [str(reward)] * size,
        "penalty": "1",
    }


def make(size: int, kind: str) -> dict:
    if kind not in ("one-cluster", "two-clusters") or not 1 <= size <= 4096:
        raise ValueError("unknown instance family or size")
    random_source = random.Random(1600 + size + int(kind == "two-clusters"))
    points = []
    active = (3 * size // 4) if kind == "one-cluster" else (2 * size // 3)
    for i in range(size):
        if i < active:
            center = (32, 16) if kind == "one-cluster" else (32, 24 if i % 2 else -24)
            x, y = (
                center[0] + random_source.randint(-4, 4),
                center[1] + random_source.randint(-4, 4),
            )
        else:
            x, y = random_source.choice(((-52, 48), (-52, -48), (56, -48), (-48, 0)))
            x, y = x + random_source.randint(-3, 3), y + random_source.randint(-3, 3)
        points.append([str(Q(x, 64)), str(Q(y, 64))])
    multiplier = Q(5, 2) if kind == "one-cluster" else Q(7, 2)
    rewards = [str(multiplier * Q(16 + i % 7, 16 * size)) for i in range(size)]
    return {
        "name": f"{kind}-{size}",
        "points": points,
        "anchor": ["0", "0"],
        "rewards": rewards,
        "penalty": "1",
    }
