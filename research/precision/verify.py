"""Verify a saved precision certificate without importing the optimizer or scipy."""

from __future__ import annotations

import itertools
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path
from typing import Any


def verify(data: dict[str, Any]) -> dict[str, Any]:
    """Recompute feasibility and a global integer cost bound from rational data."""
    columns = [[Q(x) for x in g] for g in data["columns"]]
    offset = [Q(x) for x in data["offset"]]
    eps = Q(data["tolerance"])
    costs, bits = data["costs"], data["bits"]
    directions = [[Q(x) for x in v] for v in data["directions"]]
    multipliers = [Q(x) for x in data["multipliers"]]
    n, dimension = len(columns), len(offset)
    if not dimension or eps <= 0 or len(bits) != n or len(costs) != n:
        raise ValueError("invalid problem dimensions or tolerance")
    if any(len(g) != dimension for g in columns):
        raise ValueError("invalid generator dimension")
    if any(type(x) is not int or x < 0 for x in bits):
        raise ValueError("invalid bit count")
    if any(type(x) is not int or x <= 0 for x in costs):
        raise ValueError("invalid cost")
    if len(directions) != len(multipliers):
        raise ValueError("invalid dual dimensions")
    for v, multiplier in zip(directions, multipliers, strict=True):
        if len(v) != dimension or multiplier < 0 or sum(x * x for x in v) > 1:
            raise ValueError("invalid dual witness")
    worst = Q(0)
    for signs in itertools.product((-1, 1), repeat=n):
        error = [
            offset[j] + sum(Q(signs[i], 2 ** bits[i]) * columns[i][j] for i in range(n))
            for j in range(dimension)
        ]
        worst = max(worst, sum(x * x for x in error))
    if worst > eps**2:
        raise ValueError("schedule violates the exact robust error constraint")
    coefficient = [
        sum(
            (
                lam * abs(sum(v[j] * columns[i][j] for j in range(dimension)))
                for v, lam in zip(directions, multipliers, strict=True)
            ),
            Q(0),
        )
        for i in range(n)
    ]
    minimum_sum = Q(0)
    for c, h in zip(costs, coefficient, strict=True):
        # f(k+1)-f(k) = c-h/2^(k+1), increasing in k: the first
        # nonnegative difference identifies a global minimizer.
        k = 0
        while h > c * 2 ** (k + 1):
            k += 1
        minimum_sum += c * k + h / 2**k
    lower = minimum_sum - sum(
        lam * (eps - sum(v[j] * offset[j] for j in range(dimension)))
        for v, lam in zip(directions, multipliers, strict=True)
    )
    cost = sum(c * b for c, b in zip(costs, bits, strict=True))
    if lower > cost:
        raise ValueError("dual lower bound exceeds feasible cost")
    if str(lower) != data["dual_lower_bound"] or str(worst) != data["worst_error_squared"]:
        raise ValueError("saved exact results do not match recomputation")
    if cost != data["cost"] or max(0, math.ceil(lower)) != data["integer_lower_bound"]:
        raise ValueError("saved budget does not match recomputation")
    return {
        "feasible": True,
        "cost": cost,
        "integer_lower_bound": max(0, math.ceil(lower)),
        "optimal_by_certificate": cost == math.ceil(lower),
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(case["name"], json.dumps(verify(case["solution"]), sort_keys=True))
