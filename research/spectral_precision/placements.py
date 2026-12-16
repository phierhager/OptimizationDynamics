"""Classical Gaussian constructions for exact and sharp-rounding placements."""

from __future__ import annotations

from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import product


def multiply(z: tuple[int, int], w: tuple[int, int]) -> tuple[int, int]:
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def power(z: tuple[int, int], exponent: int) -> tuple[int, int]:
    value = (1, 0)
    for _ in range(exponent):
        value = multiply(value, z)
    return value


def integral_circle(factors: int) -> dict:
    primes = ((1, 2), (2, 3), (1, 4), (2, 5), (1, 6))
    if type(factors) is not int or not 1 <= factors <= len(primes):
        raise ValueError("choose one to five distinct Gaussian prime pairs")
    points = set()
    for signs in product((-1, 1), repeat=factors):
        z = (1, 0)
        for (a, b), sign in zip(primes[:factors], signs, strict=True):
            z = multiply(z, (a, sign * b))
        value = multiply(z, z)
        points.update((value, (-value[0], -value[1])))
    ordered = sorted(points)
    if len(ordered) != 1 << (factors + 1):
        raise ArithmeticError("Gaussian product directions collided")
    return {
        "name": f"integral-circle-{len(ordered)}",
        "anchor": [str(x) for x in ordered[0]],
        "points": [[str(x) for x in point] for point in ordered[1:]],
    }


def pell_polygon(size_parameter: int, precision: int, eta: Q = Q(1, 100)) -> dict:
    if not 0 <= size_parameter <= 7 or not 0 <= precision <= 128 or not 0 < eta < 1:
        raise ValueError("finite Pell polygon parameters out of range")
    count = 2 * size_parameter
    directions = set()
    for j in range(count + 1):
        z = multiply((1, 1), multiply(power((2, 1), j), power((2, -1), count - j)))
        for rotation in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            directions.add(multiply(z, rotation))

    def compare(z: tuple, w: tuple) -> int:
        hz, hw = z[1] < 0 or (z[1] == 0 and z[0] < 0), w[1] < 0 or (w[1] == 0 and w[0] < 0)
        if hz != hw:
            return 1 if hz else -1
        cross = z[0] * w[1] - z[1] * w[0]
        return -1 if cross > 0 else int(cross < 0)

    edges = sorted(directions, key=cmp_to_key(compare))
    if len(edges) != 4 * (count + 1):
        raise ArithmeticError("equilateral lattice edge directions collided")
    kappa = 5**size_parameter * (1 << precision)
    x, y, steps = 1, 0, 0
    while x <= kappa / eta:
        x, y, steps = 3 * x + 4 * y, 2 * x + 3 * y, steps + 1
    vertices, current = [], (0, 0)
    for a, b in edges:
        vertices.append(current)
        current = current[0] + y * a, current[1] + y * b
    if current != (0, 0) or x * x - 2 * y * y != 1:
        raise ArithmeticError("Pell norm or polygon closure failed")
    ordered = sorted(vertices)
    return {
        "instance": {
            "name": f"pell-polygon-{len(vertices)}-p{precision}",
            "anchor": [str(a) for a in ordered[0]],
            "points": [[str(a) for a in point] for point in ordered[1:]],
        },
        "parameters": {
            "s": size_parameter,
            "precision": precision,
            "eta": str(eta),
            "X": x,
            "Y": y,
            "steps": steps,
            "kappa": kappa,
        },
    }
