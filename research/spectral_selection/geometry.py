"""Rational planar zonotopes for the shared-label spectral price.

For resolution N, a centrally symmetric 4N-gon on the unit circle defines
a directional price w with c*W <= w <= W, c=2N^2/(2N^2+1). All coefficients
are rational; W is half the Euclidean convex-hull perimeter.
"""

from __future__ import annotations

from fractions import Fraction as Q

Point = tuple[Q, Q]


def polygon(resolution: int) -> list[Point]:
    if type(resolution) is not int or not 1 <= resolution <= 256:
        raise ValueError("resolution must be an integer in 1..256")
    n = resolution
    quarter = [(Q(n * n - i * i, n * n + i * i), Q(2 * n * i, n * n + i * i)) for i in range(n)]
    rotations = (
        lambda x, y: (x, y),
        lambda x, y: (-y, x),
        lambda x, y: (-x, -y),
        lambda x, y: (y, -x),
    )
    return [rotate(x, y) for rotate in rotations for x, y in quarter]


def generators(vertices: list[Point]) -> list[Point]:
    return [
        ((vertices[j + 1][0] - vertices[j][0]) / 2, (vertices[j + 1][1] - vertices[j][1]) / 2)
        for j in range(len(vertices) // 2)
    ]


def dot(a: Point, b: Point) -> Q:
    return a[0] * b[0] + a[1] * b[1]


def price(points: list[Point], vectors: list[Point]) -> Q:
    return sum(
        (max(dot(g, x) for x in points) - min(dot(g, x) for x in points) for g in vectors), Q()
    )


def groups(points: list[Point], anchor: Point, vectors: list[Point]) -> list[list[tuple[Q, int]]]:
    offsets = [(x - anchor[0], y - anchor[1]) for x, y in points]
    result = []
    for vector in vectors:
        for sign in (1, -1):
            heights = [(sign * dot(vector, point), i) for i, point in enumerate(offsets)]
            result.append(
                sorted(
                    (pair for pair in heights if pair[0] > 0), key=lambda pair: (-pair[0], pair[1])
                )
            )
    return result
