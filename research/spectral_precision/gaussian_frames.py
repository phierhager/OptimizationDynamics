"""Exact Gaussian normalization and rational unit-circle orientation frames."""

from __future__ import annotations

import math
from fractions import Fraction as Q

UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def mul(z: tuple, w: tuple) -> tuple:
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def norm(z: tuple) -> int:
    return z[0] ** 2 + z[1] ** 2


def clear_offsets(instance: dict) -> tuple[int, list]:
    def rational(value: object) -> Q:
        if type(value) not in (int, str) and not isinstance(value, Q):
            raise ValueError("rational integer/string coordinates required")
        return Q(value)

    anchor = tuple(rational(v) for v in instance["anchor"])
    points = [tuple(rational(v) for v in row) for row in instance["points"]]
    if len(anchor) != 2 or not 1 <= len(points) <= 4096 or any(len(row) != 2 for row in points):
        raise ValueError("one to 4096 rational planar receivers required")
    offsets = [tuple(point[j] - anchor[j] for j in (0, 1)) for point in points]
    scale = math.lcm(*(v.denominator for row in offsets for v in row))
    return scale, [tuple(int(v * scale) for v in row) for row in offsets]


def gaussian_gcd(a: tuple, b: tuple) -> tuple[tuple, list]:
    quotients = []
    while b != (0, 0):
        d = norm(b)
        real, imag = mul(a, (b[0], -b[1]))
        q = (2 * real + d) // (2 * d), (2 * imag + d) // (2 * d)
        product = mul(q, b)
        a, b = b, (a[0] - product[0], a[1] - product[1])
        quotients.append(list(q))
    return a, quotients


def unit_frame(points: list) -> tuple[tuple, list]:
    choices = []
    for unit in UNITS:
        rotated = [mul(tuple(point), unit) for point in points]
        vertices = sorted({(0, 0), *rotated})
        choices.append(((vertices.index((0, 0)), sorted(rotated), unit), unit, rotated))
    _, unit, rotated = min(choices)
    return unit, rotated


def recognize(instance: dict) -> dict:
    scale, points = clear_offsets(instance)
    unique = sorted({(0, 0), *points})
    if len(unique) > 64:
        return {
            "kind": "site-limit",
            "scale": scale,
            "sites": [list(v) for v in points],
            "accepted": False,
            "distinct_sites": len(unique),
        }
    g, trace = (0, 0), []
    for point in unique:
        g, quotients = gaussian_gcd(g, point)
        trace.append({"point": list(point), "quotients": quotients})
    content = math.gcd(*(norm((a[0] - b[0], a[1] - b[1])) for a in unique for b in unique))
    if norm(g) != content:
        raise ArithmeticError("Gaussian norm-content identity failed")
    raw_gcd = g
    if g == (0, 0):
        g, quotients = (1, 0), [(0, 0)] * len(points)
    else:
        quotients = []
        for point in points:
            a, b = mul(point, (g[0], -g[1]))
            if a % content or b % content:
                raise ArithmeticError("Gaussian gcd does not divide an offset")
            quotients.append((a // content, b // content))
    unit, quotients = unit_frame(quotients)
    g = mul(g, (unit[0], -unit[1]))
    vertices = sorted({(0, 0), *quotients})
    bad, tests = None, 0
    for u, a in enumerate(vertices):
        for v in range(u + 1, len(vertices)):
            b = vertices[v]
            square = norm((a[0] - b[0], a[1] - b[1]))
            tests += 1
            if math.isqrt(square) ** 2 != square:
                bad = [u, v, square]
                break
        if bad is not None:
            break
    return {
        "kind": "zero" if content == 0 else "gaussian",
        "accepted": bad is None,
        "scale": scale,
        "sites": [list(v) for v in points],
        "content": content,
        "raw_gcd": list(raw_gcd),
        "gcd_trace": trace,
        "unit": list(unit),
        "divisor": list(g),
        "quotient_sites": [list(v) for v in quotients],
        "recognition_tests": tests,
        "bad_pair": bad,
    }


def cross(a: tuple, b: tuple, c: tuple) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(vertices: list) -> list:
    ordered = sorted(set(vertices))
    if len(ordered) <= 1:
        return ordered
    result = []
    for sequence in (ordered, ordered[::-1]):
        chain = []
        for point in sequence:
            while len(chain) >= 2 and cross(chain[-2], chain[-1], point) <= 0:
                chain.pop()
            chain.append(point)
        result.extend(chain[:-1])
    return result


def orient(points: list, enabled: bool = True) -> dict:
    points = [tuple(point) for point in points]
    vertices = sorted({(0, 0), *points})
    base = {
        "multiplier": [1, 0],
        "length_scale": 1,
        "attempts": [],
        "sites": [list(v) for v in points],
    }
    if not enabled or vertices.index((0, 0)) == 0:
        return {"kind": "identity", **base}
    polygon = hull(vertices)
    if len(polygon) < 3 or (0, 0) not in polygon:
        return {"kind": "nonvertex", **base}
    index = polygon.index((0, 0))
    before, after = polygon[index - 1], polygon[(index + 1) % len(polygon)]
    interior = before[1] - after[1], after[0] - before[0]
    chart = max(UNITS, key=lambda u: mul(u, interior))
    vx, vy = mul(chart, interior)
    if not vx > 0:
        raise ArithmeticError("unit-circle chart does not face the interior normal")
    square, attempts = vx * vx + vy * vy, []
    for bits in (0, 1, 2, 4, 8, 16, 32, 64, 128, 256):
        root = math.isqrt(square << (2 * bits))
        t = Q(vy * (1 << bits), vx * (1 << bits) + root)
        local = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        normal = mul((chart[0], -chart[1]), local)
        denominator = math.lcm(*(v.denominator for v in normal))
        ax, ay = (int(v * denominator) for v in normal)
        accepted, tested = True, 0
        for x, y in vertices:
            if not (x or y):
                continue
            tested += 1
            if ax * x + ay * y <= 0:
                accepted = False
                break
        attempts.append(
            {
                "root_bits": bits,
                "sqrt_floor": root,
                "normal": [ax, ay],
                "denominator": denominator,
                "accepted": accepted,
                "points_tested": tested,
            }
        )
        if accepted:
            multiplier = ax, -ay
            if norm(multiplier) != denominator**2:
                raise ArithmeticError("rational orientation is not an exact unit direction")
            return {
                "kind": "vertex",
                "multiplier": list(multiplier),
                "length_scale": denominator,
                "attempts": attempts,
                "sites": [list(mul(multiplier, point)) for point in points],
            }
    raise ValueError("orientation construction exceeded its 256-bit cap")
