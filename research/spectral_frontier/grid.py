"""Count-preserving dyadic geometry for a planar spectral-price frontier."""

from __future__ import annotations

import math
from fractions import Fraction as Q
from functools import cmp_to_key


def cross(a: tuple, b: tuple, c: tuple) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def rounded(instance: dict, bits: int) -> dict:
    if type(bits) is not int or not 0 <= bits <= 32:
        raise ValueError("coordinate precision must be in 0..32")
    anchor = tuple(Q(x) for x in instance["anchor"])
    points = [tuple(Q(x) for x in p) for p in instance["points"]]
    if len(anchor) != 2 or not 1 <= len(points) <= 4096 or any(len(p) != 2 for p in points):
        raise ValueError("nonempty rational planar sites required")
    cells, errors = [], [(Q(), Q())]
    scale = 1 << bits
    for point in points:
        offset = tuple(point[j] - anchor[j] for j in range(2))
        cell = tuple((offset[j] * scale + Q(1, 2)).__floor__() for j in range(2))
        cells.append(cell)
        errors.append(tuple(offset[j] - Q(cell[j], scale) for j in range(2)))
    vertices = sorted({(0, 0), *cells})
    lookup = {point: j for j, point in enumerate(vertices)}
    locations = [lookup[cell] for cell in cells]
    mass = [0] * len(vertices)
    for cell in locations:
        mass[cell] += 1
    delta = sum((max(e[j] for e in errors) - min(e[j] for e in errors) for j in range(2)), Q())
    return {
        "bits": bits,
        "vertices": vertices,
        "mass": mass,
        "locations": locations,
        "anchor_index": lookup[0, 0],
        "delta": delta,
    }


def plan(instance: dict, epsilon: Q) -> dict:
    if epsilon <= 0:
        raise ValueError("positive absolute frontier tolerance required")
    for bits in range(33):
        data = rounded(instance, bits)
        remaining = epsilon - 2 * data["delta"]
        # Reserve at least half of the tolerance for edge precision. Merely
        # testing 2*delta < epsilon can leave an arbitrarily tiny remainder.
        if 4 * data["delta"] <= epsilon:
            if len(data["vertices"]) > 64:
                raise ValueError("the finite prototype supports at most 64 occupied/anchor cells")
            precision = max(bits, 0)
            while Q(len(data["vertices"]), 2 * (1 << precision)) > remaining:
                precision += 1
            if precision > 128:
                raise ValueError("edge precision exceeds the prototype cap")
            data["edge_bits"] = precision
            shift = 2 * (precision - bits)
            data["edge_units"] = [
                [
                    math.isqrt(((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) << shift)
                    for b in data["vertices"]
                ]
                for a in data["vertices"]
            ]
            return data
    raise ValueError("coordinate precision exceeds the prototype cap")


class Geometry:
    def __init__(self, data: dict):
        self.vertices, self.mass = data["vertices"], data["mass"]
        self.anchor = data["anchor_index"]
        self.size = len(self.vertices)
        self.strict, self.closed = {}, {}
        for u in range(self.size):
            for v in range(self.size):
                if u == v:
                    continue
                positive, nonnegative = 0, 0
                for z in range(self.size):
                    value = cross(self.vertices[u], self.vertices[v], self.vertices[z])
                    if value > 0:
                        positive |= 1 << z
                    if value >= 0:
                        nonnegative |= 1 << z
                self.strict[u, v], self.closed[u, v] = positive, nonnegative
        self.weight_bits = [
            sum(1 << i for i, m in enumerate(self.mass) if m & (1 << b))
            for b in range(sum(self.mass).bit_length())
        ]
        self.count_cache = {}
        self.segment_cache = {}

    def count(self, mask: int) -> tuple[int, bool]:
        if mask not in self.count_cache:
            self.count_cache[mask] = (
                sum((mask & plane).bit_count() << b for b, plane in enumerate(self.weight_bits)),
                bool(mask & (1 << self.anchor)),
            )
        return self.count_cache[mask]

    def segment(self, p: int, u: int) -> tuple[int, bool]:
        key = p, u
        if key not in self.segment_cache:
            a, b = self.vertices[p], self.vertices[u]
            mask = 0
            for i, z in enumerate(self.vertices):
                if (
                    cross(a, b, z) == 0
                    and (z[0] - a[0]) * (z[0] - b[0]) + (z[1] - a[1]) * (z[1] - b[1]) <= 0
                ):
                    mask |= 1 << i
            self.segment_cache[key] = self.count(mask)
        return self.segment_cache[key]

    def triangle(self, p: int, u: int, v: int) -> tuple[int, bool]:
        return self.count(self.strict[p, u] & self.closed[u, v] & self.closed[v, p])

    def order(self, p: int) -> list[int]:
        def compare(u: int, v: int) -> int:
            turn = cross(self.vertices[p], self.vertices[u], self.vertices[v])
            if turn:
                return -1 if turn > 0 else 1
            a, b = self.vertices[u], self.vertices[v]
            origin = self.vertices[p]
            da = (a[0] - origin[0]) ** 2 + (a[1] - origin[1]) ** 2
            db = (b[0] - origin[0]) ** 2 + (b[1] - origin[1]) ** 2
            return -1 if da < db else int(da > db)

        return sorted(range(p + 1, self.size), key=cmp_to_key(compare))
