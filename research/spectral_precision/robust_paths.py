"""Screen onefold path certificates using true-cost interval domination.

Producer-side geometry is used only to choose refinement. The separate
verify_robust_paths module reconstructs attainment and every cover itself.
No uniqueness assertion follows from a onefold minimum certificate.
"""

from __future__ import annotations

from bisect import bisect_left
from collections import Counter
from math import isqrt

from runner_paths import COUNT_GRID

KINDS = ("literal", "interval", "cancelled", "signed", "class_cancelled", "unresolved", "reversed")


class Bounds:
    def __init__(self, inner: dict, *, squared: bool = False, edge_exact=None):
        self.vertices = inner["geometry"]["vertices"]
        self.bits = inner["edge_bits"]
        self.edges = inner["geometry"]["edge_units"]
        self.squares = {
            (i, j): inner["radical"] * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)
            for i, a in enumerate(self.vertices)
            for j, b in enumerate(self.vertices)
        }
        self.roots = {q: self.edges[i][j] for (i, j), q in self.squares.items()}
        self.nonexact = (
            {q: int(root * root != q << (2 * self.bits)) for q, root in self.roots.items()}
            if edge_exact is None
            else {q: int(edge_exact(q, self.bits)) for q in self.roots}
        )
        self.signatures = {}
        self.classes, self.representatives = {}, []
        self.class_pairs, self.class_product_bits = 0, 0
        self.squared, self.square_tests, self.square_bits = squared, 0, 0
        kinds = (*KINDS, "squared", "squared_reversed") if squared else KINDS
        self.counts = {phase: dict.fromkeys(kinds, 0) for phase in ("local", "terminal")}

    def class_zero(self, coefficients: dict) -> bool:
        """Use integer square certificates, without factorization or rational sums."""
        sums = {}
        for q, coefficient in sorted(coefficients.items()):
            if q not in self.classes:
                for representative in self.representatives:
                    self.class_pairs += 1
                    self.class_product_bits = max(
                        self.class_product_bits, q.bit_length() + representative.bit_length()
                    )
                    product = q * representative
                    root = isqrt(product)
                    if root * root == product:
                        self.classes[q] = representative, root
                        break
                else:
                    self.representatives.append(q)
                    self.classes[q] = q, q
            representative, numerator = self.classes[q]
            sums[representative] = sums.get(representative, 0) + coefficient * numerator
        return all(value == 0 for value in sums.values())

    def signature(self, path: tuple, closed: bool) -> Counter:
        key = closed, path
        if key not in self.signatures:
            pairs = list(zip(path, path[1:], strict=False))
            if closed and len(path) > 1:
                pairs.append((path[-1], path[0]))
            self.signatures[key] = Counter(self.squares[e] for e in pairs if self.squares[e])
        return self.signatures[key]

    def cancelled_bound(self, a: tuple, b: tuple, closed: bool, phase: str) -> bool:
        delta = self.signature(a, closed).copy()
        delta.subtract(self.signature(b, closed))
        delta = {q: c for q, c in delta.items() if c}
        lower = sum(
            c * (self.roots[q] + (self.nonexact[q] if c < 0 else 0)) for q, c in delta.items()
        )
        if lower >= 0:
            self.counts[phase]["signed" if delta else "cancelled"] += 1
            return True
        upper = sum(
            c * (self.roots[q] + (self.nonexact[q] if c > 0 else 0)) for q, c in delta.items()
        )
        if upper < 0:
            self.counts[phase]["reversed"] += 1
            return False
        if self.squared and len(delta) == 2:
            positive = [(q, c) for q, c in delta.items() if c > 0]
            negative = [(q, -c) for q, c in delta.items() if c < 0]
            if len(positive) == len(negative) == 1:
                q, c = positive[0]
                r, d = negative[0]
                left, right = c * c * q, d * d * r
                self.square_tests += 1
                self.square_bits = max(self.square_bits, left.bit_length(), right.bit_length())
                good = left >= right
                self.counts[phase]["squared" if good else "squared_reversed"] += 1
                return good
        if self.class_zero(delta):
            self.counts[phase]["class_cancelled"] += 1
            return True
        self.counts[phase]["unresolved"] += 1
        return False


class Cover:
    def __init__(self, labels: list, bounds: Bounds, *, closed: bool = False):
        self.bounds, self.closed = bounds, closed
        self.paths = {p for _, _, _, p in labels}
        self.tables = []
        for required in (False, True):
            rows = sorted((n, c, p) for n, flag, c, p in labels if not required or flag)
            counts = [n for n, _, _ in rows]
            upper, coarse = [None] * len(rows), [None] * len(rows)
            for j in range(len(rows) - 1, -1, -1):
                _, cost, path = rows[j]
                length = 0 if len(path) == 1 else len(path) - int(not closed)
                upper[j] = min(cost + length, upper[j + 1]) if j + 1 < len(rows) else cost + length
                coarse[j] = min((cost, path), coarse[j + 1]) if j + 1 < len(rows) else (cost, path)
            self.tables.append((counts, upper, coarse))

    def dominates(self, count: int, flag: bool, cost: int, path: tuple, phase: str) -> bool:
        stats = self.bounds.counts[phase]
        if path in self.paths:
            stats["literal"] += 1
            return True
        counts, upper, coarse = self.tables[int(flag)]
        j = bisect_left(counts, count)
        if j == len(counts):
            raise ArithmeticError("coarse certificate omitted an eligible cover")
        if upper[j] <= cost:
            stats["interval"] += 1
            return True
        if coarse[j][0] > cost:
            raise ArithmeticError("coarse certificate has no rounded dominator")
        return self.bounds.cancelled_bound(path, coarse[j][1], self.closed, phase)


def screen(inner: dict, *, squared: bool = False, edge_exact=None) -> dict:
    if inner["protocol"] != "runner-paths-v1" or inner["multiplicity"] != 1:
        raise ValueError("expanded onefold paths required")
    bounds = Bounds(inner, squared=squared, edge_exact=edge_exact)
    grid = inner["geometry"]
    geometry = COUNT_GRID.Geometry(grid)
    vertices, edges = grid["vertices"], grid["edge_units"]
    n, anchor = len(grid["locations"]), grid["anchor_index"]
    terminals = {((anchor,), 0, grid["mass"][anchor])}
    local_ok = True
    for root in inner["roots"]:
        p = root["root"]
        order = geometry.order(p)
        positions = {v: i for i, v in enumerate(order)}
        states = {
            tuple(row["state"]): [(n, bool(f), c, tuple(path)) for n, f, c, path in row["labels"]]
            for row in root["states"]
        }
        covers = {key: Cover(labels, bounds) for key, labels in states.items()}
        for ui, u in enumerate(order):
            count, seen = geometry.segment(p, u)
            if seen:
                terminals.add(((p, u), 2 * edges[p][u], count))
            for v in order[ui + 1 :]:
                if COUNT_GRID.cross(vertices[p], vertices[u], vertices[v]) <= 0:
                    continue
                added, flag = geometry.triangle(p, u, v)
                good = covers[u, v].dominates(
                    min(n, count + added),
                    seen or flag,
                    edges[p][u] + edges[u][v],
                    (p, u, v),
                    "local",
                )
                local_ok = good and local_ok
        for (u, v), labels in states.items():
            for count, flag, cost, path in labels:
                if flag:
                    terminals.add((path, cost + edges[v][p], count))
            for w in order[positions[v] + 1 :]:
                if (
                    COUNT_GRID.cross(vertices[p], vertices[v], vertices[w]) <= 0
                    or COUNT_GRID.cross(vertices[u], vertices[v], vertices[w]) <= 0
                ):
                    continue
                added, seen = geometry.triangle(p, v, w)
                for count, flag, cost, path in labels:
                    good = covers[v, w].dominates(
                        min(n, count + added),
                        flag or seen,
                        cost + edges[v][w],
                        path + (w,),
                        "local",
                    )
                    local_ok = good and local_ok
    certified = []
    for row in inner["profiles"]:
        good = local_ok
        if local_ok:
            cost, path = row["best"][0]
            cover = Cover([(n, True, cost, tuple(path))], bounds, closed=True)
            for other, value, count in sorted(terminals):
                if count >= row["quota"]:
                    good = cover.dominates(count, True, value, other, "terminal") and good
        certified.append(good)
    return {
        "local_covered": local_ok,
        "quota_covered": certified,
        **bounds.counts,
        "signature_records": len(bounds.signatures),
        "signature_entries": sum(len(s) for s in bounds.signatures.values()),
        "class_records": len(bounds.classes),
        "class_pair_tests": bounds.class_pairs,
        "class_product_bits_bound": bounds.class_product_bits,
        "class_sum_bits_bound": (2 * len(vertices) * max(bounds.roots)).bit_length()
        if bounds.classes
        else 0,
        **(
            {"squared_comparisons": bounds.square_tests, "squared_product_bits": bounds.square_bits}
            if squared
            else {}
        ),
    }
