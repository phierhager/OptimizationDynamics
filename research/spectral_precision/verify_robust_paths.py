"""Independent true-cost replay of compact onefold convex-path certificates.

Geometry, attainment, coarse optimality and root inequalities are rebuilt.
A failed strong cover remains an admissible rounded certificate, with its
failure recorded; only proved true-cost covers authorize exact selection.
"""

from __future__ import annotations

import math

from verify_gaussian import CHECKER, same
from verify_precision import require
from verify_runner import _CostCover, expand_paths

KINDS = ("literal", "interval", "cancelled", "signed", "class_cancelled", "unresolved", "reversed")


class RootBounds:
    def __init__(
        self,
        vertices: list,
        edges: list,
        bits: int,
        radical: int,
        *,
        squared: bool = False,
        edge_root=None,
    ):
        self.norms = [
            [radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) for b in vertices]
            for a in vertices
        ]
        self.floors = {
            self.norms[i][j]: edges[i][j]
            for i in range(len(vertices))
            for j in range(len(vertices))
        }
        self.errors = (
            {q: int(v * v != q << (2 * bits)) for q, v in self.floors.items()}
            if edge_root is None
            else {q: int(edge_root(q, bits)[1]) for q in self.floors}
        )
        self.cache = {}
        self.classes, self.representatives = {}, []
        self.class_pairs, self.class_product_bits = 0, 0
        self.squared, self.square_tests, self.square_bits = squared, 0, 0
        kinds = (*KINDS, "squared", "squared_reversed") if squared else KINDS
        self.counts = {p: dict.fromkeys(kinds, 0) for p in ("local", "terminal")}

    def proportional_zero(self, coefficients: dict) -> bool:
        """Independently check two reduced squares rather than sqrt(q*r)."""
        totals = {}
        for q in sorted(coefficients):
            if q not in self.classes:
                for r in self.representatives:
                    self.class_pairs += 1
                    self.class_product_bits = max(
                        self.class_product_bits, q.bit_length() + r.bit_length()
                    )
                    divisor = math.gcd(q, r)
                    a, b = math.isqrt(q // divisor), math.isqrt(r // divisor)
                    if divisor * a * a == q and divisor * b * b == r:
                        numerator = divisor * a * b
                        require(
                            numerator * numerator == q * r, "invalid proportional-root identity"
                        )
                        self.classes[q] = r, numerator
                        break
                else:
                    self.classes[q] = q, q
                    self.representatives.append(q)
            r, numerator = self.classes[q]
            totals[r] = totals.get(r, 0) + coefficients[q] * numerator
        return all(numerator == 0 for numerator in totals.values())

    def terms(self, path: tuple, closed: bool) -> dict:
        key = closed, path
        if key not in self.cache:
            terms = {}
            pairs = list(zip(path, path[1:], strict=False))
            if closed and len(path) > 1:
                pairs.append((path[-1], path[0]))
            for i, j in pairs:
                q = self.norms[i][j]
                if q:
                    terms[q] = terms.get(q, 0) + 1
            self.cache[key] = terms
        return self.cache[key]

    def compare(self, a: tuple, b: tuple, closed: bool, phase: str) -> bool:
        coefficients = dict(self.terms(a, closed))
        for q, c in self.terms(b, closed).items():
            coefficients[q] = coefficients.get(q, 0) - c
        coefficients = {q: c for q, c in coefficients.items() if c}
        lo = hi = 0
        for q, c in coefficients.items():
            lower = self.floors[q]
            upper = lower + self.errors[q]
            lo += c * (lower if c > 0 else upper)
            hi += c * (upper if c > 0 else lower)
        if lo >= 0:
            self.counts[phase]["signed" if coefficients else "cancelled"] += 1
            return True
        if hi < 0:
            self.counts[phase]["reversed"] += 1
            return False
        terms = sorted(coefficients.items()) if self.squared else []
        if len(terms) == 2 and terms[0][1] * terms[1][1] < 0:
            (q, c), (r, d) = terms
            first, second = q * c * c, r * d * d
            self.square_tests += 1
            self.square_bits = max(self.square_bits, first.bit_length(), second.bit_length())
            answer = first >= second if c > 0 else second >= first
            self.counts[phase]["squared" if answer else "squared_reversed"] += 1
            return answer
        if self.proportional_zero(coefficients):
            self.counts[phase]["class_cancelled"] += 1
            return True
        self.counts[phase]["unresolved"] += 1
        return False


class VerifiedCover:
    def __init__(self, labels: list, bounds: RootBounds, *, closed: bool = False):
        self.labels, self.bounds, self.closed = labels, bounds, closed
        self.coarse = _CostCover(labels, 1)
        upper = []
        for count, flag, cost, path in labels:
            length = 0 if len(path) == 1 else len(path) - int(not closed)
            upper.append((count, flag, cost + length, path))
        self.upper = _CostCover(upper, 1)
        self.ok = True

    def query(self, count: int, flag: bool, cost: int, path: tuple, phase: str) -> bool:
        require(self.coarse.dominates(count, flag, cost, path), "coarse onefold cover fails")
        counts = self.bounds.counts[phase]
        if path in self.coarse.paths:
            counts["literal"] += 1
            return True
        if self.upper.dominates(count, flag, cost, path):
            counts["interval"] += 1
            return True
        candidates = [(c, p) for n, f, c, p in self.labels if n >= count and (not flag or f)]
        _, dominator = min(candidates)
        answer = self.bounds.compare(path, dominator, self.closed, phase)
        self.ok = answer and self.ok
        return answer


def verify_paths(
    inner: dict,
    points: list,
    direction: list,
    radical: int = 1,
    *,
    squared: bool = False,
    edge_root=None,
) -> dict:
    if inner["protocol"] == "runner-paths-compact-v1":
        inner = expand_paths(inner, points, direction, radical, edge_root=edge_root)
    require(inner["protocol"] == "runner-paths-v1", "unknown runner protocol")
    require(type(radical) is int and radical > 0, "invalid squared metric scale")
    same(inner["radical"], radical, "runner metric scale changed")
    k, bits = inner["multiplicity"], inner["edge_bits"]
    require(type(k) is int and k == 1, "invalid cover multiplicity")
    require(type(bits) is int and 0 <= bits <= 16384, "invalid runner edge precision")
    vx, vy = direction
    require(type(vx) is int and type(vy) is int and vx * vx + vy * vy > 0, "zero projection")
    vertices = sorted(
        {(0, 0), *(tuple(p) for p in points)},
        key=lambda p: (vx * p[0] + vy * p[1], vx * p[1] - vy * p[0]),
    )
    n, m = len(points), len(vertices)
    require(1 <= n <= 4096 and 1 <= m <= 64, "invalid runner size")
    grid = inner["geometry"]
    same(grid["vertices"], [list(v) for v in vertices], "incorrect runner vertices")
    locations = [vertices.index(tuple(z)) for z in points]
    mass = [locations.count(i) for i in range(m)]
    anchor = vertices.index((0, 0))
    same(grid["locations"], locations, "incorrect runner locations")
    same(grid["mass"], mass, "incorrect runner multiplicities")
    same(grid["anchor_index"], anchor, "incorrect runner anchor")
    edges = grid["edge_units"]
    require(len(edges) == m and all(len(row) == m for row in edges), "invalid edge shape")
    for i, a in enumerate(vertices):
        for j, b in enumerate(vertices):
            value = edges[i][j]
            norm = radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)
            if edge_root is None:
                square = norm << (2 * bits)
                require(
                    type(value) is int
                    and 0 <= value
                    and value * value <= square < (value + 1) ** 2,
                    "incorrect runner edge enclosure",
                )
            else:
                require(
                    type(value) is int and value == edge_root(norm, bits)[0],
                    "root witness binding changed",
                )
    transported = [(vx * x + vy * y, vx * y - vy * x) for x, y in vertices]
    geometry = CHECKER.AuditGeometry(transported, mass, anchor)
    path_cache = {}

    def path_info(path: tuple) -> tuple:
        if path not in path_cache:
            require(bool(path) and all(type(v) is int and 0 <= v < m for v in path), "invalid path")
            same(
                CHECKER.hull(transported, list(path)),
                list(path),
                "path is not a strict canonical hull",
            )
            count, flag = (
                geometry.segment(path[0], path[1])
                if len(path) > 1
                else (mass[path[0]], path[0] == anchor)
            )
            for i in range(2, len(path)):
                added, seen = geometry.shell(path[0], path[i - 1], path[i])
                count, flag = count + added, flag or seen
            cost = sum(edges[u][v] for u, v in zip(path, path[1:], strict=False))
            path_cache[path] = count, flag, cost
        return path_cache[path]

    bounds = RootBounds(vertices, edges, bits, radical, squared=squared, edge_root=edge_root)
    local_ok = True
    certified = []
    terminals = {((anchor,), 0, mass[anchor])}
    records = labels_count = transitions = 0
    same([r["root"] for r in inner["roots"]], list(range(anchor + 1)), "missing runner root")
    for root in inner["roots"]:
        p = root["root"]
        order = geometry.order(p)
        positions = {v: i for i, v in enumerate(order)}
        states = {}
        for row in root["states"]:
            u, v = row["state"]
            require(
                (u, v) not in states
                and u in positions
                and v in positions
                and positions[u] < positions[v]
                and CHECKER.orientation(transported[p], transported[u], transported[v]) > 0,
                "invalid runner state",
            )
            require(bool(row["labels"]), "empty runner state")
            paths = set()
            checked = []
            for count, flag, cost, raw_path in row["labels"]:
                path = tuple(raw_path)
                require(len(path) >= 3 and path[0] == p and path[-2:] == (u, v), "wrong path state")
                require(path not in paths, "duplicate competitor witness")
                paths.add(path)
                actual_count, actual_flag, actual_cost = path_info(path)
                require(
                    type(count) is int
                    and type(flag) is int
                    and flag in (0, 1)
                    and type(cost) is int
                    and count == actual_count
                    and flag == int(actual_flag)
                    and cost == actual_cost,
                    "unattainable runner label",
                )
                checked.append((count, bool(flag), cost, path))
                if flag:
                    terminals.add((path, cost + edges[v][p], count))
            states[u, v] = checked
            records += 1
            labels_count += len(checked)

        covers = {key: VerifiedCover(labels, bounds) for key, labels in states.items()}

        def covered(
            u: int, v: int, count: int, flag: bool, cost: int, path: tuple, table: dict = covers
        ) -> None:
            require((u, v) in table, "runner successor state omitted")
            table[u, v].query(count, flag, cost, path, "local")

        for ui, u in enumerate(order):
            count, flag = geometry.segment(p, u)
            if flag:
                terminals.add(((p, u), 2 * edges[p][u], count))
            for v in order[ui + 1 :]:
                if CHECKER.orientation(transported[p], transported[u], transported[v]) <= 0:
                    continue
                added, seen = geometry.shell(p, u, v)
                covered(
                    u, v, min(n, count + added), flag or seen, edges[p][u] + edges[u][v], (p, u, v)
                )
        for (u, v), labels in states.items():
            for w in order[positions[v] + 1 :]:
                if (
                    CHECKER.orientation(transported[p], transported[v], transported[w]) <= 0
                    or CHECKER.orientation(transported[u], transported[v], transported[w]) <= 0
                ):
                    continue
                added, seen = geometry.shell(p, v, w)
                for count, flag, cost, path in labels:
                    transitions += 1
                    covered(
                        v, w, min(n, count + added), flag or seen, cost + edges[v][w], path + (w,)
                    )
        local_ok = all(cover.ok for cover in covers.values()) and local_ok
    profiles = inner["profiles"]
    require(len(profiles) == n + 1, "missing runner quotas")
    for quota, row in enumerate(profiles):
        require(row["quota"] == quota, "incorrect quota index")
        expected = sorted({(cost, path) for path, cost, count in terminals if count >= quota})[:k]
        # A cover may retain different equal-cost paths. Producer picks from all retained terminals.
        same(
            row["best"],
            [[cost, list(path)] for cost, path in expected],
            "incorrect runner terminal order",
        )
        proved = False
        if local_ok:
            cost, path = row["best"][0]
            cover = VerifiedCover([(n, True, cost, tuple(path))], bounds, closed=True)
            for other, value, count in sorted(terminals):
                if count >= quota:
                    cover.query(count, True, value, other, "terminal")
            proved = cover.ok
        certified.append(proved)
    resources = {
        "cells_with_anchor": m,
        "state_records": records,
        "label_records": labels_count,
        "transition_relaxations": transitions,
        "profiles": n + 1,
        "edge_square_root_classes": len(
            {
                (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
                for i, a in enumerate(vertices)
                for b in vertices[i + 1 :]
            }
        ),
    }
    same(inner["resources"], resources, "incorrect runner counters")
    return {
        "paths": resources,
        "screen": {
            "local_covered": local_ok,
            "quota_covered": certified,
            **bounds.counts,
            "signature_records": len(bounds.cache),
            "signature_entries": sum(len(s) for s in bounds.cache.values()),
            "class_records": len(bounds.classes),
            "class_pair_tests": bounds.class_pairs,
            "class_product_bits_bound": bounds.class_product_bits,
            "class_sum_bits_bound": (2 * m * max(bounds.floors)).bit_length()
            if bounds.classes
            else 0,
            **(
                {
                    "squared_comparisons": bounds.square_tests,
                    "squared_product_bits": bounds.square_bits,
                }
                if squared
                else {}
            ),
        },
    }
