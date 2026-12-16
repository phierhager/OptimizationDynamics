"""Independent exact checker for planar all-quota price certificates.

Only the standard library is used. Producer geometry, pruning and square roots
are not imported. Labels form a dominating simulation of every convex path;
upper witnesses are checked separately as actual convex hulls.
"""

from __future__ import annotations

import argparse
import bisect
import json
from fractions import Fraction as Q
from pathlib import Path


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def integer(value: object, lower: int, upper: int, name: str) -> int:
    require(type(value) is int and lower <= value <= upper, f"invalid {name}")
    return value


def orientation(a: tuple, b: tuple, c: tuple) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(vertices: list, support: list) -> list[int]:
    ordered = sorted(set(support), key=lambda i: vertices[i])
    if len(ordered) <= 1:
        return ordered
    chains = []
    for sequence in (ordered, ordered[::-1]):
        chain = []
        for z in sequence:
            while (
                len(chain) >= 2
                and orientation(vertices[chain[-2]], vertices[chain[-1]], vertices[z]) <= 0
            ):
                chain.pop()
            chain.append(z)
        chains.extend(chain[:-1])
    return chains


class AuditGeometry:
    def __init__(self, vertices: list, mass: list, anchor: int):
        self.vertices, self.mass, self.anchor = vertices, mass, anchor
        self.segments, self.shells = {}, {}

    def segment(self, p: int, u: int) -> tuple[int, bool]:
        if (p, u) in self.segments:
            return self.segments[p, u]
        a, b = self.vertices[p], self.vertices[u]
        inside = [
            i
            for i, z in enumerate(self.vertices)
            if orientation(a, b, z) == 0
            and all(min(a[j], b[j]) <= z[j] <= max(a[j], b[j]) for j in (0, 1))
        ]
        self.segments[p, u] = sum(self.mass[i] for i in inside), self.anchor in inside
        return self.segments[p, u]

    def shell(self, p: int, u: int, v: int) -> tuple[int, bool]:
        if (p, u, v) in self.shells:
            return self.shells[p, u, v]
        a, b, c = (self.vertices[i] for i in (p, u, v))
        inside = [
            i
            for i, z in enumerate(self.vertices)
            if orientation(a, b, z) > 0 and orientation(b, c, z) >= 0 and orientation(c, a, z) >= 0
        ]
        self.shells[p, u, v] = sum(self.mass[i] for i in inside), self.anchor in inside
        return self.shells[p, u, v]

    def order(self, p: int) -> list[int]:
        a = self.vertices[p]

        def key(u: int) -> tuple:
            dx, dy = self.vertices[u][0] - a[0], self.vertices[u][1] - a[1]
            return dx == 0, Q(dy, dx) if dx else Q(), dx * dx + dy * dy

        return sorted(range(p + 1, len(self.vertices)), key=key)

    def polygon_mass(self, polygon: list[int]) -> tuple[int, bool]:
        if len(polygon) == 1:
            u = polygon[0]
            return self.mass[u], u == self.anchor
        if len(polygon) == 2:
            return self.segment(*polygon)
        inside = [
            z
            for z in range(len(self.vertices))
            if all(
                orientation(self.vertices[u], self.vertices[v], self.vertices[z]) >= 0
                for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True)
            )
        ]
        return sum(self.mass[z] for z in inside), self.anchor in inside


class Cover:
    def __init__(self, labels: list, n: int, max_cost: int):
        by_flag = [{}, {}]
        for mass, flag, cost in labels:
            integer(mass, 0, n, "label count")
            integer(flag, 0, 1, "anchor bit")
            integer(cost, 0, max_cost, "label cost")
            require(mass not in by_flag[flag], "duplicate count/anchor label")
            by_flag[flag][mass] = cost
        self.counts, self.minima = [], []
        for group in by_flag:
            counts = sorted(group)
            minima = [group[c] for c in counts]
            for j in range(len(minima) - 2, -1, -1):
                minima[j] = min(minima[j], minima[j + 1])
            self.counts.append(counts)
            self.minima.append(minima)

    def dominates(self, mass: int, flag: bool, cost: int) -> bool:
        for bit in (1,) if flag else (0, 1):
            j = bisect.bisect_left(self.counts[bit], mass)
            if j < len(self.counts[bit]) and self.minima[bit][j] <= cost:
                return True
        return False


def verify(case: dict) -> dict:
    require(case["protocol"] == "planar-count-frontier-v1", "unknown protocol")
    require(case["mode"] in ("pareto", "all-labels"), "unknown representation")
    instance, grid, epsilon = case["instance"], case["grid"], Q(case["epsilon"])
    require(epsilon > 0, "nonpositive tolerance")
    n = integer(len(instance["points"]), 1, 4096, "receiver count")
    bits = integer(grid["coordinate_bits"], 0, 32, "coordinate precision")
    precision = integer(grid["edge_bits"], bits, 128, "edge precision")
    anchor = tuple(Q(x) for x in instance["anchor"])
    require(len(anchor) == 2, "anchor must be planar")
    scale = 1 << bits
    cells, errors = [], [(Q(), Q())]
    for row in instance["points"]:
        require(len(row) == 2, "site must be planar")
        offset = [Q(row[j]) - anchor[j] for j in (0, 1)]
        cell = tuple(
            (2 * (offset[j] * scale).numerator + (offset[j] * scale).denominator)
            // (2 * (offset[j] * scale).denominator)
            for j in (0, 1)
        )
        cells.append(cell)
        errors.append(tuple(offset[j] - Q(cell[j], scale) for j in (0, 1)))
    vertices = sorted({(0, 0), *cells})
    m = len(vertices)
    require(m <= 64 and grid["vertices"] == [list(v) for v in vertices], "incorrect occupied grid")
    locations = [vertices.index(c) for c in cells]
    mass = [locations.count(i) for i in range(m)]
    anchor_index = vertices.index((0, 0))
    require(
        grid["locations"] == locations
        and grid["mass"] == mass
        and grid["anchor_index"] == anchor_index,
        "incorrect cell multiplicities/anchor",
    )
    delta = sum((max(e[j] for e in errors) - min(e[j] for e in errors) for j in (0, 1)), Q())
    require(Q(grid["error_bound"]) == delta, "incorrect displacement bound")
    margin = Q(m, 2 * (1 << precision))
    require(2 * delta + margin <= epsilon, "precision budget exceeds tolerance")
    edges = grid["edge_units"]
    require(len(edges) == m and all(len(row) == m for row in edges), "invalid edge matrix size")
    for u, a in enumerate(vertices):
        for v, b in enumerate(vertices):
            square = sum((a[j] - b[j]) ** 2 for j in (0, 1)) << (2 * (precision - bits))
            length = integer(edges[u][v], 0, square, "edge lower units")
            require(length * length <= square < (length + 1) ** 2, "edge square interval fails")
    geometry = AuditGeometry(vertices, mass, anchor_index)
    max_cost = m * max(max(row) for row in edges)
    best = {mass[anchor_index]: 0}

    def terminal(count: int, value: int) -> None:
        best[count] = min(best.get(count, value), value)

    require(
        [row["root"] for row in case["roots"]] == list(range(anchor_index + 1)),
        "missing polygon root",
    )
    records, label_records, transitions = 0, 0, 0
    for root in case["roots"]:
        p = root["root"]
        order = geometry.order(p)
        positions = {v: i for i, v in enumerate(order)}
        states, covers = {}, {}
        for row in root["states"]:
            u, v = row["state"]
            require(
                u in positions
                and v in positions
                and positions[u] < positions[v]
                and orientation(vertices[p], vertices[u], vertices[v]) > 0,
                "invalid angular state",
            )
            key = u, v
            require(key not in states and bool(row["labels"]), "duplicate/empty state")
            states[key] = row["labels"]
            covers[key] = Cover(row["labels"], n, max_cost)
            records += 1
            label_records += len(row["labels"])

        def covered(
            u: int, v: int, count: int, flag: bool, value: int, table: dict = covers
        ) -> None:
            require(
                (u, v) in table and table[u, v].dominates(count, flag, value),
                "label-cover inequality fails",
            )

        for ui, u in enumerate(order):
            base, base_flag = geometry.segment(p, u)
            if base_flag:
                terminal(base, 2 * edges[p][u])
            for v in order[ui + 1 :]:
                if orientation(vertices[p], vertices[u], vertices[v]) <= 0:
                    continue
                added, flag = geometry.shell(p, u, v)
                covered(u, v, min(n, base + added), base_flag or flag, edges[p][u] + edges[u][v])
        for (u, v), labels in states.items():
            for count, flag, cost in labels:
                if flag:
                    terminal(count, cost + edges[v][p])
            for w in order[positions[v] + 1 :]:
                if (
                    orientation(vertices[p], vertices[v], vertices[w]) <= 0
                    or orientation(vertices[u], vertices[v], vertices[w]) <= 0
                ):
                    continue
                added, flag = geometry.shell(p, v, w)
                for count, seen, cost in labels:
                    transitions += 1
                    covered(v, w, min(n, count + added), seen or flag, cost + edges[v][w])
    expected = []
    running = None
    for count in sorted(best, reverse=True):
        if running is None or best[count] < running:
            expected.append((count, best[count]))
            running = best[count]
    expected.reverse()
    profiles = case["profiles"]
    require(
        [(r["up_to"], r["perimeter_units"]) for r in profiles] == expected and expected[-1][0] == n,
        "incorrect terminal frontier",
    )
    for row in profiles:
        polygon = row["polygon"]
        require(
            bool(polygon) and all(type(u) is int and 0 <= u < m for u in polygon),
            "invalid polygon vertices",
        )
        require(hull(vertices, polygon) == polygon, "upper witness is not a canonical convex hull")
        enclosed, seen = geometry.polygon_mass(polygon)
        require(seen and enclosed >= row["up_to"], "upper witness misses anchor/quota")
        cost = (
            sum(edges[u][v] for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True))
            if len(polygon) > 1
            else 0
        )
        require(cost <= row["perimeter_units"], "upper witness exceeds certified integer cost")
        price = Q(row["perimeter_units"], 2 * (1 << precision))
        require(
            Q(row["lower"]) == max(Q(), price - delta)
            and Q(row["upper"]) == price + margin + delta,
            "incorrect all-quota interval",
        )
    resources = {
        "cells_with_anchor": m,
        "state_records": records,
        "label_records": label_records,
        "transition_relaxations": transitions,
        "profiles": len(profiles),
    }
    require(case["resources"] == resources, "incorrect certificate resource counts")
    return {
        "receivers": n,
        **resources,
        "quotas_certified": n + 1,
        "max_interval_width": str(max(Q(r["upper"]) - Q(r["lower"]) for r in profiles)),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.certificate.read_text())), sort_keys=True))


if __name__ == "__main__":
    main()
