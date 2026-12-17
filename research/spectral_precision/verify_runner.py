"""Independent one/two-cover checks of distinct attainable convex paths.

Producer geometry and pruning are not imported. Every retained path is checked
as an actual canonical convex chain. Every incoming chain is retained literally
or has the required number of distinct dominating witnesses in the same state.
"""

from __future__ import annotations

import math
from bisect import bisect_left

from verify_gaussian import CHECKER, same
from verify_precision import require


class _CostCover:
    """Suffix order statistics over already checked, distinct paths."""

    def __init__(self, labels: list, k: int):
        self.paths = {path for _, _, _, path in labels}
        self.counts, self.thresholds = [], []
        for required in (False, True):
            rows = sorted((count, cost) for count, flag, cost, _ in labels if not required or flag)
            counts = [count for count, _ in rows]
            thresholds = [None] * len(rows)
            best = []
            for i in range(len(rows) - 1, -1, -1):
                best = sorted(best + [rows[i][1]])[:k]
                if len(best) == k:
                    thresholds[i] = best[-1]
            self.counts.append(counts)
            self.thresholds.append(thresholds)

    def dominates(self, count: int, flag: bool, cost: int, path: tuple) -> bool:
        if path in self.paths:
            return True
        j = bisect_left(self.counts[int(flag)], count)
        if j == len(self.counts[int(flag)]):
            return False
        threshold = self.thresholds[int(flag)][j]
        return threshold is not None and threshold <= cost


def expand_paths(
    inner: dict, points: list, direction: list, radical: int = 1, *, edge_root=None
) -> dict:
    """Reconstruct costs independently; no producer code is imported."""
    require(inner["protocol"] == "runner-paths-compact-v1", "noncompact path certificate")
    bits = inner["edge_bits"]
    require(type(bits) is int and 0 <= bits <= 16384, "invalid compact precision")
    require(type(radical) is int and radical > 0, "invalid compact metric scale")
    vx, vy = direction
    vertices = sorted(
        {(0, 0), *(tuple(z) for z in points)},
        key=lambda z: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0]),
    )
    m = len(vertices)
    same(inner["geometry"]["vertices"], [list(z) for z in vertices], "compact vertices changed")
    edges = [[0] * m for _ in range(m)]
    root_cache = {}
    for i in range(m):
        for j in range(i + 1, m):
            squared = (vertices[i][0] - vertices[j][0]) ** 2 + (
                vertices[i][1] - vertices[j][1]
            ) ** 2
            if squared not in root_cache:
                root_cache[squared] = (
                    math.isqrt((radical * squared) << (2 * bits))
                    if edge_root is None
                    else edge_root(radical * squared, bits)[0]
                )
            edges[i][j] = edges[j][i] = root_cache[squared]

    cost_cache = {}

    def open_cost(path: tuple) -> int:
        if path not in cost_cache:
            cost_cache[path] = (
                0 if len(path) < 2 else open_cost(path[:-1]) + edges[path[-2]][path[-1]]
            )
        return cost_cache[path]

    def cost(path: list, closed: bool = False) -> int:
        require(
            1 <= len(path) <= m and all(type(v) is int and 0 <= v < m for v in path),
            "invalid compact path",
        )
        total = open_cost(tuple(path))
        return total + edges[path[-1]][path[0]] if closed and len(path) > 1 else total

    return {
        **inner,
        "protocol": "runner-paths-v1",
        "geometry": {**inner["geometry"], "edge_units": edges},
        "roots": [
            {
                "root": root["root"],
                "states": [
                    {
                        "state": row["state"],
                        "labels": [
                            [count, flag, cost(path), path] for count, flag, path in row["labels"]
                        ],
                    }
                    for row in root["states"]
                ],
            }
            for root in inner["roots"]
        ],
        "profiles": [
            {"quota": row["quota"], "best": [[cost(path, True), path] for path in row["best"]]}
            for row in inner["profiles"]
        ],
    }


def verify_paths(inner: dict, points: list, direction: list, radical: int = 1) -> dict:
    if inner["protocol"] == "runner-paths-compact-v1":
        inner = expand_paths(inner, points, direction, radical)
    require(inner["protocol"] == "runner-paths-v1", "unknown runner protocol")
    require(type(radical) is int and radical > 0, "invalid squared metric scale")
    same(inner["radical"], radical, "runner metric scale changed")
    k, bits = inner["multiplicity"], inner["edge_bits"]
    require(type(k) is int and k in (1, 2), "invalid cover multiplicity")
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
            square = (radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)) << (2 * bits)
            value = edges[i][j]
            require(
                type(value) is int and 0 <= value and value * value <= square < (value + 1) ** 2,
                "incorrect runner edge enclosure",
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

        covers = {key: _CostCover(labels, k) for key, labels in states.items()}

        def covered(
            u: int, v: int, count: int, flag: bool, cost: int, path: tuple, table: dict = covers
        ) -> None:
            require((u, v) in table, "runner successor state omitted")
            require(
                table[u, v].dominates(count, flag, cost, path), "runner multiplicity cover fails"
            )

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
    return resources
