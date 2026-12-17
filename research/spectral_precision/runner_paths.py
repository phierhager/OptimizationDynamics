"""Classical k-best convex-path dynamic programming with multiplicity covers.

The existing geometry kernel is reused. Paths carry explicit witnesses so a
separate checker can distinguish competitors after dominance pruning.
"""

from __future__ import annotations

import math

from precision_oracle import COUNT_GRID


def pack_paths(inner: dict) -> dict:
    """Omit derivable numeric weights and path costs from the certificate."""
    return {
        **inner,
        "protocol": "runner-paths-compact-v1",
        "geometry": {key: value for key, value in inner["geometry"].items() if key != "edge_units"},
        "roots": [
            {
                "root": root["root"],
                "states": [
                    {
                        "state": row["state"],
                        "labels": [[count, flag, path] for count, flag, _, path in row["labels"]],
                    }
                    for row in root["states"]
                ],
            }
            for root in inner["roots"]
        ],
        "profiles": [
            {"quota": row["quota"], "best": [path for _, path in row["best"]]}
            for row in inner["profiles"]
        ],
    }


def insert(table: dict, mass: int, flag: bool, cost: int, path: tuple, k: int) -> None:
    values = table.setdefault((mass, flag), [])
    if any(p == path for _, p in values):
        return
    values.append((cost, path))
    values.sort()
    del values[k:]


def prune(table: dict, k: int) -> dict:
    kept, anchored, unrestricted = {}, [], []
    for mass in sorted({mass for mass, _ in table}, reverse=True):
        yes, no = table.get((mass, True), []), table.get((mass, False), [])
        anchored = sorted(anchored + yes)[:k]
        unrestricted = sorted(unrestricted + yes + no)[:k]
        for flag, values, best in ((True, yes, anchored), (False, no, unrestricted)):
            chosen = [value for value in values if value in best]
            if chosen:
                kept[mass, flag] = chosen
    return kept


def solve_paths(
    vertices: list,
    locations: list,
    anchor: int,
    bits: int,
    k: int,
    radical: int = 1,
    *,
    edge_root=None,
) -> dict:
    if k not in (1, 2) or not 0 <= bits <= 16384:
        raise ValueError("one/two-best paths and bounded nonnegative edge precision required")
    if type(radical) is not int or radical <= 0:
        raise ValueError("positive squared metric scale required")
    n, m = len(locations), len(vertices)
    if not 1 <= n <= 4096 or not 1 <= m <= 64:
        raise ValueError("invalid finite path size")
    mass = [locations.count(i) for i in range(m)]
    edges = [[0] * m for _ in range(m)]
    roots_by_square = {}
    for i, a in enumerate(vertices):
        for j in range(i + 1, m):
            b = vertices[j]
            square = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
            if square not in roots_by_square:
                roots_by_square[square] = (
                    math.isqrt((radical * square) << (2 * bits))
                    if edge_root is None
                    else edge_root(radical * square, bits)[0]
                )
            edges[i][j] = edges[j][i] = roots_by_square[square]
    geometry = COUNT_GRID.Geometry({"vertices": vertices, "mass": mass, "anchor_index": anchor})
    terminals, roots, transitions = {}, [], 0
    insert(terminals, mass[anchor], True, 0, (anchor,), k)
    for p in range(anchor + 1):
        order, pending, records = geometry.order(p), {}, []
        for u in order:
            enclosed, seen = geometry.segment(p, u)
            if seen:
                insert(terminals, enclosed, True, 2 * edges[p][u], (p, u), k)
        for ui, u in enumerate(order):
            base, seen = geometry.segment(p, u)
            for v in order[ui + 1 :]:
                if COUNT_GRID.cross(vertices[p], vertices[u], vertices[v]) <= 0:
                    continue
                added, flag = geometry.triangle(p, u, v)
                insert(
                    pending.setdefault((u, v), {}),
                    min(n, base + added),
                    seen or flag,
                    edges[p][u] + edges[u][v],
                    (p, u, v),
                    k,
                )
        for vi, v in enumerate(order):
            for u in order[:vi]:
                labels = prune(pending.pop((u, v), {}), k)
                if not labels:
                    continue
                records.append(
                    {
                        "state": [u, v],
                        "labels": [
                            [count, int(flag), cost, list(path)]
                            for (count, flag), values in sorted(labels.items())
                            for cost, path in values
                        ],
                    }
                )
                for (count, flag), values in labels.items():
                    if flag:
                        for cost, path in values:
                            insert(terminals, count, True, cost + edges[v][p], path, k)
                for w in order[vi + 1 :]:
                    if (
                        COUNT_GRID.cross(vertices[p], vertices[v], vertices[w]) <= 0
                        or COUNT_GRID.cross(vertices[u], vertices[v], vertices[w]) <= 0
                    ):
                        continue
                    added, flag = geometry.triangle(p, v, w)
                    target = pending.setdefault((v, w), {})
                    for (count, seen), values in labels.items():
                        for cost, path in values:
                            transitions += 1
                            insert(
                                target,
                                min(n, count + added),
                                seen or flag,
                                cost + edges[v][w],
                                path + (w,),
                                k,
                            )
        roots.append({"root": p, "states": records})
    profiles = []
    for quota in range(n + 1):
        eligible = sorted(
            {
                (cost, path)
                for (count, _), values in terminals.items()
                if count >= quota
                for cost, path in values
            }
        )[:k]
        if not eligible:
            raise ArithmeticError("missing receiver quota")
        profiles.append({"quota": quota, "best": [[cost, list(path)] for cost, path in eligible]})
    return {
        "protocol": "runner-paths-v1",
        "multiplicity": k,
        "radical": radical,
        "edge_bits": bits,
        "geometry": {
            "vertices": [list(v) for v in vertices],
            "locations": locations,
            "mass": mass,
            "anchor_index": anchor,
            "edge_units": edges,
        },
        "roots": roots,
        "profiles": profiles,
        "resources": {
            "cells_with_anchor": m,
            "state_records": sum(len(r["states"]) for r in roots),
            "label_records": sum(len(s["labels"]) for r in roots for s in r["states"]),
            "transition_relaxations": transitions,
            "profiles": n + 1,
            "edge_square_root_classes": len(roots_by_square),
        },
    }
