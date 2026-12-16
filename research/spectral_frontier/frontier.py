"""All-quota polygon DP with optional Pareto label pruning.

Classical convex-polygon dynamic programming is used. The certificate records
dominating label covers; an independent checker can establish lower bounds
without assuming that every recorded label is an attainable path.
"""

from __future__ import annotations

from fractions import Fraction as Q

from grid import Geometry, cross, plan


def prune(labels: dict) -> dict:
    kept = {}
    best_true = {}
    running = None
    for (mass, flag), (cost, path) in sorted(labels.items(), reverse=True):
        if not flag:
            continue
        if running is None or cost < running:
            best_true[mass] = cost
            kept[mass, True] = cost, path
            running = cost
    running_false = None
    true_cost = None
    for mass in sorted({m for m, _ in labels}, reverse=True):
        if mass in best_true:
            true_cost = best_true[mass] if true_cost is None else min(true_cost, best_true[mass])
        value = labels.get((mass, False))
        if value is None:
            continue
        cost, path = value
        if (running_false is None or cost < running_false) and (
            true_cost is None or cost < true_cost
        ):
            kept[mass, False] = cost, path
            running_false = cost
    return kept


def terminal_prune(labels: dict) -> dict:
    result, running = {}, None
    for mass in sorted(labels, reverse=True):
        cost, path = labels[mass]
        if running is None or cost < running:
            result[mass] = cost, path
            running = cost
    return result


def solve(instance: dict, epsilon: Q, mode: str = "pareto") -> dict:
    if mode not in ("pareto", "all-labels"):
        raise ValueError("unknown cardinality label representation")
    data = plan(instance, epsilon)
    geometry = Geometry(data)
    vertices, edges = data["vertices"], data["edge_units"]
    n = len(instance["points"])
    terminals = {data["mass"][geometry.anchor]: (0, (geometry.anchor,))}
    roots = []
    transitions = 0
    for p in range(geometry.anchor + 1):
        order = geometry.order(p)
        pending = {}
        for u in order:
            mass, flag = geometry.segment(p, u)
            if flag:
                candidate = 2 * edges[p][u], (p, u)
                if mass not in terminals or candidate < terminals[mass]:
                    terminals[mass] = candidate
        for ui, u in enumerate(order):
            initial_mass, initial_flag = geometry.segment(p, u)
            for v in order[ui + 1 :]:
                if cross(vertices[p], vertices[u], vertices[v]) <= 0:
                    continue
                added, flag = geometry.triangle(p, u, v)
                label = min(n, initial_mass + added), initial_flag or flag
                pending.setdefault((u, v), {})[label] = (edges[p][u] + edges[u][v], (p, u, v))
        records = []
        for vi, v in enumerate(order):
            for u in order[:vi]:
                labels = pending.pop((u, v), {})
                if not labels:
                    continue
                if mode == "pareto":
                    labels = prune(labels)
                records.append(
                    {
                        "state": [u, v],
                        "labels": [
                            [m, int(flag), cost] for (m, flag), (cost, _) in sorted(labels.items())
                        ],
                    }
                )
                for (mass, flag), (cost, path) in labels.items():
                    if flag:
                        candidate = cost + edges[v][p], path
                        if mass not in terminals or candidate < terminals[mass]:
                            terminals[mass] = candidate
                for w in order[vi + 1 :]:
                    if (
                        cross(vertices[p], vertices[v], vertices[w]) <= 0
                        or cross(vertices[u], vertices[v], vertices[w]) <= 0
                    ):
                        continue
                    added, contains_anchor = geometry.triangle(p, v, w)
                    target = pending.setdefault((v, w), {})
                    for (mass, flag), (cost, path) in labels.items():
                        transitions += 1
                        new_label = min(n, mass + added), flag or contains_anchor
                        new_cost = cost + edges[v][w]
                        previous = target.get(new_label)
                        if previous is None or (new_cost, path + (w,)) < previous:
                            target[new_label] = new_cost, path + (w,)
        terminals = terminal_prune(terminals)
        roots.append({"root": p, "states": records})
    terminals = terminal_prune(terminals)
    delta, scale = data["delta"], 1 << data["edge_bits"]
    margin = Q(len(vertices), 2 * scale)
    profiles = []
    for mass in sorted(terminals):
        cost, path = terminals[mass]
        price = Q(cost, 2 * scale)
        profiles.append(
            {
                "up_to": mass,
                "perimeter_units": cost,
                "polygon": list(path),
                "lower": str(max(Q(), price - delta)),
                "upper": str(price + margin + delta),
            }
        )
    if profiles[-1]["up_to"] != n:
        raise ArithmeticError("the full receiver quota is missing")
    return {
        "protocol": "planar-count-frontier-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "mode": mode,
        "grid": {
            "coordinate_bits": data["bits"],
            "vertices": [list(p) for p in vertices],
            "mass": data["mass"],
            "locations": data["locations"],
            "anchor_index": geometry.anchor,
            "error_bound": str(delta),
            "edge_bits": data["edge_bits"],
            "edge_units": edges,
        },
        "roots": roots,
        "profiles": profiles,
        "resources": {
            "cells_with_anchor": len(vertices),
            "state_records": sum(len(r["states"]) for r in roots),
            "label_records": sum(len(s["labels"]) for r in roots for s in r["states"]),
            "transition_relaxations": transitions,
            "profiles": len(profiles),
        },
    }
