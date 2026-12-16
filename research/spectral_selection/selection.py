"""Certified selection under a planar shared-label tensor price.

Classical maximum closure/min-cut and threshold-chain compression are reused.
Native max-flow is range-checked: SciPy 1.17 uses int32 flows. An elementary
integer Edmonds-Karp fallback handles larger capacities without truncation.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction as Q

from geometry import generators, groups, polygon, price


def integer_flow(
    nodes: int, arcs: list[tuple[int, int, int]]
) -> tuple[int, list[tuple[int, int, int]], set[int], str]:
    # Generated closure graphs have distinct arcs and no antiparallel pair.
    if (
        max((cap for _, _, cap in arcs), default=0) <= 2**31 - 1
        and sum(cap for u, _, cap in arcs if u == 0) <= 2**31 - 1
        and nodes <= 2**31 - 1
        and 2 * len(arcs) <= 2**31 - 1
    ):
        import numpy as np
        from scipy.sparse import csr_matrix
        from scipy.sparse.csgraph import maximum_flow

        rows = np.fromiter((u for u, _, _ in arcs), dtype=np.int32, count=len(arcs))
        columns = np.fromiter((v for _, v, _ in arcs), dtype=np.int32, count=len(arcs))
        capacities = np.fromiter((cap for _, _, cap in arcs), dtype=np.int32, count=len(arcs))
        matrix = csr_matrix((capacities, (rows, columns)), shape=(nodes, nodes))
        result = maximum_flow(matrix, 0, 1, method="dinic")
        coo = result.flow.tocoo()
        flows = [
            (int(u), int(v), int(f))
            for u, v, f in zip(coo.row, coo.col, coo.data, strict=True)
            if f > 0
        ]
        value = int(result.flow_value)
        backend = "scipy-dinic-int32-range-checked"
    else:
        adjacent = [[] for _ in range(nodes)]
        residual = {}
        for u, v, cap in arcs:
            adjacent[u].append(v)
            adjacent[v].append(u)
            residual[u, v] = cap
            residual[v, u] = 0
        value = 0
        while True:
            parent = {0: -1}
            queue = deque([0])
            while queue and 1 not in parent:
                u = queue.popleft()
                for v in adjacent[u]:
                    if v not in parent and residual[u, v] > 0:
                        parent[v] = u
                        queue.append(v)
            if 1 not in parent:
                break
            v, amount = 1, None
            while v != 0:
                u = parent[v]
                amount = residual[u, v] if amount is None else min(amount, residual[u, v])
                v = u
            v = 1
            while v != 0:
                u = parent[v]
                residual[u, v] -= amount
                residual[v, u] += amount
                v = u
            value += amount
        flows = [(u, v, cap - residual[u, v]) for u, v, cap in arcs if cap > residual[u, v]]
        backend = "python-integer-edmonds-karp"
    positive = {(u, v): f for u, v, f in flows}
    residual_adjacent = [[] for _ in range(nodes)]
    for u, v, cap in arcs:
        f = positive.get((u, v), 0)
        if f < cap:
            residual_adjacent[u].append(v)
        if f > 0:
            residual_adjacent[v].append(u)
    reachable, queue = {0}, deque([0])
    while queue:
        for v in residual_adjacent[queue.popleft()]:
            if v not in reachable:
                reachable.add(v)
                queue.append(v)
    if 1 in reachable:
        raise ArithmeticError("max-flow returned an augmenting path")
    return value, sorted(flows), reachable, backend


def graph(instance: dict, resolution: int, bits: int, mode: str) -> tuple:
    if mode not in ("chain", "coverage") or type(bits) is not int or not 0 <= bits <= 128:
        raise ValueError("invalid representation or capacity precision")
    points = [tuple(Q(x) for x in point) for point in instance["points"]]
    anchor = tuple(Q(x) for x in instance["anchor"])
    rewards, penalty = [Q(x) for x in instance["rewards"]], Q(instance["penalty"])
    if (
        len(points) != len(rewards)
        or not 1 <= len(points) <= 4096
        or min(rewards) < 0
        or penalty < 0
    ):
        raise ValueError("nonempty planar points and nonnegative rewards/penalty are required")
    if len(anchor) != 2 or any(len(point) != 2 for point in points):
        raise ValueError("planar coordinates required")
    vertices = polygon(resolution)
    vectors = generators(vertices)
    levels = groups(points, anchor, vectors)
    scale, large = 1 << bits, sum(rewards, Q()) + 1
    arcs = []

    def add(u: int, v: int, capacity: Q) -> None:
        integer = capacity.numerator * scale // capacity.denominator
        if integer > 0:
            arcs.append((u, v, integer))

    for i, reward in enumerate(rewards):
        add(0, 2 + i, reward)
    node = 2 + len(points)
    for group in levels:
        retained = []
        for j, (height, _) in enumerate(group):
            next_height = group[j + 1][0] if j + 1 < len(group) else Q()
            capacity = penalty * (height - next_height)
            if capacity.numerator * scale // capacity.denominator:
                retained.append((j, capacity))
        previous = -1
        for k, (j, capacity) in enumerate(retained):
            add(node + k, 1, capacity)
            if mode == "chain":
                for _, point in group[previous + 1 : j + 1]:
                    add(2 + point, node + k, large)
                if k + 1 < len(retained):
                    add(node + k, node + k + 1, large)
            else:
                for _, included in group[: j + 1]:
                    add(2 + included, node + k, large)
            previous = j
        node += len(retained)
    return node, arcs, points, anchor, rewards, penalty, vertices, vectors, levels


def solve_at(instance: dict, resolution: int, bits: int, mode: str = "chain") -> dict:
    nodes, arcs, points, anchor, rewards, penalty, vertices, vectors, levels = graph(
        instance, resolution, bits, mode
    )
    value, flows, reachable, backend = integer_flow(nodes, arcs)
    selected = [i for i in range(len(points)) if 2 + i in reachable]
    directional = price([anchor, *(points[i] for i in selected)], vectors)
    lower = Q(value, 1 << bits) - sum(rewards, Q())
    reward = sum((rewards[i] for i in selected), Q())
    dual_gap = penalty * directional - reward - lower
    geometric_gap = penalty * directional / (2 * resolution**2)
    return {
        "protocol": "planar-shared-label-selection-v1",
        "instance": instance,
        "representation": mode,
        "resolution": resolution,
        "capacity_bits": bits,
        "polygon": [[str(x), str(y)] for x, y in vertices],
        "selected": selected,
        "flow": [[u, v, str(f)] for u, v, f in flows],
        "flow_value": str(value),
        "lower": str(lower),
        "upper": str(lower + dual_gap + geometric_gap),
        "dual_gap": str(dual_gap),
        "geometry_gap": str(geometric_gap),
        "resources": {
            "nodes": nodes,
            "positive_capacity_arcs": len(arcs),
            "positive_projection_levels": sum(len(group) for group in levels),
            "retained_thresholds": nodes - 2 - len(points),
            "maximum_capacity_bits": max((cap.bit_length() for _, _, cap in arcs), default=0),
            "flow_records": len(flows),
            "backend": backend,
        },
    }


def solve(instance: dict, epsilon: Q, mode: str = "chain") -> dict:
    if epsilon <= 0:
        raise ValueError("positive absolute optimality tolerance required")
    resolution, bits, attempts = 1, 8, []
    while True:
        case = solve_at(instance, resolution, bits, mode)
        dual, geometry = Q(case["dual_gap"]), Q(case["geometry_gap"])
        attempts.append({"resolution": resolution, "capacity_bits": bits, **case["resources"]})
        if dual + geometry <= epsilon:
            case["epsilon"] = str(epsilon)
            case["attempts"] = attempts
            return case
        if dual >= geometry:
            bits += 4
        else:
            resolution *= 2
