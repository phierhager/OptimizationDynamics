"""Standard-library audit of a planar tensor-price selection certificate.

No graph optimizer or producer is imported. Unit-circle membership, global
angular order, central symmetry and every facet's inradius are checked in
rational arithmetic. A sparse feasible flow bounds every discrete selection.
"""

from __future__ import annotations

import json
import sys
from bisect import bisect_left
from fractions import Fraction as Q
from functools import cmp_to_key
from pathlib import Path


def rational(value: object) -> Q:
    if not isinstance(value, str) or not 1 <= len(value) <= 4096:
        raise ValueError("a bounded canonical rational string is required")
    parsed = Q(value)
    if str(parsed) != value:
        raise ValueError("noncanonical rational")
    return parsed


def natural(value: object) -> int:
    if not isinstance(value, str) or not 1 <= len(value) <= 2048:
        raise ValueError("a bounded natural string is required")
    parsed = int(value)
    if parsed < 0 or str(parsed) != value:
        raise ValueError("noncanonical natural")
    return parsed


def angular_compare(a: tuple, b: tuple) -> int:
    upper_a = a[1] > 0 or (a[1] == 0 and a[0] > 0)
    upper_b = b[1] > 0 or (b[1] == 0 and b[0] > 0)
    if upper_a != upper_b:
        return -1 if upper_a else 1
    cross = a[0] * b[1] - a[1] * b[0]
    return -1 if cross > 0 else int(cross < 0)


def read_polygon(data: list, resolution: int) -> list[tuple]:
    if type(resolution) is not int or not 1 <= resolution <= 256 or len(data) != 4 * resolution:
        raise ValueError("incorrect polygon resolution")
    vertices = [tuple(rational(x) for x in point) for point in data]
    if any(len(point) != 2 or point[0] ** 2 + point[1] ** 2 != 1 for point in vertices):
        raise ValueError("polygon vertex is not on the unit circle")
    if len(set(vertices)) != len(vertices) or vertices != sorted(
        vertices, key=cmp_to_key(angular_compare)
    ):
        raise ValueError("polygon lacks global angular order")
    half = len(vertices) // 2
    if any(vertices[j + half] != (-vertices[j][0], -vertices[j][1]) for j in range(half)):
        raise ValueError("polygon lacks central symmetry")
    c = Q(2 * resolution**2, 2 * resolution**2 + 1)
    for j, a in enumerate(vertices):
        b = vertices[(j + 1) % len(vertices)]
        cross = a[0] * b[1] - a[1] * b[0]
        length_squared = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
        if cross <= 0 or cross**2 < c**2 * length_squared:
            raise ValueError("polygon fails the certified inradius")
    return [
        ((vertices[j + 1][0] - vertices[j][0]) / 2, (vertices[j + 1][1] - vertices[j][1]) / 2)
        for j in range(half)
    ]


def verify_case(case: dict) -> dict:
    core = {
        "protocol",
        "instance",
        "representation",
        "resolution",
        "capacity_bits",
        "polygon",
        "selected",
        "flow",
        "flow_value",
        "lower",
        "upper",
        "dual_gap",
        "geometry_gap",
        "resources",
    }
    if (
        set(case) not in (core, core | {"epsilon", "attempts"})
        or case["protocol"] != "planar-shared-label-selection-v1"
    ):
        raise ValueError("incorrect selection certificate protocol or fields")
    instance = case["instance"]
    if set(instance) != {"name", "points", "anchor", "rewards", "penalty"}:
        raise ValueError("incorrect finite instance fields")
    points = [tuple(rational(x) for x in point) for point in instance["points"]]
    anchor = tuple(rational(x) for x in instance["anchor"])
    rewards, penalty = [rational(x) for x in instance["rewards"]], rational(instance["penalty"])
    n = len(points)
    if (
        not 1 <= n <= 4096
        or len(anchor) != 2
        or any(len(point) != 2 for point in points)
        or len(rewards) != n
    ):
        raise ValueError("invalid planar point/reward dimensions")
    if min(rewards) < 0 or penalty < 0:
        raise ValueError("negative reward or penalty")
    resolution, bits = case["resolution"], case["capacity_bits"]
    if type(bits) is not int or not 0 <= bits <= 128:
        raise ValueError("capacity precision is out of range")
    vectors = read_polygon(case["polygon"], resolution)
    projections, locations, rank, retained, next_retained = [], {}, {}, [], {}
    node = n + 2
    scale = 1 << bits
    for gx, gy in vectors:
        for sign in (1, -1):
            heights = [
                (sign * (gx * (x - anchor[0]) + gy * (y - anchor[1])), i)
                for i, (x, y) in enumerate(points)
            ]
            ordered = sorted(
                (pair for pair in heights if pair[0] > 0), key=lambda pair: (-pair[0], pair[1])
            )
            group_id = len(projections)
            projections.append(ordered)
            for j, (_, i) in enumerate(ordered):
                rank[group_id, i] = j
            kept = []
            for j, (height, _) in enumerate(ordered):
                successor = ordered[j + 1][0] if j + 1 < len(ordered) else Q()
                weight = penalty * (height - successor)
                if weight.numerator * scale // weight.denominator > 0:
                    locations[node + len(kept)] = (group_id, j, len(kept))
                    kept.append(j)
            for j, (_, i) in enumerate(ordered):
                k = bisect_left(kept, j)
                if k < len(kept):
                    next_retained[group_id, i] = k
            retained.append(kept)
            node += len(kept)
    total_reward, large = sum(rewards, Q()), sum(rewards, Q()) + 1
    mode = case["representation"]
    if mode not in ("chain", "coverage"):
        raise ValueError("unknown closure representation")

    def capacity(u: int, v: int) -> Q:
        if u == 0 and 2 <= v < n + 2:
            return rewards[v - 2]
        if u in locations and v == 1:
            group_id, j, _ = locations[u]
            heights = projections[group_id]
            successor = heights[j + 1][0] if j + 1 < len(heights) else Q()
            return penalty * (heights[j][0] - successor)
        if v in locations and 2 <= u < n + 2:
            group_id, j, k = locations[v]
            r = rank.get((group_id, u - 2))
            if r is not None and (
                next_retained.get((group_id, u - 2)) == k if mode == "chain" else r <= j
            ):
                return large
        if mode == "chain" and u in locations and v in locations:
            a, _, j = locations[u]
            b, _, k = locations[v]
            if a == b and k == j + 1:
                return large
        raise ValueError("flow uses a nonexistent directed arc")

    divergence = [0] * node
    seen = set()
    for record in case["flow"]:
        if len(record) != 3:
            raise ValueError("incorrect flow record")
        u, v, raw = record
        if (
            type(u) is not int
            or type(v) is not int
            or not 0 <= u < node
            or not 0 <= v < node
            or (u, v) in seen
        ):
            raise ValueError("invalid or duplicate flow endpoint")
        seen.add((u, v))
        f, bound = natural(raw), capacity(u, v)
        if f == 0 or Q(f, scale) > bound:
            raise ValueError("flow exceeds the exact rational capacity")
        divergence[u] += f
        divergence[v] -= f
    value = natural(case["flow_value"])
    if divergence != [value, -value] + [0] * (node - 2):
        raise ValueError("flow does not conserve at internal vertices")
    selected = case["selected"]
    if any(type(i) is not int or not 0 <= i < n for i in selected) or selected != sorted(
        set(selected)
    ):
        raise ValueError("invalid selected set")
    chosen = [anchor, *(points[i] for i in selected)]
    directional = Q()
    for gx, gy in vectors:
        scores = [gx * x + gy * y for x, y in chosen]
        directional += max(scores) - min(scores)
    gain = sum((rewards[i] for i in selected), Q())
    lower = Q(value, scale) - total_reward
    dual_gap = penalty * directional - gain - lower
    geometry_gap = penalty * directional / (2 * resolution**2)
    upper = lower + dual_gap + geometry_gap
    if dual_gap < 0 or any(
        rational(case[key]) != val
        for key, val in (
            ("lower", lower),
            ("upper", upper),
            ("dual_gap", dual_gap),
            ("geometry_gap", geometry_gap),
        )
    ):
        raise ValueError("incorrect objective interval or error decomposition")
    finite_caps = rewards + [
        penalty * (group[j][0] - (group[j + 1][0] if j + 1 < len(group) else Q()))
        for group in projections
        for j in range(len(group))
    ]
    ints = [cap.numerator * scale // cap.denominator for cap in finite_caps]
    level_count = sum(len(group) for group in projections)
    structure_count = (
        sum(group[-1] + 1 for group in retained if group)
        + sum(max(0, len(group) - 1) for group in retained)
        if mode == "chain"
        else sum(j + 1 for group in retained for j in group)
    )
    maximum = max(ints, default=0)
    retained_count = sum(len(group) for group in retained)
    if retained_count:
        maximum = max(maximum, large.numerator * scale // large.denominator)
    arc_count = sum(i > 0 for i in ints) + structure_count
    backend = (
        "scipy-dinic-int32-range-checked"
        if maximum <= 2**31 - 1
        and sum(ints[:n]) <= 2**31 - 1
        and node <= 2**31 - 1
        and 2 * arc_count <= 2**31 - 1
        else "python-integer-edmonds-karp"
    )
    expected_resources = {
        "nodes": node,
        "positive_capacity_arcs": arc_count,
        "positive_projection_levels": level_count,
        "retained_thresholds": retained_count,
        "maximum_capacity_bits": maximum.bit_length(),
        "flow_records": len(seen),
        "backend": backend,
    }
    if case["resources"] != expected_resources or any(
        type(case["resources"][key]) is not int for key in expected_resources if key != "backend"
    ):
        raise ValueError("incorrect graph representation resource counts")
    if "epsilon" in case:
        epsilon = rational(case["epsilon"])
        if epsilon <= 0 or upper - lower > epsilon:
            raise ValueError("uncertified requested optimality tolerance")
        if not case["attempts"] or case["attempts"][-1] != {
            "resolution": resolution,
            "capacity_bits": bits,
            **case["resources"],
        }:
            raise ValueError("final attempt does not match the certified graph")
    return {
        "name": instance["name"],
        "selected_points": len(selected),
        "lower": str(lower),
        "upper": str(upper),
        "gap": str(upper - lower),
        "all_discrete_selections_bounded": True,
        "exact_maxflow_required_by_checker": False,
        "general_tensor_price_oracle": False,
        "kernel_replayed_per_certificate": False,
        "epsilon_contract_checked": "epsilon" in case,
    }


def verify_artifact(artifact: dict) -> dict:
    rows = [verify_case(case) for case in artifact["cases"]]
    if not rows:
        raise ValueError("empty evidence")
    return {
        "certificates": len(rows),
        "all_selection_intervals_audited": True,
        "epsilon_certificates": sum(row["epsilon_contract_checked"] for row in rows),
        "coarse_interval_witnesses": sum(not row["epsilon_contract_checked"] for row in rows),
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
