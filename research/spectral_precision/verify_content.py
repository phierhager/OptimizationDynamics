"""Independent distance-content and exact weighted-path certificate checker.

Only independent checker code is imported. Integer weights are verified as
Euclidean lengths divided by one shared positive scalar. The recurrence is
the weighted extension of the frozen count-checker simulation, reusing its
independent geometry and dominating-cover classes.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from verify_budget import check_budget_frame
from verify_gaussian import (
    CHECKER,
    bit_resources,
    canonical_unit,
    check_frame,
    coordinates,
    frame_resources,
    legacy_resources,
    same,
)
from verify_gaussian import (
    check_recognition as check_gaussian_recognition,
)
from verify_gaussian import verify_any as verify_previous
from verify_precision import require
from verify_precision import verify as verify_legacy


def check_recognition(instance: dict, receipt: dict) -> tuple[int, list]:
    scale, sites = coordinates(instance)
    vertices = sorted({(0, 0), *sites})
    base = {"scale": scale, "sites": [list(z) for z in sites]}
    if len(vertices) > 64:
        same(
            receipt,
            {"kind": "site-limit", "accepted": False, "distinct_sites": len(vertices), **base},
            "incorrect content site limit",
        )
        return scale, sites
    content = 0
    for a in vertices:
        for b in vertices:
            content = math.gcd(content, (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)
    bad, tests = None, 0
    for i, a in enumerate(vertices):
        for j in range(i + 1, len(vertices)):
            b = vertices[j]
            square = ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) // content
            tests += 1
            if math.isqrt(square) ** 2 != square:
                bad = [i, j, square]
                break
        if bad is not None:
            break
    same(
        receipt,
        {
            "kind": "zero" if content == 0 else "distance-content",
            "content": content,
            "accepted": bad is None,
            "recognition_tests": tests,
            "bad_pair": bad,
            **base,
        },
        "incorrect distance-content receipt",
    )
    return scale, sites


def verify_weighted_paths(inner: dict, points: list, factor: int) -> dict:
    require(inner["protocol"] == "weighted-count-frontier-v1", "unknown weighted path protocol")
    require(type(factor) is int and factor > 0, "invalid squared length factor")
    vertices = sorted({(0, 0), *(tuple(z) for z in points)})
    m, n = len(vertices), len(points)
    require(1 <= m <= 64 and 1 <= n <= 4096, "invalid weighted path size")
    grid = inner["geometry"]
    same(grid["vertices"], [list(z) for z in vertices], "incorrect weighted vertices")
    locations = [vertices.index(tuple(z)) for z in points]
    mass = [locations.count(i) for i in range(m)]
    anchor_index = vertices.index((0, 0))
    same(grid["locations"], locations, "incorrect weighted locations")
    same(grid["mass"], mass, "incorrect weighted multiplicities")
    same(grid["anchor_index"], anchor_index, "incorrect weighted anchor")
    edges = grid["edge_units"]
    require(
        len(edges) == m and all(len(row) == m for row in edges), "incorrect weighted edge shape"
    )
    for i, a in enumerate(vertices):
        for j, b in enumerate(vertices):
            length = edges[i][j]
            require(type(length) is int and length >= 0, "invalid integer edge weight")
            require(
                length * length * factor == (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2,
                "inexact normalized distance",
            )
    geometry = CHECKER.AuditGeometry(vertices, mass, anchor_index)
    max_cost = m * max(max(row) for row in edges)
    best = {mass[anchor_index]: 0}

    def terminal(count: int, value: int) -> None:
        best[count] = min(best.get(count, value), value)

    same(
        [r["root"] for r in inner["roots"]], list(range(anchor_index + 1)), "missing weighted root"
    )
    records, labels_count, transitions = 0, 0, 0
    for root in inner["roots"]:
        p = root["root"]
        order = geometry.order(p)
        positions = {v: i for i, v in enumerate(order)}
        states, covers = {}, {}
        for row in root["states"]:
            u, v = row["state"]
            require(
                type(u) is int
                and type(v) is int
                and u in positions
                and v in positions
                and positions[u] < positions[v]
                and CHECKER.orientation(vertices[p], vertices[u], vertices[v]) > 0,
                "invalid weighted angular state",
            )
            require(
                (u, v) not in states and bool(row["labels"]), "duplicate or empty weighted state"
            )
            states[u, v] = row["labels"]
            covers[u, v] = CHECKER.Cover(row["labels"], n, max_cost)
            records += 1
            labels_count += len(row["labels"])

        def covered(
            u: int, v: int, count: int, flag: bool, value: int, table: dict = covers
        ) -> None:
            require(
                (u, v) in table and table[u, v].dominates(count, flag, value),
                "weighted label cover fails",
            )

        for ui, u in enumerate(order):
            base, base_flag = geometry.segment(p, u)
            if base_flag:
                terminal(base, 2 * edges[p][u])
            for v in order[ui + 1 :]:
                if CHECKER.orientation(vertices[p], vertices[u], vertices[v]) <= 0:
                    continue
                added, flag = geometry.shell(p, u, v)
                covered(u, v, min(n, base + added), base_flag or flag, edges[p][u] + edges[u][v])
        for (u, v), labels in states.items():
            for count, flag, cost in labels:
                if flag:
                    terminal(count, cost + edges[v][p])
            for w in order[positions[v] + 1 :]:
                if (
                    CHECKER.orientation(vertices[p], vertices[v], vertices[w]) <= 0
                    or CHECKER.orientation(vertices[u], vertices[v], vertices[w]) <= 0
                ):
                    continue
                added, flag = geometry.shell(p, v, w)
                for count, seen, cost in labels:
                    transitions += 1
                    covered(v, w, min(n, count + added), seen or flag, cost + edges[v][w])
    expected, running = [], None
    for count in sorted(best, reverse=True):
        if running is None or best[count] < running:
            expected.append([count, best[count]])
            running = best[count]
    expected.reverse()
    profiles = inner["profiles"]
    same(
        [[r["up_to"], r["perimeter_units"]] for r in profiles],
        expected,
        "incorrect weighted terminal frontier",
    )
    require(expected[-1][0] == n, "full weighted quota missing")
    for row in profiles:
        polygon = row["polygon"]
        require(
            bool(polygon) and all(type(u) is int and 0 <= u < m for u in polygon),
            "invalid weighted hull",
        )
        same(CHECKER.hull(vertices, polygon), polygon, "weighted witness is not a canonical hull")
        enclosed, seen = geometry.polygon_mass(polygon)
        require(seen and enclosed >= row["up_to"], "weighted witness misses quota or anchor")
        cost = (
            sum(edges[u][v] for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True))
            if len(polygon) > 1
            else 0
        )
        require(cost <= row["perimeter_units"], "weighted witness exceeds lower optimum")
    resources = {
        "cells_with_anchor": m,
        "state_records": records,
        "label_records": labels_count,
        "transition_relaxations": transitions,
        "profiles": len(profiles),
    }
    same(inner["resources"], resources, "incorrect weighted path counters")
    return resources


def verify(case: dict) -> dict:
    require(case["protocol"] == "content-quota-v1", "unknown distance-content protocol")
    instance, epsilon = case["instance"], Q(case["epsilon"])
    frame_kind, output = case["frame_kind"], case["output"]
    require(
        epsilon >= 0
        and frame_kind in ("raw", "oriented", "joint", "budget", "budget-plus-one")
        and output in ("interval", "algebraic"),
        "invalid content contract",
    )
    receipt = case["recognition"]
    gaussian = frame_kind in ("joint", "budget", "budget-plus-one")
    if gaussian:
        scale, sites, divisions, _ = check_gaussian_recognition(instance, receipt)
    else:
        scale, sites = check_recognition(instance, receipt)
        divisions = 0
    pairs = len({(0, 0), *sites}) ** 2 if receipt["kind"] != "site-limit" else 0
    common = {
        "coordinate_scale_bits": scale.bit_length(),
        "input_coordinate_bits": max(abs(v).bit_length() for z in sites for v in z),
        "gcd_divisions": divisions,
        "recognition_pair_tests": receipt.get("recognition_tests", 0),
    }
    if not receipt["accepted"]:
        require(
            case["route"] == "fallback" and output == "interval" and epsilon > 0,
            "invalid content fallback",
        )
        inner = case["fallback"]
        same(inner["instance"], instance, "content fallback changed input")
        require(
            inner["method"] == "uniform" and Q(inner["epsilon"]) == epsilon,
            "content fallback changed contract",
        )
        verify_legacy(inner)
        expected = inner["attempts"][-1]["profiles"]
        resources = {
            **legacy_resources(inner),
            **common,
            **bit_resources(
                sites, inner["normalization"]["sites"], inner["normalization"]["scale"], pairs, 0
            ),
            "frame_coordinate_bits": inner["resources"]["normalized_coordinate_bits"],
            "orientation_root_bits": 0,
            "orientation_candidates": 0,
            "orientation_point_tests": 0,
            "output_root_bits": 0,
            "budget_candidates": 0,
            "budget_point_products": 0,
            "bezout_multiplications": 0,
        }
    else:
        require(case["route"] == "exact", "accepted distance-content route discarded")
        if gaussian:
            unit, rotated = (1, 0), receipt["quotient_sites"]
        elif frame_kind == "oriented":
            unit, rotated = canonical_unit(sites)
        else:
            unit, rotated = (1, 0), sites
        same(case["unit"], list(unit), "incorrect content unit")
        frame = case["frame"]
        if frame_kind in ("budget", "budget-plus-one"):
            budget_work = check_budget_frame(receipt, frame, int(frame_kind == "budget-plus-one"))
            frame_work = {
                **budget_work,
                "frame_coordinate_bits": max(
                    abs(v).bit_length() for z in frame["sites"] for v in z
                ),
                "orientation_root_bits": 0,
                "orientation_candidates": 0,
                "orientation_point_tests": 0,
            }
        else:
            check_frame(rotated, frame, frame_kind != "raw")
            frame_work = {
                **frame_resources(frame),
                "budget_candidates": 0,
                "budget_point_products": 0,
                "bezout_multiplications": 0,
            }
        radical = receipt["content"] or 1
        denominator = 2 * scale
        same(case["radical"], radical, "incorrect distance radical")
        same(case["price_denominator"], denominator, "incorrect physical perimeter scale")
        inner = case["inner"]
        factor = (
            frame["norm_factor"]
            if frame["kind"] == "height-budget"
            else (1 if gaussian else radical) * frame["length_scale"] ** 2
        )
        audit = verify_weighted_paths(inner, frame["sites"], factor)
        coefficients = [r["perimeter_units"] for r in inner["profiles"]]
        root, bits = case["root"], 0
        if output == "algebraic":
            require(root is None, "undeclared content interval")
        else:
            lower = math.isqrt(radical)
            if lower * lower == radical:
                expected_root = {"bits": 0, "lower_units": lower, "upper_units": lower}
            else:
                require(epsilon > 0, "irrational exact numeric output")
                while Q(max(coefficients), denominator * (1 << bits)) > epsilon:
                    bits += 1
                    require(bits <= 512, "content scalar precision exceeds cap")
                lower = math.isqrt(radical << (2 * bits))
                expected_root = {"bits": bits, "lower_units": lower, "upper_units": lower + 1}
            same(root, expected_root, "incorrect distance scalar interval")
        expected = [
            {
                "up_to": r["up_to"],
                "coefficient": c,
                "lower": str(Q(c * root["lower_units"], denominator * (1 << root["bits"])))
                if root
                else None,
                "upper": str(Q(c * root["upper_units"], denominator * (1 << root["bits"])))
                if root
                else None,
            }
            for r, c in zip(inner["profiles"], coefficients, strict=True)
        ]
        edges = inner["geometry"]["edge_units"]
        resources = {
            **common,
            **bit_resources(sites, frame["sites"], denominator, pairs, radical),
            **frame_work,
            "oracle_queries": 1,
            "label_records": audit["label_records"],
            "transition_relaxations": audit["transition_relaxations"],
            "frame_roots": len(inner["roots"]),
            "root_records_all": len(inner["roots"]),
            "edge_matrices": 1,
            "edge_units_bits": max(v.bit_length() for row in edges for v in row),
            "internal_edge_bits": 0,
            "output_root_bits": bits,
        }
    same(case["profiles"], expected, "incorrect distance-content physical prices")
    same(case["resources"], resources, "incorrect distance-content resource counters")
    width = (
        max(Q(r["upper"]) - Q(r["lower"]) for r in expected)
        if expected[0]["lower"] is not None
        else None
    )
    require(width is None or 0 <= width <= epsilon, "distance-content numeric tolerance failed")
    return {
        **resources,
        "quotas_certified": len(instance["points"]) + 1,
        "max_interval_width": str(width) if width is not None else None,
        "exact_selection": case["route"] == "exact",
    }


def verify_any(case: dict) -> dict:
    if case["protocol"] == "content-quota-v1":
        return verify(case)
    return {
        **verify_previous(case),
        "budget_candidates": 0,
        "budget_point_products": 0,
        "bezout_multiplications": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_any(json.loads(args.certificate.read_text())), sort_keys=True))
