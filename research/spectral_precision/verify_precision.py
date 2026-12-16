"""Independent rational checker for arithmetic-aware quota price intervals.

No producer module is imported. The existing count-certificate checker is
loaded by its exact source path; all normalization, precision, edge defects
and aggregate resource claims are checked separately here.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
from fractions import Fraction as Q
from pathlib import Path

CORE = Path(__file__).resolve().parent.parent / "spectral_frontier" / "verify_frontier.py"
SPEC = importlib.util.spec_from_file_location("_od_count_certificate", CORE)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("cannot load the independent count-certificate checker")
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def integer(value: object, lower: int, upper: int, name: str) -> int:
    require(type(value) is int and lower <= value <= upper, f"invalid {name}")
    return value


def normalization(instance: dict, epsilon: Q) -> dict:
    anchor = tuple(Q(v) for v in instance["anchor"])
    points = [tuple(Q(v) for v in row) for row in instance["points"]]
    require(len(anchor) == 2 and 1 <= len(points) <= 4096, "invalid placement size")
    require(all(len(row) == 2 for row in points), "nonplanar placement")
    offsets = [tuple(point[j] - anchor[j] for j in (0, 1)) for point in points]
    unique = sorted({(Q(), Q()), *offsets})
    if len(unique) <= 64:
        scale = math.lcm(*(v.denominator for row in unique for v in row))
        vertices = [tuple(int(scale * v) for v in row) for row in unique]
        distances = [sum((a[j] - b[j]) ** 2 for j in (0, 1)) for a in vertices for b in vertices]
        exact = all(math.isqrt(d) ** 2 == d for d in distances)
        if exact or epsilon == 0:
            return {
                "kind": "exact-distance" if exact else "exact-coordinates",
                "scale": scale,
                "error_bound": "0",
                "sites": [[int(scale * v) for v in row] for row in offsets],
            }
    require(epsilon > 0, "exact mode exceeds the finite site limit")
    for bits in range(33):
        scale = 1 << bits
        cells, errors = [], [(Q(), Q())]
        for row in offsets:
            cell = tuple(
                (2 * (scale * v).numerator + (scale * v).denominator)
                // (2 * (scale * v).denominator)
                for v in row
            )
            cells.append(cell)
            errors.append(tuple(row[j] - Q(cell[j], scale) for j in (0, 1)))
        delta = sum((max(e[j] for e in errors) - min(e[j] for e in errors) for j in (0, 1)), Q())
        if 4 * delta <= epsilon:
            require(len({(0, 0), *cells}) <= 64, "rounded site limit exceeded")
            return {
                "kind": "dyadic",
                "coordinate_bits": bits,
                "scale": scale,
                "error_bound": str(delta),
                "sites": [list(cell) for cell in cells],
            }
    raise ValueError("coordinate precision exceeds the finite cap")


def verify(case: dict) -> dict:
    require(case["protocol"] == "arithmetic-quota-precision-v1", "unknown precision protocol")
    method, instance, epsilon = case["method"], case["instance"], Q(case["epsilon"])
    require(method in ("uniform", "witness") and epsilon >= 0, "invalid precision policy")
    data = normalization(instance, epsilon)
    require(data == case["normalization"], "incorrect coordinate normalization")
    require(type(case["normalization"]["scale"]) is int, "noninteger coordinate scale")
    require(
        all(type(v) is int for row in case["normalization"]["sites"] for v in row),
        "noninteger normalized sites",
    )
    scale, delta = data["scale"], Q(data["error_bound"])
    vertices = sorted({(0, 0), *(tuple(row) for row in data["sites"])})
    m, remaining = len(vertices), epsilon - 2 * delta
    p = 0
    if method == "uniform":
        bound = m if m > 1 else 0
        require(remaining > 0 or bound == 0, "uniform exact mode has a positive margin")
        while Q(bound, 2 * scale * (1 << p)) > remaining:
            p += 1
            require(p <= 128, "uniform precision exceeds the finite cap")
    attempts = case["attempts"]
    require(1 <= len(attempts) <= 129, "invalid number of precision queries")
    labels, transitions, unit_bits = 0, 0, 0
    for index, attempt in enumerate(attempts):
        integer(attempt["extra_edge_bits"], 0, 128, "extra edge precision")
        require(attempt["extra_edge_bits"] == p, "precision policy does not match its history")
        inner = attempt["inner"]
        require(
            inner["instance"]
            == {
                "name": instance.get("name", "unnamed") + "-integer-grid",
                "anchor": ["0", "0"],
                "points": [[str(v) for v in row] for row in data["sites"]],
            },
            "incorrect inner placement",
        )
        require(Q(inner["epsilon"]) == Q(m, 2 * (1 << p)), "incorrect inner tolerance")
        require(
            inner["grid"]["coordinate_bits"] == 0 and inner["grid"]["edge_bits"] == p,
            "incorrect inner precision",
        )
        audit = CHECKER.verify(inner)
        labels += audit["label_records"]
        transitions += audit["transition_relaxations"]
        edges = inner["grid"]["edge_units"]
        unit_bits = max(unit_bits, *(v.bit_length() for row in edges for v in row))
        expected = []
        for row in inner["profiles"]:
            polygon = row["polygon"]
            bad = 0
            if len(polygon) > 1:
                for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True):
                    square = sum((vertices[u][j] - vertices[v][j]) ** 2 for j in (0, 1))
                    bad += int(edges[u][v] ** 2 != square << (2 * p))
            denominator = 2 * scale * (1 << p)
            price = Q(row["perimeter_units"], denominator)
            expected.append(
                {
                    "up_to": row["up_to"],
                    "irrational_edges": bad,
                    "lower": str(max(Q(), price - delta)),
                    "upper": str(price + Q(bad, denominator) + delta),
                }
            )
        require(attempt["profiles"] == expected, "incorrect selective edge-error intervals")
        require(
            all(type(row["irrational_edges"]) is int for row in attempt["profiles"]),
            "noninteger error-edge count",
        )
        accepted = all(Q(row["upper"]) - Q(row["lower"]) <= epsilon for row in expected)
        require(accepted == (index == len(attempts) - 1), "missing or superfluous precision query")
        if not accepted:
            require(method == "witness" and remaining > 0, "uncertified precision refinement")
            observed = max(row["irrational_edges"] for row in expected)
            p += 1
            while Q(observed, 2 * scale * (1 << p)) > remaining:
                p += 1
                require(p <= 128, "refinement exceeds the finite precision cap")
    resources = {
        "cells_with_anchor": m,
        "coordinate_scale_bits": scale.bit_length(),
        "normalized_coordinate_bits": max(abs(v).bit_length() for row in vertices for v in row),
        "edge_units_bits": unit_bits,
        "count_labels_final": audit["label_records"],
        "count_labels_all_attempts": labels,
        "oracle_queries": len(attempts),
        "transition_relaxations_all_attempts": transitions,
    }
    require(
        case["resources"] == resources and all(type(v) is int for v in case["resources"].values()),
        "incorrect aggregate resource accounting",
    )
    return {
        **resources,
        "quotas_certified": len(instance["points"]) + 1,
        "extra_edge_bits": p,
        "max_interval_width": str(max(Q(row["upper"]) - Q(row["lower"]) for row in expected)),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.certificate.read_text())), sort_keys=True))
