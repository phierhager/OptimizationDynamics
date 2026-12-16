"""Distance-content costs with exact original-coordinate path geometry.

The frozen dynamic program is instantiated with a separate per-call planning
context. Its code, global planning function and source bytes remain unchanged.
The raw and oriented controls compute no Gaussian gcd or Gaussian quotient.
The joint route additionally normalizes coordinates before using exact costs.
"""

from __future__ import annotations

import math
from fractions import Fraction as Q
from types import FunctionType

from budget_frames import budget_frame
from gaussian_frames import clear_offsets, orient, unit_frame
from gaussian_frames import recognize as gaussian_recognize
from gaussian_oracle import bit_resources, legacy_resources, root_certificate
from precision_oracle import COUNT_ENGINE
from precision_oracle import solve as legacy_solve


def recognize(instance: dict) -> dict:
    scale, sites = clear_offsets(instance)
    vertices = sorted({(0, 0), *sites})
    base = {"scale": scale, "sites": [list(z) for z in sites]}
    if len(vertices) > 64:
        return {"kind": "site-limit", "accepted": False, "distinct_sites": len(vertices), **base}
    content = math.gcd(
        *(sum((a[j] - b[j]) ** 2 for j in (0, 1)) for a in vertices for b in vertices)
    )
    bad, tests = None, 0
    for i, a in enumerate(vertices):
        for j in range(i + 1, len(vertices)):
            b = vertices[j]
            normalized = sum((a[k] - b[k]) ** 2 for k in (0, 1)) // content
            tests += 1
            if math.isqrt(normalized) ** 2 != normalized:
                bad = [i, j, normalized]
                break
        if bad is not None:
            break
    return {
        "kind": "zero" if content == 0 else "distance-content",
        "content": content,
        "accepted": bad is None,
        "recognition_tests": tests,
        "bad_pair": bad,
        **base,
    }


def count_with_data(instance: dict, data: dict) -> dict:
    """Instantiate the existing path recurrence with an immutable local plan."""

    def fixed_plan(_instance: dict, _epsilon: Q) -> dict:
        return data

    original = COUNT_ENGINE.solve
    context = {**original.__globals__, "plan": fixed_plan}
    solve_fixed = FunctionType(
        original.__code__, context, "solve_fixed", original.__defaults__, original.__closure__
    )
    raw = solve_fixed(instance, Q(len(data["vertices"]), 2), "pareto")
    return {
        "protocol": "weighted-count-frontier-v1",
        "geometry": {
            name: raw["grid"][name]
            for name in ("vertices", "mass", "locations", "anchor_index", "edge_units")
        },
        "roots": raw["roots"],
        "profiles": [
            {name: row[name] for name in ("up_to", "perimeter_units", "polygon")}
            for row in raw["profiles"]
        ],
        "resources": raw["resources"],
    }


def frame_statistics(frame: dict) -> dict:
    witness = frame.get("bezout")
    return {
        "frame_coordinate_bits": max(abs(v).bit_length() for z in frame["sites"] for v in z),
        "orientation_root_bits": max(
            (a["root_bits"] for a in frame.get("attempts", [])), default=0
        ),
        "orientation_candidates": len(frame.get("attempts", [])),
        "orientation_point_tests": sum(a["points_tested"] for a in frame.get("attempts", [])),
        "budget_candidates": len(frame.get("candidates", [])),
        "budget_point_products": len(frame.get("candidates", [])) * len(frame["sites"]),
        "bezout_multiplications": witness["multiplications"] if witness else 0,
    }


def solve(
    instance: dict, epsilon: Q, frame_kind: str = "oriented", output: str = "interval"
) -> dict:
    if (
        epsilon < 0
        or frame_kind not in ("raw", "oriented", "joint", "budget", "budget-plus-one")
        or output not in ("interval", "algebraic")
    ):
        raise ValueError("invalid distance-content frame, tolerance or representation")
    gaussian = frame_kind in ("joint", "budget", "budget-plus-one")
    receipt = gaussian_recognize(instance) if gaussian else recognize(instance)
    sites, scale = receipt["sites"], receipt["scale"]
    base = {
        "protocol": "content-quota-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "frame_kind": frame_kind,
        "output": output,
        "recognition": receipt,
    }
    pairs = len({(0, 0), *(tuple(z) for z in sites)}) ** 2 if receipt["kind"] != "site-limit" else 0
    common = {
        "coordinate_scale_bits": scale.bit_length(),
        "input_coordinate_bits": max(abs(v).bit_length() for z in sites for v in z),
        "gcd_divisions": sum(len(row["quotients"]) for row in receipt.get("gcd_trace", [])),
        "recognition_pair_tests": receipt.get("recognition_tests", 0),
    }
    if not receipt["accepted"]:
        if output != "interval" or epsilon <= 0:
            raise ValueError("distance content did not certify an exact algebraic route")
        fallback = legacy_solve(instance, epsilon, "uniform")
        return {
            **base,
            "route": "fallback",
            "fallback": fallback,
            "profiles": fallback["attempts"][-1]["profiles"],
            "resources": {
                **legacy_resources(fallback),
                **common,
                **bit_resources(
                    sites,
                    fallback["normalization"]["sites"],
                    fallback["normalization"]["scale"],
                    pairs,
                    0,
                ),
                "frame_coordinate_bits": fallback["resources"]["normalized_coordinate_bits"],
                "orientation_root_bits": 0,
                "orientation_candidates": 0,
                "orientation_point_tests": 0,
                "output_root_bits": 0,
                "budget_candidates": 0,
                "budget_point_products": 0,
                "bezout_multiplications": 0,
            },
        }
    if frame_kind in ("budget", "budget-plus-one"):
        unit, frame = (1, 0), budget_frame(receipt, int(frame_kind == "budget-plus-one"))
    elif frame_kind == "joint":
        unit, frame = (1, 0), orient(receipt["quotient_sites"])
    elif frame_kind == "oriented":
        unit, rotated = unit_frame(sites)
        frame = orient(rotated)
    else:
        unit, frame = (1, 0), orient(sites, False)
    points = [tuple(z) for z in frame["sites"]]
    vertices = sorted({(0, 0), *points})
    locations = [vertices.index(z) for z in points]
    radical = receipt["content"] or 1
    factor = (
        frame["norm_factor"]
        if frame["kind"] == "height-budget"
        else (1 if gaussian else radical) * frame["length_scale"] ** 2
    )
    edges = []
    for a in vertices:
        row = []
        for b in vertices:
            square = sum((a[k] - b[k]) ** 2 for k in (0, 1))
            if square % factor:
                raise ArithmeticError("orientation changed the distance square class")
            length = math.isqrt(square // factor)
            if length * length * factor != square:
                raise ArithmeticError("distance-content edge is not integral")
            row.append(length)
        edges.append(row)
    data = {
        "bits": 0,
        "edge_bits": 0,
        "delta": Q(),
        "vertices": vertices,
        "locations": locations,
        "mass": [locations.count(i) for i in range(len(vertices))],
        "anchor_index": vertices.index((0, 0)),
        "edge_units": edges,
    }
    inner = count_with_data(instance, data)
    denominator = 2 * scale
    coefficients = [row["perimeter_units"] for row in inner["profiles"]]
    root = (
        root_certificate(radical, max(coefficients), denominator, epsilon)
        if output == "interval"
        else None
    )
    profiles = [
        {
            "up_to": row["up_to"],
            "coefficient": coefficient,
            "lower": str(Q(coefficient * root["lower_units"], denominator * (1 << root["bits"])))
            if root
            else None,
            "upper": str(Q(coefficient * root["upper_units"], denominator * (1 << root["bits"])))
            if root
            else None,
        }
        for row, coefficient in zip(inner["profiles"], coefficients, strict=True)
    ]
    return {
        **base,
        "route": "exact",
        "unit": list(unit),
        "frame": frame,
        "inner": inner,
        "radical": radical,
        "price_denominator": denominator,
        "root": root,
        "profiles": profiles,
        "resources": {
            **common,
            **frame_statistics(frame),
            **bit_resources(sites, frame["sites"], denominator, pairs, radical),
            "oracle_queries": 1,
            "label_records": inner["resources"]["label_records"],
            "transition_relaxations": inner["resources"]["transition_relaxations"],
            "frame_roots": len(inner["roots"]),
            "root_records_all": len(inner["roots"]),
            "edge_matrices": 1,
            "edge_units_bits": max(v.bit_length() for row in edges for v in row),
            "internal_edge_bits": 0,
            "output_root_bits": root["bits"] if root else 0,
        },
    }
