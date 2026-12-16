"""Exact metric costs with independent projection order and signed Gram frames."""

from __future__ import annotations

import math
from fractions import Fraction as Q

from content_oracle import count_with_data, recognize
from gaussian_frames import hull
from gaussian_frames import recognize as gaussian_recognize
from gaussian_oracle import bit_resources, legacy_resources, root_certificate
from precision_oracle import solve as legacy_solve


def gram_frame(receipt: dict) -> dict:
    points = [tuple(z) for z in receipt["sites"]]
    candidates = [(x * x + y * y, i) for i, (x, y) in enumerate(points) if x or y]
    if not candidates:
        return {
            "kind": "zero",
            "reference_index": None,
            "coordinate_divisor": 1,
            "metric_factor": 1,
            "sites": receipt["sites"],
        }
    squared, index = min(candidates)
    ref, content = points[index], receipt["content"]
    if squared % content:
        raise ArithmeticError("content does not divide the reference norm")
    normalized = []
    for x, y in points:
        real, imag = x * ref[0] + y * ref[1], y * ref[0] - x * ref[1]
        if real % content or imag % content:
            raise ArithmeticError("planar content does not divide the signed Gram product")
        normalized.append([real // content, imag // content])
    divisor = math.gcd(*(v for z in normalized for v in z)) or 1
    factor = squared // content
    if factor % (divisor * divisor):
        raise ArithmeticError("coordinate gcd does not divide the Gram metric factor")
    return {
        "kind": "gram",
        "reference_index": index,
        "coordinate_divisor": divisor,
        "metric_factor": factor // (divisor * divisor),
        "sites": [[v // divisor for v in z] for z in normalized],
    }


def projection(points: list) -> dict:
    vertices = sorted({(0, 0), *(tuple(z) for z in points)})
    if vertices.index((0, 0)) == 0:
        return {"kind": "identity", "direction": [1, 0], "point_tests": 0}
    polygon = hull(vertices)
    if len(polygon) >= 3 and (0, 0) in polygon:
        i = polygon.index((0, 0))
        before, after = polygon[i - 1], polygon[(i + 1) % len(polygon)]
        vx, vy = before[1] - after[1], after[0] - before[0]
        divisor = math.gcd(vx, vy)
        vx, vy = vx // divisor, vy // divisor
        tested = 0
        for x, y in vertices:
            if x or y:
                tested += 1
                if vx * x + vy * y <= 0:
                    raise ArithmeticError("integer normal does not strictly separate the anchor")
        return {"kind": "vertex", "direction": [vx, vy], "point_tests": tested}
    choices = []
    for vx, vy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
        ordered = sorted(
            vertices, key=lambda z, vx=vx, vy=vy: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0])
        )
        choices.append((ordered.index((0, 0)), vx, vy))
    _, vx, vy = min(choices)
    return {"kind": "nonvertex", "direction": [vx, vy], "point_tests": 0}


def solve(
    instance: dict, epsilon: Q, frame_kind: str = "distance", output: str = "interval"
) -> dict:
    if (
        epsilon < 0
        or frame_kind not in ("distance", "real-gcd", "gaussian", "gram")
        or output not in ("interval", "algebraic")
    ):
        raise ValueError("invalid projected metric contract")
    receipt = gaussian_recognize(instance) if frame_kind == "gaussian" else recognize(instance)
    sites, scale = receipt["sites"], receipt["scale"]
    prefix = {
        "protocol": "projected-quota-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "frame_kind": frame_kind,
        "output": output,
        "recognition": receipt,
    }
    common = {
        "coordinate_scale_bits": scale.bit_length(),
        "input_coordinate_bits": max(abs(v).bit_length() for z in sites for v in z),
        "gcd_divisions": sum(len(r["quotients"]) for r in receipt.get("gcd_trace", [])),
        "recognition_pair_tests": receipt.get("recognition_tests", 0),
        "orientation_root_bits": 0,
        "orientation_candidates": 0,
        "orientation_point_tests": 0,
        "budget_candidates": 0,
        "budget_point_products": 0,
        "bezout_multiplications": 0,
    }
    pairs = len({(0, 0), *(tuple(z) for z in sites)}) ** 2 if receipt["kind"] != "site-limit" else 0
    if not receipt["accepted"]:
        if output != "interval" or epsilon <= 0:
            raise ValueError("projection did not certify an exact algebraic route")
        fallback = legacy_solve(instance, epsilon, "uniform")
        return {
            **prefix,
            "route": "fallback",
            "fallback": fallback,
            "profiles": fallback["attempts"][-1]["profiles"],
            "resources": {
                **common,
                **legacy_resources(fallback),
                **bit_resources(
                    sites,
                    fallback["normalization"]["sites"],
                    fallback["normalization"]["scale"],
                    pairs,
                    0,
                ),
                "frame_coordinate_bits": fallback["resources"]["normalized_coordinate_bits"],
                "output_root_bits": 0,
                "projection_point_tests": 0,
                "projection_direction_bits": 0,
                "projection_key_bits": 0,
                "gram_point_products": 0,
            },
        }
    radical = receipt["content"] or 1
    if frame_kind == "real-gcd":
        divisor = math.gcd(*(v for z in sites for v in z)) or 1
        if radical % (divisor * divisor):
            raise ArithmeticError("coordinate gcd does not divide distance content")
        frame = {
            "kind": "real-gcd",
            "reference_index": None,
            "coordinate_divisor": divisor,
            "metric_factor": radical // (divisor * divisor),
            "sites": [[v // divisor for v in z] for z in sites],
        }
    elif frame_kind == "gram":
        frame = gram_frame(receipt)
    else:
        frame = {
            "kind": frame_kind,
            "reference_index": None,
            "metric_factor": 1 if frame_kind == "gaussian" else radical,
            "sites": receipt["quotient_sites"] if frame_kind == "gaussian" else sites,
        }
    points = [tuple(z) for z in frame["sites"]]
    order = projection(points)
    vx, vy = order["direction"]
    keys = {z: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0]) for z in {(0, 0), *points}}
    vertices = sorted(keys, key=keys.__getitem__)
    locations = [vertices.index(z) for z in points]
    factor = frame["metric_factor"]
    edges = []
    for a in vertices:
        row = []
        for b in vertices:
            square = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
            length = math.isqrt(square // factor)
            if length * length * factor != square:
                raise ArithmeticError("projected integer distance is inexact")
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
    inner["protocol"] = "projected-weighted-frontier-v1"
    coefficients = [r["perimeter_units"] for r in inner["profiles"]]
    denominator = 2 * scale
    root = (
        root_certificate(radical, max(coefficients), denominator, epsilon)
        if output == "interval"
        else None
    )
    profiles = [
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
    return {
        **prefix,
        "route": "exact",
        "frame": frame,
        "projection": order,
        "inner": inner,
        "radical": radical,
        "price_denominator": denominator,
        "root": root,
        "profiles": profiles,
        "resources": {
            **common,
            **bit_resources(sites, frame["sites"], denominator, pairs, radical),
            "oracle_queries": 1,
            "label_records": inner["resources"]["label_records"],
            "transition_relaxations": inner["resources"]["transition_relaxations"],
            "frame_roots": len(inner["roots"]),
            "root_records_all": len(inner["roots"]),
            "edge_matrices": 1,
            "edge_units_bits": max(v.bit_length() for r in edges for v in r),
            "internal_edge_bits": 0,
            "frame_coordinate_bits": max(abs(v).bit_length() for z in points for v in z),
            "output_root_bits": root["bits"] if root else 0,
            "projection_point_tests": order["point_tests"],
            "projection_direction_bits": max(abs(vx).bit_length(), abs(vy).bit_length()),
            "projection_key_bits": max(abs(v).bit_length() for z in keys.values() for v in z),
            "gram_point_products": len(points)
            if frame_kind == "gram" and receipt["content"]
            else 0,
        },
    }
