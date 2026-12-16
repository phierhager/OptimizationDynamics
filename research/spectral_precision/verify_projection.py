"""Independent checks of projection order, signed Gram frames and metric transport."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from verify_content import check_recognition, verify_weighted_paths
from verify_content import verify_any as verify_previous
from verify_gaussian import CHECKER, bit_resources, legacy_resources, same
from verify_gaussian import check_recognition as check_gaussian
from verify_precision import require
from verify_precision import verify as verify_legacy


def check_frame(receipt: dict, frame: dict, kind: str) -> None:
    sites = receipt["sites"]
    radical = receipt["content"] or 1
    if kind == "real-gcd":
        divisor = math.gcd(*(v for z in sites for v in z)) or 1
        require(radical % (divisor * divisor) == 0, "inexact real coordinate normalization")
        expected = {
            "kind": "real-gcd",
            "reference_index": None,
            "coordinate_divisor": divisor,
            "metric_factor": radical // (divisor * divisor),
            "sites": [[v // divisor for v in z] for z in sites],
        }
    elif kind != "gram":
        expected = {
            "kind": kind,
            "reference_index": None,
            "metric_factor": 1 if kind == "gaussian" else radical,
            "sites": receipt["quotient_sites"] if kind == "gaussian" else sites,
        }
    else:
        candidates = [(x * x + y * y, i) for i, (x, y) in enumerate(sites) if x or y]
        if not candidates:
            expected = {
                "kind": "zero",
                "reference_index": None,
                "coordinate_divisor": 1,
                "metric_factor": 1,
                "sites": sites,
            }
        else:
            squared, index = min(candidates)
            ref, content = sites[index], receipt["content"]
            require(squared % content == 0, "inexact Gram reference norm")
            points = []
            for x, y in sites:
                dot, det = x * ref[0] + y * ref[1], y * ref[0] - x * ref[1]
                require(dot % content == det % content == 0, "nonintegral signed Gram coordinate")
                points.append([dot // content, det // content])
            divisor = math.gcd(*(v for z in points for v in z)) or 1
            factor = squared // content
            require(factor % (divisor * divisor) == 0, "inexact Gram coordinate normalization")
            expected = {
                "kind": "gram",
                "reference_index": index,
                "coordinate_divisor": divisor,
                "metric_factor": factor // (divisor * divisor),
                "sites": [[v // divisor for v in z] for z in points],
            }
    same(frame, expected, "incorrect projected coordinate frame")


def check_projection(points: list, receipt: dict) -> None:
    vertices = sorted({(0, 0), *(tuple(z) for z in points)})
    if vertices.index((0, 0)) == 0:
        expected = {"kind": "identity", "direction": [1, 0], "point_tests": 0}
    else:
        polygon = [vertices[i] for i in CHECKER.hull(vertices, list(range(len(vertices))))]
        if len(polygon) >= 3 and (0, 0) in polygon:
            i = polygon.index((0, 0))
            before, after = polygon[i - 1], polygon[(i + 1) % len(polygon)]
            vx, vy = before[1] - after[1], after[0] - before[0]
            divisor = math.gcd(vx, vy)
            require(divisor > 0, "zero normal at strict hull vertex")
            vx, vy = vx // divisor, vy // divisor
            require(
                all(vx * x + vy * y > 0 for x, y in vertices if x or y),
                "anchor normal is not strict",
            )
            expected = {"kind": "vertex", "direction": [vx, vy], "point_tests": len(vertices) - 1}
        else:
            choices = []
            for vx, vy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
                order = sorted(
                    vertices,
                    key=lambda z, vx=vx, vy=vy: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0]),
                )
                choices.append((order.index((0, 0)), vx, vy))
            _, vx, vy = min(choices)
            expected = {"kind": "nonvertex", "direction": [vx, vy], "point_tests": 0}
    same(receipt, expected, "incorrect independent projection order")


def report_bits(case: dict) -> dict:
    profiles = [p for p in case["profiles"] if p["lower"] is not None]
    root = case.get("root")
    sites = case.get("recognition", {}).get("sites", [])
    return {
        "output_numerator_bits": max(
            (abs(Q(p[k]).numerator).bit_length() for p in profiles for k in ("lower", "upper")),
            default=0,
        ),
        "output_denominator_bits": max(
            (Q(p[k]).denominator.bit_length() for p in profiles for k in ("lower", "upper")),
            default=0,
        ),
        "root_units_bits": max(root["lower_units"].bit_length(), root["upper_units"].bit_length())
        if root
        else 0,
        "input_coordinate_gcd_bits": math.gcd(*(v for z in sites for v in z)).bit_length(),
    }


def path_structure(case: dict) -> str | None:
    if case.get("route") != "exact" or "inner" not in case:
        return None
    inner = case["inner"]
    if "geometry" not in inner:
        return None
    grid = inner["geometry"]
    labels = {grid["anchor_index"]: -1}
    for i, v in enumerate(grid["locations"]):
        labels.setdefault(v, i)
    normalized = {
        "edges": sorted(
            [labels[i], labels[j], e]
            for i, row in enumerate(grid["edge_units"])
            for j, e in enumerate(row)
        ),
        "roots": sorted(
            [
                labels[root["root"]],
                sorted(
                    [labels[r["state"][0]], labels[r["state"][1]], r["labels"]]
                    for r in root["states"]
                ),
            ]
            for root in inner["roots"]
        ),
        "profiles": [[p["up_to"], p["perimeter_units"]] for p in inner["profiles"]],
    }
    return hashlib.sha256(
        json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def verify(case: dict) -> dict:
    require(case["protocol"] == "projected-quota-v1", "unknown projected protocol")
    instance, epsilon, kind, output = (
        case["instance"],
        Q(case["epsilon"]),
        case["frame_kind"],
        case["output"],
    )
    require(
        epsilon >= 0
        and kind in ("distance", "real-gcd", "gaussian", "gram")
        and output in ("interval", "algebraic"),
        "invalid projected contract",
    )
    receipt = case["recognition"]
    if kind == "gaussian":
        scale, sites, divisions, _ = check_gaussian(instance, receipt)
    else:
        scale, sites = check_recognition(instance, receipt)
        divisions = 0
    common = {
        "coordinate_scale_bits": scale.bit_length(),
        "input_coordinate_bits": max(abs(v).bit_length() for z in sites for v in z),
        "gcd_divisions": divisions,
        "recognition_pair_tests": receipt.get("recognition_tests", 0),
        "orientation_root_bits": 0,
        "orientation_candidates": 0,
        "orientation_point_tests": 0,
        "budget_candidates": 0,
        "budget_point_products": 0,
        "bezout_multiplications": 0,
    }
    pairs = len({(0, 0), *sites}) ** 2 if receipt["kind"] != "site-limit" else 0
    if not receipt["accepted"]:
        require(
            case["route"] == "fallback" and output == "interval" and epsilon > 0,
            "invalid projection fallback",
        )
        inner = case["fallback"]
        same(inner["instance"], instance, "projection fallback changed input")
        require(
            inner["method"] == "uniform" and Q(inner["epsilon"]) == epsilon,
            "projection fallback changed accuracy",
        )
        audit = verify_legacy(inner)
        expected = inner["attempts"][-1]["profiles"]
        check_bits = audit["normalized_coordinate_bits"]
        resources = {
            **common,
            **legacy_resources(inner),
            **bit_resources(
                sites, inner["normalization"]["sites"], inner["normalization"]["scale"], pairs, 0
            ),
            "frame_coordinate_bits": check_bits,
            "output_root_bits": 0,
            "projection_point_tests": 0,
            "projection_direction_bits": 0,
            "projection_key_bits": 0,
            "gram_point_products": 0,
        }
    else:
        require(case["route"] == "exact", "projected exact route missing")
        frame, order, inner = case["frame"], case["projection"], case["inner"]
        check_frame(receipt, frame, kind)
        check_projection(frame["sites"], order)
        vx, vy = order["direction"]
        norm = vx * vx + vy * vy
        points = [tuple(z) for z in frame["sites"]]
        transformed = [(vx * x + vy * y, vx * y - vy * x) for x, y in points]
        vertices = sorted(
            {(0, 0), *points}, key=lambda z: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0])
        )
        same(
            inner["geometry"]["vertices"],
            [list(z) for z in vertices],
            "geometry was not ordered by the supplied projection",
        )
        require(
            inner["protocol"] == "projected-weighted-frontier-v1", "unknown projected path template"
        )
        grid = {
            **inner["geometry"],
            "vertices": [[vx * x + vy * y, vx * y - vy * x] for x, y in vertices],
        }
        view = {**inner, "protocol": "weighted-count-frontier-v1", "geometry": grid}
        audit = verify_weighted_paths(view, transformed, frame["metric_factor"] * norm)
        check_bits = max(abs(v).bit_length() for z in transformed for v in z)
        radical, denominator = receipt["content"] or 1, 2 * scale
        same(case["radical"], radical, "wrong projected scalar")
        same(case["price_denominator"], denominator, "wrong projected physical scale")
        coefficients = [r["perimeter_units"] for r in inner["profiles"]]
        root, bits = case["root"], 0
        if output == "algebraic":
            require(root is None, "undeclared projected numeric interval")
        else:
            lower = math.isqrt(radical)
            if lower * lower == radical:
                expected_root = {"bits": 0, "lower_units": lower, "upper_units": lower}
            else:
                require(epsilon > 0, "irrational projected exact numeric output")
                while Q(max(coefficients), denominator * (1 << bits)) > epsilon:
                    bits += 1
                    require(bits <= 512, "projected scalar cap exceeded")
                lower = math.isqrt(radical << (2 * bits))
                expected_root = {"bits": bits, "lower_units": lower, "upper_units": lower + 1}
            same(root, expected_root, "wrong projected scalar interval")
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
            "oracle_queries": 1,
            "label_records": audit["label_records"],
            "transition_relaxations": audit["transition_relaxations"],
            "frame_roots": len(inner["roots"]),
            "root_records_all": len(inner["roots"]),
            "edge_matrices": 1,
            "edge_units_bits": max(v.bit_length() for r in edges for v in r),
            "internal_edge_bits": 0,
            "frame_coordinate_bits": max(abs(v).bit_length() for z in points for v in z),
            "output_root_bits": bits,
            "projection_point_tests": order["point_tests"],
            "projection_direction_bits": max(abs(vx).bit_length(), abs(vy).bit_length()),
            "projection_key_bits": check_bits,
            "gram_point_products": len(points) if kind == "gram" and receipt["content"] else 0,
        }
    same(case["profiles"], expected, "incorrect projected physical prices")
    same(case["resources"], resources, "incorrect projected resource counts")
    width = (
        max(Q(r["upper"]) - Q(r["lower"]) for r in expected)
        if expected[0]["lower"] is not None
        else None
    )
    require(width is None or 0 <= width <= epsilon, "projected tolerance not certified")
    return {
        **resources,
        **report_bits(case),
        "verification_coordinate_bits": check_bits,
        "quotas_certified": len(instance["points"]) + 1,
        "max_interval_width": str(width) if width is not None else None,
        "exact_selection": case["route"] == "exact",
        "path_structure_sha256": path_structure(case),
    }


def verify_any(case: dict) -> dict:
    if case["protocol"] == "projected-quota-v1":
        return verify(case)
    audit = verify_previous(case)
    return {
        **audit,
        **report_bits(case),
        "path_structure_sha256": path_structure(case),
        "verification_coordinate_bits": audit["frame_coordinate_bits"],
        "projection_point_tests": 0,
        "projection_direction_bits": 0,
        "projection_key_bits": 0,
        "gram_point_products": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_any(json.loads(args.certificate.read_text())), sort_keys=True))
