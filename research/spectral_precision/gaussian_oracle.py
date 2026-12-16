"""Common-radical quota optimization and a rational-orientation control."""

from __future__ import annotations

import math
from fractions import Fraction as Q

from gaussian_frames import clear_offsets, norm, orient, recognize, unit_frame
from precision_oracle import count_solve
from precision_oracle import solve as legacy_solve


def inner_instance(instance: dict, points: list, suffix: str) -> dict:
    return {
        "name": instance.get("name", "unnamed") + suffix,
        "anchor": ["0", "0"],
        "points": [[str(v) for v in row] for row in points],
    }


def root_certificate(radical: int, maximum: int, scale: int, epsilon: Q) -> dict:
    root = math.isqrt(radical)
    if root * root == radical:
        return {"bits": 0, "lower_units": root, "upper_units": root}
    if epsilon <= 0:
        raise ValueError("irrational interval output needs positive tolerance")
    ratio = Q(maximum, scale) / epsilon
    bits = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
    if ratio.denominator << bits < ratio.numerator:
        bits += 1
    if bits > 512:
        raise ValueError("common scalar output exceeds its 512-bit cap")
    lower = math.isqrt(radical << (2 * bits))
    return {"bits": bits, "lower_units": lower, "upper_units": lower + 1}


def geometry_resources(inner: dict) -> dict:
    return {
        "oracle_queries": 1,
        "label_records": inner["resources"]["label_records"],
        "transition_relaxations": inner["resources"]["transition_relaxations"],
        "frame_roots": len(inner["roots"]),
        "root_records_all": len(inner["roots"]),
        "internal_edge_bits": inner["grid"]["edge_bits"],
        "edge_matrices": 1,
        "edge_units_bits": max(v.bit_length() for row in inner["grid"]["edge_units"] for v in row),
    }


def legacy_resources(inner: dict) -> dict:
    return {
        "oracle_queries": len(inner["attempts"]),
        "label_records": inner["resources"]["count_labels_all_attempts"],
        "transition_relaxations": inner["resources"]["transition_relaxations_all_attempts"],
        "frame_roots": len(inner["attempts"][-1]["inner"]["roots"]),
        "root_records_all": sum(len(row["inner"]["roots"]) for row in inner["attempts"]),
        "internal_edge_bits": inner["attempts"][-1]["extra_edge_bits"],
        "edge_matrices": len(inner["attempts"]),
        "edge_units_bits": inner["resources"]["edge_units_bits"],
    }


def bit_resources(
    sites: list, frame: list, denominator: int, content_pairs: int, radical: int
) -> dict:
    return {
        "input_coordinate_payload_bits": sum(abs(v).bit_length() for row in sites for v in row),
        "frame_coordinate_payload_bits": sum(abs(v).bit_length() for row in frame for v in row),
        "similarity_scale_bits": denominator.bit_length(),
        "content_norm_evaluations": content_pairs,
        "common_radical_bits": radical.bit_length(),
    }


def oriented_uniform(instance: dict, epsilon: Q) -> dict:
    if epsilon <= 0:
        raise ValueError("the uniform orientation control needs positive tolerance")
    scale, sites = clear_offsets(instance)
    if len({(0, 0), *sites}) > 64:
        raise ValueError("orientation control supports at most 64 exact sites")
    unit, rotated = unit_frame(sites)
    frame = orient(rotated)
    denominator = scale * frame["length_scale"]
    inner = legacy_solve(
        inner_instance(instance, frame["sites"], "-orientation-control"),
        epsilon * denominator,
        "uniform",
    )
    profiles = [
        {
            "up_to": row["up_to"],
            "lower": str(Q(row["lower"]) / denominator),
            "upper": str(Q(row["upper"]) / denominator),
        }
        for row in inner["attempts"][-1]["profiles"]
    ]
    return {
        "protocol": "oriented-quota-control-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "scale": scale,
        "sites": [list(v) for v in sites],
        "unit": list(unit),
        "frame": frame,
        "inner": inner,
        "profiles": profiles,
        "resources": {
            **legacy_resources(inner),
            **bit_resources(sites, frame["sites"], denominator, 0, 0),
            "coordinate_scale_bits": scale.bit_length(),
            "input_coordinate_bits": max(abs(v).bit_length() for row in sites for v in row),
            "frame_coordinate_bits": max(
                abs(v).bit_length() for row in frame["sites"] for v in row
            ),
            "orientation_root_bits": max((a["root_bits"] for a in frame["attempts"]), default=0),
            "orientation_candidates": len(frame["attempts"]),
            "orientation_point_tests": sum(a["points_tested"] for a in frame["attempts"]),
            "gcd_divisions": 0,
            "recognition_pair_tests": 0,
            "output_root_bits": 0,
        },
    }


def solve(
    instance: dict, epsilon: Q, frame_kind: str = "oriented", output: str = "interval"
) -> dict:
    if frame_kind not in ("primitive", "oriented") or output not in ("interval", "algebraic"):
        raise ValueError("unknown arithmetic frame or output representation")
    if epsilon < 0:
        raise ValueError("nonnegative tolerance required")
    recognition = recognize(instance)
    prefix = {
        "protocol": "gaussian-quota-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "frame_kind": frame_kind,
        "output": output,
        "recognition": recognition,
    }
    input_bits = max(abs(v).bit_length() for row in recognition["sites"] for v in row)
    divisions = sum(len(row["quotients"]) for row in recognition.get("gcd_trace", []))
    common = {
        "coordinate_scale_bits": recognition["scale"].bit_length(),
        "input_coordinate_bits": input_bits,
        "gcd_divisions": divisions,
        "recognition_pair_tests": recognition.get("recognition_tests", 0),
    }
    content_pairs = len({(0, 0), *(tuple(z) for z in recognition["sites"])}) ** 2
    if recognition["kind"] == "site-limit":
        content_pairs = 0
    if not recognition["accepted"]:
        if output != "interval" or epsilon <= 0:
            raise ValueError(
                "the common-radical recognizer did not certify an exact algebraic route"
            )
        fallback = legacy_solve(instance, epsilon, "uniform")
        return {
            **prefix,
            "route": "fallback",
            "fallback": fallback,
            "profiles": fallback["attempts"][-1]["profiles"],
            "resources": {
                **legacy_resources(fallback),
                **bit_resources(
                    recognition["sites"],
                    fallback["normalization"]["sites"],
                    fallback["normalization"]["scale"],
                    content_pairs,
                    0,
                ),
                **common,
                "frame_coordinate_bits": fallback["resources"]["normalized_coordinate_bits"],
                "orientation_root_bits": 0,
                "orientation_candidates": 0,
                "orientation_point_tests": 0,
                "output_root_bits": 0,
            },
        }
    frame = orient(recognition["quotient_sites"], frame_kind == "oriented")
    points = frame["sites"]
    m = len({(0, 0), *(tuple(row) for row in points)})
    inner = count_solve(inner_instance(instance, points, "-gaussian-frame"), Q(m, 2), "pareto")
    if inner["grid"]["coordinate_bits"] or inner["grid"]["edge_bits"]:
        raise ArithmeticError("exact Gaussian route did not use zero extra edge bits")
    coefficients = []
    for row in inner["profiles"]:
        if row["perimeter_units"] % 2:
            raise ArithmeticError("integer-coordinate integral polygon has odd perimeter")
        coefficients.append(row["perimeter_units"] // 2)
    radical = norm(tuple(recognition["divisor"]))
    denominator = recognition["scale"] * frame["length_scale"]
    root = (
        root_certificate(radical, max(coefficients), denominator, epsilon)
        if output == "interval"
        else None
    )
    profiles = []
    for row, coefficient in zip(inner["profiles"], coefficients, strict=True):
        profiles.append(
            {
                "up_to": row["up_to"],
                "coefficient": coefficient,
                "lower": str(
                    Q(coefficient * root["lower_units"], denominator * (1 << root["bits"]))
                )
                if root
                else None,
                "upper": str(
                    Q(coefficient * root["upper_units"], denominator * (1 << root["bits"]))
                )
                if root
                else None,
            }
        )
    return {
        **prefix,
        "route": "exact",
        "frame": frame,
        "inner": inner,
        "radical": radical,
        "price_denominator": denominator,
        "root": root,
        "profiles": profiles,
        "resources": {
            **geometry_resources(inner),
            **bit_resources(recognition["sites"], points, denominator, content_pairs, radical),
            **common,
            "frame_coordinate_bits": max(abs(v).bit_length() for row in points for v in row),
            "orientation_root_bits": max((a["root_bits"] for a in frame["attempts"]), default=0),
            "orientation_candidates": len(frame["attempts"]),
            "orientation_point_tests": sum(a["points_tested"] for a in frame["attempts"]),
            "output_root_bits": root["bits"] if root else 0,
        },
    }
