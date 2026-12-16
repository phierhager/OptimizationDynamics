"""Independent integer certificate checks for Gaussian quota frames.

No Gaussian producer or frame planner is imported. Euclidean divisions,
coordinate changes, rational unit directions and scalar root intervals are
replayed here; the existing independent count checker supplies path dominance.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from verify_precision import CHECKER, require
from verify_precision import verify as verify_legacy

UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def same(actual: object, expected: object, message: str) -> None:
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def product(a: tuple, b: tuple) -> tuple:
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def square(z: tuple) -> int:
    return z[0] * z[0] + z[1] * z[1]


def coordinates(instance: dict) -> tuple[int, list]:
    def rational(value: object) -> Q:
        require(type(value) in (int, str) or isinstance(value, Q), "inexact coordinate type")
        return Q(value)

    anchor = tuple(rational(x) for x in instance["anchor"])
    points = [tuple(rational(x) for x in row) for row in instance["points"]]
    require(
        len(anchor) == 2 and 1 <= len(points) <= 4096 and all(len(v) == 2 for v in points),
        "invalid rational planar instance",
    )
    offsets = [(x - anchor[0], y - anchor[1]) for x, y in points]
    scale = math.lcm(*(v.denominator for row in offsets for v in row))
    return scale, [(int(x * scale), int(y * scale)) for x, y in offsets]


def canonical_unit(points: list) -> tuple[tuple, list]:
    frames = []
    for unit in UNITS:
        frame = [product(unit, tuple(z)) for z in points]
        rank = sorted({(0, 0), *frame}).index((0, 0))
        frames.append(((rank, sorted(frame), unit), unit, frame))
    _, unit, frame = min(frames)
    return unit, frame


def check_recognition(instance: dict, receipt: dict) -> tuple[int, list, int, int]:
    scale, sites = coordinates(instance)
    vertices = sorted({(0, 0), *sites})
    if len(vertices) > 64:
        same(
            receipt,
            {
                "kind": "site-limit",
                "scale": scale,
                "sites": [list(z) for z in sites],
                "accepted": False,
                "distinct_sites": len(vertices),
            },
            "incorrect finite recognition limit",
        )
        return scale, sites, 0, 0
    trace = receipt["gcd_trace"]
    require(len(trace) == len(vertices), "incomplete Gaussian Euclid trace")
    g, divisions = (0, 0), 0
    for point, row in zip(vertices, trace, strict=True):
        same(row["point"], list(point), "wrong Euclidean generator")
        a, b = g, point
        for q in row["quotients"]:
            require(b != (0, 0), "division after Euclidean termination")
            require(len(q) == 2 and all(type(x) is int for x in q), "invalid quotient")
            norm_b = square(b)
            real, imag = product(a, (b[0], -b[1]))
            same(
                q,
                [(2 * real + norm_b) // (2 * norm_b), (2 * imag + norm_b) // (2 * norm_b)],
                "incorrect nearest Gaussian quotient",
            )
            ab = product(tuple(q), b)
            remainder = a[0] - ab[0], a[1] - ab[1]
            require(square(remainder) < norm_b, "Euclidean norm did not decrease")
            a, b = b, remainder
            divisions += 1
        require(b == (0, 0), "truncated Euclidean calculation")
        g = a
    content = 0
    for a in vertices:
        for b in vertices:
            content = math.gcd(content, square((a[0] - b[0], a[1] - b[1])))
    require(square(g) == content, "incorrect squared-distance content")
    raw_gcd = g
    if content == 0:
        g, quotients = (1, 0), [(0, 0)] * len(sites)
    else:
        quotients = []
        for z in sites:
            x, y = product(z, (g[0], -g[1]))
            require(x % content == y % content == 0, "nonintegral Gaussian quotient")
            quotients.append((x // content, y // content))
    unit, quotients = canonical_unit(quotients)
    divisor = product(g, (unit[0], -unit[1]))
    require(
        all(product(divisor, q) == z for q, z in zip(quotients, sites, strict=True)),
        "Gaussian normalization changed the physical sites",
    )
    normalized = sorted({(0, 0), *quotients})
    bad, tests = None, 0
    for i, a in enumerate(normalized):
        for j in range(i + 1, len(normalized)):
            b = normalized[j]
            d = square((a[0] - b[0], a[1] - b[1]))
            tests += 1
            if math.isqrt(d) ** 2 != d:
                bad = [i, j, d]
                break
        if bad is not None:
            break
    same(
        receipt,
        {
            "kind": "zero" if content == 0 else "gaussian",
            "accepted": bad is None,
            "scale": scale,
            "sites": [list(z) for z in sites],
            "content": content,
            "raw_gcd": list(raw_gcd),
            "gcd_trace": trace,
            "unit": list(unit),
            "divisor": list(divisor),
            "quotient_sites": [list(q) for q in quotients],
            "recognition_tests": tests,
            "bad_pair": bad,
        },
        "incorrect recognition receipt",
    )
    return scale, sites, divisions, tests


def check_frame(points: list, frame: dict, enabled: bool = True) -> None:
    points = [tuple(z) for z in points]
    vertices = sorted({(0, 0), *points})
    identity = {
        "multiplier": [1, 0],
        "length_scale": 1,
        "attempts": [],
        "sites": [list(z) for z in points],
    }
    if not enabled or vertices.index((0, 0)) == 0:
        same(frame, {"kind": "identity", **identity}, "incorrect identity frame")
        return
    indices = CHECKER.hull(vertices, list(range(len(vertices))))
    polygon = [vertices[i] for i in indices]
    if len(polygon) < 3 or (0, 0) not in polygon:
        same(frame, {"kind": "nonvertex", **identity}, "incorrect nonvertex frame")
        return
    index = polygon.index((0, 0))
    before, after = polygon[index - 1], polygon[(index + 1) % len(polygon)]
    inward = before[1] - after[1], after[0] - before[0]
    chart = max(UNITS, key=lambda u: product(u, inward))
    vx, vy = product(chart, inward)
    require(vx > 0, "invalid rational-circle chart")
    schedule = (0, 1, 2, 4, 8, 16, 32, 64, 128, 256)
    attempts = frame["attempts"]
    require(1 <= len(attempts) <= len(schedule), "invalid orientation search length")
    for i, attempt in enumerate(attempts):
        bits = schedule[i]
        root = math.isqrt((vx * vx + vy * vy) << (2 * bits))
        t = Q(vy * (1 << bits), vx * (1 << bits) + root)
        local = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        normal = product((chart[0], -chart[1]), local)
        denominator = math.lcm(*(x.denominator for x in normal))
        ax, ay = (int(x * denominator) for x in normal)
        tested, accepted = 0, True
        for x, y in vertices:
            if x or y:
                tested += 1
                if ax * x + ay * y <= 0:
                    accepted = False
                    break
        same(
            attempt,
            {
                "root_bits": bits,
                "sqrt_floor": root,
                "normal": [ax, ay],
                "denominator": denominator,
                "accepted": accepted,
                "points_tested": tested,
            },
            "incorrect rational orientation receipt",
        )
        require(accepted == (i == len(attempts) - 1), "orientation search stopped incorrectly")
    require(ax * ax + ay * ay == denominator * denominator, "inexact similarity scale")
    same(
        frame,
        {
            "kind": "vertex",
            "multiplier": [ax, -ay],
            "length_scale": denominator,
            "attempts": attempts,
            "sites": [list(product((ax, -ay), z)) for z in points],
        },
        "incorrect oriented coordinates",
    )


def inner_instance(instance: dict, sites: list, suffix: str) -> dict:
    return {
        "name": instance.get("name", "unnamed") + suffix,
        "anchor": ["0", "0"],
        "points": [[str(v) for v in row] for row in sites],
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


def frame_resources(frame: dict) -> dict:
    return {
        "frame_coordinate_bits": max(abs(v).bit_length() for row in frame["sites"] for v in row),
        "orientation_root_bits": max((a["root_bits"] for a in frame["attempts"]), default=0),
        "orientation_candidates": len(frame["attempts"]),
        "orientation_point_tests": sum(a["points_tested"] for a in frame["attempts"]),
    }


def bit_resources(sites: list, frame: list, denominator: int, pairs: int, radical: int) -> dict:
    return {
        "input_coordinate_payload_bits": sum(abs(v).bit_length() for row in sites for v in row),
        "frame_coordinate_payload_bits": sum(abs(v).bit_length() for row in frame for v in row),
        "similarity_scale_bits": denominator.bit_length(),
        "content_norm_evaluations": pairs,
        "common_radical_bits": radical.bit_length(),
    }


def verify(case: dict) -> dict:
    instance, epsilon = case["instance"], Q(case["epsilon"])
    require(epsilon >= 0, "negative tolerance")
    protocol = case["protocol"]
    if protocol == "oriented-quota-control-v1":
        require(epsilon > 0, "orientation control requires positive tolerance")
        scale, sites = coordinates(instance)
        require(len({(0, 0), *sites}) <= 64, "orientation control exceeds its site limit")
        unit, rotated = canonical_unit(sites)
        same(case["unit"], list(unit), "incorrect control unit")
        same(case["sites"], [list(z) for z in sites], "incorrect control input")
        same(case["scale"], scale, "incorrect coordinate clearing scale")
        frame, inner = case["frame"], case["inner"]
        check_frame(rotated, frame)
        denominator = scale * frame["length_scale"]
        same(
            inner["instance"],
            inner_instance(instance, frame["sites"], "-orientation-control"),
            "incorrect control placement",
        )
        require(
            Q(inner["epsilon"]) == epsilon * denominator and inner["method"] == "uniform",
            "incorrect control tolerance or policy",
        )
        verify_legacy(inner)
        expected = [
            {
                "up_to": row["up_to"],
                "lower": str(Q(row["lower"]) / denominator),
                "upper": str(Q(row["upper"]) / denominator),
            }
            for row in inner["attempts"][-1]["profiles"]
        ]
        resources = {
            **legacy_resources(inner),
            **frame_resources(frame),
            **bit_resources(sites, frame["sites"], denominator, 0, 0),
            "coordinate_scale_bits": scale.bit_length(),
            "input_coordinate_bits": max(abs(v).bit_length() for row in sites for v in row),
            "gcd_divisions": 0,
            "recognition_pair_tests": 0,
            "output_root_bits": 0,
        }
    else:
        require(protocol == "gaussian-quota-v1", "unknown Gaussian protocol")
        frame_kind, output = case["frame_kind"], case["output"]
        require(
            frame_kind in ("primitive", "oriented") and output in ("interval", "algebraic"),
            "invalid frame or representation",
        )
        receipt = case["recognition"]
        scale, sites, divisions, tests = check_recognition(instance, receipt)
        pairs = len({(0, 0), *sites}) ** 2 if receipt["kind"] != "site-limit" else 0
        common = {
            "coordinate_scale_bits": scale.bit_length(),
            "input_coordinate_bits": max(abs(v).bit_length() for row in sites for v in row),
            "gcd_divisions": divisions,
            "recognition_pair_tests": tests,
        }
        if not receipt["accepted"]:
            require(
                case["route"] == "fallback" and output == "interval" and epsilon > 0,
                "invalid failed-recognition route",
            )
            inner = case["fallback"]
            same(inner["instance"], instance, "fallback changed the placement")
            require(
                inner["method"] == "uniform" and Q(inner["epsilon"]) == epsilon,
                "fallback changed the policy",
            )
            verify_legacy(inner)
            expected = inner["attempts"][-1]["profiles"]
            resources = {
                **legacy_resources(inner),
                **bit_resources(
                    sites,
                    inner["normalization"]["sites"],
                    inner["normalization"]["scale"],
                    pairs,
                    0,
                ),
                **common,
                "frame_coordinate_bits": inner["resources"]["normalized_coordinate_bits"],
                "orientation_root_bits": 0,
                "orientation_candidates": 0,
                "orientation_point_tests": 0,
                "output_root_bits": 0,
            }
        else:
            require(case["route"] == "exact", "certified recognition discarded")
            frame, inner = case["frame"], case["inner"]
            check_frame(receipt["quotient_sites"], frame, frame_kind == "oriented")
            same(
                inner["instance"],
                inner_instance(instance, frame["sites"], "-gaussian-frame"),
                "incorrect Gaussian quota frame",
            )
            vertices = sorted({(0, 0), *(tuple(z) for z in frame["sites"])})
            require(
                Q(inner["epsilon"]) == Q(len(vertices), 2), "incorrect integer oracle tolerance"
            )
            require(
                inner["grid"]["coordinate_bits"] == inner["grid"]["edge_bits"] == 0,
                "nonzero internal precision",
            )
            audit = CHECKER.verify(inner)
            edges = inner["grid"]["edge_units"]
            require(
                all(
                    edges[i][j] ** 2 == square((a[0] - b[0], a[1] - b[1]))
                    for i, a in enumerate(vertices)
                    for j, b in enumerate(vertices)
                ),
                "nonintegral frame edge",
            )
            require(
                all(row["perimeter_units"] % 2 == 0 for row in inner["profiles"]),
                "odd integral polygon perimeter",
            )
            coefficients = [row["perimeter_units"] // 2 for row in inner["profiles"]]
            radical = square(tuple(receipt["divisor"]))
            denominator = scale * frame["length_scale"]
            same(case["radical"], radical, "incorrect common radical")
            same(case["price_denominator"], denominator, "incorrect physical price denominator")
            root, bits = case["root"], 0
            if output == "algebraic":
                require(root is None, "algebraic output has an undeclared interval")
            else:
                base = math.isqrt(radical)
                if base * base == radical:
                    expected_root = {"bits": 0, "lower_units": base, "upper_units": base}
                else:
                    require(epsilon > 0, "irrational numeric exact output")
                    maximum = max(coefficients)
                    while Q(maximum, denominator * (1 << bits)) > epsilon:
                        bits += 1
                        require(bits <= 512, "output precision cap exceeded")
                    lower = math.isqrt(radical << (2 * bits))
                    expected_root = {"bits": bits, "lower_units": lower, "upper_units": lower + 1}
                same(root, expected_root, "incorrect shared scalar interval")
            expected = [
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
                for row, coefficient in zip(inner["profiles"], coefficients, strict=True)
            ]
            resources = {
                "oracle_queries": 1,
                "label_records": audit["label_records"],
                "transition_relaxations": audit["transition_relaxations"],
                "frame_roots": len(inner["roots"]),
                "root_records_all": len(inner["roots"]),
                "internal_edge_bits": 0,
                "edge_matrices": 1,
                "edge_units_bits": max(v.bit_length() for row in edges for v in row),
                **common,
                **frame_resources(frame),
                **bit_resources(sites, frame["sites"], denominator, pairs, radical),
                "output_root_bits": bits,
            }
    same(case["profiles"], expected, "incorrect physical quota prices")
    same(case["resources"], resources, "incorrect frame resource counts")
    numeric = expected[0]["lower"] is not None
    width = max(Q(row["upper"]) - Q(row["lower"]) for row in expected) if numeric else None
    require(width is None or 0 <= width <= epsilon, "uncertified requested tolerance")
    return {
        **resources,
        "quotas_certified": len(instance["points"]) + 1,
        "max_interval_width": str(width) if width is not None else None,
        "exact_selection": protocol == "gaussian-quota-v1" and case["route"] == "exact",
    }


def verify_any(case: dict) -> dict:
    """Report common counters while retaining each protocol's complete checks."""
    if case["protocol"] != "arithmetic-quota-precision-v1":
        return verify(case)
    audit = verify_legacy(case)
    scale, sites = coordinates(case["instance"])
    normalized = case["normalization"]
    return {
        **legacy_resources(case),
        **bit_resources(sites, normalized["sites"], normalized["scale"], 0, 0),
        "coordinate_scale_bits": scale.bit_length(),
        "input_coordinate_bits": max(abs(v).bit_length() for row in sites for v in row),
        "frame_coordinate_bits": audit["normalized_coordinate_bits"],
        "orientation_root_bits": 0,
        "orientation_candidates": 0,
        "orientation_point_tests": 0,
        "gcd_divisions": 0,
        "recognition_pair_tests": 0,
        "output_root_bits": 0,
        "quotas_certified": audit["quotas_certified"],
        "max_interval_width": audit["max_interval_width"],
        "exact_selection": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_any(json.loads(args.certificate.read_text())), sort_keys=True))
