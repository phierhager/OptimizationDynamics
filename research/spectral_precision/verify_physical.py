"""Independent direct-physical control with root-matrix reuse."""

from __future__ import annotations

from fractions import Fraction as Q

from verify_gaussian import check_recognition, same
from verify_precision import require
from verify_projection import check_projection
from verify_runner import expand_paths, verify_paths


def verify(case: dict) -> dict:
    require(
        case["protocol"] == "physical-selection-v1" and case["method"] == "direct-physical",
        "unknown physical control",
    )
    epsilon = Q(case["epsilon"])
    require(epsilon > 0, "nonpositive tolerance")
    receipt = case["recognition"]
    scale, sites, divisions, tests = check_recognition(case["instance"], receipt)
    require(receipt["kind"] != "site-limit", "unsupported finite geometry")
    points = [tuple(z) for z in receipt["quotient_sites"]]
    check_projection(points, case["projection"])
    vx, vy = case["projection"]["direction"]
    vertices = sorted(
        {(0, 0), *points}, key=lambda z: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0])
    )
    m, n = len(vertices), len(points)
    bits = 0
    while Q(m if m > 1 else 0, 2 * scale * (1 << bits)) > epsilon / 2:
        bits += 1
        require(bits <= 16384, "physical precision cap exceeded")
    same(case["edge_fractional_bits"], bits, "incorrect physical edge budget")
    radical = receipt["content"] or 1
    inner = expand_paths(case["paths"], points, [vx, vy], radical)
    require(
        inner["multiplicity"] == 1 and inner["edge_bits"] == bits,
        "incorrect direct recurrence policy",
    )
    audit = verify_paths(inner, points, [vx, vy], radical)
    edges = inner["geometry"]["edge_units"]
    grid_bits = 0
    while m > 1 and Q(1, 1 << grid_bits) > epsilon / 4:
        grid_bits += 1
        require(grid_bits <= 16384, "final output precision cap exceeded")
    same(case["output_grid_bits"], grid_bits, "incorrect final output grid")
    output_grid = 1 << grid_bits
    denominator = 2 * scale * (1 << bits)
    expected = []
    for quota, row in enumerate(inner["profiles"]):
        cost, path = row["best"][0]
        errors = 0
        for u, v in zip(path, path[1:] + path[:1], strict=True) if len(path) > 1 else []:
            square = radical * (
                (vertices[u][0] - vertices[v][0]) ** 2 + (vertices[u][1] - vertices[v][1]) ** 2
            ) << (2 * bits)
            errors += int(edges[u][v] * edges[u][v] != square)
        expected.append(
            {
                "quota": quota,
                "polygon": path,
                "status": "exact-edges" if not errors else "rounded",
                "selection_error_bound": str(Q(errors, denominator)),
                "lower": str(Q((Q(cost, denominator) * output_grid).__floor__(), output_grid)),
                "upper": str(
                    Q(-((-Q(cost + errors, denominator) * output_grid).__floor__()), output_grid)
                ),
            }
        )
        require(
            Q(expected[-1]["upper"]) - Q(expected[-1]["lower"]) <= epsilon,
            "uncertified physical tolerance",
        )
    same(case["profiles"], expected, "incorrect physical intervals")
    resources = {
        "oracle_queries": 1,
        "label_records": audit["label_records"],
        "transition_relaxations": audit["transition_relaxations"],
        "decision_edge_bits": bits,
        "decision_cost_bound_bits": (m * max(max(r) for r in edges)).bit_length(),
        "classification_matrix_roots": 0,
        "recognition_root_tests": tests,
        "scale_root_tests": 0,
        "word_budget_root_tests": 0,
        "nominal_cost_word_bits": 0,
        "decision_matrix_roots": audit["edge_square_root_classes"],
        "decision_root_input_bits": max(
            (radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) << (2 * bits)).bit_length()
            for a in vertices
            for b in vertices
        ),
        "verification_matrix_roots": audit["edge_square_root_classes"],
        "numeric_edge_roots": 0,
        "numeric_edge_pairs": 0,
        "verification_numeric_roots": 0,
        "numeric_root_bits": max(v.bit_length() for r in edges for v in r),
        "numeric_root_input_bits": max(
            (radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) << (2 * bits)).bit_length()
            for a in vertices
            for b in vertices
        ),
        "input_coordinate_bits": max(abs(v).bit_length() for z in sites for v in z),
        "frame_coordinate_bits": max(abs(v).bit_length() for z in points for v in z),
        "projection_key_bits": max(
            abs(v).bit_length() for x, y in vertices for v in (vx * x + vy * y, vx * y - vy * x)
        ),
        "gcd_divisions": divisions,
    }
    same(case["resources"], resources, "incorrect direct resource counters")
    return {
        **resources,
        "quotas_certified": n + 1,
        "exact_selection_quotas": sum(p["status"] != "rounded" for p in expected),
        "max_interval_width": str(max(Q(p["upper"]) - Q(p["lower"]) for p in expected)),
        "output_numerator_bits": max(
            abs(Q(p[k]).numerator).bit_length() for p in expected for k in ("lower", "upper")
        ),
        "output_denominator_bits": max(
            Q(p[k]).denominator.bit_length() for p in expected for k in ("lower", "upper")
        ),
    }
