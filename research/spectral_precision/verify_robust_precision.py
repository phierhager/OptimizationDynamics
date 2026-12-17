"""Independent admission of robust onefold covers and numerical outputs.

No producer modules are imported. Both success and refinement/fallback
histories are checked using attainment and true-cost cover certificates.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from verify_gaussian import check_recognition, same
from verify_precision import require
from verify_projection import check_projection
from verify_robust_paths import verify_paths
from verify_runner import expand_paths
from verify_runner import verify_paths as verify_coarse_paths
from verify_selection_precision import verify_any as verify_previous


def verify(case: dict) -> dict:
    require(
        case["protocol"] in ("robust-selection-v1", "robust-selection-v2", "robust-selection-v3"),
        "unknown selection precision protocol",
    )
    versioned_roots = case["protocol"] == "robust-selection-v3"
    use_squared = case["protocol"] != "robust-selection-v1"
    epsilon, method = Q(case["epsilon"]), case["method"]
    root_method = None
    if versioned_roots:
        require(isinstance(method, str) and method.count(":") == 1, "invalid versioned root policy")
        root_method, method = method.split(":")
    allowed = (
        ("squared-zero", "squared-eight", "squared-word", "squared-uniform")
        if use_squared
        else ("robust-zero", "robust-eight", "robust-word", "halfopen-word")
    )
    require(
        epsilon > 0 and method in allowed,
        "invalid policy contract",
    )
    family = method.replace("squared-", "robust-", 1) if use_squared else method
    receipt = case["recognition"]
    scale, sites, divisions, recognition_tests = check_recognition(case["instance"], receipt)
    require(receipt["kind"] != "site-limit", "unsupported exact geometry size")
    points = [tuple(z) for z in receipt["quotient_sites"]]
    check_projection(points, case["projection"])
    direction = case["projection"]["direction"]
    vx, vy = direction
    vertices = sorted(
        {(0, 0), *points}, key=lambda p: (vx * p[0] + vy * p[1], vx * p[1] - vy * p[0])
    )
    m, n = len(vertices), len(points)
    norms = [[(x[0] - y[0]) ** 2 + (x[1] - y[1]) ** 2 for y in vertices] for x in vertices]
    radical = receipt["content"] or 1
    book = None
    if versioned_roots:
        from verify_root_evaluation import CheckRootBook  # noqa: PLC0415

        book = CheckRootBook(
            vertices,
            receipt["divisor"] if receipt["content"] else [1, 0],
            radical,
            root_method,
            case["root_receipts"],
        )
    small_roots = {
        v: math.isqrt(v) if book is None else book.value(v, 0)[0]
        for v in sorted({v for row in norms for v in row})
        if v
    }
    small_roots[0] = 0
    exceptions = [
        [int(small_roots[v] ** 2 != v) if book is None else int(book.nonexact(v, 0)) for v in row]
        for row in norms
    ]
    exact = all(not value for row in exceptions for value in row)
    if book is None:
        ceiling = math.isqrt(radical)
        if ceiling * ceiling < radical:
            ceiling += 1
    else:
        floor, error = book.value(1, 0, radical)
        ceiling = floor + int(error)
    limit = 0
    if not exact:
        while Q(m * ceiling, scale * (1 << (limit + 1))) > epsilon / 4:
            limit += 1
            require(limit <= 16384, "decision precision cap exceeded")
    same(case["absolute_decision_bits"], limit, "incorrect absolute decision budget")
    halfopen = method == "halfopen-word"
    multiplicity = 1 if exact or not halfopen else 2
    start = (
        max(0, 60 - (m * (1 + small_roots[max(max(row) for row in norms)])).bit_length())
        if family in ("robust-word", "halfopen-word")
        else 0
        if family == "robust-zero"
        else 8
    )
    adaptive = family != "robust-uniform"
    expected_bits = min(start, limit) if adaptive else limit
    attempts = case["attempts"]
    require(bool(attempts), "missing decision attempts")
    audits, reports, checked_paths, screens = [], [], [], []
    for index, attempt in enumerate(attempts):
        inner = expand_paths(
            attempt["paths"], points, direction, edge_root=None if book is None else book.value
        )
        checked_paths.append(inner)
        require(
            inner["multiplicity"] == multiplicity and inner["edge_bits"] == expected_bits,
            "decision schedule or multiplicity changed",
        )
        if halfopen:
            checked = {"paths": verify_coarse_paths(inner, points, direction), "screen": None}
        else:
            checked = verify_paths(
                inner,
                points,
                direction,
                squared=use_squared,
                edge_root=None if book is None else book.value,
            )
        audits.append(checked["paths"])
        analysis = checked["screen"]
        screens.append(analysis)
        same(attempt["screen"], analysis, "incorrect robust cover report")
        statuses, error_counts = [], []
        for row in inner["profiles"]:
            best, path = row["best"][0]
            errors = (
                sum(exceptions[u][v] for u, v in zip(path, path[1:] + path[:1], strict=True))
                if len(path) > 1
                else 0
            )
            error_counts.append(errors)
            if errors == 0:
                statuses.append("exact-edges")
            elif halfopen and (len(row["best"]) == 1 or best + errors <= row["best"][1][0]):
                statuses.append("gap")
            elif not halfopen and analysis["quota_covered"][row["quota"]]:
                statuses.append("covered")
            else:
                statuses.append("rounded")
        same(attempt["statuses"], statuses, "uncertified exact selection")
        reports.append((statuses, error_counts))
        done = not adaptive or "rounded" not in statuses or expected_bits == limit
        require(done == (index == len(attempts) - 1), "incorrect refinement stopping rule")
        expected_bits = min(limit, max(expected_bits + 1, 2 * expected_bits))
    output_bits = 0
    while Q(m if m > 1 else 0, 2 * scale * (1 << output_bits)) > epsilon / 4:
        output_bits += 1
        require(output_bits <= 16384, "output precision cap exceeded")
    same(case["output_fractional_bits"], output_bits, "incorrect output budget")
    final = checked_paths[-1]
    statuses, error_counts = reports[-1]
    bits = final["edge_bits"]
    pairs = sorted(
        {
            tuple(sorted((u, v)))
            for row in final["profiles"]
            for path in [row["best"][0][1]]
            if len(path) > 1
            for u, v in zip(path, path[1:] + path[:1], strict=True)
        }
    )
    same(case["numeric_edges"], [list(pair) for pair in pairs], "incorrect evaluated edge set")
    roots, numeric_cache = {}, {}
    reused_numeric_roots = 0
    for u, v in pairs:
        squared = norms[u][v]
        if squared not in numeric_cache:
            if book is not None:
                reused_numeric_roots += int(book.known(squared, output_bits, radical))
                floor, error = book.value(squared, output_bits, radical)
                numeric_cache[squared] = floor, floor + int(error)
            elif use_squared and radical == 1 and bits == output_bits:
                floor = final["geometry"]["edge_units"][u][v]
                reused_numeric_roots += 1
            else:
                physical = radical * squared << (2 * output_bits)
                floor = math.isqrt(physical)
            if book is None:
                physical = radical * squared << (2 * output_bits)
                require(
                    floor * floor <= physical < (floor + 1) ** 2,
                    "invalid reconstructed numeric root",
                )
                numeric_cache[squared] = floor, floor + int(floor * floor != physical)
        roots[u, v] = numeric_cache[squared]
    grid_bits = 0
    while m > 1 and Q(1, 1 << grid_bits) > epsilon / 4:
        grid_bits += 1
        require(grid_bits <= 16384, "final output precision cap exceeded")
    same(case["output_grid_bits"], grid_bits, "incorrect final output grid")
    output_grid = 1 << grid_bits
    denominator = 2 * scale * (1 << output_bits)
    expected = []
    for quota, (row, status, errors) in enumerate(
        zip(final["profiles"], statuses, error_counts, strict=True)
    ):
        path = row["best"][0][1]
        cycle = list(zip(path, path[1:] + path[:1], strict=True)) if len(path) > 1 else []
        lo = Q(sum(roots[tuple(sorted(e))][0] for e in cycle), denominator)
        hi = Q(sum(roots[tuple(sorted(e))][1] for e in cycle), denominator)
        slack = Q(errors * ceiling, 2 * scale * (1 << bits)) if status == "rounded" else Q()
        expected.append(
            {
                "quota": quota,
                "polygon": path,
                "status": status,
                "selection_error_bound": str(slack),
                "lower": str(Q((max(Q(), lo - slack) * output_grid).__floor__(), output_grid)),
                "upper": str(Q(-((-hi * output_grid).__floor__()), output_grid)),
            }
        )
        require(
            0 <= Q(expected[-1]["upper"]) - Q(expected[-1]["lower"]) <= epsilon,
            "absolute price interval is not certified",
        )
    same(case["profiles"], expected, "incorrect numerical price or selection interval")
    resources = {
        "oracle_queries": len(attempts),
        "class_records": sum(a["class_records"] for a in [a for a in screens if a is not None]),
        "class_pair_tests": sum(
            a["class_pair_tests"] for a in [a for a in screens if a is not None]
        ),
        "producer_class_root_tests": sum(
            a["class_pair_tests"] for a in [a for a in screens if a is not None]
        ),
        "verification_class_root_tests": 2
        * sum(a["class_pair_tests"] for a in [a for a in screens if a is not None]),
        "verification_class_gcd_calls": sum(
            a["class_pair_tests"] for a in [a for a in screens if a is not None]
        ),
        "class_root_input_bits_bound": max(
            (a["class_product_bits_bound"] for a in [a for a in screens if a is not None]),
            default=0,
        ),
        "class_sum_bits_bound": max(
            (a["class_sum_bits_bound"] for a in [a for a in screens if a is not None]), default=0
        ),
        "verification_class_root_input_bits_bound": (max(max(row) for row in norms)).bit_length()
        if any(a["class_pair_tests"] for a in [a for a in screens if a is not None])
        else 0,
        "screening_geometry_replays": 0 if halfopen else len(attempts),
        "verification_geometry_replays": len(attempts),
        "screen_comparisons": sum(
            sum(a[p].values()) for a in screens if a is not None for p in ("local", "terminal")
        ),
        "screen_signature_records": sum(a["signature_records"] for a in screens if a is not None),
        "screen_signature_entries": sum(a["signature_entries"] for a in screens if a is not None),
        "screen_sum_bound_bits": 0
        if halfopen
        else max(
            (2 * m * (1 + max(max(r) for r in inner["geometry"]["edge_units"]))).bit_length()
            for inner in checked_paths
        ),
        "label_records": sum(a["label_records"] for a in audits),
        "transition_relaxations": sum(a["transition_relaxations"] for a in audits),
        "decision_edge_bits": bits,
        "decision_cost_bound_bits": max(
            (m * max(max(r) for r in inner["geometry"]["edge_units"])).bit_length()
            for inner in checked_paths
        ),
        "classification_matrix_roots": len(small_roots) - 1,
        "recognition_root_tests": recognition_tests,
        "scale_root_tests": 1,
        "word_budget_root_tests": 0,
        "nominal_cost_word_bits": 60 if family in ("robust-word", "halfopen-word") else 0,
        "decision_matrix_roots": sum(a["edge_square_root_classes"] for a in audits),
        "decision_root_input_bits": max(
            (max(max(row) for row in norms) << (2 * inner["edge_bits"])).bit_length()
            if book is None
            else max(max(row) for row in norms).bit_length() + 2 * inner["edge_bits"]
            for inner in checked_paths
        ),
        "verification_matrix_roots": sum(a["edge_square_root_classes"] for a in audits),
        "numeric_edge_roots": len({norms[u][v] for u, v in roots}) - reused_numeric_roots,
        "numeric_edge_pairs": len(roots),
        "verification_numeric_roots": len(numeric_cache) - reused_numeric_roots,
        "numeric_root_bits": max((hi.bit_length() for _, hi in roots.values()), default=0),
        "numeric_root_input_bits": max(
            ((radical * norms[u][v]) << (2 * output_bits)).bit_length()
            if book is None
            else (radical * norms[u][v]).bit_length() + 2 * output_bits
            for u, v in roots
        )
        if roots
        else 0,
        "input_coordinate_bits": max(abs(v).bit_length() for z in sites for v in z),
        "frame_coordinate_bits": max(abs(v).bit_length() for z in points for v in z),
        "projection_key_bits": max(
            abs(v).bit_length() for x, y in vertices for v in (vx * x + vy * y, vx * y - vy * x)
        ),
        "gcd_divisions": divisions,
        **(
            {
                "reused_numeric_edge_roots": reused_numeric_roots,
                "squared_comparisons": sum(a["squared_comparisons"] for a in screens),
                "producer_squared_products": sum(2 * a["squared_comparisons"] for a in screens),
                "verification_squared_products": sum(2 * a["squared_comparisons"] for a in screens),
                "squared_product_bits": max(a["squared_product_bits"] for a in screens),
                "squared_product_bits_bound": (m * m * max(max(row) for row in norms)).bit_length()
                if any(a["squared_comparisons"] for a in screens)
                else 0,
            }
            if use_squared
            else {}
        ),
    }
    root_audit = {}
    if book is not None:
        model_fields = {
            "classified_norms": "classification_matrix_roots",
            "scale_values": "scale_root_tests",
            "decision_values": "decision_matrix_roots",
            "verification_decision_values": "verification_matrix_roots",
            "additional_numeric_values": "numeric_edge_roots",
            "verification_numeric_values": "verification_numeric_roots",
            "hypothetical_decision_argument_bits": "decision_root_input_bits",
            "hypothetical_numeric_argument_bits": "numeric_root_input_bits",
        }
        resources["root_value_model"] = {
            name: resources.pop(old) for name, old in model_fields.items()
        }
        resources["root_provider"] = book.resources()
        root_audit = {"root_verification": book.finish()}
    same(case["resources"], resources, "incorrect separated resource accounting")
    return {
        **resources,
        **root_audit,
        "quotas_certified": n + 1,
        "exact_selection_quotas": sum(s != "rounded" for s in statuses),
        "max_interval_width": str(max(Q(p["upper"]) - Q(p["lower"]) for p in expected)),
        "output_numerator_bits": max(
            abs(Q(p[k]).numerator).bit_length() for p in expected for k in ("lower", "upper")
        ),
        "output_denominator_bits": max(
            Q(p[k]).denominator.bit_length() for p in expected for k in ("lower", "upper")
        ),
    }


def verify_any(case: dict) -> dict:
    if case["protocol"] not in (
        "robust-selection-v1",
        "robust-selection-v2",
        "robust-selection-v3",
    ):
        return verify_previous(case)
    report = verify(case)
    inner = case["attempts"][-1]["paths"]
    grid = inner["geometry"]
    labels = {grid["anchor_index"]: -1}
    for index, vertex in enumerate(grid["locations"]):
        labels.setdefault(vertex, index)
    selection = [[row["quota"], [labels[v] for v in row["polygon"]]] for row in case["profiles"]]
    decisions = case["attempts"]

    def digest(value: object) -> str:
        return hashlib.sha256(
            json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()

    return {**report, "selection_sha256": digest(selection), "decision_sha256": digest(decisions)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_any(json.loads(args.certificate.read_text())), sort_keys=True))
