"""Certify onefold true-cost pruning before numerical output evaluation.

Failed interval/cancellation comparisons trigger refinement and retain the
same absolute-accuracy fallback as the compact uniform reference.
"""

from __future__ import annotations

import math
from fractions import Fraction as Q

from gaussian_frames import recognize
from projection_oracle import projection
from robust_paths import screen
from runner_paths import pack_paths, solve_paths

POLICIES = ("robust-zero", "robust-eight", "robust-word", "halfopen-word")
SQUARED_POLICIES = ("squared-zero", "squared-eight", "squared-word", "squared-uniform")


def edge_pairs(path: list) -> list:
    return list(zip(path, path[1:] + path[:1], strict=True)) if len(path) > 1 else []


def solve(
    instance: dict, epsilon: Q, method: str = "robust-word", *, root_method: str | None = None
) -> dict:
    if epsilon <= 0 or method not in (*POLICIES, *SQUARED_POLICIES):
        raise ValueError("positive absolute tolerance and a supported decision policy required")
    squared = method in SQUARED_POLICIES
    if root_method is not None and not squared:
        raise ValueError("versioned root providers require onefold squared-cover decisions")
    family = method.replace("squared-", "robust-", 1) if squared else method
    receipt = recognize(instance)
    if receipt["kind"] == "site-limit":
        raise ValueError("more than 64 distinct original sites")
    scale, radical = receipt["scale"], receipt["content"] or 1
    points = [tuple(z) for z in receipt["quotient_sites"]]
    order = projection(points)
    vx, vy = order["direction"]
    vertices = sorted(
        {(0, 0), *points}, key=lambda z: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0])
    )
    locations = [vertices.index(z) for z in points]
    m = len(vertices)
    squares = [[(a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 for b in vertices] for a in vertices]
    book = None
    if root_method is not None:
        from root_evaluation import RootBook  # noqa: PLC0415

        book = RootBook(
            vertices, receipt["divisor"] if receipt["content"] else [1, 0], radical, root_method
        )
    small_roots = {
        q: math.isqrt(q) if book is None else book.value(q, 0)[0]
        for q in sorted({q for row in squares for q in row})
        if q
    }
    small_roots[0] = 0
    irrational = [
        [int(small_roots[q] ** 2 != q) if book is None else int(book.nonexact(q, 0)) for q in row]
        for row in squares
    ]
    all_exact = not any(any(row) for row in irrational)
    if book is None:
        root_ceiling = math.isqrt(radical)
        root_ceiling += int(root_ceiling * root_ceiling != radical)
    else:
        floor, error = book.value(1, 0, radical)
        root_ceiling = floor + int(error)
    absolute_bits = 0
    if not all_exact:
        while Q(m * root_ceiling, 2 * scale * (1 << absolute_bits)) > epsilon / 4:
            absolute_bits += 1
            if absolute_bits > 16384:
                raise ValueError("decision precision exceeds 16384 bits")
    halfopen = method == "halfopen-word"
    k = 1 if all_exact or not halfopen else 2
    initial_bits = (
        max(0, 60 - (m * (1 + small_roots[max(max(row) for row in squares)])).bit_length())
        if family in ("robust-word", "halfopen-word")
        else 0
        if family == "robust-zero"
        else 8
    )
    adaptive = family != "robust-uniform"
    bits = min(initial_bits, absolute_bits) if adaptive else absolute_bits
    attempts = []
    while True:
        inner = solve_paths(
            vertices,
            locations,
            vertices.index((0, 0)),
            bits,
            k,
            edge_root=None if book is None else book.value,
        )
        analysis = (
            None
            if halfopen
            else screen(inner, squared=squared, edge_exact=None if book is None else book.nonexact)
        )
        statuses = []
        for row in inner["profiles"]:
            cost, path = row["best"][0]
            errors = sum(irrational[u][v] for u, v in edge_pairs(path))
            proved = (
                (len(row["best"]) == 1 or cost + errors <= row["best"][1][0])
                if halfopen
                else analysis["quota_covered"][row["quota"]]
            )
            statuses.append(
                "exact-edges"
                if not errors
                else ("gap" if halfopen else "covered")
                if proved
                else "rounded"
            )
        attempts.append({"paths": inner, "statuses": statuses, "screen": analysis})
        if not adaptive or "rounded" not in statuses or bits == absolute_bits:
            break
        bits = min(absolute_bits, max(bits + 1, 2 * bits))
    output_bits = 0
    while Q(m if m > 1 else 0, 2 * scale * (1 << output_bits)) > epsilon / 4:
        output_bits += 1
        if output_bits > 16384:
            raise ValueError("numerical output precision exceeds 16384 fractional bits")
    selected_edges = sorted(
        {
            tuple(sorted((u, v)))
            for row in inner["profiles"]
            for u, v in edge_pairs(row["best"][0][1])
        }
    )
    roots, numeric_cache = {}, {}
    reused_numeric_roots = 0
    for u, v in selected_edges:
        q = squares[u][v]
        if book is not None:
            if q not in numeric_cache:
                reused_numeric_roots += int(book.known(q, output_bits, radical))
                lower, error = book.value(q, output_bits, radical)
                numeric_cache[q] = lower, lower + int(error)
        else:
            square = radical * squares[u][v] << (2 * output_bits)
        if book is None and q not in numeric_cache:
            if squared and radical == 1 and bits == output_bits:
                lower = inner["geometry"]["edge_units"][u][v]
                reused_numeric_roots += 1
            else:
                lower = math.isqrt(square)
            numeric_cache[q] = lower, lower + int(lower * lower != square)
        roots[u, v] = numeric_cache[q]
    grid_bits = 0
    while m > 1 and Q(1, 1 << grid_bits) > epsilon / 4:
        grid_bits += 1
        if grid_bits > 16384:
            raise ValueError("final output precision exceeds 16384 bits")
    output_grid = 1 << grid_bits
    denominator = 2 * scale * (1 << output_bits)
    profiles = []
    for row, status in zip(inner["profiles"], statuses, strict=True):
        _, path = row["best"][0]
        pairs = edge_pairs(path)
        lo = Q(sum(roots[tuple(sorted((u, v)))][0] for u, v in pairs), denominator)
        hi = Q(sum(roots[tuple(sorted((u, v)))][1] for u, v in pairs), denominator)
        errors = sum(irrational[u][v] for u, v in pairs)
        slack = Q(errors * root_ceiling, 2 * scale * (1 << bits)) if status == "rounded" else Q()
        profiles.append(
            {
                "quota": row["quota"],
                "polygon": path,
                "status": status,
                "selection_error_bound": str(slack),
                "lower": str(Q((max(Q(), lo - slack) * output_grid).__floor__(), output_grid)),
                "upper": str(Q(-((-hi * output_grid).__floor__()), output_grid)),
            }
        )
    result = {
        "protocol": "robust-selection-v3"
        if book is not None
        else "robust-selection-v2"
        if squared
        else "robust-selection-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "method": method if book is None else root_method + ":" + method,
        "recognition": receipt,
        "projection": order,
        "absolute_decision_bits": absolute_bits,
        "output_fractional_bits": output_bits,
        "output_grid_bits": grid_bits,
        "attempts": [{**a, "paths": pack_paths(a["paths"])} for a in attempts],
        "numeric_edges": [[u, v] for u, v in roots],
        "profiles": profiles,
        "resources": {
            "oracle_queries": len(attempts),
            "class_records": sum(
                a["class_records"]
                for a in [a["screen"] for a in attempts if a["screen"] is not None]
            ),
            "class_pair_tests": sum(
                a["class_pair_tests"]
                for a in [a["screen"] for a in attempts if a["screen"] is not None]
            ),
            "producer_class_root_tests": sum(
                a["class_pair_tests"]
                for a in [a["screen"] for a in attempts if a["screen"] is not None]
            ),
            "verification_class_root_tests": 2
            * sum(
                a["class_pair_tests"]
                for a in [a["screen"] for a in attempts if a["screen"] is not None]
            ),
            "verification_class_gcd_calls": sum(
                a["class_pair_tests"]
                for a in [a["screen"] for a in attempts if a["screen"] is not None]
            ),
            "class_root_input_bits_bound": max(
                (
                    a["class_product_bits_bound"]
                    for a in [a["screen"] for a in attempts if a["screen"] is not None]
                ),
                default=0,
            ),
            "class_sum_bits_bound": max(
                (
                    a["class_sum_bits_bound"]
                    for a in [a["screen"] for a in attempts if a["screen"] is not None]
                ),
                default=0,
            ),
            "verification_class_root_input_bits_bound": (
                max(max(row) for row in squares)
            ).bit_length()
            if any(
                a["class_pair_tests"]
                for a in [a["screen"] for a in attempts if a["screen"] is not None]
            )
            else 0,
            "screening_geometry_replays": 0 if halfopen else len(attempts),
            "verification_geometry_replays": len(attempts),
            "screen_comparisons": sum(
                sum(a["screen"][p].values())
                for a in attempts
                if a["screen"] is not None
                for p in ("local", "terminal")
            ),
            "screen_signature_records": sum(
                a["screen"]["signature_records"] for a in attempts if a["screen"] is not None
            ),
            "screen_signature_entries": sum(
                a["screen"]["signature_entries"] for a in attempts if a["screen"] is not None
            ),
            "screen_sum_bound_bits": 0
            if halfopen
            else max(
                (
                    2 * m * (1 + max(max(row) for row in a["paths"]["geometry"]["edge_units"]))
                ).bit_length()
                for a in attempts
            ),
            "label_records": sum(a["paths"]["resources"]["label_records"] for a in attempts),
            "transition_relaxations": sum(
                a["paths"]["resources"]["transition_relaxations"] for a in attempts
            ),
            "decision_edge_bits": bits,
            "decision_cost_bound_bits": max(
                (m * max(max(row) for row in a["paths"]["geometry"]["edge_units"])).bit_length()
                for a in attempts
            ),
            "classification_matrix_roots": len(small_roots) - 1,
            "recognition_root_tests": receipt["recognition_tests"],
            "scale_root_tests": 1,
            "word_budget_root_tests": 0,
            "nominal_cost_word_bits": 60 if family in ("robust-word", "halfopen-word") else 0,
            "decision_matrix_roots": sum(
                a["paths"]["resources"]["edge_square_root_classes"] for a in attempts
            ),
            "decision_root_input_bits": max(
                (max(max(row) for row in squares) << (2 * a["paths"]["edge_bits"])).bit_length()
                if book is None
                else max(max(row) for row in squares).bit_length() + 2 * a["paths"]["edge_bits"]
                for a in attempts
            ),
            "verification_matrix_roots": sum(
                a["paths"]["resources"]["edge_square_root_classes"] for a in attempts
            ),
            "numeric_edge_roots": len(numeric_cache) - reused_numeric_roots,
            "numeric_edge_pairs": len(roots),
            "verification_numeric_roots": len(numeric_cache) - reused_numeric_roots,
            "numeric_root_bits": max((hi.bit_length() for _, hi in roots.values()), default=0),
            "numeric_root_input_bits": max(
                ((radical * squares[u][v]) << (2 * output_bits)).bit_length()
                if book is None
                else (radical * squares[u][v]).bit_length() + 2 * output_bits
                for u, v in roots
            )
            if roots
            else 0,
            "input_coordinate_bits": max(abs(v).bit_length() for z in receipt["sites"] for v in z),
            "frame_coordinate_bits": max(abs(v).bit_length() for z in points for v in z),
            "projection_key_bits": max(
                abs(t).bit_length() for x, y in vertices for t in (vx * x + vy * y, vx * y - vy * x)
            ),
            "gcd_divisions": sum(len(r["quotients"]) for r in receipt["gcd_trace"]),
            **(
                {
                    "reused_numeric_edge_roots": reused_numeric_roots,
                    "squared_comparisons": sum(
                        a["screen"]["squared_comparisons"] for a in attempts
                    ),
                    "producer_squared_products": 2
                    * sum(a["screen"]["squared_comparisons"] for a in attempts),
                    "verification_squared_products": 2
                    * sum(a["screen"]["squared_comparisons"] for a in attempts),
                    "squared_product_bits": max(
                        a["screen"]["squared_product_bits"] for a in attempts
                    ),
                    "squared_product_bits_bound": (
                        m * m * max(max(row) for row in squares)
                    ).bit_length()
                    if any(a["screen"]["squared_comparisons"] for a in attempts)
                    else 0,
                }
                if squared
                else {}
            ),
        },
    }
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
        result["resources"]["root_value_model"] = {
            name: result["resources"].pop(old) for name, old in model_fields.items()
        }
        result["resources"]["root_provider"] = book.resources()
        result["root_receipts"] = book.receipts()
    return result
