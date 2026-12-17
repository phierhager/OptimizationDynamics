"""Strong direct control: round physical edges once and reuse them for output."""

from __future__ import annotations

from fractions import Fraction as Q

from gaussian_frames import recognize
from projection_oracle import projection
from runner_paths import pack_paths, solve_paths


def solve(instance: dict, epsilon: Q) -> dict:
    if epsilon <= 0:
        raise ValueError("positive absolute tolerance required")
    receipt = recognize(instance)
    if receipt["kind"] == "site-limit":
        raise ValueError("more than 64 distinct original sites")
    points = [tuple(z) for z in receipt["quotient_sites"]]
    order = projection(points)
    vx, vy = order["direction"]
    vertices = sorted(
        {(0, 0), *points}, key=lambda z: (vx * z[0] + vy * z[1], vx * z[1] - vy * z[0])
    )
    locations = [vertices.index(z) for z in points]
    m, scale, radical = len(vertices), receipt["scale"], receipt["content"] or 1
    bits = 0
    while Q(m if m > 1 else 0, 2 * scale * (1 << bits)) > epsilon / 2:
        bits += 1
        if bits > 16384:
            raise ValueError("physical edge precision exceeds 16384 fractional bits")
    inner = solve_paths(vertices, locations, vertices.index((0, 0)), bits, 1, radical)
    edges = inner["geometry"]["edge_units"]
    grid_bits = 0
    while m > 1 and Q(1, 1 << grid_bits) > epsilon / 4:
        grid_bits += 1
        if grid_bits > 16384:
            raise ValueError("final output precision exceeds 16384 bits")
    output_grid = 1 << grid_bits
    denominator = 2 * scale * (1 << bits)
    exceptions = {}
    profiles = []
    for row in inner["profiles"]:
        cost, path = row["best"][0]
        pairs = list(zip(path, path[1:] + path[:1], strict=True)) if len(path) > 1 else []
        for u, v in pairs:
            if (u, v) not in exceptions:
                square = radical * (
                    (vertices[u][0] - vertices[v][0]) ** 2 + (vertices[u][1] - vertices[v][1]) ** 2
                ) << (2 * bits)
                exceptions[u, v] = int(edges[u][v] * edges[u][v] != square)
        errors = sum(exceptions[e] for e in pairs)
        profiles.append(
            {
                "quota": row["quota"],
                "polygon": path,
                "status": "exact-edges" if errors == 0 else "rounded",
                "selection_error_bound": str(Q(errors, denominator)),
                "lower": str(Q((Q(cost, denominator) * output_grid).__floor__(), output_grid)),
                "upper": str(
                    Q(-((-Q(cost + errors, denominator) * output_grid).__floor__()), output_grid)
                ),
            }
        )
    return {
        "protocol": "physical-selection-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "method": "direct-physical",
        "recognition": receipt,
        "projection": order,
        "edge_fractional_bits": bits,
        "output_grid_bits": grid_bits,
        "paths": pack_paths(inner),
        "profiles": profiles,
        "resources": {
            "oracle_queries": 1,
            "label_records": inner["resources"]["label_records"],
            "transition_relaxations": inner["resources"]["transition_relaxations"],
            "decision_edge_bits": bits,
            "decision_cost_bound_bits": (m * max(max(r) for r in edges)).bit_length(),
            "classification_matrix_roots": 0,
            "recognition_root_tests": receipt["recognition_tests"],
            "scale_root_tests": 0,
            "word_budget_root_tests": 0,
            "nominal_cost_word_bits": 0,
            "decision_matrix_roots": inner["resources"]["edge_square_root_classes"],
            "decision_root_input_bits": max(
                (radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) << (2 * bits)).bit_length()
                for a in vertices
                for b in vertices
            ),
            "verification_matrix_roots": inner["resources"]["edge_square_root_classes"],
            "numeric_edge_roots": 0,
            "numeric_edge_pairs": 0,
            "verification_numeric_roots": 0,
            "numeric_root_bits": max(v.bit_length() for r in edges for v in r),
            "numeric_root_input_bits": max(
                (radical * ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) << (2 * bits)).bit_length()
                for a in vertices
                for b in vertices
            ),
            "input_coordinate_bits": max(abs(v).bit_length() for z in receipt["sites"] for v in z),
            "frame_coordinate_bits": max(abs(v).bit_length() for z in points for v in z),
            "projection_key_bits": max(
                abs(v).bit_length() for x, y in vertices for v in (vx * x + vy * y, vx * y - vy * x)
            ),
            "gcd_divisions": sum(len(r["quotients"]) for r in receipt["gcd_trace"]),
        },
    }
