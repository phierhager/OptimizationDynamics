"""Arithmetic-aware precision planning composed with the frozen quota solver."""

from __future__ import annotations

import importlib.util
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

FROZEN = Path(__file__).resolve().parent.parent / "spectral_frontier"


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load the quota engine at {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


COUNT_GRID = load_module("_od_arithmetic_grid", FROZEN / "grid.py")
# The existing engine uses an absolute grid import. Bind it only during loading
# and restore a caller's module, so other research kernels keep their namespace.
PREVIOUS_GRID = sys.modules.get("grid")
try:
    sys.modules["grid"] = COUNT_GRID
    COUNT_ENGINE = load_module("_od_arithmetic_count", FROZEN / "frontier.py")
finally:
    if PREVIOUS_GRID is None:
        sys.modules.pop("grid", None)
    else:
        sys.modules["grid"] = PREVIOUS_GRID
count_solve, rounded = COUNT_ENGINE.solve, COUNT_GRID.rounded


def normalize(instance: dict, epsilon: Q) -> dict:
    if epsilon < 0 or not 1 <= len(instance["points"]) <= 4096:
        raise ValueError("nonnegative tolerance and one to 4096 receivers required")
    anchor = tuple(Q(x) for x in instance["anchor"])
    points = [tuple(Q(x) for x in row) for row in instance["points"]]
    if len(anchor) != 2 or any(len(point) != 2 for point in points):
        raise ValueError("rational planar placements required")
    offsets = [tuple(point[j] - anchor[j] for j in (0, 1)) for point in points]
    unique = sorted({(Q(), Q()), *offsets})
    if len(unique) <= 64:
        scale = math.lcm(*(v.denominator for point in unique for v in point))
        vertices = [tuple(int(scale * v) for v in point) for point in unique]
        exact = all(
            math.isqrt(sum((a[j] - b[j]) ** 2 for j in (0, 1))) ** 2
            == sum((a[j] - b[j]) ** 2 for j in (0, 1))
            for a in vertices
            for b in vertices
        )
        if exact or epsilon == 0:
            return {
                "kind": "exact-distance" if exact else "exact-coordinates",
                "scale": scale,
                "error_bound": "0",
                "sites": [[int(scale * v) for v in point] for point in offsets],
            }
    if epsilon == 0:
        raise ValueError("exact mode requires at most 64 distinct original sites")
    for bits in range(33):
        data = rounded(instance, bits)
        if 4 * data["delta"] <= epsilon:
            if len(data["vertices"]) > 64:
                raise ValueError("more than 64 occupied/anchor cells in the selected grid")
            return {
                "kind": "dyadic",
                "coordinate_bits": bits,
                "scale": 1 << bits,
                "error_bound": str(data["delta"]),
                "sites": [list(data["vertices"][i]) for i in data["locations"]],
            }
    raise ValueError("coordinate precision exceeds 32 bits")


def candidate(instance: dict, data: dict, p: int, irrational: list, m: int) -> dict:
    if p > 128:
        raise ValueError("extra edge precision exceeds the frozen core's 128-bit cap")
    integer_instance = {
        "name": instance.get("name", "unnamed") + "-integer-grid",
        "anchor": ["0", "0"],
        "points": [[str(v) for v in point] for point in data["sites"]],
    }
    inner = count_solve(integer_instance, Q(m, 2 * (1 << p)), "pareto")
    if inner["grid"]["edge_bits"] != p or inner["grid"]["coordinate_bits"] != 0:
        raise ArithmeticError("frozen core precision normalization changed")
    profiles = []
    delta, denominator = Q(data["error_bound"]), 2 * data["scale"] * (1 << p)
    for row in inner["profiles"]:
        polygon = row["polygon"]
        error_edges = (
            sum(irrational[u][v] for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True))
            if len(polygon) > 1
            else 0
        )
        value = Q(row["perimeter_units"], denominator)
        profiles.append(
            {
                "up_to": row["up_to"],
                "irrational_edges": error_edges,
                "lower": str(max(Q(), value - delta)),
                "upper": str(value + Q(error_edges, denominator) + delta),
            }
        )
    return {"extra_edge_bits": p, "inner": inner, "profiles": profiles}


def solve(instance: dict, epsilon: Q, method: str = "witness") -> dict:
    if method not in ("uniform", "witness"):
        raise ValueError("unknown precision policy")
    data = normalize(instance, epsilon)
    vertices = sorted({(0, 0), *(tuple(row) for row in data["sites"])})
    m = len(vertices)
    squares = [[sum((a[j] - b[j]) ** 2 for j in (0, 1)) for b in vertices] for a in vertices]
    irrational = [[int(math.isqrt(value) ** 2 != value) for value in row] for row in squares]
    bound = m if m > 1 else 0
    remaining = epsilon - 2 * Q(data["error_bound"])
    p, attempts = 0, []
    if method != "witness":
        if remaining <= 0 and bound:
            raise ValueError("positive residual tolerance is needed by this precision policy")
        while Q(bound, 2 * data["scale"] * (1 << p)) > remaining:
            p += 1
            if p > 128:
                raise ValueError("extra edge precision exceeds the 128-bit cap")
    while True:
        result = candidate(instance, data, p, irrational, m)
        attempts.append(result)
        if all(Q(row["upper"]) - Q(row["lower"]) <= epsilon for row in result["profiles"]):
            break
        if method != "witness":
            raise ArithmeticError("global precision planner failed its interval contract")
        if remaining <= 0:
            raise ValueError(
                "initial witnesses do not certify exact values; positive tolerance is needed"
            )
        observed = max(row["irrational_edges"] for row in result["profiles"])
        p += 1
        while Q(observed, 2 * data["scale"] * (1 << p)) > remaining:
            p += 1
            if p > 128:
                raise ValueError("extra edge precision exceeds the 128-bit cap")
    return {
        "protocol": "arithmetic-quota-precision-v1",
        "instance": instance,
        "epsilon": str(epsilon),
        "method": method,
        "normalization": data,
        "attempts": attempts,
        "resources": {
            "cells_with_anchor": m,
            "coordinate_scale_bits": data["scale"].bit_length(),
            "normalized_coordinate_bits": max(
                abs(v).bit_length() for point in vertices for v in point
            ),
            "edge_units_bits": max(
                v.bit_length()
                for a in attempts
                for row in a["inner"]["grid"]["edge_units"]
                for v in row
            ),
            "count_labels_final": attempts[-1]["inner"]["resources"]["label_records"],
            "count_labels_all_attempts": sum(
                a["inner"]["resources"]["label_records"] for a in attempts
            ),
            "oracle_queries": len(attempts),
            "transition_relaxations_all_attempts": sum(
                a["inner"]["resources"]["transition_relaxations"] for a in attempts
            ),
        },
    }
