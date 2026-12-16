"""Recover exact-quota receiver indices from an already audited frontier."""

from __future__ import annotations

from verify_frontier import orientation


def select(case: dict, quota: int) -> list[int]:
    n = len(case["instance"]["points"])
    if type(quota) is not int or not 0 <= quota <= n:
        raise ValueError("receiver quota outside 0..n")
    profile = next(row for row in case["profiles"] if row["up_to"] >= quota)
    vertices, polygon = case["grid"]["vertices"], profile["polygon"]

    def inside(z: list) -> bool:
        if len(polygon) == 1:
            return z == vertices[polygon[0]]
        if len(polygon) == 2:
            a, b = (vertices[u] for u in polygon)
            return orientation(a, b, z) == 0 and all(
                min(a[j], b[j]) <= z[j] <= max(a[j], b[j]) for j in (0, 1)
            )
        return all(
            orientation(vertices[u], vertices[v], z) >= 0
            for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True)
        )

    receivers = [i for i, cell in enumerate(case["grid"]["locations"]) if inside(vertices[cell])]
    if len(receivers) < quota:
        raise ValueError("frontier must be independently audited before querying")
    return receivers[:quota]
