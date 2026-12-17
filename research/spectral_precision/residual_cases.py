"""Declared near-square numerical workloads, including wide-bracket controls."""

from __future__ import annotations


def make_case(index: int) -> dict:
    """Return one of nine deterministic batches, without shared geometry setup."""
    heights = (8, 128, 1024, 4096, 16384, 1024, 128, 0, 4096)
    counts = (64, 64, 128, 128, 128, 64, 64, 128, 64)
    if type(index) is not int or not 0 <= index < len(heights):
        raise ValueError("unknown numerical workload")
    rows = []
    for i in range(counts[index]):
        h = (64, 1024, 4096, 16384)[i % 4] if index == 7 else heights[index]
        r = (1 << h) + 7 + 2 * i
        d, p = (1, 4)[i % 2], h + 9
        if index == 5:
            d = 2 * r - i % 2
        elif index == 6:
            p = 2048
        elif index == 8:
            d, p = (0, 4)[i % 2], (h + 9, 0)[i % 2]
        rows.append({"integer": format(r, "x"), "remainder": format(d, "x"), "bits": p})
    name = (
        "wide-remainders-H1024"
        if index == 5
        else "excess-fractional-H128-p2048"
        if index == 6
        else "mixed-magnitudes"
        if index == 7
        else "trivial-seeds-H4096"
        if index == 8
        else f"near-squares-H{heights[index]}"
    )
    return {"protocol": "near-square-input-v1", "name": name, "roots": rows}
