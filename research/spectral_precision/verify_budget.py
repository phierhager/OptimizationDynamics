"""Independent finite height-budget search and primitive-witness checks."""

from __future__ import annotations

import math

from verify_gaussian import product, same
from verify_precision import require


def check_budget_frame(receipt: dict, frame: dict, extra: int) -> dict:
    require(type(extra) is int and 0 <= extra <= 1, "invalid finite height budget")
    points = [tuple(z) for z in receipt["quotient_sites"]]
    bits = max(abs(v).bit_length() for z in points for v in z)
    witness = frame["bezout"]
    multiplications = 0
    if bits:
        require(witness is not None, "missing primitive Bezout witness")
        trace = receipt["gcd_trace"]
        terms = witness["terms"]
        require(len(terms) == len(trace), "incomplete primitive witness")
        quotient = {
            (0, 0): (0, 0),
            **{
                tuple(z): tuple(q)
                for z, q in zip(receipt["sites"], receipt["quotient_sites"], strict=True)
            },
        }
        value = (0, 0)
        for row, term in zip(trace, terms, strict=True):
            same(term["point"], list(quotient[tuple(row["point"])]), "wrong primitive generator")
            coefficient = term["coefficient"]
            require(
                len(coefficient) == 2 and all(type(v) is int for v in coefficient),
                "invalid Bezout coefficient",
            )
            contribution = product(tuple(term["point"]), tuple(coefficient))
            value = value[0] + contribution[0], value[1] + contribution[1]
        require(value == (1, 0), "integer frame is not certified primitive")
        divisions = sum(len(row["quotients"]) for row in trace)
        multiplications = 2 * divisions + len(trace) ** 2 + 2 * len(trace)
        same(witness["multiplications"], multiplications, "incorrect Bezout work counter")
    else:
        require(witness is None, "spurious zero-frame primitive witness")
    bound = 2 * (2 ** (extra + 1)) ** 2
    radius = math.isqrt(bound - 1)
    candidates = (
        [
            (a, b)
            for a in range(-radius, radius + 1)
            for b in range(-radius, radius + 1)
            if 0 < a * a + b * b < bound
        ]
        if bits
        else [(1, 0)]
    )
    require(
        len(candidates) == ((20 if extra == 0 else 96) if bits else 1),
        "incorrect Gaussian candidate cover",
    )
    expected, best, selected, transformed = [], None, None, None
    reflected = False
    for conjugated in (False, True) if bits else (False,):
        for a in candidates:
            sites = [product(a, (z[0], -z[1]) if conjugated else z) for z in points]
            height = max(abs(v).bit_length() for z in sites for v in z)
            rank = sorted({(0, 0), *sites}).index((0, 0))
            payload = sum(abs(v).bit_length() for z in sites for v in z)
            accepted = height <= bits + extra
            expected.append([a[0], a[1], conjugated, height, rank, payload, accepted])
            key = rank, payload, height, a[0] * a[0] + a[1] * a[1], sorted(sites), conjugated, a
            if accepted and (best is None or key < best):
                best, selected, transformed, reflected = key, a, sites, conjugated
    require(selected is not None and transformed is not None, "empty height-budget cover")
    same(
        frame,
        {
            "kind": "height-budget",
            "extra_bits": extra,
            "primitive_bits": bits,
            "multiplier": list(selected),
            "conjugated": reflected,
            "norm_factor": selected[0] ** 2 + selected[1] ** 2,
            "candidates": expected,
            "bezout": witness,
            "sites": [list(z) for z in transformed],
        },
        "incorrect optimal height-budget frame",
    )
    return {
        "budget_candidates": len(expected),
        "budget_point_products": len(expected) * len(points),
        "bezout_multiplications": multiplications,
    }
