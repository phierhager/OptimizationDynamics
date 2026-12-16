"""Complete finite integer-frame searches with a checked primitive witness."""

from __future__ import annotations

import math

from gaussian_frames import mul


def sub(a: tuple, b: tuple) -> tuple:
    return a[0] - b[0], a[1] - b[1]


def primitive_witness(receipt: dict) -> dict | None:
    if receipt["content"] == 0:
        return None
    trace = receipt["gcd_trace"]
    coefficients = [(0, 0)] * len(trace)
    divisions = 0
    for i, row in enumerate(trace):
        sa, sb, ta, tb = (1, 0), (0, 0), (0, 0), (1, 0)
        for q in row["quotients"]:
            sa, sb = sb, sub(sa, mul(tuple(q), sb))
            ta, tb = tb, sub(ta, mul(tuple(q), tb))
            divisions += 1
        coefficients = [mul(sa, c) for c in coefficients]
        coefficients[i] = (coefficients[i][0] + ta[0], coefficients[i][1] + ta[1])
    conjugate_unit = receipt["unit"][0], -receipt["unit"][1]
    quotient = {
        (0, 0): (0, 0),
        **{
            tuple(z): tuple(q)
            for z, q in zip(receipt["sites"], receipt["quotient_sites"], strict=True)
        },
    }
    terms = [
        {"point": list(quotient[tuple(row["point"])]), "coefficient": list(mul(conjugate_unit, c))}
        for row, c in zip(trace, coefficients, strict=True)
    ]
    values = [mul(tuple(t["point"]), tuple(t["coefficient"])) for t in terms]
    if (sum(v[0] for v in values), sum(v[1] for v in values)) != (1, 0):
        raise ArithmeticError("Gaussian Euclid did not produce a primitive Bezout witness")
    return {"terms": terms, "multiplications": 2 * divisions + len(trace) ** 2 + 2 * len(trace)}


def budget_frame(receipt: dict, extra: int = 0) -> dict:
    if type(extra) is not int or not 0 <= extra <= 1:
        raise ValueError("the complete finite prototype supports zero or one extra bit")
    points = [tuple(z) for z in receipt["quotient_sites"]]
    bits = max(abs(v).bit_length() for z in points for v in z)
    witness = primitive_witness(receipt)
    bound = 2 * (2 ** (extra + 1)) ** 2
    radius = math.isqrt(bound - 1)
    multipliers = (
        [
            (a, b)
            for a in range(-radius, radius + 1)
            for b in range(-radius, radius + 1)
            if 0 < a * a + b * b < bound
        ]
        if bits
        else [(1, 0)]
    )
    candidates, best, selected, transformed = [], None, None, None
    reflected = False
    for conjugated in (False, True) if bits else (False,):
        for a in multipliers:
            frame = [mul(a, (z[0], -z[1]) if conjugated else z) for z in points]
            actual_bits = max(abs(v).bit_length() for z in frame for v in z)
            rank = sorted({(0, 0), *frame}).index((0, 0))
            payload = sum(abs(v).bit_length() for z in frame for v in z)
            accepted = actual_bits <= bits + extra
            # Columns: multiplier real/imag, reflection, coordinate bits,
            # anchor rank, coordinate payload, within-budget flag.
            candidates.append([a[0], a[1], conjugated, actual_bits, rank, payload, accepted])
            key = (
                rank,
                payload,
                actual_bits,
                a[0] * a[0] + a[1] * a[1],
                sorted(frame),
                conjugated,
                a,
            )
            if accepted and (best is None or key < best):
                best, selected, transformed, reflected = key, a, frame, conjugated
    if selected is None or transformed is None:
        raise ArithmeticError("identity multiplier was missing from the height budget")
    return {
        "kind": "height-budget",
        "extra_bits": extra,
        "primitive_bits": bits,
        "multiplier": list(selected),
        "conjugated": reflected,
        "norm_factor": selected[0] ** 2 + selected[1] ** 2,
        "candidates": candidates,
        "bezout": witness,
        "sites": [list(z) for z in transformed],
    }
