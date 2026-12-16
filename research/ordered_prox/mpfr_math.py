"""Optional GMP/MPFR baselines for the same canonical finite optimization law.

GMP evaluates the old rational log-series midpoint exactly. The CDF uses
either GMP's exact rational arithmetic or directed MPFR operations. A padded
dyadic interval carries the existing independent rational-series certificate.
No claim of a new rounding or transcendental algorithm is made.
"""

from __future__ import annotations

import math
from fractions import Fraction as Q

import gmpy2 as g
from prox import round_logit


def as_gmp(r: Q) -> g.mpq:
    """Convert a Python rational without a floating-point intermediate."""
    return g.mpq(r.numerator, r.denominator)


def canonical_coordinate(bits: int, j: int, stats: dict | None = None) -> tuple[int, dict]:
    """Evaluate the original exact rational midpoint with the external GMP library."""
    if type(bits) is not int or not 0 <= bits <= 32 or type(j) is not int or not 0 <= j < 2**bits:
        raise ValueError("invalid canonical quantile index")
    precision = bits + 10
    odds = g.mpq(2 * j + 1, 2 ** (bits + 1) - 2 * j - 1)
    exponent = odds.numerator.bit_length() - odds.denominator.bit_length()
    power = g.mpq(2**exponent) if exponent >= 0 else g.mpq(1, 2**-exponent)
    if odds < power:
        exponent -= 1
        power /= 2
    reduced = odds / power
    y, two = (reduced - 1) / (reduced + 1), g.mpq(1, 3)

    def tail(v: g.mpq, n: int) -> g.mpq:
        return 2 * v ** (2 * n + 1) / ((2 * n + 1) * (1 - v * v))

    order = 4
    while tail(y, order) + abs(exponent) * tail(two, order) > g.mpq(1, 2 ** (precision + 2)):
        order += 2

    def series(v: g.mpq) -> g.mpq:
        return 2 * sum((v ** (2 * i + 1) / (2 * i + 1) for i in range(order)), g.mpq(0))

    midpoint = (
        series(y) + exponent * series(two) + (tail(y, order) + exponent * tail(two, order)) / 2
    )
    scaled = abs(midpoint) * 2**precision + g.mpq(1, 2)
    numerator = int(scaled.numerator // scaled.denominator)
    if stats is not None:
        stats["gmp_canonical_calls"] = stats.get("gmp_canonical_calls", 0) + 1
        size = midpoint.numerator.bit_length() + midpoint.denominator.bit_length()
        stats["max_gmp_log_midpoint_bits"] = max(stats.get("max_gmp_log_midpoint_bits", 0), size)
    return -numerator if midpoint < 0 else numerator, {"log_order": order}


def reference_order(r: g.mpq, work: int, minimal: bool = False) -> tuple[int, g.mpq, int]:
    """Choose an exact reference interval of width <= one output-grid cell."""
    x, power = abs(r), 1
    while x > g.mpq(1, 2):
        x /= 2
        power *= 2
    if minimal:
        order, term = 1, x
        while power * term * 2**work > 4 * (order + 1):
            order += 1
            term *= x / order
            if order > 64:
                raise ArithmeticError("minimum reference order exceeded")
        return order, x, power
    order = 8
    while power * x**order / (4 * math.factorial(order + 1)) > g.mpq(1, 2**work):
        order += 4
        if order > 64:
            raise ArithmeticError("reference certificate order exceeded")
    return order, x, power


def cdf(r: Q, work: int, backend: str, stats: dict | None = None) -> tuple[Q, Q, dict]:
    """Return a dyadic envelope checked without trusting GMP or MPFR arithmetic."""
    if backend not in ("gmp_exact", "mpfr", "mpfr_envelope") or not 8 <= work <= 112 or abs(r) > 64:
        raise ValueError("unsupported numerical baseline parameters")
    unit, q = 2**work, as_gmp(r)
    if not q:
        return (
            Q(1, 2),
            Q(1, 2),
            {
                "order": 0,
                "dyadic": {"work": work, "lower": unit // 2, "upper": unit // 2},
            },
        )
    order, x, power = reference_order(q, work, minimal=backend == "mpfr_envelope")
    if backend != "gmp_exact":
        precision = work + 8
        with g.context(precision=precision, round=g.RoundDown):
            input_lower = g.mpfr(q)
        with g.context(precision=precision, round=g.RoundUp):
            input_upper = g.mpfr(q)
            denominator_upper = 1 + g.exp(-input_lower)
        with g.context(precision=precision, round=g.RoundDown):
            denominator_lower = 1 + g.exp(-input_upper)
            lower = 1 / denominator_upper
        with g.context(precision=precision, round=g.RoundUp):
            upper = 1 / denominator_lower
        a, b = lower.as_integer_ratio()
        c, d = upper.as_integer_ratio()
        left, right = int(a * unit // b) - 1, int(-((-c * unit) // d)) + 1
        left, right = max(0, left), min(unit, right)
        if stats is not None:
            stats["mpfr_cdf_calls"] = stats.get("mpfr_cdf_calls", 0) + 1
            stats["max_mpfr_significand_bits"] = max(
                stats.get("max_mpfr_significand_bits", 0), precision
            )
    else:
        lower = sum((x**k / math.factorial(k) for k in range(order + 1)), g.mpq(0))
        following = x ** (order + 1) / math.factorial(order + 1)
        upper = lower + following / (1 - x / (order + 2))
        lower, upper = lower**power, upper**power
        if q >= 0:
            lower, upper = lower / (1 + lower), upper / (1 + upper)
        else:
            lower, upper = 1 / (1 + upper), 1 / (1 + lower)
        a, b = lower.numerator, lower.denominator
        c, d = upper.numerator, upper.denominator
        left, right = int(a * unit // b), int(-((-c * unit) // d))
        if stats is not None:
            stats["gmp_exact_cdf_calls"] = stats.get("gmp_exact_cdf_calls", 0) + 1
            size = max(a.bit_length() + b.bit_length(), c.bit_length() + d.bit_length())
            stats["max_gmp_reference_endpoint_bits"] = max(
                stats.get("max_gmp_reference_endpoint_bits", 0), size
            )
    if stats is not None:
        stats["max_external_grid_bits"] = max(stats.get("max_external_grid_bits", 0), work)
    certificate = {
        "order": order,
        "dyadic": {"work": work, "lower": left, "upper": right},
    }
    if backend == "mpfr_envelope":
        certificate["envelope_minimal"] = True
    return Q(left, unit), Q(right, unit), certificate


def quantile_entry(
    bits: int, j: int, *, backend: str, stats: dict | None = None
) -> tuple[int, dict]:
    """Same canonical coordinate, using either external CDF kernel for its certificate."""
    numerator, log_witness = canonical_coordinate(bits, j, stats)
    z = Q(numerator, 2 ** (bits + 10))
    target, radius = Q(2 * j + 1, 2 ** (bits + 1)), Q(1, 256 * 2**bits)
    work = bits + 12
    while True:
        lo, hi, witness = cdf(z, work, backend, stats)
        if max(abs(lo - target), abs(hi - target)) <= radius:
            return numerator, witness | log_witness
        work += 8
        if work > 112:
            raise ArithmeticError("external quantile witness precision exceeded")


def cdf_bounds(
    r: Q, depth: int, stats: dict, cache: dict, rounded: bool, *, backend: str
) -> tuple[Q, Q, dict]:
    """Cached certified region boundaries, keeping the earlier input-rounding contract."""
    stats["cdf_queries"] += 1
    width = Q(1, 64 * 2**depth)
    if r in cache and cache[r][1] - cache[r][0] <= width:
        return cache[r]
    if abs(r) >= depth + 8:
        tail = Q(1, 2 ** (depth + 8))
        lo, hi = (1 - tail, Q(1)) if r > 0 else (Q(0), tail)
        certificate = {"order": -(depth + 8), "precision": None, "numerator": None}
    else:
        precision = depth + 6 if rounded and r.denominator.bit_length() > depth + 6 else None
        query = round_logit(r, precision) if precision is not None else r
        radius, work = abs(query - r) / 4, depth + 10
        while True:
            a, b, witness = cdf(query, work, backend, stats)
            stats["cdf_evaluations"] += 1
            lo, hi = max(Q(0), a - radius), min(Q(1), b + radius)
            if hi - lo <= width:
                certificate = witness | {
                    "precision": precision,
                    "numerator": int(query * 2**precision) if precision is not None else None,
                }
                break
            work += 8
            if work > 112:
                raise ArithmeticError("external region witness precision exceeded")
        stats["max_series_order"] = max(stats["max_series_order"], witness["order"])
        stats["max_fraction_bits"] = max(
            stats["max_fraction_bits"],
            *(abs(x.numerator).bit_length() + x.denominator.bit_length() for x in (lo, hi)),
        )
    cache[r] = (lo, hi, certificate)
    return cache[r]
