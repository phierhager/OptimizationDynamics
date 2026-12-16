"""Directed dyadic enclosures with a canonical finite-law quantile.

Fixed-point rounding and range reduction are established numerical methods.
Every CDF result has a rational reference-series certificate; integer-grid
arithmetic controls denominator growth without changing the finite policy.
"""

from __future__ import annotations

from fractions import Fraction as Q

from learning import log_interval
from prox import round_logit


def ceil_div(a: int, b: int) -> int:
    """Integer ceiling, including signed numerators."""
    return -((-a) // b)


def sigmoid_dyadic(z: Q, order: int, work: int, stats: dict | None = None) -> tuple[Q, Q, dict]:
    """Enclose sigmoid by outward rounding each Taylor step and squaring.

    For 0<=x<=1/2, the remainder after term N is at most term_N/(N+1).
    This deliberately contains the earlier, tighter geometric-tail interval.
    """
    if type(order) is not int or not 1 <= order <= 64:
        raise ValueError("Taylor order 1..64 required")
    if type(work) is not int or not 8 <= work <= 128 or abs(z) > 64:
        raise ValueError("unsupported fixed-point precision or range")
    if not z:
        unit = 2**work
        if stats is not None:
            stats["dyadic_cdf_calls"] = stats.get("dyadic_cdf_calls", 0) + 1
            stats["max_dyadic_work_bits"] = max(stats.get("max_dyadic_work_bits", 0), work)
        return (
            Q(1, 2),
            Q(1, 2),
            {
                "order": 0,
                "dyadic": {"work": work, "lower": unit // 2, "upper": unit // 2},
            },
        )
    unit, x, squarings = 2**work, abs(z), 0
    while x > Q(1, 2):
        x /= 2
        squarings += 1
    a, b = x.numerator, x.denominator
    lower_term = upper_term = lower = upper = unit
    largest = unit.bit_length()
    for k in range(1, order + 1):
        largest = max(largest, (upper_term * a).bit_length(), (b * k).bit_length())
        lower_term = lower_term * a // (b * k)
        upper_term = ceil_div(upper_term * a, b * k)
        lower += lower_term
        upper += upper_term
    upper += ceil_div(upper_term, order + 1)
    for _ in range(squarings):
        largest = max(largest, (upper * upper).bit_length())
        lower, upper = lower * lower // unit, ceil_div(upper * upper, unit)
    largest = max(largest, (upper * unit).bit_length(), (lower * unit).bit_length())
    left = lower * unit // (unit + lower)
    right = ceil_div(upper * unit, unit + upper)
    if z < 0:
        left, right = unit - right, unit - left
    certificate = {"order": order, "dyadic": {"work": work, "lower": left, "upper": right}}
    if stats is not None:
        stats["dyadic_cdf_calls"] = stats.get("dyadic_cdf_calls", 0) + 1
        stats["max_dyadic_work_bits"] = max(stats.get("max_dyadic_work_bits", 0), work)
        stats["max_dyadic_integer_bits"] = max(stats.get("max_dyadic_integer_bits", 0), largest)
    return Q(left, unit), Q(right, unit), certificate


def log_tail(y: Q, order: int) -> Q:
    """The exact atanh-series tail bound used by the original quantile law."""
    a, b, odd = y.numerator, y.denominator, 2 * order + 1
    return Q(2 * a**odd, odd * b ** (odd - 2) * (b * b - a * a))


def canonical_coordinate(bits: int, j: int, stats: dict | None = None) -> tuple[int, dict]:
    """Preserve the old series order and rounded midpoint with integer intervals.

    If the fixed-grid midpoint enclosure touches a rounding boundary, use the
    original exact rational midpoint. No proximity-to-tie hypothesis is needed.
    """
    if type(bits) is not int or not 0 <= bits <= 32 or type(j) is not int or not 0 <= j < 2**bits:
        raise ValueError("invalid implicit-law coordinate")
    precision = bits + 10
    odds = Q(2 * j + 1, 2 ** (bits + 1) - 2 * j - 1)
    exponent = odds.numerator.bit_length() - odds.denominator.bit_length()
    power = Q(2**exponent) if exponent >= 0 else Q(1, 2**-exponent)
    if odds < power:
        exponent -= 1
        power /= 2
    reduced = odds / power
    y = (reduced - 1) / (reduced + 1)
    order = 4
    while True:
        tail_y, tail_two = log_tail(y, order), log_tail(Q(1, 3), order)
        if tail_y + abs(exponent) * tail_two <= Q(1, 2 ** (precision + 2)):
            break
        order += 2
    work = precision + 16
    unit = 2**work

    def series(v: Q) -> tuple[int, int]:
        a, b = v.numerator, v.denominator
        terms = [
            (2 * unit * a ** (2 * i + 1), (2 * i + 1) * b ** (2 * i + 1)) for i in range(order)
        ]
        if stats is not None:
            largest = max(max(abs(a).bit_length(), b.bit_length()) for a, b in terms)
            stats["max_log_integer_bits"] = max(stats.get("max_log_integer_bits", 0), largest)
        return sum(a // b for a, b in terms), sum(ceil_div(a, b) for a, b in terms)

    left, right = series(y)
    lo_two, hi_two = series(Q(1, 3))
    left += exponent * (lo_two if exponent >= 0 else hi_two)
    right += exponent * (hi_two if exponent >= 0 else lo_two)
    for coefficient, tail in ((1, tail_y), (exponent, tail_two)):
        contribution = coefficient * tail * unit / 2
        left += contribution.__floor__()
        right += contribution.__ceil__()
    lower, upper = round_logit(Q(left, unit), precision), round_logit(Q(right, unit), precision)
    fallback = lower != upper
    if fallback:
        a, b = log_interval(odds, order)
        lower = round_logit((a + b) / 2, precision)
    if stats is not None:
        stats["log_exact_fallbacks"] = stats.get("log_exact_fallbacks", 0) + int(fallback)
        stats["max_log_work_bits"] = max(stats.get("max_log_work_bits", 0), work)
    return int(lower * 2**precision), {"log_order": order, "log_work": work}


def quantile_entry(bits: int, j: int, *, stats: dict | None = None) -> tuple[int, dict]:
    """Return the same canonical coordinate, with a bounded-denominator CDF witness."""
    numerator, log_witness = canonical_coordinate(bits, j, stats)
    z = Q(numerator, 2 ** (bits + 10))
    target, radius = Q(2 * j + 1, 2 ** (bits + 1)), Q(1, 256 * 2**bits)
    order, work = 8, bits + 24
    while True:
        lo, hi, witness = sigmoid_dyadic(z, order, work, stats)
        if max(abs(lo - target), abs(hi - target)) <= radius:
            return numerator, witness | log_witness
        order += 4
        if order > 24:
            work, order = work + 16, 8
        if work > 128:
            raise ArithmeticError("dyadic quantile witness limit exceeded")


def cdf_bounds(r: Q, depth: int, stats: dict, cache: dict, rounded: bool) -> tuple[Q, Q, dict]:
    """Use a fixed dyadic denominator for each certified winning-region CDF."""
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
        radius = abs(query - r) / 4
        order, work = 8, depth + 20
        while True:
            a, b, witness = sigmoid_dyadic(query, order, work, stats)
            stats["cdf_evaluations"] += 1
            lo, hi = max(Q(0), a - radius), min(Q(1), b + radius)
            if hi - lo <= width:
                certificate = witness | {
                    "precision": precision,
                    "numerator": int(query * 2**precision) if precision is not None else None,
                }
                break
            order += 4
            if order > 24:
                work, order = work + 16, 8
            if work > 128:
                raise ArithmeticError("dyadic CDF comparison limit exceeded")
        stats["max_source_logit_bits"] = max(
            stats["max_source_logit_bits"],
            abs(r.numerator).bit_length() + r.denominator.bit_length(),
        )
        stats["max_query_logit_bits"] = max(
            stats["max_query_logit_bits"],
            abs(query.numerator).bit_length() + query.denominator.bit_length(),
        )
        stats["max_series_order"] = max(stats["max_series_order"], order)
        stats["max_fraction_bits"] = max(
            stats["max_fraction_bits"],
            *(abs(x.numerator).bit_length() + x.denominator.bit_length() for x in (lo, hi)),
        )
    answer = lo, hi, certificate
    cache[r] = answer
    return answer
