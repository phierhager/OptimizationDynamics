"""Certified lazy evaluation of an implicitly represented finite FPL law.

The cap controls the law's accuracy and worst-case bits. Pure prefix cells
stop early, so expected requested bits can be much smaller than the cap.
Float calculations propose candidates; rational intervals and exact integer
extrema certify every accepted prefix. Neither float hints nor timing are
treated as mathematical certificates.
"""

from __future__ import annotations

import math
import random
from collections.abc import Callable
from fractions import Fraction as Q
from functools import partial
from typing import Any

import dyadic_math
import numpy as np
from codec import logistic_interval
from learning import pack_actions, quantile_entry
from prox import round_logit


class BitReservoir:
    """Reuse unused bits of each backend word and count generated padding too."""

    def __init__(self, seed: int):
        self.rng = random.Random(seed)
        self.buffer = self.available = self.requested = self.generated = 0

    def getrandbits(self, count: int) -> int:
        """Read a uniform bit string in most-significant-bit stream order."""
        if type(count) is not int or count < 0:
            raise ValueError("nonnegative bit count required")
        value, remaining = 0, count
        self.requested += count
        while remaining:
            if not self.available:
                self.buffer, self.available = self.rng.getrandbits(64), 64
                self.generated += 64
            take = min(remaining, self.available)
            value = (value << take) | ((self.buffer >> (self.available - take)) & (2**take - 1))
            self.available -= take
            remaining -= take
        return value


def stats_init() -> dict[str, int]:
    """Instrumentation of numerical discovery work, separate from bit requests."""
    return dict.fromkeys(
        (
            "cdf_queries",
            "cdf_evaluations",
            "max_series_order",
            "max_fraction_bits",
            "quantile_evaluations",
            "exact_proposal_fallbacks",
            "ratio_fallbacks",
            "bigint_argmax_fallbacks",
            "max_source_logit_bits",
            "max_query_logit_bits",
        ),
        0,
    )


def cdf_bounds(r: Q, depth: int, stats: dict, cache: dict, rounded: bool) -> tuple[Q, Q, dict]:
    """Enclose a crossing CDF to width at most 2^-depth/64, with local reuse."""
    stats["cdf_queries"] += 1
    width = Q(1, 64 * 2**depth)
    if r in cache and cache[r][1] - cache[r][0] <= width:
        return cache[r]
    if not r:
        answer = (Q(1, 2), Q(1, 2), {"order": 0, "precision": None, "numerator": None})
    else:
        order = -(depth + 8) if abs(r) >= depth + 8 else 8
        precision = depth + 6 if rounded and order >= 0 else None
        if precision is not None and r.denominator.bit_length() <= precision:
            precision = None
        query = round_logit(r, precision) if precision is not None else r
        radius = abs(query - r) / 4
        stats["max_source_logit_bits"] = max(
            stats["max_source_logit_bits"],
            abs(r.numerator).bit_length() + r.denominator.bit_length(),
        )
        stats["max_query_logit_bits"] = max(
            stats["max_query_logit_bits"],
            abs(query.numerator).bit_length() + query.denominator.bit_length(),
        )
        if not query:
            order = 0
        while True:
            a, b = logistic_interval(query, order)
            lo, hi = max(Q(0), a - radius), min(Q(1), b + radius)
            stats["cdf_evaluations"] += 1
            stats["max_series_order"] = max(stats["max_series_order"], max(order, 0))
            stats["max_fraction_bits"] = max(
                stats["max_fraction_bits"],
                *(abs(x.numerator).bit_length() + x.denominator.bit_length() for x in (lo, hi)),
            )
            if hi - lo <= width:
                answer = (
                    lo,
                    hi,
                    {
                        "order": order,
                        "precision": precision,
                        "numerator": int(query * 2**precision) if precision is not None else None,
                    },
                )
                break
            order += 4
            if order > 256:
                raise ArithmeticError("CDF comparison witness limit exceeded")
    cache[r] = answer
    return answer


def exact_argmax(
    cumulative: np.ndarray, eta: Q, scale: int, numerator: int, precision: int, stats: dict
) -> int:
    """Use int64 when safe, with an exact big-integer fallback for every site."""
    common = math.lcm(eta.denominator, 2**precision)
    left = eta.numerator * (common // eta.denominator)
    right = numerator * scale * (common // 2**precision)
    bound = abs(left) * int(np.abs(cumulative).max()) + abs(right) * (len(cumulative) - 1)
    if max(bound, abs(left), abs(right)) <= np.iinfo(np.int64).max:
        scores = -left * cumulative + right * np.arange(len(cumulative), dtype=np.int64)
        return int(np.argmax(scores))
    stats["bigint_argmax_fallbacks"] += 1
    return max(range(len(cumulative)), key=lambda i: -left * int(cumulative[i]) + right * i)


def ratio_index(nums: np.ndarray, dens: np.ndarray, largest: bool, stats: dict) -> int:
    """Validate the float extreme by all exact cross-products before using it."""
    proposal = int(np.argmax(nums / dens) if largest else np.argmin(nums / dens))
    a, b = int(nums[proposal]), int(dens[proposal])
    valid = np.all(nums * b <= a * dens) if largest else np.all(nums * b >= a * dens)
    if valid:
        return proposal
    stats["ratio_fallbacks"] += 1
    operation = max if largest else min
    return operation(range(len(nums)), key=lambda i: Q(int(nums[i]), int(dens[i])))


def region(
    cumulative: np.ndarray,
    eta: Q,
    scale: int,
    action: int,
    depth: int,
    stats: dict,
    cache: dict,
    rounded: bool,
    bounds: Callable = cdf_bounds,
) -> tuple[dict, Q, Q]:
    """Compute and certify the candidate action's entire winning interval."""
    n = len(cumulative)
    record: dict[str, Any] = {
        "action": action,
        "left": None,
        "right": None,
        "left_query": None,
        "right_query": None,
    }
    lower, upper = Q(0), Q(1)
    if action:
        den = np.arange(action, 0, -1, dtype=np.int64)
        num = cumulative[action] - cumulative[:action]
        j = ratio_index(num, den, True, stats)
        r = eta * Q(int(num[j]), scale * int(den[j]))
        _, lower, certificate = bounds(r, depth, stats, cache, rounded)
        record.update(left=j, left_query=certificate)
    if action < n - 1:
        den = np.arange(1, n - action, dtype=np.int64)
        num = cumulative[action + 1 :] - cumulative[action]
        j = ratio_index(num, den, False, stats)
        r = eta * Q(int(num[j]), scale * int(den[j]))
        upper, _, certificate = bounds(r, depth, stats, cache, rounded)
        record.update(right=action + 1 + j, right_query=certificate)
    return record, lower, upper


def sample_lazy(
    cumulative: np.ndarray,
    eta: Q,
    scale: int,
    cap: int,
    source: Any,
    stats: dict,
    *,
    rounded: bool = True,
    cutoff: int | None = None,
    entry: Callable = quantile_entry,
    bounds: Callable = cdf_bounds,
) -> dict:
    """Accept only cells containing one action for every possible completion."""
    prefix = 0
    limit = cap if cutoff is None else cutoff
    if type(limit) is not int or not 0 <= limit <= cap:
        raise ValueError("cutoff must lie between zero and the cap")
    cache: dict = {}
    sites = np.arange(len(cumulative), dtype=np.float64)
    for depth in range(1, limit + 1):
        prefix = 2 * prefix + source.getrandbits(1)
        low, high = Q(prefix, 2**depth), Q(prefix + 1, 2**depth)
        midpoint = (low + high) / 2
        record = None
        try:
            candidate = propose_float(cumulative, eta, scale, midpoint, sites)
            if candidate is not None:
                record, left, right = region(
                    cumulative, eta, scale, candidate, depth, stats, cache, rounded, bounds
                )
        except OverflowError:
            pass
        if record is None or not left < midpoint < right:
            stats["exact_proposal_fallbacks"] += 1
            numerator, _ = entry(depth, prefix)
            stats["quantile_evaluations"] += 1
            candidate = exact_argmax(cumulative, eta, scale, numerator, depth + 10, stats)
            record, left, right = region(
                cumulative, eta, scale, candidate, depth, stats, cache, rounded, bounds
            )
        if low >= left and high <= right:
            return record | {"kind": "cell", "depth": depth, "prefix": prefix}
    prefix = prefix * 2 ** (cap - limit) + source.getrandbits(cap - limit)
    numerator, witness = entry(cap, prefix)
    stats["quantile_evaluations"] += 1
    action = exact_argmax(cumulative, eta, scale, numerator, cap + 10, stats)
    return {
        "kind": "leaf",
        "depth": cap,
        "prefix": prefix,
        "action": action,
        "numerator": numerator,
    } | ({"order": witness} if type(witness) is int else witness)


def propose_float(
    cumulative: np.ndarray, eta: Q, scale: int, midpoint: Q, sites: np.ndarray
) -> int | None:
    """An untrusted fast proposal, always followed by an exact region check."""
    noise = math.log(float(midpoint / (1 - midpoint)))
    scores = -float(eta) / scale * (cumulative - cumulative.min()) + noise * sites
    return int(np.argmax(scores)) if np.isfinite(scores).all() else None


def run_implicit(
    losses: np.ndarray,
    scale: int,
    eta: Q,
    cap: int,
    seed: int,
    *,
    lazy: bool,
    rounded: bool = True,
    cutoff: int | None = None,
    arithmetic: str = "rational",
) -> dict:
    """Run eager or lazy evaluation of the same capped implicit perturbation law."""
    horizon, n = losses.shape
    if type(cap) is not int or not 1 <= cap <= 24 or eta <= 0:
        raise ValueError("positive rate and cap 1..24 required")
    limit = cap if cutoff is None else cutoff
    if (
        type(limit) is not int
        or not 0 <= limit <= cap
        or arithmetic not in ("rational", "dyadic", "gmp_exact", "mpfr", "mpfr_envelope")
    ):
        raise ValueError("invalid cutoff or arithmetic backend")
    if type(scale) is not int or scale <= 0 or losses.dtype.kind not in "iu":
        raise ValueError("positive integer scale and integer losses required")
    if not 2 <= n <= 4096 or not 1 <= horizon <= 4096:
        raise ValueError("unsupported dimensions/scale")
    loss_limit = min(65535, scale * (n - 1))
    if int(losses.min()) < 0 or int(losses.max()) > loss_limit:
        raise ValueError("loss outside declared range")
    if 2 * horizon * loss_limit * (n - 1) > np.iinfo(np.int64).max:
        raise OverflowError("ratio-extremum cross-products would overflow")
    if losses.dtype.kind == "u" and losses.dtype.itemsize == 8:
        # NumPy otherwise promotes int64+uint64 to float64. Values have already
        # been checked in [0,65535], so this exact conversion is safe.
        losses = losses.astype(np.int64)
    source, stats = BitReservoir(seed), stats_init()
    entry = (
        partial(dyadic_math.quantile_entry, stats=stats)
        if arithmetic == "dyadic"
        else quantile_entry
    )
    bounds = dyadic_math.cdf_bounds if arithmetic == "dyadic" else cdf_bounds
    if arithmetic in ("gmp_exact", "mpfr", "mpfr_envelope"):
        import mpfr_math

        entry = partial(mpfr_math.quantile_entry, backend=arithmetic, stats=stats)
        bounds = partial(mpfr_math.cdf_bounds, backend=arithmetic)
    cumulative = np.zeros(n, dtype=np.int64)
    trace = []
    for loss in losses:
        if lazy:
            decision = sample_lazy(
                cumulative,
                eta,
                scale,
                cap,
                source,
                stats,
                rounded=rounded,
                cutoff=limit,
                entry=entry,
                bounds=bounds,
            )
        else:
            j = source.getrandbits(cap)
            numerator, witness = entry(cap, j)
            stats["quantile_evaluations"] += 1
            action = exact_argmax(cumulative, eta, scale, numerator, cap + 10, stats)
            decision = {
                "kind": "leaf",
                "depth": cap,
                "prefix": j,
                "action": action,
                "numerator": numerator,
            } | ({"order": witness} if type(witness) is int else witness)
        trace.append(decision)
        cumulative += loss
    actions = [step["action"] for step in trace]
    packet = pack_actions(actions, n)
    return {
        "eta": str(eta),
        "cap": cap,
        "seed": seed,
        "lazy": lazy,
        "rounded_comparisons": rounded,
        "cutoff": limit if lazy else 0,
        "arithmetic": arithmetic,
        "trace": trace,
        "action_packet_hex": packet.hex(),
        "action_packet_bits": len(packet) * 8,
        "requested_bits": source.requested,
        "generated_bits": source.generated,
        "unused_generated_bits": source.generated - source.requested,
        "max_depth": max(step["depth"] for step in trace),
        "stats": stats,
        "literal_table_int64_bytes_calculated": 8 * 2**cap,
    }
