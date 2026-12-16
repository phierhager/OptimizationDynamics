"""Exact uniform-midpoint scalar FPL and classical prefix sampling.

This is a separate optimization policy from the canonical logistic learner.
Uniform perturbations, interval sampling and caching are established tools.
Every finite coordinate and score comparison here is an integer calculation.
"""

from __future__ import annotations

import math
from fractions import Fraction as Q

import numpy as np
from lazy_learning import BitReservoir
from learning import pack_actions


def horizon_rate(horizon: int) -> Q:
    """Use a public dyadic rate in [1/(2 sqrt(T)), 1/sqrt(T)]."""
    if type(horizon) is not int or horizon < 1:
        raise ValueError("positive integer horizon required")
    return Q(1, 2 ** (((horizon - 1).bit_length() + 1) // 2))


def sample_count(cap: int, count: int, source) -> tuple[int, int, int]:
    """Sample a dyadic Bernoulli by the first pure MSB prefix, including depth zero."""
    size, prefix = 2**cap, 0
    if type(cap) is not int or cap < 0 or type(count) is not int or not 0 <= count <= size:
        raise ValueError("invalid dyadic count")
    for depth in range(cap + 1):
        lower = prefix << (cap - depth)
        upper = (prefix + 1) << (cap - depth)
        if upper <= count:
            return 0, depth, prefix
        if lower >= count:
            return 1, depth, prefix
        prefix = 2 * prefix + source.getrandbits(1)
    raise AssertionError("a singleton must have a certified action")


def sample_cell(cap: int, source, score) -> tuple[int, int, int]:
    """Accept exactly when the extreme finite quantiles have the same maximizer."""
    prefix = 0
    for depth in range(cap + 1):
        first = prefix << (cap - depth)
        last = ((prefix + 1) << (cap - depth)) - 1
        a = score(first)
        b = score(last) if last != first else a
        if a == b:
            return a, depth, prefix
        prefix = 2 * prefix + source.getrandbits(1)
    raise AssertionError("a singleton must have a certified action")


def run_uniform(
    losses: np.ndarray, scale: int, eta: Q, cap: int, seed: int, *, mode: str = "eager"
) -> dict:
    """Run fresh, one-time, pure-cell or binary count sampling of the midpoint law."""
    if losses.ndim != 2 or losses.dtype.kind not in "iu":
        raise ValueError("a two-dimensional integer loss array is required")
    horizon, n = losses.shape
    if (
        type(scale) is not int
        or scale <= 0
        or type(cap) is not int
        or not 0 <= cap <= 24
        or eta <= 0
        or not 1 <= horizon <= 4096
        or not 2 <= n <= 4096
        or mode not in ("eager", "shared", "cell", "binary")
        or (mode == "binary" and n != 2)
    ):
        raise ValueError("invalid uniform policy parameters")
    limit = min(65535, scale * (n - 1))
    if int(losses.min()) < 0 or int(losses.max()) > limit:
        raise ValueError("loss outside declared range")
    if losses.dtype.kind == "u" and losses.dtype.itemsize == 8:
        losses = losses.astype(np.int64)
    size, source = 2**cap, BitReservoir(seed)
    common = math.lcm(eta.denominator, size)
    alpha = eta.numerator * (common // eta.denominator)
    step = scale * (common // size)
    bound = abs(alpha) * horizon * limit + step * (size - 1) * (n - 1)
    safe = max(bound, abs(alpha), step * (size - 1)) <= np.iinfo(np.int64).max
    shared = source.getrandbits(cap) if mode == "shared" else None
    sites = np.arange(n, dtype=np.int64) if n != 2 and safe else list(range(n))
    shared_offset = None
    if shared is not None and n != 2:
        beta = step * (2 * shared + 1 - size)
        shared_offset = beta * sites if safe else [beta * i for i in sites]
    cumulative = np.zeros(n, dtype=np.int64) if n != 2 else [0, 0]
    trace, actions = [], []
    calls = 0
    cdf_denominator = 2 * eta.denominator * scale
    cdf_base = (size + 1) * eta.denominator * scale
    cdf_coefficient = size * eta.numerator
    for row in losses:
        if mode == "binary":
            count = max(
                0,
                min(
                    size,
                    (cdf_coefficient * (cumulative[1] - cumulative[0]) + cdf_base)
                    // cdf_denominator,
                ),
            )
            action, depth, prefix = sample_count(cap, count, source)
        else:
            difference = alpha * (cumulative[1] - cumulative[0]) if n == 2 else 0
            base = (
                None
                if n == 2
                else -alpha * cumulative
                if safe
                else [-alpha * int(x) for x in cumulative]
            )

            def score(j: int, base=base, difference=difference) -> int:
                nonlocal calls
                calls += 1
                beta = step * (2 * j + 1 - size)
                if n == 2:
                    return 0 if beta <= difference else 1
                if safe:
                    offset = shared_offset if shared_offset is not None else beta * sites
                    return int(np.argmax(base + offset))
                return max(range(n), key=lambda i: base[i] + beta * i)

            if mode == "shared":
                action, depth, prefix = score(shared), cap, shared
            elif mode == "eager":
                prefix = source.getrandbits(cap)
                action, depth = score(prefix), cap
            else:
                action, depth, prefix = sample_cell(cap, source, score)
        actions.append(action)
        if mode != "shared":
            trace.append({"depth": depth, "prefix": prefix, "action": action})
        if n == 2:
            cumulative[0] += int(row[0])
            cumulative[1] += int(row[1])
        else:
            cumulative += row
    packet = pack_actions(actions, n)
    return {
        "protocol": "uniform-midpoint-scalar-fpl-v1",
        "mode": mode,
        "eta": str(eta),
        "cap": cap,
        "seed": seed,
        "shared_prefix": shared,
        "trace": trace,
        "action_packet_hex": packet.hex(),
        "action_packet_bits": 8 * len(packet),
        "requested_bits": source.requested,
        "generated_bits": source.generated,
        "unused_generated_bits": source.generated - source.requested,
        "score_evaluations": calls,
        "direct_cdf_counts": horizon if mode == "binary" else 0,
        "numpy_int64_scores": n != 2 and safe,
        "score_integer_bound_bits": bound.bit_length(),
    }
