"""One-time scalar FPL for oblivious full-information loss sequences.

A single canonical quantile is certified in the header and reused. This is
an established FPL baseline, not a new sampling algorithm. Expected regret
agrees with fresh draws only when the input is independent of the draw.
"""

from __future__ import annotations

import math
from fractions import Fraction as Q

import numpy as np
from lazy_learning import BitReservoir, stats_init
from learning import pack_actions


def run_shared(
    losses: np.ndarray, scale: int, eta: Q, cap: int, seed: int, *, arithmetic: str = "mpfr"
) -> dict:
    """Draw once, prepare exact score coefficients once, and reuse them."""
    if losses.ndim != 2 or losses.dtype.kind not in "iu":
        raise ValueError("a two-dimensional integer loss array is required")
    horizon, n = losses.shape
    if (
        type(scale) is not int
        or scale <= 0
        or type(cap) is not int
        or not 1 <= cap <= 24
        or eta <= 0
        or not 1 <= horizon <= 4096
        or not 2 <= n <= 4096
        or arithmetic not in ("dyadic", "mpfr")
    ):
        raise ValueError("invalid shared-draw dimensions, rate, cap, or arithmetic")
    loss_limit = min(65535, scale * (n - 1))
    if int(losses.min()) < 0 or int(losses.max()) > loss_limit:
        raise ValueError("loss outside declared range")
    if losses.dtype.kind == "u" and losses.dtype.itemsize == 8:
        losses = losses.astype(np.int64)
    source, stats = BitReservoir(seed), stats_init()
    j = source.getrandbits(cap)
    if arithmetic == "mpfr":
        import mpfr_math

        numerator, witness = mpfr_math.quantile_entry(cap, j, backend="mpfr", stats=stats)
    else:
        import dyadic_math

        numerator, witness = dyadic_math.quantile_entry(cap, j, stats=stats)
    stats["quantile_evaluations"] = 1
    common = math.lcm(eta.denominator, 2 ** (cap + 10))
    alpha = eta.numerator * (common // eta.denominator)
    beta = numerator * scale * (common // 2 ** (cap + 10))
    bound = abs(alpha) * horizon * loss_limit + abs(beta) * (n - 1)
    safe = max(bound, abs(alpha), abs(beta)) <= np.iinfo(np.int64).max
    offset = beta * np.arange(n, dtype=np.int64) if safe else [beta * i for i in range(n)]
    cumulative = np.zeros(n, dtype=np.int64)
    actions = []
    for row in losses:
        if safe:
            action = int(np.argmax(offset - alpha * cumulative))
        else:
            stats["bigint_argmax_fallbacks"] += 1
            action = max(range(n), key=lambda i: offset[i] - alpha * int(cumulative[i]))
        actions.append(action)
        cumulative += row
    packet = pack_actions(actions, n)
    return {
        "protocol": "one-time-canonical-scalar-fpl-v1",
        "eta": str(eta),
        "cap": cap,
        "seed": seed,
        "arithmetic": arithmetic,
        "quantile": {"prefix": j, "numerator": numerator} | witness,
        "action_packet_hex": packet.hex(),
        "action_packet_bits": len(packet) * 8,
        "requested_bits": source.requested,
        "generated_bits": source.generated,
        "unused_generated_bits": source.generated - source.requested,
        "stats": stats,
    }
