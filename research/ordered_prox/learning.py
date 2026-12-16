"""Finite-randomness scalar logistic FPL on a uniform ordered action grid.

The actor uses checked int64 arithmetic and a dyadic perturbation table. Table
discovery and independent exact verification are separate from online work.
This is a research specialization of classical FPL, not a priority claim.
"""

from __future__ import annotations

import base64
import hashlib
import math
import random
import struct
import zlib
from fractions import Fraction as Q

import numpy as np
from codec import logistic_interval
from prox import round_logit


def log_interval(value: Q, order: int) -> tuple[Q, Q]:
    """Enclose a positive rational logarithm using the atanh series."""
    if value <= 0 or order < 1:
        raise ValueError("positive value and positive series order required")
    k = value.numerator.bit_length() - value.denominator.bit_length()
    power = Q(2**k) if k >= 0 else Q(1, 2**-k)
    if value < power:
        k -= 1
        power /= 2
    reduced = value / power

    def series(y: Q) -> tuple[Q, Q]:
        lower = 2 * sum((y ** (2 * j + 1) / (2 * j + 1) for j in range(order)), Q(0))
        tail = 2 * y ** (2 * order + 1) / ((2 * order + 1) * (1 - y * y))
        return lower, lower + tail

    a, b = series((reduced - 1) / (reduced + 1))
    c, d = series(Q(1, 3))
    return (a + k * c, b + k * d) if k >= 0 else (a + k * d, b + k * c)


def quantile_entry(bits: int, j: int) -> tuple[int, int]:
    """Evaluate one certified entry of an implicit dyadic logistic table.

    The entry formula is the same as the literal table. Its computation uses
    no array with 2^bits entries. The returned integer has denominator 2^(bits+10).
    """
    if type(bits) is not int or not 0 <= bits <= 32 or type(j) is not int or not 0 <= j < 2**bits:
        raise ValueError("invalid implicit-table index or precision")
    m, precision = 2**bits, bits + 10
    odds = Q(2 * j + 1, 2 * m - 2 * j - 1)
    order = 4
    lo, hi = log_interval(odds, order)
    while hi - lo > Q(1, 2 ** (precision + 2)):
        order += 2
        lo, hi = log_interval(odds, order)
    z = round_logit((lo + hi) / 2, precision)
    witness = 8 if z else 0
    while True:
        a, b = logistic_interval(z, witness)
        midpoint = Q(2 * j + 1, 2 * m)
        if max(abs(a - midpoint), abs(b - midpoint)) <= Q(1, 256 * m):
            break
        witness += 4
        if witness > 256:
            raise ArithmeticError("CDF witness limit exceeded")
    return int(z * 2**precision), witness


def build_table(bits: int) -> dict:
    """Construct the literal table, retaining its original practical size limit."""
    if type(bits) is not int or not 0 <= bits <= 12:
        raise ValueError("supported literal-table random-bit count is 0..12")
    m, precision = 2**bits, bits + 10
    entries = [quantile_entry(bits, j) for j in range(m)]
    return {
        "random_bits": bits,
        "precision": precision,
        "dyadic_numerators": [k for k, _ in entries],
        "sigmoid_orders": [order for _, order in entries],
        "cdf_discrepancy_bound": str(Q(129, 256 * m)),
    }


def make_losses(kind: str, n: int, horizon: int, seed: int, scale: int = 16) -> np.ndarray:
    """Generate bounded 1-Lipschitz losses in units 1/(scale*(n-1))."""
    if n < 2 or scale * (n - 1) > 65535 or horizon < 1:
        raise ValueError("unsupported workload dimensions")
    rng = random.Random(seed)
    rows = []
    for t in range(horizon):
        if kind in ("alternating_linear", "alternating_reverse"):
            phase = int(kind == "alternating_reverse")
            row = [scale * (i if (t + phase) % 2 == 0 else n - 1 - i) for i in range(n)]
        elif kind == "moving_absolute":
            center = int((n - 1) * (0.5 + 0.3 * math.sin(t / 19 + seed)))
            row = [scale * abs(i - center) for i in range(n)]
        elif kind == "nonconvex_wells":
            a, b = (n - 1) // 4, 3 * (n - 1) // 4
            bias_a, bias_b = (rng.randrange(scale * (n - 1) // 4 + 1) for _ in range(2))
            row = [min(scale * abs(i - a) + bias_a, scale * abs(i - b) + bias_b) for i in range(n)]
        elif kind == "rough_lipschitz":
            row = [0]
            for _ in range(n - 1):
                row.append(row[-1] + rng.choice((-scale, scale)))
            minimum = min(row)
            row = [x - minimum for x in row]
        else:
            raise ValueError("unknown workload")
        rows.append(row)
    return np.array(rows, dtype=np.uint16)


def loss_blob(losses: np.ndarray) -> dict:
    """Retain complete input bytes, not just a generator seed."""
    raw = losses.astype(">u2").tobytes()
    return {
        "losses_u16be_zlib_base64": base64.b64encode(zlib.compress(raw)).decode(),
        "losses_sha256": hashlib.sha256(raw).hexdigest(),
        "horizon": int(losses.shape[0]),
        "actions": int(losses.shape[1]),
    }


def pack_actions(actions: list[int], n: int) -> bytes:
    """A complete action transcript: grid header, u16 decisions, checksum.

    Each online decision occupies two bytes. The fixed uniform unit grid is
    defined by its count in the header; an arbitrary shared site array is absent.
    Lower-level transport framing and feedback transport are separate channels.
    """
    if not 2 <= n <= 65536 or any(type(a) is not int or not 0 <= a < n for a in actions):
        raise ValueError("invalid action transcript")
    payload = struct.pack(">4sII", b"ODAL", n, len(actions))
    payload += struct.pack(f">{len(actions)}H", *actions)
    return payload + hashlib.sha256(payload).digest()


def run_scalar(losses: np.ndarray, scale: int, eta: Q, table: dict, seed: int) -> dict:
    """Run exact integer action selection, with no exponential in the online loop."""
    horizon, n = losses.shape
    if eta <= 0 or eta.denominator & (eta.denominator - 1):
        raise ValueError("positive dyadic learning rate required")
    if losses.min() < 0 or int(losses.max()) > scale * (n - 1):
        raise ValueError("loss outside the declared range")
    p = table["precision"]
    d = eta.denominator.bit_length() - 1
    exponent = max(p, d)
    coefficient = eta.numerator * 2 ** (exponent - d)
    zscale = scale * 2 ** (exponent - p)
    numerators = table["dyadic_numerators"]
    bound = coefficient * horizon * scale * (n - 1) + max(map(abs, numerators)) * zscale * (n - 1)
    if bound > np.iinfo(np.int64).max:
        raise OverflowError("exact int64 action selection would overflow")
    cumulative = np.zeros(n, dtype=np.int64)
    sites = np.arange(n, dtype=np.int64)
    table_array = np.array(numerators, dtype=np.int64)
    rng = random.Random(seed)
    choices, draws = [], []
    for loss in losses:
        j = rng.getrandbits(table["random_bits"])
        scores = -coefficient * cumulative + (int(table_array[j]) * zscale) * sites
        choices.append(int(np.argmax(scores)))
        draws.append(j)
        cumulative += loss
    raw = pack_actions(choices, n)
    return {
        "eta": str(eta),
        "draws": draws,
        "actions": choices,
        "action_packet_hex": raw.hex(),
        "action_packet_bits": len(raw) * 8,
        "online_random_bits": horizon * table["random_bits"],
        "state_array_bytes": 24 * n + 8 * len(numerators),
    }
