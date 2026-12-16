"""Independent exact audit of scalar-perturbation learning, using no NumPy.

The actor scans integer scores. This verifier instead builds and checks the
lower convex hull and assigns ordered perturbations by exact crossings. It
computes the expected loss over every finite random state, not a Monte Carlo
estimate. CDF witnesses reuse the earlier independent Taylor checker.
"""

from __future__ import annotations

import base64
import hashlib
import json
import struct
import sys
import zlib
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from verify_codec import interval


def verify_table(table: dict) -> tuple[tuple[Q, ...], Q]:
    """Bound the entire CDF, including both sides of every atom."""
    bits, p = table["random_bits"], table["precision"]
    if type(bits) is not int or not 0 <= bits <= 12 or type(p) is not int or not 0 <= p <= 64:
        raise ValueError("invalid perturbation table dimensions")
    m = 2**bits
    nums, orders = table["dyadic_numerators"], table["sigmoid_orders"]
    if len(nums) != m or len(orders) != m or any(type(k) is not int for k in nums):
        raise ValueError("invalid table arrays")
    values = tuple(Q(k, 2**p) for k in nums)
    if any(a >= b for a, b in pairwise(values)):
        raise ValueError("perturbations must be strictly ordered")
    target = Q(129, 256 * m)
    if Q(table["cdf_discrepancy_bound"]) != target:
        raise ValueError("invalid target discrepancy")
    for j, (z, order) in enumerate(zip(values, orders, strict=True)):
        lo, hi = interval(z, order)
        if max(hi - Q(j, m), Q(j + 1, m) - lo) > target:
            raise ValueError("table CDF discrepancy exceeds its certificate")
    return values, target


def decode_losses(data: dict) -> list[list[int]]:
    """Decode the complete independently retained loss matrix."""
    n, horizon = data["actions"], data["horizon"]
    if (
        type(n) is not int
        or type(horizon) is not int
        or not 2 <= n <= 4096
        or not 1 <= horizon <= 4096
    ):
        raise ValueError("invalid loss dimensions")
    raw = zlib.decompress(base64.b64decode(data["losses_u16be_zlib_base64"], validate=True))
    if len(raw) != 2 * n * horizon or hashlib.sha256(raw).hexdigest() != data["losses_sha256"]:
        raise ValueError("input bytes do not match their dimensions/digest")
    flat = struct.unpack(f">{n * horizon}H", raw)
    return [list(flat[t * n : (t + 1) * n]) for t in range(horizon)]


def lower_hull(values: list[int]) -> list[int]:
    """Build the lower hull, then check every chord against every covered site."""
    hull: list[int] = []
    for i, value in enumerate(values):
        while len(hull) >= 2:
            a, b = hull[-2:]
            if (values[b] - values[a]) * (i - b) < (value - values[b]) * (b - a):
                break
            hull.pop()
        hull.append(i)
    if hull[0] != 0 or hull[-1] != len(values) - 1 or any(a >= b for a, b in pairwise(hull)):
        raise ArithmeticError("incomplete lower-hull partition")
    for a, b, c in zip(hull, hull[1:], hull[2:], strict=False):
        if (values[b] - values[a]) * (c - b) >= (values[c] - values[b]) * (b - a):
            raise ArithmeticError("lower-hull slopes are not strictly increasing")
    for a, b in pairwise(hull):
        if any(
            (values[i] - values[a]) * (b - a) < (values[b] - values[a]) * (i - a)
            for i in range(a, b + 1)
        ):
            raise ArithmeticError("invalid lower-hull chord")
    return hull


def decisions(cumulative: list[int], eta: Q, scale: int, perturbations: tuple[Q, ...]) -> list[int]:
    """Use exact hull crossings; ties choose the lowest original action index."""
    hull = lower_hull(cumulative)
    thresholds = [
        eta * Q(cumulative[b] - cumulative[a], scale * (b - a)) for a, b in pairwise(hull)
    ]
    result, active = [], 0
    for z in perturbations:
        while active < len(thresholds) and z > thresholds[active]:
            active += 1
        result.append(hull[active])
    return result


def audit(data: dict, actor: dict, table: dict) -> dict:
    """Exactly evaluate a complete finite policy and its realized action stream."""
    perturbations, discrepancy = verify_table(table)
    losses = decode_losses(data)
    n, horizon, scale = data["actions"], data["horizon"], data["scale"]
    if type(scale) is not int or scale <= 0:
        raise ValueError("invalid loss scale")
    eta = Q(actor["eta"])
    if eta <= 0 or eta.denominator & (eta.denominator - 1):
        raise ValueError("invalid dyadic learning rate")
    precision = table["precision"]
    eta_power = eta.denominator.bit_length() - 1
    exponent = max(precision, eta_power)
    coefficient = eta.numerator * 2 ** (exponent - eta_power)
    zscale = scale * 2 ** (exponent - precision)
    integer_bound = coefficient * horizon * scale * (n - 1)
    integer_bound += max(map(abs, table["dyadic_numerators"])) * zscale * (n - 1)
    if integer_bound > 2**63 - 1:
        raise ValueError("unseen random draws could overflow the actor's int64 arithmetic")
    if len(actor["draws"]) != horizon or len(actor["actions"]) != horizon:
        raise ValueError("incomplete actor record")
    cumulative = [0] * n
    expected_numerator = realized_numerator = energy_integer = variation_integer = 0
    m = len(perturbations)
    for t, loss in enumerate(losses):
        if any(not 0 <= g <= scale * (n - 1) for g in loss) or any(
            abs(b - a) > scale for a, b in pairwise(loss)
        ):
            raise ValueError("loss is not bounded 1-Lipschitz")
        policy = decisions(cumulative, eta, scale, perturbations)
        j, a = actor["draws"][t], actor["actions"][t]
        if type(j) is not int or not 0 <= j < m or type(a) is not int or a != policy[j]:
            raise ValueError("recorded action is not the exact scalar FPL decision")
        expected_numerator += sum(loss[a] for a in policy)
        realized_numerator += loss[a]
        energy_integer += sum((b - a) ** 2 for a, b in pairwise(loss))
        variation_integer += sum(abs(b - a) for a, b in pairwise(loss))
        cumulative = [a + b for a, b in zip(cumulative, loss, strict=True)]
    denominator = scale * (n - 1)
    expected_regret = Q(expected_numerator, m * denominator) - Q(min(cumulative), denominator)
    realized_regret = Q(realized_numerator - min(cumulative), denominator)
    energy = Q(energy_integer, scale**2 * (n - 1))
    variation = Q(variation_integer, denominator)
    bound = Q(7, 10) / eta + eta * energy / 8 + discrepancy * variation
    if expected_regret > bound:
        raise ValueError("observed expected regret exceeds the written theorem's bound")
    raw = bytes.fromhex(actor["action_packet_hex"])
    payload, checksum = raw[:-32], raw[-32:]
    if len(raw) != 44 + 2 * horizon or hashlib.sha256(payload).digest() != checksum:
        raise ValueError("invalid action transcript checksum/length")
    magic, packet_n, packet_t = struct.unpack(">4sII", payload[:12])
    encoded_actions = list(struct.unpack(f">{horizon}H", payload[12:]))
    if (magic, packet_n, packet_t) != (b"ODAL", n, horizon) or encoded_actions != actor["actions"]:
        raise ValueError("action packet does not match the trajectory")
    if (
        actor["action_packet_bits"] != len(raw) * 8
        or actor["online_random_bits"] != horizon * table["random_bits"]
    ):
        raise ValueError("invalid wire/randomness accounting")
    if actor["state_array_bytes"] != 24 * n + 8 * m:
        raise ValueError("invalid logical resident array accounting")
    return {
        "expected_regret_exact": str(expected_regret),
        "realized_regret_exact": str(realized_regret),
        "regret_bound_rational": str(bound),
        "spatial_energy": str(energy),
        "total_spatial_variation": str(variation),
        "policy_discrepancy": str(discrepancy),
        "all_actions_verified": True,
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        result = audit(case["input"], case["scalar"]["actor"], artifact["table"])
        if result != case["scalar"]["audit"]:
            raise ValueError("saved audit mismatch")
        print(case["name"], json.dumps(result, sort_keys=True))
