"""Independent exact certificates for lazy/implicit scalar-FPL action streams.

No actor, quantile generator, float hint, or NumPy is imported. Input decoding
and checked hull construction are reused from the earlier independent audit.
Only rational interval mathematics is shared with the earlier CDF verifier.
"""

from __future__ import annotations

import hashlib
import json
import random
import struct
import sys
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from verify_codec import interval
from verify_learning import decode_losses, lower_hull


def query_interval(r: Q, certificate: dict, depth: int) -> tuple[Q, Q]:
    """Check a rounded-query Lipschitz envelope or a direct exact-input query."""
    precision = certificate["precision"]
    query = r
    if precision is not None:
        numerator = certificate["numerator"]
        if type(precision) is not int or not 0 <= precision <= 42 or type(numerator) is not int:
            raise ValueError("invalid comparison-input rounding certificate")
        query = Q(numerator, 2**precision)
        if abs(query - r) > Q(1, 2 ** (precision + 1)):
            raise ValueError("comparison input exceeds the rounding radius")
    elif certificate["numerator"] is not None:
        raise ValueError("unused query numerator")
    a, b = interval(query, certificate["order"])
    radius = abs(query - r) / 4
    lo, hi = max(Q(0), a - radius), min(Q(1), b + radius)
    if hi - lo > Q(1, 64 * 2**depth):
        raise ValueError("CDF comparison is too imprecise at this depth")
    return lo, hi


def verify(data: dict, actor: dict) -> dict:
    """Validate every accepted prefix for all possible latent-word completions."""
    losses = decode_losses(data)
    n, horizon, scale = data["actions"], data["horizon"], data["scale"]
    cap, eta = actor["cap"], Q(actor["eta"])
    if (
        type(cap) is not int
        or not 1 <= cap <= 24
        or eta <= 0
        or type(scale) is not int
        or scale <= 0
    ):
        raise ValueError("invalid sampler parameters")
    if len(actor["trace"]) != horizon:
        raise ValueError("incomplete decision trace")
    cumulative = [0] * n
    rng, stream = random.Random(actor["seed"]), ""
    used = realized = deepest = 0
    actions = []
    for row, step in zip(losses, actor["trace"], strict=True):
        if any(not 0 <= g <= scale * (n - 1) for g in row) or any(
            abs(b - a) > scale for a, b in pairwise(row)
        ):
            raise ValueError("loss outside the declared Lipschitz input model")
        depth, prefix, action = step["depth"], step["prefix"], step["action"]
        if any(type(x) is not int for x in (depth, prefix, action)) or not 1 <= depth <= cap:
            raise ValueError("invalid prefix dimensions")
        if not 0 <= prefix < 2**depth or not 0 <= action < n:
            raise ValueError("invalid prefix or action")
        while len(stream) < depth:
            stream += format(rng.getrandbits(64), "064b")
        if prefix != int(stream[:depth], 2):
            raise ValueError("prefix does not match the recorded reservoir seed")
        stream = stream[depth:]
        used += depth
        deepest = max(deepest, depth)
        if step["kind"] == "cell":
            if not actor["lazy"]:
                raise ValueError("eager method emitted a prefix cell")
            low, high = Q(prefix, 2**depth), Q(prefix + 1, 2**depth)
            left, right = step["left"], step["right"]
            bound_left, bound_right = Q(0), Q(1)
            if action:
                if type(left) is not int or not 0 <= left < action:
                    raise ValueError("missing lower winning-region witness")
                numerator, denominator = cumulative[action] - cumulative[left], action - left
                if any(
                    (cumulative[action] - cumulative[i]) * denominator > numerator * (action - i)
                    for i in range(action)
                ):
                    raise ValueError("lower crossing is not an exact maximum")
                r = eta * Q(numerator, scale * denominator)
                _, bound_left = query_interval(r, step["left_query"], depth)
            elif left is not None or step["left_query"] is not None:
                raise ValueError("unexpected lower boundary")
            if action < n - 1:
                if type(right) is not int or not action < right < n:
                    raise ValueError("missing upper winning-region witness")
                numerator, denominator = cumulative[right] - cumulative[action], right - action
                if any(
                    (cumulative[i] - cumulative[action]) * denominator < numerator * (i - action)
                    for i in range(action + 1, n)
                ):
                    raise ValueError("upper crossing is not an exact minimum")
                r = eta * Q(numerator, scale * denominator)
                bound_right, _ = query_interval(r, step["right_query"], depth)
            elif right is not None or step["right_query"] is not None:
                raise ValueError("unexpected upper boundary")
            if low < bound_left or high > bound_right:
                raise ValueError("prefix is not certified pure")
        elif step["kind"] == "leaf":
            if depth != cap or type(step["numerator"]) is not int:
                raise ValueError("invalid capped leaf")
            z = Q(step["numerator"], 2 ** (cap + 10))
            a, b = interval(z, step["order"])
            mid = Q(2 * prefix + 1, 2 ** (cap + 1))
            if max(abs(a - mid), abs(b - mid)) > Q(1, 256 * 2**cap):
                raise ValueError("implicit quantile is outside its CDF radius")
            for i in range(n):
                difference = (action - i) * z - eta * Q(cumulative[action] - cumulative[i], scale)
                if difference < 0 or (i < action and difference == 0):
                    raise ValueError("capped leaf action is not the exact score maximum")
        else:
            raise ValueError("unknown certificate kind")
        actions.append(action)
        realized += row[action]
        cumulative = [a + b for a, b in zip(cumulative, row, strict=True)]
    generated = 64 * ((used + 63) // 64)
    if (
        actor["requested_bits"],
        actor["generated_bits"],
        actor["unused_generated_bits"],
        actor["max_depth"],
    ) != (used, generated, generated - used, deepest):
        raise ValueError("incorrect bit-resource accounting")
    if actor["literal_table_int64_bytes_calculated"] != 8 * 2**cap:
        raise ValueError("incorrect explicit-table size comparison")
    raw = bytes.fromhex(actor["action_packet_hex"])
    payload, checksum = raw[:-32], raw[-32:]
    if len(raw) != 44 + 2 * horizon or hashlib.sha256(payload).digest() != checksum:
        raise ValueError("invalid action transcript")
    if struct.unpack(">4sII", payload[:12]) != (b"ODAL", n, horizon):
        raise ValueError("invalid action header")
    if (
        list(struct.unpack(f">{horizon}H", payload[12:])) != actions
        or actor["action_packet_bits"] != len(raw) * 8
    ):
        raise ValueError("action packet mismatch")
    return {
        "all_prefixes_certified": True,
        "requested_bits": used,
        "generated_bits": generated,
        "realized_regret_exact": str(Q(realized - min(cumulative), scale * (n - 1))),
        "same_implicit_cap": cap,
    }


def expected_regret_interval(data: dict, eta: Q, cap: int) -> dict:
    """Bound the entire implicit policy's expectation without enumerating its table.

    Outward dyadic rounding prevents denominator growth in accumulated bounds.
    This is an interval audit using the proved discrepancy envelope, not exact
    enumeration of every finite law atom and not a Monte Carlo estimate.
    """
    losses = decode_losses(data)
    n, scale = data["actions"], data["scale"]
    cumulative = [0] * n
    precision, target = cap + 12, Q(1, 64 * 2**cap)
    factor = 2**precision
    m = 2**cap
    discrepancy, radius = Q(129, 256 * m), Q(1, 256 * m)
    lower = upper = Q(0)
    queries = 0
    ambiguous = 0
    max_support = 0
    for row in losses:
        hull = lower_hull(cumulative)
        max_support = max(max_support, len(hull))
        lrow = urow = Q(row[hull[-1]])
        for a, b in pairwise(hull):
            r = eta * Q(cumulative[b] - cumulative[a], scale * (b - a))
            order = 0 if not r else (-(cap + 8) if abs(r) >= cap + 8 else 8)
            while True:
                lo, hi = interval(r, order)
                if hi - lo <= target:
                    break
                order += 4
                if order > 256:
                    raise ArithmeticError("expected-policy interval limit exceeded")
            queries += 1
            lo = Q((lo * factor).__floor__(), factor)
            hi = Q((hi * factor).__ceil__(), factor)
            # Every table quantile has CDF within radius of its midpoint.
            # Count guaranteed/possible atoms directly; most crossings become
            # exact even though the full implicit table is never enumerated.
            count_lo = max(0, min(m, (m * (lo - radius) + Q(1, 2)).__floor__()))
            count_hi = max(0, min(m, (m * (hi + radius) + Q(1, 2)).__floor__()))
            if not 0 <= count_hi - count_lo <= 1:
                raise ArithmeticError("CDF count interval is wider than one atom")
            ambiguous += int(count_lo != count_hi)
            lo, hi = Q(count_lo, m), Q(count_hi, m)
            coefficient = row[a] - row[b]
            lrow += coefficient * (lo if coefficient >= 0 else hi)
            urow += coefficient * (hi if coefficient >= 0 else lo)
        lower += lrow
        upper += urow
        cumulative = [a + b for a, b in zip(cumulative, row, strict=True)]
    denominator = scale * (n - 1)
    return {
        "expected_regret_lower": str((lower - min(cumulative)) / denominator),
        "expected_regret_upper": str((upper - min(cumulative)) / denominator),
        "cdf_discrepancy_bound": str(discrepancy),
        "cdf_queries": queries,
        "max_active_support": max_support,
        "ambiguous_cdf_queries": ambiguous,
        "exact_finite_table_enumeration": False,
    }


def verify_case(case: dict, cap: int) -> dict:
    """Check shared policy parameters and summaries as well as actor certificates."""
    horizon = case["input"]["horizon"]
    for method, lazy, rounded in (
        ("eager", False, False),
        ("lazy_exact", True, False),
        ("lazy_rounded", True, True),
    ):
        result = case["methods"][method]
        actor = result["actor"]
        if (actor["cap"], Q(actor["eta"]), actor["lazy"], actor["rounded_comparisons"]) != (
            cap,
            Q(case["eta"]),
            lazy,
            rounded,
        ):
            raise ValueError("methods do not share the declared policy and modes")
        checked = verify(case["input"], actor)
        if checked != result["audit"]:
            raise ValueError("saved prefix audit mismatch")
        if result["mean_requested_bits_per_round"] != checked["requested_bits"] / horizon:
            raise ValueError("incorrect mean-bit summary")
    expected = expected_regret_interval(case["input"], Q(case["eta"]), cap)
    if expected != case["expected_policy_interval"]:
        raise ValueError("saved expected-policy interval mismatch")
    support = expected["max_active_support"]
    expected_bound = min(cap, (3 * (support - 1) - 1).bit_length() + 2)
    if case["expected_bit_bound_from_max_support"] != expected_bound:
        raise ValueError("incorrect support-based expected-bit bound")
    if case["common_feedback_input_bytes"] != 2 * horizon * case["input"]["actions"]:
        raise ValueError("incorrect common-feedback byte count")
    return expected


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        expected = verify_case(case, artifact["cap"])
        print(case["name"], json.dumps(expected, sort_keys=True))
