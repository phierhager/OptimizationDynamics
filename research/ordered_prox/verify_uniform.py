"""Independent integer/hull audit of uniform-midpoint optimization policies.

No numerical actor, NumPy or transcendental arithmetic is imported. CDF
counts are checked against adjacent exact atoms. Trace checks prove whole
prefix purity and, when requested, that the preceding prefix was impure.
"""

from __future__ import annotations

import hashlib
import json
import math
import random
import statistics
import struct
import sys
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from verify_learning import decode_losses, lower_hull


def count_at(r: Q, cap: int) -> int:
    """Return a count and certify it by the adjacent atoms, including equality."""
    size = 2**cap
    k = max(0, min(size, (size * r.numerator + (size + 1) * r.denominator) // (2 * r.denominator)))
    if k and (2 * k - 1 - size) * r.denominator > size * r.numerator:
        raise ArithmeticError("count includes an atom above the threshold")
    if k < size and size * r.numerator >= (2 * k + 1 - size) * r.denominator:
        raise ArithmeticError("count excludes an atom at or below the threshold")
    return k


def validate_input(data: dict) -> list[list[int]]:
    """Check the supported bounded integer input domain."""
    losses = decode_losses(data)
    scale, n = data["scale"], data["actions"]
    if type(scale) is not int or scale <= 0:
        raise ValueError("positive integer scale required")
    if any(v > min(65535, scale * (n - 1)) for row in losses for v in row):
        raise ValueError("loss outside declared range")
    return losses


def verify(data: dict, actor: dict) -> dict:
    """Verify every action and all finite completions of its recorded prefix."""
    losses = validate_input(data)
    n, horizon, scale = data["actions"], data["horizon"], data["scale"]
    cap, eta, mode = actor["cap"], Q(actor["eta"]), actor["mode"]
    if (
        actor["protocol"] != "uniform-midpoint-scalar-fpl-v1"
        or type(cap) is not int
        or not 0 <= cap <= 24
        or eta <= 0
        or mode not in ("eager", "shared", "cell", "binary")
        or (mode == "binary" and n != 2)
    ):
        raise ValueError("invalid uniform policy")
    raw = bytes.fromhex(actor["action_packet_hex"])
    if len(raw) != 44 + 2 * horizon or actor["action_packet_bits"] != len(raw) * 8:
        raise ValueError("invalid uniform action length")
    payload, checksum = raw[:-32], raw[-32:]
    if hashlib.sha256(payload).digest() != checksum or struct.unpack(">4sII", payload[:12]) != (
        b"ODAL",
        n,
        horizon,
    ):
        raise ValueError("invalid uniform action packet")
    actions = struct.unpack(f">{horizon}H", payload[12:])
    if any(a >= n for a in actions):
        raise ValueError("uniform action outside its grid")
    if len(actor["trace"]) != (0 if mode == "shared" else horizon):
        raise ValueError("incorrect uniform trace length")
    if mode != "shared" and actor["shared_prefix"] is not None:
        raise ValueError("fresh policy carried a shared scalar")
    rng, stream, used, calls = random.Random(actor["seed"]), "", 0, 0

    def consume(depth: int, prefix: int) -> None:
        nonlocal stream, used
        if type(depth) is not int or not 0 <= depth <= cap or type(prefix) is not int:
            raise ValueError("invalid uniform prefix")
        if not 0 <= prefix < 2**depth:
            raise ValueError("uniform prefix outside its range")
        while len(stream) < depth:
            stream += format(rng.getrandbits(64), "064b")
        if prefix != (int(stream[:depth], 2) if depth else 0):
            raise ValueError("uniform prefix does not match the seed")
        stream = stream[depth:]
        used += depth

    if mode == "shared":
        consume(cap, actor["shared_prefix"])
    size, cumulative, realized = 2**cap, [0] * n, 0
    common = math.lcm(eta.denominator, size)
    alpha, step = eta.numerator * (common // eta.denominator), scale * (common // size)
    for row, action, t in zip(losses, actions, range(horizon), strict=True):
        if mode == "shared":
            depth, prefix = cap, actor["shared_prefix"]
        else:
            record = actor["trace"][t]
            depth, prefix = record["depth"], record["prefix"]
            consume(depth, prefix)
            if record["action"] != action or (mode == "eager" and depth != cap):
                raise ValueError("uniform action or eager depth mismatch")
        first = prefix << (cap - depth)
        last = ((prefix + 1) << (cap - depth)) - 1

        def wins(index: int, action=action, cumulative=cumulative) -> bool:
            beta = step * (2 * index + 1 - size)
            selected = -alpha * cumulative[action] + beta * action
            return all(
                selected > -alpha * total + beta * i
                if i < action
                else selected >= -alpha * total + beta * i
                for i, total in enumerate(cumulative)
            )

        if not wins(first) or not wins(last):
            raise ValueError("uniform prefix is not pure with the exact tie rule")
        if mode in ("cell", "binary") and depth:
            parent = prefix // 2
            a, b = parent << (cap - depth + 1), ((parent + 1) << (cap - depth + 1)) - 1
            if wins(a) and wins(b):
                raise ValueError("uniform prefix is not the first pure prefix")
        calls += (
            (2 * (depth + 1) - int(depth == cap))
            if mode == "cell"
            else int(mode in ("eager", "shared"))
        )
        realized += row[action]
        cumulative = [a + b for a, b in zip(cumulative, row, strict=True)]
    generated = 64 * ((used + 63) // 64)
    bound = abs(alpha) * horizon * min(65535, scale * (n - 1))
    bound += step * (size - 1) * (n - 1)
    safe = max(bound, abs(alpha), step * (size - 1)) <= 2**63 - 1
    if (
        actor["requested_bits"],
        actor["generated_bits"],
        actor["unused_generated_bits"],
        actor["score_evaluations"],
        actor["direct_cdf_counts"],
        actor["numpy_int64_scores"],
        actor["score_integer_bound_bits"],
    ) != (
        used,
        generated,
        generated - used,
        calls,
        horizon if mode == "binary" else 0,
        n != 2 and safe,
        bound.bit_length(),
    ):
        raise ValueError("incorrect uniform resource counters")
    return {
        "all_uniform_prefixes_certified": True,
        "first_pure_prefixes": mode in ("cell", "binary"),
        "requested_bits": used,
        "generated_bits": generated,
        "realized_regret_exact": str(Q(realized - min(cumulative), scale * (n - 1))),
    }


def expected_policy(data: dict, eta: Q, cap: int) -> dict:
    """Exactly integrate the whole implicit law and its optimal prefix depths."""
    losses = validate_input(data)
    n, scale, size = data["actions"], data["scale"], 2**cap
    cumulative = [0] * n
    expected_numerator = bit_numerator = energy_integer = variation_integer = max_support = 0
    for row in losses:
        if any(abs(a - b) > scale for a, b in pairwise(row)):
            raise ValueError("the benchmark's unit-Lipschitz loss premise fails")
        hull = lower_hull(cumulative)
        counts = (
            [0]
            + [
                count_at(eta * Q(cumulative[b] - cumulative[a], scale * (b - a)), cap)
                for a, b in pairwise(hull)
            ]
            + [size]
        )
        if any(a > b for a, b in pairwise(counts)):
            raise ValueError("uniform hull CDF counts are not ordered")
        expected_numerator += sum(
            (b - a) * row[i] for i, a, b in zip(hull, counts[:-1], counts[1:], strict=True)
        )
        support = sum(b > a for a, b in pairwise(counts))
        max_support = max(max_support, support)
        boundaries = {k for k in counts if 0 < k < size}
        for depth in range(cap):
            width = 2 ** (cap - depth)
            bad = len({k // width for k in boundaries if k % width})
            bit_numerator += bad * width
        energy_integer += sum((a - b) ** 2 for a, b in pairwise(row))
        variation_integer += sum(abs(a - b) for a, b in pairwise(row))
        cumulative = [a + b for a, b in zip(cumulative, row, strict=True)]
    denominator = scale * (n - 1)
    regret = Q(expected_numerator - size * min(cumulative), size * denominator)
    energy = Q(energy_integer, scale**2 * (n - 1))
    variation = Q(variation_integer, denominator)
    bound = 1 / (4 * eta) + eta * energy / 4 + variation / (2 * size)
    if regret > bound:
        raise ValueError("exact uniform expectation violates the written spatial-energy bound")
    return {
        "expected_regret_exact": str(regret),
        "regret_bound_rational": str(bound),
        "spatial_energy": str(energy),
        "total_spatial_variation": str(variation),
        "cdf_discrepancy_bound": str(Q(1, 2 * size)),
        "max_active_support": max_support,
        "optimal_prefix_expected_total_bits": str(Q(bit_numerator, size)),
    }


def resource_contract(mode: str, data: dict, cap: int, expected: dict) -> dict:
    """Keep the finite policy, expected request cost and word padding distinct."""
    return {
        "quantile_cap": cap,
        "eager_total_bits": cap * data["horizon"],
        "one_time_total_bits": cap,
        "first_pure_prefix_expected_total_bits": expected["optimal_prefix_expected_total_bits"],
        "per_trace_generated_padding_at_most": 63,
        "actual_sampling_mode": mode,
    }


def verify_case(case: dict, cap: int) -> dict:
    """Reconstruct both policies; compare expected accuracy before comparing cost."""
    from verify_hybrid import cutoff_bounds, geometry_bounds
    from verify_lazy import expected_regret_interval
    from verify_lazy import verify as verify_fresh
    from verify_mpfr import check_cold, duration
    from verify_shared import verify as verify_one_time

    data = case["input"]
    eta = Q(case["uniform_eta"])
    if eta.numerator != 1 or eta.denominator != 2 ** (
        ((data["horizon"] - 1).bit_length() + 1) // 2
    ):
        raise ValueError("uniform rate was not the public horizon rule")
    uniform = expected_policy(data, eta, cap)
    logistic = expected_regret_interval(data, Q(case["eta"]), cap, include_geometry=True)
    if uniform != case["uniform_policy"] or logistic != case["logistic_policy"]:
        raise ValueError("incorrect independently reconstructed expected accuracy")
    required = {
        "logistic_eager",
        "logistic_lazy",
        "logistic_shared",
        "uniform_eager",
        "uniform_cell",
        "uniform_shared",
    }
    if data["actions"] == 2:
        required.add("uniform_binary")
    if set(case["methods"]) != required:
        raise ValueError("missing or extra comparison methods")
    for name, row in case["methods"].items():
        actor = row["actor"]
        is_uniform = name.startswith("uniform_")
        rate = case["uniform_eta"] if is_uniform else case["eta"]
        if (actor["cap"], actor["seed"], actor["eta"]) != (cap, case["action_seed"], rate):
            raise ValueError("inconsistent comparison parameters")
        if is_uniform:
            mode = name.removeprefix("uniform_")
            if actor["mode"] != mode:
                raise ValueError("incorrect uniform comparison mode")
            expected = uniform
            budgets = resource_contract(mode, data, cap, expected)
            audit = verify(data, actor)
        else:
            expected = logistic
            if actor["arithmetic"] != "mpfr":
                raise ValueError("logistic baseline did not use MPFR")
            if name == "logistic_shared":
                audit = verify_one_time(data, actor)
                budgets = {
                    "requested_total": cap,
                    "generated_total": 64,
                    "quantile_certificates": 1,
                }
            else:
                lazy = name == "logistic_lazy"
                if (actor["lazy"], actor["rounded_comparisons"], actor["cutoff"]) != (
                    lazy,
                    False,
                    cap if lazy else 0,
                ):
                    raise ValueError("incorrect fresh logistic comparison mode")
                audit = verify_fresh(data, actor)
                cutoff = cap if lazy else 0
                budgets = {
                    "support": cutoff_bounds(cap, cutoff, expected["max_active_support"]),
                    "geometry": geometry_bounds(cap, cutoff, expected["round_geometry"]),
                }
        if row["audit"] != audit:
            raise ValueError("incorrect comparison trace audit")
        for prefix in ("online", "verified_pipeline"):
            runs = row[f"{prefix}_seconds_runs3"]
            if (
                len(runs) != 3
                or not all(duration(v) for v in runs)
                or statistics.median(runs) != row[f"{prefix}_seconds_median3"]
            ):
                raise ValueError("incorrect comparison timing summary")
        jobs = row["cold_runs3"]
        if len(jobs) != 3:
            raise ValueError("three complete fresh-process jobs required")
        for job in jobs:
            check_cold(data, actor, audit, expected, budgets, job["worker"], job["wall_seconds"])
        if (
            statistics.median(j["wall_seconds"] for j in jobs)
            != row["cold_complete_job_seconds_median3"]
        ):
            raise ValueError("incorrect complete-process median")
    if data["actions"] == 2:
        a = case["methods"]["uniform_cell"]["actor"]
        b = case["methods"]["uniform_binary"]["actor"]
        if a["trace"] != b["trace"] or a["action_packet_hex"] != b["action_packet_hex"]:
            raise ValueError("binary count sampling changed the exact finite policy path")
        if Q(uniform["optimal_prefix_expected_total_bits"]) >= 2 * data["horizon"]:
            raise ValueError("binary prefix request bound failed")
    lower, upper = Q(logistic["expected_regret_lower"]), Q(logistic["expected_regret_upper"])
    regret = Q(uniform["expected_regret_exact"])
    return {
        "uniform_expected_regret": str(regret),
        "logistic_expected_regret_interval": [str(lower), str(upper)],
        "uniform_no_worse_expected_accuracy_certified": regret <= lower,
        "uniform_expected_total_prefix_bits": uniform["optimal_prefix_expected_total_bits"],
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(case["name"], json.dumps(verify_case(case, artifact["cap"]), sort_keys=True))
