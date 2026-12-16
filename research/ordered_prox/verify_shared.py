"""Standard-library audit of a one-time perturbation and its complete path.

No actor, NumPy, GMP, or MPFR imports. The quantile is reconstructed once;
every action is checked by exact integer comparisons, including tie order.
Timing and RSS remain observations rather than mathematical certificates.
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
from pathlib import Path

from verify_hybrid import cutoff_bounds, geometry_bounds
from verify_lazy import canonical_numerator, cdf_enclosure, expected_regret_interval
from verify_learning import decode_losses
from verify_mpfr import check_cold, duration


def verify(data: dict, actor: dict) -> dict:
    """Check the shared-draw protocol without interpreting it as fresh draws."""
    losses = decode_losses(data)
    n, horizon, scale = data["actions"], data["horizon"], data["scale"]
    cap, eta = actor["cap"], Q(actor["eta"])
    if type(scale) is not int or scale <= 0:
        raise ValueError("invalid shared input loss scale or range")
    loss_limit = min(65535, scale * (n - 1))
    if any(value > loss_limit for row in losses for value in row):
        raise ValueError("invalid shared input loss scale or range")
    if (
        actor["protocol"] != "one-time-canonical-scalar-fpl-v1"
        or type(cap) is not int
        or not 1 <= cap <= 24
        or eta <= 0
        or actor["arithmetic"] not in ("dyadic", "mpfr")
    ):
        raise ValueError("invalid shared-draw protocol")
    quantile = actor["quantile"]
    j, numerator = quantile["prefix"], quantile["numerator"]
    if type(j) is not int or not 0 <= j < 2**cap or type(numerator) is not int:
        raise ValueError("invalid shared quantile")
    if j != random.Random(actor["seed"]).getrandbits(64) >> (64 - cap):
        raise ValueError("shared quantile does not match the recorded seed")
    if numerator != canonical_numerator(cap, j, quantile.get("log_order")):
        raise ValueError("shared quantile is not the canonical coordinate")
    z = Q(numerator, 2 ** (cap + 10))
    lo, hi = cdf_enclosure(z, quantile)
    midpoint, radius = Q(2 * j + 1, 2 ** (cap + 1)), Q(1, 256 * 2**cap)
    if max(abs(lo - midpoint), abs(hi - midpoint)) > radius:
        raise ValueError("shared quantile is outside its CDF radius")
    if (
        actor["requested_bits"],
        actor["generated_bits"],
        actor["unused_generated_bits"],
    ) != (cap, 64, 64 - cap):
        raise ValueError("incorrect one-time randomness accounting")
    if actor["stats"]["quantile_evaluations"] != 1:
        raise ValueError("incorrect one-time quantile count")
    raw = bytes.fromhex(actor["action_packet_hex"])
    if len(raw) != 44 + 2 * horizon or actor["action_packet_bits"] != len(raw) * 8:
        raise ValueError("invalid shared action packet length")
    payload, checksum = raw[:-32], raw[-32:]
    if hashlib.sha256(payload).digest() != checksum:
        raise ValueError("invalid shared action packet digest")
    if struct.unpack(">4sII", payload[:12]) != (b"ODAL", n, horizon):
        raise ValueError("invalid shared action packet header")
    actions = struct.unpack(f">{horizon}H", payload[12:])
    if any(a >= n for a in actions):
        raise ValueError("shared action outside its grid")
    common = math.lcm(eta.denominator, z.denominator)
    alpha = eta.numerator * (common // eta.denominator)
    beta = z.numerator * scale * (common // z.denominator)
    cumulative, realized = [0] * n, 0
    for row, action in zip(losses, actions, strict=True):
        winner = beta * action - alpha * cumulative[action]
        for i, total in enumerate(cumulative):
            score = beta * i - alpha * total
            if score > winner or (score == winner and i < action):
                raise ValueError("shared action is not the exact score maximum")
        realized += row[action]
        cumulative = [a + b for a, b in zip(cumulative, row, strict=True)]
    return {
        "all_shared_actions_certified": True,
        "requested_bits": cap,
        "generated_bits": 64,
        "quantile_certificates": 1,
        "realized_regret_exact": str(Q(realized - min(cumulative), scale * (n - 1))),
        "same_oblivious_marginal_cap": cap,
    }


def verify_case(case: dict, cap: int) -> dict:
    """Audit the same expected-policy contract with two different couplings."""
    from verify_lazy import verify as verify_fresh

    expected = expected_regret_interval(case["input"], Q(case["eta"]), cap, include_geometry=True)
    if expected != case["expected_policy_interval"]:
        raise ValueError("incorrect shared/fresh common marginal-policy interval")
    for mode in ("fresh_eager", "fresh_lazy", "shared"):
        row = case["methods"][mode]
        actor = row["actor"]
        if (actor["cap"], actor["seed"], actor["eta"], actor["arithmetic"]) != (
            cap,
            case["action_seed"],
            case["eta"],
            "mpfr",
        ):
            raise ValueError("inconsistent shared comparison mode")
        if mode == "shared":
            audit = verify(case["input"], actor)
            budgets = {"requested_total": cap, "generated_total": 64, "quantile_certificates": 1}
        else:
            lazy = mode == "fresh_lazy"
            if (actor["lazy"], actor["rounded_comparisons"], actor["cutoff"]) != (
                lazy,
                False,
                cap if lazy else 0,
            ):
                raise ValueError("inconsistent fresh comparison mode")
            audit = verify_fresh(case["input"], actor)
            cutoff = cap if lazy else 0
            budgets = {
                "support": cutoff_bounds(cap, cutoff, expected["max_active_support"]),
                "geometry": geometry_bounds(cap, cutoff, expected["round_geometry"]),
            }
        if audit != row["audit"]:
            raise ValueError("incorrect shared comparison trace audit")
        for prefix in ("online", "verified_pipeline"):
            runs = row[f"{prefix}_seconds_runs3"]
            if (
                len(runs) != 3
                or not all(duration(v) for v in runs)
                or statistics.median(runs) != row[f"{prefix}_seconds_median3"]
            ):
                raise ValueError("incorrect shared comparison timing repetitions")
        jobs = row["cold_runs3"]
        if len(jobs) != 3:
            raise ValueError("three complete fresh-process jobs required")
        for job in jobs:
            check_cold(
                case["input"], actor, audit, expected, budgets, job["worker"], job["wall_seconds"]
            )
        if (
            statistics.median(job["wall_seconds"] for job in jobs)
            != row["cold_complete_job_seconds_median3"]
        ):
            raise ValueError("incorrect complete-process timing median")
    return {k: v for k, v in expected.items() if k != "round_geometry"}


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(case["name"], json.dumps(verify_case(case, artifact["cap"]), sort_keys=True))
