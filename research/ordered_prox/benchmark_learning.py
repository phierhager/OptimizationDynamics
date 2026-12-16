"""Held-out synthetic online workloads with strong, explicitly scoped baselines."""

from __future__ import annotations

import json
import math
import platform
import random
import time
import tracemalloc
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import scipy
from benchmark import median_time
from learning import build_table, loss_blob, make_losses, pack_actions, run_scalar
from scipy.special import expit
from verify_learning import audit, verify_table

METHODS = ("scalar_fpl", "hedge", "coarse_hedge", "hierarchical_hedge", "ftl")
FACTORS = (Q(1, 2), Q(1), Q(2))


def tree_action(left: np.ndarray, u: float, n: int) -> int:
    """Use actual branch arithmetic, including its finite precision tie rule."""
    node, action, width = 0, 0, n // 2
    while width:
        p = left[node]
        if u < p:
            u /= p
            node = 2 * node + 1
        else:
            u = (u - p) / (1 - p)
            action += width
            node = 2 * node + 2
        width //= 2
    return action


def scalar_eta(horizon: int, factor: Q) -> Q:
    """Dyadic learning rate; its actual value is used in the rational bound."""
    return Q(round(math.sqrt(8 * math.log(2) / horizon) * float(factor) * 2**20), 2**20)


def baseline(
    losses: np.ndarray, scale: int, bits: int, method: str, factor: Q, *, audit_policy: bool
) -> dict:
    """Float64 expert baselines, all using the same finite uniform draws.

    Hierarchical Hedge aggregates child algorithm losses on a balanced spatial
    tree, with local learning rates scaled by node diameter. It has a classical
    dimension-independent chaining bound on these uniform grids.
    """
    horizon, n = losses.shape
    denominator, m = scale * (n - 1), 2**bits
    rng = random.Random(20261223)
    midpoints = (np.arange(m) + 0.5) / m
    subset = np.arange(n)
    if method == "coarse_hedge":
        count = min(n, math.ceil(math.sqrt(horizon)) + 1)
        subset = np.rint(np.linspace(0, n - 1, count)).astype(int)
    cumulative = np.zeros(len(subset) if method == "coarse_hedge" else n, dtype=np.int64)
    eta = math.sqrt(8 * math.log(len(subset)) / horizon) * float(factor)
    depth = n.bit_length() - 1
    if method == "hierarchical_hedge" and 2**depth != n:
        raise ValueError("balanced-tree baseline requires a power-of-two grid")
    if method == "hierarchical_hedge":
        odds = np.zeros(n - 1)
        rates = np.concatenate(
            [
                np.full(
                    2**level,
                    math.sqrt(8 * math.log(2) / horizon)
                    * float(factor)
                    * (n - 1)
                    / (n // 2**level - 1),
                )
                for level in range(depth)
            ]
        )
    choices, expected_numerator = [], 0
    for raw_loss in losses:
        j = 0 if method == "ftl" else rng.getrandbits(bits)
        if method == "ftl":
            a = int(np.argmin(cumulative))
            if audit_policy:
                expected_numerator += m * int(raw_loss[a])
        elif method in ("hedge", "coarse_hedge"):
            logits = -eta * (cumulative - cumulative.min()) / denominator
            weights = np.exp(logits)
            weights /= weights.sum()
            cdf = np.cumsum(weights)
            a = int(subset[np.searchsorted(cdf, midpoints[j], side="right")])
            if audit_policy:
                indices = subset[np.searchsorted(cdf, midpoints, side="right")]
                expected_numerator += int(raw_loss[indices].sum(dtype=np.int64))
        elif method == "hierarchical_hedge":
            left = expit(odds)
            a = tree_action(left, float(midpoints[j]), n)
            if audit_policy:
                indices = np.array([tree_action(left, float(u), n) for u in midpoints])
                expected_numerator += int(raw_loss[indices].sum(dtype=np.int64))
            values = raw_loss / denominator
            for level in reversed(range(depth)):
                segment = slice(2**level - 1, 2 ** (level + 1) - 1)
                a_loss, b_loss = values[::2], values[1::2]
                odds[segment] -= rates[segment] * (a_loss - b_loss)
                values = left[segment] * a_loss + (1 - left[segment]) * b_loss
        else:
            raise ValueError("unknown baseline")
        choices.append(a)
        if method == "coarse_hedge":
            cumulative += raw_loss[subset]
        elif method != "hierarchical_hedge":
            cumulative += raw_loss
    raw = pack_actions(choices, n)
    result = {
        "actions": choices,
        "action_packet_bits": len(raw) * 8,
        "online_random_bits": 0 if method == "ftl" else horizon * bits,
    }
    if audit_policy:
        best = int(losses.sum(axis=0, dtype=np.int64).min())
        result["expected_regret"] = str(
            Q(expected_numerator, m * denominator) - Q(best, denominator)
        )
    return result


def run() -> dict:
    """Tune three rates on one training seed; retain a separate held-out input."""
    horizon, scale = 256, 16
    bits = math.ceil(math.log2(horizon) / 2) + 2
    before = time.perf_counter()
    table = build_table(bits)
    table_seconds = time.perf_counter() - before
    before = time.perf_counter()
    verify_table(table)
    table_verify_seconds = time.perf_counter() - before
    cases = []
    for kind in (
        "alternating_linear",
        "alternating_reverse",
        "moving_absolute",
        "nonconvex_wells",
        "rough_lipschitz",
    ):
        for n in (64, 256, 1024):
            training = make_losses(kind, n, horizon, 20261221, scale)
            training_input = loss_blob(training) | {"scale": scale}
            losses = make_losses(kind, n, horizon, 20261222, scale)
            data = loss_blob(losses) | {"scale": scale}
            row = {
                "name": f"{kind}_n{n}",
                "input": data,
                "methods": {},
                "training_input_sha256": training_input["losses_sha256"],
                "training_full_feedback_input_bytes": 2 * horizon * n,
            }
            scalar = None
            for method in METHODS:
                start = time.perf_counter()
                scores = []
                for factor in FACTORS if method != "ftl" else (Q(1),):
                    if method == "scalar_fpl":
                        actor = run_scalar(
                            training, scale, scalar_eta(horizon, factor), table, 20261223
                        )
                        score = audit(training_input, actor, table)["expected_regret_exact"]
                    else:
                        score = baseline(training, scale, bits, method, factor, audit_policy=True)[
                            "expected_regret"
                        ]
                    scores.append((Q(score), factor))
                selected = min(scores)[1]
                tuning_seconds = time.perf_counter() - start
                if method == "scalar_fpl":
                    seconds, actor = median_time(
                        lambda selected=selected, losses=losses: run_scalar(
                            losses, scale, scalar_eta(horizon, selected), table, 20261223
                        )
                    )
                    before = time.perf_counter()
                    checked = audit(data, actor, table)
                    audit_seconds = time.perf_counter() - before
                    scalar = {"actor": actor, "audit": checked, "audit_seconds": audit_seconds}
                    expected = checked["expected_regret_exact"]
                    cold = seconds + table_seconds + table_verify_seconds
                else:
                    seconds, actor = median_time(
                        lambda method=method, selected=selected, losses=losses: baseline(
                            losses, scale, bits, method, selected, audit_policy=False
                        )
                    )
                    checked = baseline(losses, scale, bits, method, selected, audit_policy=True)
                    if checked["actions"] != actor["actions"]:
                        raise ArithmeticError("audit altered the baseline decisions")
                    expected, cold = checked["expected_regret"], seconds
                row["methods"][method] = {
                    "training_candidates": [
                        {"factor": str(f), "expected_regret": str(s)} for s, f in scores
                    ],
                    "selected_rate_factor": str(selected),
                    "training_seconds_one_run": tuning_seconds,
                    "online_seconds_median3": seconds,
                    "cold_seconds_including_table": cold,
                    "first_job_seconds_including_training_and_table": tuning_seconds + cold,
                    "held_out_expected_regret": expected,
                    "action_packet_bits": actor["action_packet_bits"],
                    "online_random_bits": actor["online_random_bits"],
                }
                tracemalloc.start()
                if method == "scalar_fpl":
                    run_scalar(losses, scale, scalar_eta(horizon, selected), table, 20261223)
                else:
                    baseline(losses, scale, bits, method, selected, audit_policy=False)
                _, peak = tracemalloc.get_traced_memory()
                tracemalloc.stop()
                row["methods"][method]["peak_traced_online_allocation_bytes_one_run"] = peak
            row["scalar"] = scalar
            row["common_full_feedback_input_bytes"] = 2 * horizon * n
            cases.append(row)
            print(
                row["name"],
                {
                    k: round(float(Q(v["held_out_expected_regret"])), 4)
                    for k, v in row["methods"].items()
                },
                flush=True,
            )
    return {
        "date": "2026-12-16",
        "base_research_commit": "30e78fa",
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "scope": (
            "synthetic full-information 1-Lipschitz losses; "
            "one action per round on uniform [0,1] grid"
        ),
        "training_seed": 20261221,
        "held_out_seed": 20261222,
        "action_seed": 20261223,
        "table_generation_seconds": table_seconds,
        "table_independent_verification_seconds": table_verify_seconds,
        "baseline_scope": (
            "float64 implementations; matched finite uniform draws; "
            "exact replay only for scalar actor"
        ),
        "timing_scope": (
            "three-run medians; includes online update/select and transcript construction; "
            "audit excluded and separately timed"
        ),
        "wire_scope": (
            "12-byte uniform-grid header, two bytes per action, 32-byte checksum; "
            "lower-level framing and feedback transport separate"
        ),
        "table": table,
        "cases": cases,
    }


if __name__ == "__main__":
    destination = Path(__file__).parent / "results" / "learning_frontiers.json"
    destination.write_text(json.dumps(run(), indent=2) + "\n")
