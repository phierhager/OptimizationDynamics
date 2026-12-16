"""Independent exact feedback-tree audit; standard library only.

Every fixed probe history is replayed without the actor/controller imports.
Shared-noise paths are checked against actual past actions; fresh-noise
expectation sums the probabilities of all feedback histories explicitly.
"""

from __future__ import annotations

import json
import math
import sys
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from verify_lazy import canonical_numerator


def prefix(history: str, eta: Q, radius: Q) -> dict:
    """Reconstruct causal moves from earlier bits, then a zero-loss probe."""
    lower, upper = -radius - eta / 2, radius + eta / 2
    state, steps, probes = Q(0), [], []

    def reach(target: Q) -> None:
        nonlocal state
        while state != target:
            delta = max(Q(-1), min(Q(1), target - state))
            steps.append((state, delta))
            state += delta

    for bit in history:
        middle = (lower + upper) / 2
        reach(middle / eta)
        probes.append((len(steps), middle, bit))
        steps.append((state, Q(0)))
        if bit == "1":
            upper = middle
        elif bit == "0":
            lower = middle
        else:
            raise ValueError("invalid feedback bit")
    reach(lower / eta)
    return {"lower": lower, "upper": upper, "steps": steps, "probes": probes, "state": state}


def verify_case(case: dict) -> dict:
    """Check every atom, every feedback branch, and the risk separation."""
    bits, horizon = case["bits"], case["horizon"]
    eta, radius = Q(case["eta"]), Q(case["radius"])
    if (
        type(bits) is not int
        or not 1 <= bits <= 10
        or type(horizon) is not int
        or horizon < 1
        or eta <= 0
        or radius < 0
    ):
        raise ValueError("invalid attack parameters")
    sites = [Q(z) for z in case["sites"]]
    expected_sites = [Q(canonical_numerator(bits, j), 2 ** (bits + 10)) for j in range(2**bits)]
    if sites != expected_sites or sites != sorted(sites) or any(abs(z) > radius for z in sites):
        raise ValueError("attack law is not the bounded canonical law")
    probes = 0
    while 2 * radius + eta > eta * 2**probes:
        probes += 1
    fixed_prefix = math.ceil(radius / eta) + 2 * probes + 2
    amplitude = (2 * radius + eta) / (eta * 2**probes)
    cycles = (horizon - fixed_prefix) // 2
    if (
        (case["probes"], case["prefix_horizon"], Q(case["amplitude"]), case["cycles"])
        != (probes, fixed_prefix, amplitude, cycles)
        or cycles < 0
        or not Q(1, 2) < amplitude <= 1
    ):
        raise ValueError("incorrect attack horizon, probe count, or bounded amplitude")
    variation_bound = radius / eta + Q(1, 2)
    lower_bound = cycles * amplitude - variation_bound / 2
    if (Q(case["prefix_variation_bound"]), Q(case["pathwise_regret_lower_bound"])) != (
        variation_bound,
        lower_bound,
    ):
        raise ValueError("incorrect pathwise movement/regret bound")

    def cdf(r: Q) -> Q:
        return Q(bisect_right(sites, r), len(sites))

    total_shared, max_loss_bits = Q(0), 0
    if len(case["shared_paths"]) != len(sites):
        raise ValueError("missing shared-noise outcomes")
    for z, row in zip(sites, case["shared_paths"], strict=True):
        if len(row["history"]) != probes:
            raise ValueError("incorrect shared feedback count")
        replay = prefix(row["history"], eta, radius)
        if any((z <= mid) != (bit == "1") for _, mid, bit in replay["probes"]):
            raise ValueError("shared feedback is inconsistent with the observed past action")
        if not replay["lower"] < z <= replay["upper"]:
            raise ValueError("truthful bisection did not retain the noise")
        steps = replay["steps"]
        variation = sum((abs(d) for _, d in steps), Q(0))
        if (
            len(steps) > fixed_prefix
            or variation > variation_bound
            or any(abs(d) > 1 for _, d in steps)
        ):
            raise ValueError("unbounded or over-budget attack prefix")
        left = sum((max(-d, 0) for _, d in steps), Q(0))
        right = sum((max(d, 0) for _, d in steps), Q(0))
        cost = sum((max(-d, 0) if z <= eta * s else max(d, 0) for s, d in steps), Q(0))
        low_state = replay["state"]
        trap_cost = (max(-amplitude, 0) if z <= eta * low_state else max(amplitude, 0)) + (
            max(amplitude, 0) if z <= eta * (low_state + amplitude) else max(-amplitude, 0)
        )
        if trap_cost - amplitude != amplitude:
            raise ValueError("shared trapping cycle failed")
        regret = (
            cost + cycles * trap_cost - min(left + cycles * amplitude, right + cycles * amplitude)
        )
        if (
            row["prefix_rounds"],
            Q(row["prefix_variation"]),
            Q(row["prefix_regret"]),
            Q(row["regret"]),
        ) != (len(steps), variation, cost - min(left, right), regret):
            raise ValueError("incorrect exact shared trajectory summary")
        if regret < lower_bound:
            raise ValueError("shared trajectory violates the claimed bound")
        total_shared += regret / len(sites)
        max_loss_bits = max(
            max_loss_bits,
            *(abs(d.numerator).bit_length() + d.denominator.bit_length() for _, d in steps),
            amplitude.numerator.bit_length() + amplitude.denominator.bit_length(),
        )
    if total_shared != Q(case["shared_expected_regret"]):
        raise ValueError("incorrect all-atom shared expectation")
    fresh, probability_total, positive = Q(0), Q(0), 0
    for history_bits in product("01", repeat=probes):
        replay = prefix("".join(history_bits), eta, radius)
        probability = Q(1)
        for _, mid, bit in replay["probes"]:
            probability *= cdf(mid) if bit == "1" else 1 - cdf(mid)
        probability_total += probability
        if not probability:
            continue
        positive += 1
        steps = replay["steps"]
        if len(steps) > fixed_prefix or sum((abs(d) for _, d in steps), Q(0)) > variation_bound:
            raise ValueError("fresh feedback branch exceeds the causal prefix budget")
        left = sum((max(-d, 0) for _, d in steps), Q(0))
        right = sum((max(d, 0) for _, d in steps), Q(0))
        cost = sum(
            (cdf(eta * s) * max(-d, 0) + (1 - cdf(eta * s)) * max(d, 0) for s, d in steps), Q(0)
        )
        trap_gain = cycles * amplitude * (cdf(replay["upper"]) - cdf(replay["lower"]))
        fresh += probability * (cost - min(left, right) + trap_gain)
    if (
        probability_total != 1
        or fresh != Q(case["fresh_expected_regret"])
        or positive != case["fresh_positive_probability_leaves"]
    ):
        raise ValueError("incorrect causal fresh-noise expectation")
    k, f0, f1 = horizon // 2, cdf(Q(0)), cdf(eta)
    path_regrets = [k * int(0 < z <= eta) for z in sites]
    mean = sum(path_regrets, Q(0)) / len(sites)
    shared_variance = sum(((r - mean) ** 2 for r in path_regrets), Q(0)) / len(sites)
    # Enumerate the four independent endpoint-action pairs in one fresh cycle.
    first, second = (f0, 1 - f0), (f1, 1 - f1)
    cycle_mean = cycle_second = Q(0)
    for a, b in product(range(2), repeat=2):
        value, weight = a + (1 - b) - 1, first[a] * second[b]
        cycle_mean += weight * value
        cycle_second += weight * value**2
    expected_risk = {
        "cycles": k,
        "shared_linear_regret_probability": str(Q(sum(r == k for r in path_regrets), len(sites))),
        "expected_regret_both": str(mean),
        "shared_regret_variance": str(shared_variance),
        "fresh_regret_variance": str(k * (cycle_second - cycle_mean**2)),
    }
    if k * cycle_mean != mean or expected_risk != case["oblivious_alternation"]:
        raise ValueError("incorrect oblivious risk-separation certificate")
    return {
        "all_atoms_checked": len(sites),
        "feedback_histories_checked": 2**probes,
        "fresh_probability_sum": str(probability_total),
        "max_loss_rational_bits": max_loss_bits,
        "shared_expected_regret": str(total_shared),
        "fresh_expected_regret": str(fresh),
        "pathwise_regret_lower_bound": str(lower_bound),
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(case["horizon"], json.dumps(verify_case(case), sort_keys=True))
