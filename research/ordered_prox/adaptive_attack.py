"""Exact causal feedback attack on a reused scalar perturbation.

Zero-loss probes reveal only past actions. Bounded signed moves bisect a
noise bracket; alternating losses then exploit the recovered threshold.
Fresh-draw expectations use that process's own feedback-history probabilities
and branchwise comparators, rather than shared-run loss-history frequencies.
"""

from __future__ import annotations

import json
from bisect import bisect_right
from fractions import Fraction as Q
from pathlib import Path

from learning import quantile_entry


def movement(state: Q, target: Q) -> list[Q]:
    """Reach an exact signed state with unit moves and at most one remainder."""
    difference = target - state
    sign = 1 if difference >= 0 else -1
    whole = abs(difference).__floor__()
    result = [Q(sign)] * whole
    rest = difference - sign * whole
    return result + ([rest] if rest else [])


def parameters(radius: Q, eta: Q, horizon: int) -> tuple[int, int, Q, int]:
    """Choose fixed probe count, prefix horizon, trap amplitude, and cycles."""
    width, probes = 2 * radius + eta, 0
    while width > eta:
        width /= 2
        probes += 1
    prefix_horizon = (radius / eta).__ceil__() + 2 * probes + 2
    if prefix_horizon > horizon:
        raise ValueError("horizon too short for the declared attack prefix")
    return probes, prefix_horizon, width / eta, (horizon - prefix_horizon) // 2


def build_case(bits: int, horizon: int, eta: Q, radius: Q) -> dict:
    """Enumerate all shared atoms and compute fresh expectation by a probability tree."""
    sites = [Q(quantile_entry(bits, j)[0], 2 ** (bits + 10)) for j in range(2**bits)]
    probes, prefix_horizon, amplitude, cycles = parameters(radius, eta, horizon)
    if any(abs(z) > radius for z in sites):
        raise ValueError("declared radius does not cover the law")

    def cdf(r: Q) -> Q:
        return Q(bisect_right(sites, r), len(sites))

    def round_expected(s: Q, d: Q) -> Q:
        p = cdf(eta * s)
        return p * max(-d, 0) + (1 - p) * max(d, 0)

    def loss_at(z: Q, s: Q, d: Q) -> Q:
        return max(-d, 0) if z <= eta * s else max(d, 0)

    shared = []
    for z in sites:
        lower, upper = -radius - eta / 2, radius + eta / 2
        state = cost = left = right = variation = Q(0)
        history, rounds = "", 0

        def move(target: Q, z: Q = z) -> None:
            nonlocal state, cost, left, right, variation, rounds
            for d in movement(state, target):
                cost += loss_at(z, state, d)
                left += max(-d, 0)
                right += max(d, 0)
                variation += abs(d)
                state += d
                rounds += 1

        for _ in range(probes):
            middle = (lower + upper) / 2
            move(middle / eta)
            # The probe loss is fixed to zero before observing this action.
            choose_left = z <= eta * state
            history += "1" if choose_left else "0"
            rounds += 1
            if choose_left:
                upper = middle
            else:
                lower = middle
        move(lower / eta)
        if rounds > prefix_horizon or not lower < z <= upper:
            raise AssertionError("attack prefix violated its certified bracket or horizon")
        regret = cost - min(left, right) + cycles * amplitude
        shared.append(
            {
                "history": history,
                "prefix_rounds": rounds,
                "prefix_variation": str(variation),
                "prefix_regret": str(cost - min(left, right)),
                "regret": str(regret),
            }
        )

    terminal_count = 0

    def walk(
        level: int,
        lower: Q,
        upper: Q,
        state: Q,
        probability: Q,
        cost: Q,
        left: Q,
        right: Q,
    ) -> Q:
        nonlocal terminal_count
        if not probability:
            return Q(0)
        target = ((lower + upper) / 2 if level < probes else lower) / eta
        for d in movement(state, target):
            cost += round_expected(state, d)
            left += max(-d, 0)
            right += max(d, 0)
            state += d
        if level == probes:
            terminal_count += 1
            gain = cycles * amplitude * (cdf(upper) - cdf(lower))
            return probability * (cost - min(left, right) + gain)
        middle = (lower + upper) / 2
        p = cdf(middle)
        # The zero-loss action reveals a branch; all moving actions are ignored.
        return walk(level + 1, lower, middle, state, probability * p, cost, left, right) + walk(
            level + 1, middle, upper, state, probability * (1 - p), cost, left, right
        )

    fresh = walk(0, -radius - eta / 2, radius + eta / 2, Q(0), Q(1), Q(0), Q(0), Q(0))
    variation_bound = radius / eta + Q(1, 2)
    mean_shared = sum((Q(row["regret"]) for row in shared), Q(0)) / len(sites)
    k = horizon // 2
    f0, f1 = cdf(Q(0)), cdf(eta)
    p = f1 - f0
    return {
        "bits": bits,
        "horizon": horizon,
        "eta": str(eta),
        "radius": str(radius),
        "sites": [str(z) for z in sites],
        "probes": probes,
        "prefix_horizon": prefix_horizon,
        "amplitude": str(amplitude),
        "cycles": cycles,
        "prefix_variation_bound": str(variation_bound),
        "pathwise_regret_lower_bound": str(cycles * amplitude - variation_bound / 2),
        "shared_paths": shared,
        "shared_expected_regret": str(mean_shared),
        "fresh_expected_regret": str(fresh),
        "fresh_positive_probability_leaves": terminal_count,
        "oblivious_alternation": {
            "cycles": k,
            "shared_linear_regret_probability": str(p),
            "expected_regret_both": str(k * p),
            "shared_regret_variance": str(k * k * p * (1 - p)),
            "fresh_regret_variance": str(k * ((1 - f0) * f0 + f1 * (1 - f1))),
        },
    }


if __name__ == "__main__":
    cases = [build_case(8, t, Q(1, d), Q(7)) for t, d in ((256, 4), (1024, 8), (4096, 16))]
    artifact = {
        "date": "2026-12-16",
        "base_research_commit": "ade5955",
        "model": "two-action bounded nonanticipating losses; zero-loss probe actions observed",
        "classification": "locally derived quantitative attack; prior-art priority unresolved",
        "arithmetic": "exact rational all-atom and feedback-tree enumeration, not Monte Carlo",
        "cases": cases,
    }
    target = Path(__file__).parent / "results" / "shared_adaptive_attack.json"
    target.write_text(json.dumps(artifact, indent=2) + "\n")
    for case in cases:
        print(
            case["horizon"],
            float(Q(case["shared_expected_regret"])),
            float(Q(case["fresh_expected_regret"])),
            case["probes"],
        )
