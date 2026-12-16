"""Exact majority-feedback attack on scalar FPL with blockwise reused noise.

Each block draws one continuous Uniform[-R,R] scalar. An interval decision
tree integrates every possible observation path exactly. A state-probability
recursion retains the actual global comparator, not a sum of block optima.
"""

from __future__ import annotations

import json
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path


def block_paths(length: int, state: int, eta: Q, radius: Q) -> list[dict]:
    """Integrate an adaptive block by splitting the current posterior interval."""
    paths = []

    def walk(t: int, s: int, lo: Q, hi: Q, word: str, cost: int) -> None:
        if t == length:
            paths.append(
                {
                    "word": word,
                    "state": s,
                    "loss": cost,
                    "probability": str((hi - lo) / (2 * radius)),
                }
            )
            return
        crossing = min(hi, max(lo, eta * s))
        predict_left = 2 * (crossing - lo) >= hi - lo
        delta = -1 if predict_left else 1
        # Choose the loss vector before observing the branch's current action.
        if crossing > lo:
            walk(t + 1, s + delta, lo, crossing, word + "L", cost + int(predict_left))
        if crossing < hi:
            walk(t + 1, s + delta, crossing, hi, word + "R", cost + int(not predict_left))

    walk(0, state, -radius, radius, "", 0)
    return sorted(paths, key=lambda row: row["word"])


def build_case(lengths: list[int], eta: Q, radius: Q) -> dict:
    """Aggregate block transitions with weighted learner cost and global state."""
    if not lengths or any(type(n) is not int or n < 1 for n in lengths) or eta <= 0 or radius <= 0:
        raise ValueError("positive block lengths, rate and radius required")
    states = {0: (Q(1), Q(0))}
    transitions = []
    for length in lengths:
        next_states = defaultdict(lambda: (Q(0), Q(0)))
        records = {}
        for state, (probability, weighted_loss) in sorted(states.items()):
            paths = block_paths(length, state, eta, radius)
            records[str(state)] = paths
            if len(paths) > 2 * length:
                raise AssertionError("block information capacity exceeded")
            for path in paths:
                p = Q(path["probability"])
                mass, cost = next_states[path["state"]]
                next_states[path["state"]] = (
                    mass + probability * p,
                    cost + p * (weighted_loss + probability * path["loss"]),
                )
        transitions.append(records)
        states = dict(next_states)
    horizon = sum(lengths)
    expected_loss = sum((cost for _, cost in states.values()), Q(0))
    expected_comparator = sum((p * Q(horizon - abs(s), 2) for s, (p, _) in states.items()), Q(0))
    capacity = sum(min(n, (2 * n - 1).bit_length()) for n in lengths)
    return {
        "lengths": lengths,
        "horizon": horizon,
        "refreshes": len(lengths),
        "eta": str(eta),
        "radius": str(radius),
        "transitions": transitions,
        "expected_loss": str(expected_loss),
        "expected_comparator": str(expected_comparator),
        "expected_regret": str(expected_loss - expected_comparator),
        "pair_regret_lower_bound": str(Q(sum(n // 2 for n in lengths), 4)),
        "refresh_regret_lower_bound": str(Q(horizon - len(lengths), 8)),
        "entropy_capacity_ceiling_bits": capacity,
        "entropy_regret_lower_bound": str(Q(horizon - capacity, 2)),
        "terminal_states": {str(s): str(p) for s, (p, _) in sorted(states.items())},
    }


if __name__ == "__main__":
    cases = [build_case([n] * (64 // n), Q(1, 8), Q(1)) for n in (64, 16, 4, 2, 1)]
    artifact = {
        "date": "2026-12-16",
        "base_research_commit": "1cf5f71",
        "law": "independent continuous Uniform[-radius,radius] per announced block",
        "adversary": "charge the conditional majority action; observe actions after losses chosen",
        "scope": "constant positive rate; actual binary actions; global cumulative losses",
        "arithmetic": (
            "exact rational integration of every continuous-noise interval, not Monte Carlo"
        ),
        "cases": cases,
    }
    target = Path(__file__).parent / "results" / "reuse_adversaries.json"
    target.write_text(json.dumps(artifact, indent=2) + "\n")
    for case in cases:
        print(case["refreshes"], case["expected_regret"], case["pair_regret_lower_bound"])
