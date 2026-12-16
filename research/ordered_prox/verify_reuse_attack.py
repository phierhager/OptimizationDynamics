"""Independent continuous-noise audit using a complete threshold-cell partition.

No actor is imported. Each cell representative determines the same actions
as every point in that cell, since every possible queried threshold belongs
to the retained integer grid. A separate state/loss distribution checks the
global comparator, rather than the producer's weighted-cost recursion.
"""

from __future__ import annotations

import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path


def transitions(length: int, initial: int, eta: Q, radius: Q) -> list[dict]:
    """Exhaust all noise cells induced by any possible unit-loss state."""
    cuts = {-radius, radius}
    cuts.update(
        eta * (initial + k)
        for k in range(1 - length, length)
        if -radius < eta * (initial + k) < radius
    )
    ordered = sorted(cuts)
    outcomes = defaultdict(Q)
    for a, b in pairwise(ordered):
        z, lo, hi, state, loss, word = (a + b) / 2, -radius, radius, initial, 0, ""
        for _ in range(length):
            r = eta * state
            left_mass = min(hi, max(lo, r)) - lo
            prediction = "L" if 2 * left_mass >= hi - lo else "R"
            # The loss uses only the posterior from earlier observations.
            delta = -1 if prediction == "L" else 1
            action = "L" if z <= r else "R"
            loss += int(action == prediction)
            word += action
            if action == "L":
                hi = min(hi, r)
            else:
                lo = max(lo, r)
            if not lo < z < hi:
                raise ValueError("noise-cell representative escaped its truthful posterior")
            state += delta
        outcomes[(word, state, loss)] += (b - a) / (2 * radius)
    return [
        {"word": word, "state": state, "loss": loss, "probability": str(p)}
        for (word, state, loss), p in sorted(outcomes.items())
    ]


def verify_case(case: dict) -> dict:
    """Check every interval path and convolve the joint state/loss law exactly."""
    lengths, eta, radius = case["lengths"], Q(case["eta"]), Q(case["radius"])
    if (
        not lengths
        or any(type(n) is not int or n < 1 or n > 128 for n in lengths)
        or sum(lengths) > 128
        or eta <= 0
        or radius <= 0
    ):
        raise ValueError("invalid block experiment parameters")
    horizon, refreshes = sum(lengths), len(lengths)
    if (case["horizon"], case["refreshes"]) != (horizon, refreshes) or len(
        case["transitions"]
    ) != refreshes:
        raise ValueError("incorrect block horizon or refresh count")
    law, cells_checked = {(0, 0): Q(1)}, 0
    for length, records in zip(lengths, case["transitions"], strict=True):
        initial_states = {s for s, _ in law}
        if set(records) != {str(s) for s in initial_states}:
            raise ValueError("missing reachable conditional block state")
        checked = {}
        for state in initial_states:
            paths = transitions(length, state, eta, radius)
            if paths != records[str(state)] or sum((Q(p["probability"]) for p in paths), Q(0)) != 1:
                raise ValueError("incorrect continuous-noise block path or causal loss")
            if len(paths) > 2 * length:
                raise ValueError("scalar block exceeds its information capacity")
            cells_checked += len(paths)
            checked[state] = paths
        updated = defaultdict(Q)
        for (state, total), probability in law.items():
            for path in checked[state]:
                updated[(path["state"], total + path["loss"])] += probability * Q(
                    path["probability"]
                )
        law = dict(updated)
    if sum(law.values(), Q(0)) != 1:
        raise ValueError("joint state/loss law is not normalized")
    expected_loss = sum((p * loss for (_, loss), p in law.items()), Q(0))
    expected_comparator = sum((p * Q(horizon - abs(s), 2) for (s, _), p in law.items()), Q(0))
    regret = expected_loss - expected_comparator
    if (Q(case["expected_loss"]), Q(case["expected_comparator"]), Q(case["expected_regret"])) != (
        expected_loss,
        expected_comparator,
        regret,
    ):
        raise ValueError("incorrect global adaptive regret or comparator")
    pair, coarse = Q(sum(n // 2 for n in lengths), 4), Q(horizon - refreshes, 8)
    capacity = sum(min(n, (2 * n - 1).bit_length()) for n in lengths)
    entropy = Q(horizon - capacity, 2)
    if (
        Q(case["pair_regret_lower_bound"]),
        Q(case["refresh_regret_lower_bound"]),
        case["entropy_capacity_ceiling_bits"],
        Q(case["entropy_regret_lower_bound"]),
    ) != (pair, coarse, capacity, entropy) or regret < max(pair, coarse, entropy):
        raise ValueError("incorrect pair, refresh or entropy-capacity bound")
    terminal = defaultdict(Q)
    for (state, _), p in law.items():
        terminal[str(state)] += p
    if {s: str(p) for s, p in terminal.items()} != case["terminal_states"]:
        raise ValueError("incorrect terminal signed-state distribution")
    return {
        "continuous_paths_checked": cells_checked,
        "probability_sum": "1",
        "expected_regret": str(regret),
        "pair_lower_bound": str(pair),
        "refresh_lower_bound": str(coarse),
        "entropy_lower_bound": str(entropy),
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(case["refreshes"], json.dumps(verify_case(case), sort_keys=True))
