"""Causal comparison learning against fixed private expert offsets.

The public prediction function never receives private offsets. Its simulator
supplies only the observed winning expert after the one-hot loss is chosen.
The general guarantee has a written proof; the n=2 tracking core is Lean checked.
"""

from __future__ import annotations

import json
import random
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from learning import pack_actions


def pair_winner(costs: list[int], record: tuple[int, int, int]) -> int:
    loser, winner, cut = record
    return loser if costs[loser] - costs[winner] < cut else winner


def predict(costs: list[int], knowledge: dict, previous: int | None, first: int) -> int:
    """Descend only comparisons already learned from public history."""
    candidate, n = first if previous is None else previous, len(costs)
    if previous is None:
        return candidate
    for _ in range(n):
        better = next(
            (
                j
                for j in range(n)
                if j != candidate
                and (key := tuple(sorted((candidate, j)))) in knowledge
                and pair_winner(costs, knowledge[key]) == j
            ),
            None,
        )
        if better is None:
            return candidate
        candidate = better
    raise ArithmeticError("a true lexicographic descent cannot cycle")


def execute(offsets: list[Q], horizon: int, first: int) -> dict:
    n = len(offsets)
    if not 2 <= n <= 4096 or not 1 <= horizon <= 4096 or not 0 <= first < n:
        raise ValueError("invalid explicit-expert experiment")
    costs, knowledge, previous, predictions = [0] * n, {}, None, []
    learner = mistakes = 0
    first_correct = None
    for t in range(horizon):
        prediction = predict(costs, knowledge, previous, first)
        # Environment observation is obtained only after the loss was fixed.
        actual = min(range(n), key=lambda i: (costs[i] - offsets[i], i))
        if t == 0:
            first_correct = prediction == actual
        if prediction != actual:
            mistakes += 1
            if t:
                key = tuple(sorted((prediction, actual)))
                if key in knowledge:
                    raise ArithmeticError("a mistaken eligible prediction must reveal a new pair")
                knowledge[key] = (prediction, actual, costs[prediction] - costs[actual])
        learner += int(prediction == actual)
        predictions.append(prediction)
        costs[prediction] += 1
        previous = actual
    if mistakes > n * (n - 1) // 2 + int(not first_correct):
        raise ArithmeticError("finite comparison mistake budget failed")
    packet = pack_actions(predictions, n)
    return {
        "protocol": "fixed-offset-comparison-tracking-v1",
        "first": first,
        "loss_index_packet_hex": packet.hex(),
        "packet_bits": 8 * len(packet),
        "learner_loss": learner,
        "mistakes": mistakes,
        "first_correct": first_correct,
        "comparator": min(costs),
        "regret": learner - min(costs),
        "learned_pairs": len(knowledge),
    }


def generate() -> dict:
    cases = []
    grid = (Q(-2), Q(-1, 3), Q(0), Q(1, 3), Q(2))
    for n in (2, 3, 4):
        for offsets in product(grid, repeat=n):
            cases.append(
                {
                    "experts": n,
                    "horizon": 64,
                    "private_offsets": [str(x) for x in offsets],
                    "kind": "exhaustive rational offset grid",
                    "executions": [execute(list(offsets), 64, first) for first in range(n)],
                }
            )
    rng = random.Random(31415)
    for n in (5, 8, 12):
        for _ in range(100):
            offsets = [Q(rng.randrange(-2000, 2001), rng.randrange(1, 20)) for _ in range(n)]
            first = rng.randrange(n)
            cases.append(
                {
                    "experts": n,
                    "horizon": 128,
                    "private_offsets": [str(x) for x in offsets],
                    "kind": "seeded rational offset sample",
                    "executions": [execute(offsets, 128, first)],
                }
            )
    return {
        "date": "2026-12-16",
        "seed": 31415,
        "scope": (
            "exact finite rational executions of a candidate general theorem; "
            "not a proof by sampling, hardware benchmark or general Lean formalization"
        ),
        "cases": cases,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "expert_tracking.json"
    target.write_text(json.dumps(generate(), indent=2) + "\n")
