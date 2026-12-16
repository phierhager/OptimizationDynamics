"""Independent finite-expert audit via graph reachability and pair endpoint tests.

No producer, NumPy or SciPy import. The verifier accepts any public known-edge
descent ending at an unbeaten candidate, rather than copying the actor's greedy
choice. The private offsets are used only to audit environment observations
and certify learned cuts; they are not supplied to the public controller.
"""

from __future__ import annotations

import hashlib
import json
import struct
import sys
from fractions import Fraction as Q
from pathlib import Path


def decode(execution: dict, n: int, horizon: int) -> tuple[int, ...]:
    raw = bytes.fromhex(execution["loss_index_packet_hex"])
    if len(raw) != 44 + 2 * horizon or execution["packet_bits"] != 8 * len(raw):
        raise ValueError("incorrect one-hot loss packet length")
    if hashlib.sha256(raw[:-32]).digest() != raw[-32:]:
        raise ValueError("incorrect one-hot loss packet digest")
    if struct.unpack(">4sII", raw[:12]) != (b"ODAL", n, horizon):
        raise ValueError("incorrect one-hot loss packet header")
    indices = struct.unpack(f">{horizon}H", raw[12:-32])
    if any(i >= n for i in indices):
        raise ValueError("loss index outside the expert set")
    return indices


def verify_execution(case: dict, row: dict) -> dict:
    n, horizon = case["experts"], case["horizon"]
    if (
        type(n) is not int
        or type(horizon) is not int
        or not 2 <= n <= 4096
        or not 1 <= horizon <= 4096
    ):
        raise ValueError("invalid explicit-expert dimensions")
    offsets = [Q(x) for x in case["private_offsets"]]
    if len(offsets) != n or row["protocol"] != "fixed-offset-comparison-tracking-v1":
        raise ValueError("invalid private offset input")
    first = row["first"]
    if type(first) is not int or not 0 <= first < n:
        raise ValueError("invalid initial public prediction")
    predictions = decode(row, n, horizon)
    costs, learned, previous = [0] * n, {}, None
    errors = paid = 0
    first_correct = None
    for time, chosen in enumerate(predictions):
        graph = {i: set() for i in range(n)}
        for (a, b), threshold in learned.items():
            # a,b are the losing prediction and observed winner at discovery.
            winner = a if costs[a] - costs[b] < threshold else b
            loser = b if winner == a else a
            graph[loser].add(winner)
            true = min((a, b), key=lambda i: (Q(costs[i]) - offsets[i], i))
            if winner != true:
                raise ValueError("a learned comparison is not truthful")
        if time == 0:
            if chosen != first:
                raise ValueError("first loss was not the public initial choice")
        else:
            reached, frontier = {previous}, [previous]
            while frontier:
                for other in graph[frontier.pop()]:
                    if other not in reached:
                        reached.add(other)
                        frontier.append(other)
            if chosen not in reached or graph[chosen]:
                raise ValueError("prediction is not an eligible public descent")
        actual = min(range(n), key=lambda i: (Q(costs[i]) - offsets[i], i))
        if time == 0:
            first_correct = chosen == actual
        if chosen != actual:
            errors += 1
            if time:
                if any(set(key) == {chosen, actual} for key in learned):
                    raise ValueError("a mistake repeated an already learned pair")
                # Directly certify the two adjacent integer comparisons.
                after_decrement = min(
                    (chosen, actual),
                    key=lambda i: (Q(costs[i] - int(i == chosen)) - offsets[i], i),
                )
                if after_decrement != chosen:
                    raise ValueError("the unit-window cut was not identified")
                learned[chosen, actual] = costs[chosen] - costs[actual]
        paid += int(chosen == actual)
        costs[chosen] += 1
        previous = actual
    expected = {
        "learner_loss": paid,
        "mistakes": errors,
        "first_correct": first_correct,
        "comparator": min(costs),
        "regret": paid - min(costs),
        "learned_pairs": len(learned),
    }
    if any(row[key] != value for key, value in expected.items()):
        raise ValueError("incorrect expert tracking resource or comparator summary")
    pairs = n * (n - 1) // 2
    if errors > pairs + int(not first_correct) or expected[
        "regret"
    ] < horizon - horizon // n - pairs - int(not first_correct):
        raise ValueError("comparison-learning bound failed")
    return expected


def verify_case(case: dict) -> dict:
    values = [verify_execution(case, row) for row in case["executions"]]
    n, horizon = case["experts"], case["horizon"]
    if [row["first"] for row in case["executions"]] == list(range(n)):
        mean = Q(sum(x["regret"] for x in values), n)
        bound = horizon - horizon // n - n * (n - 1) // 2 - 1 + Q(1, n)
        if mean < bound:
            raise ValueError("uniform first-prediction bound failed")
    return {
        "experts": n,
        "horizon": horizon,
        "executions": len(values),
        "max_mistakes": max(x["mistakes"] for x in values),
        "min_regret": min(x["regret"] for x in values),
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    counts, decisions = {}, 0
    for case in artifact["cases"]:
        result = verify_case(case)
        counts[result["experts"]] = counts.get(result["experts"], 0) + result["executions"]
        decisions += result["executions"] * result["horizon"]
    print(json.dumps({"executions_by_experts": counts, "decisions": decisions}, sort_keys=True))
