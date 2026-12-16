"""Independent tracking audit from the interval of all observed comparisons."""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from pathlib import Path


def execution(horizon: int, scalar: Q, first: bool) -> dict:
    """Reconstruct knowledge from all lower/upper observations, not a phase flag."""
    lower = upper = previous = None
    signed = cost = errors = 0
    first_switch = None
    for time in range(horizon):
        if lower is not None and upper is not None:
            if upper - lower != 1:
                raise ValueError("two action types did not identify one unit cell")
            prediction = signed >= upper
        else:
            prediction = first if previous is None else previous
        change = -1 if prediction else 1
        actual = scalar <= signed
        cost += int(prediction == actual)
        errors += int(prediction != actual)
        if previous is not None and actual != previous and first_switch is None:
            first_switch = time
        if actual:
            upper = signed if upper is None else min(upper, signed)
        else:
            lower = signed if lower is None else max(lower, signed)
        previous = actual
        signed += change
    comparator = (horizon - abs(signed)) // 2
    return {
        "first_left": first,
        "learner_loss": cost,
        "mistakes": errors,
        "comparator": comparator,
        "regret": cost - comparator,
        "final_state": signed,
        "identified_cell": upper if lower is not None and upper is not None else None,
        "first_switch_round": first_switch,
    }


def verify_case(case: dict) -> dict:
    horizon = case["horizon"]
    if type(horizon) is not int or not 1 <= horizon <= 4096:
        raise ValueError("invalid tracking horizon")
    if case["threshold_cells"] != 2 * horizon or len(case["records"]) != 2 * horizon:
        raise ValueError("incomplete threshold partition")
    worst_mistakes, minimum_paired_regret = 0, None
    for site, record in zip(range(1 - horizon, horizon + 1), case["records"], strict=True):
        if record["site"] != site:
            raise ValueError("a threshold cell is missing or repeated")
        observed = [execution(horizon, Q(site), a) for a in (True, False)]
        if observed != record["executions"]:
            raise ValueError("incorrect causal tracking path or branchwise comparator")
        if any(row["mistakes"] > 2 or Q(row["regret"]) < Q(horizon, 2) - 2 for row in observed):
            raise ValueError("pointwise deterministic tracking bound failed")
        worst_mistakes = max(worst_mistakes, *(row["mistakes"] for row in observed))
        mean_cost = Q(sum(row["learner_loss"] for row in observed), 2)
        regret = Q(sum(row["regret"] for row in observed), 2)
        if mean_cost < horizon - Q(3, 2) or regret < Q(horizon, 2) - Q(3, 2):
            raise ValueError("fair first prediction bound failed")
        minimum_paired_regret = (
            regret if minimum_paired_regret is None else min(minimum_paired_regret, regret)
        )
    return {
        "horizon": horizon,
        "all_real_scalar_cells": 2 * horizon,
        "max_mistakes": worst_mistakes,
        "minimum_paired_regret": str(minimum_paired_regret),
        "paired_regret_lower_bound": str(Q(horizon, 2) - Q(3, 2)),
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(json.dumps(verify_case(case), sort_keys=True))
