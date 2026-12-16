"""Law-independent causal scalar tracking with two prediction mistakes at most."""

from __future__ import annotations

import json
from fractions import Fraction as Q
from pathlib import Path


def execute(horizon: int, scalar: Q, first_left: bool) -> dict:
    """Predictions use only the public integer state and past action observations."""
    state, old_action, old_state, cell = 0, None, None, None
    learner = left_total = right_total = mistakes = 0
    switch_round = None
    for t in range(horizon):
        prediction = (
            state >= cell if cell is not None else first_left if old_action is None else old_action
        )
        # This loss is fixed before the environment supplies the action.
        delta = -1 if prediction else 1
        action = scalar <= state
        cost = int(prediction == action)
        learner += cost
        mistakes += 1 - cost
        left_total += int(delta < 0)
        right_total += int(delta > 0)
        if cell is None and old_action is not None and action != old_action:
            cell = max(old_state, state)
            switch_round = t
        old_action, old_state = action, state
        state += delta
    if mistakes > 2:
        raise ArithmeticError("tracking mistake budget failed")
    return {
        "first_left": first_left,
        "learner_loss": learner,
        "mistakes": mistakes,
        "comparator": min(left_total, right_total),
        "regret": learner - min(left_total, right_total),
        "final_state": state,
        "identified_cell": cell,
        "first_switch_round": switch_round,
    }


def generate(horizon: int) -> dict:
    """One exact representative per cell covers every real scalar, including ties."""
    if type(horizon) is not int or not 1 <= horizon <= 4096:
        raise ValueError("supported positive horizon required")
    records = []
    for site in range(1 - horizon, horizon + 1):
        a = execute(horizon, Q(site), True)
        b = execute(horizon, Q(site), False)
        if Q(a["learner_loss"] + b["learner_loss"], 2) < horizon - Q(3, 2):
            raise ArithmeticError("paired learner-loss bound failed")
        if Q(a["regret"] + b["regret"], 2) < Q(horizon, 2) - Q(3, 2):
            raise ArithmeticError("paired branchwise regret bound failed")
        records.append({"site": site, "executions": [a, b]})
    return {"horizon": horizon, "threshold_cells": 2 * horizon, "records": records}


if __name__ == "__main__":
    horizons = [*range(1, 17), 24, 32, 64, 128]
    target = Path(__file__).parent / "results" / "tracking_adversaries.json"
    target.write_text(
        json.dumps(
            {
                "date": "2026-12-16",
                "scope": "exact endpoint-loss cell enumeration; not Monte Carlo",
                "cases": [generate(t) for t in horizons],
            },
            indent=2,
        )
        + "\n"
    )
