"""Independent exact two-action regret replay, without the adversary generator."""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from pathlib import Path


def verify(data: dict) -> dict:
    """Replay the finite policy on retained losses and verify the lower bound."""
    law = [(Q(z), Q(w)) for z, w in data["law"]]
    if not law or any(w <= 0 for _, w in law) or sum(w for _, w in law) != 1:
        raise ValueError("invalid finite law")
    eta, horizon = Q(data["eta"]), data["horizon"]
    if eta <= 0 or type(horizon) is not int or horizon < 4 or horizon % 4:
        raise ValueError("invalid rate/horizon")
    losses = [tuple(map(Q, pair)) for pair in data["losses"]]
    if len(losses) != horizon or any(
        len(pair) != 2 or any(not 0 <= x <= 1 for x in pair) for pair in losses
    ):
        raise ValueError("loss sequence is not bounded and complete")
    left = right = expected_loss = Q(0)
    for g0, g1 in losses:
        for z, weight in law:
            # Compare the original endpoint scores, independently of any CDF
            # jump, warm-up, or cycle formula used in the written argument.
            chosen_loss = g0 if -eta * left >= -eta * right + z else g1
            expected_loss += weight * chosen_loss
        left += g0
        right += g1
    regret = expected_loss - min(left, right)
    lower = Q(horizon, 4 * (len(law) + 2))
    if Q(data["lower_bound"]) != lower or regret < lower:
        raise ValueError("retained adversary does not attain the claimed lower bound")
    return {
        "expected_regret_exact": str(regret),
        "lower_bound": str(lower),
        "all_losses_in_unit_interval": True,
        "oblivious_replay": True,
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        checked = verify(case["certificate"])
        if checked != case["audit"]:
            raise ValueError("saved lower-bound audit mismatch")
        print(case["name"], json.dumps(checked, sort_keys=True))
