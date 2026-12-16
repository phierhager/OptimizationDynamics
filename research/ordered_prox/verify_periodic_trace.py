"""Audit Lean's relative-clock traces using the original absolute public clock.

Only the standard library is imported. The checker reconstructs the private
comparison cell from all observed bounds and evaluates the original global
comparator; it imports neither Lean output code nor the numerical actors.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from pathlib import Path


def replay_case(row: dict) -> dict:
    horizon, cell, first, mode = (row[k] for k in ("horizon", "cell", "first", "mode"))
    if (
        type(horizon) is not int
        or not 1 <= horizon <= 4096
        or type(cell) is not int
        or type(first) is not bool
        or type(mode) is not int
        or mode not in (0, 1)
    ):
        raise ValueError("invalid periodic trace parameters")
    losses = row["losses"]
    if len(losses) != horizon or any(type(d) is not int or d not in (-1, 1) for d in losses):
        raise ValueError("invalid unit-loss trace")
    signed = mistakes = learner = left_total = right_total = 0
    lower = upper = side = phase = None
    history, unknown = [], 0
    for time, loss in enumerate(losses):
        if time == 0:
            predicted = first
        elif lower is not None and upper is not None and upper - lower == 1:
            predicted = upper <= signed
        else:
            predicted = not side if time % 4 == phase else side
        if loss != (-1 if predicted else 1):
            raise ValueError("loss was not fixed by the public controller")
        determined = (upper is not None and upper <= signed) or (
            lower is not None and lower >= signed
        )
        unknown += int(not determined)
        # Access the environment's current private comparison only afterward.
        observed = cell <= signed
        history.append(observed)
        mistakes += int(predicted != observed)
        learner += int(predicted == observed)
        left_total += int(loss == -1)
        right_total += int(loss == 1)
        if observed:
            upper = signed if upper is None else min(upper, signed)
        else:
            lower = signed if lower is None else max(lower, signed)
        if lower is not None and upper is not None and lower >= upper:
            raise ValueError("inconsistent public comparison observations")
        if time == 0:
            side = observed
            phase = (mode + 1 + 2 * int(first != observed)) % 4
        signed += loss
    if (
        type(row["final_score"]) is not int
        or row["final_score"] != signed
        or type(row["mistakes"]) is not int
        or row["mistakes"] != mistakes
    ):
        raise ValueError("incorrect executed score or mistake count")
    regret = learner - min(left_total, right_total)
    if 2 * regret != horizon - 2 * mistakes + abs(signed):
        raise ValueError("global comparator identity failed")
    return {
        "regret": regret,
        "history": tuple(history),
        "unknown_comparisons": unknown,
        "no_action_change": lower is None or upper is None,
    }


def verify_case(row: dict) -> int:
    return replay_case(row)["regret"]


def geometric_information(replayed: dict, horizon: int, first: bool, mode: int) -> dict:
    """Observable-history entropy of the infinite geometric law via its exact cells.

    The finite capped seed has a different entropy. Its comparison histories
    agree, so the observable quantities can be evaluated on the capped cells.
    """
    histories, mean_queries, no_change, seed_entropy = {}, Q(0), Q(0), Q(0)
    for cell in range(1 - horizon, horizon + 1):
        if cell in (1 - horizon, horizon):
            mass = Q(1, 2**horizon)
        else:
            mass = Q(1, 2 ** (2 - cell if cell <= 0 else cell + 1))
        row = replayed[horizon, cell, first, mode]
        histories[row["history"]] = histories.get(row["history"], Q(0)) + mass
        mean_queries += mass * row["unknown_comparisons"]
        no_change += mass * row["no_action_change"]
        seed_entropy += mass * (mass.denominator.bit_length() - 1)
    entropy = Q(0)
    for probability in histories.values():
        if probability.numerator != 1 or probability.denominator & (probability.denominator - 1):
            raise ValueError("observable leaves are not fair-query dyadic probabilities")
        entropy += probability * (probability.denominator.bit_length() - 1)
    if (
        sum(histories.values()) != 1
        or entropy != mean_queries
        or (mean_queries + 2 * no_change != 3)
    ):
        raise ValueError("geometric history information identity failed")
    if seed_entropy != Q(3) - Q(2) ** (2 - horizon):
        raise ValueError("incorrect capped-seed entropy")
    return {
        "horizon": horizon,
        "first": first,
        "mode": mode,
        "history_entropy_bits": str(entropy),
        "expected_information_bearing_observations": str(mean_queries),
        "probability_no_action_change": str(no_change),
        "capped_seed_entropy_bits": str(seed_entropy),
        "infinite_seed_entropy_bits": "3",
    }


def verify_artifact(artifact: dict) -> dict:
    if artifact["protocol"] != "lean-periodic-controller-traces-v1":
        raise ValueError("unknown trace protocol")
    horizons = artifact["horizons"]
    if any(type(t) is not int or not 1 <= t <= 4096 for t in horizons) or (
        horizons != sorted(set(horizons)) or not horizons
    ):
        raise ValueError("invalid horizon list")
    expected = {
        (t, k, first, mode)
        for t in horizons
        for k in range(1 - t, t + 1)
        for first in (True, False)
        for mode in (0, 1)
    }
    values, replayed = {}, {}
    for row in artifact["cases"]:
        key = tuple(row[k] for k in ("horizon", "cell", "first", "mode"))
        if key not in expected or key in values:
            raise ValueError("unexpected or duplicate periodic trace")
        replayed[key] = replay_case(row)
        values[key] = replayed[key]["regret"]
    if set(values) != expected:
        raise ValueError("incomplete policy/cell coverage")
    for horizon in horizons:
        constant = Q(5, 6) if horizon % 2 == 0 else Q(2, 3)
        for cell in range(1 - horizon, horizon + 1):
            mean = sum(
                Q(2 if mode == horizon % 2 else 1, 6) * values[horizon, cell, first, mode]
                for first in (True, False)
                for mode in (0, 1)
            )
            if mean < Q(horizon, 2) - constant:
                raise ValueError("four-policy regret bound failed")
    profiles = [
        geometric_information(replayed, t, first, mode)
        for t in horizons
        for first in (True, False)
        for mode in (0, 1)
    ]
    return {
        "horizons": len(horizons),
        "private_cells": sum(2 * t for t in horizons),
        "executions": len(values),
        "decisions": sum(t for t, _, _, _ in values),
        "all_original_global_comparators_checked": True,
        "geometric_information_profiles_checked": len(profiles),
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
