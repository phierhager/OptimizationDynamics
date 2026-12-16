"""Replay the best response from all comparison bounds, then integrate its law.

This checker imports no actor. The value reference uses a maximum recurrence,
independent of the certificate producer's quotient/residue formula.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from pathlib import Path


def value_reference(horizon: int) -> Q:
    if horizon == 1:
        return Q(1, 2)
    if horizon == 2:
        return Q(3, 4)
    boundary = [Q(1), Q(1), Q(1, 2)]
    for n in range(3, horizon):
        boundary.append((max(boundary[n - 1], boundary[n - 3]) + (n - 1) % 2 - 1) / 2)
    return Q(horizon - 1, 2) + (boundary[horizon - 1] + boundary[horizon - 3]) / 4


def verify_case(row: dict) -> int:
    horizon, cell, first = (row[k] for k in ("horizon", "cell", "first"))
    if (
        type(horizon) is not int
        or not 1 <= horizon <= 4096
        or type(cell) is not int
        or type(first) is not bool
        or len(row["losses"]) != horizon
    ):
        raise ValueError("invalid public-response trace")
    signed = learner = mistakes = left_total = right_total = 0
    lower = upper = None
    for time, loss in enumerate(row["losses"]):
        remaining = horizon - time
        if time == 0:
            prediction = first
        elif lower is not None and upper is not None:
            if upper - lower != 1:
                raise ValueError("nonunit identified comparison interval")
            prediction = upper <= signed
        elif upper is not None:
            prediction = signed >= upper or remaining <= 2
        else:
            prediction = signed > lower and remaining >= 3
        if type(loss) is not int or loss != (-1 if prediction else 1):
            raise ValueError("loss does not follow the public remaining-horizon rule")
        observed = cell <= signed
        mistakes += int(prediction != observed)
        learner += int(prediction == observed)
        left_total += int(loss == -1)
        right_total += int(loss == 1)
        if observed:
            upper = signed if upper is None else min(upper, signed)
        else:
            lower = signed if lower is None else max(lower, signed)
        signed += loss
    if (
        type(row["mistakes"]) is not int
        or type(row["final_score"]) is not int
        or (mistakes, signed) != (row["mistakes"], row["final_score"])
    ):
        raise ValueError("incorrect executed counters")
    regret = learner - min(left_total, right_total)
    if 2 * regret != horizon - 2 * mistakes + abs(signed):
        raise ValueError("incorrect global comparator identity")
    return regret


def verify_artifact(artifact: dict) -> dict:
    if artifact["protocol"] != "geometric-public-response-v1":
        raise ValueError("unknown response protocol")
    horizons = artifact["horizons"]
    if (
        not horizons
        or horizons != sorted(set(horizons))
        or any(type(t) is not int or not 1 <= t <= 4096 for t in horizons)
    ):
        raise ValueError("invalid horizon evidence")
    expected = {
        (t, k, first) for t in horizons for k in range(1 - t, t + 1) for first in (True, False)
    }
    values = {}
    for row in artifact["cases"]:
        key = tuple(row[k] for k in ("horizon", "cell", "first"))
        if key not in expected or key in values:
            raise ValueError("duplicate or unexpected response trace")
        values[key] = verify_case(row)
    if set(values) != expected:
        raise ValueError("incomplete cell/first-prediction coverage")
    for t in horizons:
        for first in (True, False):
            mean = Q(0)
            for k in range(1 - t, t + 1):
                if k in (1 - t, t):
                    mass = Q(1, 2**t)
                else:
                    mass = Q(1, 2 ** (2 - k if k <= 0 else k + 1))
                mean += mass * values[t, k, first]
            if mean != value_reference(t):
                raise ValueError("response does not attain the geometric Bellman value")
    return {
        "horizons": len(horizons),
        "cells": sum(2 * t for t in horizons),
        "executions": len(values),
        "decisions": sum(t for t, _, _ in values),
        "geometric_best_response_equalities": 2 * len(horizons),
        "every_global_comparator_checked": True,
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
