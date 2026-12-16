"""Explicit periodic adversaries and a geometric primal law, with no LP solve.

The output uses the existing finite-game certificate format. Generic exact
verification remains in verify_causal_pep.py, which does not import this actor.
The all-horizon parity theorem has a written proof; priority remains open.
"""

from __future__ import annotations

import json
from collections import defaultdict, deque
from fractions import Fraction as Q
from pathlib import Path

from causal_pep import graph


def geometric_weights(horizon: int) -> list[Q]:
    """Collapse the infinite bilateral geometric law into comparison cells."""
    result = []
    for cell in range(2 * horizon):
        site = cell - horizon + 1
        if cell in (0, 2 * horizon - 1):
            result.append(Q(1, 2**horizon))
        else:
            result.append(Q(1, 2 ** (2 - site if site <= 0 else site + 1)))
    if sum(result) != 1:
        raise ArithmeticError("geometric comparison masses must sum to one")
    return result


def strategy_flows(horizon: int) -> dict:
    """Four causal trees, merged only into the generic public information states.

    The private cell is never an input to a prediction. A branch supplies the
    observed action after the prediction and loss are fixed. Reach is constant
    on each branch's entire noise-cell interval, rather than multiplied by a
    proposed learner law.
    """
    flows = defaultdict(lambda: [Q(0), Q(0)])
    for first in (True, False):
        for mode in (0, 1):
            weight = Q(2 if mode == horizon % 2 else 1, 6)
            # time, signed, lower, upper, initial observation, phase, previous, cut
            queue = deque([(0, 0, 0, 2 * horizon, None, None, 0, None)])
            while queue:
                time, signed, lo, hi, side, phase, previous, known = queue.popleft()
                if time == 0:
                    prediction = first
                elif known is not None:
                    prediction = known <= signed
                else:
                    prediction = not side if time % 4 == phase else side
                change = -1 if prediction else 1
                flows[time, signed, lo, hi][int(change == 1)] += weight
                if time + 1 == horizon:
                    continue
                cut = min(hi, max(lo, signed + horizon))
                for a, b, observed in ((lo, cut, True), (cut, hi, False)):
                    if a == b:
                        continue
                    next_side, next_phase, next_known = side, phase, known
                    if time == 0:
                        next_side = observed
                        next_phase = (mode + 1 + 2 * int(observed != first)) % 4
                    elif known is None and observed != side:
                        next_known = max(previous, signed)
                    queue.append(
                        (
                            time + 1,
                            signed + change,
                            a,
                            b,
                            next_side,
                            next_phase,
                            signed,
                            next_known,
                        )
                    )
    return flows


def flow_lower(horizon: int, flows: dict) -> Q:
    """Score the proposed causal flow with a common denominator of six.

    Conservation is independently checked by the generic verifier, rather
    than trusted because this constructor generated the proposal.
    """
    differences = [0] * (2 * horizon + 1)
    for (time, signed, lo, hi), pair in flows.items():
        cut = min(hi, max(lo, signed + horizon))
        for flow, change in zip(pair, (-1, 1), strict=True):
            scaled = 6 * flow
            if scaled.denominator != 1:
                raise ArithmeticError("periodic policy flow must have denominator dividing six")
            reach = scaled.numerator
            a, b = (lo, cut) if change == -1 else (cut, hi)
            differences[a] += reach
            differences[b] -= reach
            if time + 1 == horizon:
                comparator = (horizon - abs(signed + change)) // 2
                differences[lo] -= comparator * reach
                differences[hi] += comparator * reach
    total, worst = 0, None
    for change in differences[:-1]:
        total += change
        worst = total if worst is None else min(worst, total)
    return Q(worst, 6)


def geometric_upper(horizon: int, nodes: list[tuple], weights: list[Q]) -> Q:
    """Exact best response using dyadic integer masses, without rational DP steps."""
    scale = 2**horizon
    prefix = [0]
    for mass in weights:
        scaled = mass * scale
        if scaled.denominator != 1:
            raise ArithmeticError("geometric cell masses must have a common dyadic scale")
        prefix.append(prefix[-1] + scaled.numerator)
    values = {}
    for time, signed, lo, hi in reversed(nodes):
        cut = min(hi, max(lo, signed + horizon))
        outcomes = []
        for change in (-1, 1):
            score = prefix[cut] - prefix[lo] if change == -1 else prefix[hi] - prefix[cut]
            if time + 1 == horizon:
                score -= ((horizon - abs(signed + change)) // 2) * (prefix[hi] - prefix[lo])
            else:
                for a, b in ((lo, cut), (cut, hi)):
                    if a < b:
                        score += values[time + 1, signed + change, a, b]
            outcomes.append(score)
        values[time, signed, lo, hi] = max(outcomes)
    return Q(values[0, 0, 0, 2 * horizon], scale)


def formulation_resources(
    horizon: int, nodes: list[tuple], weights: list[Q], dual: list[Q]
) -> dict:
    """Count the generic cumulative LP without constructing or solving it."""
    coefficients = 4 * horizon  # cumulative monotonicity inequalities
    for time, signed, lo, hi in nodes:
        cut = min(hi, max(lo, signed + horizon))
        for change in (-1, 1):
            row = defaultdict(int)
            a, b = (lo, cut) if change == -1 else (cut, hi)
            row[b] += 1
            row[a] -= 1
            if time + 1 == horizon:
                comparator = (horizon - abs(signed + change)) // 2
                row[hi] -= comparator
                row[lo] += comparator
                children = 0
            else:
                children = int(lo < cut) + int(cut < hi)
            coefficients += 1 + children + sum(value != 0 for value in row.values())
    return {
        "states": len(nodes),
        "variables": len(nodes) + 2 * horizon + 1,
        "inequalities": 2 * len(nodes) + 2 * horizon,
        "inequality_nonzero_coefficients": coefficients,
        "equality_nonzero_coefficients": 0,
        "fixed_mass_coordinates": 2,
        "nonnegative_mass_coordinates": 0,
        "support": sum(w > 0 for w in weights),
        "max_rational_denominator_bits": max(x.denominator.bit_length() for x in weights + dual),
    }


def construct(horizon: int) -> dict:
    nodes = graph(horizon)
    weights, flows = geometric_weights(horizon), strategy_flows(horizon)
    dual = [x for pair in flows.values() for x in pair]
    lower = flow_lower(horizon, flows)
    upper = geometric_upper(horizon, nodes, weights)
    return {
        "horizon": horizon,
        "representation": "prefix",
        "construction": "four periodic policies and one bilateral geometric law; no LP solve",
        "resource_scope": "generic LP dimensions for interoperability; no LP matrix is allocated",
        "weights": [str(w) for w in weights],
        "lower": str(lower),
        "upper": str(upper),
        "exact_minimax": lower == upper,
        "dual": [
            {"state": list(node), "flow": [str(x) for x in flows[node]]}
            for node in nodes
            if node in flows
        ],
        "resources": formulation_resources(horizon, nodes, weights, dual),
    }


if __name__ == "__main__":
    from verify_causal_pep import verify_case

    cases = []
    for horizon in (*range(1, 17), 20, 24, 28, 32, 48, 64):
        case = construct(horizon)
        verify_case(case)
        print(horizon, case["lower"], case["upper"], flush=True)
        cases.append(case)
    target = Path(__file__).parent / "results" / "periodic_pep.json"
    target.write_text(
        json.dumps(
            {
                "date": "2026-12-16",
                "base_research_commit": "6f38976",
                "scope": (
                    "finite exact certificates; the all-horizon parity proof is written, not Lean"
                ),
                "cases": cases,
            },
            indent=2,
        )
        + "\n"
    )
