"""Construct an oblivious regret adversary for any fixed finite scalar-FPL law.

This accompanies the written universal proof. Instances are independently
checked by verify_finite_lower.py; no claim of external priority is made.
"""

from __future__ import annotations

import json
from fractions import Fraction as Q
from pathlib import Path

from learning import build_table
from verify_finite_lower import verify


def construct(law: tuple[tuple[Q, Q], ...], eta: Q, horizon: int) -> dict:
    """Use a distant-tail adversary or warm up to a central atom and cycle."""
    if not law or any(w <= 0 for _, w in law) or sum((w for _, w in law), Q(0)) != 1:
        raise ValueError("a finite positive probability law is required")
    if eta <= 0 or type(horizon) is not int or horizon < 4 or horizon % 4:
        raise ValueError("positive rate and a horizon divisible by four required")
    k = horizon // 4
    positive = sum((w for z, w in law if z > k * eta), Q(0))
    negative = sum((w for z, w in law if z < -k * eta), Q(0))
    losses: list[tuple[Q, Q]] = []
    tail_threshold = Q(2, len(law) + 2)
    if positive + negative >= tail_threshold:
        kind = "tail"
        loss = (Q(0), Q(1)) if positive >= negative else (Q(1), Q(0))
        losses = [loss] * k
    else:
        kind = "central_atom"
        central = [(z, w) for z, w in law if abs(z) <= k * eta]
        z, _ = max(central, key=lambda atom: atom[1])
        target = z - eta / 2
        remaining = abs(target / eta)
        while remaining:
            step = min(Q(1), remaining)
            losses.append((Q(0), step) if target >= 0 else (step, Q(0)))
            remaining -= step
        cycles = (horizon - len(losses)) // 2
        losses.extend([(Q(0), Q(1)), (Q(1), Q(0))] * cycles)
    losses.extend([(Q(0), Q(0))] * (horizon - len(losses)))
    return {
        "law": [[str(z), str(w)] for z, w in law],
        "eta": str(eta),
        "horizon": horizon,
        "construction": kind,
        "losses": [[str(a), str(b)] for a, b in losses],
        "lower_bound": str(Q(horizon, 4 * (len(law) + 2))),
    }


def run() -> dict:
    """Retain uniform logistic-table and deliberately distant/weighted examples."""
    cases = []
    for bits in (0, 1, 2, 3, 4, 6):
        table = build_table(bits)
        law = tuple(
            (Q(z, 2 ** table["precision"]), Q(1, 2**bits)) for z in table["dyadic_numerators"]
        )
        data = construct(law, Q(1, 8), 256)
        cases.append(
            {"name": f"logistic_table_b{bits}", "certificate": data, "audit": verify(data)}
        )
    for name, law in (
        ("distant_tails", ((Q(-100), Q(1, 2)), (Q(100), Q(1, 2)))),
        ("weighted_center", ((Q(-9), Q(1, 10)), (Q(0), Q(4, 5)), (Q(9), Q(1, 10)))),
    ):
        data = construct(law, Q(1, 8), 256)
        cases.append({"name": name, "certificate": data, "audit": verify(data)})
    return {
        "scope": "fixed finite scalar-FPL laws, unit interval, two actions, oblivious losses",
        "date": "2026-12-16",
        "cases": cases,
    }


if __name__ == "__main__":
    destination = Path(__file__).parent / "results" / "finite_law_adversaries.json"
    destination.write_text(json.dumps(run(), indent=2) + "\n")
