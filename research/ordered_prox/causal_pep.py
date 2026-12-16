"""Finite-horizon scalar-reuse games with exact rational certificates.

Bellman/sequence-form LPs are established tools. The specialized state is
the public integer threshold and the posterior interval of comparison
cells. A cumulative-mass basis keeps every LP row sparse. Solver success
is a proposal; only an exact primal/dual certificate is accepted.
"""

from __future__ import annotations

import json
import time
from collections import deque
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

State = tuple[int, int, int, int]


def graph(horizon: int) -> list[State]:
    """All reachable public states, including zero-probability branches."""
    if type(horizon) is not int or not 1 <= horizon <= 64:
        raise ValueError("supported positive horizon required")
    root = (0, 0, 0, 2 * horizon)
    queue, seen, nodes = deque([root]), {root}, []
    while queue:
        t, s, lo, hi = key = queue.popleft()
        nodes.append(key)
        if not (lo == 0 or hi == 2 * horizon or hi == lo + 1):
            raise AssertionError("a non-tail posterior must be one comparison cell")
        if t + 1 == horizon:
            continue
        cut = min(hi, max(lo, s + horizon))
        for delta in (-1, 1):
            for a, b in ((lo, cut), (cut, hi)):
                child = (t + 1, s + delta, a, b)
                if a < b and child not in seen:
                    seen.add(child)
                    queue.append(child)
    return nodes


def law_value(horizon: int, weights: list[Q], nodes: list[State]) -> Q:
    """Exact best-response regret with the pathwise terminal comparator."""
    prefix = [Q(0)]
    for w in weights:
        prefix.append(prefix[-1] + w)
    values = {}
    for t, s, lo, hi in reversed(nodes):
        cut = min(hi, max(lo, s + horizon))
        choices = []
        for delta in (-1, 1):
            value = prefix[cut] - prefix[lo] if delta < 0 else prefix[hi] - prefix[cut]
            for a, b in ((lo, cut), (cut, hi)):
                if a == b:
                    continue
                if t + 1 == horizon:
                    value -= ((horizon - abs(s + delta)) // 2) * (prefix[b] - prefix[a])
                else:
                    value += values[t + 1, s + delta, a, b]
            choices.append(value)
        values[t, s, lo, hi] = max(choices)
    return values[0, 0, 0, 2 * horizon]


def lower_certificate(horizon: int, nodes: list[State], dual: list[Q]) -> Q:
    """Check dual flow and every pure-noise payoff, without tolerances."""
    incoming = {key: Q(0) for key in nodes}
    difference = [Q(0)] * (2 * horizon + 1)

    def add_interval(lo: int, hi: int, value: Q) -> None:
        difference[lo] += value
        difference[hi] -= value

    for j, (t, s, lo, hi) in enumerate(nodes):
        cut = min(hi, max(lo, s + horizon))
        if any(x < 0 for x in dual[2 * j : 2 * j + 2]):
            raise ValueError("rational reconstruction has a negative dual flow")
        if sum(dual[2 * j : 2 * j + 2]) != incoming[t, s, lo, hi] + int(t == 0):
            raise ValueError("rational reconstruction violates exact dual flow")
        for choice, delta in enumerate((-1, 1)):
            flow = dual[2 * j + choice]
            add_interval(lo, cut, flow) if delta < 0 else add_interval(cut, hi, flow)
            for a, b in ((lo, cut), (cut, hi)):
                if a == b:
                    continue
                if t + 1 == horizon:
                    add_interval(a, b, -((horizon - abs(s + delta)) // 2) * flow)
                else:
                    incoming[t + 1, s + delta, a, b] += flow
    payoff, payoffs = Q(0), []
    for change in difference[:-1]:
        payoff += change
        payoffs.append(payoff)
    return min(payoffs)


def solve(horizon: int, representation: str = "prefix", tolerance: float = 1e-7) -> dict:
    """Solve either equivalent LP; return only independently checkable data."""
    if representation not in ("prefix", "weights"):
        raise ValueError("unknown mass representation")
    if not 1e-10 <= tolerance <= 1e-3:
        raise ValueError("unsupported requested feasibility tolerance")
    started = time.perf_counter()
    nodes, bands = graph(horizon), 2 * horizon
    mass_variables = bands + int(representation == "prefix")
    index = {key: mass_variables + j for j, key in enumerate(nodes)}
    row_indices, columns, entries = [], [], []

    def append_row(row: int, data: dict[int, int]) -> None:
        for column, value in data.items():
            if value:
                row_indices.append(row)
                columns.append(column)
                entries.append(value)

    def add_mass(data: dict[int, int], lo: int, hi: int, coefficient: int) -> None:
        if representation == "prefix":
            data[hi] = data.get(hi, 0) + coefficient
            data[lo] = data.get(lo, 0) - coefficient
        else:
            for i in range(lo, hi):
                data[i] = data.get(i, 0) + coefficient

    for j, (t, s, lo, hi) in enumerate(nodes):
        cut = min(hi, max(lo, s + horizon))
        for choice, delta in enumerate((-1, 1)):
            data = {index[t, s, lo, hi]: -1}
            add_mass(data, lo, cut, 1) if delta < 0 else add_mass(data, cut, hi, 1)
            for a, b in ((lo, cut), (cut, hi)):
                if a == b:
                    continue
                if t + 1 == horizon:
                    add_mass(data, a, b, -((horizon - abs(s + delta)) // 2))
                else:
                    child = index[t + 1, s + delta, a, b]
                    data[child] = data.get(child, 0) + 1
            append_row(2 * j + choice, data)
    count = 2 * len(nodes)
    if representation == "prefix":
        for i in range(bands):
            append_row(count + i, {i: 1, i + 1: -1})
        count += bands
        bounds = [(0, 0)] + [(None, None)] * (bands - 1) + [(1, 1)]
        equality = equality_rhs = None
    else:
        bounds = [(0, None)] * bands
        equality = coo_matrix(
            (np.ones(bands), (np.zeros(bands), np.arange(bands))),
            shape=(1, mass_variables + len(nodes)),
        ).tocsr()
        equality_rhs = [1]
    bounds += [(None, None)] * len(nodes)
    matrix = coo_matrix(
        (entries, (row_indices, columns)), shape=(count, len(bounds)), dtype=np.float64
    ).tocsr()
    objective = np.zeros(len(bounds))
    objective[index[0, 0, 0, bands]] = 1
    assembled = time.perf_counter()
    result = linprog(
        objective,
        A_ub=matrix,
        b_ub=np.zeros(count),
        A_eq=equality,
        b_eq=equality_rhs,
        bounds=bounds,
        method="highs",
        options={
            "dual_feasibility_tolerance": tolerance,
            "primal_feasibility_tolerance": tolerance,
        },
    )
    solved = time.perf_counter()
    if not result.success:
        raise ArithmeticError(result.message)

    def rational(x: float) -> Q:
        return Q(float(x)).limit_denominator(10_000_000)

    if representation == "prefix":
        cumulative = [rational(x) for x in result.x[:mass_variables]]
        weights = [b - a for a, b in zip(cumulative[:-1], cumulative[1:], strict=True)]
    else:
        weights = [rational(x) for x in result.x[:bands]]
    dual = [rational(-x) for x in result.ineqlin.marginals[: 2 * len(nodes)]]
    if sum(weights) != 1 or min(weights) < 0:
        raise ValueError("rational reconstruction is not a probability law")
    lower = lower_certificate(horizon, nodes, dual)
    upper = law_value(horizon, weights, nodes)
    if lower > upper:
        raise ArithmeticError("inconsistent exact primal/dual certificates")
    reconstructed = time.perf_counter()
    return {
        "horizon": horizon,
        "representation": representation,
        "requested_solver_tolerance": tolerance,
        "weights": [str(w) for w in weights],
        "lower": str(lower),
        "upper": str(upper),
        "exact_minimax": lower == upper,
        "dual": [
            {"state": list(key), "flow": [str(dual[2 * j]), str(dual[2 * j + 1])]}
            for j, key in enumerate(nodes)
            if dual[2 * j] or dual[2 * j + 1]
        ],
        "resources": {
            "states": len(nodes),
            "variables": len(bounds),
            "inequalities": count,
            "inequality_nonzero_coefficients": matrix.nnz,
            "equality_nonzero_coefficients": bands if representation == "weights" else 0,
            "fixed_mass_coordinates": 2 if representation == "prefix" else 0,
            "nonnegative_mass_coordinates": bands if representation == "weights" else 0,
            "support": sum(w > 0 for w in weights),
            "max_rational_denominator_bits": max(
                x.denominator.bit_length() for x in weights + dual
            ),
        },
        "seconds": {
            "assemble": assembled - started,
            "solve": solved - assembled,
            "exact_reconstruction_and_checks": reconstructed - solved,
        },
    }


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--horizons", nargs="+", type=int, default=[*range(1, 26), 32])
    parser.add_argument("--tolerance", type=float, default=1e-7)
    args = parser.parse_args()
    cases, failures = [], []
    for horizon in args.horizons:
        for mode in ("weights", "prefix"):
            try:
                case = solve(horizon, mode, args.tolerance)
                case.pop("seconds")
                cases.append(case)
                print(horizon, mode, case["lower"], case["upper"], case["resources"], flush=True)
            except ValueError as error:
                if not str(error).startswith("rational reconstruction"):
                    raise
                failures.append(
                    {
                        "horizon": horizon,
                        "representation": mode,
                        "tolerance": args.tolerance,
                        "reason": str(error),
                    }
                )
                print(horizon, mode, "REJECTED", str(error), flush=True)
    artifact = {
        "date": "2026-12-16",
        "base_research_commit": "0cf0475",
        "model": (
            "one scalar, constant positive rate, causal endpoint losses, exact external regret"
        ),
        "scope": "exact rational certificates for a restricted game; external priority open",
        "cases": cases,
        "rejected_reconstructions": failures,
    }
    target = Path(__file__).parent / "results" / "causal_pep.json"
    target.write_text(json.dumps(artifact, indent=2) + "\n")
