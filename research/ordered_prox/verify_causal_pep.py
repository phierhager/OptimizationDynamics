"""Standard-library audit of a scalar-reuse minimax game certificate.

The upper calculation uses bit masks of possible noise cells. The lower
calculation checks causal flow and separately scores each pure noise cell.
No numerical solver, producer, NumPy or SciPy is imported.
"""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import sys
from collections import defaultdict, deque
from fractions import Fraction as Q
from pathlib import Path


def build(horizon: int) -> list[tuple[int, int, int]]:
    """All public information states from action observations and chosen losses."""
    initial = (0, 0, (1 << (2 * horizon)) - 1)
    queue, seen, states = deque([initial]), {initial}, []
    while queue:
        time, signed, possible = current = queue.popleft()
        states.append(current)
        if time == horizon - 1:
            continue
        left = possible & ((1 << (signed + horizon)) - 1)
        for change in (-1, 1):
            for subset in (left, possible ^ left):
                child = (time + 1, signed + change, subset)
                if subset and child not in seen:
                    seen.add(child)
                    queue.append(child)
    return states


def endpoints(mask: int) -> tuple[int, int]:
    """Check that the public comparisons describe one interval."""
    lower, upper = (mask & -mask).bit_length() - 1, mask.bit_length()
    if mask != ((1 << (upper - lower)) - 1) << lower:
        raise ValueError("the comparison posterior is not an interval")
    return lower, upper


def upper_value(horizon: int, probabilities: list[Q], states: list[tuple]) -> Q:
    """Bellman induction with exact mass and a branchwise terminal comparator."""
    mass = {0: Q(0)}

    def probability(mask: int) -> Q:
        if mask not in mass:
            mass[mask] = sum((p for i, p in enumerate(probabilities) if mask & (1 << i)), Q(0))
        return mass[mask]

    value = {}
    for time, signed, mask in reversed(states):
        left = mask & ((1 << (signed + horizon)) - 1)
        outcomes = []
        for change in (-1, 1):
            charge = left if change == -1 else mask ^ left
            score = probability(charge)
            for subset in (left, mask ^ left):
                if not subset:
                    continue
                if time + 1 == horizon:
                    # Totals are (T-s)/2 and (T+s)/2 on this realized path.
                    comparator = min(
                        (horizon - signed - change) // 2,
                        (horizon + signed + change) // 2,
                    )
                    score -= comparator * probability(subset)
                else:
                    score += value[time + 1, signed + change, subset]
            outcomes.append(score)
        value[time, signed, mask] = max(outcomes)
    return value[states[0]]


def verify_case(case: dict) -> dict:
    """Weak-duality certificate of both optimization bounds, without tolerances."""
    horizon, mode = case["horizon"], case["representation"]
    if type(horizon) is not int or not 1 <= horizon <= 64 or mode not in ("weights", "prefix"):
        raise ValueError("invalid scalar-reuse game")
    probabilities = [Q(x) for x in case["weights"]]
    if len(probabilities) != 2 * horizon or sum(probabilities) != 1 or min(probabilities) < 0:
        raise ValueError("invalid finite scalar law")
    states = build(horizon)
    state_set = set(states)
    flows = {}
    for record in case["dual"]:
        t, signed, lo, hi = record["state"]
        if not all(type(x) is int for x in (t, signed, lo, hi)) or not 0 <= lo < hi <= 2 * horizon:
            raise ValueError("invalid dual state")
        key = (t, signed, ((1 << (hi - lo)) - 1) << lo)
        pair = tuple(Q(x) for x in record["flow"])
        if key not in state_set or key in flows or len(pair) != 2 or min(pair) < 0 or not any(pair):
            raise ValueError("invalid or duplicate dual flow")
        flows[key] = pair
    incoming = defaultdict(Q)
    incoming[states[0]] = Q(1)
    coefficients = 0
    for time, signed, mask in states:
        pair = flows.get((time, signed, mask), (Q(0), Q(0)))
        if sum(pair) != incoming[time, signed, mask]:
            raise ValueError("dual flow does not conserve causal reach")
        lo, hi = endpoints(mask)
        if not (lo == 0 or hi == 2 * horizon or hi == lo + 1):
            raise ValueError("first action change did not identify one comparison cell")
        cut = min(hi, max(lo, signed + horizon))
        left = mask & ((1 << (signed + horizon)) - 1)
        for j, change in enumerate((-1, 1)):
            if time + 1 < horizon:
                for subset in (left, mask ^ left):
                    if subset:
                        incoming[time + 1, signed + change, subset] += pair[j]
            comparator = (horizon - abs(signed + change)) // 2 if time + 1 == horizon else 0
            segments = [
                (lo, cut, int(change == -1) - comparator),
                (cut, hi, int(change == 1) - comparator),
            ]
            segments = [(a, b, c) for a, b, c in segments if a < b]
            if mode == "weights":
                mass_entries = sum((b - a) for a, b, c in segments if c)
            else:
                values = [c for _, _, c in segments]
                mass_entries = int(values[0] != 0) + int(values[-1] != 0)
                mass_entries += sum(a != b for a, b in zip(values[:-1], values[1:], strict=True))
            children = int(bool(left)) + int(bool(mask ^ left)) if time + 1 < horizon else 0
            coefficients += 1 + children + mass_entries
    if mode == "prefix":
        coefficients += 4 * horizon
    # Score the actual randomized causal adversary separately for each private cell.
    payoffs = []
    for cell in range(2 * horizon):
        payoff = Q(0)
        for (time, signed, mask), (charge_left, charge_right) in flows.items():
            if not mask & (1 << cell):
                continue
            payoff += charge_left if cell < signed + horizon else charge_right
            if time + 1 == horizon:
                payoff -= charge_left * min(
                    (horizon - signed + 1) // 2, (horizon + signed - 1) // 2
                )
                payoff -= charge_right * min(
                    (horizon - signed - 1) // 2, (horizon + signed + 1) // 2
                )
        payoffs.append(payoff)
    lower, upper = min(payoffs), upper_value(horizon, probabilities, states)
    if (str(lower), str(upper), lower == upper) != (
        case["lower"],
        case["upper"],
        case["exact_minimax"],
    ) or lower > upper:
        raise ValueError("incorrect certified minimax value or gap")
    all_numbers = probabilities + [x for pair in flows.values() for x in pair]
    expected_resources = {
        "states": len(states),
        "variables": len(states) + 2 * horizon + int(mode == "prefix"),
        "inequalities": 2 * len(states) + (2 * horizon if mode == "prefix" else 0),
        "inequality_nonzero_coefficients": coefficients,
        "equality_nonzero_coefficients": 2 * horizon if mode == "weights" else 0,
        "fixed_mass_coordinates": 2 if mode == "prefix" else 0,
        "nonnegative_mass_coordinates": 2 * horizon if mode == "weights" else 0,
        "support": sum(x > 0 for x in probabilities),
        "max_rational_denominator_bits": max(x.denominator.bit_length() for x in all_numbers),
    }
    if expected_resources != case["resources"]:
        raise ValueError("incorrect LP or certificate resource record")
    if any(
        type(x) not in (int, float) or not math.isfinite(x) or x < 0
        for x in case.get("seconds", {}).values()
    ):
        raise ValueError("invalid observed timing")
    return {
        "horizon": horizon,
        "lower": str(lower),
        "upper": str(upper),
        "exact_minimax": lower == upper,
        "comparison_cells": 2 * horizon,
        "public_states": len(states),
        "pure_noise_payoffs_checked": len(payoffs),
    }


def verify_measurement(row: dict) -> dict:
    """Audit complete-job identities; durations/RSS remain observations."""
    horizon = row["horizon"]
    expected_names = {
        "weights_default": ("weights", 1e-7),
        "prefix_default": ("prefix", 1e-7),
        "weights_tight": ("weights", 1e-9),
        "prefix_tight": ("prefix", 1e-9),
    }
    if set(row["configurations"]) != set(expected_names):
        raise ValueError("incomplete solver comparison")
    statuses, bounds = {}, set()
    for name, settings in row["configurations"].items():
        rep, tol = expected_names[name]
        if (settings["representation"], settings["requested_solver_tolerance"]) != (rep, tol):
            raise ValueError("incorrect solver comparison parameters")
        case = settings["case"]
        audit = None
        if case is not None:
            if (case["horizon"], case["representation"], case["requested_solver_tolerance"]) != (
                horizon,
                rep,
                tol,
            ):
                raise ValueError("certificate belongs to a different configuration")
            audit = verify_case(case)
            bounds.add((case["lower"], case["upper"]))
        jobs = settings["runs3"]
        if len(jobs) != 3:
            raise ValueError("three fresh process runs required")
        accepted = 0
        for job in jobs:
            worker = job["worker"]
            phases = worker["phases_seconds"]
            for duration in (job["wall_seconds"], worker["worker_seconds"]):
                if (
                    type(duration) not in (int, float)
                    or not math.isfinite(duration)
                    or duration < 0
                ):
                    raise ValueError("invalid complete process duration")
            if any(
                type(x) not in (int, float) or not math.isfinite(x) or x < 0
                for x in phases.values()
            ):
                raise ValueError("invalid observed timing")
            if (
                abs(sum(phases.values()) - worker["worker_seconds"]) > 1e-6
                or job["wall_seconds"] < worker["worker_seconds"]
            ):
                raise ValueError("incomplete worker timing")
            if not 0 < worker["resident_bytes"] <= worker["peak_process_rss_bytes"]:
                raise ValueError("invalid native memory observation")
            if worker["status"] == "certified":
                accepted += 1
                if audit is None or worker["audit"] != audit:
                    raise ValueError("missing certified proof or incorrect audit")
                payload = json.dumps(
                    {"case": case, "audit": audit}, sort_keys=True, separators=(",", ":")
                ).encode()
                if (
                    hashlib.sha256(payload).hexdigest() != worker["proof_sha256"]
                    or len(payload) != worker["proof_json_bytes"]
                ):
                    raise ValueError("incorrect complete proof hash or size")
                if worker["memory_source"] != "/proc/self/status after proof serialization":
                    raise ValueError("incorrect memory scope")
            elif worker["status"] == "rejected":
                if (
                    not worker["reason"]
                    or worker["memory_source"]
                    != "/proc/self/status after exact certificate rejection"
                ):
                    raise ValueError("incorrect rejection record")
            else:
                raise ValueError("unknown certification status")
        if not accepted and case is not None:
            raise ValueError("a proof was saved without a successful recorded run")
        if statistics.median(j["wall_seconds"] for j in jobs) != settings["cold_seconds_median3"]:
            raise ValueError("incorrect timing median")
        statuses[name] = accepted
    if len(bounds) != 1:
        raise ValueError("successful procedures did not certify the same minimax value")
    return {"horizon": horizon, "certified_runs_of_three": statuses, "bounds": sorted(bounds)}


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    if "measurements" in artifact:
        for row in artifact["measurements"]:
            print(json.dumps(verify_measurement(row), sort_keys=True))
    else:
        for case in artifact["cases"]:
            print(case["representation"], json.dumps(verify_case(case), sort_keys=True))
