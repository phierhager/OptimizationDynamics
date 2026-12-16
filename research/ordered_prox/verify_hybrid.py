"""Independent equal-law and resource checks for bounded-prefix samplers."""

from __future__ import annotations

import json
import statistics
import sys
from fractions import Fraction as Q
from pathlib import Path

from verify_codec import interval
from verify_lazy import canonical_numerator, expected_regret_interval, logarithm_enclosure, verify


def cutoff_bounds(cap: int, cutoff: int, support: int, span: Q | None = None) -> dict:
    """The written tail envelope, summed exactly; support is audit information."""
    if not 0 <= cutoff <= cap or support < 2 or (span is not None and not 0 <= span <= 1):
        raise ValueError("invalid cap, cutoff or support")

    def tail(m: int) -> Q:
        return min(
            Q(1),
            Q(3 * (support - 1), 2**m),
            span + Q(3, 2**m) if span is not None else Q(1),
        )

    attempts = sum((tail(m) for m in range(cutoff)), Q(0))
    leaf = tail(cutoff)
    return {
        "expected_prefix_attempts_upper": str(attempts),
        "fallback_probability_upper": str(leaf),
        "expected_requested_bits_upper": str(attempts + (cap - cutoff) * leaf),
    }


def geometry_bounds(cap: int, cutoff: int, geometry: list[dict]) -> dict:
    """Average conditional bounds using exact hull crossing spans, not future actions."""
    rows = [cutoff_bounds(cap, cutoff, r["support"], Q(r["boundary_span_upper"])) for r in geometry]
    return {key: str(sum((Q(row[key]) for row in rows), Q(0)) / len(rows)) for key in rows[0]}


def check_rounding_counterexample(record: dict) -> None:
    """A true-log rounding can change the old finite policy while meeting its CDF budget."""
    bits, j = record["bits"], record["index"]
    old, new = record["canonical_numerator"], record["correct_log_numerator"]
    if old != canonical_numerator(bits, j) or new != old + 1:
        raise ValueError("invalid canonical-rounding counterexample")
    odds = Q(2 * j + 1, 2 ** (bits + 1) - 2 * j - 1)
    lo, hi = logarithm_enclosure(odds, record["log_reference_order"])
    unit = 2 ** (bits + 10)
    if not Q(2 * new - 1, 2 * unit) < lo <= hi < Q(2 * new + 1, 2 * unit):
        raise ValueError("true logarithm is not certified in the adjacent rounding bin")
    target = Q(2 * j + 1, 2 ** (bits + 1))
    for numerator in (old, new):
        a, b = interval(Q(numerator, unit), 16)
        if max(abs(a - target), abs(b - target)) > Q(1, 256 * 2**bits):
            raise ValueError("counterexample does not meet the CDF budget")
    eta, loss = Q(record["eta"]), Q(record["warmup_loss_gap"])
    if not eta > 0 or not 0 <= loss <= 1 or not Q(old, unit) < eta * loss < Q(new, unit):
        raise ValueError("counterexample does not reverse the bounded two-action decision")


def verify_case(case: dict, cap: int) -> dict:
    """Check every mode and a common deterministic expected-policy interval."""
    expected = expected_regret_interval(case["input"], Q(case["eta"]), cap, include_geometry=True)
    if expected != case["expected_policy_interval"]:
        raise ValueError("incorrect common policy expectation")
    horizon = case["input"]["horizon"]
    for mode, lazy, cutoff, arithmetic in (
        ("rational_eager", False, 0, "rational"),
        ("dyadic_eager", False, 0, "dyadic"),
        ("dyadic_lazy", True, cap, "dyadic"),
        ("dyadic_cut4", True, min(4, cap), "dyadic"),
    ):
        row = case["methods"][mode]
        actor = row["actor"]
        if actor["rounded_comparisons"] is not False:
            raise ValueError("hybrid benchmark requires exact query inputs")
        if (actor["cap"], Q(actor["eta"]), actor["lazy"], actor["cutoff"], actor["arithmetic"]) != (
            cap,
            Q(case["eta"]),
            lazy,
            cutoff,
            arithmetic,
        ):
            raise ValueError("inconsistent sampler mode or common policy")
        audit = verify(case["input"], actor)
        if (
            audit != row["audit"]
            or row["mean_requested_bits_per_round"] != audit["requested_bits"] / horizon
        ):
            raise ValueError("incorrect saved audit or bit summary")
        runs = row["online_seconds_runs3"]
        if (
            len(runs) != 3
            or any(type(v) not in (int, float) or v < 0 for v in runs)
            or statistics.median(runs) != row["online_seconds_median3"]
        ):
            raise ValueError("incorrect timing median summary")
        bound = cutoff_bounds(cap, cutoff, expected["max_active_support"])
        if bound != row["cutoff_tail_bounds"]:
            raise ValueError("incorrect cutoff resource bound")
        if (
            geometry_bounds(cap, cutoff, expected["round_geometry"])
            != row["geometry_cutoff_bounds"]
        ):
            raise ValueError("incorrect geometry-dependent resource bound")
    a = case["methods"]["rational_eager"]["actor"]
    b = case["methods"]["dyadic_eager"]["actor"]
    if a["action_packet_hex"] != b["action_packet_hex"]:
        raise ValueError("eager arithmetic backends disagree on the same random words")
    if a["requested_bits"] != cap * horizon or a["requested_bits"] != b["requested_bits"]:
        raise ValueError("incorrect eager random-bit count")
    return expected


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    check_rounding_counterexample(artifact["canonical_rounding_counterexample"])
    for case in artifact["cases"]:
        expected = verify_case(case, artifact["cap"])
        summary = {k: v for k, v in expected.items() if k != "round_geometry"}
        print(case["name"], json.dumps(summary, sort_keys=True))
