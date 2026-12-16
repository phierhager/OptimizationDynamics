"""Reproduce spectral-prox computation and precision measurements.

PAVA is an established algorithm and SciPy's implementation is an explicit
baseline. Any advantage over a generic constrained optimizer is not a claim
of improving the state of the art in isotonic regression.
"""

from __future__ import annotations

import json
import platform
import random
import statistics
import time
from collections.abc import Callable
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import scipy
from prox import OrderedProblem, encode
from scipy.optimize import Bounds, LinearConstraint, isotonic_regression, minimize
from scipy.special import logit, xlogy
from verify import verify


def make_case(n: int, dense: bool) -> OrderedProblem:
    """Use sparse random envelopes and dense envelopes with uneven cut lengths."""
    rng = random.Random(20261216 + n)
    lengths = [Q(1, 2 ** rng.randrange(0, 17)) for _ in range(n - 1)] if dense else [Q(1)] * (n - 1)
    total = sum(lengths, Q(0))
    weights = [d / total for d in lengths]
    x = [Q(0)]
    for w in weights:
        x.append(x[-1] + w)
    if dense:
        scores = [Q(0)]
        for i, w in enumerate(weights):
            raw_logit = -4 + Q(8 * i, max(1, n - 2))
            scores.append(scores[-1] - w * raw_logit)
    else:
        scores = [Q(rng.randrange(-128, 129), 64) for _ in range(n)]
    return OrderedProblem(tuple(x), tuple(scores))


def median_time(call: Callable[[], object], repeats: int = 3) -> tuple[float, object]:
    """Time complete calls, with results retained and no best-run selection."""
    timings = []
    value: object = None
    for _ in range(repeats):
        before = time.perf_counter()
        value = call()
        timings.append(time.perf_counter() - before)
    return statistics.median(timings), value


def numerical_gap(data: dict) -> str:
    """Cross-check the analytic envelope using 70-digit decimal calculations."""
    with localcontext() as ctx:
        ctx.prec = 70

        def dec(value: str | Q) -> Decimal:
            q = Q(value)
            return Decimal(q.numerator) / Decimal(q.denominator)

        positions = list(map(Q, data["positions"]))
        total = Decimal(0)
        for block, encoded in zip(data["blocks"], data["repaired_logits"], strict=True):
            weight = dec(positions[block["stop"]] - positions[block["start"]])
            truth, approx = dec(block["mean"]), dec(encoded)
            total += weight * (
                (1 + truth.exp()).ln()
                - (1 + approx.exp()).ln()
                - (truth - approx) / (1 + (-approx).exp())
            )
        bound = dec(data["gap_envelope"])
        if total < Decimal("-1e-55") or total > bound + Decimal("1e-55"):
            raise ValueError("high-precision objective error violates the analytic envelope")
        return str(total)


def generic_optimizer(problem: OrderedProblem) -> dict:
    """Use an explicitly generic SLSQP baseline on cumulative probabilities."""
    weights = np.array(list(map(float, problem.weights)))
    a = np.array(list(map(float, problem.increments)))
    n = len(weights)
    difference = np.eye(n, k=1)[:-1] - np.eye(n)[:-1]

    def objective(p: np.ndarray) -> float:
        return float(-a @ p + np.sum(weights * (xlogy(p, p) + xlogy(1 - p, 1 - p))))

    def gradient(p: np.ndarray) -> np.ndarray:
        return weights * logit(p) - a

    before = time.perf_counter()
    result = minimize(
        objective,
        np.full(n, 0.5),
        jac=gradient,
        method="SLSQP",
        bounds=Bounds(1e-12, 1 - 1e-12),
        constraints=LinearConstraint(difference, 0, np.inf),
        options={"ftol": 1e-11, "maxiter": 500},
    )
    elapsed = time.perf_counter() - before
    return {
        "seconds": elapsed,
        "success": bool(result.success),
        "iterations": int(result.nit),
        "objective_value": float(problem.scores[-1]) - float(result.fun),
        "message": str(result.message),
        "timing_repetitions": 1,
    }


def run() -> dict:
    """Measure value evaluation, certification overhead, and bit budgets."""
    records = []
    tolerance = Q(1, 2**24)
    for dense in (False, True):
        for n in (16, 64, 256, 1024):
            problem = make_case(n, dense)
            value_seconds, value_object = median_time(
                lambda problem=problem: problem.value(problem.solve())
            )
            exact_value = float(value_object)
            raw = np.array(
                [float(a / w) for a, w in zip(problem.increments, problem.weights, strict=True)]
            )
            weights = np.array(list(map(float, problem.weights)))

            def scipy_value(raw=raw, weights=weights, problem=problem) -> float:
                fitted = isotonic_regression(raw, weights=weights).x
                return float(problem.scores[-1]) + float(weights @ np.logaddexp(0, fitted))

            scipy_seconds, scipy_result = median_time(scipy_value)
            before = time.perf_counter()
            certificate = encode(problem, tolerance)
            encoding_seconds = time.perf_counter() - before
            before = time.perf_counter()
            checked = verify(certificate)
            verify_seconds = time.perf_counter() - before
            span = problem.positions[-1] - problem.positions[0]
            uniform = 0
            while span / (32 * 4**uniform) > tolerance:
                uniform += 1
            count = len(certificate["blocks"])
            actual_gap = numerical_gap(certificate)
            row = {
                "name": ("dense_uneven" if dense else "sparse_random") + f"_n{n}",
                "certificate": certificate,
                "verification": checked,
                "rational_pooling_and_float64_value_seconds_median3": value_seconds,
                "standard_scipy_pava_value_seconds_median3": scipy_seconds,
                "float_pava_value_difference": abs(float(scipy_result) - exact_value),
                "precision_planning_and_serialization_seconds": encoding_seconds,
                "rational_verification_seconds": verify_seconds,
                "reference_value_float64": exact_value,
                "high_precision_logit_objective_gap": actual_gap,
                "uniform_fractional_bits": count * uniform,
                "mixed_fractional_bits": certificate["fractional_bit_cost"],
                "pooled_blocks": count,
                "labels": n,
            }
            if n <= 64:
                row["generic_slsqp"] = generic_optimizer(problem)
                row["generic_slsqp"]["objective_gap_vs_reference"] = (
                    exact_value - row["generic_slsqp"]["objective_value"]
                )
            records.append(row)
            print(
                f"{row['name']}: {count} pools; bits {row['mixed_fractional_bits']} "
                f"vs {row['uniform_fractional_bits']}; value {value_seconds:.6f}s, "
                f"SciPy PAVA {scipy_seconds:.6f}s",
                flush=True,
            )
    return {
        "date": "2026-12-16",
        "base_research_commit": "43b19da",
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "scope": "collinear rank-one spectral limit; natural logarithms",
        "precision_scope": "fractional logit bits only; final sigmoid rounding excluded",
        "cases": records,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "ordered_frontiers.json"
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(run(), indent=2) + "\n")
