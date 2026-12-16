"""Reproduce small exact precision frontiers; these are bit budgets, not speedups."""

from __future__ import annotations

import itertools
import json
import platform
import time
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import scipy
from allocation import Problem, norm_schedule, record, solve, uniform_schedule
from verify import verify


def simulate_gradient(name: str, problem: Problem, bits: tuple[int, ...]) -> tuple[Q, Q]:
    """Check every noisy trajectory directly against the propagated error model."""
    if name not in {"gradient_alternating", "gradient_oblique"}:
        raise ValueError("a specified quadratic dynamics is required")
    error_sq, objective = Q(0), Q(0)
    for signs in itertools.product((-1, 1), repeat=len(bits)):
        x = (Q(0), Q(0))
        for t, (sign, bit) in enumerate(zip(signs, bits, strict=True)):
            direction = (
                (Q(t % 2 == 0), Q(t % 2 == 1))
                if name == "gradient_alternating"
                else (Q(3, 5), Q(4, 5) * (-1) ** t)
            )
            gradient = ((x[0] - 1) / 4, 3 * (x[1] + 1) / 4)
            x = tuple(x[j] - gradient[j] + Q(sign, 2**bit) * direction[j] for j in range(2))
        terminal = (x[0] - 1, x[1] + 1)
        predicted = tuple(
            problem.offset[j]
            + sum(Q(signs[i], 2 ** bits[i]) * problem.columns[i][j] for i in range(len(bits)))
            for j in range(2)
        )
        if terminal != predicted:
            raise ValueError("the propagated model does not match the noisy gradient trajectory")
        error_sq = max(error_sq, sum(z**2 for z in terminal))
        objective = max(objective, terminal[0] ** 2 / 8 + 3 * terminal[1] ** 2 / 8)
    return error_sq, objective


def examples() -> list[tuple[str, Problem]]:
    """Include aligned controls, orthogonal modes, and actual gradient recurrences."""
    cases = [
        ("aligned_control", Problem(((Q(1), Q(0)),) * 4, (Q(0), Q(0)), Q(5, 8), (1,) * 4)),
        (
            "two_orthogonal_modes",
            Problem(((Q(1), Q(0)), (Q(0), Q(1))), (Q(0), Q(0)), Q(5, 8), (1, 1)),
        ),
        (
            "four_orthogonal_modes",
            Problem(
                tuple(tuple(Q(i == j) for j in range(4)) for i in range(4)),
                (Q(0),) * 4,
                Q(3, 5),
                (1,) * 4,
            ),
        ),
        (
            "oblique_heterogeneous_costs",
            Problem(
                ((Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(-4, 5))),
                (Q(1, 32), Q(-1, 64)),
                Q(3, 5),
                (1, 2, 1, 3),
            ),
        ),
    ]
    # f(x) = 1/2 (x-x*)^T diag(1/4,3/4) (x-x*), step size 1,
    # x0=(0,0), x*=(1,-1). Each step adds one scalar box error
    # in the specified direction. Columns propagate each error to time T.
    for name, channels in (
        ("gradient_alternating", [(Q(i % 2 == 0), Q(i % 2 == 1)) for i in range(6)]),
        ("gradient_oblique", [(Q(3, 5), Q(4, 5) * (-1) ** i) for i in range(6)]),
    ):
        horizon = len(channels)
        columns = tuple(
            (
                Q(3, 4) ** (horizon - 1 - t) * direction[0],
                Q(1, 4) ** (horizon - 1 - t) * direction[1],
            )
            for t, direction in enumerate(channels)
        )
        offset = (-(Q(3, 4) ** horizon), Q(1, 4) ** horizon)
        cases.append((name, Problem(columns, offset, Q(1, 4), (1,) * horizon)))
    # This scheduler does not know x*: strong convexity bounds ||x0-x*||
    # by ||grad f(x0)||/mu <= ||grad f(x0)||_1/mu = 4.
    # Reserve q^6*4 for the transient, and optimize the remaining noise budget.
    initial_gradient = (Q(-1, 4), Q(3, 4))
    radius_bound = sum(abs(x) for x in initial_gradient) / Q(1, 4)
    noise_budget = Q(3, 4) - radius_bound * Q(3, 4) ** 6
    residual_columns = tuple(
        (Q(3, 4) ** (5 - t) * Q(t % 2 == 0), Q(1, 4) ** (5 - t) * Q(t % 2 == 1)) for t in range(6)
    )
    cases.append(
        ("gradient_residual_bound", Problem(residual_columns, (Q(0), Q(0)), noise_budget, (1,) * 6))
    )
    # Fixed-dimensional obstruction: geometry needs k bits, the triangle bound
    # needs 2k. The deterministic transient approaches the requested tolerance.
    for bit in (4, 8, 16):
        cases.append(
            (
                f"orthogonal_transient_k{bit}",
                Problem(((Q(0), Q(1)),), (1 - Q(1, 2 ** (2 * bit)), Q(0)), Q(1), (1,)),
            )
        )
    return cases


def run() -> dict:
    """Record exact certificates and reproducibility information for each case."""
    results = []
    for name, problem in examples():
        started = time.perf_counter()
        solution = solve(problem)
        elapsed = time.perf_counter() - started
        data = record(problem, solution)
        checked = verify(data)
        uniform, norm = uniform_schedule(problem), norm_schedule(problem)
        case = {
            "name": name,
            "solution": data,
            "verification": checked,
            "uniform": {"bits": list(uniform), "cost": problem.cost(uniform)},
            "triangle_bound": {"bits": list(norm), "cost": problem.cost(norm)},
            "solve_seconds": elapsed,
            "sign_vertices_per_error_evaluation": 2 ** len(problem.columns),
            "saving_vs_uniform_percent": 100 * (1 - data["cost"] / problem.cost(uniform)),
            "saving_vs_triangle_percent": 100 * (1 - data["cost"] / problem.cost(norm)),
        }
        if name.startswith("gradient_") and name != "gradient_residual_bound":
            realized_sq, gap = simulate_gradient(name, problem, solution.bits)
            if realized_sq != problem.worst_vertex(solution.bits)[0]:
                raise ValueError("the direct simulation and error evaluator disagree")
            case["direct_trajectory_error_squared"] = str(realized_sq)
            case["worst_objective_gap"] = str(gap)
        if name == "gradient_residual_bound":
            actual = Problem(
                problem.columns, (-(Q(3, 4) ** 6), Q(1, 4) ** 6), Q(3, 4), problem.costs
            )
            realized_sq, gap = simulate_gradient("gradient_alternating", actual, solution.bits)
            if realized_sq > actual.tolerance**2:
                raise ValueError("the residual-only budget did not guarantee the final target")
            case["solution_relative_error_squared"] = str(realized_sq)
            case["worst_objective_gap"] = str(gap)
            case["total_distance_target"] = "3/4"
            case["noise_budget"] = str(problem.tolerance)
            case["initial_gradient"] = ["-1/4", "3/4"]
            case["initial_radius_upper_bound"] = "4"
            case["scheduler_uses_solution_relative_offset"] = False
        results.append(case)
        print(
            f"{name}: {data['cost']} bits, dual >= {data['integer_lower_bound']}, "
            f"uniform {case['uniform']['cost']}, triangle {case['triangle_bound']['cost']}, "
            f"{elapsed:.3f}s",
            flush=True,
        )
    return {
        "date": "2026-12-16",
        "base_commit": "af0bc3856c05606cb076cdc7c18a76c3d499ef2d",
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "metric": "weighted bits in a deterministic scalar box-error oracle model",
        "runtime_scope": (
            "single run including discovery and exact integer search; not hardware speedup"
        ),
        "cases": results,
    }


if __name__ == "__main__":
    output = Path(__file__).parent / "results" / "small_frontiers.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(run(), indent=2) + "\n")
