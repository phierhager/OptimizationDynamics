"""Exact small-instance precision allocation with independently checkable certificates.

Only certificate discovery uses scipy. Verification, error evaluation, and integer
search use rational arithmetic and the Python standard library. The uncertainty
model is a box of scalar errors mapped through specified generator columns.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Any

Vector = tuple[Q, ...]


def dot(left: Vector, right: Vector) -> Q:
    """Return an exact inner product (dimensions have already been validated)."""
    return sum((x * y for x, y in zip(left, right, strict=True)), Q(0))


def sqrt_upper(value: Q, denominator: int = 2**24) -> Q:
    """Enclose a nonnegative square root from above using integer arithmetic."""
    if value < 0 or denominator <= 0:
        raise ValueError("nonnegative radicand and positive denominator required")
    numerator = value.numerator * denominator**2
    rounded = math.isqrt(numerator // value.denominator)
    if rounded**2 * value.denominator < numerator:
        rounded += 1
    return Q(rounded, denominator)


@dataclass(frozen=True)
class Problem:
    """Terminal error is offset + sum_i column_i z_i, |z_i| <= 2^(-bits_i)."""

    columns: tuple[Vector, ...]
    offset: Vector
    tolerance: Q
    costs: tuple[int, ...]

    def __post_init__(self) -> None:
        if not self.offset or any(len(g) != len(self.offset) for g in self.columns):
            raise ValueError("nonempty, matching vector dimensions required")
        if any(not isinstance(x, Q) for v in (*self.columns, self.offset) for x in v):
            raise TypeError("all vector entries must be Fractions")
        if not isinstance(self.tolerance, Q) or self.tolerance <= 0:
            raise ValueError("positive rational tolerance required")
        if len(self.costs) != len(self.columns) or any(
            not isinstance(c, int) or isinstance(c, bool) or c <= 0 for c in self.costs
        ):
            raise ValueError("one positive integer cost per generator required")
        if dot(self.offset, self.offset) >= self.tolerance**2:
            raise ValueError("strict transient margin required for finite termination")

    def validate_bits(self, bits: tuple[int, ...]) -> None:
        """Reject invalid schedules, including silently truncated dimensions."""
        if len(bits) != len(self.columns) or any(
            not isinstance(b, int) or isinstance(b, bool) or b < 0 for b in bits
        ):
            raise ValueError("one nonnegative integer bit count per generator required")

    def cost(self, bits: tuple[int, ...]) -> int:
        """Evaluate the specified weighted bit budget."""
        self.validate_bits(bits)
        return sum(c * b for c, b in zip(self.costs, bits, strict=True))

    def worst_vertex(self, bits: tuple[int, ...]) -> tuple[Q, Vector]:
        """Return the exact worst squared error and an attaining box vertex.

        A convex norm reaches its box maximum at a vertex. This implementation
        enumerates 2^n vertices; no polynomial runtime claim is made.
        """
        self.validate_bits(bits)
        best_sq, best = Q(-1), self.offset
        for signs in itertools.product((-1, 1), repeat=len(bits)):
            vertex = tuple(
                self.offset[j]
                + sum(
                    (Q(s, 2**b) * g[j] for s, b, g in zip(signs, bits, self.columns, strict=True)),
                    Q(0),
                )
                for j in range(len(self.offset))
            )
            norm_sq = dot(vertex, vertex)
            if norm_sq > best_sq:
                best_sq, best = norm_sq, vertex
        return best_sq, best

    def feasible(self, bits: tuple[int, ...]) -> bool:
        """Check every sign vertex with exact rational arithmetic."""
        return self.worst_vertex(bits)[0] <= self.tolerance**2


def uniform_schedule(problem: Problem) -> tuple[int, ...]:
    """Find the smallest common precision using the exact error model."""
    bit = 0
    while not problem.feasible(bits := (bit,) * len(problem.columns)):
        bit += 1
    return bits


def norm_schedule(problem: Problem) -> tuple[int, ...]:
    """Allocate bits using the triangle bound and largest decrease per unit cost.

    For unit costs the greedy rule optimizes the separable triangle bound.
    Heterogeneous costs use a heuristic; exact optimality is never asserted.
    Square roots are rounded upward to keep the bound valid.
    """
    weights = [sqrt_upper(dot(g, g)) for g in problem.columns]
    transient = sqrt_upper(dot(problem.offset, problem.offset))
    # Refine the rational enclosure if it consumes the entire strict margin.
    denominator = 2**24
    while transient >= problem.tolerance:
        denominator *= 2
        transient = sqrt_upper(dot(problem.offset, problem.offset), denominator)
    bits = [0] * len(weights)
    while transient + sum(weights, Q(0)) > problem.tolerance:
        i = max(range(len(weights)), key=lambda j: weights[j] / problem.costs[j])
        bits[i] += 1
        weights[i] /= 2
    return tuple(bits)


def greedy_schedule(problem: Problem) -> tuple[int, ...]:
    """Use exact geometric error decrease to propose an integer incumbent."""
    bits = (0,) * len(problem.columns)
    error, _ = problem.worst_vertex(bits)
    while error > problem.tolerance**2:
        options = []
        for i, cost in enumerate(problem.costs):
            candidate = tuple(b + (j == i) for j, b in enumerate(bits))
            next_error = problem.worst_vertex(candidate)[0]
            options.append(((error - next_error) / cost, -i, candidate, next_error))
        _, _, bits, error = max(options)
    return bits


def coordinate_minimum(cost: int, coefficient: Q) -> tuple[Q, int]:
    """Minimize cost*k + coefficient*2^(-k) over all nonnegative integers."""
    if cost <= 0 or coefficient < 0:
        raise ValueError("positive cost and nonnegative coefficient required")
    bit, tail = 0, coefficient
    while tail > 2 * cost:
        bit += 1
        tail /= 2
    return cost * bit + tail, bit


@dataclass(frozen=True)
class Certificate:
    """Rational directions of norm <= 1 and nonnegative rational multipliers."""

    directions: tuple[Vector, ...]
    multipliers: tuple[Q, ...]

    def terms(self, problem: Problem) -> tuple[tuple[Q, ...], tuple[Q, ...], Q]:
        """Validate the witness and derive separable dual terms exactly."""
        if len(self.directions) != len(self.multipliers):
            raise ValueError("one multiplier per direction required")
        for v, multiplier in zip(self.directions, self.multipliers, strict=True):
            if len(v) != len(problem.offset) or any(not isinstance(x, Q) for x in v):
                raise ValueError("rational directions of matching dimension required")
            if not isinstance(multiplier, Q) or multiplier < 0 or dot(v, v) > 1:
                raise ValueError("nonnegative rational multipliers and norm <= 1 required")
        coefficients = tuple(
            sum(
                (
                    lam * abs(dot(v, g))
                    for v, lam in zip(self.directions, self.multipliers, strict=True)
                ),
                Q(0),
            )
            for g in problem.columns
        )
        minima = tuple(
            coordinate_minimum(c, h)[0] for c, h in zip(problem.costs, coefficients, strict=True)
        )
        allowance = sum(
            (
                lam * (problem.tolerance - dot(v, problem.offset))
                for v, lam in zip(self.directions, self.multipliers, strict=True)
            ),
            Q(0),
        )
        return coefficients, minima, allowance

    def lower_bound(self, problem: Problem) -> Q:
        """Bound every feasible integer schedule's cost from below."""
        _, minima, allowance = self.terms(problem)
        return sum(minima, Q(0)) - allowance


def rational_direction(vertex: Vector) -> Vector | None:
    """Normalize inward with a certified rational norm enclosure."""
    precision = max(24, max(x.denominator.bit_length() for x in vertex) + 8)
    norm = sqrt_upper(dot(vertex, vertex), 2**precision)
    return tuple(x / norm for x in vertex) if norm else None


def orthogonal_lower_bound(problem: Problem, multiplier: Q) -> Q:
    """Use a squared-error certificate for mutually orthogonal generators.

    The offset must also be orthogonal to every generator. In this case the
    robust squared error separates as ||offset||^2 + sum ||g_i||^2*4^(-b_i).
    """
    if not isinstance(multiplier, Q) or multiplier < 0:
        raise ValueError("a nonnegative rational multiplier is required")
    for i, g in enumerate(problem.columns):
        if dot(g, problem.offset) or any(dot(g, other) for other in problem.columns[:i]):
            raise ValueError("the squared certificate requires orthogonality")
    value = Q(0)
    for c, g in zip(problem.costs, problem.columns, strict=True):
        bit, tail = 0, multiplier * dot(g, g)
        while 3 * tail > 4 * c:
            bit += 1
            tail /= 4
        value += c * bit + tail
    return value - multiplier * (problem.tolerance**2 - dot(problem.offset, problem.offset))


def discover_certificate(problem: Problem, incumbent: tuple[int, ...]) -> Certificate:
    """Discover a dual witness by LP; round and recheck all its data exactly.

    Truncation of coordinate levels is used only in the numerical LP. The
    returned bound recomputes each minimum over *all* nonnegative integers.
    A failed LP status yields a zero certificate, never an optimality claim.
    """
    # A single channel has an explicit integer dual witness. Test the previous
    # bit count, normalize its failing vertex inward, and use an adjacent-level
    # tie for the scalar Lagrangian. This also handles tiny transient margins.
    if len(incumbent) == 1 and incumbent[0] > 0:
        bit = incumbent[0]
        v = rational_direction(problem.worst_vertex((bit - 1,))[1])
        if v is not None and (sensitivity := abs(dot(v, problem.columns[0]))) > 0:
            lam = problem.costs[0] * Q(2**bit) / sensitivity
            candidate = Certificate((v,), (lam,))
            if math.ceil(candidate.lower_bound(problem)) == problem.cost(incumbent):
                return candidate

    import numpy as np
    from scipy.optimize import linprog

    directions: set[Vector] = set()
    dimension = len(problem.offset)
    for j in range(dimension):
        axis = tuple(Q(i == j) for i in range(dimension))
        directions.add(axis)
        directions.add(tuple(-x for x in axis))
    probes = [incumbent, (0,) * len(incumbent), uniform_schedule(problem)]
    for i, bit in enumerate(incumbent):
        if bit:
            probes.append(tuple(b - (j == i) for j, b in enumerate(incumbent)))
    for bits in probes:
        direction = rational_direction(problem.worst_vertex(bits)[1])
        if direction is not None:
            directions.add(direction)
    ordered = tuple(sorted(directions))
    n, m = len(problem.columns), len(ordered)
    if not n:
        return Certificate((), ())
    sensitivities = np.array([[float(abs(dot(v, g))) for v in ordered] for g in problem.columns])
    # Variables are nonnegative multipliers followed by unrestricted coordinate minima.
    objective = np.array(
        [float(problem.tolerance - dot(v, problem.offset)) for v in ordered] + [-1.0] * n
    )
    rows, rhs = [], []
    cap = max(incumbent, default=0) + 8
    for i in range(n):
        for bit in range(cap + 1):
            row = np.zeros(m + n)
            row[:m] = -sensitivities[i] * 2.0 ** (-bit)
            row[m + i] = 1
            rows.append(row)
            rhs.append(problem.costs[i] * bit)
    result = linprog(
        objective,
        A_ub=np.array(rows),
        b_ub=np.array(rhs),
        bounds=[(0, None)] * m + [(None, None)] * n,
        method="highs",
    )
    if not result.success:
        return Certificate((), ())
    multipliers = tuple(Q(max(0.0, float(x))).limit_denominator(2**20) for x in result.x[:m])
    certificate = Certificate(ordered, multipliers)
    certificate.terms(problem)
    return certificate


@dataclass(frozen=True)
class Solution:
    """A feasible incumbent, dual witness, and transparent search status."""

    bits: tuple[int, ...]
    certificate: Certificate
    nodes: int
    exhausted: bool

    def optimal(self, problem: Problem) -> bool:
        """Report optimality only from a matching bound or completed search."""
        return self.exhausted or problem.cost(self.bits) == math.ceil(
            self.certificate.lower_bound(problem)
        )


def solve(problem: Problem, max_nodes: int = 200_000) -> Solution:
    """Search the integer frontier, pruning only with a rational dual bound."""
    if max_nodes < 0:
        raise ValueError("nonnegative search limit required")
    best = greedy_schedule(problem)
    certificate = discover_certificate(problem, best)
    coefficients, minima, allowance = certificate.terms(problem)
    if problem.cost(best) == math.ceil(certificate.lower_bound(problem)):
        return Solution(best, certificate, 0, False)
    nodes, stopped = 0, False
    suffix = [Q(0)] * (len(best) + 1)
    for i in reversed(range(len(best))):
        suffix[i] = suffix[i + 1] + minima[i]

    def search(prefix: tuple[int, ...], spent: int, fixed: Q) -> None:
        nonlocal best, nodes, stopped
        if stopped:
            return
        if nodes >= max_nodes:
            stopped = True
            return
        nodes += 1
        i = len(prefix)
        lower = spent + math.ceil(fixed + suffix[i] - allowance)
        if max(spent, lower) >= problem.cost(best):
            return
        if i == len(best):
            if problem.feasible(prefix):
                best = prefix
            return
        cap = (problem.cost(best) - 1 - spent) // problem.costs[i]
        # Try the incumbent's bit first, then all other possible values.
        choices = sorted(range(cap + 1), key=lambda k: (abs(k - best[i]), k))
        for bit in choices:
            search((*prefix, bit), spent + problem.costs[i] * bit, fixed + coefficients[i] / 2**bit)
            if stopped:
                return

    search((), 0, Q(0))
    return Solution(best, certificate, nodes, not stopped)


def record(problem: Problem, solution: Solution) -> dict[str, Any]:
    """Serialize the exact problem and witness for independent verification."""
    return {
        "columns": [[str(x) for x in g] for g in problem.columns],
        "offset": [str(x) for x in problem.offset],
        "tolerance": str(problem.tolerance),
        "costs": list(problem.costs),
        "bits": list(solution.bits),
        "directions": [[str(x) for x in v] for v in solution.certificate.directions],
        "multipliers": [str(x) for x in solution.certificate.multipliers],
        "dual_lower_bound": str(solution.certificate.lower_bound(problem)),
        "integer_lower_bound": max(0, math.ceil(solution.certificate.lower_bound(problem))),
        "cost": problem.cost(solution.bits),
        "worst_error_squared": str(problem.worst_vertex(solution.bits)[0]),
        "optimal": solution.optimal(problem),
        "search_nodes": solution.nodes,
        "search_exhausted": solution.exhausted,
    }
