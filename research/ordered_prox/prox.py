"""Ordered spectral prox through classical weighted isotonic pooling.

Structural calculations and precision certificates use rational arithmetic.
Reported sigmoid probabilities use ordinary floating-point transcendental
evaluation; their rounding is not included in the logit certificate.
"""

from __future__ import annotations

import heapq
import math
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise
from typing import Any


@dataclass(frozen=True)
class Block:
    """A half-open interval with a positive weight and its weighted sum."""

    start: int
    stop: int
    weight: Q
    total: Q

    @property
    def mean(self) -> Q:
        """Return the exact pooled logit."""
        return self.total / self.weight


def pool(values: tuple[Q, ...], weights: tuple[Q, ...]) -> tuple[Block, ...]:
    """Run classical PAVA with exact comparisons and a canonical tie rule.

    The operation count is linear; rational bit complexity is not unit cost.
    Equal neighboring means are merged so the partition is canonical.
    """
    if len(values) != len(weights) or any(w <= 0 for w in weights):
        raise ValueError("matching arrays and positive weights required")
    if any(not isinstance(x, Q) for x in (*values, *weights)):
        raise TypeError("rational values and weights required")
    stack: list[Block] = []
    for i, (value, weight) in enumerate(zip(values, weights, strict=True)):
        stack.append(Block(i, i + 1, weight, weight * value))
        while len(stack) >= 2 and stack[-2].mean >= stack[-1].mean:
            right, left = stack.pop(), stack.pop()
            stack.append(
                Block(left.start, right.stop, left.weight + right.weight, left.total + right.total)
            )
    return tuple(stack)


def expand(blocks: tuple[Block, ...]) -> tuple[Q, ...]:
    """Expand a pooling partition back to its coordinates."""
    return tuple(block.mean for block in blocks for _ in range(block.start, block.stop))


def sigmoid(value: float) -> float:
    """Evaluate sigmoid without exponential overflow."""
    if value >= 0:
        return 1 / (1 + math.exp(-value))
    exponential = math.exp(value)
    return exponential / (1 + exponential)


def softplus(value: float) -> float:
    """Evaluate the binary log partition without exponential overflow."""
    return max(0.0, value) + math.log1p(math.exp(-abs(value)))


@dataclass(frozen=True)
class OrderedProblem:
    """Strictly ordered positions and arbitrary scores, both exact rationals."""

    positions: tuple[Q, ...]
    scores: tuple[Q, ...]

    def __post_init__(self) -> None:
        if not self.positions or len(self.positions) != len(self.scores):
            raise ValueError("nonempty matching position and score arrays required")
        if any(not isinstance(x, Q) for x in (*self.positions, *self.scores)):
            raise TypeError("rational positions and scores required")
        if any(a >= b for a, b in pairwise(self.positions)):
            raise ValueError("positions must be strictly increasing")

    @property
    def weights(self) -> tuple[Q, ...]:
        """Return the spatial cut lengths."""
        return tuple(b - a for a, b in pairwise(self.positions))

    @property
    def increments(self) -> tuple[Q, ...]:
        """Return adjacent score differences."""
        return tuple(a - b for a, b in pairwise(self.scores))

    def solve(self) -> tuple[Block, ...]:
        """Solve the cumulative-entropy prox using the established PAVA rule."""
        weights = self.weights
        values = tuple(a / w for a, w in zip(self.increments, weights, strict=True))
        return pool(values, weights)

    def value(self, blocks: tuple[Block, ...]) -> float:
        """Evaluate the spectral limit formula after exact structural pooling."""
        return float(self.scores[-1]) + sum(
            float(block.weight) * softplus(float(block.mean)) for block in blocks
        )


def probabilities(blocks: tuple[Block, ...]) -> tuple[float, ...]:
    """Recover a simplex distribution from monotone cumulative probabilities."""
    cumulative = (0.0, *(sigmoid(float(x)) for x in expand(blocks)), 1.0)
    return tuple(b - a for a, b in pairwise(cumulative))


def round_logit(value: Q, bits: int) -> Q:
    """Round to the nearest dyadic grid, with ties away from zero."""
    if type(bits) is not int or bits < 0:
        raise ValueError("nonnegative integer fractional precision required")
    scaled = abs(value) * 2**bits
    integer, remainder = divmod(scaled.numerator, scaled.denominator)
    if 2 * remainder >= scaled.denominator:
        integer += 1
    return Q(integer if value >= 0 else -integer, 2**bits)


def allocate_bits(weights: tuple[Q, ...], tolerance: Q) -> tuple[int, ...]:
    """Minimize unit-cost fractional bits for the proved worst-case envelope.

    The gap envelope is sum_i weights_i*4^(-bits_i)/32. Classical discrete
    convex allocation picks the largest remaining reduction at each step.
    """
    if not isinstance(tolerance, Q) or tolerance <= 0:
        raise ValueError("a positive rational error tolerance is required")
    if any(not isinstance(w, Q) or w <= 0 for w in weights):
        raise ValueError("positive rational weights required")
    bits = [0] * len(weights)
    tails = [w / 32 for w in weights]
    error = sum(tails, Q(0))
    heap = [(-tail, i) for i, tail in enumerate(tails)]
    heapq.heapify(heap)
    while error > tolerance:
        negative, i = heapq.heappop(heap)
        tail = -negative
        error -= 3 * tail / 4
        tails[i] = tail / 4
        bits[i] += 1
        heapq.heappush(heap, (-tails[i], i))
    return tuple(bits)


def encode(problem: OrderedProblem, tolerance: Q) -> dict[str, Any]:
    """Create a rational structural, repair, and bit-allocation certificate."""
    blocks = problem.solve()
    weights = tuple(b.weight for b in blocks)
    truth = tuple(b.mean for b in blocks)
    bits = allocate_bits(weights, tolerance)
    rounded = tuple(round_logit(z, b) for z, b in zip(truth, bits, strict=True))
    repaired = expand(pool(rounded, weights))
    error = sum((w * (q - r) ** 2 for w, q, r in zip(weights, repaired, truth, strict=True)), Q(0))
    rounding_error = sum(
        (w * (q - r) ** 2 for w, q, r in zip(weights, rounded, truth, strict=True)), Q(0)
    )
    envelope = sum((w / (32 * 4**b) for w, b in zip(weights, bits, strict=True)), Q(0))
    return {
        "positions": [str(x) for x in problem.positions],
        "scores": [str(x) for x in problem.scores],
        "blocks": [{"start": b.start, "stop": b.stop, "mean": str(b.mean)} for b in blocks],
        "bits": list(bits),
        "rounded_logits": [str(x) for x in rounded],
        "repaired_logits": [str(x) for x in repaired],
        "tolerance": str(tolerance),
        "weighted_logit_error_squared": str(error),
        "weighted_rounding_error_squared": str(rounding_error),
        "gap_envelope": str(envelope),
        "fractional_bit_cost": sum(bits),
    }
