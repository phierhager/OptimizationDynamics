"""Finite rational Bernoulli companding and exact ordered-prox decoding.

Classical square-root/Fisher companding motivates the grid. The proved
constant here is conservative. Neither priority nor wire optimality is claimed.
"""

from __future__ import annotations

import heapq
from fractions import Fraction as Q
from typing import Any

from prox import OrderedProblem, allocate_bits, expand, pool
from wire import MAX_ERROR_BITS, Packet, pack, unpack


def square_odds(u: Q) -> Q:
    """Map a rational square-root-odds coordinate to an exact probability."""
    return u * u / (u * u + (1 - u) ** 2)


def plan_bits(weights: tuple[Q, ...], error_bits: int, uniform: bool) -> tuple[int, ...]:
    """Use classical discrete water filling for the finite-output envelope.

    Start at equal-tail levels, which form a strict prefix of the greedy
    marginal ordering. Undo the cheapest selected bits in reverse canonical
    order. Fewer than 4*n/3 removals suffice, independent of total bit budget.
    Rational operations and integer bit lengths still have their usual cost.
    """
    if type(error_bits) is not int or not 0 <= error_bits <= MAX_ERROR_BITS:
        raise ValueError("unsupported error exponent")
    if any(not isinstance(w, Q) or w <= 0 for w in weights):
        raise ValueError("positive rational weights required")
    tolerance = Q(1, 2**error_bits)
    if uniform:
        b = ceil_log4(16 * sum(weights, Q(0)) / tolerance)
        return (b,) * len(weights)
    if not weights:
        return ()
    per_coordinate = tolerance / len(weights)
    bits = [ceil_log4(16 * w / per_coordinate) for w in weights]
    tails = [16 * w / 4**b for w, b in zip(weights, bits, strict=True)]
    error = sum(tails, Q(0))
    heap = [(3 * tail, -i) for i, (tail, b) in enumerate(zip(tails, bits, strict=True)) if b]
    heapq.heapify(heap)
    while heap and error + heap[0][0] <= tolerance:
        penalty, negative_index = heapq.heappop(heap)
        i = -negative_index
        error += penalty
        tails[i] *= 4
        bits[i] -= 1
        if bits[i]:
            heapq.heappush(heap, (3 * tails[i], -i))
    return tuple(bits)


def ceil_log4(ratio: Q) -> int:
    """Smallest nonnegative b with 4^b >= ratio, without floating logs."""
    if ratio <= 1:
        return 0
    b = max(0, (ratio.numerator.bit_length() - ratio.denominator.bit_length() + 1) // 2)
    while ratio > 4**b:
        b += 1
    while b and ratio <= 4 ** (b - 1):
        b -= 1
    return b


def plan_bits_heap(weights: tuple[Q, ...], error_bits: int, uniform: bool) -> tuple[int, ...]:
    """Keep the earlier per-bit greedy algorithm as an explicit runtime baseline."""
    if uniform:
        return plan_bits(weights, error_bits, True)
    return allocate_bits(weights, Q(1, 2**error_bits) / 512)


def logistic_interval(z: Q, order: int) -> tuple[Q, Q]:
    """Enclose sigmoid(z) with rational Taylor and geometric-tail bounds.

    A negative order -k uses exp(x)>=2^k when |x|>=k; order=0 is
    reserved for z=0. Positive orders use range reduction and repeated squaring.
    """
    if order == 0:
        if z:
            raise ValueError("zero witness requires a zero score")
        return Q(1, 2), Q(1, 2)
    if type(order) is int and order < 0:
        k = -order
        if k > 4096 or abs(z) < k:
            raise ValueError("invalid tail witness")
        tail = Q(1, 2**k)
        return (1 - tail, Q(1)) if z > 0 else (Q(0), tail)
    if type(order) is not int or not 1 <= order <= 256:
        raise ValueError("invalid Taylor order")
    a, squarings = abs(z), 0
    while a > Q(1, 2):
        a /= 2
        squarings += 1
    term, lower = Q(1), Q(1)
    for k in range(1, order + 1):
        term *= a / k
        lower += term
    following = term * a / (order + 1)
    upper = lower + following / (1 - a / (order + 2))
    for _ in range(squarings):
        lower, upper = lower * lower, upper * upper
    if z >= 0:
        return lower / (1 + lower), upper / (1 + upper)
    return 1 / (1 + upper), 1 / (1 + lower)


def quantize_logit(logit: Q, bits: int) -> tuple[int, int]:
    """Encode sigma(logit) via a finite grid for sigma(logit/2).

    A small slack in the rounding radius handles exact ties without a
    transcendence assumption or a potentially nonterminating decision.
    """
    z, m = logit / 2, 2**bits
    if not z:
        return (m + 1) // 2, 0
    if abs(z).__floor__() >= bits + 6:
        return (m if z > 0 else 0), -(bits + 6)
    order = 8
    while True:
        lo, hi = logistic_interval(z, order)
        if hi - lo <= Q(1, 64 * m):
            midpoint = (lo + hi) / 2 * m
            j = (midpoint + Q(1, 2)).__floor__()
            if max(abs(Q(j, m) - lo), abs(Q(j, m) - hi)) > Q(9, 16 * m):
                raise ArithmeticError("quantization radius failed")
            return j, order
        order += 4
        if order > 256:
            raise ArithmeticError("Taylor witness limit exceeded")


def reconstruct(packet: Packet) -> tuple[Q, ...]:
    """Return exact monotone rational cumulative probabilities on original pools."""
    rounded = tuple(
        square_odds(Q(j, 2**b)) for j, b in zip(packet.indices, packet.bits, strict=True)
    )
    return expand(pool(rounded, packet.weights))


def decode(raw: bytes, positions: tuple[Q, ...]) -> tuple[Packet, tuple[Q, ...]]:
    """Decode using shared sites, deterministic planning, and rational PAVA only."""
    packet = unpack(raw, positions, plan_bits)
    return packet, reconstruct(packet)


def encode_rational(
    problem: OrderedProblem, error_bits: int, *, uniform: bool = False
) -> dict[str, Any]:
    """Build a complete output packet and its separate research certificate."""
    blocks = problem.solve()
    weights = tuple(b.weight for b in blocks)
    bits = plan_bits(weights, error_bits, uniform)
    quantized = tuple(quantize_logit(b.mean, k) for b, k in zip(blocks, bits, strict=True))
    indices = tuple(j for j, _ in quantized)
    stops = tuple(b.stop for b in blocks)
    raw = pack(problem.positions, stops, bits, indices, error_bits, uniform)
    packet = unpack(raw, problem.positions, lambda *_: bits)
    cumulative = reconstruct(packet)
    envelope = sum((16 * w / 4**b for w, b in zip(weights, bits, strict=True)), Q(0))
    return {
        "positions": list(map(str, problem.positions)),
        "scores": list(map(str, problem.scores)),
        "blocks": [{"start": b.start, "stop": b.stop, "mean": str(b.mean)} for b in blocks],
        "bits": list(bits),
        "witness_orders": [order for _, order in quantized],
        "output_cumulative": list(map(str, cumulative)),
        "gap_envelope": str(envelope),
        "packet_hex": raw.hex(),
        "packet_bits": len(raw) * 8,
        "fractional_index_bits": sum(bits),
        "index_endpoint_bits": len(bits),
        "partition_bits": packet.partition_bits,
        "padding_bits": packet.padding_bits,
    }
