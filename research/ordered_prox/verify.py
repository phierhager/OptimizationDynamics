"""Independently verify ordered-prox certificates using only rational arithmetic."""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path
from typing import Any


def verify_structure(data: dict[str, Any]) -> tuple[tuple[Q, ...], list[Q], list[Q]]:
    """Check the exact ordered input and pooling KKT certificate."""
    x, t = tuple(map(Q, data["positions"])), tuple(map(Q, data["scores"]))
    if not x or len(x) != len(t) or any(a >= b for a, b in pairwise(x)):
        raise ValueError("invalid ordered problem")
    weights = tuple(b - a for a, b in pairwise(x))
    scores = tuple(a - b for a, b in pairwise(t))
    blocks = data["blocks"]
    expected_start = 0
    pooled_weights, truth = [], []
    for block in blocks:
        start, stop, mean = block["start"], block["stop"], Q(block["mean"])
        if (
            type(start) is not int
            or type(stop) is not int
            or not (start == expected_start < stop <= len(weights))
        ):
            raise ValueError("invalid block partition")
        if truth and truth[-1] >= mean:
            raise ValueError("block means must be strictly increasing")
        residual = Q(0)
        for i in range(start, stop):
            residual += scores[i] - weights[i] * mean
            if residual < 0:
                raise ValueError("pooling prefix violates its KKT inequality")
        if residual:
            raise ValueError("block mean is not its exact weighted average")
        truth.append(mean)
        pooled_weights.append(sum(weights[start:stop], Q(0)))
        expected_start = stop
    if expected_start != len(weights):
        raise ValueError("incomplete block partition")
    return x, pooled_weights, truth


def verify(data: dict[str, Any]) -> dict[str, Any]:
    """Check pooling KKT conditions, repair error, and optimal envelope bits.

    No PAVA implementation, optimizer, sigmoid, or floating-point arithmetic
    is imported. The certificate concerns mathematical sigmoid probabilities,
    not rounding in an eventual transcendental library call.
    """
    _, pooled_weights, truth = verify_structure(data)
    blocks = data["blocks"]
    bits = data["bits"]
    rounded, repaired = list(map(Q, data["rounded_logits"])), list(map(Q, data["repaired_logits"]))
    if any(len(z) != len(blocks) for z in (bits, rounded, repaired)):
        raise ValueError("inconsistent precision arrays")
    if any(type(b) is not int or b < 0 for b in bits):
        raise ValueError("invalid precision")
    if any(abs(q - r) > Q(1, 2 ** (b + 1)) for q, r, b in zip(rounded, truth, bits, strict=True)):
        raise ValueError("a rounded logit exceeds its certified radius")
    if any(a > b for a, b in pairwise(repaired)):
        raise ValueError("repaired logits are not ordered")
    error = sum(
        (w * (q - r) ** 2 for w, q, r in zip(pooled_weights, repaired, truth, strict=True)), Q(0)
    )
    rounding = sum(
        (w * (q - r) ** 2 for w, q, r in zip(pooled_weights, rounded, truth, strict=True)), Q(0)
    )
    if error > rounding:
        raise ValueError("repair increased error from the exact pooled logits")
    envelope_terms = [w / Q(32 * 4**b) for w, b in zip(pooled_weights, bits, strict=True)]
    envelope = sum(envelope_terms, Q(0))
    tolerance = Q(data["tolerance"])
    if tolerance <= 0 or envelope > tolerance or error / 8 > envelope:
        raise ValueError("invalid objective-error envelope")
    if (
        str(error) != data["weighted_logit_error_squared"]
        or str(rounding) != data["weighted_rounding_error_squared"]
        or str(envelope) != data["gap_envelope"]
        or sum(bits) != data["fractional_bit_cost"]
    ):
        raise ValueError("saved certificate arithmetic does not match")
    # Each selected bit has reduction >= tau and each unselected bit has
    # reduction <= tau. This is a separable discrete-convex cost certificate.
    if sum(bits):
        tau = min(3 * e for e, b in zip(envelope_terms, bits, strict=True) if b)
        next_gain = max((3 * e / 4 for e in envelope_terms), default=Q(0))
        if tau < next_gain or envelope + tau <= tolerance:
            raise ValueError("the envelope bit allocation is not certified optimal")
    return {
        "pooling_optimal": True,
        "feasible_monotone_logits": True,
        "fractional_bit_cost": sum(bits),
        "gap_bound": str(envelope),
        "bit_budget_optimal_for_envelope": True,
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        print(case["name"], json.dumps(verify(case["certificate"]), sort_keys=True))
