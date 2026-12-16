"""Independent exact checks for finite rational spectral-prox output.

No encoder, allocator, PAVA, floating point, or transcendental implementation
is imported. The binary parser and the earlier structural verifier are shared.
Rational Taylor witnesses are recomputed by direct powers/factorials, rather
than using the encoder's recurrence. The analytic tail theorem is documented
in docs/research/rational_codec.md; it is not an executable Lean proof.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path
from typing import Any

from verify import verify_structure
from wire import unpack


def interval(z: Q, order: int) -> tuple[Q, Q]:
    """Independently reconstruct the rational sigmoid enclosure witness."""
    if type(order) is not int:
        raise ValueError("noninteger enclosure witness")
    if order == 0:
        if z:
            raise ValueError("invalid exact half witness")
        return Q(1, 2), Q(1, 2)
    if order < 0:
        k = -order
        if k > 4096 or abs(z) < k:
            raise ValueError("invalid saturation witness")
        small = Q(1, 2**k)
        return (1 - small, Q(1)) if z > 0 else (Q(0), small)
    if not 1 <= order <= 256:
        raise ValueError("Taylor witness exceeds its limit")
    exponent = 0
    while abs(z) > Q(2**exponent, 2):
        exponent += 1
    reduced = abs(z) / 2**exponent
    lower = sum((reduced**k / math.factorial(k) for k in range(order + 1)), Q(0))
    remainder = reduced ** (order + 1) / math.factorial(order + 1)
    upper = lower + remainder / (1 - reduced / (order + 2))
    lower, upper = lower ** (2**exponent), upper ** (2**exponent)
    if z >= 0:
        return lower / (1 + lower), upper / (1 + upper)
    return 1 / (1 + upper), 1 / (1 + lower)


def verify(data: dict[str, Any]) -> dict[str, Any]:
    """Verify input optimality, finite output, repair, envelope and total bits."""
    positions, weights, truth = verify_structure(data)
    bits = tuple(data["bits"])
    if len(bits) != len(weights) or any(type(b) is not int or not 0 <= b <= 1024 for b in bits):
        raise ValueError("invalid certificate precision array")
    packet = unpack(bytes.fromhex(data["packet_hex"]), positions, lambda *_: bits)
    if packet.stops != tuple(b["stop"] for b in data["blocks"]):
        raise ValueError("packet and pooling certificate disagree")
    tolerance = Q(1, 2**packet.error_bits)
    terms = [16 * w / 4**b for w, b in zip(weights, bits, strict=True)]
    envelope = sum(terms, Q(0))
    if envelope > tolerance or str(envelope) != data["gap_envelope"]:
        raise ValueError("invalid rational-output objective envelope")
    if packet.uniform:
        if bits and (len(set(bits)) != 1 or (bits[0] and 4 * envelope <= tolerance)):
            raise ValueError("nonminimal uniform precision")
    elif sum(bits):
        tau = min(3 * e for e, b in zip(terms, bits, strict=True) if b)
        if max(3 * e / 4 for e in terms) > tau or envelope + tau <= tolerance:
            raise ValueError("mixed envelope budget lacks an optimality certificate")
        # The decoder regenerates the heap's index-first tie rule. Optimality
        # alone would permit another plan with different bit-field boundaries.
        included = [
            i for i, (e, b) in enumerate(zip(terms, bits, strict=True)) if b and 3 * e == tau
        ]
        excluded = [i for i, e in enumerate(terms) if 3 * e / 4 == tau]
        if excluded and max(included) > min(excluded):
            raise ValueError("precision plan violates the decoder's canonical tie rule")
    orders = data["witness_orders"]
    if len(orders) != len(bits):
        raise ValueError("missing transcendental enclosure witnesses")
    raw_probabilities = []
    for r, b, j, order in zip(truth, bits, packet.indices, orders, strict=True):
        lo, hi = interval(r / 2, order)
        u = Q(j, 2**b)
        if not 0 <= lo <= hi <= 1 or max(abs(u - lo), abs(u - hi)) > Q(9, 16 * 2**b):
            raise ValueError("square-root-odds rounding radius is not certified")
        raw_probabilities.append(u * u / (u * u + (1 - u) ** 2))
    output = list(map(Q, data["output_cumulative"]))
    if len(output) != len(bits) or any(not 0 <= p <= 1 for p in output):
        raise ValueError("invalid finite output probabilities")
    if any(a > b for a, b in pairwise(output)):
        raise ValueError("output probabilities are not monotone")
    # On every constant repaired run: exact weighted mean and nonnegative
    # prefix residuals. Jensen plus summation by parts proves KL contraction
    # toward any ordered truth, including rounded endpoint probabilities.
    residual = Q(0)
    for i, (w, u, v) in enumerate(zip(weights, raw_probabilities, output, strict=True)):
        residual += w * (u - v)
        if residual < 0:
            raise ValueError("probability repair violates a prefix inequality")
        if i + 1 == len(output) or v != output[i + 1]:
            if residual:
                raise ValueError("repaired run is not an exact weighted average")
    raw = bytes.fromhex(data["packet_hex"])
    expected = {
        "packet_bits": len(raw) * 8,
        "fractional_index_bits": sum(bits),
        "index_endpoint_bits": len(bits),
        "partition_bits": packet.partition_bits,
        "padding_bits": packet.padding_bits,
    }
    if any(data[key] != value for key, value in expected.items()):
        raise ValueError("incorrect complete packet accounting")
    if len(raw) * 8 != 632 + packet.partition_bits + sum(bits) + len(bits) + packet.padding_bits:
        raise ValueError("packet fields do not sum to the wire cost")
    return {
        "exact_rational_simplex_output": True,
        "gap_bound": str(envelope),
        "total_packet_bits": len(raw) * 8,
        "shared_geometry": True,
        "fractional_budget_optimal_for_envelope": not packet.uniform,
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        for mode in ("mixed", "uniform"):
            print(case["name"], mode, json.dumps(verify(case[mode]["certificate"]), sort_keys=True))
