"""Certified scaled roots of supplied near-squares, with explicit operand accounting.

The input represents sqrt(r*r+d), with 0 <= d <= 2*r. Recovering this
representation from an arbitrary radicand is a separate, measured control.
This is classical remainder arithmetic, not a new integer-root algorithm.
"""

from __future__ import annotations

import math

METHODS = ("expanded-math", "expanded-gmp", "seeded-math", "seeded-gmp", "structured-residual")


class Arithmetic:
    """Count named arithmetic operands, excluding opaque kernel internals."""

    def __init__(self) -> None:
        """Initialize the counters before any measured arithmetic."""
        self.maximum = 0
        self.root_bits = 0
        self.root_calls = 0

    def note(self, *values: int) -> None:
        """Observe the bit lengths of already formed arithmetic values."""
        self.maximum = max(self.maximum, *(abs(v).bit_length() for v in values))

    def root(self, value: int, native: bool) -> int:
        """Include conversion and optional native import in the measured call."""
        self.note(value)
        self.root_bits = max(self.root_bits, value.bit_length())
        self.root_calls += 1
        if native:
            import gmpy2  # noqa: PLC0415 — charge optional baseline import to this worker.

            result = int(gmpy2.isqrt(value))
        else:
            result = math.isqrt(value)
        self.note(result)
        return result


def solve(instance: dict, method: str) -> dict:
    """Produce literal dyadic numerators and independently checkable witnesses."""
    if method not in METHODS or instance.get("protocol") != "near-square-input-v1":
        raise ValueError("unknown numerical root contract")
    if not 1 <= len(instance["roots"]) <= 256:
        raise ValueError("between one and 256 supplied near-squares required")
    arithmetic = Arithmetic()
    values, fast, fallbacks, candidate_tests, correction_bits, trivial = [], 0, 0, 0, 0, 0
    for item in instance["roots"]:
        r, d, p = int(item["integer"], 16), int(item["remainder"], 16), item["bits"]
        if r < 0 or not 0 <= d <= 2 * r or type(p) is not int or not 0 <= p <= 32768:
            raise ValueError("invalid near-square seed or fractional precision")
        if r.bit_length() > 32769:
            raise ValueError("integer part exceeds the stated input contract")
        arithmetic.note(r, d, 2 * r, p, 2 * p)
        rt = r << p
        arithmetic.note(rt)
        if d == 0 or p == 0:
            values.append(
                {"floor": format(rt, "x"), "nonexact": d != 0, "witness": {"kind": "seed"}}
            )
            arithmetic.note(rt + int(d != 0))
            trivial += 1
            continue
        expanded = method.startswith("expanded-")
        if method.startswith("seeded-"):
            square = r * r
            q = square + d
            seed = arithmetic.root(q, method.endswith("-gmp"))
            seed_square = seed * seed
            arithmetic.note(square, q, seed_square)
            r, d = seed, q - seed_square
            arithmetic.note(r, d)
        if not expanded:
            if r == 0:
                lo = hi = 0
                dt = divisor = 0
                successor_divisor = 1
            else:
                dt = d << p
                divisor, successor_divisor = 2 * r, 2 * r + 1
                lo, hi = dt // successor_divisor, dt // divisor
            width = hi - lo
            arithmetic.note(dt, divisor, successor_divisor, lo, hi, width)
            expanded = width > 1
            fallbacks += int(expanded)
        if expanded:
            square = r * r
            q = square + d
            target = q << (2 * p)
            floor = arithmetic.root(target, method.endswith("-gmp"))
            lower, successor = floor * floor, floor + 1
            upper = successor * successor
            arithmetic.note(square, q, target, lower, successor, upper)
            nonexact = lower != target
            witness = {"kind": "expanded"}
        else:
            target = d << (2 * p)
            twice = 2 * rt
            u = hi
            factor = twice + u
            lower = u * factor
            arithmetic.note(target, twice, u, factor, lower)
            candidate_tests += 1
            if lower > target:
                u -= 1
                factor = twice + u
                lower = u * factor
                arithmetic.note(u, factor, lower)
            successor = u + 1
            upper_factor = twice + successor
            upper = successor * upper_factor
            floor = rt + u
            arithmetic.note(successor, upper_factor, upper, floor, floor + 1)
            if not lower <= target < upper:
                raise ArithmeticError("residual bracket failed to certify its correction")
            nonexact = lower != target
            correction_bits = max(correction_bits, u.bit_length())
            witness = {"kind": "residual", "correction": format(u, "x")}
            fast += 1
        values.append({"floor": format(floor, "x"), "nonexact": nonexact, "witness": witness})
    return {
        "protocol": "near-square-roots-v1",
        "instance": instance,
        "method": method,
        "values": values,
        "resources": {
            "explicit_arithmetic_bits": arithmetic.maximum,
            "root_calls": arithmetic.root_calls,
            "root_input_bits": arithmetic.root_bits,
            "fast_certificates": fast,
            "fallback_certificates": fallbacks,
            "candidate_tests": candidate_tests,
            "correction_bits": correction_bits,
            "trivial_certificates": trivial,
        },
    }
