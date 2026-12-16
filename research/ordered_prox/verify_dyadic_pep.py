"""Independent sparse-integer containment and minimal-grid audit.

Neither the actor nor its quotient/residue precision-selection formula is
imported. Containment is checked by clearing denominators symbolically.
The auditor accepts no unbounded output exponent and never expands 2**e.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

from verify_geometric_pep import verify_case as verify_analytic


def decimal(value: object, limit: int = 2500) -> int:
    if (
        not isinstance(value, str)
        or not 1 <= len(value) <= limit
        or not value.isascii()
        or not value.isdecimal()
        or (len(value) > 1 and value[0] == "0")
    ):
        raise ValueError("noncanonical or excessive explicit integer")
    return int(value)


def shifted_le(a: int, p: int, b: int, e: int) -> bool:
    """a*2**p <= b*2**e with positive a, possibly nonpositive b."""
    if a <= 0 or p < 0 or e < 0:
        raise ValueError("invalid sparse comparison")
    if b <= 0:
        return False
    left_size, right_size = a.bit_length() + p, b.bit_length() + e
    if left_size != right_size:
        return left_size < right_size
    # Equal lengths bound the remaining shift by the explicit operands' sizes.
    if p >= e:
        return a << (p - e) <= b
    return a <= b << (e - p)


def upper_le_grid(center: int, number: int, exponent: int, value: int, p: int) -> bool:
    """center/6 + number/(3*2**exponent) <= value/2**p."""
    budget = 6 * value - (center << p)
    return shifted_le(2 * number, p, budget, exponent)


def verify_case(case: dict) -> dict:
    if (
        set(case)
        != {
            "protocol",
            "analytic_interval",
            "grid_precision_bits",
            "lower_numerator",
            "upper_numerator",
            "denominator",
        }
        or case["protocol"] != "geometric-dyadic-enclosure-v1"
    ):
        raise ValueError("unexpected dyadic certificate fields or protocol")
    capsule = case["analytic_interval"]
    analytic = verify_analytic(capsule)
    if len(analytic["horizon"]) > 1023:
        raise ValueError("ordinary interface exceeds its horizon digit cap")
    bits = int(analytic["accuracy_bits"])
    p = case["grid_precision_bits"]
    if type(p) is not int or not 0 <= bits <= 4096 or not bits <= p <= min(4097, bits + 1):
        raise ValueError("incorrect explicit precision or guard-bit budget")
    lo, hi, denominator = (
        decimal(case[key]) for key in ("lower_numerator", "upper_numerator", "denominator")
    )
    if denominator.bit_length() != p + 1 or denominator & (denominator - 1):
        raise ValueError("incorrect dyadic denominator")
    center = int(capsule["lower"]["numerator"])
    number = capsule["upper"]["correction_numerator"]
    exponent = int(capsule["upper"]["correction_power_two"])
    if not 6 * lo <= center * denominator < 6 * (lo + 1):
        raise ValueError("lower endpoint is not the tight grid floor")
    if not upper_le_grid(center, number, exponent, hi, p):
        raise ValueError("upper endpoint fails containment")
    if upper_le_grid(center, number, exponent, hi - 1, p):
        raise ValueError("upper endpoint is not the tight grid ceiling")
    if not 0 < hi - lo <= 1 << (p - bits):
        raise ValueError("dyadic interval misses the promised width")
    if p > bits:
        coarse_lower = (center << bits) // 6
        if upper_le_grid(center, number, exponent, coarse_lower + 1, bits):
            raise ValueError("a coarser grid already satisfies the width")
    return {
        "horizon": analytic["horizon"],
        "accuracy_bits": str(bits),
        "minimum_grid_precision_bits": p,
        "guard_bits": p - bits,
        "ordinary_integer_bits": lo.bit_length() + hi.bit_length() + denominator.bit_length(),
        "contains_both_analytic_bounds": True,
        "exact_minimax": False,
        "geometric_power_expanded": False,
        "universal_theorems_reused": True,
        "kernel_replayed_per_certificate": False,
    }


def verify_artifact(artifact: dict) -> dict:
    rows = [verify_case(case) for case in artifact["cases"]]
    keys = [(int(row["horizon"]), int(row["accuracy_bits"])) for row in rows]
    if not rows or keys != sorted(set(keys)):
        raise ValueError("duplicate or unordered dyadic evidence")
    return {
        "certificates": len(rows),
        "largest_horizon_digits": len(rows[-1]["horizon"]),
        "guard_bit_cases": sum(row["guard_bits"] for row in rows),
        "all_minimum_grid_precisions_checked": True,
        "scope": "containment of the analytic interval, not exact minimax enclosure optimality",
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
