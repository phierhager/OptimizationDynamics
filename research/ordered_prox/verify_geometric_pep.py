"""Independent integer audit of the symbolic geometric-PEP certificate format.

The fixed universal lower/upper theorems supply the mathematical guarantee.
This program verifies specialization, finite-law parameters, accuracy and
representation fields. It performs no per-job kernel replay or Bellman DP.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path


def natural(value: object) -> int:
    if (
        not isinstance(value, str)
        or not 1 <= len(value) <= 1024
        or not value.isascii()
        or not value.isdecimal()
        or (len(value) > 1 and value[0] == "0")
    ):
        raise ValueError("noncanonical decimal natural")
    return int(value)


def at_most_shifted(left: int, right: int, exponent: int) -> bool:
    """Compare left <= right*2**exponent without allocating a huge power."""
    if left <= 0 or right <= 0 or exponent < 0:
        raise ValueError("positive integer operands and nonnegative shift required")
    size = right.bit_length() + exponent
    if left.bit_length() != size:
        return left.bit_length() < size
    # Equal bit lengths force this shift to be bounded by the input's own size.
    return left <= right << exponent


def verify_case(case: dict) -> dict:
    if (
        set(case)
        != {
            "protocol",
            "horizon",
            "game",
            "learner_law",
            "lower",
            "upper",
            "accuracy_bits",
            "theorems",
            "resources",
        }
        or set(case["lower"]) != {"numerator", "denominator"}
        or set(case["upper"])
        != {
            "center_numerator",
            "center_denominator",
            "correction_numerator",
            "correction_odd_denominator",
            "correction_power_two",
        }
    ):
        raise ValueError("unexpected explicit records or certificate fields")
    if case["protocol"] != "geometric-analytic-interval-v1" or case["game"] != (
        "fixed scalar; unit endpoint losses; left ties; public action feedback"
    ):
        raise ValueError("incorrect endpoint game or certificate protocol")
    horizon = natural(case["horizon"])
    if horizon < 3:
        raise ValueError("analytic certificate requires horizon >=3")
    upper, lower = case["upper"], case["lower"]
    number = upper["correction_numerator"]
    seeds = {13: (3, 3), 7: (4, 2), 5: (5, 2)}
    if type(number) is not int or number not in seeds:
        raise ValueError("incorrect geometric remainder coefficient")
    seed_horizon, seed_exponent = seeds[number]
    exponent = natural(upper["correction_power_two"])
    block = exponent - seed_exponent
    if block < 0 or horizon != seed_horizon + 3 * block:
        raise ValueError("remainder does not specialize the three-round recurrence")
    center = 3 * horizon - (4 if horizon & 1 else 5)
    if (
        natural(lower["numerator"]) != center
        or natural(upper["center_numerator"]) != center
        or type(lower["denominator"]) is not int
        or lower["denominator"] != 6
        or type(upper["center_denominator"]) is not int
        or upper["center_denominator"] != 6
        or type(upper["correction_odd_denominator"]) is not int
        or upper["correction_odd_denominator"] != 3
    ):
        raise ValueError("incorrect parity center or denominator")
    if case["learner_law"] != {
        "name": "bilateral-geometric-cap",
        "depth_cap": str(horizon - 1),
    }:
        raise ValueError("incorrect finite geometric learner law")
    if case["theorems"] != {
        "lower": "OptimizationDynamics.ScalarPerturbation.Periodic.regret_lower_bound",
        "upper": "OptimizationDynamics.ScalarPerturbation.Geometric.expected_regret_le_closed",
    }:
        raise ValueError("certificate references different universal theorems")
    bits = natural(case["accuracy_bits"])
    if bits > exponent or not at_most_shifted(number, 3, exponent - bits):
        raise ValueError("interval misses its promised dyadic width")
    resources = {
        "law_atoms_if_expanded": str(2 * horizon),
        "upper_denominator_bits_if_expanded": str(exponent + 1),
        "explicit_state_records": 0,
        "explicit_weight_records": 0,
        "integer_horizon_bits": horizon.bit_length(),
        "integer_exponent_bits": exponent.bit_length(),
    }
    if case["resources"] != resources or any(
        type(case["resources"][key]) is not int
        for key in (
            "explicit_state_records",
            "explicit_weight_records",
            "integer_horizon_bits",
            "integer_exponent_bits",
        )
    ):
        raise ValueError("incorrect representation resource fields")
    return {
        "horizon": str(horizon),
        "accuracy_bits": str(bits),
        "upper_denominator_bits_if_expanded": str(exponent + 1),
        "universal_theorems_reused": True,
        "kernel_replayed_per_certificate": False,
        "rational_bound_expanded": False,
        "exact_minimax": False,
    }


def expand_bounds(case: dict, max_exponent: int = 4096) -> tuple:
    """Optional small-case adapter, excluded from the compact representation."""
    from fractions import Fraction

    verify_case(case)
    upper = case["upper"]
    exponent = natural(upper["correction_power_two"])
    if type(max_exponent) is not int or not 0 <= max_exponent <= 4096 or exponent > max_exponent:
        raise ValueError("explicit rational expansion exceeds its cap")
    lower = Fraction(natural(case["lower"]["numerator"]), 6)
    return lower, lower + Fraction(upper["correction_numerator"], 3 * 2**exponent)


def verify_artifact(artifact: dict) -> dict:
    checked = [verify_case(case) for case in artifact["cases"]]
    horizons = [natural(row["horizon"]) for row in checked]
    if not horizons or horizons != sorted(set(horizons)):
        raise ValueError("duplicate or unordered horizon evidence")
    return {
        "certificates": len(checked),
        "largest_horizon": str(horizons[-1]),
        "all_width_contracts_checked": True,
        "per_certificate_scope": "integer specialization of fixed verified theorems",
        "universal_proof_setup_required": True,
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
