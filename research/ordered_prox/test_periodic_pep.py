"""Actual trajectories, finite boundary reduction, and generic game certificates."""

from __future__ import annotations

import copy
import hashlib
import json
import unittest
from fractions import Fraction as Q
from pathlib import Path

from periodic_pep import construct, geometric_weights
from verify_causal_pep import verify_case
from verify_periodic_pep import verify_measurement


def trajectory(cell: int, horizon: int, first: bool, mode: int) -> Q:
    signed = paid = previous = 0
    side = phase = known = None
    for time in range(horizon):
        if time == 0:
            prediction = first
        elif known is not None:
            prediction = known <= signed
        else:
            prediction = not side if time % 4 == phase else side
        observed = cell <= signed
        paid += int(prediction == observed)
        if time == 0:
            side = observed
            phase = (mode + 1 + 2 * int(observed != first)) % 4
        elif known is None and observed != side:
            known = max(previous, signed)
        previous = signed
        signed += -1 if prediction else 1
    return Q(paid) - Q(horizon - abs(signed), 2)


def normal_form(horizon: int, depth: int, first_error: int, mode: int) -> Q:
    odd = depth % 2
    switch = 2 * depth + 1 + 2 * first_error + (1 - 2 * mode) * odd
    if horizon <= switch:
        errors = first_error + (horizon + 2 - mode - 2 * first_error) // 4
        return Q(max(horizon - 2 * errors, 0))
    errors = first_error + (depth + 1 - mode) // 2 + int(odd != mode)
    endpoint = Q(depth + odd, 2) if horizon % 2 == 0 else Q(depth - odd + 1, 2)
    return Q(horizon, 2) - errors + endpoint + int(horizon == switch + 1 and odd != mode)


def profile_margin(horizon: int, depth: int) -> Q:
    mean = sum(
        Q(2 if mode == horizon % 2 else 1, 6) * normal_form(horizon, depth, error, mode)
        for error in (0, 1)
        for mode in (0, 1)
    )
    constant = Q(5, 6) if horizon % 2 == 0 else Q(2, 3)
    return mean - Q(horizon, 2) + constant


def synthetic_measurement() -> dict:
    """Mathematical test proofs with fabricated clocks, never benchmark evidence."""
    from causal_pep import solve

    methods = {
        "periodic": ({}, construct(4)),
        "weights_tight": (
            {"representation": "weights", "tolerance": 1e-9},
            solve(4, "weights", 1e-9),
        ),
        "prefix_default": (
            {"representation": "prefix", "tolerance": 1e-7},
            solve(4, "prefix", 1e-7),
        ),
    }
    configs = {}
    for name, (parameters, original) in methods.items():
        case = {k: v for k, v in original.items() if k != "seconds"}
        audit = verify_case(case)
        payload = json.dumps(
            {"case": case, "audit": audit}, sort_keys=True, separators=(",", ":")
        ).encode()
        job = {
            "wall_seconds": 0.5,
            "worker": {
                "status": "certified",
                "audit": audit,
                "proof_sha256": hashlib.sha256(payload).hexdigest(),
                "proof_json_bytes": len(payload),
                "resident_bytes": 900,
                "peak_process_rss_bytes": 1000,
                "memory_source": "/proc/self/status after proof serialization",
                "worker_seconds": 0.4,
                "phases_seconds": {"imports": 0.1, "construct": 0.2, "audit": 0.1},
            },
        }
        configs[name] = {
            "parameters": parameters,
            "case": case,
            "runs3": [copy.deepcopy(job) for _ in range(3)],
            "cold_seconds_median3": 0.5,
        }
    return {"horizon": 4, "epsilon": "1", "configurations": configs}


class PeriodicPEPTests(unittest.TestCase):
    def test_normal_form_matches_actual_trajectories_and_reflection(self) -> None:
        for horizon in range(1, 33):
            for depth in range(horizon + 1):
                for error in (0, 1):
                    for mode in (0, 1):
                        expected = normal_form(horizon, depth, error, mode)
                        self.assertEqual(trajectory(-depth, horizon, not error, mode), expected)
                        self.assertEqual(
                            trajectory(1 + depth, horizon, bool(error), mode), expected
                        )

    def test_all_boundary_regions_with_large_quotients(self) -> None:
        for quotient in (0, 1, 2, 10**9):
            for residue in range(4):
                horizon = 4 * quotient + residue
                if not horizon:
                    continue
                for difference in (-10, -1, 0, 1, 2, 10):
                    half_depth = quotient - difference
                    if half_depth < 0:
                        continue
                    for odd in (0, 1):
                        self.assertGreaterEqual(profile_margin(horizon, 2 * half_depth + odd), 0)

    def test_constructed_flows_and_laws_pass_the_generic_verifier(self) -> None:
        for horizon in (1, 2, 3, 5, 6, 8, 12, 16):
            case = construct(horizon)
            verify_case(case)
            constant = Q(5, 6) if horizon % 2 == 0 else Q(2, 3)
            epsilon = Q(1, 2 ** max(0, (horizon - 2) // 3))
            self.assertGreaterEqual(Q(case["lower"]), Q(horizon, 2) - constant)
            self.assertLessEqual(Q(case["upper"]), Q(horizon, 2) - constant + epsilon)
            self.assertLessEqual(Q(case["upper"]) - Q(case["lower"]), epsilon)

    def test_intervals_contain_saved_exact_minimax_values(self) -> None:
        saved = json.loads((Path(__file__).parent / "results" / "causal_pep.json").read_text())
        for horizon in (3, 8, 16, 24, 32):
            exact = next(c for c in saved["cases"] if c["horizon"] == horizon)
            proposed = construct(horizon)
            self.assertLessEqual(Q(proposed["lower"]), Q(exact["lower"]))
            self.assertLessEqual(Q(exact["upper"]), Q(proposed["upper"]))

    def test_forged_periodic_flow_is_rejected(self) -> None:
        bad = copy.deepcopy(construct(6))
        bad["dual"][0]["flow"][0] = "500001/1000000"
        with self.assertRaisesRegex(ValueError, "causal reach"):
            verify_case(bad)

    def test_geometric_cell_law_has_the_stated_classical_entropy(self) -> None:
        for horizon in range(1, 25):
            masses = geometric_weights(horizon)
            self.assertEqual(masses, masses[::-1])
            self.assertEqual(len(masses), 2 * horizon)
            entropy = sum(w * (w.denominator.bit_length() - 1) for w in masses)
            self.assertEqual(entropy, Q(3) - Q(2) ** (2 - horizon))

    def test_resource_audit_rejects_an_unmet_accuracy_contract(self) -> None:
        fixture = synthetic_measurement()
        verify_measurement(fixture)
        fixture["epsilon"] = "1/1000000"
        with self.assertRaisesRegex(ValueError, "interval accuracy"):
            verify_measurement(fixture)

    def test_resource_audit_rejects_a_forged_timing_median(self) -> None:
        fixture = synthetic_measurement()
        fixture["configurations"]["periodic"]["cold_seconds_median3"] = 0.01
        with self.assertRaisesRegex(ValueError, "median"):
            verify_measurement(fixture)


if __name__ == "__main__":
    unittest.main()
