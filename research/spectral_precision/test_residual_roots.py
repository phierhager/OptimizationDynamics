"""Cross-check root certificates, wide brackets, output bounds and forgeries."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import math
import subprocess
import sys
import unittest
from pathlib import Path

from residual_cases import make_case
from residual_roots import METHODS, solve
from verify_residual_roots import verify

AVAILABLE = tuple(m for m in METHODS if not m.endswith("-gmp") or importlib.util.find_spec("gmpy2"))


class ResidualRootTests(unittest.TestCase):
    """Compare independent square certificates with the standard root oracle."""

    def test_exhaustive_small_seeds_and_all_precisions(self) -> None:
        """Cover exact squares, perfect scaled roots, corrections and fallback."""
        for r in range(25):
            rows = [
                {"integer": format(r, "x"), "remainder": format(d, "x"), "bits": p}
                for d in range(2 * r + 1)
                for p in range(9)
            ]
            for start in range(0, len(rows), 256):
                instance = {"protocol": "near-square-input-v1", "roots": rows[start : start + 256]}
                for method in AVAILABLE:
                    case = solve(instance, method)
                    audit = verify(case)
                    self.assertEqual(audit["certified_roots"], len(instance["roots"]))
                    for item, value in zip(instance["roots"], case["values"], strict=True):
                        d, p = int(item["remainder"], 16), item["bits"]
                        q = (r * r + d) << (2 * p)
                        expected = math.isqrt(q)
                        self.assertEqual(int(value["floor"], 16), expected)
                        self.assertEqual(value["nonexact"], expected * expected != q)

    def test_large_literal_output_and_operand_envelopes(self) -> None:
        """The structured operand bound coexists with large literal numerators."""
        for index in (1, 2, 3, 4):
            instance = make_case(index)
            h = instance["roots"][0]["bits"] - 9
            residual, expanded = (
                solve(instance, "structured-residual"),
                solve(instance, "expanded-math"),
            )
            a, b = verify(residual), verify(expanded)
            self.assertEqual(a["root_calls"], 0)
            self.assertEqual(a["fast_certificates"], len(instance["roots"]))
            self.assertLessEqual(a["combined_arithmetic_bits"], 2 * h + 22)
            self.assertGreaterEqual(a["literal_output_bits"], 2 * h + 10)
            self.assertGreaterEqual(b["combined_arithmetic_bits"], 4 * h + 19)
            self.assertEqual(
                [(v["floor"], v["nonexact"]) for v in residual["values"]],
                [(v["floor"], v["nonexact"]) for v in expanded["values"]],
            )

    def test_wide_brackets_fall_back_and_charge_seed_recovery(self) -> None:
        """High remainder or excess requested precision invalidates the fast path."""
        for index in (5, 6):
            instance = make_case(index)
            for method in AVAILABLE:
                case = solve(instance, method)
                audit = verify(case)
                n = len(instance["roots"])
                self.assertEqual(audit["fast_certificates"], 0)
                self.assertEqual(
                    audit["fallback_certificates"], 0 if method.startswith("expanded-") else n
                )
                self.assertEqual(audit["root_calls"], 2 * n if method.startswith("seeded-") else n)

    def test_common_trivial_shortcuts_do_not_favor_a_policy(self) -> None:
        """Every method uses the supplied seed for zero remainder or zero bits."""
        instance = make_case(8)
        outputs = []
        for method in AVAILABLE:
            case = solve(instance, method)
            audit = verify(case)
            self.assertEqual(audit["root_calls"], 0)
            self.assertEqual(audit["trivial_certificates"], len(instance["roots"]))
            outputs.append(case["values"])
        self.assertTrue(all(output == outputs[0] for output in outputs))

    def test_forged_roots_branches_exactness_and_resources(self) -> None:
        """Reject altered numerical conclusions and understated arithmetic work."""
        case = solve(make_case(1), "structured-residual")
        changes = (
            (("values", 0, "floor"), "0"),
            (("values", 0, "nonexact"), False),
            (("values", 0, "witness", "correction"), "ffff"),
            (("values", 0, "witness", "kind"), "expanded"),
            (("instance", "roots", 0, "integer"), "0"),
            (("instance", "roots", 0, "bits"), True),
            (("values", 0, "floor"), "00"),
            (("resources", "explicit_arithmetic_bits"), 0),
            (("resources", "root_calls"), 1),
            (("resources", "candidate_tests"), 0),
        )
        for path, changed in changes:
            forged = copy.deepcopy(case)
            target = forged
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = changed
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify(forged)

    def test_invalid_integer_part_is_not_a_free_root_oracle(self) -> None:
        """A seed outside the square-root interval must be rejected by both sides."""
        instance = {
            "protocol": "near-square-input-v1",
            "roots": [{"integer": "1", "remainder": "3", "bits": 4}],
        }
        for method in AVAILABLE:
            with self.subTest(method=method), self.assertRaises(ValueError):
                solve(instance, method)

    def test_complete_cli_workers_retain_literal_proofs_and_setup(self) -> None:
        """A fresh worker's serialized proof and phase accounting independently agree."""
        executable = Path(__file__).resolve().parent / "benchmark_residual.py"
        for method in AVAILABLE:
            process = subprocess.run(
                [sys.executable, str(executable), "--worker", "0", method],
                capture_output=True,
                check=True,
                timeout=30,
            )
            self.assertFalse(process.stderr)
            result = json.loads(process.stdout)
            proof = result["proof"]
            self.assertEqual(verify(proof["case"]), proof["audit"])
            raw = json.dumps(proof, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
            self.assertEqual(len(raw), result["proof_json_bytes"])
            self.assertEqual(hashlib.sha256(raw).hexdigest(), result["proof_sha256"])
            self.assertAlmostEqual(sum(result["phases_seconds"].values()), result["worker_seconds"])
            self.assertIn("native_setup", result["phases_seconds"])


if __name__ == "__main__":
    unittest.main()
