"""Independently admit every numerical batch and reconstruct complete worker bytes."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import re
import statistics
import subprocess
from pathlib import Path

from verify_residual_roots import require, verify

ROOT = Path(__file__).resolve().parents[2]
METHODS = ("expanded-math", "expanded-gmp", "seeded-math", "seeded-gmp", "structured-residual")
SOURCES = {
    f"research/spectral_precision/{name}"
    for name in (
        "residual_roots.py",
        "verify_residual_roots.py",
        "residual_cases.py",
        "benchmark_residual.py",
    )
}
FORMAL = {"OptimizationDynamics/Complexity/Precision/ResidualRoot.lean"}
COHORT = (
    ("near-squares-H8", 64, "a38a18d28374cdaae62f69cb68e872c641138c6bef93dee9c8de52c984b40812"),
    ("near-squares-H128", 64, "eb22b754f3e9b4f179517db3526c534ac31af85d4f7de83049b11573d2ee3d5c"),
    ("near-squares-H1024", 128, "a80b1c38c0a46d86d55458fe45120d03bd98a0c2f096c716ba69dec5cee3e5f3"),
    ("near-squares-H4096", 128, "b64533df0a1997db832559c77558d74bfdff0cc09786cddd3d05cdf38f0237a2"),
    (
        "near-squares-H16384",
        128,
        "e82df48d000f800af0bb84e52b23cdee31853b808e7564508b72fed3e85b3def",
    ),
    (
        "wide-remainders-H1024",
        64,
        "d1a14ecabd58279a7ffa1962b2dca1b97a1718bc158f042ad10db4192cb6afdd",
    ),
    (
        "excess-fractional-H128-p2048",
        64,
        "4214a4749a533e8a59625287102d66e9e8430f569fb875ddcc07fdf37ecc19f8",
    ),
    ("mixed-magnitudes", 128, "59400f6aec00d7f32cbe329e2808877263a03d6acc8b57a214db464e516a1303"),
    ("trivial-seeds-H4096", 64, "70692b5879fad79fbe47954d23f51cec6c922a9b5d76a95085d905715115982a"),
)


def encoded(value: dict) -> bytes:
    """Reconstruct the canonical producer encoding without importing it."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def positive_clock(value: object) -> bool:
    """Reject non-numeric, non-finite and negative clock receipts."""
    return type(value) in (int, float) and math.isfinite(value) and value >= 0


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    """Check source ancestry, all certificates, medians and every raw worker receipt."""
    require(ledger["protocol"] == "near-square-resources-v1", "unknown numerical resource study")
    require(ledger["policies"] == list(METHODS), "changed numerical policy cohort")
    commit = ledger["base_source_commit"]
    require(
        isinstance(commit, str) and bool(re.fullmatch(r"[0-9a-f]{40}", commit)),
        "invalid source commit",
    )
    if check_sources:
        ancestor = subprocess.run(
            ["git", "merge-base", "--is-ancestor", commit, "HEAD"],
            cwd=ROOT,
            capture_output=True,
            check=False,
        )
        require(ancestor.returncode == 0, "numerical source history is unreachable")
    for field, closure in (("implementation_sha256", SOURCES), ("formal_support_sha256", FORMAL)):
        require(set(ledger[field]) == closure, "changed numerical source closure")
        for path, digest in ledger[field].items():
            require(
                isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest)),
                "invalid source digest",
            )
            if check_sources:
                require(
                    hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest,
                    "live numerical source differs",
                )
                blob = subprocess.run(
                    ["git", "show", f"{commit}:{path}"],
                    cwd=ROOT,
                    capture_output=True,
                    check=False,
                )
                require(
                    blob.returncode == 0 and hashlib.sha256(blob.stdout).hexdigest() == digest,
                    "immutable numerical source differs",
                )
    rows = ledger["measurements"]
    require(len(rows) == len(COHORT), "changed numerical workload count")
    jobs = certificates = fast = fallback = trivial = 0
    for index, (row, (name, count, digest)) in enumerate(zip(rows, COHORT, strict=True)):
        instance = row["instance"]
        require(
            instance["name"] == name and len(instance["roots"]) == count,
            "changed numerical workload",
        )
        require(
            hashlib.sha256(encoded(instance)).hexdigest() == row["input_sha256"] == digest,
            "changed numerical input bytes",
        )
        require(set(row["configurations"]) == set(METHODS), "missing numerical controls")
        expected_orders = []
        conclusions = None
        for repetition in range(3):
            offset = (index + 2 * repetition) % len(METHODS)
            expected_orders.append(list(METHODS[offset:] + METHODS[:offset]))
        require(row["run_order"] == expected_orders, "changed numerical run rotation")
        for method, config in row["configurations"].items():
            proof = config["proof"]
            case, audit = proof["case"], proof["audit"]
            require(
                case["instance"] == instance and case["method"] == method, "mismatched root query"
            )
            require(verify(case) == audit, "incorrect numerical admission")
            result = [(v["floor"], v["nonexact"]) for v in case["values"]]
            if conclusions is None:
                conclusions = result
            require(result == conclusions, "methods changed the numerical contract")
            serialized = encoded(proof)
            proof_digest = hashlib.sha256(serialized).hexdigest()
            runs = config["runs3"]
            require(len(runs) == 3, "missing complete numerical workers")
            for run in runs:
                worker = run["worker"]
                require(
                    worker["proof_json_bytes"] == len(serialized)
                    and worker["proof_sha256"] == proof_digest,
                    "incorrect proof byte receipt",
                )
                phases = worker["phases_seconds"]
                require(
                    set(phases)
                    == {
                        "instances",
                        "native_setup",
                        "construction",
                        "independent_audit",
                        "serialization_and_hash",
                    },
                    "changed numerical timing phases",
                )
                require(
                    all(
                        positive_clock(x)
                        for x in [*phases.values(), worker["worker_seconds"], run["wall_seconds"]]
                    ),
                    "invalid numerical clock",
                )
                require(
                    math.isclose(
                        sum(phases.values()), worker["worker_seconds"], rel_tol=1e-9, abs_tol=1e-9
                    ),
                    "numerical phase clocks do not add up",
                )
                require(
                    worker["worker_seconds"] <= run["wall_seconds"],
                    "worker exceeds complete wall time",
                )
                memory, resident = worker["sampled_executable_hwm_bytes"], worker["resident_bytes"]
                require(
                    type(memory) is int
                    and type(resident) is int
                    and 0 < resident <= memory
                    and memory % 1024 == resident % 1024 == 0,
                    "invalid process memory sample",
                )
                require(
                    worker["memory_source"]
                    == "/proc/self/status after proof serialization, before worker output",
                    "changed memory sampling scope",
                )
                versions = (
                    {"gmpy2": "2.2.1", "gmp": "GMP 6.3.0"}
                    if method.endswith("-gmp") and audit["root_calls"]
                    else {}
                )
                require(worker["native_versions"] == versions, "changed measured native kernels")
                output = encoded({"proof": proof, **worker})
                require(
                    run["worker_output_bytes"] == len(output)
                    and run["worker_output_sha256"] == hashlib.sha256(output).hexdigest(),
                    "complete worker bytes differ",
                )
                jobs += 1
            require(
                config["wall_seconds_median3"]
                == statistics.median(r["wall_seconds"] for r in runs),
                "incorrect wall median",
            )
            require(
                config["sampled_hwm_bytes_median3"]
                == statistics.median(r["worker"]["sampled_executable_hwm_bytes"] for r in runs),
                "incorrect memory median",
            )
            certificates += audit["certified_roots"]
            fast += audit["fast_certificates"]
            fallback += audit["fallback_certificates"]
            trivial += audit["trivial_certificates"]
    return {
        "jobs": jobs,
        "unique_proofs": len(rows) * len(METHODS),
        "certified_roots": certificates,
        "fast_certificates": fast,
        "fallback_certificates": fallback,
        "trivial_certificates": trivial,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger",
        nargs="?",
        type=Path,
        default=Path(__file__).resolve().parent / "results" / "residual_root_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
