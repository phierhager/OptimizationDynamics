"""Compare separate uniform/logistic FPL policies at measured expected accuracy.

The original sixteen inputs/rates/seeds are retained for the logistic
baselines. The uniform rate depends only on the public horizon. Four binary
cases also compare score-based and direct-count prefix implementations.
"""

from __future__ import annotations

import hashlib
import json
import platform
import resource
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path

from benchmark_mpfr import encoded

MODES = (
    "logistic_eager",
    "logistic_lazy",
    "logistic_shared",
    "uniform_eager",
    "uniform_cell",
    "uniform_shared",
)


def act(losses, data: dict, eta: Q, cap: int, seed: int, method: str) -> dict:
    """Load only the numerical implementation needed by this method."""
    if method.startswith("uniform_"):
        from uniform_learning import run_uniform

        return run_uniform(losses, data["scale"], eta, cap, seed, mode=method[8:])
    if method == "logistic_shared":
        from shared_learning import run_shared

        return run_shared(losses, data["scale"], eta, cap, seed)
    from lazy_learning import run_implicit

    return run_implicit(
        losses,
        data["scale"],
        eta,
        cap,
        seed,
        lazy=method == "logistic_lazy",
        rounded=False,
        arithmetic="mpfr",
    )


def trace_audit(data: dict, actor: dict, method: str) -> dict:
    """Use the independent verifier for the policy actually executed."""
    if method.startswith("uniform_"):
        from verify_uniform import verify
    elif method == "logistic_shared":
        from verify_shared import verify
    else:
        from verify_lazy import verify
    return verify(data, actor)


def policy_audit(data: dict, eta: Q, cap: int, method: str) -> tuple[dict, dict]:
    """Audit expected accuracy and request costs separately from the trace."""
    if method.startswith("uniform_"):
        from verify_uniform import expected_policy, resource_contract

        expected = expected_policy(data, eta, cap)
        return expected, resource_contract(method[8:], data, cap, expected)
    from verify_hybrid import cutoff_bounds, geometry_bounds
    from verify_lazy import expected_regret_interval

    expected = expected_regret_interval(data, eta, cap, include_geometry=True)
    if method == "logistic_shared":
        return expected, {"requested_total": cap, "generated_total": 64, "quantile_certificates": 1}
    cutoff = cap if method == "logistic_lazy" else 0
    return expected, {
        "support": cutoff_bounds(cap, cutoff, expected["max_active_support"]),
        "geometry": geometry_bounds(cap, cutoff, expected["round_geometry"]),
    }


def worker(specification: Path) -> None:
    """One new process including all trace, accuracy, resource and proof work."""
    start = time.perf_counter()
    import numpy as np
    from verify_learning import decode_losses

    imported = time.perf_counter()
    spec = json.loads(specification.read_text())
    data, cap, method = spec["input"], spec["cap"], spec["method"]
    losses, eta = np.array(decode_losses(data), dtype=np.uint16), Q(spec["eta"])
    decoded = time.perf_counter()
    actor = act(losses, data, eta, cap, spec["seed"], method)
    acted = time.perf_counter()
    audit = trace_audit(data, actor, method)
    verified = time.perf_counter()
    expected, budgets = policy_audit(data, eta, cap, method)
    checked = time.perf_counter()
    core = {"input": data, "actor": actor, "audit": audit, "policy": expected, "budgets": budgets}
    payload = encoded(core)
    actor_hash = hashlib.sha256(encoded(actor)).hexdigest()
    policy_hash = hashlib.sha256(encoded(expected)).hexdigest()
    proof_hash = hashlib.sha256(payload).hexdigest()
    serialized = time.perf_counter()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    memory = {}
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith(("VmHWM:", "VmRSS:")):
            key, value = line.split(":", 1)
            memory[key] = int(value.split()[0]) * 1024
    summary = {
        "actor_sha256": actor_hash,
        "policy_sha256": policy_hash,
        "proof_sha256": proof_hash,
        "proof_json_bytes": len(payload),
        "peak_process_rss_bytes": memory["VmHWM"],
        "resident_after_serialization_bytes": memory["VmRSS"],
        "lifetime_rusage_peak_rss_bytes": int(
            rss * 1024 if sys.platform.startswith("linux") else rss
        ),
        "memory_source": "/proc/self/status after proof serialization",
        "audit": audit,
        "budgets": budgets,
        "phases_seconds": {
            "imports": imported - start,
            "input_decode": decoded - imported,
            "actor_with_first_backend_import": acted - decoded,
            "independent_trace_audit": verified - acted,
            "independent_policy_resource_audit": checked - verified,
            "serialization_and_hashes": serialized - checked,
        },
        "worker_seconds": serialized - start,
    }
    print(json.dumps(summary))


def fresh_job(case: dict, cap: int, method: str, folder: str) -> tuple[dict, float]:
    """Stage input and include interpreter startup and result transfer."""
    before = time.perf_counter()
    spec = {
        "input": case["input"],
        "cap": cap,
        "method": method,
        "eta": case["uniform_eta"] if method.startswith("uniform_") else case["eta"],
        "seed": case["action_seed"],
    }
    path = Path(folder) / "job.json"
    path.write_text(json.dumps(spec))
    result = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--worker", str(path)],
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(result.stdout), time.perf_counter() - before


def binary_cases() -> list[dict]:
    """Fixed binary integer inputs; the random workload seed is public."""
    import random

    import numpy as np
    from learning import loss_blob
    from uniform_learning import horizon_rate

    cases = []
    rng = random.Random(20261216)
    fixtures = {
        "alternating": (1, [[0, 1], [1, 0]] * 128),
        "random_grid": (16, [[rng.randrange(17), rng.randrange(17)] for _ in range(256)]),
    }
    for name, (scale, rows) in fixtures.items():
        data = loss_blob(np.array(rows, dtype=np.uint16)) | {"scale": scale}
        for seed in (20261230, 20261249):
            cases.append(
                {
                    "name": f"binary_{name}_t256_seed{seed}",
                    "input": data,
                    "eta": str(2 * horizon_rate(256)),
                    "action_seed": seed,
                    "input_origin": "cycle-10 fixed binary fixture; logistic rate=2*uniform rate",
                }
            )
    return cases


def run() -> dict:
    """Three rotated repetitions per timing scope, no concurrent local builds."""
    import gmpy2 as g
    import numpy as np
    from uniform_learning import horizon_rate
    from verify_learning import decode_losses

    source = Path(__file__).parent / "results" / "hybrid_frontiers.json"
    source_bytes = source.read_bytes()
    previous = json.loads(source_bytes)
    originals = [
        {k: c[k] for k in ("name", "input", "eta", "action_seed")}
        | {"input_origin": "unchanged cycle-7 input, logistic rate and action seed"}
        for c in previous["cases"]
    ] + binary_cases()
    cap, cases = previous["cap"], []
    with tempfile.TemporaryDirectory(prefix="optimization-uniform-") as temporary:
        for case in originals:
            data, seed = case["input"], case["action_seed"]
            case["uniform_eta"] = str(horizon_rate(data["horizon"]))
            losses = np.array(decode_losses(data), dtype=np.uint16)
            modes = MODES + (("uniform_binary",) if data["actions"] == 2 else ())
            actors = {}
            elapsed = {name: [] for name in modes}
            pipelines = {name: [] for name in modes}
            jobs = {name: [] for name in modes}

            def actor_for(name: str, case=case, data=data, losses=losses, seed=seed):
                rate = case["uniform_eta"] if name.startswith("uniform_") else case["eta"]
                return act(losses, data, Q(rate), cap, seed, name)

            for repeat in range(3):
                offset = (repeat + len(cases)) % len(modes)
                for name in modes[offset:] + modes[:offset]:
                    before = time.perf_counter()
                    actor = actor_for(name)
                    elapsed[name].append(time.perf_counter() - before)
                    if name in actors and actors[name] != actor:
                        raise AssertionError("repeated actor changed")
                    actors[name] = actor
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(modes)
                for name in modes[offset:] + modes[:offset]:
                    before = time.perf_counter()
                    actor = actor_for(name)
                    trace_audit(data, actor, name)
                    pipelines[name].append(time.perf_counter() - before)
                    if actor != actors[name]:
                        raise AssertionError("verified actor changed")
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(modes)
                for name in modes[offset:] + modes[:offset]:
                    cold, wall = fresh_job(case, cap, name, temporary)
                    if cold["actor_sha256"] != hashlib.sha256(encoded(actors[name])).hexdigest():
                        raise AssertionError("cold actor changed")
                    jobs[name].append({"wall_seconds": wall, "worker": cold})
            case["uniform_policy"], _ = policy_audit(
                data, Q(case["uniform_eta"]), cap, "uniform_eager"
            )
            case["logistic_policy"], _ = policy_audit(data, Q(case["eta"]), cap, "logistic_eager")
            case["methods"] = {
                name: {
                    "actor": actors[name],
                    "audit": jobs[name][0]["worker"]["audit"],
                    "online_seconds_runs3": elapsed[name],
                    "online_seconds_median3": statistics.median(elapsed[name]),
                    "verified_pipeline_seconds_runs3": pipelines[name],
                    "verified_pipeline_seconds_median3": statistics.median(pipelines[name]),
                    "cold_runs3": jobs[name],
                    "cold_complete_job_seconds_median3": statistics.median(
                        j["wall_seconds"] for j in jobs[name]
                    ),
                }
                for name in modes
            }
            cases.append(case)
            print(
                case["name"],
                {
                    name: (
                        round(case["methods"][name]["online_seconds_median3"] * 1000, 3),
                        round(case["methods"][name]["cold_complete_job_seconds_median3"], 3),
                    )
                    for name in modes
                },
                flush=True,
            )
    return {
        "date": "2026-12-16",
        "base_research_commit": "0de3216",
        "source_cases_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "python": platform.python_version(),
        "numpy": np.__version__,
        "gmpy2": g.version(),
        "gmp": g.mp_version(),
        "mpfr": g.mpfr_version(),
        "platform": platform.platform(),
        "cpu_model": next(
            (
                line.split(":", 1)[1].strip()
                for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")
            ),
            "unknown",
        ),
        "cap": cap,
        "accuracy_contract": "expected external regret on oblivious full-information losses",
        "policy_scope": (
            "uniform and logistic are distinct policies with separate expected-regret audits; "
            "uniform public dyadic horizon rate; original logistic rates retained"
        ),
        "online_scope": "three rotated warm runs including counters and trace construction",
        "pipeline_scope": "three rotated warm actor plus independent trace-audit runs",
        "cold_scope": (
            "three rotated fresh processes per method/case; parent input staging, interpreter, "
            "imports, decode, actor, trace and policy/resource audits, serialization/hashes"
        ),
        "memory_scope": "current-executable /proc/self/status VmHWM after proof serialization",
        "randomness_scope": (
            "requested ideal bits and generated seeded PRNG words counted separately"
        ),
        "wire_scope": (
            "same action packet length; complete JSON proof bytes are separate from transport"
        ),
        "risk_scope": "shared draws have correlated actions; no adaptive or confidence equivalence",
        "timing_limitations": (
            "shared virtualized host; no CPU pinning or isolation; no concurrent local "
            "proof builds or audits during final timing run; no confidence intervals"
        ),
        "comparison_scope": (
            "specified local learners and their auditors, not general SOTA, librvg or "
            "randomness-recycling implementations"
        ),
        "implementation_sha256": {
            name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
            for name in (
                "benchmark_uniform.py",
                "uniform_learning.py",
                "verify_uniform.py",
                "lazy_learning.py",
                "shared_learning.py",
                "verify_lazy.py",
                "verify_shared.py",
            )
        },
        "cases": cases,
    }


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--worker":
        worker(Path(sys.argv[2]))
    else:
        target = Path(__file__).parent / "results" / "uniform_frontiers.json"
        target.write_text(json.dumps(run(), indent=2) + "\n")
