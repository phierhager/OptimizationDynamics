"""External arithmetic comparison, including complete fresh-process audit jobs.

Warm timing and complete-job timing have different contracts. Fresh workers
include interpreter/import/input costs, actor execution, independent trace and
policy/resource audits, and serialization. RSS includes native allocations.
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

MODES = (
    ("dyadic_eager", False, "dyadic"),
    ("gmp_exact_eager", False, "gmp_exact"),
    ("mpfr_eager", False, "mpfr"),
    ("mpfr_lazy", True, "mpfr"),
    ("mpfr_envelope_eager", False, "mpfr_envelope"),
)


def encoded(value: object) -> bytes:
    """Canonical JSON bytes for proof-size and cross-process identity checks."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def worker(specification: Path) -> None:
    """One complete independently audited job, with only required libraries loaded."""
    start = time.perf_counter()
    import numpy as np
    from lazy_learning import run_implicit
    from verify_hybrid import cutoff_bounds, geometry_bounds
    from verify_lazy import expected_regret_interval, verify
    from verify_learning import decode_losses

    imported = time.perf_counter()
    spec = json.loads(specification.read_text())
    data, cap = spec["input"], spec["cap"]
    losses = np.array(decode_losses(data), dtype=np.uint16)
    eta = Q(spec["eta"])
    lazy, arithmetic = spec["lazy"], spec["arithmetic"]
    decoded = time.perf_counter()
    shared = spec.get("shared", False)
    if shared:
        from shared_learning import run_shared

        actor = run_shared(losses, data["scale"], eta, cap, spec["seed"], arithmetic=arithmetic)
    else:
        actor = run_implicit(
            losses,
            data["scale"],
            eta,
            cap,
            spec["seed"],
            lazy=lazy,
            rounded=False,
            arithmetic=arithmetic,
        )
    acted = time.perf_counter()
    if shared:
        from verify_shared import verify as verify_one_time

        audit = verify_one_time(data, actor)
    else:
        audit = verify(data, actor)
    verified = time.perf_counter()
    expected = expected_regret_interval(data, eta, cap, include_geometry=True)
    cutoff = cap if lazy else 0
    budgets = (
        {"requested_total": cap, "generated_total": 64, "quantile_certificates": 1}
        if shared
        else {
            "support": cutoff_bounds(cap, cutoff, expected["max_active_support"]),
            "geometry": geometry_bounds(cap, cutoff, expected["round_geometry"]),
        }
    )
    policy_checked = time.perf_counter()
    core = {"input": data, "actor": actor, "audit": audit, "policy": expected, "budgets": budgets}
    payload = encoded(core)
    actor_hash = hashlib.sha256(encoded(actor)).hexdigest()
    policy_hash = hashlib.sha256(encoded(expected)).hexdigest()
    proof_hash = hashlib.sha256(payload).hexdigest()
    serialized = time.perf_counter()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    lifetime_rss = int(rss * 1024 if sys.platform.startswith("linux") else rss)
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
        "lifetime_rusage_peak_rss_bytes": lifetime_rss,
        "memory_source": "/proc/self/status after proof serialization",
        "audit": audit,
        "budgets": budgets,
        "phases_seconds": {
            "imports": imported - start,
            "input_decode": decoded - imported,
            "actor_with_first_backend_import": acted - decoded,
            "independent_trace_audit": verified - acted,
            "independent_policy_resource_audit": policy_checked - verified,
            "serialization_and_hashes": serialized - policy_checked,
        },
        "worker_seconds": serialized - start,
    }
    print(json.dumps(summary))


def fresh_job(
    case: dict, cap: int, lazy: bool, arithmetic: str, folder: str, *, shared: bool = False
) -> tuple[dict, float]:
    """Include input-file staging, a new interpreter, and the complete worker contract."""
    before = time.perf_counter()
    spec = {
        "input": case["input"],
        "eta": case["eta"],
        "cap": cap,
        "seed": case["action_seed"],
        "lazy": lazy,
        "arithmetic": arithmetic,
        "shared": shared,
    }
    spec_path = Path(folder) / "job.json"
    spec_path.write_text(json.dumps(spec))
    result = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--worker", str(spec_path)],
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(result.stdout), time.perf_counter() - before


def refresh_cold(path: Path) -> None:
    """Re-measure cold jobs without repeating the unchanged warm/pipeline runs."""
    artifact = json.loads(path.read_text())
    with tempfile.TemporaryDirectory(prefix="optimization-mpfr-cold-") as temporary:
        for case in artifact["cases"]:
            for name, lazy, arithmetic in MODES:
                cold, wall = fresh_job(case, artifact["cap"], lazy, arithmetic, temporary)
                row = case["methods"][name]
                if cold["actor_sha256"] != hashlib.sha256(encoded(row["actor"])).hexdigest():
                    raise AssertionError("cold refresh changed the actor")
                if cold["audit"] != row["audit"]:
                    raise AssertionError("cold refresh changed verification")
                row["cold"], row["cold_complete_job_seconds_one_run"] = cold, wall
            print(case["name"], "cold profiles refreshed", flush=True)
    artifact["memory_scope"] = (
        "current-executable VmHWM after proof serialization includes native allocations; "
        "lifetime rusage peak is retained separately and can inherit parent high-water marks"
    )
    artifact["cold_scope"] += "; includes parent input-file staging"
    artifact["cold_refresh_reason"] = (
        "correct inherited rusage high-water contamination; warm/pipeline runs unchanged"
    )
    path.write_text(json.dumps(artifact, indent=2) + "\n")


def run() -> dict:
    """Repeat all cycle-7 inputs without retuning, using five arithmetic/sampling modes."""
    import gmpy2 as g
    import numpy as np
    from lazy_learning import run_implicit
    from verify_lazy import verify
    from verify_learning import decode_losses

    source = Path(__file__).parent / "results" / "hybrid_frontiers.json"
    source_bytes = source.read_bytes()
    previous = json.loads(source_bytes)
    cap, cases = previous["cap"], []
    with tempfile.TemporaryDirectory(prefix="optimization-mpfr-") as temporary:
        for original in previous["cases"]:
            data = original["input"]
            losses = np.array(decode_losses(data), dtype=np.uint16)
            eta, seed = Q(original["eta"]), original["action_seed"]
            case = {k: original[k] for k in ("name", "input", "eta", "action_seed")}
            case["expected_policy_interval"] = original["expected_policy_interval"]
            case["methods"] = {}
            actors, elapsed = {}, {name: [] for name, *_ in MODES}
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(MODES)
                order = MODES[offset:] + MODES[:offset]
                for name, lazy, arithmetic in order:
                    before = time.perf_counter()
                    actor = run_implicit(
                        losses,
                        data["scale"],
                        eta,
                        cap,
                        seed,
                        lazy=lazy,
                        rounded=False,
                        arithmetic=arithmetic,
                    )
                    elapsed[name].append(time.perf_counter() - before)
                    if name in actors and actors[name] != actor:
                        raise AssertionError("repeated arithmetic actor is not deterministic")
                    actors[name] = actor
            pipelines = {name: [] for name, *_ in MODES}
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(MODES)
                order = MODES[offset:] + MODES[:offset]
                for name, lazy, arithmetic in order:
                    before = time.perf_counter()
                    actor = run_implicit(
                        losses,
                        data["scale"],
                        eta,
                        cap,
                        seed,
                        lazy=lazy,
                        rounded=False,
                        arithmetic=arithmetic,
                    )
                    verify(data, actor)
                    pipelines[name].append(time.perf_counter() - before)
                    if actor != actors[name]:
                        raise AssertionError("verified pipeline changed the actor")
            for name, lazy, arithmetic in MODES:
                cold, wall = fresh_job(case, cap, lazy, arithmetic, temporary)
                actor = actors[name]
                if cold["actor_sha256"] != hashlib.sha256(encoded(actor)).hexdigest():
                    raise AssertionError("cold and warm actors disagree")
                if (
                    cold["policy_sha256"]
                    != hashlib.sha256(encoded(case["expected_policy_interval"])).hexdigest()
                ):
                    raise AssertionError("independent policy audit changed")
                case["methods"][name] = {
                    "actor": actor,
                    "audit": cold["audit"],
                    "online_seconds_runs3": elapsed[name],
                    "online_seconds_median3": statistics.median(elapsed[name]),
                    "verified_pipeline_seconds_runs3": pipelines[name],
                    "verified_pipeline_seconds_median3": statistics.median(pipelines[name]),
                    "cold_complete_job_seconds_one_run": wall,
                    "cold": cold,
                    "mean_requested_bits_per_round": actor["requested_bits"] / data["horizon"],
                }
            eager = [actors[name]["action_packet_hex"] for name, lazy, _ in MODES if not lazy]
            if len(set(eager)) != 1:
                raise AssertionError("external arithmetic changed the canonical eager policy")
            cases.append(case)
            print(
                case["name"],
                {
                    name: (
                        round(row["online_seconds_median3"] * 1000, 3),
                        round(row["cold_complete_job_seconds_one_run"], 3),
                    )
                    for name, row in case["methods"].items()
                },
                flush=True,
            )
    cpu_info = Path("/proc/cpuinfo")
    cpu_lines = cpu_info.read_text().splitlines() if cpu_info.exists() else []
    return {
        "date": "2026-12-16",
        "base_research_commit": "8ef764b",
        "source_cases_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "python": platform.python_version(),
        "numpy": np.__version__,
        "gmpy2": g.version(),
        "gmp": g.mp_version(),
        "mpfr": g.mpfr_version(),
        "platform": platform.platform(),
        "cpu_model": next(
            (line.split(":", 1)[1].strip() for line in cpu_lines if line.startswith("model name")),
            "unknown",
        ),
        "cap": cap,
        "online_scope": "three rotated-order warm runs with certificates and instrumentation",
        "pipeline_scope": (
            "three rotated-order warm runs of actor plus independent trace verification; "
            "common policy/resource audit remains in the cold complete job"
        ),
        "cold_scope": (
            "one fresh process per mode/case; parent input staging, interpreter, imports, "
            "input, actor, "
            "independent trace/policy/resource audits, proof serialization and hashing"
        ),
        "memory_scope": (
            "current-executable VmHWM after proof serialization includes native allocations; "
            "lifetime rusage peak is retained separately and can inherit parent high-water marks"
        ),
        "precision_scope": (
            "MPFR precision counters are requested destination precision, "
            "not its unobserved internal guard precision"
        ),
        "wire_scope": (
            "action packets unchanged; canonical JSON proof bytes counted separately, "
            "no transport timing"
        ),
        "comparison_scope": (
            "external GMP/MPFR kernels in the same learner, "
            "not external published sampler algorithms"
        ),
        "cases": cases,
    }


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--worker":
        worker(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--refresh-cold":
        refresh_cold(Path(sys.argv[2]))
    else:
        target = Path(__file__).parent / "results" / "mpfr_frontiers.json"
        target.write_text(json.dumps(run(), indent=2) + "\n")
