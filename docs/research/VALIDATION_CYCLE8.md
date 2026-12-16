# Cycle 8 validation — 16 December 2026

This continues `8ef764b` on the isolated `codex/resource-frontier` branch.
Lean/mathlib pins are unchanged. GMP/MPFR are optional research dependencies;
the standalone saved-certificate check remains standard-library-only.

## Completed checks

- All 63 ordered-prox/codec/learning tests pass with gmpy2 2.2.1 installed.
  New checks preserve canonical coordinates, test directed intervals against
  independent rational references, restore numerical contexts, reject a
  corrupted external `exp`, verify minimum envelope degree and reject a
  larger degree that still gives a valid enclosure. Complete small-word and
  trajectory replays cover all numerical backends. Exact uint64 loss-state
  conversion and forged proof-byte/memory-source records have regressions.
- `verify_mpfr.py` independently accepted all 80 saved traces/8,960 decisions,
  common policy intervals, geometry/resource budgets, action packets, minimum
  degree claims, timing medians, complete proof bytes/hashes and cross-process
  identities. It imports no numerical actor or external arithmetic library.
- Warm execution and verified pipelines each have three rotated-order timing
  runs. Eighty complete cold jobs include native libraries, interpreter/input
  costs, independent trace/policy/resource audits, serialization and hashing.
  After identifying inherited `ru_maxrss` contamination, all eighty cold
  jobs were rerun with current-executable `VmHWM`. Warm/pipeline data were
  unchanged. Instrumented times and memory remain observations, not proofs.
- Existing cycle-6 and cycle-7 standalone audits also pass with the extended
  checker. Their performance measurements are not relabeled as fresh runs.
- Ruff formatting and `E,F,I,B,UP` checks pass. The research CI audits saved
  certificates before installing dependencies, then installs the optional
  MPFR requirements and runs the full research tests.
- `bash scripts/check_all.sh --lean-only` passes 4,238 build jobs, warnings
  as errors, environment/provenance linters, minimal imports, coverage,
  bibliography/citations and 146 statement pins. The audit checks 5,211
  declarations in 322 modules using only standard axioms. `All` covers 321
  modules; the default import closure stays at 28. Existing 349 provenance
  records, 130 classified results and 301 headline entries remain consistent.
- Independent kernel replay with `leanchecker` passes for
  `OptimizationDynamics.Dynamics.OnlineLearning.CDFTransfer`. Four concrete
  Lean examples cover a sharp three-action bound and the actual one-round
  finite-law regret transfer/equality.

## Mathematical and experimental boundary

The new formal theorems are classical discrepancy/variation tools, with
actual recursive finite-law loss/regret semantics. They assume the stated
CDF discrepancies; they do not prove the full spectral regret upper bound,
the numerical Taylor code, or the complete Python programs.

The MPFR experiment is a numerical-kernel comparison under fresh per-round
sampling. Its verified-pipeline gains are not unrestricted optimization
claims. Minimum degree is optimal only for a stated sufficient envelope,
and its extra optimality checks are charged. External samplers, one-time
perturbations, adaptive adversaries, confidence intervals, industrial data
and energy remain open. The next baseline obligation is explicitly recorded
in the research note and roadmap.

Primary gmpy2 `floor` documentation and Mathlib's exact summation-by-parts
statement/proof were read; classical ingredients are credited. No external
MPFR proof archive was replayed. Primary shtuka/Scholze access and a complete
novelty audit remain unresolved without preventing this independent work.

## Compatibility

Peer head `91332abe7bb2efcb6c18d66f7de320d62372c079` was fetched read-only.
No CDF-transfer declaration/module overlaps it. Established peer entropy,
FTRL and Carathéodory modules remain untouched. Only generated
`OptimizationDynamics/All.lean` overlaps changed paths across the branches.
The saved commit receives a merge-tree compatibility check. No joint
semantic build, push, merge or publication is claimed. The goal stays active.
