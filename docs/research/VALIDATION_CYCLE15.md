# Cycle 15: minimum ordinary precision and sparse rounding

16 December 2026. Research worktree `/workspace/OptimizationDynamics-frontier`,
branch `codex/resource-frontier`. Mathematical/implementation checkpoint
`b5327714b49deb9e50f5619fb9cf13aa18403721`, following `069ff9c`.
The broad research goal remains active; this checkpoint does not complete
M1–M7 or establish external priority.

## Mathematical outcome and formal scope

The [complete written proof](dyadic_pep.md) determines the minimum common
dyadic precision enclosing both existing analytic bounds within width 2^-k.
It is k or k+1, with explicit residue/parity and three zero-bit exceptions.
Ordinary approximate output therefore has Theta(log T+k) binary length,
despite the exact geometric upper's Theta(T)-bit expanded denominator.
This is a representation-specific result for the known analytic interval.
It does not determine the minimum precision for the unknown exact minimax
value, nor an unrestricted numerical/oracle lower bound.

`Complexity/Precision/DyadicBracket.lean` is independently importable and
uses the existing rational floor instance. Its generic containment, minimum
integer width, necessary accuracy precision, global minimum-grid criterion,
third-grid error and sparse denominator-clearing equivalence are Lean checked.
These are classical arithmetic ingredients, rather than new general rounding
theorems. The specialized all-horizon selection rule has the written proof;
the Python program is independently audited and is not extracted from Lean.

`OptimizationDynamicsTest/DyadicPEP.lean` proves the eleven-bit necessity at
T=32,k=10, retains a terminal zero-bit case, connects an ordinary rounded
upper endpoint to every executed T=32 public plan, and checks a billion-round
sparse bound without expanding its huge power. The old operational lower
and geometric upper source files are unchanged.

## Own-branch verification

Pinned Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` were used.

- `bash scripts/check_all.sh --lean-only` passes: 4,258 build jobs, 367 SPDX
  headers, 334 modules in All and 28 in the default closure; layering,
  environment linters and minimal imports pass.
- The audit checks 5,977 declarations in 335 modules against only `propext`,
  `Classical.choice` and `Quot.sound`.
- Citation/name checks retain 354 provenance records, 135 classified results,
  302 indexed headline names and 146 pinned statements. The new generic
  arithmetic helpers do not receive candidate-original convergence labels.
- `lake env leanchecker -v` independently replays
  `OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation`,
  `OptimizationDynamics.Complexity.Precision.DyadicBracket` and
  `OptimizationDynamicsTest.DyadicPEP` successfully.
- All 144 ordered-prox Python tests pass. Eleven new tests check exact
  rational references, every coarser grid on small cases, the terminal
  exceptions, huge sparse powers, the input-digit boundary, and forged
  containment, precision, encodings, code hashes, proof bytes and clocks.
- Ruff E/F/I/B/UP and format checks pass for all five new Python files.
  The new and prior geometric resource artifacts pass standard-library-only
  audits. Earlier timed source hashes remain unchanged.

Logs are `/tmp/optimization-cycle15-build.log`,
`/tmp/optimization-cycle15-lean.log`, `/tmp/optimization-cycle15-kernel.log`,
`/tmp/optimization-cycle15-python-tests-final.log` and
`/tmp/optimization-cycle15-resource-audit.log`.

## Saved mathematical and measured evidence

| Artifact in research/ordered_prox/results | Bytes | SHA-256 |
| --- | ---: | --- |
| dyadic_pep.json | 1,401,536 | `4bc5eebd959d5bd1cbd592230491d9852e7f986f83799ba8b68d61148c05d80d` |
| dyadic_pep_resources.json | 83,637 | `94ff1762c29f6517753b19f8941c533c0037f160ebf4782a337f79f2f54e8c53` |

The first contains 992 independently checked certificates, including 171
extra-bit cases, horizons through 10^1000 and requested accuracies through
4096 bits. The ordinary interface caps horizon inputs at 1023 decimal digits
to leave room for every retained analytic-capsule field's 1024-digit limit.
The old timed symbolic constructor is preserved.

The resource file contains 24 fresh-process jobs: four predeclared horizons,
two methods and three rotated repetitions. Both methods return byte-identical
ordinary certificates and use the same actor-independent sparse checker.
The comparison actor computes the full exact geometric rational before
rounding; the direct actor avoids that intermediate. No LP is being compared.

| Horizon, k=64 | Direct median seconds | Expand/round median seconds | Direct / expanded median VmHWM bytes |
| --- | ---: | ---: | ---: |
| 10,003 | 0.061042 | 0.053720 | 13,209,600 / 13,213,696 |
| 1,000,003 | 0.114572 | 0.052461 | 13,209,600 / 13,209,600 |
| 100,000,003 | 0.096746 | 0.215424 | 13,209,600 / 39,616,512 |
| 1,000,000,000 | 0.073432 | 1.929427 | 13,209,600 / 235,368,448 |

At T=10^9, the observed speed ratio is 26.274943 and sampled executable
VmHWM is 94.39 percent lower. Both proof payloads are 1,362 bytes. The exact
baseline materializes a 333,333,335-bit denominator; the ordinary returned
denominator is 2^64. Median construction times there are 0.000015605 versus
1.866061117 seconds. Direct rounding loses complete-job time at the two
smaller horizons. Raw per-run observations and phase clocks are retained.

Whole-process wall includes imports and output. Phase clocks start after
imports; their sum covers the worker body through proof serialization and
hashing. Memory is `/proc/self/status` VmHWM/VmRSS sampled after proof
serialization, not inherited pre-exec `ru_maxrss` or Python allocation alone.
The checker verifies source hashes, arithmetic, equal outputs, byte counts,
phase/median consistency and positive memory records. Clocks and RSS remain
observations. Three shared-host repetitions, with no OS cache flush or
confidence intervals, do not imply general hardware or energy guarantees.

Both methods reuse fixed theorem assets. Compilation, kernel replay and
dependency installation are excluded from these query times. The cycle 14
setup ledger is preserved separately; it is not a measured first-use cost
for this revised program. Other sparse arithmetic implementations could also
avoid expansion, so this is not a superiority claim over published numerical
libraries or state-of-the-art optimization systems.

The initial measurement was superseded after the new wrapper's input-boundary
check was added. Its file is retained locally at
`/tmp/optimization-cycle15-dyadic-resources-before-inputcap.json`; no rows are
pooled with the final artifact, which binds the revised timed sources.
`dyadic_pep.py`, `verify_dyadic_pep.py`, `benchmark_dyadic_pep.py` and the two
retained geometric constructor/checker files are now frozen to that ledger.

Reproduce the saved arithmetic audits without numerical dependencies:

```sh
python3 -S research/ordered_prox/verify_dyadic_pep.py research/ordered_prox/results/dyadic_pep.json
python3 -S research/ordered_prox/verify_dyadic_resources.py research/ordered_prox/results/dyadic_pep_resources.json
python3 -m unittest discover -s research/ordered_prox -p 'test_*.py' -v
```

## Literature and open work

Fresh arXiv, Hutter and Ulam primary-PDF requests returned proxy tunnel
HTTP 403. Connected Drive searches found no supplied PDF, and the saved
chat attachment inventory contained the research worktree only. A located
Hutter–Poland text extraction omits formulas; secondary Ulam source records
do not verify the primary editions. Those searches supply no verified
Hutter–Poland/Ulam theorem hypotheses or world-priority claim. Selected
Mathlib floor statements/proofs were read and added to the bibliography.
Separately, the primary EG Theorem 6.1, its proof, (6.1) and the following
seminorm/contraction argument were read in the already pinned PDF. The
[oracle note](spectral_price_oracles.md) reconstructs the weighted transport
bound and its elementary centered-error consequence, while identifying
the finite oracle missing from the compactness construction.

## Pinned parallel-branch compatibility

The parallel `codex/p0-p1-p2-formalization` was fetched read-only at
`8632900dd1188becf53f03adc8fefbcdd278400c`,
“Construct native finite irreducibility and powered mixing”. A separate
detached worktree `/tmp/optimization-cycle15-compat` starts at the mathematical
checkpoint `b5327714b49deb9e50f5619fb9cf13aa18403721` and holds an uncommitted
merge of that pinned peer. Its build-output cache is a separate copy of the
previous compatibility cache; package source pins remain fixed.

Only `docs/CITATIONS.md`, `docs/LITERATURE_NAMES.md` and
`docs/RESULTS_MATRIX.md` conflicted. They were regenerated after building the
combined export. All, taxonomy and reviewed literature names merged normally.
Across the whole research branch, the formal changed-path intersection with
the peer remains just `OptimizationDynamics/All.lean` and
`OptimizationDynamics/Meta/Taxonomy.lean`. This cycle introduces no new shared
mathematical-source edit; the new precision module and regression root have
no peer counterpart.

The checked combined index tree is
`5a5cda14882ab6f8057a79036911b7f2e73c6176`.
All 4,674 build jobs pass with warnings as errors. Full Lean gates pass:
690 SPDX headers, 559 modules in All, default closure 28, 9,626 audited
declarations in 566 modules using only the standard axioms, 1,017 provenance
records, 257 classified results, 825 indexed headline names and 852 pinned
statements. The same three kernel roots replay successfully. The prior 18-job
geometric resource ledger, all 992 new dyadic certificates and all 24 new
resource jobs also audit in this combined tree, with their source bindings
intact. Historical timings are not new merged-tree measurements.

Combined logs are `/tmp/optimization-cycle15-combined-build.log`,
`/tmp/optimization-cycle15-combined-lean.log`,
`/tmp/optimization-cycle15-combined-kernel.log`,
`/tmp/optimization-cycle15-combined-old-resource-audit.log`,
`/tmp/optimization-cycle15-combined-dyadic-audit.log` and
`/tmp/optimization-cycle15-combined-resource-audit.log`.
Main remains at `af0bc3856c05606cb076cdc7c18a76c3d499ef2d`. No peer-branch
write, push or publication occurred. The final bookkeeping commit adds only
research records; the checked mathematical and timed sources stay fixed.

The roadmap retains the unresolved primary-source audit, measure-level
minimax/limits, broader tensor/arithmetic reductions and application baselines.
The next mathematical work should broaden the policy or geometric model,
using the certificate pipeline as a fixed tool.
