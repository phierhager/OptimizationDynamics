# Cycle 16: a finite tensor-price oracle and discrete selection

16 December 2026. Research worktree `/workspace/OptimizationDynamics-frontier`,
branch `codex/resource-frontier`, following checkpoint `3d261bb`.
The mathematical/implementation checkpoint is
`16f81fef110ed9056b0dde833b7c0c22684cbd9d`.
The broad research goal remains active. Candidate originality, mathematical
proof scope and measured implementation evidence remain separate.

## Mathematical outcome

The [complete written argument](mean_width_selection.md) constructs a finite,
rational oracle for EG's planar shared-binary-label price. A rational 4N-gon
gives c_N W<=w_N<=W with c_N=2N²/(2N²+1), simultaneously for every input
subset. This avoids invoking the general compactness-based tensor-price
oracle. Its geometric ingredients are established results and direct
consequences, rather than a new mean-width identity.

For one mandatory anchor, nonnegative rewards and multiplier, a classical
closure graph optimizes the directional price minus rewards. Nested chains
reduce its incidence representation from O(Nn²) to O(Nn) arcs. Both compared
implementations remove zero rounded-cost thresholds before solving.
A sparse feasible flow bounds every discrete selection. Its rational
objective interval splits into an exact dual/rounding gap and a geometric
gap λw_N(S)/(2N²). Width at most epsilon certifies an epsilon-optimal set
for the true Euclidean price, including its globally optimal objective value.

A collinear family attains dual gap n(2N-1)2^-p even when the directional
price is exact. For N>=2 its fixed-precision selected set has true error
n(2N-2)2^-p. This matches the cut-arc rounding budget in order within this
floored-capacity scheme. Input/common-denominator bit heights are charged.
The separate circle lower bound concerns uniform positive directional
approximations, not all input-dependent selection algorithms.

Three limitations have explicit counterexamples: unanchored W is not
submodular, an int64 input array does not provide a 64-bit native SciPy flow,
and price multipliers cannot recover every fixed-cardinality optimum.
The latter has rational sites and exact singleton/joint prices 1 and 8/5.

## Formal and execution scope

New independently importable modules:

- `Complexity/Certificates/FiniteCut.lean`: rational divergence, potential
  identity, conservation and finite flow/cut weak duality. Flow maximality
  and a machine-word bound are not premises of certificate validity.
- `Complexity/Precision/DirectionalRounding.lean`: the exact coefficient
  identity floor((D-1)a_j)=D a_j-1 and finite-partition rounding sum.
- `Geometry/MeanWidth/ApproximationBudget.lean`: rational factor arithmetic,
  reciprocal error, generic selection-certificate composition and the
  unsupported-cardinality scalar inequality.
- `OptimizationDynamicsTest/MeanWidthSelection.lean`: a conserved three-node
  path, factor/rounding bases and the scalarization obstruction.

The polygon/zonotope identity, full graph encoding, resource bound and
adaptive controller have complete written arguments. They and the Python
programs are not thereby entirely Lean formalized. The new generic lemmas
are classical tools; no original-convergence label is attached to them.

The standard-library checker imports no producer or optimizer. It checks
unit-circle equations, global angular order, central symmetry and each
facet's inradius, then reconstructs projection groups and checks sparse flow
capacities/conservation, the selected set, interval and resource counts.
It does not trust native max-flow maximality. Larger capacities use an exact
integer Edmonds–Karp fallback. Limits are N<=256, p<=128 and 4096 sites.

All 15 new Python tests pass. They include an independent convex hull and
directed square-root reference, every subset of two seven-point examples,
chain/membership equivalence, shared zero-threshold pruning, four sharp
rounding witnesses, native range fallback, and forged geometry, flow,
objective, precision, resource, source-hash and clock records. The 144 prior
ordered-prox tests also pass, and historical source-bound ledgers still audit.

Own-branch full Lean gates pass: 4,262 build jobs, 369 SPDX headers, 337
modules in All, default closure 28, 5,991 audited declarations in 338 modules
using only `propext`, `Classical.choice` and `Quot.sound`. Linters, layering
and minimal imports pass. Citation/name checks retain 354 provenance records,
135 classified results, 302 headline names and 146 pinned statements.
Kernel replay independently checks all three new library roots and the new
regression root. Ruff E/F/I/B/UP and format checks pass on the new research
directory. Minimal-import suggestions from the first QA attempt were applied
before the successful full check; no linter suppression was added.

Own logs: `/tmp/optimization-cycle16-build-final.log`,
`/tmp/optimization-cycle16-lean-final.log`, `/tmp/optimization-cycle16-kernel.log`,
`/tmp/optimization-cycle16-selection-tests-final.log`,
`/tmp/optimization-cycle16-legacy-tests.log` and the two
`/tmp/optimization-cycle16-legacy-*-audit.log` files.

## Matched resource evidence

| Artifact in research/spectral_selection/results | Bytes | SHA-256 |
| --- | ---: | --- |
| selection.json | 1,581,504 | `7350e3d7671ac19a66f6407f9ac8e64b8333dd13cd30c37ed95f5e2f77544aba` |
| selection_resources.json | 15,452,042 | `5244e6a7204ab5c0ba888dc0d665de10d1a6e432f9bf37fb6e67004464e0fa13` |

The first contains 13 requested-epsilon certificates and four deliberately
coarse rounding-loss witnesses. Every global objective interval audits;
the witnesses are not presented as meeting a requested epsilon contract.
The second records all 36 jobs: six specified instances, two representations,
and three rotated fresh-process repetitions. Inputs, selected sets, objective
bounds and refinement schedules match between methods. Native range checks
pass; final fractional precision is 16 bits and maximum integer capacities
need 18 or 19 bits in these cases. There are five or six adaptive attempts.

| Sites | Family | Chain median seconds | Membership median seconds | Chain / membership median VmHWM bytes |
| ---: | --- | ---: | ---: | ---: |
| 48 | One cluster | 0.577210 | 0.624079 | 51,306,496 / 51,159,040 |
| 48 | Two clusters | 0.627225 | 0.649728 | 51,916,800 / 52,912,128 |
| 192 | One cluster | 0.732993 | 0.771555 | 51,580,928 / 57,974,784 |
| 192 | Two clusters | 0.731109 | 1.167195 | 54,108,160 / 76,660,736 |
| 512 | One cluster | 0.812127 | 1.271391 | 53,886,976 / 80,527,360 |
| 512 | Two clusters | 1.205405 | 2.812850 | 58,462,208 / 160,477,184 |

The largest observed query speed ratio is 2.333531. That case has the same
4,337 vertices, with 16,309 versus 504,429 final positive-capacity arcs,
a factor of 30.93 in arc count. Sampled executable VmHWM falls 63.57 percent.
The complete proof payload grows from 123,763 to 146,844 bytes, 18.65 percent.
Every compact proof is larger; the first small case also has slightly higher
sampled memory. The result is a compute/memory/certificate-size tradeoff.

Whole worker-query wall includes instance generation, every adaptive graph
query, native imports, independent audit, serialization and output. In the
largest case, median construction/native-import phase is 0.877984 versus
2.444707 seconds; audit is 0.184400 versus 0.205951 seconds. The collector's
additional archive-admission audit is separate. Installation, Lean compilation
and kernel replay are excluded from these query times and were not measured
as a new first-use ledger. Both methods reuse the same supporting theory.

Memory is `/proc/self/status` VmHWM/VmRSS sampled after proof serialization,
not inherited pre-exec `ru_maxrss` or Python allocation alone. The admission
checker verifies final mathematics, source/proof hashes, byte counts,
durations, medians, matching contracts and refinement-step consistency.
Clocks, RSS and intermediate instrumentation remain observations. Three runs
on a shared host, without cache flushing or confidence intervals, do not
establish general hardware significance. No energy or network measurement
was made. Proof payloads include inputs, polygon, flow and audit.

The five timed sources—geometry.py, instances.py, selection.py, verify.py and
benchmark.py—are frozen to this ledger. The common zero-threshold pruning
was completed before timing, with all 17 earlier mathematical outputs
retaining their selected sets, intervals and final N,p. There was one
controlled measured run; no rows were discarded or pooled with another
implementation version. Logs are `/tmp/optimization-cycle16-benchmark.log`
and `/tmp/optimization-cycle16-resource-audit.log`.

## Primary literature and scope of relevance

The pinned EG proof reading now includes Lemma 5.1, Proposition 5.2,
Theorem 5.3 and Lemma 5.4 with their proofs, printed pp. 23–27.
The primary Atanassov–Morin–Wuhrer author TeX was retrieved at
`be6a18d50cb717e3a21d472c69d45f1d765acf9f`. Its abstract, introduction,
fixed-cardinality model, preliminary definitions, result statements and
conclusion were read. Full algorithm proofs and the publication edition
were not audited. This exact-cardinality work is not a baseline surpassed
by the present reward algorithm.

SciPy source sections at the installed runtime's Git revision document the
int32 cast and ITYPE definition. Picard's closure reference was located in
secondary metadata; its primary text remains unread. Closure, threshold
chains, convex geometry and finite weak duality are credited as established.
External priority of the composite result and appropriate same-objective
geometric baselines remain open. No general tensor oracle, absolute-shtuka
transport, attainable physical-communication cost or industrial improvement
is claimed. Ulam/Scholze access gaps persist without blocking this independent
structured-class work.

## Pinned parallel-branch compatibility

The peer `codex/p0-p1-p2-formalization` was fetched read-only at
`99d48f761b1cd415dcced3ac0fb8785a9b6e68b7`,
“Construct irreducible-chain confidence from native row variances”.
The detached `/tmp/optimization-cycle16-compat` starts at the mathematical
checkpoint above and holds an uncommitted merge of that peer pin. Its build
cache is a separate copy of the previous compatibility cache, with package
source pins retained. The project's `.lake/build` directory is a separate
copy; pinned package source/cache links are reused.

Only the three generated files `docs/CITATIONS.md`, `docs/LITERATURE_NAMES.md`
and `docs/RESULTS_MATRIX.md` conflicted. They were regenerated after building
the combined export. All, taxonomy and reviewed literature names merged
normally. The new three library paths and regression root have no peer
counterpart. Across the whole research branch, formal changed-path overlap
is still only `OptimizationDynamics/All.lean` and
`OptimizationDynamics/Meta/Taxonomy.lean`.

The checked combined index tree is
`740a09d7e6cb46faab58138137f75bee7d4c7fb2`.
All 4,687 build jobs and full Lean gates pass: 703 SPDX headers,
568 modules in All, default
closure 28, 9,688 audited declarations in 575 modules using only the standard
axioms, 1,025 provenance records, 263 classified results, 833 headline names
and 889 pinned statements. All four new roots replay successfully. The new
17 interval certificates and 36 matched resource jobs audit in the combined
tree; the historical 18-job geometric and 24-job dyadic ledgers also retain
their source bindings and pass. These are compatibility checks, not new
merged-tree timing measurements.

Logs: `/tmp/optimization-cycle16-combined-build.log`,
`/tmp/optimization-cycle16-combined-lean.log`,
`/tmp/optimization-cycle16-combined-kernel.log`,
`/tmp/optimization-cycle16-combined-selection-audit.log`,
`/tmp/optimization-cycle16-combined-resource-audit.log`,
`/tmp/optimization-cycle16-combined-old-geometric-audit.log` and
`/tmp/optimization-cycle16-combined-old-dyadic-audit.log`.
Main remains at `af0bc3856c05606cb076cdc7c18a76c3d499ef2d`.
No peer-branch write, push or publication occurred. The final bookkeeping
commit changes research records only; mathematical and timed sources stay fixed.
