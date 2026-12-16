# Cycle 17: certified frontiers for every receiver quota

16 December 2026. Worktree `/workspace/OptimizationDynamics-frontier`, branch
`codex/resource-frontier`, following checkpoint `cc29471`.
Balanced mathematical/implementation checkpoint:
`3c1595dc3e053d73e3e78ffcd99321518fb3d0e1`.
Initial snapshot `9a6e560` is retained for the planner failure and first ledger.
The broad research goal remains active. Mathematical validity, candidate
originality and measured implementation improvements are separate claims.

## Mathematical outcome

The [complete written proof](count_frontier.md) extends the planar shared-label
tensor-price investigation to every receiver-count threshold simultaneously.
It certifies an additive-epsilon interval for each optimum and a policy
returning exactly k original receiver indices. This includes the unsupported
one-receiver point that no multiplier exposes in F-43.

Count-preserving dyadic coordinate rounding changes every subset's anchored
mean width by at most the same paired-error bounding-box width delta<=2h.
Four sites near the corners of one rounding cell attain delta arbitrarily
near 2h. Weighted cell counts preserve the combinatorial quota. A classical
convex-polygon dynamic program computes the floored edge-cost frontier.
For p edge bits and m cells, gamma=m2^-p/2 bounds its half-perimeter error.
The simultaneous true-price certificate is

\[
 [\max(0,G_k-\delta),\ G_k+\gamma+\delta],\qquad
 2\delta+\gamma\le\epsilon.
\]

An independent checker proves lower bounds from initial-label and successor
dominance inequalities along the angular DAG. It checks actual convex hulls
separately for upper bounds. It does not trust the producer's optimality,
pruning, geometric bit masks or square roots. Integer square inequalities
bound every edge, with rational coordinate reconstruction.

The prototype handles interior anchors, collinear boundaries, repeated
locations and coalesced weighted cells. It explicitly caps n at 4096, m at
64, coordinate bits at 32 and edge bits at 128. F-44 records a subtle failure:
floored distances 3,10,14 violate the triangle inequality, and an enclosing
triangle can have lower rounded perimeter than an endpoint segment. The proof
uses at-least-k hulls and true mean-width monotonicity; it never assumes
monotonicity or exact-k equivalence for the floored price.

The written resource analysis counts O(m^3 n) certificate triples and
O(m^4 n) label relaxations before bit costs. The current witness-tuple copying
adds a possible factor m to implementation time. These are scoped constructive
bounds, not improvements over published minimum-perimeter k-cluster bounds.
The coordinate stability, geometric DP and Pareto dominance ingredients are
established. Priority of their certified tensor-price composition remains open.

## Formal and execution evidence

New subject modules:

- `Complexity/Certificates/Dominance.lean`: generic forward-simulation
  induction using `Relation.ReflTransGen`, its terminal lower-bound corollary,
  and count/anchor/cost dominance preserved by shell/edge updates.
- `Geometry/MeanWidth/CoordinateBudget.lean`: generic additive certificate
  composition and interval-width arithmetic.
- `OptimizationDynamicsTest/DominanceCertificates.lean`: representative
  induction, saturated-label and coordinate-budget regressions.

These generic lemmas are classical tools, without original-convergence
classification. The full convex-polygon geometry and Python programs are
not thereby entirely Lean formalized. No custom axiom, `sorry`, `native_decide`
or linter suppression was added. Field documentation and minimal-import
recommendations were applied before the successful full gate.

All eleven new Python tests pass. They cover both label representations against
exhaustive subsets in 56 random cases up to seven receivers; independent
80-bit rational norm bounds for 30 six-receiver instances and their returned
quota policies; unsupported counts; interior anchors and boundary degeneracy;
duplicate counts; the sharp coordinate-error family; nonmetric rounding;
the explicit cell limit; the greedy/balanced precision-cancellation regression; and forged states, roots, edges, multiplicities,
polygons, intervals, resource counts, source hashes, clocks and byte records.
The prior 15 selection tests and 144 ordered-prox tests also pass.

Own-branch full Lean gates pass: 4,265 build jobs, 373 SPDX headers, 339
modules in All, default closure 28, and 6,017 audited declarations in 340
modules using only `propext`, `Classical.choice` and `Quot.sound`. Environment
linters, layering and minimal imports pass. Citation/name/pin checks retain
354 provenance records, 135 classified results, 302 headline names and
146 pinned statements. Lean's `leanchecker` replays all three new roots.
Ruff E/F/I/B/UP and format checks pass on the new research directory and
its README example.

Own logs: `/tmp/optimization-cycle17-lean-passed.log`,
`/tmp/optimization-cycle17-kernel-final.log`,
`/tmp/optimization-cycle17-balanced-tests-final.log`,
`/tmp/optimization-cycle17-selection-tests.log`,
`/tmp/optimization-cycle17-legacy-tests.log` and
`/tmp/optimization-cycle17-balanced-resource-audit.log`.
The older 36-job reward-selection, 18-job geometric and 24-job dyadic ledgers
also audit with unchanged timed sources, in the corresponding
`previous-resource-audit` and `old-*-audit-final` logs for this cycle.

## Matched resource ledger

Saved artifact:
`research/spectral_frontier/results/frontier_resources.json.gz`,
6,133,390 bytes, SHA-256
`654ae162d3f0561bfe554f251556b56aa607be1ba92b90bee5b5804904f0a728`.
Its decompressed JSON is 177,251,443 bytes, SHA-256
`1d666b9d5e301bf41772190ec1276b751eea3ee026bcfb86351dafb3c3fe873c`.
Deterministic archive gzip occurred after timing. It preserves all certificate
and clock records and is not presented as a query-speed improvement.

All 36 jobs are independently admitted: six declared workloads, two label
representations and three rotated fresh-process repetitions. Instances,
grid, fractional precision and every quota interval match across methods.
Witness polygons need not be identical; each audits independently. All cases
request epsilon=1/16 and use b=0. Edge precisions are 7,8,8,8,8,9 respectively.
The weighted cases retain small nonzero coordinate errors and receiver
multiplicities. Quota count is n+1; the largest output uses 126 polygon
breakpoints for all 377 quotas.

| Case | n | m | Pareto seconds | All-label seconds | Pareto sampled HWM bytes | All-label sampled HWM bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| cloud-12-17 | 12 | 13 | 0.083508 | 0.114437 | 13729792 | 13729792 |
| cloud-20-17 | 20 | 21 | 0.119225 | 0.140342 | 14991360 | 15007744 |
| cloud-28-17 | 28 | 29 | 0.311013 | 0.285767 | 18481152 | 18608128 |
| weighted-16-29 | 185 | 17 | 0.121780 | 0.104754 | 14467072 | 14725120 |
| weighted-24-29 | 275 | 25 | 0.276042 | 0.363407 | 17956864 | 21889024 |
| weighted-32-29 | 376 | 33 | 0.777766 | 1.270424 | 26996736 | 42074112 |

| Case | Pareto labels | All-count labels | Pareto proof bytes | All-label proof bytes |
| --- | ---: | ---: | ---: | ---: |
| cloud-12-17 | 683 | 703 | 17295 | 17519 |
| cloud-20-17 | 4988 | 5125 | 92671 | 94207 |
| cloud-28-17 | 18499 | 18990 | 310507 | 316173 |
| weighted-16-29 | 2634 | 4306 | 62979 | 83730 |
| weighted-24-29 | 16659 | 40714 | 285260 | 589433 |
| weighted-32-29 | 57571 | 148206 | 946154 | 2193089 |

Times and sampled HWM are medians of all three runs; deterministic proof
payloads match within each method. The largest case is 1.633 times faster,
with 35.84 percent lower sampled memory and 56.86 percent fewer proof bytes.
Labels fall 61.15 percent, and successor relaxations fall from 278436 to
147570. Two final workloads are slower with pruning. Small-job timing ranks differ
from the initial source version, and are not robust speed evidence. No timed
rows were discarded within either version.

The clock covers fresh process/imports, instance generation, construction,
independent audit, proof serialization and complete worker output. Later
parent re-admission, archive compression, installation and Lean/kernel setup
are separate. Memory is current-executable `/proc/self/status` VmHWM/VmRSS
sampled after proof serialization, before final worker output; it is not a
claim about a separately observed whole-lifetime peak. Proof bytes include
inputs, weighted grid, all root/state label tables, polygon policies and audit.
Generating that compact policy is charged; evaluating every subsequent
user-requested quota is outside the measured job.

The five timed sources—grid.py, frontier.py, instances.py, verify_frontier.py
and benchmark.py—are frozen to this ledger. The source-bound admission checker
verifies final mathematics, proof/source hashes, bytes, clocks, medians and
matching contracts. Clocks/RSS remain observations. These three shared-host
repetitions, without confidence intervals or cache flushing, do not establish
general hardware significance. The baseline is our all-count-label DP, not
a port of the published geometric algorithms. Energy, physical network
communication and industrial application performance were not measured.

## Literature and continuing scope

The primary AMW author TeX was reread for the count model and prior work;
selected recursive and combining-subproblem sections at lines 419–608 were
additionally read. Remaining structural lemmas and original papers of Dobkin,
Drysdale and Guibas, and Aggarwal, Imai, Katoh and Suri have not been audited.
Their secondary bibliographic records are now pinned; uncertain edition/year
metadata are not promoted to verified facts. Martins' multicriteria paper is
unread; pinned secondary teaching/bibliographic material credits label
dominance and unsupported weighted sums as classical.

The [bibliography](BIBLIOGRAPHY.md), [source manifest](sources.json) and
[results registry](RESULTS.md) distinguish this scope. Ulam/Scholze primary
texts and external formal-archive replay remain open. This cycle establishes
neither a general arithmetic-to-optimization reduction nor a resource-optimal
algorithm across all five resource dimensions.

## Balanced precision correction and historical ledger

Final proof review found that the initial first-acceptable-grid planner can
leave an arbitrarily tiny edge budget. At epsilon=1/16 and K>=7, anchor zero and sites
(1/32-2^-K,0),(1,0), its b=0 error is delta=1/32-2^-K. With m=2, the edge
condition is 2^-p<=2^(1-K), requiring p>=K-1. Replaying the source at 9a6e560
returns 39 and 79 edge bits for K=40,80, and rejects K=140 at its cap.
The balanced rule requires 4delta<=epsilon and reserves at least half of
the width budget for edges. It accepts b=p=5 for all three inputs. Their
saved `results/planner_{40,80,140}.json` certificates audit independently.
The full written separation is F-45/D-07. Rational input/displacement
endpoint bits still scale with K; this is an internal edge-precision gain.

The balanced rule also justifies the logarithmic fractional-bit bound in
the theorem. In its Pareto variant, integer cost distinctness further bounds
retained labels per anchor bit by L=min(n+1,C+1), where C=2B2^p and B is the
rounded bounding rectangle's half perimeter. The proof gives O(m^3 L)
retained triples and O(m^4 L) relaxations, with separate, larger pending-table
and path-copy bounds. These written consequences are not new Lean geometry
theorems or claims about all optimizers.

The first ledger and its source version remain in commit 9a6e560. Its gzip
SHA-256 is `97b785c4b235ed54586302233be7f0983e0e41ca86207469b4981289b05262a6`.
Its certificates were valid and admitted; the planner's worst-case precision
bound needed correction. After changing the guard and benchmark base pin,
**all 36 jobs were remeasured**, without pooling versions. Every deterministic
case/audit proof hash on the six benchmark inputs is unchanged; all inputs
already had enough coordinate slack. Both versions retain their slower rows.
The final ledger, source hashes and table above refer to the balanced version.
Logs: `/tmp/optimization-cycle17-balanced-benchmark.log`,
`/tmp/optimization-cycle17-planner-separation.log`,
`/tmp/optimization-cycle17-planner-audit.log` and the final test/audit logs above.

## Pinned integration

The peer was fetched read-only once at
`1f72e347d777cbca14c69e1ceef9a4c907c0e921`,
“Prove bounded martingale and actual Markov central limits”.
The detached preview `/tmp/optimization-cycle17-compat` starts at the
mathematical checkpoint above. Its project build cache is a separate copy
of the preceding compatibility cache; pinned package source/cache links
are reused. No new subject module overlaps a peer path. Across the whole
research branch, formal changed-path overlap is still only All and the
historical taxonomy entry. The only merge conflicts were the three generated
citations/name/result indexes; they were regenerated from the combined export.

The checked combined index tree is
`343a92dddd3149de66b3d1925058e2b765c76b35`, starting at the balanced
mathematical checkpoint `3c1595dc3e053d73e3e78ffcd99321518fb3d0e1`.
All 4,714 build jobs and full Lean gates pass: 711 SPDX headers, 574 modules
in All, default closure 28, and 9,728 audited declarations in 581 modules
using only the three standard axioms. Linters, layering and minimal imports
pass. There are 1,028 provenance records, 265 classified results, 835 headline
names and 896 pinned statements. All three new roots replay with leanchecker.

The final 36 frontier jobs, three precision-planner certificates and eleven
new tests pass in the combined tree. The older 17 interval certificates,
36 selection jobs, 18 geometric jobs and 24 dyadic jobs also audit with
unchanged sources. The scripts' Ruff/format, strict mypy checks on 15 files
and 46 tests pass; those files are unchanged by the balanced-planner patch.
These are compatibility/admission checks, not merged-tree timing measurements.

Logs: `/tmp/optimization-cycle17-combined-balanced-build.log`,
`/tmp/optimization-cycle17-combined-regenerate.log`,
`/tmp/optimization-cycle17-combined-lean.log`,
`/tmp/optimization-cycle17-combined-kernel.log`,
`/tmp/optimization-cycle17-combined-balanced-frontier-audit.log`,
`/tmp/optimization-cycle17-combined-planner-audit.log`,
`/tmp/optimization-cycle17-combined-frontier-tests.log`,
`/tmp/optimization-cycle17-combined-python-qa.log` and the corresponding
`combined-selection`, `combined-previous-resource` and `combined-old-*` audit
logs. The merge remains a disposable, uncommitted preview. Main stays at
`af0bc3856c05606cb076cdc7c18a76c3d499ef2d`. No peer-branch write, push or
publication occurred.
