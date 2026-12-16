# Optimization frontier research roadmap

Updated 16 December 2026, cycle 16. Goal remains active. Work is isolated on
`codex/resource-frontier` in `/workspace/OptimizationDynamics-frontier`, based
on `af0bc3856c05606cb076cdc7c18a76c3d499ef2d`. Candidate originality and
mathematical validity are tracked separately in [RESULTS](RESULTS.md).

## Milestones

| Milestone | Current evidence | Remaining gap |
| --- | --- | --- |
| M1 — Understand | Pinned ATG/EG source bytes; selected interfaces and proofs reconstructed, including EG copying, mean width and placement seminorms | Ulam/Scholze primary texts unavailable/unread; external formal archives not replayed; broader continuous-dimension and filtration reconstruction incomplete |
| M2 — Connect | Collinear ATG cumulative-entropy prox, robust precision budgets, and a finite deterministic oracle for planar shared-label prices | General tensor prices still need an evaluable oracle. No unrestricted tensor-to-optimization or absolute-shtuka reduction |
| M3 — Discover | Candidate precision separations, finite-randomness/adaptive lower bounds, parity limits, geometric Bellman recurrence, minimum dyadic output precision, and a sharp directional-rounding obstruction | External priority unresolved. Exact scalar minimax values and the broad five-resource frontier remain open. Classical ingredients are explicitly credited |
| M4 — Construct | Certified precision allocators/codecs, implicit learners, compact PEP certificates and adaptive graph-cut selection under a planar tensor price | Published same-objective geometric baselines, general expert paths and meaningful application error/reward models remain needed |
| M5 — Verify | Operational scalar lower/finite-law upper guarantees; generic dyadic precision; finite flow/cut weak duality, rational factor/rounding identities and certificate composition in Lean | Full planar polygon/graph/controller proofs, general geometric attainment, measure-level limits, spectral/PAVA and conditional histories are not fully formalized |
| M6 — Validate | New 36 matched selection jobs: largest case 2.33 times faster with 63.57 percent lower sampled RSS; all intervals independently audited. Earlier exact minimax, sampling and precision evidence retained | Proof payload grows 18.65 percent in that case, one small case uses slightly more memory, and small timing gaps have no confidence intervals. No SOTA, energy or industrial claim |
| M7 — Unify | Explicit scoped bounds connecting geometric resolution, capacity precision, graph size and accuracy; separate computation, bit, proof-size and native-memory ledgers | No resource-optimality theorem across all algorithms or all five resource dimensions; physical communication achievability is separate from spectral price |

## Current mathematical and computational findings

- **Planar spectral selection:** EG's shared-label price is half a hull
  perimeter. A rational 4N-gon gives a uniform relative approximation with
  reciprocal excess 1/(2N²). Anchored reward selection reduces to a compact
  O(nN) closure graph; feasible-flow certificates split geometric and
  capacity errors exactly. A collinear family attains n(2N-1)2^-p dual gap.
  The complete [written proof](mean_width_selection.md) distinguishes its
  candidate composition from classical geometry, closure and chain tools.
- **New measured tradeoff:** selected sets, bounds and refinement schedules
  match a zero-threshold-pruned membership baseline in all 36 jobs. At
  n=512 with two clusters, queries take 1.205405 versus 2.812850 seconds,
  sampled VmHWM is 58.5 versus 160.5 MB, and proof payload is 146844 versus
  123763 bytes. All adaptive calls, native imports, audit and output are
  charged; installation and Lean setup are separate.
- **Representation and PEP:** exact geometric bounds have a three-round
  recurrence. Compact symbolic certificates avoid expanded denominators;
  ordinary width-2^-k enclosures need k or k+1 fractional bits. Exact
  representation bounds do not lower-bound approximate output. Reused
  theory makes queries cheaper, while setup and peak-memory costs remain.
- **Precision and geometry:** exact small integer budgets, a scalarization
  gap, finite-direction certificate obstructions, the cumulative-entropy/PAVA
  bridge and spatial-energy FTRL are retained. The sharp l1-conditioning
  obstruction rules out unqualified dimension-independent acceleration.
- **Learning and randomness:** finite-law support and causal lower bounds,
  executed periodic policies, exact small minimax games, finite-expert
  comparison learning and Shannon information budgets remain documented.
  Observable information and private-seed entropy are distinct. Source
  reuse changes adaptive/confidence guarantees.

The [registry](RESULTS.md), [bibliography](BIBLIOGRAPHY.md) and
[source manifest](sources.json) preserve established results, candidate
claims, failed approaches and exact reading scope. Counterexamples include
unsupported cardinalities, unanchored non-submodularity, native integer
range limits, failed finite-horizon formulas and losses in measured baselines.

## Next falsifiable investigations

| Priority | Investigation | Success or rejection criterion |
| --- | --- | --- |
| 1 | Audit priority and primary sources | Locate matching statements in weighted-perimeter selection, graph-representable potentials, adaptive FPL, limited randomness and precision allocation. Retrieve Ulam/Scholze editions and distinguish them. Metadata and code searches do not settle novelty |
| 2 | Strengthen discrete spectral selection | Compare appropriate same-objective geometric/SFM algorithms; assess input-aware geometric certificates and capacity rounding. Preserve the fixed-cardinality counterexample. Require a stronger guarantee or measured tradeoff before expanding the implementation |
| 3 | Broaden the spectral/arithmetic bridge | Find a further tractable tensor class with a finite value/subgradient oracle. Charge representation, approximation and oracle costs. Prove local-map/branch/denominator/modulus hypotheses before transporting an arithmetic exclusion |
| 4 | Improve optimization and learning theory | Richer scalar policies/laws, expert n-dependence, conditional histories, stochastic confidence and precision-aware algorithms. Existing certificate formats serve as fixed tools; further serialization changes alone do not close these mathematical gaps |
| 5 | Test practical resource frontiers | Independent workloads, published sampler/numerical baselines, rate/support/confidence sweeps and application data. Include setup, precision, verification and memory; retain worse cases. Improve structured nonorthogonal precision certificates only with evidence |

## Ownership and integration

Precision, finite certificates, mean-width geometry and online learning have
separate subject modules. Research executables live in `research/precision`,
`research/ordered_prox` and `research/spectral_selection`. Independently
importable modules and previous public interfaces are preserved.

This cycle adds `Complexity/Certificates/FiniteCut`,
`Complexity/Precision/DirectionalRounding`, `Geometry/MeanWidth/ApproximationBudget`
and one regression root. Their paths have no counterpart in the read-only
peer pin `99d48f761b1cd415dcced3ac0fb8785a9b6e68b7` on
`codex/p0-p1-p2-formalization`. The whole research branch's historical formal
path overlap is limited to generated All and one earlier taxonomy entry.
Compatibility is checked in disposable detached worktrees; generated
citation/name/result indexes are rebuilt from the combined export.
The cycle 16 preview passed full Lean gates, kernel replay and new/historical
certificate audits at that peer pin; its exact index tree is recorded in validation.
No peer-branch write, push or publication is part of these local checkpoints.

## Evidence index

[Cycle 16](VALIDATION_CYCLE16.md) records the planar selection proof, sharp
rounding family, matched cost ledger and pinned compatibility. The
[oracle note](spectral_price_oracles.md) distinguishes the shared-label
oracle from the general compactness-based price construction.

Earlier detailed evidence remains in [cycle 15](VALIDATION_CYCLE15.md)
(ordinary precision), [14](VALIDATION_CYCLE14.md) (geometric recurrence and
setup costs), [13](VALIDATION_CYCLE13.md) (operational periodic lower and
information), [12](VALIDATION_CYCLE12.md) (parity proof and interval PEP),
[11](VALIDATION_CYCLE11.md) (tracking and exact finite games),
[10](VALIDATION_CYCLE10.md) (uniform alternative),
[9](VALIDATION_CYCLE9.md) (reuse/confidence),
[8](VALIDATION_CYCLE8.md), [7](VALIDATION_CYCLE7.md),
[6](VALIDATION_CYCLE6.md), [5](VALIDATION_CYCLE5.md),
[4](VALIDATION_CYCLE4.md), [3](VALIDATION_CYCLE3.md),
[2](VALIDATION_CYCLE2.md) and [1](VALIDATION.md).
