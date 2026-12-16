# Optimization frontier research roadmap

Updated 16 December 2026. Working branch: `codex/resource-frontier`, based on
`af0bc3856c05606cb076cdc7c18a76c3d499ef2d`. Cycles 1–10 are checkpoints of
an ongoing goal, not completion of M1–M7.

## Current evidence

- **M1, partial:** read the pinned OpenAI tensor papers' main interfaces and
  selected proofs/appendices. Record hypotheses and formalization scope in
  [tensor geometry](tensor_geometry.md) and [the source manifest](sources.json).
  The Ulam primary PDF and Scholze's text remain unread; secondary discussion
  does not substitute for either. No replay of the external Lean archives.
  Connected Drive searches found no supplied PDFs; web/PDF access is still
  unresolved. These access gaps do not block the independent algorithm work.
- **M2, partial:** a fixed linear optimization dynamics induces a geometric
  box-error precision problem. Its directional constraints give exact integer
  Lagrange certificates. The tensor-to-optimization reduction is still open.
- **M2, concrete spectral bridge:** ATG Appendix B in collinear rank one is
  a cumulative paired-entropy conjugate with a classical linear-work isotonic
  prox. The bridge has a written proof and independent numerical checks;
  its complete Lean formalization remains open. See [ordered prox](ordered_prox.md).
- **M3, scoped:** derive an exact family in which scalarizing an orthogonal
  transient doubles the required bit count. The proof is complete; novelty
  relative to the literature is unestablished. It is not a lower bound against
  all optimization algorithms.
- **M3, additional obstruction:** linear directional certificates have an
  integer gap even on two orthogonal channels; a squared-error certificate
  closes it. This specific separation is proved in Lean; priority is pending.
- **M4–M6, scoped:** implement an offline allocator, Lean proofs, independent
  rational verification, and ten small exact frontiers, including three
  quadratic-dynamics budget models. All ten budgets match certificate bounds.
- **Cycle 2:** eight ordered spectral-prox instances have exact structural,
  repair, and bit-envelope certificates; the analytic precision composition
  is Lean checked. A sharp `l1` conditioning obstruction and a spatial-energy
  FTRL consequence have written proofs, with priority and formalization pending.
- **Cycle 3:** a square-root-odds codec produces exact rational probabilities
  with a Lean-checked scalar error bound and conditional weighted composition.
  Sixteen certificates cover uniform/mixed packets on the same eight inputs.
  Complete dense-case packets save 14.49%; a classical water-filling planner
  reduces decoding work relative to per-bit greedy. The uniform decoder remains
  faster. See [finite output and resource accounting](rational_codec.md).
- **M7, open:** no unified compute/communication/precision/memory/energy frontier
  and no hardware speed or energy improvement has been established.
- **Cycle 4:** test a finite-randomness scalar FPL policy on 15 held-out online
  workloads against trained Hedge, coarse Hedge, hierarchical Hedge, and FTL.
  A written policy-transfer proof and exact instance replay support the finite
  guarantee. The table is within 0.8% of the fixed-law discrepancy lower bound.
  Warm speed gains can vanish with setup/training; communication is identical.
  See [ordered learning](ordered_learning.md). Full Lean proofs remain pending.
- **Cycle 4 lower bound:** derive `T/[4(M+2)]` worst-case expected regret for
  any constant-rate scalar-FPL law on at most `M` atoms. A tail/central-atom
  adversary matches the finite-law upper bound's `T/M` dependence up to constants.
  The proof is complete on paper, with exact adversarial checks; external
  priority remains open; cycle 5 supplies the Lean proof. See [the lower bound](finite_perturbation_lower_bound.md).
- **Cycle 5:** formalize the complete finite weighted two-action lower bound
  and `M≥1/(4ε)-2` in Lean, with a simpler fixed-length warm-up. The external
  literature audit identifies established FTL and variable-length sampling
  ingredients; it does not settle novelty. See [formal scope](formal_finite_perturbation.md).
- **Cycle 6:** evaluate the high-support law implicitly and certify early
  stopping on pure random-bit prefixes. A written support-dependent expected
  depth bound separates expected bits, worst-case cap and numerical work.
  Eleven inputs and 33 independent trace audits show fewer requested bits,
  sparse-case runtime gains and dense quadratic slowdowns. Both eager and
  lazy methods avoid the literal table. Query-input rounding is enclosed
  rigorously; its runtime benefit is inconsistent. See [lazy sampling](lazy_sampling.md).
- **Cycle 7:** bound exact Taylor/squaring denominator growth and replace it
  with certified directed dyadic arithmetic. A boundary-cover argument gives
  a sharper expected-bit bound from rational hull-crossing spans, including
  dense but inexpensive policies. Sixteen cases and 64 audited traces show
  a 1.97–4.31× eager speed gain with unchanged canonical actions; memory rises.
  A fixed four-level cutoff fails to improve runtime consistently. A concrete
  true-log rounding counterexample motivates stricter canonical verification.
  See [arithmetic and geometry](dyadic_sampling.md). Full Lean proofs and
  external priority/SOTA comparisons remain pending.
- **Cycle 8:** compare GMP/MPFR kernels on 80 independently audited traces,
  including execution-plus-verification and complete process costs. Lazy
  MPFR wins 13/16 verified pipelines against eager MPFR under a fresh-draw
  contract; minimum envelope degree gives no consistent pipeline speed gain.
  Correct inherited-RSS contamination and explicitly account for native
  memory. Lean now checks the classical finite CDF/variation transfer and
  actual two-action regret transfer. See [external arithmetic](external_arithmetic.md).
- **Cycle 9:** Lean checks one-time perturbation/path expectation and the
  two-action logistic upper bound. Combined with the finite-law obstruction,
  these give a scoped total-randomness frontier. A stronger shared-draw
  baseline removes repeated sampling on oblivious inputs, with 48 traces
  and 144 complete-process measurements. A bounded causal probe attack and
  exact risk calculation show why this does not preserve adaptive or
  high-probability guarantees. See [shared randomness](shared_randomness.md).
- **Cycle 9 discovery follow-up:** a two-round conditional-CDF argument gives
  an arbitrary-law reuse obstruction and a sharp local PEP certificate.
  Combined with finite-support and statistical bounds, it gives a candidate
  matching frontier `sqrt(T)+T/M+(T-m)` for announced scalar-reuse blocks.
  Five exact continuous-noise cases check global comparators and finite
  comparison capacity. These new causal/composition results have written
  proofs; Lean formalization and external priority remain open. See
  [refresh bounds](perturbation_refresh.md).

- **Cycle 10:** Lean checks the actual finite-law causal two-round lower bound
  and a four-atom witness sharp over all eight causal endpoint strategies.
  The full arbitrary-law/history refresh theorem remains a paper proof.
  A separate exact uniform-midpoint policy has a general-grid spatial-energy
  proof, integer CDF counts, cell and binary prefix sampling, and independent
  exact expected-regret/resource audits. Classical CRPS/Gini dispersion and
  interval sampling are credited. See [uniform policy](uniform_sampling.md)
  and [cycle 10 validation](VALIDATION_CYCLE10.md).

## Next falsifiable investigations

| Priority | Investigation | Success or rejection criterion |
| --- | --- | --- |
| 1 | Audit prior art on geometry-aware precision allocation, interval uncertainty, and inexact optimization | Identify which statements are genuinely new; reclassify known ones and cite exact locators |
| 2 | Expand application validation and the resource sweep | Test further independent seeds, horizons, real data and bit budgets; account for setup/training amortization. Retain the negative decision-channel and cold-cost results |
| 3 | Compose the checked causal pair lemma and audit the matching frontier | Use existing finite-history APIs for the global comparator and refresh bound. Preserve the finite/general-law distinction and audit adaptive-FPL/low-switching prior art. The general-grid logistic upper bound remains open; the uniform alternative now has a complete written spatial-energy proof |
| 4 | Quantify randomness refresh for specified confidence and feedback guarantees | Account for the classical full-feedback entropy lower bound as well as the few-probe attack. Compare block reuse, restarts and fresh draws under explicit observation/work restrictions. After integration, reuse the peer's `integral_infinitePi_finPrefix_step/block` for the causal fresh-noise upper argument, without introducing another sampling object. Audit primary limited-randomness literature before novelty claims |
| 5 | Compare published samplers and broaden the accuracy–resource sweep | The exact uniform/count baseline is implemented with separate expected-regret audits. Test additional rates, capacities, seeds and application inputs against established learners and published Han–Hoshi, `librvg` and randomness-recycling samplers. Also test exact implicit logistic counts; charge numerical, verification and setup work |
| 6 | Scale general precision allocation with structured or SDP certificates | Report certified gaps and discovery/verification overhead; retain the proven linear-certificate counterexample |
| 7 | Complete the Ulam/ACU/Scholze primary-source reconstruction | Pin bytes and declarations, separate existence from axiomatic consequences, and specify any transport into the library |
| 8 | Reduce a concrete optimization task to a placed tensor transformation | Prove local-map, branching, approximation, denominator, and modulus hypotheses; abandon the lower-bound transfer if they fail |
| 9 | Extend beyond the rank-one collinear prox | Compare general scored exterior/filtered-rank methods against established matroid algorithms; require a new guarantee or reproducible advantage |

## File ownership and compatibility

The parallel `codex/p0-p1-p2-formalization` branch was inspected read-only at
`e8e2223` and rechecked at `abd2dc11636559488ecc781fd1d6e530a89cb8e9`.
Cycle 2 rechecked `a2458610c3ed6d7f64ee891d869d8ddd4f873a98`.
Cycle 3 rechecked `6bf23f2eec93709c2a2819d1e09fcb9e0f842933`.
Cycle 4 fetched that same peer head and searched it for overlapping precision
work. Its mathematical files remain untouched.
Cycle 5 rechecked peer head `5a39225424281a8e1bbfc128fa26a03b661b1469` and found
no overlapping scalar/finite-perturbation module.
Cycle 6 fetched peer head `145d132b2d67a938b7859dc01fb850517093d361` read-only;
its new Peano/ODE work does not overlap this sampling experiment.
Cycle 7 fetched peer head `6439171a1fd3310b3ce8a80992b71f844e6591d0` read-only;
its constructed-flow recurrence work has no overlap with this cycle.
Cycle 8 fetched peer head `91332abe7bb2efcb6c18d66f7de320d62372c079` read-only;
its Carathéodory invariance/input-stability work has no overlap with the new
CDF-transfer file. Peer FTRL/entropy modules remain untouched.
Cycle 9 rechecked the same peer head. New shared-noise/logistic modules do
not overlap its formalizations. A necessary one-line FPL algorithm entry
extends `Meta/Taxonomy.lean`; its location is separate from the peer's
problem/algorithm additions. The saved commit receives a merge-tree check.
Generated `OptimizationDynamics/All.lean` and this vocabulary file overlap
changed paths. Its
established-result modules are not edited. New formal material
belongs to `Complexity/Precision` and `LowerBound/Precision`; executable research
belongs to `research/precision` and `research/ordered_prox`; records belong to
`docs/research`. The collinear analytic module is in `Geometry/OrderedSimplex`.
Finite Bernoulli coding belongs to `Geometry/Simplex`; its weighted precision
composition is in `Complexity/Precision`. The finite scalar learner is in
`Dynamics/OnlineLearning`, and its universal obstruction in `LowerBound/OnlineLearning`.
The logistic upper guarantee belongs to `Convergence/OnlineLearning` and
uses the existing provenance/taxonomy attributes, with classical ingredients
marked folklore rather than original. No headline index entry is added.
No existing mathematical definitions or public
signatures change. The only necessary common import
changes are generated coverage in `OptimizationDynamics/All.lean` and the
single algorithm-vocabulary entry.
The three classified convergence statements also require three literature
names and regenerated citation/result/name indexes. On integration these
generated files must be rebuilt from the combined module export, preserving
both branches' entries.

The modules stay opt-in through their individual imports. They are preliminary
research interfaces, not newly reviewed headline entries in the main literature
index. On integration, rerun the import generator after combining branches;
do not replace the other branch's generated umbrella. No push, merge, or
publication of unpublished research is part of this cycle.

See [results](RESULTS.md), [bibliography](BIBLIOGRAPHY.md), and
[precision theory and experiments](precision.md). The
[validation checkpoint](VALIDATION.md) records completed checks and their scope.
The [cycle 2 validation](VALIDATION_CYCLE2.md) covers the ordered spectral prox.
The [cycle 3 validation](VALIDATION_CYCLE3.md) covers finite rational output.
The [cycle 4 validation](VALIDATION_CYCLE4.md) covers the online workload.
The [cycle 5 validation](VALIDATION_CYCLE5.md) covers the universal formal lower bound.
The [cycle 6 validation](VALIDATION_CYCLE6.md) covers implicit-law sampling and numerical comparisons.
The [cycle 7 validation](VALIDATION_CYCLE7.md) covers directed arithmetic, boundary-cover bounds and canonical-policy checks.
The [cycle 8 validation](VALIDATION_CYCLE8.md) covers external kernels, complete-job resources and formal CDF transfer.
The [cycle 9 validation](VALIDATION_CYCLE9.md) covers shared randomness, the logistic upper bound and exact causal/risk limits.
