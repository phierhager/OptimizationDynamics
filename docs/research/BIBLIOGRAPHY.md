# Working research bibliography

This supplements `docs/references.bib` without changing the parallel branch's
shared citation index. **Read** means the specific interfaces/sections listed
in the source manifest were inspected. **Pending** means no claim of a full
source audit. This is a research queue, not evidence that every listed paper
has been studied.

| Key | Reference | Status and use |
| --- | --- | --- |
| OAI-ATG | OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), December 2026 archive edition | Read selected sections; Theorem 1.1, Section 2, Appendices A–B; arithmetic error models and structured tensor certificates |
| OAI-EG | OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), 24 November 2026 | Read selected sections; compatible prices, mean width, and the sum-rule obstruction; cycle 15 reads Theorem 6.1 and its proof, (6.1), and the subsequent seminorm/contraction argument. The existence construction supplies no certified general finite oracle. Cycle 16 additionally reads Lemma 5.1, Proposition 5.2, Theorem 5.3, Lemma 5.4 and their proofs, supplying the structured shared-label oracle |
| ULAM | Ulam.ai, [Shtukas over Spec Z: Definition, Calculus and Use](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), 15 December 2026 | Primary text pending; identified through a pinned secondary source; access blocked |
| ULAM-ARITHMETIC | Ulam.ai, [Arithmetic shtukas over Spec Z](https://www.ulam.ai/archive/arithmetic-shtukas.pdf), reported 15 December 2026, 36 pages | Distinct draft identified in selected passages of the [pinned secondary source record](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/2bdf071f65b9e4599bf553c343f8f145022876b1/references.md#cp-121). Primary bytes/text not retrieved or read; reported digest is not independently verified. Do not conflate with the 60-page original |
| ACU | Alpöge–Anonymous–Claude, [released formal-source mirror, project 13](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P) | Source location from secondary literature; declarations and axioms not audited or replayed |
| SCHOLZE | Peter Scholze, [Gestalten](https://people.mpim-bonn.mpg.de/scholze/Gestalten.pdf) | Pending; base flow, geometry, and distinction from an absolute-shtuka construction |
| HEIGHTS | [Heights, subgradients and the exact joint entropy allowance](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/b7a8103a0985a4290571d5ad05059b3da0ba1f63/research/intrinsic-comparison/ulam-heights.md), CP-S17-H, 15 December 2026 | Read secondary argument; credited to its original Support author and Main/D audit; not a primary existence theorem |
| STRASSEN | V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384 (1988), 102–152, [DOI](https://doi.org/10.1515/crll.1988.384.102) | Foundational reference cited by both OpenAI papers; full re-reading pending |
| BACH | F. Bach, [Learning with Submodular Functions: A Convex Optimization Perspective](https://arxiv.org/abs/1111.6453), 2013 | Prior-art baseline for rank/height optimization; Proposition 3.2 identified by the secondary note |
| EDMONDS | J. Edmonds, *Matroids and the greedy algorithm*, Mathematical Programming 1 (1971), 127–136 | Established selection baseline, located in ATG references; full source pending |
| BV | S. Boyd and L. Vandenberghe, [Convex Optimization](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge, 2004 | Established support-function and Lagrange-duality tools; source audit pending |
| DW | G. B. Dantzig and P. Wolfe, *Decomposition principle for linear programs*, Operations Research 8 (1960), 101–111, [DOI](https://doi.org/10.1287/opre.8.1.101) | Prior-art queue for separable certificate discovery; no originality assigned to decomposition |
| HIGHAM | N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition, SIAM, 2002 | Numerical-model baseline; translating absolute oracle bits into rounding guarantees remains open |
| CH | E. Carson and N. J. Higham, *Accelerating the Solution of Linear Systems by Iterative Refinement in Three Precisions*, SIAM J. Scientific Computing 40 (2018), A817–A847, [DOI](https://doi.org/10.1137/17M1140819) | Pending comparison for real mixed-precision implementations |
| SLB | M. Schmidt, N. Le Roux and F. Bach, [Convergence Rates of Inexact Proximal-Gradient Methods for Convex Optimization](https://arxiv.org/abs/1109.2415), 2011 | Pending comparison for inexact-optimization error scheduling |
| DT | Y. Drori and M. Teboulle, [Performance of first-order methods for smooth convex minimization: a novel approach](https://arxiv.org/abs/1206.3209), 2014 | Classical PEP baseline; no novelty claimed for a certificate-based approach alone |
| THG | A. B. Taylor, J. M. Hendrickx and F. Glineur, [Smooth Strongly Convex Interpolation and Exact Worst-Case Performance of First-Order Methods](https://arxiv.org/abs/1502.05666), 2017 | Existing interpolation architecture; resource constraints would supplement these tests |
| QSGD | D. Alistarh, D. Grubic, J. Li, R. Tomioka and M. Vojnovic, [QSGD: Communication-Efficient SGD via Gradient Quantization and Encoding](https://arxiv.org/abs/1610.02132), 2017 | Pending distributed quantization baseline; stochastic encoding differs from the deterministic box model |
| KARP | R. M. Karp, *Reducibility Among Combinatorial Problems*, 1972, [DOI](https://doi.org/10.1007/978-1-4684-2001-2_9) | Established MAX-CUT hardness used in the explicit incidence-matrix reduction |
| CPE | I. Klein, B. Mangold and M. Doll, *Cumulative paired φ-entropy*, Entropy 18 (2016), 248, [DOI](https://doi.org/10.3390/e18070248) | Functional is established. Bibliographic identity and quantile interpretation located through secondary sources; full primary-paper audit pending |
| PAVA | F. M. T. A. Busing, *Monotone Regression: A Simple and Fast O(n) PAVA Implementation*, J. Statistical Software, Code Snippets 102(1) (2022), 1–25, [DOI](https://doi.org/10.18637/jss.v102.c01) | Established linear-time method, explicitly credited and used as a SciPy baseline; installed SciPy documentation read |
| ISO-BREGMAN | A. I. Jordan, A. Mühlemann and J. F. Ziegel, *Characterizing the optimal solutions to the isotonic regression problem for identifiable functionals*, Ann. Inst. Stat. Math. 74 (2022), 489–514, [DOI](https://doi.org/10.1007/s10463-021-00808-0) | Prior-art baseline for generalized isotonic objectives; reference and invariance statement read in installed SciPy documentation, full paper pending |
| ZATOR-ENTROPY | [A shared entropy estimate in rational abc and ERH](https://github.com/faccroot/lean-proof-atlas/blob/46146043dd9ee5c0b1e76e77c21673ba813fca0c/docs/entropy.md), Zator research note, 14 December 2026 | Read secondary analysis; identifies the established cumulative paired entropy, logistic quantile representation, and Gaussian-filtration application; not an independent replay of ACU proofs |
| GRAY-NEUHOFF | R. M. Gray and D. L. Neuhoff, *Quantization*, IEEE Transactions on Information Theory 44(6) (1998), 2325–2383, [DOI](https://doi.org/10.1109/18.720541) | Prior-art queue for scalar companding and finite codebooks; primary paper and exact comparison locators pending |
| IBARAKI-KATOH | T. Ibaraki and N. Katoh, *Resource Allocation Problems: Algorithmic Approaches*, MIT Press, 1988 | Established discrete allocation/water-filling literature; full primary audit pending. Neither marginal greedy nor water filling is claimed as new |
| TSYBAKOV | A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009 | Prior-art queue for Pinsker and chi-square comparisons and covering arguments; exact primary locators pending. The scalar inequalities used in Q-01 are directly proved in Lean |
| KALAI-VEMPALA | A. Kalai and S. Vempala, *Efficient algorithms for online decision problems*, Journal of Computer and System Sciences 71(3) (2005), 291–307 | Established follow-the-perturbed-leader baseline; primary text and exact comparison locators pending. A single-scalar specialization is not automatically a new FPL principle |
| HUTTER-POLAND | M. Hutter and J. Poland, [Adaptive Online Prediction by Following the Perturbed Leader](https://arxiv.org/abs/cs/0504078), JMLR 6 (2005), 639–660 | Title/authors/year and article metadata located in pinned bibliographic excerpts; primary JMLR PDF request denied by the network proxy. Required audit target for time-varying rates, shared/fresh perturbations and adaptive adversaries. No specific theorem is attributed without reading its hypotheses |
| DEVROYE-LUGOSI-NEU | L. Devroye, G. Lugosi and G. Neu, *Prediction by random-walk perturbation*, COLT 2013, PMLR 30, 460–473; [pinned metadata/abstract](https://github.com/mreid/papersite/blob/1d21beabdd8f69de005f6f0cd43e84b5bb54c5c4/db/v30/Devroye13.bib) | Located abstract describes independent symmetric random walks, optimal-order expected regret and rare switching. Full primary paper pending; comparison target for changing randomness and correlated trajectories, not a result surpassed here |
| CBL | N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge, 2006 | Expert aggregation and hierarchical composition baseline; primary audit pending. The benchmark includes a spatial tree, not just fine-grid Hedge |
| NIEDERREITER | H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992 | Discrepancy/variation and quantile discretization prior-art queue; exact primary locators pending. Atomic half-jump and midpoint arguments are classical |
| ATLAS-FTL | Meta, [`FollowTheLeader.lean`](https://github.com/facebookresearch/atlas-lean/blob/98736bd094d6b97ef8b3d7e4c94eb8291f1710df/CSLibExt/MachineLearning/FollowTheLeader.lean), pinned formal-source archive | Read selected models, references and the classical warm-up/alternation FTL lower-bound proof. External archive not kernel-replayed; no code copied or ported. Does not settle priority of the arbitrary finite-law `M` dependence |
| ATLAS-DDG | Meta, [`DDGTree.lean`](https://github.com/facebookresearch/atlas-lean/blob/98736bd094d6b97ef8b3d7e4c94eb8291f1710df/CSLibExt/Algorithms/Lean/Random/DDGTree.lean), same pinned archive | Read the model of bit streams, stopping time, nontermination and per-flip costs. The source explicitly excludes an optimal-tree construction; no external kernel replay |
| KNUTH-YAO | D. E. Knuth and A. C. Yao, *The Complexity of Nonuniform Random Number Generation*, in J. F. Traub (ed.), *Algorithms and Complexity: New Directions and Recent Results*, Academic Press, 1976, 357–428 | Metadata and model attribution read through the pinned DDG source; full primary text pending. Established variable-length sampling is outside the fixed-law table lower bound |
| COVER-THOMAS | T. M. Cover and J. A. Thomas, *Elements of Information Theory*, second edition, 2006, §5.11 | Exact source locator supplied by the DDG reference; primary text not retrieved. Queue for expected-depth and entropy comparisons |
| HAN-HOSHI | T. S. Han and M. Hoshi, *Interval Algorithm for Random Number Generation*, IEEE Transactions on Information Theory 43(2) (1997), 599–611, [DOI](https://doi.org/10.1109/18.556116) | Metadata checked in the pinned `librvg` bibliography; primary article pending. Established probability-interval stopping principle, not claimed as a discovery here |
| DRAPER-SAAD | T. L. Draper and F. A. Saad, [Efficient Online Random Sampling via Randomness Recycling](https://arxiv.org/abs/2505.18879), 2025 preprint; [reference C implementation](https://github.com/probsys/randomness-recycling/tree/410aacd46faf7649d6f48c80141b13ef05681674) | Authors' pinned README read: amortized entropy objective and integer-weight sampler interfaces. Full paper and guarantees not audited, no benchmark run. Stronger comparison target; retaining unused backend bits here is not a new randomness-recycling algorithm |
| SAAD-LEE | F. A. Saad and W. Lee, *Random Variate Generation with Formal Guarantees*, Proc. ACM Program. Lang. 9, PLDI, Article 152 (2025), 25 pages, [DOI](https://doi.org/10.1145/3729251); [`librvg`](https://github.com/probsys/librvg/tree/c4d80da5f838e3c15fbc67a000e2272136681357) | Authors' pinned README read: numerical CDF/SF specification, exact-to-specified-CDF and entropy-optimality claims. Paper hypotheses, implementation and proof archive not audited; comparison target, no superiority claim |
| MPFR-MANUAL | MPFR team, [MPFR manual, pinned source](https://github.com/P-p-H-d/mpfr/blob/d25360cb0c1107aa529ad61b1b5d35853bac4bec/doc/mpfr.texi) | Read selected Rounding/ternary-value sections, `mpfr_can_round` and the paper's reference entry. Directed rounding and interval-based rounding decisions are established. Implementation/paper proofs not audited; cycles 8–9 measure its kernels inside this learner, not standalone published sampler algorithms |
| MPFR-PAPER | L. Fousse, G. Hanrot, V. Lefèvre, P. Pélissier and P. Zimmermann, *MPFR: A Multiple-Precision Binary Floating-Point Library With Correct Rounding*, ACM TOMS 33(2) (2007), Article 13, 15 pages, [DOI](https://doi.org/10.1145/1236463.1236468) | Bibliographic metadata read in the pinned manual; full primary paper pending. Strong numerical baseline for future comparisons, not a result surpassed here |
| GMPY2-API | [gmpy2](https://github.com/aleaxit/gmpy), installed version 2.2.1, runtime GMP 6.3.0/MPFR 4.2.1 | Package metadata and primary `floor` API docstring read; exact MPQ conversion, directed contexts and restoration tested. C implementation and proofs not audited. The API explicitly returns MPFR for `floor` |
| MATHLIB-ABEL | Mathlib, [`Finset.sum_range_by_parts'`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/BigOperators/Module.lean#L68), pinned library source | Statement/proof read and reused by the CDF-transfer module; not copied into a duplicate summation theorem. Classical Abel/discrepancy reasoning is credited as established |
| OD-FINITE-PREFIX | OptimizationDynamics parallel branch, [`FinitePrefix.lean`](https://github.com/phierhager/OptimizationDynamics/blob/91332abe7bb2efcb6c18d66f7de320d62372c079/OptimizationDynamics/ForMathlib/Probability/FinitePrefix.lean) | Selected lines 1–180 read locally in the integration preview: existing product-law integration, fresh-step and fresh-block averaging. Source credits PaperLib commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`. Planned reuse after integration for adaptive guarantees; no duplicate code or sampling model added |
| SCORINGRULES-CRPS | scoringrules, [proper-scoring-rule theory](https://github.com/frazane/scoringrules/blob/d4c3b535d7e724cb0a7c316ff15f60e75fc45772/docs/theory.md) and [ensemble CRPS formulas](https://github.com/frazane/scoringrules/blob/d4c3b535d7e724cb0a7c316ff15f60e75fc45772/docs/crps_estimators.md), pinned project documentation | Read the cumulative Brier/RPS/CRPS definitions, integrated-CDF and energy forms, and selected quadratic/kernel-score discussion. Established negative Gini dispersion underlying the uniform alternative; no new entropy or sampling claim. Full library and numerical implementations not audited or benchmarked |
| GNEITING-RAFTERY | T. Gneiting and A. E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*, JASA (2007), [DOI](https://doi.org/10.1198/016214506000001437) | Metadata/abstract and theorem attribution read in the pinned scoringrules bibliography/documentation; original paper not retrieved or read. Primary audit queued for entropy/Bregman and CRPS connections |
| OPEN-SPIEL-SEQ-LP | OpenSpiel, [sequence-form LP header](https://github.com/google-deepmind/open_spiel/blob/4956843d7375e29a4c986425c66f897d7ac15340/open_spiel/algorithms/ortools/sequence_form_lp.h), pinned primary project source | Header comments and public interfaces read: information-state trees, reach/counterfactual constraints and policy extraction. Existing implementation demonstrates that Bellman/sequence-form LP machinery is established. Full implementation/proof and performance comparison not audited |
| KOLLER-MEGIDDO-STENGEL | D. Koller, N. Megiddo and B. von Stengel, *Efficient computation of equilibria for extensive two-person games*, Games and Economic Behavior 14 (1996), 247–259 | Title/link read in the OpenSpiel source; author/journal/page metadata checked in [pinned Gambit bibliography](https://github.com/gambitproject/gambit/blob/a07e56e7f1580cbf349d1f5c9b31037eab503741/doc/references.bib). Original paper not retrieved/read. No new general extensive-game LP claim |
| MATHLIB-LEX | Mathlib, [Data/Prod/Lex.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Prod/Lex.lean), pinned source | Selected order definitions, comparison equivalences and order-instance proofs read. Imported and reused by ExpertComparisons; no duplicate lexicographic-order construction or novelty claim for finite-order descent |
| MATHLIB-CEIL | Mathlib, [Algebra/Order/Floor/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Floor/Defs.lean#L312) and [Floor/Ring.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Floor/Ring.lean#L697), pinned source | Selected ceil Galois connection, le_ceil_iff, le_ceil and ceil_lt_add_one proofs read. Reused for the exact real-to-integer comparison cell, preserving left ties. Classical floor-ring tools; no new rounding theorem |
| MATHLIB-BIGOPERATORS | Mathlib, [Algebra/BigOperators/Field.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/BigOperators/Field.lean#L18), pinned source | Selected Multiset.sum_map_div and Finset.sum_div statements/proofs read and reused to expand the capped geometric expectation into explicit finite weights. Established finite-sum linearity; no new probability or sampling construction |
| MATHLIB-FLOOR | Mathlib, [Data/Rat/Floor.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Rat/Floor.lean#L38) and [Floor/Ring.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Floor/Ring.lean#L287), pinned source | Rational floor/ceiling instances and quotient formulas through line 81, and selected integer-floor bounds/division statements and proofs read. Reused in the minimum-grid certificate calculus. Directed rounding and floor/ceiling optimality are established; the specialized PEP guard-bit rule is separately identified as a candidate refinement |
| MATHLIB-GEOMETRIC | Mathlib, [Probability/Distributions/Geometric.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Probability/Distributions/Geometric.lean), pinned source | Selected definition, singleton masses, normalization and integral interfaces through line 150 read for the planned infinite-law extension. Established distribution; the operational finite-law upper instead uses explicit capped weights. Measure-level minimax and limits remain written proofs |
| OD-STOPPED-CONDEXP | OptimizationDynamics parallel branch, [StoppingCondexp.lean](https://github.com/phierhager/OptimizationDynamics/blob/c2c00da967c60a0b57993f4e3adb2d1f40e5a5b1/OptimizationDynamics/ForMathlib/Probability/Process/StoppingCondexp.lean), pinned source | Statement and level-set proof of IsStoppingTime.condExp_stoppedValue read. Requires almost sure finiteness and integrability of deterministic/stopped variables. Planned reuse for later stopped-history extensions; the present parity proof uses finite-round induction and does not invoke an unbounded optional-stopping principle |
| AMW-OUTLIERS | R. Atanassov, P. Morin and S. Wuhrer, [Removing Outliers to Minimize Area and Perimeter](https://github.com/patmorin/research/blob/be6a18d50cb717e3a21d472c69d45f1d765acf9f/outliers/outliers.tex), pinned author TeX with conference/journal variants | Primary introduction/model/preliminaries/conclusion and, in cycle 17, selected recursive pseudocode, deletion-count analysis and combining recurrence read. Exact fixed-cardinality removal with O(n log n) for fixed removal count, superpolynomial count dependence. Remaining structural lemmas and definitive publication edition not independently audited. No claim to surpass this or its geometric predecessors |
| DDG-SMALLEST | D. Dobkin, R. Drysdale and L. Guibas, *Finding smallest polygons*, [secondary bibliographic record](https://github.com/patmorin/research/blob/be6a18d50cb717e3a21d472c69d45f1d765acf9f/outliers/outliers.bib) and AMW's prior-work discussion | Original paper unread; record year/edition not verified and not asserted. Classical minimum-perimeter k-cluster predecessor. Its algorithm has not been ported or timed as a project baseline |
| AIKS-KCLUSTER | A. Aggarwal, H. Imai, N. Katoh and S. Suri, *Finding k points with minimum diameter and related problems*, [secondary record](https://github.com/patmorin/research/blob/be6a18d50cb717e3a21d472c69d45f1d765acf9f/outliers/outliers.bib) reports Journal of Algorithms 12 (1991), 38–56 | Original paper unread; AMW credits techniques improving k-cluster perimeter bounds. No independent source-algorithm audit or speed comparison |
| MARTINS-MULTICRITERIA | E. Q. V. Martins, *On a multicriteria shortest path problem*, EJOR 16(2) (1984), 236–245, as attributed in [pinned secondary lecture](https://github.com/ls11ae/algorithms-and-sustainability/blob/d58b7c2236e1cac745684c8db9a41c33a46f435a/lectures/06-multicriteria-transit-deck.md) | Primary paper unread. Selected secondary explanations of unsupported weighted sums, label dominance and correctness read. Pareto pruning/simulation are credited as classical; lecture runtimes are not project measurements |
| PICARD-CLOSURE | J.-C. Picard, *Maximal Closure of a Graph and Applications to Combinatorial Problems*, Management Science 22(11) (1976), 1268–1272, [DOI](https://doi.org/10.1287/mnsc.22.11.1268) | Metadata located in [pinned secondary bibliography](https://github.com/tamnd/math3-handbook/blob/e770fd2f82d22eefad27d51485011baf2871ad11/refs/picard1976.yaml) and a separate research reference excerpt. Primary paper not retrieved/read. Maximum closure/min-cut is established; its weak-duality arithmetic is independently proved locally |
| SCIPY-FLOW | SciPy 1.17.0, runtime source revision `8c75ae75176236f233824e9a0483c26a69e6dfec`: [_flow.pyx](https://github.com/scipy/scipy/blob/8c75ae75176236f233824e9a0483c26a69e6dfec/scipy/sparse/csgraph/_flow.pyx#L225) and [parameters.pxi](https://github.com/scipy/scipy/blob/8c75ae75176236f233824e9a0483c26a69e6dfec/scipy/sparse/csgraph/parameters.pxi) | Primary capacity-cast lines 225–265 and ITYPE definitions read. Native flow uses int32; int64 input alone does not provide 64-bit flow. A local range probe and guarded integer fallback are regression checked. Implementation not formally verified; final certificates do not trust maximality |


Before making a priority claim for P-02/P-03, audit the interval-analysis,
robust optimization, quantization/transform-coding, and inexact-solver
literatures. Before any release, move applicable verified citations into the
main bibliography with exact theorem locators and retain authorship and
provenance distinctions.

Cycle 2 explicitly rejects a novelty claim for cumulative paired entropy,
PAVA, or the classical isotonic/Bregman principle. Priority review of the
spectral specialization, sharp geometry statement, and mixed-precision
composition is still incomplete.

Cycle 3 adds a finite rational coding composition and full packet accounting.
Classical companding, KL inequalities, covering arguments, and water filling
are explicitly credited; a new spectral application or implementation alone
does not establish priority for those ingredients.

Cycle 4 separates the written spectral-policy/finite-randomness composition
from established FPL, FTRL, hierarchical expert aggregation and discrepancy.
Its 15 synthetic held-out inputs are evidence about the specified implementations,
not evidence of world priority, a new minimax order, or industrial significance.

Cycle 5 completes the local two-action Lean lower bound and identifies known
FTL and variable-length sampling ingredients. Bounded GitHub code searches
were not a comprehensive paper search. The quantified finite-law result's
external priority remains unresolved.

Cycle 6 identifies the specific classical Han–Hoshi interval algorithm and
recent CDF/sampling implementations as required comparison targets. Reading
their READMEs and bibliographic metadata does not validate their paper
theorems or benchmark them. The new local evidence concerns certified
composition and a specified eager/lazy implementation comparison.

Cycle 7 credits MPFR's documented rounding decisions and directed modes.
The local contribution is their certified composition with a canonical
finite optimization policy and geometry-dependent sampling costs. Neither
the integer rounding mechanism nor elementary denominator valuation is
presented as a new general numerical technique. The boundary-cover result's
priority relative to classical interval/entropy sampling remains open.

Cycle 8 measures GMP/MPFR kernels inside the current learner, without
claiming to beat their published algorithms. The CDF-transfer proof reuses
Mathlib's existing identity. One-time FPL/coupling and limited-randomness
online learning now require explicit primary-literature review and a stronger
oblivious-input baseline; linearity is not treated as an original discovery.

Cycle 9 supplies the stronger one-time FPL baseline and marks the checked
potential/CDF composition as folklore. It adds Hutter–Poland and random-walk
perturbations to the primary-reading queue. Network-denied primary PDFs,
metadata/abstract excerpts and a bounded code search do not settle priority
of the quantified movement/probe attack or the restricted total-bit result.
The full-feedback binary-action entropy/majority argument is reconstructed
as a classical baseline and is not claimed as a discovery. Coarse block
reuse bounds must be assessed against it. Cover–Thomas/online-prediction
primary locators and efficient-adversary/limited-feedback comparisons remain
to be audited.

Cycle 10 identifies the uniform alternative's cumulative quadratic regularizer
with classical CRPS/Gini dispersion. Its general-grid smoothing proof,
integer CDF implementation and policy-specific accuracy audits do not
establish a new entropy, FTRL method or interval sampler. The actual finite
causal pair theorem now has a Lean proof and a globally sharp four-atom
local witness; priority of the reuse/resource composition remains open.

Cycle 11 credits finite-game Bellman/sequence-form methods explicitly. The
specialized comparison-cell reduction, tracking attack and measured basis
tradeoffs require their own priority review. A retrieved Hutter–Poland HTML
lead contains generated TF-IDF sentence summaries and related-paper text;
it is not a full primary-paper edition and does not close the reading gap.

Cycle 12 resolves the parity-limit conjecture by a written periodic-policy
lower bound and a geometric-tail potential upper bound. Geometric sampling,
memorylessness, finite conditional-expectation identities and lexicographic
order are established ingredients. Priority of their specialized game
composition is unresolved. A fresh primary JMLR PDF request still returns
HTTP 403; bounded GitHub searches again yield metadata/secondary content,
not an audited primary adaptive-FPL theorem.

## Arithmetic precision sources

- The pinned [finite-gcd calculus](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/GCDMonoid/Finset.lean)
  was inspected at `gcd_dvd`, `gcd_image` and `gcd_mul_left` (lines 141,
  181–183 and 211–220). Together with norm multiplicativity and the earlier
  norm-content identity, it supplies the
  [signed-Gram normalization calculus](projection_gram.md). This is a
  classical formal interface, not evidence of new mathematical priority.

- The pinned [binary-size calculus](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Nat/Size.lean)
  was read at `lt_size_self`, `size_le`, `lt_size` and `size_pos` (lines
  72–93). These are established ingredients of the
  [finite height-budget bound](height_budget_frames.md); no new binary-size
  inequality or priority over classical lattice geometry is claimed.

- Ju's `e213ips` v0.1.0, pinned revision
  `94fd22ab98db6c59b2bb29427b886cac33449f6a`, is related exact integral-point
  normalization software. The public README and complete `similarity.py`
  were read. Its area characteristic, distance signatures and normalization
  domain are distinguished from Gaussian squared-distance content in
  [the Gaussian normalization note](gaussian_normalization.md). This is a
  software comparison, not a primary mathematical antecedent for the new
  norm-content and coordinate-height statements.

- The equal-norm Gaussian-square chord identity is elementary classical
  algebra. The integral-distance construction is used without a novelty
  claim; a comprehensive primary integral-point literature comparison is
  still missing.
- Mathlib's pinned [Pell calculus](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Pell.lean)
  and [Gaussian integers](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean)
  supply established formal interfaces. The definition and initial calculus
  sections were inspected. The new local chord proofs use real algebra;
  they do not duplicate the full Pell or Gaussian-integer theory.
- The planar price model and its source-reading limits remain those of
  the ATG/EG entries above. No new absolute-shtuka theorem or optimization
  reduction follows from the arithmetic examples in this note.

- Mathlib's pinned [natural square-root calculus](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Nat/Sqrt.lean)
  was inspected through line 85, including `le_sqrt`, `sqrt_lt`, `eq_sqrt`
  and their proofs. Its classical integer-root inequalities supply the
  [runner-up isolation threshold](selection_precision.md). K-best dynamic
  programming, multiplicity covers and interval gap filtering are credited
  as established methods; exact priority of the all-quota resource
  composition remains unassessed.


- The pinned [fractional-part calculus](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/Floor/Ring.lean#L384-L394)
  was read at lines 380–408, including the proofs of nonnegativity and the
  strict upper bound by one. Together with finite-sum comparison, these
  classical inequalities justify the half-open endpoint control in the
  [true-cost cover study](robust_selection.md). Signed interval evaluation
  and common-term cancellation are also established techniques; no new
  interval-arithmetic principle or primary priority search is claimed.


- The pinned [real square-root calculus](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Real/Sqrt.lean)
  was read at lines 145–170 and 362–384, including multiplication and
  nonnegative self-square identities and their proofs. These established
  facts justify the checked proportional-root rule in
  [true-cost covers](robust_selection.md). Grouping scalar roots by rational
  proportionality is classical; no new radical-algebra theorem is claimed.

The [weighted-root comparison study](squared_selection.md) additionally
uses the pinned real-root source at lines 175–240, read for square identities
and monotonicity, and the pinned
[nonnegative squaring order](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L748-L760),
read at lines 748–760. Squaring two nonnegative weighted roots is classical;
no new radical-comparison principle is claimed. The natural-root source's
`eq_sqrt` and `le_sqrt` also give the exact integer-scale threshold and its
dyadic-band corollary. Their precise formulation's priority is unassessed;
these local source comparisons are not an external sum-of-square-roots
literature search.

## Absolute-shtuka secondary reading boundary

The complete README of [Absolute shtuka gauntlet](https://github.com/tobiasosborne/absolute-shtuka-gauntlet/tree/072c6d5fe1b45ef032308c5cb1b3fab1833ee1d6)
was inspected as a source locator. It explicitly describes a reconstructed,
unrefereed definition and excludes the third-party primary material. Its
reports, claimed inequalities and code have not been independently verified
here. It neither supplies the missing Ulam edition nor closes the released
Lean-archive replay gap. None of its claims is used as an optimization
assumption or as evidence of a new arithmetic inequality.

A further public secondary lead is
[`ulam-heights.md`](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a1f3f5c73c7434c8e8534b1435222e2f887a1ea6/research/intrinsic-comparison/ulam-heights.md)
in the JoseBrox repository (CC BY 4.0; original attribution is retained in
that source). Its complete text was read as a research lead. It proposes
a shift-independent dominated-measure allocation formula for integrated
rank heights, a subgradient interpretation, and an entropy-transport dual
including ties. It explicitly credits the classical submodular greedy
principle and Bach's Proposition 3.2. These arguments have not been
independently formalized or benchmarked here; no theorem in the present
library assumes their validity. In particular the text does not replace
the unread Ulam definitions or verify the released arithmetic proof archive.
The cited Bach primary proposition is also still unread. The useful next
comparison is a finite rank-oracle model with explicit evaluation costs,
before claiming an optimization or absolute-shtuka consequence.

## Numerical square roots and residual certificates

- **CPYTHON-ISQRT:** CPython 3.12.14,
  [pinned `mathmodule.c`](https://github.com/python/cpython/blob/2abcf904b8dac8c999d2b3aac76681abb333798a/Modules/mathmodule.c#L1487-L1570),
  integer-root commentary and initial proof sketch at lines 1487–1570 read.
  It explicitly describes adaptive integer Newton iteration, a final correction
  and an earlier Lean proof. The linked proof is not replayed here. These are
  established techniques, including when the local interface uses a supplied seed.
- **GMP-ROOT-ALGORITHM:** GNU MP,
  [pinned manual source](https://github.com/gmp-mirror/gmp/blob/4b3b66d3328e390af894b97e0438aed90c3305be/doc/gmp.texi#L9133-L9220),
  complete **Square Root Algorithm** section read. It credits Paul Zimmermann's
  Karatsuba square-root algorithm and describes the recursive root/remainder,
  division estimate and one-step correction. The manual snapshot is distinct
  from the measured GMP 6.3.0 binary. Native internal allocation and asymptotic
  costs are not independently verified by the local explicit-integer counters.
- **ZIMMERMANN-ROOT / BERTOT-MAGAUD-ZIMMERMANN:** *Karatsuba Square Root*,
  INRIA RR-3805 (1999), and *A Proof of GMP Square Root*, JAR 29 (2002),
  225–252 / INRIA RR-4475. Metadata and report links in the pinned GMP manual's
  references at lines 10940–10944 and 11032–11038 read; primary reports unread.
  They remain required comparisons before a mathematical priority claim.

The [residual-root study](residual_roots.md) uses the already inspected
Mathlib `Nat.eq_sqrt`, `le_sqrt`, `size_le` and `lt_size` interfaces.
Its exact certificate is a ring rearrangement; a small correction estimate
does not establish a new general square-root algorithm. Priority of the
specific resource envelope remains unassessed.

The [shared-scalar numerical wrapper](shared_scalar_precision.md) also uses
the pinned Mathlib `Analysis/Real/Sqrt.lean` lines 166–245 (read): square-root
squaring, nonnegativity and order equivalences. Its rational near-square
enclosure is elementary difference-of-squares arithmetic. The component is
classified as a literature formalization with no originality claim; an
engineering precision extension is not evidence of new mathematical priority.

The [complete-optimizer integration](root_evaluation.md) additionally uses
`Nat.eq_sqrt` at pinned Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`,
`Mathlib/Data/Nat/Sqrt.lean` lines 37–58 (read). Its exact shared-factor
threshold follows by expanding the square and cancelling positive natural
factors. This direct specialization supports a `literature_formalization` /
`not_claimed` assessment. No source is represented as establishing priority
for the complete cached algorithmic composition; that question remains open.

- **CPYTHON-DIVISION:** CPython 3.12.14,
  [pinned `longobject.c`](https://github.com/python/cpython/blob/2abcf904b8dac8c999d2b3aac76681abb333798a/Objects/longobject.c#L2999-L3137),
  `x_divrem` at lines 2999–3137 and the dispatch at lines 4128–4161 read.
  The source credits Knuth's *TAOCP*, volume 2, section 4.3.1, Algorithm D.
  Its small-quotient branch explicitly retains linear-time schoolbook
  division. The quotient-digit and divisor-digit loops support the written
  near-square work bound. The primary Knuth edition and the complete CPython
  allocator/conversion/kernel implementation have not been audited or formalized.
