# Upstream compatibility audit

Observed on 2026-12-15. The repository pins Lean/mathlib v4.34.1 and mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The selected environment already contained the
same mathlib revision, so the development used its existing cache without changing the manifest.

The following `lean-toolchain` files were read through the connected GitHub provider before
adding external dependencies. Blob IDs identify the inspected file content, not a tested
whole-project revision.

| Project | Observed Lean pin | Toolchain file blob |
| --- | --- | --- |
| [MDPLib](https://github.com/formalproofs/MDPLib/blob/main/lean-toolchain) | `v4.37.0-rc1` | `7dde2f2883827dbc3a1d8da5a7dcc13fc1be4413` |
| [RL Theory in Lean](https://github.com/ShangtongZhang/rl-theory-in-lean/blob/main/lean-toolchain) | `v4.22.0-rc3` | `fff0a20c4c8c333347c54f521c8d202b478fbf06` |
| [BrownianMotion](https://github.com/RemyDegenne/brownian-motion/blob/master/lean-toolchain) | `v4.36.0-rc2` | `9b8f26832579c0d872b03e43784c74f9bdf83070` |
| [formal-mathfin](https://github.com/formal-applied-math/formal-mathfin/blob/main/lean-toolchain) | `v4.36.0` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess/blob/main/lean-toolchain) | `v4.35.0` | `a6aff065db2882c535684f8c5bcd4f16e9a23915` |
| [harfe fixed-point theorems](https://github.com/harfe/fixed-point-theorems-lean4/blob/main/lean-toolchain) | `v4.35.0` | `a6aff065db2882c535684f8c5bcd4f16e9a23915` |
| [vltanh fixed-point theorems](https://github.com/vltanh/lean4-fixed-point/blob/main/lean-toolchain) | `v4.36.0-rc2` | `0fc4336929df18cb6edbdcce0498f49d38877271` |

The non-adopted projects' different pins establish that their current heads are not checked
dependencies of this v4.34.1 build. They do not prove that a port is impossible. The following
fixed-point integration was tested at full source revisions instead of their current heads.

## Adopted fixed-point proofs

The Lake dependency [harfe fixed-point theorems](https://github.com/harfe/fixed-point-theorems-lean4/tree/d9c3aba7340f21a13df59c61d92bfe9622e40da2)
is pinned to `d9c3aba7340f21a13df59c61d92bfe9622e40da2`, whose own Lean/mathlib pin is
v4.34.0. All seven library modules compile **without source changes** under this repository's
Lean v4.34.1 and exact mathlib revision. The isolated compatibility checkout changed only the
build configuration and manifest. The actual dependency checkout retains its original source,
configuration, and [MIT permission notice](https://github.com/harfe/fixed-point-theorems-lean4/blob/d9c3aba7340f21a13df59c61d92bfe9622e40da2/LICENSE).
The root manifest keeps mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Use `lake --keep-toolchain update fixed-point-theorems` for a targeted dependency refresh;
the root toolchain and exact dependency commit must remain pinned during that operation.

Its Brouwer theorem constructs a fixed point on every nonempty compact convex subset of a
finite-dimensional real normed space, using cubical Sperner and a homeomorphism reduction.
Its Kakutani theorem uses that Brouwer theorem for nonempty convex values contained in a
compact convex domain and a closed graph over the domain. No candidate fixed point is supplied.
A semantic audit of **all 354 declarations in all seven modules**, including auxiliary proofs,
found only `propext`, `Classical.choice`, and `Quot.sound`. The regular `lake exe audit` gate now
checks this dependency as well as every OptimizationDynamics declaration.

Five source files from [vltanh fixed-point theorems](https://github.com/vltanh/lean4-fixed-point/tree/5f650f00b1db63837a452696331a98ca886b94a8)
were ported to the same toolchain: `Common/SchauderProjection`, `Brouwer/Polytope`,
`Schauder/Limit`, `Schauder/Projection`, and `Schauder/CompactImage`. The upstream pin is
v4.36.0-rc2; **the full newer project is not a dependency or a claimed compatible build**.
The port changes imports, namespaces, and the finite-dimensional Brouwer proof supplier.
Each adapted file retains The-Anh Vu-Le's copyright, Apache-2.0 notice, source path, exact
commit, and modification notice. The library's standard semantic audit checks all ported
proofs. The upstream challenge file containing unproved statements is not used.

The resulting [fixed-point guide](FIXED_POINTS.md) specifies the public interfaces and their
assumptions. Bibliographic provenance links the exact software revisions, rather than treating
README claims as proof evidence.

The current additions reuse mathlib's `Kernel`, `IsMarkovKernel`, `PMF`, Ionescu–Tulcea
trajectory construction, and Banach fixed-point theorem. They reuse Optimization Dynamics'
simplex, product mixed strategies, finite minimax theorem, and provenance infrastructure.
Brownian motion, Itô calculus, and SDE theory are not reimplemented.

The TorchLean blueprint remains a discovery resource; its source repository and toolchain
were not audited here. Selected LMLExplore modules were inspected as recorded below.

## Parametric-optimization discovery

The [LMLExplore Berge module](https://github.com/LeanMachineLearning/LMLExplore/blob/2b92f896aa0ac5dc359b7c76bc72593bfe7bd033/LMLExplore/Topology/Semicontinuity/Berge.lean)
at commit `2b92f896aa0ac5dc359b7c76bc72593bfe7bd033` was inspected for its statement
inventory, introductory semicontinuity proofs, and bibliography. Its toolchain is
`v4.37.0-rc1` and its license is Apache-2.0. Its complete-linear-order, within-set formulations
are discovery references; the whole project has not been built or axiom-audited here.
No LMLExplore source or dependency was added. The repository's real-valued, feasible-graph
Berge proof uses the existing pinned mathlib compact tube lemma and hemicontinuity APIs.
The source's references identify Berge's Chapter VI, Section 3; the Dover reprint ISBN
`0486696537` was cross-checked against the formal-papers bibliography and an independent
bibliographic citation before adding the book record.

## Ported KKM proofs

The [math-convex-analysis KKM module](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/KKM.lean)
at exact revision `2b5509fe205cf49a95efe7923a92336dd9cae091` was read in full, along with
its simplex interface, toolchain file (`v4.37.0-rc2`), and Apache-2.0 license. The KKM module
was ported to the existing v4.34.1 build. The source's copyright, author attribution, exact
path and revision, and a modification notice are retained. The port replaces its simplex
and Brouwer suppliers with this repository's existing geometry and audited dependency.
It also adjusts imports and provenance annotations. The full newer project was not added
as a dependency or claimed to build on v4.34.1.

The adapted simplex, finite-family, and one-compact-fiber KKM proofs, including all auxiliary
declarations, are covered by the repository's semantic axiom audit. A further local extension
uses relative closedness on a compact convex domain without a Hausdorff assumption. Ky Fan's
inequality and topological VI existence are proved from that intersection theorem.
The general Sion interfaces reuse mathlib's already pinned `Topology.Sion` proof.

The KKM, Fan 1961 and Fan 1972 bibliography records were cross-checked against the
[formal-papers annotation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/annotations/PaperLib/Topology/FixedPoint/KyFanEquilibrium.jsonl)
and the KKM source's references. The formal-papers module's statement inventory and part of
its simplex argument were inspected during discovery; none of its source or dependencies
was adopted. [The minimax guide](MINIMAX.md) describes the exact public assumptions.

## Nonlinear inverse provenance

The Browder–Minty interfaces use the existing weak compactness, KKM, and coercive VI proofs;
no external Lean implementation is added. Minty's 1963 paper title, journal, volume 50,
issue 6, pages 1038–1041, and DOI `10.1073/pnas.50.6.1038` were cross-checked against the
[glacier-fe-estimate bibliography](https://github.com/bueler/glacier-fe-estimate/blob/faa7d930b0c5e6510a07c9a71224bce56ac1337c/paper/estimate.bib)
and an independent bibliographic record. The adapted citation identifies the classical
monotonicity method; no numerical theorem locator or verbatim equivalence to the original
statement is claimed. [The nonlinear inverse guide](NONLINEAR_INVERSES.md) states the formal
assumptions and proof dependencies.

## Ported cyclic-monotonicity arguments

The [math-convex-analysis cyclic-monotonicity module](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/CyclicMonotone.lean)
at the same exact revision was read in full. Its basic cycle, chain-supremum, and
envelope-gradient uniqueness arguments were adapted to the existing `SetValuedOperator`,
`subdifferentialOn`, proximal attainment, and Moreau-envelope interfaces. The source
notices, authors, license, exact revision, and modification notes are retained in the
ported files. No separate upstream operator or subdifferential definitions were imported.
The local real-epigraph intersection proof and Moreau epigraph-recovery argument supply the
effective-domain bridges without adding that project's extended-real convex-function library.

The original pin remains v4.37.0-rc2; only the selected adapted arguments are built on
v4.34.1 and covered by the repository's semantic audit. No whole-project compatibility is
claimed. [The Rockafellar guide](ROCKAFELLAR.md) states the formal scope and assumptions.

## Ported affine separation and Fenchel duality

Selected epigraph-interior, nonvertical-separation, and sandwich arguments were read from
`ConvexAnalysis/Basic.lean`, `SubgradientExistence.lean`, and `SumRule.lean` at the same exact
revision `2b5509fe205cf49a95efe7923a92336dd9cae091`. The dual-attainment proof in
`ConvexAnalysis/FenchelRockafellar.lean` was also inspected. The adapted local files retain
source notices, authors, licenses, exact revisions, and modification notes.

The port uses real-valued effective domains and continuous dual functionals. This removes
the need for Riesz representation and completeness in the affine sandwich and dual-attainment
theorems. Riesz representation is used only for the existing Hilbert-space graph formulations.
No additional upstream definitions or dependencies were imported. The whole v4.37.0-rc2
project is not a claimed compatible build; the local v4.34.1 proofs are checked by the
standard build and semantic axiom audit. [The Fenchel guide](FENCHEL_DUALITY.md) states the
qualification and the precise generality of each interface.

## Ported maximal monotone sum proof

The regularization proof of `IsMaximalMonotone.add_of_submodule`, its vector uniform
boundedness argument, and its elementary domain-qualification corollaries were read from
[ConvexAnalysis/MonotoneSum.lean](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/MonotoneSum.lean)
at exact revision `2b5509fe205cf49a95efe7923a92336dd9cae091`. The local port retains the
Apache-2.0 notices, authors, exact source revision, and modification notes.

The port uses existing graph addition, Minty canonical resolvents, the existing Yosida field,
and the established weak-space/reflexivity calculus. It adds the missing Yosida estimates and
strong–weak graph-limit interface rather than importing another operator library. Only these
selected arguments are ported to v4.34.1; the full v4.37.0-rc2 project and its separate
generalized-interior definitions are not dependencies. The regular semantic audit covers the
ported proof and all its auxiliary declarations. [The sum guide](MONOTONE_SUMS.md) states the
closed-subspace qualification directly and gives the tested scope.

## Ported measurable selection and representation

The [TauCeti selection module](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/MeasurableSpace/Selection.lean)
at exact revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` was read in full, together with
its toolchain (`v4.36.0`) and Apache-2.0 license. Its KRN successive-approximation proof and
sigma-compact jointly continuous selection application were adapted to the local
correspondence namespace on Lean/mathlib v4.34.1. The source notices, author attribution,
exact revision, and modification notice are retained. The whole newer project was not
added as a dependency or claimed compatible with this build.

The Castaing portion of
[formal-papers MeasurableSelection](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/MeasureTheory/Constructions/MeasurableSelection.lean)
and the full
[CaratheodorySelection module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/MeasureTheory/Constructions/CaratheodorySelection.lean)
were read at exact revision `6fbdced1be1cb1154052f19f5ca64052e32dc819`. The root Apache-2.0
license and v4.36.0 toolchain were checked. Its manifest also pins the TauCeti revision
above. Only selected adapted proofs were ported; the full v4.36.0 project was not built or
added as a dependency. The earlier part of the measurable-selection module was inspected
for its interface inventory; it was not adopted as another multifunction library.

The local port uses one Effros predicate, the existing correspondence namespace, and the
existing Berge value and optimizer definitions. It does not import duplicate multifunction,
selection, root-selection, or Caratheodory predicates. The compact maximum proof replaces
the source's root-selection library with measurable equal-value tests on compact restrictions.
All ported proofs and auxiliaries are included in the repository's standard axiom audit.
[The measurable-selection guide](MEASURABLE_SELECTION.md) states the exact scope, including
the fixed compact constraint in the Caratheodory application and the explicit attainment
hypothesis of the separate sigma-compact application.

The subsequent varying-constraint maximum theorem, closed compact-fiber restriction
calculus, and measurable graph theorem are local extensions using the already ported KRN
and Castaing results and pinned mathlib's Caratheodory joint-measurability theorem. They
introduce no new dependency, correspondence definition, or alternate optimizer or value.

## Ported integrable-selection calculus

The [TauCeti selection-expectation module](https://github.com/TauCetiProject/TauCeti/blob/414a5ac22febf8b4613e50bf57ea1d1e7caa7175/TauCeti/Probability/RandomClosedSet/SelectionExpectation.lean)
at exact revision `414a5ac22febf8b4613e50bf57ea1d1e7caa7175` was read in full, together with
its Apache-2.0 license and v4.37.0-rc2 toolchain. This file is absent at the earlier adopted
KRN revision. It develops integrable-selection calculus, integrable bounds, and the closure
of the set of selection integrals. That closure-based definition does not by itself prove
closedness of the raw Aumann integral, and this file does not construct an integrable
selection from Effros measurability.

Selected selection, decomposability, convexity, norm-bound, and constant-set arguments are
ported to v4.34.1 with the source notices, author attribution, exact revision, and modification
notes retained. The local `aumannIntegral` is the raw image of integrable almost-sure
selections under Bochner integration. Closure is written explicitly in the compact-closure
and closure-of-constant-set results. The source's support-function library and closed
selection-expectation definition are not imported, and the full newer project is not added
as a dependency or claimed compatible with this build.

The port adapts the newer norm-lemma names to the pinned versions. Null measurable
decomposability is preserved by passing to a measurable representative of the event.
The norm-envelope measurability and scalar-bound equivalence, KRN construction of actual
integrable selections, exact raw Dirac/singleton/interval formulas, and attained linear
interchange are local extensions using the already proved selection and measurable compact
optimization interfaces. All new proofs and auxiliaries are included in the standard
axiom audit. [The Aumann guide](AUMANN_INTEGRALS.md) states the exact scope of the subsequent
raw closedness, weak compactness, and subsequent finite-dimensional nonatomic purification.

## Raw Aumann weak compactness

The new finite-measure Hilbert proof is a local extension, rather than a port of a
closure-based selection expectation. It reuses pinned mathlib's `Lp`, almost-everywhere
subsequences from convergence in measure, Holder pairing, and `L²` inner-product structure,
together with the existing local weak-space/reflexivity calculus. The feasible `L²` set is
proved closed, convex, and bounded by an `L²` scalar envelope. Its continuous integral image
is weakly compact and consequently norm closed. Uniform-bound and finite-dimensional norm
compactness corollaries reuse that proof. No alternate integral, weak-space definition,
reflexivity predicate, or dependency is added. The earlier closure-based upstream definition
is not used as evidence for this raw closedness theorem.

The subsequent `AumannCompactL1` extension is also a local proof using existing pinned
mathlib interfaces. An integrable scalar envelope has a measurable representative whose
norm defines a finite density measure. Exact Bochner integrability and integration formulas
for `withDensity` identify the raw integral with that of inversely rescaled fibers under
the finite measure. The new fibers have norm at most one almost everywhere for that measure.
Where the density vanishes, the norm bound forces every original selection to vanish.
An existing feasible selection supplies zero membership there; if no selection exists, the
original raw integral is empty. This covers arbitrary source measures without assuming
equivalent measures, strictly positive densities, or a supplied selector. No external port,
dependency update, target separability, or correspondence measurability is added. Extensions
to more general infinite-dimensional targets under suitable hypotheses remain. The local
`AumannFiniteDimensional` extension transports the existing raw integral through continuous
linear equivalences and derives compactness for arbitrary finite-dimensional real normed
targets, without imposing an inner product on the original target.

## Intrinsic atomlessness and finite splitting

The [econlib Sierpinski module](https://github.com/geometrikz/econlib/blob/6d02511a60620f08e4a9e0c7ecd5ce96f3be3313/EconLean/Foundations/Measure/Sierpinski.lean)
at exact revision `6d02511a60620f08e4a9e0c7ecd5ce96f3be3313` was read in full (348 lines),
along with its Apache-2.0 license and v4.36.0 toolchain. The root has no separate NOTICE file.
Selected greedy-exhaustion proofs of exact intermediate masses, finite small-mass partitions,
finite-sum stability, and preservation under absolute continuity are adapted to the pinned
v4.34.1. In particular, evaluation of finite measure sums uses the existing measure-specific
API rather than the newer generic function-like sum API. Source paths, revision, license,
and modification notes are retained in the local module and bibliography.

The local interface uses one intrinsic `MeasureTheory.IsAtomless` class. Null singleton
and restriction results, and the outer-regular Lindelof-space bridge, are local extensions.
Lebesgue atomlessness follows from the bridge and existing regularity; no atomlessness
axiom or supplied exact-mass selector is introduced. Neither econlib nor a newer mathlib is
added as a dependency.

## Lyapunov vector splitting and nonatomic Aumann convexity

The [econlib Lyapunov module](https://github.com/geometrikz/econlib/blob/6d02511a60620f08e4a9e0c7ecd5ce96f3be3313/EconLean/Foundations/Measure/Lyapunov.lean)
at the same exact revision was read in full (374 lines). Its finite rounding argument and
limit construction prove simultaneous proportional splitting of finite families of finite
nonnegative atomless measures and convexity of their range. The local port reuses the shared
`IsAtomless` and Sierpinski interfaces, keeps rounding auxiliaries private, states the range
directly, and uses the pinned measure-specific finite-sum API. Public theorems require only
`Finite` index types; an enumeration is chosen inside the proof. The source's stated
limitations are preserved: this argument does not establish range compactness or general
measurable-weight purification.

Signed-integrand splitting through positive/negative density measures, extension to arbitrary
finite-dimensional real normed targets through continuous linear coordinates, and convexity
of the signed integral range are local extensions. Gluing two actual selections then proves
nonatomic convexity of the existing raw Aumann integral for arbitrary fibers. A finite
constant-fiber formula uses existing convex-hull and integral bounds. No new integral,
correspondence, or atomlessness definition is introduced.

## Measurable-weight Lyapunov splitting and partitions

The [PaperLib Aumann–Lyapunov module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/MeasureTheory/Integral/AumannLyapunov.lean)
at exact revision `6fbdced1be1cb1154052f19f5ca64052e32dc819` was read in full (1055 lines).
It uses Lean v4.36.0 and the previously audited Apache-2.0 project license. Its
measurable-weight splitting proof uses newer `L¹` dual-representation interfaces, and its
convex-hull purification proof additionally uses a larger measurable-projection dependency.

Selected positive-subset and finite-kernel perturbation arguments are adapted, with the
source path, revision, license, and modification notes retained. The local proof applies
the existing scalar `L²` constraint closedness, convexity, and boundedness results, existing
weak-space/reflexivity calculus, and pinned mathlib Holder pairing and Krein–Milman. This
constructs a binary extreme weight without importing the newer `L¹` dual representation.
A local norm-density reduction proves the general `L¹` result, with zero-density regions
handled explicitly. A finite-family wrapper preserves all integrals in one event.

The selected finite simplex-partition induction is then ported to the shared intrinsic
atomlessness and weighted splitting interfaces. A local finite-type wrapper gives an
everywhere disjoint partition with all cross integral identities and its actual glued
integral. It does not assume a partition or a selector. No alternate weak topology,
reflexivity, integral, or correspondence definition is introduced, and the Lean/mathlib
v4.34.1 dependencies are unchanged.

## Moving-fiber Richter–Aumann purification

The same fully audited PaperLib file supplies the selected fixed-cardinality Caratheodory
padding argument and finite-partition gluing argument. The local modules retain their
exact source, revision, license, and modification notes. Its measurable-projection modules
are not imported: a local measurable Berge construction chooses decompositions by
minimizing representation error over the existing abstract simplex's weight range and a
finite power of the compact fiber. Castaing representations provide Effros measurability
of binary and finite products. Continuous weighted sums also give compactness of convex
hulls of arbitrary compact sets in finite-dimensional real normed targets; the pinned
mathlib previously supplied only the finite-set form.

Almost-sure closed bounded fibers are repaired to everywhere nonempty compact fibers on
a measurable event defined by their closure, nonemptiness, and extended norm envelope.
This handles empty or unbounded exceptional null fibers without completing the source
measure. Measurable decompositions and the already proved Lyapunov partition theorem
construct an actual original-fiber selection preserving the vector integral. The result is
convex-hull invariance of the existing raw Aumann integral, and compactness and closedness
for measurable nonconvex integrably bounded finite-dimensional fibers over finite atomless
measures. Two-point fibers identify indefinite vector integral ranges with actual raw
integrals and give their compactness as well as convexity. A further local argument
constructs the finite sum of any finite atomless measure family as a dominating measure.
Pinned mathlib's Radon–Nikodym representation gives integrable component densities and
identifies their vector integral range with the component mass range, proving compactness
without a supplied density, common measure, or nonempty index type.
No alternate selection, integral,
correspondence, simplex, weak topology, or reflexivity definition is introduced. All local
results and auxiliaries are included in the standard-axiom audit; the dependency pins remain
unchanged. Further infinite-dimensional purification is not claimed.

## Clarke generalized gradients and nonsmooth mean values

The [PaperLib Clarke calculus module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/ClarkeCalculus.lean)
at the same exact revision was read in full (1013 lines), with the previously audited
Apache-2.0 license and Lean v4.36.0 toolchain. The pinned v4.34.1 mathlib already has the
required extended-real upper-limit algebra and sublinear Hahn–Banach extension theorem.
Selected proofs of local Lipschitz calculus, Clarke directional derivatives and dual
gradients, attained support witnesses, Fermat and scalar rules, strict derivative collapse,
Lebourg's mean value theorem, and norm/cusp witnesses are ported with source path, revision,
license, and modification notes retained.

The source's normal-cone dependency is replaced by the separately audited local port below.
Its regular-to-Clarke bridge uses that shared regular subdifferential. The source's separate
convex-subdifferential definition is not copied: the local convex agreement theorem states
the existing global dual inequality directly, then identifies
the existing Hilbert `subdifferentialOn` graph through `innerSL`. The pointwise Lipschitz
predicates bridge mathlib's existing `LipschitzOnWith` and `LocallyLipschitz` interfaces.
Weak-star compactness is a local extension using the existing mathlib `WeakDual` topology
and Banach–Alaoglu. No completeness or finite-dimensional restriction is added.

A second, older `PaperLib/Analysis/Variational/ClarkeCalculus.lean` implementation remains
an audit candidate: only its declaration/import inventory was inspected, and its alternative
real-valued Clarke primitive is not introduced. General Clarke sum/chain rules, parameter
semicontinuity, generalized Jacobians, and limiting-subdifferential connections remain.
All local declarations and
auxiliaries are included in the standard-axiom audit, with dependency pins unchanged.

## Regular subgradients and norm-limiting normal geometry

The [PaperLib normal-cone module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/NormalCone.lean)
at the same revision was read in full (910 lines), under the already audited Apache-2.0
license and Lean v4.36.0 toolchain. Selected proofs port to pinned v4.34.1: regular and
norm-limiting normal structure, polarity against mathlib's existing contingent cone,
open and convex normal regularity, extended-real regular subgradient Fermat/sum/smooth
perturbation calculus, epigraph-normal equivalence, and the closed coordinate-axes example
with nonconvex limiting normals. The source path, revision, license, and modification notes
are retained. The definition uses norm limits of actual regular normals, not weak-star
limits or an assumed limiting-normal certificate.

The source's separate evaluation pairing and TauCeti convex subdifferential are not copied.
Convex epigraph agreement is stated as the global dual inequality. Local bridges identify
the existing dual normal cone at feasible convex points and the existing Hilbert
`subdifferentialOn` graph for arbitrary convex effective domains, including infeasibility
outside the domain. No continuity, closedness, completeness, or nonempty-domain hypothesis
is added to that subdifferential bridge. Regular-to-Clarke inclusion and the concave cusp's
empty regular subdifferential use selected proofs from the already audited Clarke module.

Weak-star limiting normals and limiting subdifferentials are not inferred from the norm-
limiting normal construction. Those extensions and further generalized tangent/normal
calculus remain. All local declarations and auxiliaries enter the standard-axiom audit,
and dependency pins remain unchanged.

## Convex block regularity and fresh-epoch foundations

The [restart source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/CoordinateDescent/RestartedDescent.lean)
was read in full (975 lines; blob `43ed18bba90482aa1a8fe821e8654adea2105d92`).
Its block-to-global regularity argument is adapted through finite Jensen and the
existing smooth convex interpolation theorem. A numerical upper bound `Lᵢ ≤ B`
replaces the source's maximum-block constant object; standard `PiLp` coordinates
replace its orthogonal block family and weighted-space objects. The already ported
slice-model proof is moved from a private convergence helper to the reusable
operator module and remains the single proof used by actual coordinate descent.

The fully inspected product-sampling source also supplies the selected multi-step
fresh-epoch proof. `Fin.append` splits the finite history, `Fin.prod_univ_add` splits
its probability weights, and the existing finite-prefix integral gives both the
nonidentical averaging formula and its IID nested-expectation specialization. The
local version uses arbitrary finite sample types, ordinary shifted indices, and the
existing infinite product measure, including zero-length epochs.

Coupled-gradient sharp-constant and nonconvex failure regressions check the regularity
bridge. Fresh-versus-reused draws and a nonidentical deterministic offset check the
sampling formulas. These foundations are reused by actual restarted trajectories
and schedule rates. Apache-2.0 source attribution is retained,
and toolchain and dependency pins remain unchanged.

## Constructed universal coordinate restart schedule

The selected universal-schedule argument from the same fully inspected restart source
is now applied to a constructed ruler schedule. The source takes bucket counts as
hypotheses about an unspecified schedule. The local
`coordinateRestartPeriod K₀ r = 2^(padicValNat 2 (r+1)) K₀` instead derives them from
mathlib's existing natural valuation and `Nat.card_multiples`. Exact valuation buckets
are differences of nested divisibility filters. No new bit-counting, valuation, path,
or cumulative-work object is introduced.

The raw sum of actual epoch lengths equals `(p+2) 2^p K₀/2` after `2^p` epochs.
The shared actual restart product theorem gives expected halving per counted long
epoch, and the constructed schedule supplies at least `2^(p-i)` such epochs after
the sufficient phase. A positive base period always admits a constructed sufficient
phase, while the actual schedule itself uses no PL modulus or successful period.
All assumptions on derivatives, convexity, block regularity, PL and completeness are
unchanged from the actual restart theorem.

The tests check concrete periods and work, failure of the count without its phase
constraint, exact three-draw/two-epoch expectation, and the eventual-rate construction.
Apache-2.0 attribution and the exact source revision remain in the modules; dependency
and toolchain pins are unchanged.

## Constructed PL minima and sharp distance growth

The [gradient-dominance source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/CoordinateDescent/GradientDominance.lean)
was read in full (444 lines; blob `26baf85273eadf3830a95d8fbeb4503d74f7a230`).
Selected proof arguments now use the existing actual `gradientStep`,
`IsPolyakLojasiewicz`, derivative calculus, and PL objective-rate theorem. The source's
parallel smoothness and quadratic-growth predicates and projection objects were not
copied. Apache-2.0 attribution and its exact revision are retained.

The [PL guide](PL_QUADRATIC_GROWTH.md) records the scope: actual finite-length
minimizing paths and sharp metric quadratic growth on real Hilbert spaces without
convexity; constructed closest minima when convex or finite-dimensional; and the
convex converse without completeness, gradient Lipschitzness, or a closest-point
witness. Existing metric projection and mathlib closed-set nearest-point APIs supply
attainment at their respective scopes. No desired distance bound or minimizer
existence is assumed in the forward direction.

Regressions use a proved nonconvex sinusoidal PL objective with a nonterminating actual
path, a flat minimum line preserving its inactive coordinate, an arbitrary incomplete
inner-product-space converse, and failure of every positive PL modulus for a quartic
at its true floor. Actual accelerated restart schedules remain separate unfinished
work. Toolchain and dependency pins remain unchanged.

## Norm-limiting subdifferentials

The [PaperLib limiting-subdifferential module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/LimitingSubdiff.lean)
at the same exact revision was read in full (1001 lines) before selecting the core proofs.
Its project uses Lean v4.36.0 and Apache-2.0. The port retains the PaperLib copyright and
license notice, exact source revision, and modification notes; Lean/mathlib v4.34.1 and
the shared manifest remain unchanged.

The port constructs norm-limiting subgradients from the existing regular subdifferential,
with finite base values and energy convergence. It proves energy-closed graphs, closed
values, Fermat rules, separable product inclusions, exact linear-homeomorphism pullbacks,
indicator-normal identifications, and C¹ perturbation/singleton rules. A further local proof
passes convex supporting inequalities to the limit, giving limiting–regular equality and
the existing Hilbert effective-domain subdifferential bridge without lower semicontinuity.

The source's characteristic indicator is replaced by the existing standard `Set.indicator`
on the complement with value infinity. The shared normal cones are reused. The larger
InfimalConvolution/Fenchel duality dependency is omitted. The independent KL slice is now
selected separately below; the existing trajectory theorem retains its interface.
No claim identifies the norm-sequential construction with general weak-star limiting
subdifferentials. Finite-jump, nonclosed-boundary, nonconvex-indicator, empty-product, and
nonisometric-pullback regressions exercise these distinctions.

## Exact separable subgradient calculus

The [PaperLib separable-calculus module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/SeparablePi.lean)
was read in full (445 lines) at the same exact Apache-2.0 revision before selecting eight
regular/limiting factorizations and stationarity results. The local module retains the
copyright, license, revision, and modification notice and compiles on unchanged v4.34.1.

The selected proofs use the existing finite-product inclusions, continuous-linear-equivalence
pullbacks, regular and norm-limiting subdifferentials, mathlib PiLp equivalences, Riesz duality,
and gradients. Regular factorization retains finiteness of every base coordinate; limiting
factorization retains continuity of real summands. Smooth stationarity retains C¹ or its
explicit neighborhood differentiability and derivative-continuity hypotheses. The upstream
Fenchel-subdifferential/evaluation-pairing implementations are omitted. Exact dual-box,
PiLp 1, and coupled smooth-perturbation tests exercise the resulting interfaces.

## Weak-star Clarke graphs and limiting inclusion

The [PaperLib generalized-Jacobian module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/ClarkeJacobian.lean)
was read in full (1191 lines). Its scalar sequential graph proof is selected and strengthened:
the local proof keeps bounds in `EReal`, removes local Lipschitz continuity, admits arbitrary
nontrivial filters and eventual membership, and replaces dual norm convergence by pointwise
convergence. This proves a weak-star closed graph for every real function in the existing
extended Clarke model on real seminormed spaces.

Local extensions include the shared norm-limiting-to-Clarke inclusion without local
Lipschitz continuity, the resulting Lipschitz norm bound, and the exact limiting subgradient
unit ball for the norm at zero. An infinite-dimensional ℓ¹ sequence has weak-star limit zero
and constant dual norm one; a square-root norm also tests the graph beyond locally Lipschitz
functions. The project license, source revision, modification notes, existing dual types,
and pinned v4.34.1 are retained. No Rademacher, generalized-Jacobian, Goldstein, matrix, or
Frobenius implementation is imported in this selection.

## Clarke sum, maximum, and parameter calculus

The [Banach Clarke module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/BanachClarke.lean)
(1472 lines) and [weak-star cone module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/WeakStarCone.lean)
(1147 lines) were read in full at the same exact Apache-2.0 revision. The selected port
retains source notices and compiles on unchanged Lean/mathlib v4.34.1.

The initial selection includes joint directional upper semicontinuity, local Lipschitz combinators, sum and finite-sum
decompositions, finite-maximum active weights, and evaluation separation are selected.
The shared Clarke primitives and existing weak-dual compactness are reused. Strict
separation is stated directly on mathlib's `WeakDual`, using its weak representation theorem;
no weak-star closure or conic-hull definitions are copied. The compact finite weight set
is identified with the image of the existing abstract standard simplex. That selection introduces no tangent/normal definitions; the subsequent guarded geometry
port below reuses it. No Minkowski–Weyl, Farkas, or newer project dependency is imported.

A local extension proves upper hemicontinuity from a closed graph and a common local compact
bound, using a compact tube on arbitrary topological spaces. The earlier weak-star Clarke
graph and an actual local dual ball then give weak-star upper hemicontinuity under local
Lipschitz continuity, without reflexivity, finite dimension, completeness, or sequential
compactness assumptions. Regressions check strict sum inclusion, constructed attaining
gradients, inactive weights, and failure of continuity and lower hemicontinuity at a cusp.

## Contingent and guarded Clarke geometry

The [tangent calculus source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/TangentConeCalculus.lean)
(896 lines) and [inner tangent source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/InnerTangentCone.lean)
(899 lines) were read in full at the same exact revision. The project Apache-2.0 license,
explicit source notices where supplied, provenance, and modification notes are retained.
The newer source's moved continuous-linear-equivalence import is adapted to pinned v4.34.1.

The contingent calculus uses mathlib's existing `posTangentConeAt` abbreviation, which is
exactly `tangentConeAt ℝ≥0`; no new contingent object is defined. Product projection is proved
directly, so the source's TauCeti dependency is unnecessary. Selected inner-tangent approximation
constructs contingent witnesses directly from a vanishing distance ratio; no adjacent cone or
second-order tangent primitive is copied. The guarded distance Clarke tangent and dual normal
from the fully audited Banach Clarke source use the shared derivative, direct pairing inequalities,
and the constructed sum rule. No alternate polar or weak-star closure object is introduced.

The port includes convex agreement, stable feasible chord descent, weak-star closed normal
values, exact distance penalization for constrained local minima, and dropping strictly inactive
inequalities. A local extension includes regular normals in Clarke normals through existing
contingent polarity and supplies the bridge to the canonical convex dual normal. Regression
witnesses cover finite boxes and a qualified diagonal intersection, dyadic-gap strict inclusion,
empty and exterior guards, outward signs, and genuinely nonsmooth stationarity with nonzero
constructed witnesses. The further Slater selection proves the Hiriart-Urruty normal-intersection
inclusion on an arbitrary base set. Strict tangent descent bounds multipliers locally to prove
weak-star closedness of the normal sum; closedness is not supplied. Evaluation separation and
bipolar inequalities reuse existing types without copying alternate polar or closure objects.
A local extension constructs complementary KKT witnesses from a constrained minimum, imposing
Slater only on active inequalities. Linear-active, constant-inactive, and smooth-square negative
regressions test the qualification. Weak-star limiting normal coincidence is not claimed.


The finite-family KKT extension is a local composition of the selected active finite-maximum
calculus and the constructed one-inequality KKT theorem. It exposes the active-branch strict
descent consequence of the already audited maximum bound, constructs every branch multiplier
and gradient, and handles empty families directly by constrained Fermat. A strict-derivative
bridge targets the existing KKT and Lagrangian VI interfaces on a convex base set. No alternate
KKT primitive or new foreign dependency is introduced. Opposite-sign inactive descent and
empty-type regressions test the exact scope.


## Clarke chain calculus

The [scalar chain source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/VariationalAnalysis/ScalarChainRule.lean)
(696 lines) and [contact-integral source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Variational/ClarkeIntegral/Contact.lean)
(885 lines) were read in full at the same exact Apache-2.0 revision. The selected scalar-outer
proofs preserve source notices and use the shared pointwise local Lipschitz predicate and
extended-real derivative on unchanged Lean/mathlib v4.34.1. The linear-inner bound is stated
for arbitrary real functions in extended reals, removing the global Lipschitz/boundedness
conditions needed by the source's real-valued upper limit. No contact-integral, orthogonal
splitting, penalty, or alternate Hilbert subdifferential primitive is imported.

The earlier fully audited generalized-Jacobian source gives a finite-dimensional strict-outer
rule; the local strict-vector-inner extension is proved directly on real normed spaces using
two-point linearization, weak-star compact outer-gradient images, evaluation separation, and
actual directional attainers. It constructs an actual outer gradient witness without finite
dimension, completeness, or reflexivity. Exact linear-equivalence transport also retains
arbitrary real outer functions and infinite directional values. Regression tests distinguish
strict chain inclusion and the necessary outer Lipschitz hypothesis, and exercise an
infinite-dimensional inner map and negative/zero scalar outer derivatives.

## Intrinsic subdifferential KL and compact uniformization

The [PaperLib desingularizer source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/GradientFlow/KurdykaLojasiewicz/Basic.lean)
was read in full (531 lines), and the already audited 1001-line limiting-subdifferential
source was revisited at the same exact Apache-2.0 revision. Only the independent
`DesingularizingDefs` section of the former and `SubdiffKL` section of the latter are
selected. Source copyright, license, revision, and modification notices are retained.

One local `IsDesingularizingOn` interface replaces the source namespace dependency.
The existing norm-limiting subdifferential is reused; no metric slope, alternate convex
subgradient, or new topology is defined. Both infinity guards and the nonempty compact-set
hypothesis are retained. The selected proofs construct the spatial radius, energy horizon,
and summed desingularizer from a finite cover, and rescale desingularizers for exact
continuous-linear-equivalence invariance. The metric-slope/Ekeland dependency graph remains
unaudited and is not imported.

Local extensions construct actual norm subgradients through existing Hahn–Banach,
prove their KL property on any real normed space, and connect local KL to the unchanged
finite-length theorem through actual relative-error subgradients. A compact-attraction
Cauchy lemma constructs an actual limit without ambient completeness. Energy-preserving
graph closure proves criticality. Regression tests use infinite-dimensional norm witnesses,
disconnected level sets, rejected infinite energies and exponent endpoints, and an infinite
positive-gap geometric quadratic descent. No toolchain or dependency revision changes.

## KL exponent rates with standard relative error

The [discrete KL rate source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/FirstOrder/DiscreteKLRate.lean)
was read in full (1201 lines) at the same exact Apache-2.0
revision before selecting the independent inverse-power mean-value argument and rate
witness estimates. Source notices, license, revision, and modification notes are retained.
The foreign trust-region, exponent, and Q/R-linear predicate dependencies are omitted;
the scalar proofs use pinned mathlib calculus and the existing affine recurrence API.

The source subgradient bridge bounds the current gradient by the forward step. The local
development preserves the standard convention already used by the library: the gradient
at the new iterate is bounded by the preceding step. Its objective recurrence therefore
uses the new value. A new two-case inverse-power increment proves the implicit polynomial
bound without strengthening that recurrence. Explicit positive constants and tail starts
are constructed in all three exponent regimes.

The existing finite-length proof now exposes its two-step estimate without changing its
public theorem statement. Finite telescoping gives a quantitative distance-to-limit bound.
Pointwise power KL at the points of an attracting compact constant finite level set reuses
the existing intrinsic convergence theorem to construct a critical limit; only then is its
local power inequality used for rates. No supplied limit is relabeled as an existence result.
Actual norm, quadratic, and quartic gradient witnesses, an infinite positive-gap quartic
path, and rejection of every geometric envelope test the resulting interfaces. No metric
slope, alternate subdifferential, new toolchain, or external dependency is introduced.


## Constructed nonconvex proximal minimizers and backtracking

The [proximal-alternating foundation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/Nonconvex/ProximalAlternating/Basic.lean)
was read in full (757 lines; blob `517157bc0077edcc8b473d39470a22775b55211d`) at the same
exact Apache-2.0 revision before adapting its proximal optimality, compact minimizer, and
small-step Armijo arguments. Source notices and modification notes are retained in the
proximal foundation. The foreign `TauCeti.Analysis.GradientFlow.MoreauYosida.Basic` dependency was not audited or
imported. The port uses the existing `Prox.proximalPoints`, shared regular and norm-limiting
subdifferentials, mathlib lower-semicontinuity and compact-minimum APIs, and the existing
smooth descent lemma. No parallel proximal or subgradient definition is introduced.

Existence is proved on proper normed groups with an extended-real proper lower-semicontinuous
real-bounded-below objective; the effective domain need not be closed. Regular optimality,
extended-real sufficient decrease, and actual composite subgradient residuals hold on any
real inner product space without completeness or convexity. Every real conversion is guarded
by finite values; an infinite initial nonsmooth value is retained.

On proper real inner product spaces the accepted-step theorem constructs every proximal trial
and uses `Nat.find` for the first accepted trial. Its uniform positive stepsize estimate covers
a zero Lipschitz constant without division by zero. Actual smooth derivatives and a globally
Lipschitz gradient give uniform descent and relative error, and iteration constructs an actual
infinite path with accepted indices and subgradient witnesses. Neither trial points nor a
trajectory are hypotheses. Regression proofs cover nonunique fibers, a stationary point
outside its proximal fiber, a nonclosed barrier domain with an infinite initial value, forced
backtracking reductions, and empty fibers without parameter positivity or a real lower bound.
This is the one-block proximal-gradient construction; two-block alternating minimization and
its convergence remain separate work. Lean, mathlib, and dependency pins are unchanged.


## Compact cluster levels and constructed proximal KL convergence

The abstract KL portion of the same fully read proximal-alternating source was selected
for its monotone-energy/cluster-subsequence argument. The adaptation reuses the existing
`trajectoryLimitSet`, scalar descent, and intrinsic KL convergence interfaces. Eventual
compact containment replaces finite-dimensional boundedness. Common finite cluster energy,
criticality of every cluster point, finite length, and an actual whole-sequence limit are
constructed without ambient completeness. Finite matching energies along convergent
subsequences remain an explicit assumption of this generic bridge. Metric distance
attraction is proved along arbitrary filters from the existing neighborhood attraction
result, rather than introducing a second cluster-set object or extracting more sequences.

The actual proximal-gradient specialization then derives that subsequence energy condition.
A compact initial composite sublevel contains the constructed path and supplies a finite
lower energy bound. Descent makes steps vanish. Proximal minimization compares each new
value with its finite cluster point, and the uniform inverse-stepsize bound makes the
comparison error tend to zero. Lower semicontinuity supplies the reverse bound. Thus the
nonsmooth term may be discontinuous. The constructed relative-error subgradients are shifted
by one iterate so no initial subgradient is assumed. A finite start and local KL only at
critical points construct an accepted path, finite length, matching energy convergence,
and a critical limit in the initial sublevel. Regressions include a noncritical norm start,
a disconnected infinite-off-domain penalty, a quadratic trajectory without supplied energy
limit or cluster level, and attraction along a neighborhood filter. This remains a
one-block proximal-gradient specialization; no two-block alternating theorem is claimed.


## Actual two-block proximal alternating minimization

Before extending the algorithms, the connected GitHub provider fetched the pinned
`Nonconvex/BlockSurrogate/KLDescent.lean` (blob `1f37e1c8e008b36172a814830db23034be4d8ea4`),
`FirstOrder/AlternatingMinimization/Basic.lean` (blob `7bb8a6d358d571a1bae48bc29d8870a9f4b22d40`),
and `FirstOrder/BlockAlternating.lean` (blob `93cacec6135cd86270ea11a0c35baa78bdb28439`)
from `PaperLib/Optimization` at revision `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
Their headers and declaration inventories describe auxiliary-step abstract KL descent,
ordinary two-block minimization, and strongly convex nonsmooth alternating theory,
respectively. These files were not ported; this header-level review is not a full proof
audit of them or their foreign dependencies. The previously fully audited abstract
proximal-alternating source supplies the compact KL foundation already reused locally.

The new algorithm proofs assemble existing local proximal existence, regular smooth
perturbations, product subgradients, and compact KL convergence. Both blocks minimize the
full extended-real objective slice with a positive quadratic penalty, and the second uses
the new first coordinate. No parallel proximal definition or Hilbert product metric is
introduced. The ordinary product max norm gives sufficient decrease with
`min(alpha^-1,beta^-1)/2`. Composite residuals construct actual dual witnesses, including
the first-partial cross correction caused by the second update. Only a uniform bound on
that cross change is used; no global Lipschitz bound on the entire coupling gradient is
assumed. A compact initial sublevel and local KL at critical points construct finite
length and a critical limit. The two minimization comparisons and lower semicontinuity
derive subsequence energy continuity for discontinuous nonsmooth terms.

The original framework is cited as Attouch--Bolte--Redont--Soubeyran (2010), DOI
`10.1287/moor.1100.0449`; its bibliographic details were cross-checked against the pinned
proximal-alternating source's references and GitHub annotations. The scope here is two
proper real inner product blocks, positive constant parameters, and the explicit
cross-derivative bound. Generic minimizer construction needs only proper normed groups.
A coupled quadratic constructs the exact first pair, actual power KL data, and convergence
from a noncritical start. A second regression proves a disconnected effective domain is
nonconvex and constructs its path and critical limit from lower-semicontinuous
infinite-off-domain penalties. The taxonomy gains the explicit `proximalAlternating`
algorithm key, with a stable-key regression. The toolchain and dependencies are unchanged.


## Constructed exact block-coordinate paths and critical cluster sets

The [ordinary alternating-minimization source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/FirstOrder/AlternatingMinimization/Basic.lean)
was subsequently read in full (802 original lines; blob
`7bb8a6d358d571a1bae48bc29d8870a9f4b22d40`). It imports only mathlib calculus, gradients,
product geometry, local extrema, and specific limits. Its actual greedy rollout assumes
slice-minimum witnesses globally. Its cluster proof assumes compactness of every sublevel
and existence/uniqueness of minima in both blocks. The local adaptation retains Apache-2.0
notices and the exact revision, and does not claim that the entire foreign module was
built as a dependency.

Both exact block minima are now constructed from one compact initial sublevel and joint
lower semicontinuity on Hausdorff topological blocks. A compact fixed-coordinate fiber
attains its minimum, and outside-sublevel competitors have larger value. Iterating the
constructed sublevel map supplies an actual path; no global slice-attainment hypothesis
or optimizer selection is supplied. The existing `IsMinOn` and `trajectoryLimitSet` are
reused. No new minimum, proximal, or cluster-set object is introduced.

The selected cluster proof uses only one midpoint subsequence. First-block uniqueness at
the cluster point identifies its first coordinate. Passing second-block inequalities to
the limit then gives column optimality directly, without the source's second compact
extraction or second-block uniqueness. Ordinary real normed-product Fermat calculus gives
full derivative zero. One compact initial sublevel constructs a nonempty compact critical
limit set, without finite dimension or ambient completeness. Critical uniqueness in that
sublevel constructs a whole-sequence limit through the pinned mathlib compact
unique-cluster theorem; a limit or critical point is not supplied.

Regressions construct the first pair and critical limit for `x^2-x*y+y^2` from `(0,2)`.
A two-well quartic has a compact initial two-point sublevel and an actual oscillating exact
coordinate path with constant energy and no limit. The explicit `blockCoordinate` taxonomy
key has a stable-key regression. The roadmap marks this two-block slice Partial, retaining
general finite-block cycles, nonsmooth extensions, and rates as outstanding work. The
Lean/mathlib and dependency pins are unchanged.

## Constructed heterogeneous finite cycles and nonsmooth stationarity

The [finite nonsmooth cyclic-descent source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/BlockCoordinateDescent/Convergence.lean)
was read in full (1,385 original lines; blob
`7a2acdd72cd8c558f6ae7d993e18de979fdcf3a7`). The
[multi-block Gauss--Seidel source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/FirstOrder/BlockGaussSeidel/MultiBlock.lean)
was also read in full (750 original lines; blob
`0ea392cc8275914e11670800c376198e7f4a3ff5`). Both are audited at the same exact formal-papers
revision as above. The selected adaptation keeps Apache-2.0 attribution. No entire foreign
project build or dependency compatibility is claimed.

The source's finite prefix and cyclic sequence are adapted to heterogeneous blocks and
canonical `IsMinOn` conditions. One compact feasible initial sublevel and joint lower
semicontinuity construct every slice minimum, sweep, intermediate state, and infinite path
on Hausdorff topological blocks. Global minimizer selectors and an existing path are not
inputs. No new minimum, indicator, or subdifferential object is introduced.

For a continuous real coupling plus lower-semicontinuous extended-real coordinate terms
avoiding bottom, coordinate-value convergence is derived from actual previous-sweep
comparison inequalities. The source's finite-dimensional boundedness argument is replaced
by compact coordinate range closures on arbitrary metric blocks. Slice uniqueness only at
the cluster point gives finite-valued coordinate minima. The two-block theorem has no slice
uniqueness assumption. Closed constraints and a finite start are explicit.

Pointwise differentiability and finite feasible coordinate minima yield zero in the shared
regular subdifferential, hence in the shared norm-limiting subdifferential. This strengthens
the source's limiting conclusion and removes its continuous-differentiability requirement.
It uses existing `ContinuousLinearMap.single` and `proj`, standard complement/top set
indicators, regular Fermat, and shared finite-product calculus. Constructed paths have
nonempty compact stationary limit sets. Uniqueness of limiting stationary points in the
initial sublevel constructs full convergence and the actual limiting point.

Regressions identify the first three-block quadratic sweep from `(1,1,1)` as
`(1/2,3/5,16/25)`, construct stationary cluster sets for discontinuous penalties on a
disconnected finite domain, and exhibit a compact exact three-block tie cycle with a cluster
point failing coordinate optimality. The latter adapts the multi-block source's sharpness
witness. Convex cycles without slice uniqueness, nonseparable nonsmooth extensions, and
coordinate-specific rates remain explicit outstanding scope in entry 6.08. Toolchain and
dependency pins remain unchanged.

## Convex cyclic global-minimum clusters without slice uniqueness

The [convex coordinate-descent source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/FirstOrder/BlockCoordinateDescent.lean)
was read in full (500 original lines; blob
`9f9f50faebd680abd8ed2acd6ebcd6b8d70826ce`). It imports only mathlib and proves flat-segment
derivative invariance and global optimality of cyclic cluster points for globally convex
differentiable real objectives on compact convex product constraints. The actual theorem
does not require finite-dimensionality despite the narrower module introduction. It does
not assume continuous differentiability or slice uniqueness.

The local adaptation first reuses the existing `ConvexOn.fderiv_apply_sub_le` and
`IsMinOn.fderiv_apply_sub_nonneg` in `ForMathlib/Analysis/Convex/FDeriv.lean`. Its rewritten
flat-segment proof subtracts the supporting hyperplane and uses ordinary Fermat at the
endpoints. It does not duplicate the source's directional-slope or VI-sufficiency interface.
Selected adapted files retain copyright, Apache-2.0 attribution, and the exact revision.
No entire foreign project build or dependency compatibility is claimed.

The source's existential ordering/intermediate-state predicate is replaced with the shared
`IsCyclicBlockCoordinateSequence` and `cyclicBlockPrefix`. One simultaneous compact
subsequence of the finite prefix tuple replaces repeated extraction. Compactness of one
initial feasible sublevel suffices; whole coordinate constraints need only be convex, and
need not be globally compact, bounded, or closed. Equal intermediate limiting costs and
flat-segment derivative invariance propagate the derivative to the original cluster point,
without passing derivatives through limits. Mathlib's `hasFDerivAt_update` supplies each
actual slice derivative. Existing first-order calculus then proves global minimality.

The path, nonempty compact global-minimum cluster set, and limiting optimal objective value
are constructed from a feasible start. At-most-one minimum in the initial sublevel also
constructs whole-path convergence and its actual limiting minimizer. No minimizer, path,
limit, optimal value, or slice-uniqueness witness is supplied. The globally convex and
differentiable real-objective assumptions remain explicit.

Regressions construct a path for `(x1+x2)^2+x3^2` with a completely flat first coordinate:
distinct slice minima preclude a uniqueness input while the constructed objective values
converge to zero and every cluster point is globally optimal. A one-block quadratic on the
whole unbounded real line constructs its path and unique-minimum limit using only a compact
initial sublevel. Entries 5.10 and 6.08 remain Partial for the explicitly stated remaining
coordinate-gradient/rate and broader nonsmooth scope. Toolchain and dependency pins are
unchanged.

## Actual randomized finite-block gradients and product expectations

At the same pinned formal-papers revision, the
[product-sampling source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/CoordinateDescent/ProductSampling.lean)
was read in full (448 lines; blob `e7a3af872dca30ba0fb6dea014d214a85cc7262f`), as was
the [block-descent source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/CoordinateDescent/BlockDescent.lean)
(1072 lines; blob `54820b17ca2edf6e69742ff1a1e15df0320710f0`). The orthogonal-block
dependency was also fully read (657 lines; blob `cdd91417f63af8b8690d7141f0feae9d3ff9bed7`).
Selected local source adaptations retain Apache-2.0 attribution and the exact revision.
No foreign project build is claimed.

Existing objects were checked first. Mathlib already provides the finite `PiLp 2` product,
its `single` and coordinate projections, the uniform PMF, and infinite product measures.
The local library already provides actual Fréchet derivatives, the vector-gradient descent
lemma, `IsPolyakLojasiewicz`, scalar telescopes, geometric recurrences, and quadratic
descent bounds. These are reused. The source's parallel block-family, weighted-inner-product,
smoothness, PL, path-measure, and prefix-projection definitions are not imported or copied.
Its gradient-dominance dependency is unnecessary because the existing PL object suffices.

The selected finite-prefix proofs now accept arbitrary finite sample types, ordinary
composition with `Fin.val`, and the existing infinite product law directly. Every finite
history observable is integrable without additional measurable-objective or integrability
assumptions. Exact fresh-draw averaging supplies the actual expected update.

Actual block-gradient steps use the ordinary coordinate injection. Applying the shared
descent lemma to the actual slice derives decrease from blockwise derivative regularity;
no globally Lipschitz full gradient is assumed. The expected rates accept any fixed PMF
with `Lᵢ ≤ C pᵢ`. This includes uniform and importance-proportional sampling at their stated
constants without a new sampling-weight object. All finite reachable sets and integral
comparisons are derived from the actual recursively defined path, with no supplied random
trajectory, expected decrease, or residual bound.

The nonconvex expected full-gradient squares are summable, with best expected square
bounded by `2C(f(x₀)-fmin)/T`. PL with `0 < μ ≤ C` and a global floor gives nonnegative
expected gaps and geometric factor `1-μ/C`. A reference global minimum and radius `R > 0`
for the initial convex sublevel give objective gap `2CR²/n`, using the existing integral
Jensen theorem. Blocks can be infinite-dimensional and incomplete. The source's sharper
weighted-radius and `n+4` constants and its acceleration/restart modules are not claimed.

Regressions integrate the actual two-step quadratic path: repeated indices preserve one
coordinate, distinct indices erase both. Uniform sampling gives expected objective `1/4`;
probabilities `(1/3,2/3)` give `5/18`, excluding a substitution of the uniform answer.
Actual derivatives, block regularity, PL, and the initial sublevel radius also exercise the
all-horizon bounds and expected residual summability. Entry 5.11 remains Partial for its
explicit remaining scope. Toolchain and dependency pins remain unchanged.

## Accelerated sampled coordinates with rational extrapolation

The [accelerated-descent source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/CoordinateDescent/AcceleratedDescent.lean)
was read in full (893 lines; blob `8f76366127f33a10340d991d9b3f186de0c581b9`) at the same
pinned revision. The existing FISTA scalar weights were checked before adding acceleration.
The local algorithm instead chooses the explicit rational `θₙ = 2/(n+2M)` schedule;
its one-sided weight recurrence avoids a parallel Tseng square-root foundation.

The first accelerated state coordinate reuses the existing `blockGradientStep`, and the
second updates the same ordinary `PiLp.single` coordinate with scaled momentum. The
selected Lyapunov proof now uses a direct finite weighted-square expansion and the shared
convex supporting-hyperplane lemma. No parallel block-family, gradient, weighted inner
product, or product-law object is introduced. Apache-2.0 attribution and the exact source
revision are retained.

The actual uniformly sampled trajectory has derived finite-history integrability and
fresh-draw averaging. A reference global minimum supplies nonnegative gaps needed for
the one-sided rational recurrence. This yields the explicit inverse-quadratic expected
objective envelope at iteration `n+1` from the initial objective and finite weighted
squared distance. The initial sublevel need not be bounded; blocks may be infinite-dimensional
and incomplete. The source's exact Tseng recurrence and its standalone minimum-free
Lyapunov telescope are not claimed for this rational variant.

Actual three-step regressions distinguish this algorithm from plain coordinate descent:
draws `(0,1,0)` reach `y₂=0` while `z₂=(0,-1/4)`, then yield `y₃=(0,-1/12)`.
Integration of all eight uniform histories gives expected objective `145/1152`; the full
inverse-quadratic theorem is also instantiated at every horizon. Entry 5.11 remains
Partial for adaptive sampling, composite steps and sharper constants. Toolchain
and dependency pins remain unchanged.


## Actual disjoint-epoch accelerated coordinate restarts

The selected restart proof now runs over the shared actual rational accelerated
path and ordinary objective acceptance. Sample offsets are finite sums of the completed
schedule, so no parallel cumulative-step, acceptance, finite-path, or sampling-law
object is introduced. Prefix dependence of the actual paths yields ordinary finite-history
factorizations and integrability; the existing fresh-epoch IID tower gives the exact
conditional expectation for every outer update.

Convex block regularity derives full-gradient regularity. The existing PL minimum
construction then supplies an actual closest minimum and sharp distance growth on
complete real inner-product blocks, without finite dimension or a supplied minimum.
The shared accelerated rate bounds each actual accepted epoch. Pathwise acceptance
caps its numeric factor at one, and empty epochs receive factor one. This proves a
full product envelope for every deterministic schedule. A positive fixed period with
a numeric threshold gives geometric expected gaps, and a ceiling formula constructs
a period for expected halving without an input period or contraction.

The [restart regressions](../OptimizationDynamicsTest/RestartedBlockGradient.lean)
check actual fresh sample consumption across empty epochs, rejection of an
objective-increasing candidate, exact two-epoch expectation 1/4, all-horizon fixed-period
rates, and the mixed-schedule bound 9/64. Adaptive sampling and adaptive restart rules,
composite coordinate steps, and sharper weighted constants remain outside this result.
Apache-2.0 attribution and dependency pins are unchanged.

## Actual canonical Frank–Wolfe trajectories and gap rates

The [conditional-gradient source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/FirstOrder/ConditionalGradient.lean)
was read in full at the same Apache-2.0 revision (705 lines, blob
`e848e08b023ddcd4a473dcbf62cd8633e81ceb37`). Selected canonical objective and
duality-gap arguments are adapted to the shared continuous dual and existing
`GapLE` certificate. Compact minimization constructs each actual atom; ordinary
recursion constructs the path. The shared Fréchet descent lemma derives the
quadratic segment estimate from Lipschitz derivatives on the compact convex
domain. Compactness and derivative continuity construct the objective minimum.
No parallel oracle, curvature, gap-supremum, or trajectory predicate is adopted.

The primal bound is `2 L diam(C)^2/(n+2)` for `n≥1`; for each `K≥1` an actual
iterate in `[K,2K]` has VI gap at most `9 L diam(C)^2/(2(K+1))`. The objective
values converge to a constructed minimum. The real normed ambient space need
not be complete or finite dimensional, and zero Lipschitz constants are allowed.
Actual oscillating scalar paths and theorem factories are checked in the
[regression file](../OptimizationDynamicsTest/FrankWolfe.lean). The full source's
affine-invariant curvature abstraction is not adopted.

The [line-search source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Optimization/FrankWolfe/LineSearch.lean)
was also read in full (780 lines, blob `3abceab26556dd9ac20b19732b1e6b62bd8bfc7e`).
Selected compact segment-minimum, quadratic-comparison and sufficient-decrease
arguments are adapted to constructed continuous-dual linear minima and actual
feasible maps. Their paths use ordinary `Function.iterate` and the existing
`IsIteration` interface. No separate oracle, curvature or trajectory predicate is
adopted. The ambient real normed space need not be complete or finite dimensional.

Local shared calculus derives the direction-norm model and its diameter bound.
The canonical quadratic recurrence and gap telescope are factored into one scalar
module, used by all three actual variants. The canonical public theorem statements
are unchanged. Exact line search and positive-smoothness short steps satisfy the
same inverse-linear objective and VI gap bounds, construct an objective minimum,
and converge in objective value to it under convexity. The minimizing variants
also have monotone convergent objective levels for nonconvex objectives under the
documented continuity/smoothness hypotheses. Short steps at zero smoothness are
proved stationary, and their sufficient-decrease theorem covers that boundary;
their rate comparisons require positive smoothness.

The regression file checks exact first updates to zero, symbolic-horizon rate and
gap factories, constructed minimum limits, and an actual stationary nonoptimal
affine short-step path at zero smoothness. The strong-convex-set file's header was
inspected only. Dependency and toolchain pins remain unchanged.

The same fully read conditional-gradient source also supplies the decaying
inexact-oracle accuracy and effective constant `L diam(C)^2 (1+δ)`. The adaptation
reuses the existing `IsApproxMinOn` predicate, extracted from game stability
into a shared oracle module with the old public names preserved. Feasible
oracle maps and a shared scheduled-iteration constructor produce the actual
path. A generic endpoint version of the shared descent lemma derives the local
model; the existing scalar engines yield objective and true VI gap bounds and
objective-value convergence to a constructed minimum. Compactness constructs
an oracle family meeting every prescribed nonnegative tolerance schedule, so
the combined factory needs neither a supplied oracle nor a trajectory/minimum.
The source's separate oracle and trajectory predicates are not adopted.

Regressions include an actual positive-error oracle answer that is not an exact
linear minimum, its first update, symbolic-horizon objective and true-gap rates,
and both generic and constructed-oracle minimizing limits. Zero smoothness and
zero error are allowed in the theorem statements; an affine zero-smoothness
constructed-oracle rate is also tested at symbolic horizons. Dependency pins are unchanged.

## Constructed global ODE evolution and standard flows

The [global nonautonomous ODE source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ODE/GlobalLipschitzODE.lean)
was read in full at the same Apache-2.0 revision (426 lines, blob
`bfc6ec315810e596353ca76f76502d4a2cfc4059`). Selected uniform-step local extension,
symmetric-interval gluing and overlap-uniqueness arguments construct actual
global integral curves for uniformly spatially Lipschitz, time-continuous fields
on arbitrary real Banach spaces. The adaptation reuses mathlib's existing
`IsIntegralCurve` and `IsIntegralCurveOn`, its Picard–Lindelöf existence theorem
and its global uniqueness theorem. The actual evolution selects from proved
existence and has exact initial, differential, restart and inverse laws.

The [autonomous flow source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ODE/GlobalLipschitzFlow.lean)
was also read in full (581 lines, blob `899ad3bf7795a3608d36efcdcc231916a4899ef1`).
Its selected stability and continuity arguments are adapted to the single shared
nonautonomous construction. Two-sided Grönwall estimates give spatial Lipschitz
bounds and joint continuity in both times and the initial state. Fixed-time maps
are standard homeomorphisms. Autonomous global flows, nonnegative-time semiflows,
forward-invariant restrictions and nonautonomous time-state skew products use
the existing `Flow` type. A second existence construction and parallel flow or
solution predicates are not adopted.

The [guide](ODE_FLOWS.md) states the scope. Regressions cover actual exponential
and translation flows, unbounded time forcing, square-root time continuity,
the failure of a state-only autonomous law for nonautonomous evolution, and an
actual non-surjective time-one map on a forward-invariant half-line. The standard
bibliography suffix policy now accepts `aa`, `ab`, etc., with parser and source
reference regressions; all existing keys retain their meaning. Toolchain and
dependency pins are unchanged.

## Actual gradient-flow guarantees from field data

The [constructed gradient-flow guide](GRADIENT_FLOWS.md) connects the shared
global ODE construction to the existing forward `IsGradientFlow` interface.
Its initial point, group law, integral-curve equation and forward uniqueness
follow from proved global existence. The existing convex, strongly monotone
and PL flow estimates retain their original public statements and proofs.
New actual-path factories apply them directly to original field and problem data.

The existing reflexive VI existence theorem and Hilbert Riesz reflexivity
instance construct the unique zero of a continuous positively strongly monotone
field. This point is then the target of exponential state convergence for every
actual globally Lipschitz negative-field trajectory. Global PL and a lower
objective bound construct an attained minimum using the existing finite-length
discrete minimizing construction, then give exponential objective convergence
for the actual continuous path. The PL factory includes zero smoothness by
using a proved positive auxiliary Lipschitz bound only in the attainment proof.
Neither a stationary point, a minimum nor a trajectory is supplied to these factories.

Regressions cover exact actual quadratic paths, symbolic-time objective factories,
constructed affine stationary targets, zero-smoothness PL attainment, the strict
positive-time guard, and distinct negative-time extensions of the same forward
solution. The uniqueness statement for the forward predicate is restricted to
the nonnegative axis. No new source port, dependency or toolchain change is made
in this integration; the cited ODE and PL constructions are the ones already audited.

## Measurable-time Carathéodory existence and adjoints

The [Carathéodory source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ODE/Caratheodory.lean)
was read in full at the same Apache-2.0 revision (975 lines, blob
`cc795357180ff71140d38c23775d2f38c403868e`). The adaptation retains its input-only
field regularity, time-grid proof of composition integrability, Bielecki fixed-point
construction, forward/backward L¹ Grönwall and perturbation proofs, and Hilbert
linear-adjoint and duality arguments. No global state-space separability is needed.

The native API audit found generic a.e.-zero-derivative constancy, scalar AC FTC,
Lipschitz composition, and local Lipschitz compactness already in the pinned
mathlib. Small local extensions derive Banach primitive AC by scalar norm
comparison, paired-curve AC, and C¹ composition using those APIs. The source's
TauCeti imports are therefore replaced without adding a dependency or changing
the toolchain. Public constructors choose from public proved existence rather
than exposing private fixed-point bodies.

Uniqueness of real-line extensions is explicitly restricted to the time interval.
A further theorem gives ordinary unique existence on the standard `C(Icc a b,E)`
space, and differential-equation uniqueness and actual-path estimates yield
mutual inverse endpoint maps. The [guide](CARATHEODORY.md) records the hypotheses,
the constructed outputs, and the remaining local-domain and Peano scope.

## Bounded non-Lipschitz Carathéodory–Peano construction

The [Peano source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ODE/CaratheodoryPeano.lean)
was read in full at the same Apache-2.0 revision (993 lines, blob
`9c8418f84aafe1b96da5acfc226e762430d91373`). Selected bounded-field, coupled L²,
Picard/Schauder, signed L¹ comparison and concrete witness arguments are adapted.
The final TauCeti Cantor-function example is outside this selection.

The native API audit supplies generic superposition measurability from simple
functions and finite measurable fibers, with continuity only almost everywhere
at the composed point. This shared theorem also replaces the earlier time-grid
composition proof in the Lipschitz module, preserving its public statement.
Native compact-range Arzelà–Ascoli transfers through the standard isometry
between compact-source continuous maps and bounded continuous maps. The existing
local Schauder theorem and native compact-set integrable-product API are reused.
No TauCeti dependency or toolchain change is introduced.

On proper real normed spaces, genuine field regularity and an integrable global
value envelope construct AC solutions from any initial time. The exposed curve
chooses from public proved existence; private Picard bodies remain internal.
Regressions prove a nonconstant actual chosen path, two distinct explicit
solutions from the same initial value, failure of every old Lipschitz weight,
and signed-coefficient decay. The [guide](CARATHEODORY.md) states the compactness,
global-envelope, comparison and remaining local-domain scope.

## Native Poincaré recurrence and standard-flow time lifting

The pinned mathlib `Dynamics/Ergodic/Conservative.lean` was read in full, together
with the finite-measure pigeonhole proof in `Dynamics/Ergodic/MeasurePreserving.lean`
and the standard flow interface in `Dynamics/Flow.lean`. The exact mathlib commit
remains `d13f23b723b8a846827a245b89c10fc7d3f11612`. The native conservative-system
API proves measurable and simultaneous topological recurrence. Finite invariant
measures prove conservativeness, so the new corollaries assume original measure
preservation data. The Apache-2.0 formalization by Yury Kudryashov is credited
as [kudryashov2021].

The [flow bridge](../OptimizationDynamics/Dynamics/Recurrence.lean) supplies the
standard time-iteration identity and transports native sampled recurrence to
unbounded real or nonnegative times. A nonzero finite measure also constructs
a selected recurrent point from public proved existence. The underlying native
recurrence engine is reused directly; no parallel recurrence predicate is added.
The [guide](RECURRENCE.md) records the exact measurable, topological and sampling
hypotheses. Actual ODE regressions guard the finite-measure, positive-step and
almost-everywhere qualifications. Dependency and toolchain pins are unchanged.

## Whole-line locally integrable nonlinear Carathéodory evolution

The existing finite-interval engine from [paperlib2026ac] and its local
[well-posedness](../OptimizationDynamics/ForMathlib/Analysis/ODE/Caratheodory/WellPosed.lean)
were audited before extending the construction. The new
[global module](../OptimizationDynamics/ForMathlib/Analysis/ODE/Caratheodory/Global.lean)
restricts the original field conditions, proves uniqueness from any initial time,
and constructs interior-initial-time solutions using the proved endpoint inverse.
Interval uniqueness proves agreement of solutions on overlapping time intervals.
This agreement constructs a unique whole-line curve from locally integrable
coefficients, before exposing any choice-based global evolution definition.

Global absolute continuity, the whole-line a.e. equation, the integral equation,
restart and inverse laws, integrated spatial stability, all-parameter joint
continuity, and standard evolution homeomorphisms are derived from these actual
constructed paths. Native local-integrability and continuous-primitive theorems
are reused. No field time continuity, uniform time Lipschitz constant, global
integrability, state separability or finite-dimensionality is assumed.
The factories handle original locally integrable forcing and affine operator
data. The [regressions](../OptimizationDynamicsTest/CaratheodoryGlobal.lean)
identify selected paths across a discontinuity and exact whole-line evolution
for `x' = t*x`, including its actual homeomorphism and inverse, and rule out a
uniform-in-time spatial Lipschitz bound for that field. Local state domains
and general maximal-flow continuation remain outside this extension.
The [guide](CARATHEODORY.md) records the scope. Dependency and toolchain pins
are unchanged.

## Native scalar barriers and actual driven ODE stability

The entire Apache-2.0 source `PaperLib/Analysis/ODE/CaratheodoryMarchaud.lean`
at formal-papers commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` was read.
The selected last-exit, affine-comparison and quadratic Lyapunov arguments are
credited as [paperlib2026ae]. The separate inclusion extension below subsequently
adapts selected raw existence arguments. The source's integral-representation
absolute-continuity predicate is not adopted. The existing stochastic-approximation
inclusion module was also checked; it supplies perturbed-solution calculus rather
than this ODE existence.

The [invariance module](../OptimizationDynamics/ForMathlib/Analysis/ODE/Caratheodory/Invariance.lean)
instead reuses native absolute continuity, the native scalar FTC and squared-norm
derivative, the shared compact-image composition theorem, the existing signed L¹
comparison, and the proved whole-line Carathéodory existence engine. It isolates
a scalar barrier theorem with the condition only on the strict exterior, derives
generic Hilbert-curve ball preservation, and proves forward invariance of actual
constructed evolution at arbitrary ball centers without compactness assumptions.

Original quadratic field dissipativity gives actual squared-distance bounds.
Original drift data and locally integrable inputs derive the driven-field
conditions and construct its trajectories. Cauchy–Schwarz and native Young's
inequality derive the input Lyapunov inequality, yielding an explicit transient,
input gain and eventual gain-ball entry. The
[guide](INVARIANCE_AND_INPUTS.md) records the precise forward-time, spatial,
additive-input and positive-damping scope. Regressions identify the actual driven
path and its attained gain, and guard time direction, barrier location and zero
damping. No toolchain or dependency changes are introduced.

## Raw autonomous differential-inclusion and Marchaud existence

The full Apache-2.0 files `CaratheodoryMarchaud.lean` (1176 lines) and
`DifferentialInclusion.lean` (1435 lines) at formal-papers commit
`6fbdced1be1cb1154052f19f5ca64052e32dc819` were read before adaptation.
The selected Euler-grid, compact-limit, convex-average and unit-continuation
arguments are credited as [paperlib2026ae]. The correspondence interface is
credited as [paperlib2026af]. Its source predicate uses closed graphs and local
boundedness; the local classical `ODE.IsMarchaudMap` additionally requires genuine
global linear growth and uses native upper hemicontinuity and compact fibers.

The pinned mathlib was searched for inclusion, Marchaud and Filippov existence
engines. Existing local stochastic-approximation results concern perturbed
trajectories, and the existing monotone-flow construction requires monotonicity.
Neither supplies raw upper-hemicontinuous correspondence existence. Native
Rademacher differentiation and standard continuous-map compactness do supply the
needed analytic components. The new bounded engine reuses these, the shared
Ascoli result, native convex set averages, and native upper hemicontinuity.
It constructs actual paths from the original correspondence data.

The linear-growth extension derives a norm-growth estimate directly from native
absolute continuity and scalar a.e. differentiation. Radial truncation and that
estimate prove trapping, rather than taking the source globalization's trapping
certificate as an input. Proved finite-interval existence then constructs global
forward paths. The closed-graph factory reuses the existing compact-tube criterion;
no parallel absolute-continuity, upper-hemicontinuity or closed-graph definition is
introduced. Original regularity conditions precede every selected trajectory.

The [guide](DIFFERENTIAL_INCLUSIONS.md) records the finite-dimensional autonomous
scope. Regressions test actual selected exponential growth, genuine multivalued
inward dynamics, and failure of existence without convexity. This extension does
not claim general infinite-dimensional existence. The nonautonomous extension is
recorded below. Dependency
and toolchain pins are unchanged.

## Essential convexification and actual Filippov existence

The entire 935-line Apache-2.0 `PaperLib/Analysis/ODE/FilippovSolution.lean`
at formal-papers commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` was read.
Selected essential-convexification, null-modification, local-agreement, and
open-cluster arguments are adapted as [paperlib2026ag]. Its separate integral-AC
solution predicate and its planar sliding-geometry dependencies are not imported.
The local continuity-value proof instead uses closed-ball bounds directly.

Native and local searches found no essential-convexification existence engine.
The source file supplies calculus and supplied-trajectory interfaces, rather than
raw nonemptiness, Marchaud regularity or global existence. The new extension
therefore proves a closed graph directly by shrinking neighborhood radii, and
constructs nonempty values from an original a.e. local bound using native
positivity of open sets and compact directed intersections. Finite dimension is
needed only for target compactness; the basic calculus and closed-ball bound
retain arbitrary real normed targets.

An original a.e. linear-growth bound gives the same pointwise coefficient for the
essential convexification. The existing compact-tube criterion then proves native
upper hemicontinuity. The already proved raw Marchaud engine constructs the
actual global forward curve, native absolute continuity, local Lipschitz bounds,
and its exponential norm envelope. Field measurability is not needed for this
essential-convexification construction. Original field bounds precede all curve
selection; no hull regularity, supplied solution or trapping region is an input.

The [guide](FILIPPOV.md) describes the autonomous finite-dimensional scope.
Regressions identify selected paths after null modifications and at an inward
jump, distinguish spatial a.e. equality from an ODE a.e. in time along a sliding
curve, and guard positive-open measure by the empty zero-measure hull.
Dependency and toolchain pins are unchanged.

## Nagumo tangency and actual nonlinear flow invariance

The entire `PaperLib/Analysis/ODE/NagumoViability.lean` at formal-papers commit
`6fbdced1be1cb1154052f19f5ca64052e32dc819` was read. The repository's `LICENSE`
at that revision was checked as Apache-2.0. Selected scalar lower-Dini comparison
and nonlinear distance arguments are adapted as [paperlib2026ah]. Its tangent-cone
foundation duplicates existing local/native coverage, so those definitions and
characterizations are not ported. Native/local searches found no Nagumo or
lower-Dini comparison theorem supplying this invariance statement.

The [new module](../OptimizationDynamics/ForMathlib/Analysis/ODE/Nagumo.lean)
reuses `posTangentConeAt`, the existing positive-step sequence and secant-limit
criteria, native nearest-point attainment on proper spaces, and the already
constructed standard global Lipschitz flow. It proves exact nonlinear forward
invariance from original field data, together with a boundary-only form.
Necessity retains arbitrary real Banach spaces and needs no closedness or
properness. No second cone, flow or supplied-solution-family interface is added.

The [guide](NAGUMO.md) states the scope. Regressions use an actual nonstationary
sine-flow orbit in a disconnected closed set, actual backward translation escape,
and the failure of open-set preservation despite interior tangency. General
inclusion viability and the source's linear-exponential, Laplace-resolvent,
backward-Euler and matrix equivalences are not claimed by this extension.
Dependency and toolchain pins are unchanged.

## Actual projected dynamics from the existing monotone semigroup

The existing [normal-cone maximality](../OptimizationDynamics/Operator/NormalCone.lean),
[continuous monotone sum](../OptimizationDynamics/Operator/MaximalSum.lean),
[implicit-Euler construction](../OptimizationDynamics/Dynamics/MonotoneFlow/ImplicitEuler.lean),
and [integral/strong-solution bridge](../OptimizationDynamics/Dynamics/MonotoneFlow/Integral.lean)
were audited before constructing projected dynamics. They already provide actual
normal-cone-plus-field trajectories. The existing projection variational API,
positive tangent-cone secant criterion, convex contingent/Clarke equality, and dual
normal polarity supply the geometric components. No new external engine is ported.

The [projected-flow module](../OptimizationDynamics/Dynamics/ProjectedFlow.lean)
proves the sum's domain equals the original constraint, constructs feasibility
at all forward times, and identifies the a.e. normal-inclusion derivative as the
actual tangent-cone metric projection. Native scalar Fermat gives the required
normal/velocity orthogonality along the feasible curve. Original continuous
monotonicity and closed convex constraint data derive every operator condition.
The raw existence theorem assumes no maximality certificate, trajectory, growth
bound or global field Lipschitz constant. The [brezis1973] references specialize
the already implemented maximal-monotone construction.

Actual initial values, feasibility, restart, contraction and stationarity at VI
equilibria retain arbitrary real Hilbert spaces. The a.e. projected equation uses
the Hilbert strong-solution theorem described below. The
[guide](PROJECTED_FLOWS.md) records the exact scope. Cubic regressions exercise
an original field with no global Lipschitz constant, actual constrained boundary
stationarity, nonstationary upper-endpoint motion, and the same family's restart
and contraction laws. General nonmonotone projected fields require an additional
perturbation construction. Dependency and toolchain pins are unchanged.

## Constructed Hilbert curve velocities and strong evolution

The pinned Rademacher module was audited: its target differentiability statements
require finite dimension. Native/local searches found no Hilbert-valued curve
Radon–Nikodym theorem. The native vector-measure Radon–Nikodym file treats signed
measures and transport of already supplied Bochner densities. It does not provide
the needed curve representation. Existing weak sequential compactness of bounded
Hilbert sequences, the native Hilbert structure on `Lp H 2 μ`, native indicator
inner products, translation of interval integrals and native Bochner differentiation
do supply the components.

The [new curve module](../OptimizationDynamics/ForMathlib/Analysis/Calculus/HilbertRademacher.lean)
constructs a weak L² limit of bounded moving quotients. Native indicator tests and
the strong primitive limit identify all subinterval integrals with the original
curve's increments. The actual integrable velocity is obtained before any a.e.
derivative conclusion. The interval FTC then gives native `HasDerivAt`, and countable
interval coverage and half-line clamping give global and half-line results.
No finite-dimensionality, target separability, representation, derivative, or
second absolute-continuity predicate is assumed.

The actual maximal-monotone semigroup from a graph-domain point now satisfies its
strong equation on arbitrary real Hilbert spaces. The existing integral solution
inequality and maximality identify the derivative's graph value. Projected dynamics
inherit the a.e. tangent-cone metric-projection equation on those spaces. The earlier
finite-dimensional contracts remain unchanged. No new external engine is ported.

The [guide](HILBERT_DERIVATIVES.md) records the construction and initial-domain scope.
Infinite-dimensional `ℓ²` regressions exercise integral velocity across a corner,
the a.e. qualification, and the exact actual projected exponential trajectory.
Dependency and toolchain pins are unchanged.


## Nonautonomous inclusion existence by a proved clock reduction

The local and pinned native APIs were searched for nonautonomous inclusion
existence. The existing unit-continuation theorem already accepts time-dependent
fields, but requires proved unit-interval existence. The new
[nonautonomous module](../OptimizationDynamics/ForMathlib/Analysis/ODE/DifferentialInclusion/Nonautonomous.lean)
supplies that step directly from the original closed space-time graph, nonempty
convex fibers and linear state growth uniform on the requested compact time
interval. No additional external source is ported.

A clamped-time augmented correspondence satisfies the already proved autonomous
closed-graph Marchaud factory and linear-growth existence theorem. Native product
norm bounds control its velocities. Continuous-linear coordinate projections
supply the clock and state derivatives; native absolute continuity proves that
a clock initialized at the interval endpoint with derivative one is the original
time everywhere. The resulting state path satisfies the original time-dependent
inclusion. Original growth coefficients on successive compact intervals then
instantiate the existing continuation theorem and construct global forward paths.

The selected native trajectory is defined after public proved existence. Tests
identify it for x′=t*x, prove that no whole-time uniform linear-growth coefficient
exists for that field, and force a selected multivalued inward path to remain zero.
The [guide](DIFFERENTIAL_INCLUSIONS.md) records the exact finite-dimensional,
closed-space-time-graph scope and remaining merely measurable time dependence.
Dependency and toolchain pins are unchanged.


## Spectral-radius stability and native linear iterations

The pinned mathlib and local dynamics modules were searched for a general
spectral-radius stability bridge. Native
`Mathlib.Analysis.Normed.Algebra.GelfandFormula` already proves strong Gelfand
convergence of the norm roots to the complex spectral radius. Native
`spectrum.spectralRadius_pow_le` and `spectralRadius_le_nnnorm` provide the
converse power estimates. The new
[linear stability module](../OptimizationDynamics/Dynamics/LinearStability.lean)
reuses these declarations directly; no spectral radius, operator norm, function
iteration, complexification or Gelfand proof is redefined or ported.

Every strict positive upper rate has an eventual geometric power bound. A finite
prefix constructs a positive constant valid at every index. Together with the
native geometric limit and spectrum bounds, this proves equivalence of spectral
radius below one, norm decay of powers, and contraction of a positive power in
arbitrary complex Banach algebras. Native continuous-linear evaluation and
`FunLike.coe_pow_eq_iterate` transport this to actual iterations, uniformly over
all initial states on a complex Banach space.

Regressions distinguish spectral stability from a one-step norm contraction:
a nilpotent nonnormal map can amplify an input by any prescribed positive amount
before its actual iterates vanish. A unit-circle scalar tests strictness, and
complex sequence Hilbert-space halving tests infinite-dimensional applicability.
The [guide](LINEAR_STABILITY.md) records the operator-norm scope and remaining
real-complexification and continuous-time criteria. Dependency and toolchain
pins are unchanged.


## Nonlinear indirect stability from a derivative power

The native calculus and dynamics APIs and existing local Lyapunov interfaces
were searched before this extension. Native `HasFDerivAt.iterate` computes the
derivative of every iterate at a fixed point, and the native little-o remainder
bound supplies radial estimates from differentiability at that point alone.
The new [linearization module](../OptimizationDynamics/Dynamics/Linearization.lean)
reuses these facts and the proved spectral-radius positive-power criterion.
No external source is ported or derivative, trajectory or stability predicate
redefined.

A strictly contracting derivative power gives a radial bound for the matching
nonlinear iterate on a derived neighborhood. Native finite filter intersections
bound all shorter prefixes on one common neighborhood. Induction derives block
trapping and geometric decay for the actual map iteration. Natural-number
division and the native iterate multiplication law then bound every intermediate
step. Native geometric limits prove attraction, while the same bound constructs
the radius for every requested stability neighborhood.

The power argument needs no completeness or finite dimension and works over
arbitrary nontrivially normed scalar fields. The spectral corollaries use complex
Banach spaces, where the already proved Gelfand bridge constructs the positive
block length. Polynomial regressions exercise nonnormal derivatives of arbitrarily
large norm, distinguish the actual initial transient from the eventual local
convergence, and exhibit another fixed point to rule out global attraction.
A real scalar polynomial tests the power criterion without complexification.
The [guide](LINEARIZATION.md) states the exact scope. Dependency and toolchain
pins are unchanged.


## Time-uniform Euler convergence and the native contraction semiflow

The existing local maximal-monotone implicit-Euler engine was audited before
this extension. It already constructs the actual nonlinear exponential-formula
limit, proves mesh independence at a fixed elapsed time, contraction, restart
and strong continuity on the closure of the graph domain. Its Kobayashi estimate
against the actual limit supplies the quantitative starting point. The
[semigroup module](../OptimizationDynamics/Dynamics/MonotoneFlow/Semigroup.lean)
reuses these results; no additional external source or existence engine is ported.

The shared time-mesh floor estimates derive an error uniform in the elapsed
time over a bounded interval. Native uniform convergence follows for graph-domain
points. Spatial contraction and density extend it to closure-domain points.
Strong orbit continuity and spatial contraction also prove joint time-state
continuity. These results bundle the original evolution in native
`Flow NNReal (closure A.domain)`, preserving the standard topology and metric.
The construction retains the existing Hilbert-space provenance [brezis1973].

Regressions derive the actual resolvent and evolution for a half-line normal
cone with constant drift. The explicit path reaches the constraint and stops,
and a native semiflow time map is proved noninjective. The
[guide](CRANDALL_LIGGETT.md) distinguishes this real Hilbert maximal-monotone
scope from general Banach-space accretive generation. Dependency and toolchain
pins are unchanged.


## Strong Markov identities from native trajectory and stopping-time APIs

The pinned mathlib and local probability APIs were searched for a general strong
Markov engine. Native stopping times, stopped values, stopped sigma-algebras,
conditional expectation under restrictions and the tower property are available.
The native Ionescu–Tulcea construction already supplies actual infinite chain
probabilities and deterministic next-step conditional distributions. The new
[strong Markov module](../OptimizationDynamics/Probability/StrongMarkov.lean)
reuses these APIs, including the existing local initial-marginal and history
filtration lemmas. No stochastic calculus or external existence engine is ported.

A shared native conditional-expectation transfer theorem localizes to each finite
stopping-time level set, where the stopped sigma-algebra equals the deterministic
filtration. Countable a.e. gluing proves the result for a.s. finite, potentially
unbounded stopping times. The actual kernel chain derives its next-step test
expectations from the native conditional distribution, and the native tower
property gives every finite future horizon. Boundedness and countable-time
measurability derive stopped-variable integrability.

The existing controlled history interface is reused for stationary randomized
policies. The history transition equals the induced state kernel at the current
state, so the existing controlled trajectory law equals the constructed Markov
law. A raw stationary controlled strong Markov corollary follows. Regressions
compute two different future horizons at an actual random stopping time, including
a randomized controlled model, and prove that an anticipating rule is not a
stopping time. The [guide](STRONG_MARKOV.md) records the exact discrete-time,
standard-Borel, bounded-test scope. Dependency and toolchain pins are unchanged.


## Feller invariant probabilities and additive Foster–Lyapunov drift

The pinned mathlib and local probability modules were searched for Feller,
Krylov–Bogoliubov and additive Foster–Lyapunov invariant-probability engines.
The local geometric drift lemma propagates homogeneous multiplicative bounds;
it does not construct invariant probabilities from additive drift. The local
weak-continuity module concerns parametric integration on compact state spaces.
Neither provides the general-state construction required here.

Native probability measures already have the topology of weak convergence,
bounded-continuous test characterizations and finite-measure extensionality.
Native Prokhorov compactness and the Lévy–Prokhorov metrizability instance supply
a convergent subsequence from tightness on a separable metric Borel space.
Native Portmanteau controls continuous nonnegative unbounded moments. These
existing APIs are reused directly, as are native Markov kernels, measure–kernel
composition, kernel invariance and Markov's inequality. No external existence
engine or stochastic calculus is ported, and dependency pins are unchanged.

The [Feller kernel foundation](../OptimizationDynamics/ForMathlib/Probability/Kernel/Feller.lean)
proves continuity of the original kernel action and the exact endpoint identity
for actual Cesàro transition defects. The
[drift module](../OptimizationDynamics/Probability/FosterLyapunov.lean) derives
actual marginal and Cesàro moment bounds, tightness and a finite moment for the
constructed invariant law. Completeness and local compactness are unnecessary.
The [guide](FOSTER_LYAPUNOV.md) records the continuous inf-compact Feller scope
and the remaining Harris and non-Feller extensions. Regressions use native
Gaussian integrability, identify the actual selected affine and Gaussian laws,
and refute integrable translation invariance at the strict drift boundary.


## Original kernel couplings and Wasserstein mixing

The pinned mathlib and local transport APIs were audited before extending the
Markov results. The local Wasserstein foundation already defines `IsCoupling`,
the Wasserstein-1 cost as an infimum over couplings, independent and map-induced
couplings, finite-moment bounds, and the easy Lipschitz integral inequality.
Those existing notions are reused. No parallel coupling or transport distance
is introduced. Native kernel composition, products and maps construct and
propagate the original joint laws. Native bounded-Lipschitz Portmanteau supplies
weak convergence from the existing cost, and native weak-limit uniqueness gives
zero-cost separation on metric Borel state spaces.

No kernel-coupling Wasserstein mixing engine was found in the audited native or
local modules. The new [coupling foundation](../OptimizationDynamics/ForMathlib/Probability/Kernel/Coupling.lean)
proves exact marginal propagation and a one-step cost bound, then takes the
existing infimum over initial couplings. The
[random-map foundation](../OptimizationDynamics/ForMathlib/Probability/Kernel/RandomMap.lean)
constructs the original and synchronous transitions from a measurable update and
noise probability. Native dominated convergence proves weak row continuity
from statewise continuity; a statewise Lipschitz bound proves contraction and
additive distance drift.

The [mixing module](../OptimizationDynamics/Convergence/MarkovChain/Wasserstein.lean)
combines the just-proved Feller/Foster invariant-probability engine with original
contractive random updates on proper metric spaces. Both the invariant law and
its finite first moment are derived before uniqueness and convergence. Native
Gaussian integrability validates the unbounded-support autoregressive regression.
The [guide](COUPLING_MIXING.md) records the finite-distance and proper-state scope,
zero/unit-rate boundary checks, and remaining gluing, selection and nonproper
extensions. No stochastic calculus or external engine is ported; dependency pins
are unchanged. The taxonomy gains general `markovChain` and `wassersteinOne`
keys, with regressions preserving every prior key.

### Integrated P2 separation interface

The existing canonical
`ProbabilityTheory.wassersteinOneEDist_eq_zero_iff` already covers unbundled
Borel probabilities on pseudo-extended metric spaces. The incoming native
metric-probability statement is therefore named
`MeasureTheory.ProbabilityMeasure.wassersteinOneEDist_eq_zero_iff` and proved
from that existing theorem. The mixing uniqueness proof uses this wrapper.
This preserves the original broader contract and every earlier pin while
retaining the incoming native statement under an explicit namespace. The native
weak-convergence proof, joint-kernel and random-map constructions, other mixing
proofs, regression files and taxonomy changes are unchanged. This adaptation
belongs to the P2 integration of `c2c00da967c60a0b57993f4e3adb2d1f40e5a5b1`;
the upstream branch itself is not modified.


## Actual sampled marginals and native disintegration gluing

The native Ionescu–Tulcea finite-prefix consistency identity was audited before
connecting the existing law iteration and path constructions. Mapping its last
coordinate proves the original kernel's marginal recurrence without regular
conditional distributions or a standard-Borel assumption. The
[marginal module](../OptimizationDynamics/Probability/MarkovMarginal.lean)
reuses this identity and the existing exact initial law. It connects the actual
stationary controlled path through the already proved induced-kernel trajectory
identity. The [mixing bridge](../OptimizationDynamics/Convergence/MarkovChain/TrajectoryMixing.lean)
then transfers existing estimates to actual sampled coordinate probabilities.

Upstream `0949bee67dc788d4d4b1cb917e75997d30c6c59e` adds a conditional-product
gluing construction. This P2 branch already has broader finite-mass gluing and
the unbundled extended triangle, so the additional construction is kept in its
own module without replacing the existing contracts.
Native `Measure.condKernel`, its Markov instance and `Measure.disintegrate`
provide conditional kernels and the exact reconstruction of each original pair
law. Native products of these kernels construct the outside coordinates given
the shared middle state. Exact kernel-product marginals and measure composition
prove both prescribed pair laws of the resulting triple. The outside spaces
need to be standard Borel, while the middle space is an arbitrary measurable
space. Original joint probabilities supply finite measures and the needed
nonempty outside spaces.

The [conditional-product module](../OptimizationDynamics/ForMathlib/Probability/Wasserstein/ConditionalGluing.lean)
reuses `IsCoupling` and the original Wasserstein-1 cost. The pointwise extended
metric triangle inequality bounds the cost of the constructed outside coupling;
the incoming native-probability triangle is instead explicitly named
`MeasureTheory.ProbabilityMeasure.wassersteinOneEDist_triangle` and proved from
the already existing broader `ProbabilityTheory.wassersteinOneEDist_triangle`.
Its supporting folklore status records this reuse without adding a duplicate
headline. The original general gluing source and all old pins are unchanged.
The incoming gluing regression changes its import and this one triangle call;
the actual sampled-law and mixing sources and regression are unchanged.
No transport metric, optimal-plan engine or stochastic calculus is recreated. Toolchain and
dependency pins are unchanged. The [guide](SAMPLED_LAWS_AND_GLUING.md) records
scope and regressions for actual Gaussian and controlled sampled coordinates,
correlated original pair laws and exact point-mass transport costs.


## Native martingale-series convergence and actual Markov ergodic limits

Native `Probability.StrongLaw` was audited: its strong-law engine treats
identically distributed pairwise independent variables. The local martingale
convergence module already proves a.e. convergence of ordered martingale partial
sums under summable second moments. That existing engine is reused for the
original differences divided by `n + 1`. Native conditional-expectation scalar
linearity, `MemLp` scaling and real p-series summability derive its hypotheses.
No new martingale convergence or stochastic-calculus engine is built.

Native `Filter.Tendsto.cesaro` in `Analysis.Asymptotics.SpecificAsymptotics` is
reused after an exact finite summation-by-parts identity. The new
[Kronecker lemma](../OptimizationDynamics/ForMathlib/Analysis/SpecificLimits/Kronecker.lean)
uses ordered partial-sum convergence, which need not imply native unconditional
`Summable`. The alternating-harmonic regression proves both ordered convergence
and failure of absolute summability. The shared
[martingale strong-law module](../OptimizationDynamics/ForMathlib/Probability/Martingale/StrongLaw.lean)
then derives the weighted-variance, uniform-variance and bounded-difference laws
with native filtration, conditional expectation and integrability predicates.

The actual chain's next-step conditional identity is the previously proved
identity under its constructed Ionescu–Tulcea path law. It derives the bounded
Poisson martingale differences. Existing `FiniteKernel.integral_toKernel`
identifies the finite matrix operator with the native kernel integral; the
existing finite invariant-law and Poisson Green-series engines construct both
objects from original common-minorization data. These APIs are reused directly
in the [sampled strong-law module](../OptimizationDynamics/Convergence/MarkovChain/StrongLaw.lean).

The finite result is recorded as an adaptation of [norris1997], Section 1.10:
common minorization permits transient states, and the actual invariant law and
Poisson bias are constructed before the sampled empirical limit. Regressions
cover persistent random transitions, an absorbing transient state, and a
periodic chain with a computed original Poisson bias. The
[guide](MARKOV_STRONG_LAW.md) distinguishes these actual pathwise limits from
marginal mixing and records the remaining Harris and unbounded-observable
extensions. This integration retains all three new strong-law source modules
and both regression files byte-for-byte from
`055671a9d22d064324fe4c3038fd82f61587d29d`. Together with its parent sampled-law
commit, all twenty incoming contracts follow the existing 1,018 P2-branch pins,
with only the native triangle namespace adaptation described above. Toolchain
and dependency pins are unchanged.


## Existing conditional MGF machinery and actual Markov concentration

The pinned mathlib and local API audit found the needed concentration engine
already present. Local `hasCondSubgaussianMGF_of_abs_le_of_condExp_eq_zero`
derives the conditional Hoeffding proxy from original boundedness and native
conditional centering. Existing `hasSubgaussianMGF_sum_range_of_conditional_succ`
already handles differences measurable at history time `n + 1` and centered
given history time `n`. Existing `HasSubgaussianMGF.measureReal_abs_ge_le` gives
the two-sided tail. The new [bounded-difference wrapper](../OptimizationDynamics/Probability/MartingaleConcentration.lean)
composes these APIs; it does not introduce another sum or exponential-martingale
engine. The default import closure remains subject to the existing import gate.

The [shared Poisson innovations](../OptimizationDynamics/Probability/PoissonMartingale.lean)
extract the original process, future measurability, actual-path conditional
centering, uniform bound and exact telescope from the existing strong-law proof.
The strong-law public statements are preserved. Native `tsum_of_norm_bounded`
and `hasSum_geometric_of_lt_one` bound the existing original finite Green series
by `2‖f‖/δ`. Original stochastic rows and minorization therefore construct the
invariant law, bias and explicit [sampled-average concentration](MARKOV_CONCENTRATION.md)
from every initial probability. No external Markov or stochastic-calculus
package is added. The conservative quadratic minorization dependence is stated
explicitly. The variance-sensitive extension is recorded below; general
Harris-chain concentration remains separate.


## Native exponential remainders and conditional variance for Bernstein bounds

The pinned mathlib/local probability audit found conditional sub-Gaussian and
Azuma machinery but no Freedman/Bernstein theorem. A variance-sensitive bound
cannot be obtained by assigning the original conditional variance to the native
all-parameter sub-Gaussian class. The new [Bernstein module](../OptimizationDynamics/Probability/MartingaleBernstein.lean)
instead reuses native `Real.abs_exp_sub_one_sub_id_le` on the restricted
parameter interval, `integrable_exp_mul_of_mem_Icc`, conditional expectation
monotonicity/linearity, native conditional pull-out and the tower property.
Native `measure_ge_le_exp_mul_mgf` supplies Chernoff. Original adaptedness,
centering, boundedness and conditional second moments derive the sum estimate;
there is no caller-supplied MGF or tail certificate. The probability space is
arbitrary, with no standard-Borel requirement for this martingale theorem.

Native `Mathlib.Probability.CondVar` already supplies
`condVar_ae_eq_condExp_sq_sub_sq_condExp`. The new [Poisson variance bridge](../OptimizationDynamics/Probability/PoissonVariance.lean)
combines this exact API with the actual chain's proved conditional transition
identity for `b` and `b²`. It does not reprove conditional variance algebra.
The [Markov Bernstein module](../OptimizationDynamics/Convergence/MarkovChain/Bernstein.lean)
then uses original row variances. The existing finite Green-series bias norm
bound derives an explicit variance bound from original Doeblin rows. The exact
endpoint-event calculation is shared with the existing Azuma proof without
changing its pinned statements. No stochastic-calculus engine or external
package is added. Conservative constants are recorded in the [guide](MARTINGALE_BERNSTEIN.md).
The later Freedman integration below adds actual random-bracket and time-uniform bounds.

### Integration on the independent P2 branch

This branch incorporates exact canonical commits
`6144c2c3684f071e3b012d4b2fa2b448ace25129` and
`a378cd82331154b26009a51d94feb511a55bc815`. All eight affected source modules
and both regression files are retained byte-for-byte from upstream. The shared
innovation and endpoint refactors preserve the earlier strong-law and Azuma
public statements. All eighteen incoming contracts are appended after all
1,060 existing pins, preserving the prior P2 statements and native-probability
namespace adaptations. The original general gluing and W1/W2 metric contracts
are unchanged. Full integrated quality gates pass with unchanged dependency pins.
These probability bounds alone give no particle, propagation-of-chaos or nonlinear mean-field sampling
theorem without the corresponding model and discharged hypotheses.


## Native Sobolev and Bessel machinery for concrete elliptic control

The pinned mathlib audit found native `TemperedDistribution.MemSobolev`,
`besselPotential`, composition/inverse identities, the distributional Laplacian
Fourier multiplier and an injective native L² embedding in
`Analysis/Distribution/Sobolev.lean` and `TemperedDistribution.lean`.
The new [Bessel module](../OptimizationDynamics/PDE/Elliptic/Bessel.lean) composes
these APIs to identify the original operator `I-(2π)⁻²Δ`, construct its actual
H² solution from an original L² load, and prove uniqueness and the exact native
Sobolev coordinate inverse identities. Native multiplier addition follows from
the existing Schwartz multiplier addition API. The Fourier normalization is
retained explicitly; no external PDE package or mathlib modification is needed.

The available native file defines Sobolev membership rather than a bundled
Hilbert normed space. The proof therefore uses actual native H² distributions
and their unique native L² Bessel coordinates. Coordinate subtraction proves
the physical H² state-error interpretation. It does not install a norm or
replacement topology on tempered distributions. The
[control bridge](../OptimizationDynamics/OptimalControl/Sobolev.lean) proves
equality with the existing `LinearQuadratic` cost for every original feasible
state, reusing its computed derivative, VI and constructed minimum. Complex L²
already has its native real Hilbert structure; no additional instance is added.
Whole-space scope, H² tracking, the interval-load regression, provenance and
the remaining domain/trace/PDE-adjoint dependencies are recorded in the
[guide](SOBOLEV_ELLIPTIC_CONTROL.md).


## Native optional stopping, Ville and actual predictable-variance budgets

The native `maximal_ineq` controls nonnegative submartingales. For the
nonnegative exponential supermartingale needed here, the [Ville wrapper](../OptimizationDynamics/ForMathlib/Probability/Martingale/Ville.lean)
instead composes existing `Adapted.isStoppingTime_hittingBtwn`,
`stoppedValue_hittingBtwn_mem`, stopped-value integrability and
`Submartingale.expected_stoppedValue_mono` applied to the negative process.
Native integral bounds give the finite-horizon probability estimate. Native
`tendsto_measure_iUnion_atTop` extends it to all discrete times. No new optional
stopping or hitting-time engine is introduced.

The [Freedman module](../OptimizationDynamics/Probability/MartingaleFreedman.lean)
uses the sum of original native conditional squares as its predictable variance.
The existing Bernstein conditional exponential proof is factored before its
constant-variance comparison; its original pinned statement is preserved. Native
conditional pull-out and `supermartingale_nat` construct the actual compensated
exponential process from original adaptedness, centering and boundedness.
Ville then controls the random-variance crossing event at all times. Native
conditional variance already identifies each [original Poisson row variance](../OptimizationDynamics/Probability/PoissonPredictableVariance.lean),
so the [actual Markov result](MARTINGALE_FREEDMAN.md) needs no supplied variance
process or martingale certificate. A two-state regression has different original
row variances, making the accumulated budget path dependent. Constants are
conservative, and the stronger absolute increment bound is recorded explicitly.
The pinned toolchain and external stochastic-calculus dependencies are unchanged.


### Integrated canonical Freedman extension

The independent P2 branch incorporates canonical upstream
`3b124ebb34fdeb9b64ac4c6ab4b04deabdb1097d`, whose exact parent is
`a378cd82331154b26009a51d94feb511a55bc815`. All five affected source modules
and the regression are retained byte-for-byte. The existing deterministic
Bernstein conditional exponential statement is unchanged by the shared random
conditional-square factorization. All eleven incoming contracts are appended
after all 1,107 existing pins, including every Sobolev and McKean–Vlasov contract.
Native general gluing, W1/W2 metrics and completeness are unchanged. Coverage
rows 4.16 and 4.18 gain the reviewed scope without changing labels or P2 counts.
Full integrated quality gates pass. Toolchain and dependency pins are unchanged.
No particle, nonlinear mean-field sampling or propagation-of-chaos conclusion is inferred from this integration.


## Native fixed points and finite ratio bounds for actual Sinkhorn updates

The original finite transport and entropy APIs already supply the closed
coupling polytope, unique primal optimizer and exact relative-entropy gap from
log potentials. The new [scaling module](../OptimizationDynamics/Game/Transport/Scaling.lean)
uses the existing audited `brouwer_fixedPoint` interface on the existing native
finite simplex. Positivity and continuity of the normalized original scaling
map are proved from raw positive kernel and marginal data. Original equal mass
forces the fixed point's normalization eigenvalue to one. No new fixed-point
engine, primal minimizer or coupling predicate is introduced.

Native finite sums identify the row averaging and column harmonic-mean weights.
Native finite minima give a common positive column weight at the constructed
scaling. The actual ratio interval shrinks geometrically, with a retained
positive lower bound; no projective metric or supplied contraction is needed.
Native `tendsto_pow_atTop_nhds_zero_of_lt_one` and finite product convergence
give convergence of both original alternating plan sequences. The public
contracts retain the original factors, initial vector, respective marginal
equations and existing entropic optimum. The
[guide](SINKHORN.md) records the positive finite scope, derived rate and prefactor,
nonstationary exact regression and remaining zero-support and measure-space
dependencies. The toolchain, external fixed-point library and mathlib revision
are unchanged. Four folklore headlines and three Sinkhorn-specific convergence
classifications record this P2 application of the existing foundations.


## Summable peeling and constructed variance-adaptive confidence

The [self-normalized module](../OptimizationDynamics/Probability/MartingaleSelfNormalized.lean)
reuses the existing original-data Freedman theorem, native countable
`measure_iUnion_le`, `ENNReal.tsum_le_tsum`, `NNReal.hasSum_coe` and
`ENNReal.tsum_coe_eq`. The polynomial confidence allocation is proved by native
`Finset.sum_range_sub'`, `hasSum_iff_tendsto_nat_of_nonneg` and
`tendsto_one_div_add_atTop_nhds_zero_nat`. Native square-root and logarithm
identities calibrate each level's explicit radius. This adds no martingale or
Gaussian-mixture engine.

Native `exists_nat_pow_near` constructs the dyadic level from the actual observed
variance. The proved level covers that variance and is at most twice the larger
of it and the original positive regularization. The final radius is selected
from actual data; no variance-bound or level-selection certificate is an input.
The [actual Markov bridge](MARTINGALE_SELF_NORMALIZED.md) reuses the original
Poisson row-variance identity and endpoint-event inclusion. Its regression has
different variances in the original two state rows. The pinned toolchain and
default import closure are preserved. Scalar absolute bounds are explicit;
vector/matrix, unbounded and exact Gaussian-mixture extensions remain open.


### Integrated self-normalized confidence on the P2 branch

The independent P2 branch incorporates canonical upstream
`e61b1940d4d73d6afabf8628d91c37f6e51eb4ca`, whose exact parent is
`3b124ebb34fdeb9b64ac4c6ab4b04deabdb1097d`. Both new proof modules and the
regression are retained byte-for-byte. The existing Freedman, predictable
Poisson variance and endpoint-event contracts are unchanged. All ten incoming
contracts are appended after all 1,144 earlier pins, including the actual
Sinkhorn, Sobolev and McKean–Vlasov contracts. Native transport metrics, gluing
and completeness are unchanged. Row 4.17 advances Unassessed→Partial and 4.18
gains actual variance-adaptive confidence evidence; P2 labels stay unchanged.
Full integrated quality gates pass. Dependency pins are unchanged. These shared
bounds alone establish no particle, propagation-of-chaos or nonlinear mean-field sampling conclusion.


## Native matrix, graph and kernel interfaces for powered mixing

The audit found the required structures already present in the pin:
`Matrix.rowStochastic`, `Matrix.IsIrreducible`, `Matrix.IsPrimitive` and
`Kernel.IsIrreducible`. The [matrix bridge](../OptimizationDynamics/Probability/FiniteKernelMatrix.lean)
reuses native submonoid power closure, `Matrix.vecMul_vecMul`,
`Kernel.pow_succ_apply_eq_lintegral`, `lintegral_fintype`, PMF singleton masses
and `Measure.ext_of_singleton`. Every original matrix power defines exactly
the native kernel power. No matrix or Markov-power engine is duplicated.

The native graph criterion `isIrreducible_iff_exists_pow_pos` connects the
[existing irreducibility objects](../OptimizationDynamics/Probability/FiniteIrreducible.lean).
The native kernel definition allows time zero, so the converse uses original
stochastic mass to construct positive return paths. The
[positive-holding extension](../OptimizationDynamics/ForMathlib/LinearAlgebra/Matrix/Primitive.lean)
uses native positive matrix-power entries and finite supremum to construct a
common primitive exponent; no quiver/path theory is rebuilt. Native finite
infimum constructs a positive common column component of the original power.

The [powered convergence module](../OptimizationDynamics/Convergence/MarkovChain/Primitive.lean)
reuses the existing finite Doeblin theorem, original one-step nonexpansion,
native function iterate identities and `IsInvariant.unique_of_minorization`.
The original chain's invariant law is constructed by the existing finite
existence theorem. Complete blocks and remaining original steps give the
natural-division exponent at every horizon. The [regressions](FINITE_PRIMITIVE_MIXING.md)
prove absence of any one-step common component for a lazy three-cycle while
obtaining a two-step rate, identify its constructed uniform invariant law,
and retain a periodic irreducible toggle. General period/gcd calculus and
general-state mixing are not claimed. The toolchain and dependencies are unchanged.


### Integrated native powered mixing on the P2 branch

The independent P2 branch incorporates canonical upstream
`8632900dd1188becf53f03adc8fefbcdd278400c`, whose exact parent is
`e61b1940d4d73d6afabf8628d91c37f6e51eb4ca`. All five new proof modules and
the regression are retained byte-for-byte after full review. The canonical
tree and commit objects are independently reproduced exactly from the published
changes and metadata. No first-agent branch ref is changed.

All 18 incoming contracts are appended after all 1,161 prior pins, including the
original law-dependent MFG equilibrium, Sinkhorn, Sobolev and actual probability
contracts. Original transport metrics, gluing and completeness, MFG occupancy
and full-history APIs, and existing one-step mixing contracts are unchanged.
Entry 4.08 advances Unassessed→Partial and 4.10 gains original powered-mixing
evidence; P2 status labels are unchanged. The full integrated gates precede the
merge commit. Primitivity, or the sufficient graph-and-positive-holding criterion,
is explicit; general return-time period/gcd theory and general-state mixing
remain. This finite-chain foundation alone establishes no interacting particle,
propagation-of-chaos or nonlinear mean-field sampling conclusion.

## Finite transition-power Poisson construction and periodic sampled limits

The [powered Poisson module](../OptimizationDynamics/Probability/FinitePoissonPower.lean)
reuses the existing finite Green-series solver for an original transition power.
Native `Matrix.mulVec_mulVec`, `Matrix.one_mulVec`, function iterate identities
and `Finset.sum_range_sub'` identify original observable powers and telescope a
finite original orbit of the powered bias. Original probability expectations
give supremum-norm nonexpansion and the block-length-scaled bias bound. The
existing one-step centered uniqueness theorem is applied to the powered
harmonic difference. No second infinite-series engine is introduced.

The [holding module](../OptimizationDynamics/Probability/FiniteLazy.lean) uses
native matrix addition, scalar multiplication, vector action and quiver
`Prefunctor.mapPath`. The native path API was read before the bridge was added;
the local induction proves only preservation of length by that existing map.
The earlier native positive-holding primitive criterion supplies a common
positive power. Exact invariant-law equivalence and residual rescaling recover
the original chain, including periodic chains. The
[irreducible Poisson construction](FINITE_IRREDUCIBLE_POISSON.md) constructs
solutions from original graph data and proves their original centered uniqueness.

The [sampled extension](../OptimizationDynamics/Convergence/MarkovChain/Irreducible.lean)
reuses the original finite-kernel integral bridge and existing actual-path
Poisson martingale strong law. A native-matrix instance forwards the existing
finite `IsMarkovKernel` instance without depending on semireducible `Matrix`
unfolding during typeclass search. The periodic three-cycle regression computes
the constructed original bias, proves the original Green series is not summable,
and establishes the actual sampled mean without a supplied bias. The original
toolchain, external dependencies and all earlier pinned contracts are retained.

## Native finite row variances and constructed irreducible confidence

The [finite variance module](../OptimizationDynamics/Probability/FiniteVariance.lean)
uses mathlib's existing `ProbabilityTheory.variance`. The native
`Moments/Variance` second-moment theorem was read before adding the bridge.
`MemLp.of_bound` supplies the finite observable's second moment; native
`variance_eq_sub` and the existing finite-kernel integral identity give exactly
the original row expression. A native finite supremum of nonnegative-real
variances constructs the budget. Original expectation monotonicity bounds it
by the squared supremum norm. No variance definition or moment engine is copied.

The [irreducible confidence module](IRREDUCIBLE_MARKOV_CONFIDENCE.md) reuses the
proved original-data Poisson existence theorem and all four existing actual-path
Poisson concentration interfaces. Native original row variances identify their
conditional-variance expressions. The centered bias is constructed independently
of the initial law and confidence parameters. Tests compute the constructed
bias and unequal native row variances for original asymmetric rows, and zero
native row variance for a periodic toggle. These extensions keep the same
toolchain and dependency revisions and preserve all previous pinned statements.


### Integrated original irreducible Poisson and confidence on the P2 branch

The independent P2 branch incorporates canonical upstream
`5b8d28eca5dbf2396834fd529d63548750029220` and its direct child
`99d48f761b1cd415dcced3ac0fb8785a9b6e68b7`. Their first parent is
`8632900dd1188becf53f03adc8fefbcdd278400c`. Both canonical trees and commit
objects were independently reproduced exactly and checked with `git fsck`.
All six new proof modules, the matrix-to-kernel instance extension, and both
regressions were read in full and are byte-exact canonical source.

All 37 incoming contracts are appended after all 1,210 earlier names and
statements, including the actual L² law lifts, coherent Lions derivatives,
transport directions, finite MFG policies, Sinkhorn and Sobolev contracts.
The original probability, coupling, metric, PDE and control definitions are
preserved. Default imports and dependency revisions are unchanged. The full
integrated quality gates pass.

Entries 4.07, 4.09, 4.14 and 4.18 gain original finite-chain evidence; all status
labels remain unchanged. In particular P2 stays 2 Checked, 39 Partial, 23 Open.
Periodicity is allowed for the original-chain Poisson, empirical-limit and
confidence conclusions. The holding chain is an internal solver construction;
original one-time mixing is not asserted. General-state and unbounded extensions,
sharper confidence constants and finite interacting-particle/propagation estimates
remain separate.

## Native characteristic remainders and a martingale Gaussian limit

Mathlib's pinned `Probability/CentralLimitTheorem` was read in full. It supplies
an i.i.d. real CLT, including zero variance. Its independence-based product
argument does not prove the present original martingale result. The
[Taylor bridge](../OptimizationDynamics/ForMathlib/Analysis/SpecialFunctions/Complex/CharacteristicTaylor.lean)
instead specializes native `Complex.exp_bound` at order three. The
[conditional characteristic proof](../OptimizationDynamics/Probability/MartingaleCharacteristic.lean)
reuses native conditional additivity, general scalar multiplication,
`Complex.ofRealCLM.comp_condExp_comm`, conditional norm bounds, bilinear complex
pull-out and `integral_condExp`. No conditional expectation or series engine is
reimplemented. The bound on the actual characteristic recursion is derived from
original conditional means, second moments and increment bounds.

The [martingale CLT](../OptimizationDynamics/Probability/MartingaleCentralLimit.lean)
uses native square-root identities, complex `tendsto_one_add_div_pow_exp`, actual
pushforward characteristic functions and
`TendstoInDistribution.of_tendsto_charFun`. Native Gaussian characteristic
functions identify the canonical limit law, including variance zero. The
[actual Markov extension](MARTINGALE_CENTRAL_LIMIT.md) reuses the existing native
conditional original row-variance identity and exact Poisson telescoping. Native
`tendstoInMeasure_of_tendsto_ae` and Slutsky transfer the limit after the bounded
endpoint correction vanishes. These native APIs were read before use.

This original proof retains its common conditional second moment hypothesis;
the varying-variance extension below supplies the stronger bounded result.
The periodic five-state regression has
original row laws with different fourth moments and the same variance. It tests
the actual sampled Gaussian limit from raw graph data and every initial law.
No external probability implementation, toolchain change or new axiom is added.

## Actual averaged predictable variance and finite irreducible Gaussian limits

The [varying-variance martingale CLT](../OptimizationDynamics/Probability/MartingaleVarianceCentralLimit.lean)
reuses the existing native conditional-square sum as its predictable variance.
Native conditional nonnegativity and `condExp_le_nonneg_const` derive its
original increment and horizon bounds. The native real exponential remainder
controls compensation, while native complex bilinear conditional pull-out and
the tower identity accumulate the actual compensated characteristic error.
No alternate variance object, series implementation or assumed approximation
is introduced.

The pinned `TendstoInMeasure.exists_seq_tendsto_ae`,
`Filter.tendsto_of_subseq_tendsto` and
`tendsto_integral_of_dominated_convergence` statements were read before use.
They replace the random variance compensation under bounded oscillating phases,
without a new convergence-in-measure or uniform-integrability engine. Native
Gaussian characteristic functions and Levy convergence identify the limit.

The [finite sampled extension](../OptimizationDynamics/Convergence/MarkovChain/VarianceCentralLimit.lean)
reuses the previously constructed invariant law and original centered Poisson
bias, actual conditional row variances, and the raw irreducible sampled strong
law. Applying that law to the native row variances derives the martingale
variance criterion for every observable and initial probability. Native Slutsky
handles the original bounded endpoint correction. Unequal row variances give
the computed Gaussian variance `10/27`; a periodic toggle gives variance zero.
All previous pinned contracts, the toolchain and dependency revisions remain.
General Lindeberg and unbounded-increment martingale forms remain further scope.

## Integrated canonical martingale and finite Markov limit proofs

Canonical revisions `1f72e347d777cbca14c69e1ceef9a4c907c0e921` and
`5e24787ec7f140d992ef211d9e9f411a93daafc5` retain the earlier common-variance
APIs and add convergence from the actual averaged native predictable variance.
The finite irreducible result constructs the invariant probability and centered
original bias, derives row-variance convergence from the original sampled strong
law, and constructs the canonical Gaussian limit for every observable and
initial probability. Unequal row variances and periodic zero-variance chains
are included. General Lindeberg, triangular-array and unbounded-increment forms
remain further scope.

The seven new proof modules, original Freedman helper refactor and both
regressions retain their canonical sources. The new `inDistribution` taxonomy
key preserves every earlier key. Nineteen contracts follow all 1,272 prior pins;
old statements, native Sobolev and weak PDE Nash results and permanent theorem
identities are preserved. Original toolchain and dependency pins are unchanged.
Only entry 4.15 gains coverage; P2 stays 2 Checked, 40 Partial, 22 Open.

## Integrated real Brownian construction on the pinned toolchain

The [Brownian integration](BROWNIAN_MOTION.md) uses selected proofs from
`RemyDegenne/brownian-motion` at exact revision
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`. Its original toolchain is v4.36.0-rc2
with mathlib `6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b`. The complete project is
not a dependency or a claimed compatible build. An isolated selected construction
closure compiled under the root's unchanged v4.34.1 pin before integration.

The integrated closure contains 23 attributed proof modules. It reuses pinned
mathlib's native `BrownianReal.projectiveFamily`, projective-family consistency,
Gaussian distributions, Brownian predicates, Kolmogorov moment predicates,
compact systems, contents, and continuous-path measurable equivalence. The
missing compact-system cylinder and content proofs and Kolmogorov extension are
selected ports from the exact newer mathlib revision above. The existing native
cylinder/content definitions are retained. The upstream continuity, Gaussian
moment and Brownian construction proofs are ported with source notices.

Compatibility edits change imports, old extended-nonnegative-real sum and
summability theorem names, one native measurability argument, and two explicit
nonnegative exponent facts needed by the pinned congruence tactic. The original
Brownian finite-dimensional Gaussian construction is replaced by the exact
pinned native family, avoiding its duplicate upstream modules. Original proof
sources, revisions, Apache-2.0 attribution and modification notices are retained
in every port; the full semantic axiom audit includes every ported declaration.

The public path-space interface proves probability, coordinate Brownian laws,
uniqueness and the actual natural-filtration martingale property of the original
upstream Wiener measure. Native continuous-path evaluation measurability and
the exact native evaluation sigma algebra prove uniqueness without a measurable
continuous-function-range assumption. Tests use actual Gaussian increments,
conditional expectations, full future/history independence and covariance.

The source README and `StochasticIntegral/StochasticIntegral.lean` at the same
revision were inspected. That file gives an axiomatic characterization; it does
not construct an Itô integral or prove Itô's formula. The README explicitly says
stochastic integration and Itô's lemma are in progress. No such characterization
is counted as a completed integral, and no stochastic calculus is rebuilt from
scratch. Broader proved upstream calculus and SDE compatibility remain to audit.
