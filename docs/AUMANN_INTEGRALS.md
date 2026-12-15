# Integrable selections and the raw Aumann integral

[IntegrableSelections](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/IntegrableSelections.lean)
and [Aumann](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/Aumann.lean) work in the
existing `OptimizationDynamics.Correspondence` namespace. The source is an arbitrary measurable
space with an arbitrary measure `μ`.

`integrableSelections μ M` consists of functions `f` that are Bochner integrable and satisfy
`f ω ∈ M ω` almost everywhere. `aumannIntegral μ M` is the set of their actual integrals:

```text
{ integral f | f is integrable and f ω ∈ M ω almost everywhere }.
```

No closure is taken in this definition. Almost-everywhere membership allows empty fibers
on a null event. It also makes the integral invariant under changes of fibers on null sets.
The functions need no topology on their source, and the measure is not completed.

## Bounds and constructed selections

`IsIntegrablyBounded μ M` means that the lower integral of
`ω ↦ ⨆ x ∈ M ω, ‖x‖ₑ` is finite. Effros measurability makes this extended norm envelope
measurable, even with empty, nonclosed, or unbounded fibers. For Effros correspondences, the
condition is equivalent to an integrable real function `b` satisfying
`‖x‖ ≤ b ω` for every `x ∈ M ω`, almost everywhere. A scalar integrable envelope is also a
direct sufficient condition without a measurability assumption on the correspondence.
For finite measures, a fixed bounded set containing the fibers almost surely is sufficient.

Every almost-everywhere strongly measurable almost-sure selection of an integrably bounded
correspondence is integrable. In a complete separable normed group with its Borel measurable
structure, closed Effros-measurable fibers that are almost surely nonempty have a constructed
measurable integrable selection under this bound. The proof repairs empty fibers by `{0}`
on their measurable null event and applies KRN. The selector is measurable for the original
source sigma-algebra. If every fiber is nonempty, a separate form gives membership at every
parameter. Neither statement assumes a selection or a finite source measure.

The integrable selections admit measurable, and even null measurable, event gluing.
Almost-sure convexity of the fibers makes both the set of integrable selections and the raw
Aumann integral convex; nonatomicity is not required for this convex-fiber result.

## Raw integral formulas

The library proves the following formulas and bounds with their stated assumptions:

| Result | Scope |
| --- | --- |
| Nonempty raw integral | Constructed from closed Effros fibers, almost-sure nonemptiness, and an integrable bound in a separable Banach target. |
| `aumannIntegral μ (fun ω ↦ {f ω}) = {∫ f}` | `f` is integrable. |
| `aumannIntegral (dirac ω) M = M ω` | Complete real normed target; source singletons measurable. No regularity or convexity of `M`. |
| `aumannIntegral μ (fun _ ↦ K) = K` | `μ` is a probability, the target is complete, and `K` is closed and convex. `K` need not be bounded or nonempty. |
| `closure (aumannIntegral μ (fun _ ↦ K)) = closure K` | Probability measure, complete target, convex `K`. Closure remains explicit. |
| `aumannIntegral μ (fun ω ↦ Icc (l ω) (u ω)) = Icc (∫ l) (∫ u)` | Integrable real endpoints ordered almost everywhere; arbitrary measure. Every resulting point is an actual selection integral. |
| Norm ball containment | Radius is the real value of the finite integral of the extended fiber norm envelope. |
| Compact closure | An integrable bound and a proper target give compactness of the closure of the raw integral. This is not a raw closedness theorem. |

The raw integral is monotone under almost-sure fiber inclusion and unchanged by almost-sure
fiber equality.

## Weak compactness and raw closedness

[AumannCompactL1](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannCompactL1.lean)
proves weak compactness of the raw integral for an arbitrary source measure and a complete
real Hilbert target. It assumes that the fibers are closed and convex almost everywhere and
that `‖x‖ ≤ b ω` for every feasible `x`, almost everywhere, where `b` is integrable. The radii
may be unbounded, need not belong to `L²`, and may vanish on positive-measure regions.

The weakly compact set is `toWeakSpace ℝ E '' aumannIntegral μ M`, using the existing weak
topology. It follows that the raw integral is norm closed. In a finite-dimensional Hilbert
target it is norm compact. These are statements about actual selection integrals, with no
closure in their definition. They require no source topology, target separability, target
measurable structure, correspondence measurability, or fiber nonemptiness. The resulting
compact set may be empty; the earlier constructed-selection theorem provides nonemptiness
under its own hypotheses.

The first step, [AumannCompact](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannCompact.lean),
proves the result for an `L²` envelope over a finite source measure. Uniform real norm bounds
give corollaries under that finite-measure assumption. This proof identifies the raw integral
with the continuous linear image of the feasible
subset of `L²`. Almost-everywhere subsequences from `L²` convergence prove that this subset
is closed. Fiber convexity gives convexity, and the scalar `L²` envelope bounds its norm.
Existing Hilbert reflexivity gives weak compactness. Integration, realized through mathlib's
Holder pairing with the constant one function, is continuous and weak-to-weak continuous.
No alternate weak topology, reflexivity predicate, or integral definition is introduced.

The `L¹` extension chooses a measurable representative `b'` and uses `‖b'‖` as a density.
The resulting measure is finite even when the original measure is infinite. Fibers are
rescaled as the preimages `{x | ‖b' ω‖ • x ∈ M ω}` and have norm at most one almost everywhere
for the weighted measure. Existing Bochner density formulas give exact equality of the two
raw Aumann integrals. Zero density is handled explicitly: the bound forces original
selections to vanish there, and one feasible selection supplies zero membership. If there
are no feasible selections, the original raw integral is empty. The proof thus needs neither
a strictly positive density nor a supplied selector, and does not infer feasibility on an
ignored zero-density event. The public measure-change identity states its zero-feasibility
hypothesis explicitly.

Extensions beyond Hilbert targets under suitable hypotheses and finite-dimensional
nonatomic convexification remain open in this integration interface.

## Nonatomic splitting foundation

[Atomless](../OptimizationDynamics/ForMathlib/MeasureTheory/Measure/Atomless.lean) defines
intrinsic atomlessness: every positive measurable set has a measurable subset of strictly
smaller positive measure. For finite measures, Sierpinski's theorem constructs a measurable
subset of every intermediate real mass. It also constructs finite disjoint measurable
partitions with pieces of arbitrarily small mass. Finite sums and finite measures absolutely
continuous with respect to a finite intrinsically atomless measure preserve atomlessness.
Measurable restrictions preserve it without a finite total-mass assumption.

[AtomlessRegular](../OptimizationDynamics/ForMathlib/MeasureTheory/Measure/AtomlessRegular.lean)
proves that null singletons suffice for intrinsic atomlessness when the measure is outer
regular, the source is Lindelof, and open sets are measurable. A countable cover by small
open neighborhoods gives a positive proper subset. This supplies an actual instance for
Lebesgue measure on the real line, including its finite interval restrictions. Null
singletons are not used as a sufficient condition on an arbitrary measurable space.

## Lyapunov splitting and nonatomic integration

[Measure Lyapunov](../OptimizationDynamics/ForMathlib/MeasureTheory/Measure/Lyapunov.lean)
constructs a simultaneous proportional split for any finite family of finite intrinsically
atomless measures. Given a measurable `A` and `0 ≤ t ≤ 1`, it produces a measurable `B ⊆ A`
with `μᵢ.real B = t * μᵢ.real A` for every component. The family need only have a `Finite`
instance; neither an enumeration nor a nonempty index type is supplied. The vector of
measurable-set masses has a convex range. A finite rounding argument eliminates fractional
pieces until at most the number of components remain; repeated small-mass refinement and
continuity of measures give an exact limit set. Compactness of this range is not proved here.

[Integral Lyapunov](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/Lyapunov.lean)
extends this result to finitely many signed integrable real functions. Their positive and
negative parts define finite absolutely continuous atomless measures. Finite-dimensional
continuous linear coordinates then give a simultaneous proportional split for any Bochner
integrable map into any finite-dimensional real normed target. This target need not be
Hilbert, and the integrand may be unbounded and change sign. Its measurable-set integral
range is convex. These proportional results use a finite source measure and a constant `t`.

[Weighted L2 splitting](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/LyapunovWeightedL2.lean)
constructs a measurable set `A` with `∫_A f = ∫ w • f` when `f` belongs to `L²`, the target is
any finite-dimensional real normed space, the source is finite and intrinsically atomless,
and `w` is almost-everywhere strongly measurable with values in `[0,1]` almost everywhere.
The feasible scalar `L²` weights that preserve the vector integral form a closed, convex,
bounded set. Existing Hilbert reflexivity gives weak compactness, and Krein–Milman gives
an extreme weight. Finite-dimensional perturbations supported on small disjoint positive
sets force it to be binary almost everywhere. Its measurable level set is the required `A`.

[Weighted integrable splitting](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/LyapunovWeighted.lean)
extends this to every Bochner integrable `f` by using the norm of a strongly measurable
representative as a density. The weighted measure is finite and atomless, and the scaled
integrand is bounded. The proof handles zero density explicitly: the original integrand
vanishes almost everywhere there, so exact Bochner density identities transfer the event
back to the original measure. The same event can preserve every vector integral in a finite
family. No target measurable structure, source topology, supplied event, or new `L¹` dual
representation is required.

[Lyapunov partitions](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/LyapunovPartition.lean)
construct a measurable partition from nonnegative almost-everywhere strongly measurable
weights `wᵢ` summing almost everywhere to one. For integrable maps `fⱼ` indexed by the same
finite nonempty type, the partition satisfies every cross identity
`∫_(Aᵢ) fⱼ = ∫ wᵢ • fⱼ`. Its glued integral is `∫ Σᵢ 1_(Aᵢ) fᵢ = Σᵢ ∫ wᵢ • fᵢ`.
Both `Fin m` with `m ≠ 0` and arbitrary finite nonempty outcome types are supported.
The events are disjoint and cover the source everywhere, including null regions where
the input weights need not be nonnegative or sum to one. The source sigma-algebra is not
completed, and no partition is supplied.

[Aumann Lyapunov](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannLyapunov.lean)
proves Richter–Aumann convexity of the raw Aumann integral over a finite intrinsically
atomless measure in any finite-dimensional real normed target. The fibers may be nonconvex,
nonclosed, empty, or nonmeasurable, and no scalar envelope or selection is assumed.
For two actual integrable selections, a Lyapunov split of their difference constructs the
measurable event on which they are glued to attain the requested convex combination.

For an atomless probability measure, a finite constant fiber `K` has raw integral exactly
`convexHull ℝ K`. Every hull point is an actual selection integral. This finite constant-set
result does not assert convex-hull invariance for general moving fibers. Moving-fiber
purification and closedness for general nonconvex compact-valued
correspondences remain to be formalized.

## Attained linear interchange

[AumannMaximum](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannMaximum.lean)
assumes a separable real Banach target with its Borel structure, nonempty compact fibers at
every parameter, Effros measurability, and an integrable norm bound. For every continuous
linear functional `L`, it constructs a measurable integrable selection `f` that maximizes
`L` on each fiber. Its integral belongs to the raw Aumann integral and maximizes `L` there.
The existing Berge pointwise maximum-value function is integrable and

```text
L (∫ f) = ∫ maximumValue(M, L) = sSup (L '' aumannIntegral μ M).
```

The source measure is arbitrary, the fibers need not be convex or share a compact container,
and no maximizer is supplied. This is an attained support-interchange theorem for the raw
integral, proved using the existing varying-constraint measurable optimization construction,
continuous-linear-map integration, and integral monotonicity. No second support-function,
value, optimizer, or correspondence definition is introduced.

## Regressions and provenance

[Aumann tests](../OptimizationDynamicsTest/Aumann.lean) cover integrable nonzero selections
under infinite counting measure; fibers empty away from a Dirac atom, with no everywhere
selector; the zero measure with all fibers empty; and a raw open-interval integral whose
closure adds an endpoint. An atomic example preserves nonconvexity of two-point fibers.
For a nonintegrable measurable `g`, `{0, g}` admits an integrable zero selection but no
integrable uniform norm bound, while `{-g, g}` has no integrable selection. An unnormalized
two-atom measure checks that the interval formula uses integrals rather than averages.
In an arbitrary separable Banach space, moving fibers `{0, a ω}` give a constructed integrable
selection with linear payoff `∫ max 0 (L (a ω))`.

[Compactness tests](../OptimizationDynamicsTest/AumannCompact.lean) cover arbitrary families
of closed Hilbert subspaces intersected with the unit ball, without a measurable family
assumption; an essentially unbounded square-integrable interval radius; and a weakly compact
raw unit-ball integral that is not norm compact in infinite dimensions. Over infinite
counting measure, the constant fiber `[0,1]` has unbounded actual selection integrals, so
the uniform-bound theorem needs its finite-measure hypothesis. A Dirac example allows
nonclosed fibers away from its atom, checking that closedness is required only almost everywhere.

[Integrable-envelope tests](../OptimizationDynamicsTest/AumannCompactL1.lean) cover arbitrary
families of closed Hilbert subspaces with integrable radii over arbitrary measures, without
a measurable correspondence hypothesis. Positive decaying intervals over infinite counting
measure have a compact raw integral containing the actual integral `2`. The radius
`x ↦ x^(-1/2)` on `(0,1)` is proved integrable and not square-integrable, and its interval
integral is compact. A zero-density region may have an unbounded scaled fiber because it
has zero weighted measure. A separate counting-measure example has a zero envelope and an
empty fiber at one atom: its raw integral is empty, checking that the proof does not erase
infeasibility where density vanishes.

[Atomless tests](../OptimizationDynamicsTest/Atomless.lean) construct every prescribed
intermediate Lebesgue mass inside the unit interval and finite small-mass partitions with
exact union and disjointness. Finite integrable density changes of this measure may vanish
on positive-measure regions and still admit all intermediate masses. A Dirac measure has
no measurable set of mass one half and is proved not intrinsically atomless.

[Lyapunov tests](../OptimizationDynamicsTest/Lyapunov.lean) construct one splitting event for
two overlapping interval measures, handle an empty component family, and split an unbounded
signed integrand in the real product space with its supremum norm. On the nonatomic unit
interval, fibers `{-1,1}` have the full raw interval integral `[-1,1]`, and three planar
choices attain their barycenter. Under a Dirac measure, the two-point raw integral remains
two-point and excludes zero.

[Weighted Lyapunov tests](../OptimizationDynamicsTest/LyapunovWeighted.lean) construct an
event of mass `1/2` with signed moment `1/12` from a nonconstant weight. A truncated
`x^(-1/2)` integrand is proved integrable and not square-integrable, and vanishes on a region
of positive measure. The constructed event still preserves its weighted integral. An
unattainable mass checks the necessity of the `[0,1]` weight bound. State-dependent binary
weights and planar vector costs give an everywhere partition preserving all cross integrals
and the glued cost, even though weights are negative outside the source probability's
support. An empty outcome type cannot partition a nonempty source.

Selected basic arguments are adapted from the Apache-2.0 TauCeti selection-expectation file
at `414a5ac22febf8b4613e50bf57ea1d1e7caa7175`; the local files preserve the original notices,
authors, revision, and modification notes. The original source closes the set of selection
integrals. The local construction and raw formulas are checked on the pinned Lean/mathlib
v4.34.1 without importing the newer project. See the [compatibility audit](UPSTREAM_COMPATIBILITY.md).
