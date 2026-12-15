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

[AumannCompact](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannCompact.lean)
proves weak compactness of the raw integral for a finite source measure and a complete real
Hilbert target. It assumes that the fibers are closed and convex almost everywhere and
that `‖x‖ ≤ b ω` for every feasible `x`, almost everywhere, where `b` belongs to `L²`.
The radii may be unbounded. Uniform real norm bounds give immediate corollaries.

The weakly compact set is `toWeakSpace ℝ E '' aumannIntegral μ M`, using the existing weak
topology. It follows that the raw integral is norm closed. In a finite-dimensional Hilbert
target it is norm compact. These are statements about actual selection integrals, with no
closure in their definition. They require no source topology, target separability, target
measurable structure, correspondence measurability, or fiber nonemptiness. The resulting
compact set may be empty; the earlier constructed-selection theorem provides nonemptiness
under its own hypotheses.

The proof identifies the raw integral with the continuous linear image of the feasible
subset of `L²`. Almost-everywhere subsequences from `L²` convergence prove that this subset
is closed. Fiber convexity gives convexity, and the scalar `L²` envelope bounds its norm.
Existing Hilbert reflexivity gives weak compactness. Integration, realized through mathlib's
Holder pairing with the constant one function, is continuous and weak-to-weak continuous.
No alternate weak topology, reflexivity predicate, or integral definition is introduced.

Raw closedness and weak compactness under merely `L¹` envelopes, extensions beyond Hilbert
targets under suitable hypotheses, and finite-dimensional nonatomic convexification remain
open in this integration interface.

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
the finite-measure hypothesis cannot be dropped. A Dirac example allows nonclosed fibers
away from its atom, checking that closedness is required only almost everywhere.

Selected basic arguments are adapted from the Apache-2.0 TauCeti selection-expectation file
at `414a5ac22febf8b4613e50bf57ea1d1e7caa7175`; the local files preserve the original notices,
authors, revision, and modification notes. The original source closes the set of selection
integrals. The local construction and raw formulas are checked on the pinned Lean/mathlib
v4.34.1 without importing the newer project. See the [compatibility audit](UPSTREAM_COMPATIBILITY.md).
