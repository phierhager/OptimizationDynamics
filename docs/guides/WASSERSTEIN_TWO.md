# Quadratic transport and extended W2 geometry

[TwoTriangle](../../OptimizationDynamics/Foundations/Probability/Wasserstein/TwoTriangle.lean)
defines `wassersteinTwoEDist μ ν` as the square root of the existing
`wassersteinTwoCost μ ν`. It reuses the original measure coupling and squared-cost
infimum in [Two](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Two.lean).

## The actual square-root triangle

On a second-countable pseudo-metric space with Borel measurable structure that is
standard Borel, extended W2 satisfies

`wassersteinTwoEDist p r ≤ wassersteinTwoEDist p q + wassersteinTwoEDist q r`.

Only `p` and `q` must be finite measures. Their masses may differ, the state space
may be empty, and integrated costs may be infinite. No optimal plan or supplied
joint law is assumed. The proof constructs a joint measure from each pair of
compatible couplings using [measure gluing](WASSERSTEIN_GLUING.md), applies native
L2 Minkowski to its three coordinates, and passes to the actual coupling infima.
The square-root order isomorphism preserves these infima, including empty ones.

The squared cost itself fails the ordinary triangle inequality. The Dirac
probabilities at `0`, `1`, and `3` have squared endpoint cost `9` and squared
leg costs `1` and `4`. Their W2 triangle is sharp: `3 = 1 + 2`.

## Comparison, separation and Dirac optima

For Borel measures in a second-countable pseudo-metric space, if the first
marginal is a probability, the native probability Lp exponent comparison on each
coupling gives

`wassersteinOneEDist μ ν ≤ wassersteinTwoEDist μ ν`.

This includes infinite costs and requires neither moment bounds nor optimal
plans nor a standard Borel hypothesis. For two probabilities the proved W1
separation theorem implies `wassersteinTwoCost μ ν = 0 ↔ μ = ν` and
`wassersteinTwoEDist μ ν = 0 ↔ μ = ν`.

Transport from a probability `μ` to `δ_b` has exactly its second-moment cost
about `b`, including infinite second moments. The actual measure
`μ.map (fun x ↦ (x,b))` is proved to be a coupling and to attain that value.
The exact Dirac calculation needs measurable opens and measurable singletons;
it needs no countability, standard Borel or completeness hypothesis.

The shared helper `IsCoupling.lintegral_eq_of_dirac_right` proves a more general
fact: every coupling to `δ_b` integrates a cost exactly against the first
marginal's slice at `b`. Only that slice must be measurable. This helper needs
no metric, normalization or finite-cost hypothesis, and now also supplies the
existing W1 Dirac proofs with their original public statements preserved.

## Independent checks and provenance

[WassersteinTwoGeometry](../../OptimizationDynamicsTest/Transport/WassersteinTwoGeometry.lean)
checks the failed squared triangle and sharp W2 triangle. A probability with
half its mass at `1` and half at `3` has W1 distance `2` and squared W2 cost `5`
to `δ₀`; it proves the strict W1/W2 comparison and the actual optimizer's value.
Other checks cover zero mass, an empty state space, and infeasible legs through
the zero measure whose costs are both infinite. A mass-two joint law refutes
the supporting L1/L2 comparison without probability normalization.

Four standard headline results are tagged `@[folklore]` with reviewed titles.
They and eleven supporting construction contracts are pinned. The implementation
reuses native Lp comparison and Minkowski, the proved finite measure gluing, and
the existing W1 separation theorem at the pinned mathlib revision in the
[P2 integration record](P2_FORMALIZATION.md).

## The actual second-moment metric and JKO bridge

[TwoMetric](../../OptimizationDynamics/Foundations/Probability/Wasserstein/TwoMetric.lean)
constructs `WassersteinTwoProbability o` from a native probability and its finite
second moment about `o`. It derives finite first moment by Lp comparison.
No first-moment proof or metric certificate is supplied as input. On a
second-countable metric space with Borel measurable structure that is standard
Borel, the proved transport triangle, separation and finite-cost bound construct
actual extended and real metric instances. Completeness of the state space is
not required for this construction.

The extended metric is exactly `wassersteinTwoEDist` on the native measures,
and its real squared distance is exactly the original
`(wassersteinTwoCost μ ν).toReal`. Finite second moment is independent of the
basepoint. An actual rebasing isometry preserves the native probability, and
actual Dirac probabilities give an isometric embedding of the state space.
The map to `WassersteinOneProbability o` derives its moment proof and is proved
1-Lipschitz. Composing with the proved W1 weak projection gives weak continuity
of the native probability projection without replacing its native topology.

An explicit equivalence covers the entire original `secondMomentProbabilities o`
set of measures. [The metric JKO bridge](../../OptimizationDynamics/Dynamics/OptimalTransport/Metric.lean)
then proves that the original `IsJKOStep` is exactly the metric proximal objective
on this domain, with squared W2 distance as penalty. This theorem establishes
identity of the two optimization problems; general existence is still missing.

[WassersteinTwoMetric](../../OptimizationDynamicsTest/Transport/WassersteinTwoMetric.lean)
checks the actual two-atom squared distance `5`, the derived W1 distance `2`,
rebasing to `100` with second moment `9605` and unchanged distance, and coverage
of every original-domain measure by the explicit equivalence. It constructs the
metric over incomplete `ℚ` and proves existence and uniqueness of the original
zero-energy JKO step by comparison with every feasible measure.

This extension adds six folklore headlines and twelve pinned supporting
contracts, including the original pointwise squared-distance bound now exposed
for reuse. The W1 inclusion and weak projection reuse the earlier metric and
Portmanteau proofs.

## Remaining scope

[General probability/Polish optimal plans](POLISH_TRANSPORT.md) are constructed
for extended nonnegative lower-semicontinuous costs. [Constructed quadratic
limits and W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) prove completeness
of this original metric on complete second-countable Borel metric states.
Original coupled fast Cauchy subsequences construct the actual limit law and
derive its second moment. Reverse weak-plus-moment convergence criteria and
general Wp geometry remain separate. The metric construction itself needs
neither state completeness nor an optimal plan.
[Banach displacement geodesics and convex potential inequalities](DISPLACEMENT_GEODESICS.md)
are constructed. General geodesic-state geometry, entropy/interaction displacement
convexity, barycenters, JKO minimizer existence and PDE limits remain in the [P2 dependency plan](P2_FORMALIZATION.md). Entry 23.01 stays
Partial.
