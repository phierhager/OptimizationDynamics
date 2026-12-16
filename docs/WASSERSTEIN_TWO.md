# Quadratic transport and extended W2 geometry

[TwoTriangle](../OptimizationDynamics/ForMathlib/Probability/Wasserstein/TwoTriangle.lean)
defines `wassersteinTwoEDist μ ν` as the square root of the existing
`wassersteinTwoCost μ ν`. It reuses the original measure coupling and squared-cost
infimum in [Two](../OptimizationDynamics/ForMathlib/Probability/Wasserstein/Two.lean).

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

[WassersteinTwoGeometry](../OptimizationDynamicsTest/WassersteinTwoGeometry.lean)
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

## Remaining scope

The finite-second-moment W2 metric domain, completeness, convergence criteria,
general Wp geometry and Polish-space optimal-plan existence remain separate
developments. No complete-space instance or general optimal plan is assumed.
Geodesics, displacement convexity, barycenters, JKO minimizer existence and PDE
limits remain in the [P2 dependency plan](P2_FORMALIZATION.md). Entry 23.01 stays
Partial.
