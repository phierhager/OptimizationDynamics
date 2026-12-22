# Weak compactness and constructed optimal measure couplings

[Compact](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Compact.lean)
constructs cost-minimizing couplings between probabilities on two complete,
second-countable metric spaces with their Borel measurable structures. The two
spaces may differ. The cost is any lower-semicontinuous function into `ℝ≥0∞`;
it may be unbounded or infinite. Neither moments, an optimal plan, a compact
state domain nor lower semicontinuity of the integral is assumed.

## The actual weak cost functional

[WeakLowerSemicontinuity](../../OptimizationDynamics/Foundations/MeasureTheory/Integral/WeakLowerSemicontinuity.lean)
proves that

`μ ↦ ∫⁻ x, C x ∂(μ : Measure X)`

is lower semicontinuous on native weak probability measures when `C` is lower
semicontinuous. The theorem uses separable pseudo-metrizable states with measurable opens
and native Portmanteau approximation hypotheses, which hold in the Borel metric
settings above. It preserves the native probability topology.

The proof adapts the native real-cost layer-cake argument in mathlib's
`Measure/Portmanteau.lean`: strict superlevels of the cost are open, so Portmanteau
and Fatou give the sequential lower bound for nonnegative real costs. Finite
truncations and monotone convergence include extended costs. Native weak
metrizability then proves that every sublevel is weakly closed.

This also proves lower semicontinuity and closed sublevels of the actual extended
potential energy `μ ↦ ∫⁻ x, V x ∂μ` for every nonnegative lower-semicontinuous
potential `V`. Entropy, interaction energies and coercivity are separate issues.
Entry 23.12 is Partial at this potential-energy scope.

## From fixed marginals to an actual optimizer

`probabilityCouplings μ ν` bundles the original `IsCoupling` predicate inside
native probability measures. The independent product law proves nonemptiness.
Continuity of native push-forwards proves weak closedness. Native tightness of
the two fixed marginals, product tightness and Prokhorov prove compactness.
No common compact support is required.

The proved weak cost semicontinuity then attains its minimum on this compact set.
`optimalProbabilityCoupling μ ν C hC` chooses an actual native probability from
this existence theorem. Its contracts retain both marginals, compare its cost
with every competing measure coupling, and identify its value with the original
measure-coupling infimum. This is an existence-based mathematical constructor;
no numerical transport algorithm or uniqueness is claimed.

For `C(x,y) = edist x y` and `C(x,y) = edist x y ^ 2`, the original
`wassersteinOneEDist` and `wassersteinTwoCost` infima are attained. These results
include infinite values and moments. Existing finite-moment upper bounds make
the constructed values finite when the respective moment hypotheses hold.
The metric constructions still use their earlier proofs without requiring an
optimizer. Entry 23.03 is Checked at this standard probability/Polish,
nonnegative lower-semicontinuous-cost scope.

## Independent checks and provenance

[PolishTransport](../../OptimizationDynamicsTest/Core/PolishTransport.lean) constructs
the selected optimizer for a cost that is zero on the diagonal and infinity
elsewhere, with both marginals uniform on `[0,1]`. It proves mass one and the
diagonal relation almost everywhere. Other checks cover an infinite optimum,
different source and target types, and actual W1/W2 optimal plans with
independently calculated non-Dirac costs `2` and `5`.

A merely measurable upward jump cost gives an integral that is not weakly lower
semicontinuous. Pulling back its strict superlevel along the native continuous
Dirac embedding would make the singleton `{0}` open in `ℝ`. This guards the
cost hypothesis; it does not assert that every non-lower-semicontinuous transport
problem lacks a minimizer.

Five standard headline results are tagged `@[folklore]` with reviewed titles.
They and eight supporting contracts are pinned. The native source revision,
license credit for the adapted layer-cake argument, and integration history are
recorded in the source and [P2 record](P2_FORMALIZATION.md). Prokhorov, marginal
tightness, native push-forward continuity and compact lower-semicontinuous
minimization reuse the pinned mathlib implementation.

## Remaining scope

[W1](WASSERSTEIN_ONE_COMPLETENESS.md) and [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md)
are proved on complete second-countable Borel metric states. Strong duality,
optimal transport maps, optimizer uniqueness, reverse weak-plus-moment convergence criteria, general geodesic-state and entropy/interaction
displacement convexity remain. [Banach displacement geodesics and actual convex
potential inequalities](DISPLACEMENT_GEODESICS.md) are constructed. General JKO minimizer existence additionally needs compactness
and lower semicontinuity of its actual varying-measure objective and energy.
The new potential-energy result does not establish entropy or diffusion limits.
