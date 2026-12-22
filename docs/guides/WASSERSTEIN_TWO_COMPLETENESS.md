# Constructed quadratic transport limits and W2 completeness

[TwoComplete](../../OptimizationDynamics/Foundations/Probability/Wasserstein/TwoComplete.lean)
constructs actual quadratic transport limits and proves completeness of the
original finite-second-moment W2 metric on complete second-countable Borel
metric state spaces.

`exists_wassersteinTwo_limit_of_summable_couplings` takes original probability
measures `μ n` and adjacent original measures `π n` satisfying
`IsCoupling (π n) (μ n) (μ (n+1))`. The cost hypothesis is

`∑' n, (∫⁻ p, edist p.1 p.2 ^ 2 ∂π n) ^ (1/2 : ℝ) < ∞`.

It constructs a native probability `ν` with the original tail estimate

`wassersteinTwoEDist (μ n) ν ≤ ∑' m, (∫⁻ p, edist p.1 p.2 ^ 2 ∂π (n+m)) ^ (1/2 : ℝ)`.

Both vanishing original extended W2 distance and native weak convergence are
conclusions. Original laws need no finite moments, the supplied plans need
not be optimal, and no path law or candidate limit is assumed.

The previously constructed countable joint law retains every original time
law and adjacent pair. The existing probability L1/L2 comparison makes its
expected first-order jumps summable. The shared measurable path-limit theorem
from [OneComplete](WASSERSTEIN_ONE_COMPLETENESS.md) then constructs an actual
measurable limit and its probability pushforward.

To retain the quadratic estimate, the finite path-distance triangle and native
L2 Minkowski bound each finite endpoint distance by the sum of the original
quadratic mean jumps. Native `Lp.eLpNorm_le_of_ae_tendsto`, using Fatou, passes
that estimate to the actual almost-sure limit. Original marginal maps identify
all costs, and the original coupling infimum bounds transport to the limit law.
Native series tails give convergence; the existing W1 ≤ W2 and weak bridge
give native weak convergence. No probability-metric completeness theorem or
new Lp completeness engine is assumed.

`WassersteinTwoProbability.instCompleteSpace` proves completeness of the
already constructed original W2 metric. Native metric subsequence selection
gives summable adjacent distances; the existing attained original quadratic
plans supply precisely these costs. The limit-law construction applies.
A finite original quadratic cost and the original starting moment derive
the limit's finite second moment using the existing coupling moment-transfer
theorem. Native Cauchy/subsequence convergence recovers convergence of the
entire original sequence. The metric, probability projection and original
second-moment feasible set are unchanged.

The shared measurable path-limit theorem and the existing exact formula
`eLpNorm_dist_two` are exposed and pinned for reuse. Their existing proofs are
retained; the W2 construction uses them directly. The two new limit-law and
completeness headlines are folklore, with pinned statements and indexed names.

[The regression](../../OptimizationDynamicsTest/Transport/WassersteinTwoComplete.lean)
uses original real laws `N(2^(-n),1)` on a noncompact state space. Original
same-noise adjacent pair measures have quadratic mean jump costs
`2^(-(n+1))` and exact tail sum `2^(-n)`. These derive the constructed-limit
bound. A separate native-completeness check constructs the actual W2 Cauchy
limit and independently identifies its law as `N(0,1)` by the original coupling
bound. Its finite input second moments follow from native Gaussian `MemLp`;
the Gaussian parameter identity separates the limit from every Dirac law.

Entry 23.01 remains Partial. Reverse weak-plus-moment convergence criteria,
general Wp geometry and corresponding Wasserstein continuum-flow applications
remain in the [P2 plan](P2_FORMALIZATION.md). Completeness alone does not
discharge energy, epigraph, slope or diffusion-identification hypotheses.
