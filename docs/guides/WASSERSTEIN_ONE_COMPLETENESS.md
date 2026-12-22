# Constructed transport limits and W1 completeness

[OneComplete](../../OptimizationDynamics/Foundations/Probability/Wasserstein/OneComplete.lean)
constructs transport limits on complete second-countable Borel metric spaces
and proves completeness of the existing finite-first-moment W1 metric.

`exists_wassersteinOne_limit_of_summable_couplings` takes original probability
measures `μ n` and original adjacent measures `π n` satisfying
`IsCoupling (π n) (μ n) (μ (n+1))`. The only cost hypothesis is

`∑' n, ∫⁻ p, edist p.1 p.2 ∂π n < ∞`.

It constructs an actual native probability `ν`, proves

`wassersteinOneEDist (μ n) ν ≤ ∑' m, ∫⁻ p, edist p.1 p.2 ∂π (n+m)`,

and derives both vanishing original extended W1 cost and native weak
convergence to `ν`. No first moment is required of the original laws. The
couplings need not be optimal, and no path law or candidate limit is supplied.
Nonemptiness of the state space follows from the original probability `μ 0`.

The proof uses the previously constructed countable joint law retaining all
original adjacent couplings. Tonelli and the finite expected jump sum give
almost-sure Cauchy paths. Native completeness gives their pointwise limits;
native measurability of almost-sure limits supplies a globally measurable
version. Its actual pushforward probability is the result. The metric tail
inequality, integrated against the original joint law, gives the displayed
transport estimate. Native extended-series tails and the existing unbundled
weak bridge give both convergence conclusions.

`WassersteinOneProbability.instCompleteSpace` proves `CompleteSpace` for the
original W1 metric on finite-first-moment native probabilities. Native metric
subsequence selection supplies a subsequence with summable adjacent distances.
Previously constructed optimal W1 plans realize these distances, so the
limit-law theorem applies. A finite coupling cost and the original starting
moment derive the limit's finite first moment, and native Cauchy/subsequence
convergence recovers convergence of the entire original sequence. The metric,
underlying laws, and weak topology are unchanged. No probability-metric
completeness theorem or limit measure is assumed.

The supporting `IsCoupling.firstMoment_lt_top_right` derives a finite second
marginal moment from finite original cost and a finite first marginal moment.
It does not require state completeness, probability normalization, or an
optimal coupling.

[The regression](../../OptimizationDynamicsTest/Transport/WassersteinOneComplete.lean)
uses original real Gaussian laws `N(2^(-n),1)` on a noncompact state space.
Original same-noise pair laws have derived costs `2^(-(n+1))`, giving exact
tail sum `2^(-n)` and the corresponding constructed-limit bound. A second
check invokes native completeness on the actual W1 Cauchy sequence and
independently identifies its limit as `N(0,1)` using the original same-noise
bound. The Gaussian parameter identity proves this limit differs from every
Dirac measure.

The limit-law and complete-space results are folklore headlines. All three
original public contracts are pinned, with names in the provenance index. The
shared measurable path-limit contract is additionally exposed and pinned for
the [W2 completeness construction](WASSERSTEIN_TWO_COMPLETENESS.md). The proof
reuses native disintegration, Ionescu–Tulcea, metric completeness, measurable
almost-sure limits, and subsequence selection at the pinned mathlib revision.
No new axiom or admitted proof is introduced.

Entry 23.01 remains Partial. W2 completeness is proved separately in the guide
above. Reverse weak-plus-moment convergence criteria, general Wp geometry and
their later flow applications
remain in the [P2 dependency plan](P2_FORMALIZATION.md).
