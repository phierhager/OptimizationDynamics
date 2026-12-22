# Gaussian limits from original martingale data

[MartingaleVarianceCentralLimit](../../OptimizationDynamics/Probability/MartingaleVarianceCentralLimit.lean)
proves a central limit theorem on arbitrary filtered probability spaces. Its
inputs are real increments `dₙ`, native future adaptedness, conditional mean
zero, a uniform a.e. bound `‖dₙ‖ ≤ C`, and convergence in probability
`V_N/N → v`, where `V_N = ∑_(k<N) E[dₖ² | Fₖ]` is the existing actual native
predictable variance. Conditional variances may depend on time and path. It proves

```text
(d₀ + … + d_(N−1)) / sqrt(N)  ⇒  Gaussian(0,v).
```

The limit is mathlib's canonical identity random variable on `gaussianReal 0 v`.
Neither a Gaussian realization nor a characteristic-function convergence
certificate is supplied. No independence, identical distributions, standard
Borel source or positive-variance assumption is needed. The zero-variance
Gaussian law is included.

The earlier [common-variance theorem](../../OptimizationDynamics/Probability/MartingaleCentralLimit.lean)
retains its original statement and direct characteristic recursion.

[The Taylor bridge](../../OptimizationDynamics/Foundations/Analysis/SpecialFunctions/Complex/CharacteristicTaylor.lean)
specializes the native exponential-series remainder to cubic order on the
imaginary axis. It proves
`‖exp(ix) − (1 + ix − x²/2)‖ ≤ |x|³` for `|x| ≤ 1`.
[MartingaleCharacteristic](../../OptimizationDynamics/Probability/MartingaleCharacteristic.lean)
uses native conditional expectation additivity, scalar multiplication,
continuous-linear-map commutation and conditional norm bounds to derive

```text
‖E[exp(i u dₙ) | Fₙ] − (1 − v u²/2)‖ ≤ (|u| C)³.
```

Native bilinear pull-out and the tower identity then control actual sum
characteristic functions by `(1 − v u²/2)^N`, with error at most `N(|u|C)³` on
the stated small-parameter interval. At `u = t/sqrt(N)`, the error is
`(|t|C)³/sqrt(N)`, hence vanishes. Native complex exponential limits and native
Lévy convergence give the actual distributional limit. The native i.i.d. CLT
was audited; its independence product formula is not used for this proof.

For varying variances,
[MartingaleVarianceCharacteristic](../../OptimizationDynamics/Probability/MartingaleVarianceCharacteristic.lean)
uses the same native conditional second moments to form
`Z_N(u) = exp(iu S_N + u² V_N/2)`. Native Taylor bounds give

```text
|E[Z_N(u)] − 1| ≤ N exp(u² N C²/2) (exp(1)(|u|C)³ + 2(|u|C)⁴).
```

At `u = t/sqrt(N)` this tends to zero. Native subsequence extraction from
convergence in probability and native dominated convergence replace the random
compensation by `exp(t² v/2)`. Bounded oscillating characteristic phases need
not themselves converge pointwise. The resulting original characteristic
functions converge to the native Gaussian characteristic function; native Lévy
convergence completes the distributional limit. No variance process or
characteristic approximation is supplied by the caller.

[The earlier sampled Markov extension](../../OptimizationDynamics/Convergence/MarkovChain/CentralLimit.lean)
works for an original kernel on a nonempty standard Borel state space. A bounded
measurable original Poisson solution and a constant native original row variance
give the actual Gaussian limit of centered sampled sums from every initial
probability. Existing original conditional transition identities construct the
martingale differences and their conditional second moments. The exact Poisson
identity leaves an endpoint term bounded by `2M/sqrt(N)`. Native convergence in
measure and Slutsky's theorem transfer the Gaussian law to the original sampled
sum.

[The varying-variance sampled extension](../../OptimizationDynamics/Convergence/MarkovChain/VarianceCentralLimit.lean)
uses convergence in probability of the actual original native row-variance
averages. Original finite irreducibility constructs the unique invariant law
`π` and centered bias `b` for every observable. The existing actual sampled
strong law, applied to `q(s) = Var[b; K(s)]`, derives `V_N/N → π(q)` almost
surely and hence in probability. Thus every observable of every finite
irreducible chain has the actual Gaussian sampled limit from every initial
probability, including periodic chains and zero asymptotic variance. No bias,
variance convergence certificate or constant-row-variance condition is supplied.
The original common-variance APIs and all earlier pinned statements are retained.

[Regressions](../../OptimizationDynamicsTest/Probability/MartingaleCentralLimit.lean) include zero
increments on an arbitrary filtered probability space and a periodic five-state
chain. Even states transition to observable values `±1` uniformly. Odd states
transition to `±2` with probability `1/8` each and zero with probability `3/4`.
Original rows have mean zero and variance one, but fourth moments `1` and `4`.
Native original powers prove irreducibility and compute a two-step kernel mass.
The raw irreducible theorem constructs the invariant law and bias; original
invariance and centered Poisson uniqueness identify its bias as the observable.
The actual centered sample sum converges to the standard Gaussian from every
initial law. An identical-distribution assumption would not describe the
alternating row mechanism.

[Unequal-variance regressions](../../OptimizationDynamicsTest/Probability/IrreducibleConcentration.lean)
use original rows `(3/4,1/4)` and `(1/2,1/2)`. Raw graph data construct
`π = (2/3,1/3)` and the centered indicator bias `b = (−4/9,8/9)`. Native
row variances are `1/3` and `4/9`; the actual Gaussian variance is their
invariant average `10/27`. A periodic deterministic toggle derives a degenerate
Gaussian limit from the same raw irreducible theorem.

The current martingale CLT uses uniformly bounded increments and an actual
predictable-variance average criterion. Triangular-array and general Lindeberg
forms, unbounded increments, and general-state Markov variance-ergodicity
criteria remain further scope. Native Gaussian, Lévy, conditional expectation,
subsequence, dominated convergence and Slutsky engines are reused; the toolchain
and dependencies are unchanged.
