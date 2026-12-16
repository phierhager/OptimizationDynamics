# Gaussian limits from original martingale data

[MartingaleCentralLimit](../OptimizationDynamics/Probability/MartingaleCentralLimit.lean)
proves a central limit theorem on arbitrary filtered probability spaces. Its
inputs are real increments `dₙ`, native future adaptedness, conditional mean
zero, a uniform a.e. bound `‖dₙ‖ ≤ C`, and one common conditional second moment
`E[dₙ² | Fₙ] = v`. It proves

```text
(d₀ + … + d_(N−1)) / sqrt(N)  ⇒  Gaussian(0,v).
```

The limit is mathlib's canonical identity random variable on `gaussianReal 0 v`.
Neither a Gaussian realization nor a characteristic-function convergence
certificate is supplied. No independence, identical distributions, standard
Borel source or positive-variance assumption is needed. The zero-variance
Gaussian law is included.

[The Taylor bridge](../OptimizationDynamics/ForMathlib/Analysis/SpecialFunctions/Complex/CharacteristicTaylor.lean)
specializes the native exponential-series remainder to cubic order on the
imaginary axis. It proves
`‖exp(ix) − (1 + ix − x²/2)‖ ≤ |x|³` for `|x| ≤ 1`.
[MartingaleCharacteristic](../OptimizationDynamics/Probability/MartingaleCharacteristic.lean)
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

[The sampled Markov extension](../OptimizationDynamics/Convergence/MarkovChain/CentralLimit.lean)
works for an original kernel on a nonempty standard Borel state space. A bounded
measurable original Poisson solution and a constant native original row variance
give the actual Gaussian limit of centered sampled sums from every initial
probability. Existing original conditional transition identities construct the
martingale differences and their conditional second moments. The exact Poisson
identity leaves an endpoint term bounded by `2M/sqrt(N)`. Native convergence in
measure and Slutsky's theorem transfer the Gaussian law to the original sampled
sum.

The finite irreducible theorem constructs the unique original invariant law and
centered bias for each observable before checking its native original row
variance. When that row variance is constant, it supplies the Gaussian limit
from every initial probability, including periodic chains. It needs no supplied
bias or stochastic-process certificate. The result index uses the new
`inDistribution` mode for these actual normalized sample laws.

[Regressions](../OptimizationDynamicsTest/MartingaleCentralLimit.lean) include zero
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

The current CLT assumes a common conditional second moment. Predictable-variance
average criteria, martingale triangular-array and Lindeberg extensions, unbounded
increments, and Markov CLTs with nonconstant original row variance remain further
scope. The native Gaussian, Lévy, conditional expectation and Slutsky engines are
reused; the toolchain and dependencies are unchanged.
