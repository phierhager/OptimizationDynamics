# Almost-sure empirical limits on actual Markov paths

[The irreducible finite-chain extension](FINITE_IRREDUCIBLE_POISSON.md) constructs
the needed invariant law and Poisson bias directly from native graph
irreducibility, including periodic chains. Native primitivity also suffices
without a supplied one-step common component. Both extensions concern actual
original trajectory laws from every initial probability.

[StrongLaw](../../OptimizationDynamics/Convergence/MarkovChain/StrongLaw.lean)
proves empirical-average limits for the actual infinite path constructed from
the original Markov kernel. The finite-chain theorem takes original stochastic
rows `K`, a probability vector `η`, and a positive common minorization
`K(s,t) ≥ δ η(t)` with `0 < δ ≤ 1`.

`FiniteProbability.markovChain_sampled_ergodic_strong_law` constructs an invariant
probability vector `π`. For every real observable `f` and every native initial
probability, the actual sampled average

`(f(X₀) + … + f(X_(n-1))) / n`

converges almost surely to `E_π[f]`. The path law is the existing native
Ionescu–Tulcea construction for the original finite rows converted to a Markov
kernel. The invariant law and Poisson solution are constructed by the existing
finite invariant-law and absolutely summable Green-series results. Neither is a
caller-supplied existence certificate.

The intermediate `markovChain_poisson_strong_law` works on an arbitrary nonempty
standard-Borel state space. An original bounded measurable Poisson bias `b`
satisfying `b - Kb = f - c` gives the actual sampled empirical limit `c`. The
original chain's already proved conditional transition identity constructs the
martingale differences `b(X_(n+1)) - Kb(X_n)`. Boundedness derives their square
integrability and variance control. The exact Poisson telescoping identity
expresses the centered empirical sum as the martingale sum plus
`b(X₀) - b(X_n)`. The bounded endpoint term divided by `n` vanishes.

The shared [martingale strong law](../../OptimizationDynamics/Foundations/Probability/Martingale/StrongLaw.lean)
uses native filtrations, strong adaptedness, conditional expectation and `MemLp`.
Its general criterion is summability of `E[d_n²]/(n+1)²`. A uniform variance
bound or a uniform a.e. bound on the original differences derives that criterion.
No independence assumption or supplied average-convergence bound is required.
The existing martingale-series convergence engine is applied to `d_n/(n+1)`.
[Kronecker's lemma](../../OptimizationDynamics/Foundations/Analysis/SpecificLimits/Kronecker.lean)
then derives the arithmetic-average limit by finite summation by parts and the
native Cesàro theorem. Its hypothesis is convergence of ordered partial sums;
the sampled weighted series may fail to be absolutely summable.

The [Markov regressions](../../OptimizationDynamicsTest/Probability/MarkovStrongLaw.lean) prove
actual almost-sure limits from arbitrary initial probabilities. A persistent
two-state random chain has limiting true-state frequency `1/2`. An absorbing
chain permits a transient initial state and a minorizing vector with a zero
weight. A periodic toggle chain uses an explicitly computed bounded Poisson bias
and has empirical limit `1/2` while its point-started marginals alternate. The
[Kronecker regression](../../OptimizationDynamicsTest/Core/KroneckerStrongLaw.lean) uses
the alternating harmonic series: its ordered weighted partial sums converge,
absolute summability fails, and the original arithmetic average tends to zero.

The finite common-minorization scope allows transient states. Its relation to
Norris, Section 1.10, is recorded as an adaptation of the ergodic theorem. General
Harris-type pathwise ergodic theorems and unbounded-observable extensions remain
further scope.
