# Finite-sample concentration on actual Markov paths

[Concentration](../../OptimizationDynamics/Convergence/MarkovChain/Concentration.lean)
proves two-sided bounds for empirical averages under the actual infinite-path
measure constructed from the original Markov kernel. Every native initial
probability is allowed; stationarity and independence are unnecessary.

`FiniteProbability.markovChain_sampled_ergodic_concentration` takes original
finite stochastic rows `K`, a probability vector `η`, and the common minorization
`K(s,t) ≥ δ η(t)` with `0 < δ ≤ 1`. It constructs an invariant probability vector
`π`, independent of the observable, horizon and initial law. For every real
observable `f`, initial probability, positive horizon `n` and `ε ≥ 0`, it proves

```text
P(|average_n(f) − E_π[f]| ≥ 4‖f‖/(δ n) + ε)
  ≤ 2 exp(−n δ² ε² / (32‖f‖²)).
```

The existing absolutely summable Green series constructs the original Poisson
bias `b`. Its geometric term bound gives `‖b‖ ≤ 2‖f‖/δ`, including `δ = 1`.
The invariant law, Poisson solution and concentration estimate are derived from
the original rows. Zero observables are permitted; Lean's total division gives
the valid, loose upper bound `2` when the displayed denominator is zero.

For an arbitrary nonempty standard-Borel state space, the intermediate
`markovChain_poisson_concentration` takes an original bounded measurable solution
`b − Kb = f − c`, with `‖b(x)‖ ≤ M`. It proves

```text
P(|average_n(f) − c| ≥ 2M/n + ε) ≤ 2 exp(−n ε²/(8M²)).
```

The shared [Poisson innovations](../../OptimizationDynamics/Probability/PoissonMartingale.lean)
are `d_n = b(X_(n+1)) − Kb(X_n)`. The actual chain's conditional transition
identity derives conditional centering; native history filtrations give future
adaptedness, and the original observable bound gives `|d_n| ≤ 2M`. The same
innovation lemmas now support the [strong law](MARKOV_STRONG_LAW.md), without
changing its public statements.

[Bounded martingale concentration](../../OptimizationDynamics/Probability/MartingaleConcentration.lean)
reuses the existing conditional Hoeffding lemma, successor-indexed conditional
sub-Gaussian sum theorem and two-sided exponential tail theorem. Original
adaptedness, conditional centering and an a.e. bound `|d_n| ≤ C` derive the native
sum MGF proxy `n C²` and its Azuma–Hoeffding bound. A supplied MGF estimate or
variance/concentration certificate is unnecessary. The exact Poisson telescoping
identity and the two bounded endpoints transfer the sum bound to the sampled
empirical average.

[Regressions](../../OptimizationDynamicsTest/Probability/MarkovConcentration.lean) use a persistent
two-state random chain with invariant true-state frequency `1/2`. The raw
minorization theorem gives endpoint correction `8/n` and exponent `−n ε²/128`.
An explicitly computed Poisson solution for the same original rows improves
these to `2/n` and `−n ε²/8`. An absorbing chain tests full minorization and a
minorizing law with zero weights, while allowing a transient initial state.

These are conservative Azuma bounds with a quadratic dependence on `δ`. Sharper
mixing dependence, general Harris-chain concentration, unbounded observables,
and one-sided increment extensions remain further scope.
[Time-uniform Freedman bounds](MARTINGALE_FREEDMAN.md) now control empirical
crossings while a random original row-variance budget remains below a threshold.
[Variance-sensitive Bernstein bounds](MARTINGALE_BERNSTEIN.md) now use original
conditional second moments and actual Poisson row variances for sharper
small-deviation estimates, with the same endpoint correction.
