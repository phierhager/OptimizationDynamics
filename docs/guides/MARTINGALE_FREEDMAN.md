# Time-uniform Freedman bounds with actual predictable variance

[MartingaleFreedman](../../OptimizationDynamics/Probability/MartingaleFreedman.lean)
constructs an exponential supermartingale from original native martingale
differences on an arbitrary probability space. The assumptions are future
adaptedness, conditional centering and an original a.e. bound `|d_n| ≤ C`.
The actual predictable variance is

```text
V_N = sum_(n<N) E[d_n² | history_n].
```

For `ε ≥ 0` and `v ≥ 0`, the derived time-uniform bound is

```text
P(there exists N: sum_(n<N) d_n ≥ ε and V_N ≤ v)
  ≤ exp(−ε²/(4v + 2Cε)).
```

The two-sided version uses the absolute sum and prefactor `2`. The horizon is
unbounded. Zero thresholds and zero variance budgets are permitted. These are
conservative Freedman constants for absolutely bounded differences; sharper
classical constants and assumptions using only a one-sided increment bound
remain further scope.

The original conditional second moments form the compensator of
`exp(t sum d_n − t² V_N)` for `|t| C ≤ 1`. The native exponential remainder and
conditional expectation derive the increment estimate with its actual random
conditional second moment. Native pull-out gives the one-step supermartingale
inequality, and `supermartingale_nat` constructs the native process. Bounded
original increments and nonnegative conditional squares derive integrability.
No martingale, variance upper bound, exponential-moment estimate or crossing
probability is supplied by the caller.

[Ville](../../OptimizationDynamics/Foundations/Probability/Martingale/Ville.lean)
reuses native bounded hitting times, optional stopping, stopped-value
integrability and integral bounds. An original nonnegative supermartingale
crosses a positive threshold at any discrete time with probability at most its
initial expectation divided by the threshold. Native continuity from below
extends the finite-horizon result to all times. Applying this theorem to the
constructed exponential process and choosing `t = ε/(2v + Cε)` proves Freedman.
This does not introduce a separate stopping-time or martingale engine.

The [Poisson variance bridge](../../OptimizationDynamics/Probability/PoissonPredictableVariance.lean)
identifies, simultaneously at every horizon on almost every actual Markov path,

```text
V_N = sum_(n<N) (K(b²)(X_n) − (Kb(X_n))²).
```

The [sampled Markov bound](../../OptimizationDynamics/Convergence/MarkovChain/Freedman.lean)
takes an original bounded measurable Poisson solution `b − Kb = f − c` with
`|b| ≤ M`. From every native initial probability it proves

```text
P(there exists N > 0:
    |average_N(f) − c| ≥ (2M + r)/N
    and sum_(n<N) original_row_variance_b(X_n) ≤ v)
  ≤ 2 exp(−r²/(4v + 4Mr)).
```

The original row variance determines the random budget. The same exact Poisson
endpoint calculation supports the existing Azuma and Bernstein bounds; all
previous public statements are preserved.

[Regressions](../../OptimizationDynamicsTest/Probability/MarkovFreedman.lean) use original
state-dependent two-state rows with true-state probabilities `1/2` and `1/4`.
For the indicator Poisson bias, their variances are `1/4` and `3/16`. The actual
predictable variance therefore depends on the sampled path. The tests identify
that variance at every horizon and prove the all-time empirical crossing bound
for an explicitly computed centered observable and arbitrary initial law.


[Self-normalized confidence](MARTINGALE_SELF_NORMALIZED.md) calibrates these
bounds across all dyadic variance levels with a summable failure allocation.
It constructs the level and radius from the actual observed variance, and gives
corresponding all-time Markov empirical-average bounds without a supplied budget.
