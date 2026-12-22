# Self-normalized confidence from the actual predictable variance

[MartingaleSelfNormalized](../../OptimizationDynamics/Probability/MartingaleSelfNormalized.lean)
proves an all-time confidence bound for original bounded martingale differences.
It uses their actual predictable variance `V_N = sum E[d_n² | history_n]`.
The assumptions are native future adaptedness, conditional centering and the
original a.e. bound `|d_n| ≤ C` on an arbitrary native probability space.

Choose positive regularization `v₀`, and failure probability `0 < δ ≤ 1`.
For each dyadic level `j`, define

```text
v_j = 2^j v₀
δ_j = δ / ((j+1)(j+2))
L_j = log(2/δ_j)
r_j = 2 sqrt(v_j L_j) + 2C L_j.
```

The failure allocations sum exactly to `δ`. The radius is calibrated from the
existing [Freedman bound](MARTINGALE_FREEDMAN.md). Summable peeling gives

```text
P(there exist j,N: |sum_(n<N) d_n| ≥ r_j and V_N ≤ v_j) ≤ δ.
```

This event controls every level and horizon simultaneously. The observed
variance may therefore select its own level. The constructed `dyadicVarianceIndex`
chooses a level `j(x)` for any real observed variance `x` and proves

```text
x ≤ v_(j(x)) ≤ 2 max(v₀, x).
```

At `x ≤ v₀` it chooses level zero. Above that threshold it reuses the native
Archimedean theorem placing a positive real between consecutive powers of two.
No variance-bound or level-selection certificate is supplied by the caller.
`selfNormalizedRadius C v₀ δ x` is `r_(j(x))`. The main result is

```text
P(there exists N: |sum_(n<N) d_n| ≥ selfNormalizedRadius C v₀ δ V_N) ≤ δ.
```

The probability bound is uniform in time. The actual path determines the
normalization; it is not replaced by a deterministic variance proxy. The
polynomial failure allocation gives a logarithmic penalty in the selected
level. The theorem records the explicit formula, without claiming optimal
Gaussian-mixture or law-of-iterated-logarithm constants.

The proof reuses the original time-uniform Freedman theorem, native countable
subadditivity and native nonnegative infinite-sum transport. The allocation
identity uses the native finite telescoping sum and the native limit
`1/(N+1) → 0`. Calibration uses native square-root, logarithm and exponential
identities. No new martingale, stopping-time or exponential-process engine is
introduced.

[SelfNormalized](../../OptimizationDynamics/Convergence/MarkovChain/SelfNormalized.lean)
transfers this confidence bound to actual Markov empirical averages. Given an
original bounded measurable Poisson solution `b − Kb = f − c`, `|b| ≤ M`, set

```text
Q_N = sum_(n<N) (K(b²)(X_n) − (Kb(X_n))²).
```

For every native initial probability, the bound is

```text
P(there exists N > 0:
    |average_N(f) − c| ≥ (2M + selfNormalizedRadius (2M) v₀ δ Q_N)/N) ≤ δ.
```

The original row variances determine the radius. The already proved actual
conditional-variance identity and exact Poisson endpoint identity provide the
bridge. [Regressions](../../OptimizationDynamicsTest/Probability/MarkovSelfNormalized.lean) use
state-dependent two-state transitions whose row variances are `1/4` and `3/16`.
Their actual occupation path selects the radius, from arbitrary initial laws.

The scope is scalar, absolutely bounded martingale differences. Matrix and
vector self-normalization, unbounded sub-Gaussian increments, exact Gaussian
mixtures and sharper constants remain further scope.
