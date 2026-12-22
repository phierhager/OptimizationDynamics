# Variance-sensitive martingale and Markov-sampling bounds

[MartingaleBernstein](../../OptimizationDynamics/Probability/MartingaleBernstein.lean)
derives a finite-horizon Bernstein bound from original bounded martingale
differences on any native probability space. With original future adaptedness,
conditional centering, `|d_n| ≤ C` almost surely, and original conditional second
moments `E[d_n² | history_n] ≤ v_n`, it proves, for `ε ≥ 0`,

```text
P(|sum_(n<N) d_n| ≥ ε) ≤ 2 exp(−ε²/(4 sum_(n<N) v_n + 2Cε)).
```

The one-sided version has prefactor `1`. The deterministic `v_n` may vary with
time. Zero variance, zero increment bound, zero deviation and zero horizon are
permitted. These are conservative Bernstein constants. The theorem does not
assume independence, a supplied exponential-moment bound, or a supplied tail
estimate. The underlying probability space need not be standard Borel.

The native second-order exponential remainder gives
`exp(t d_n) ≤ 1 + t d_n + t² d_n²` when `|t| C ≤ 1`. Native conditional
expectation monotonicity and linearity therefore derive a conditional
exponential bound with exponent `v_n t²`. Native conditional pull-out, the tower
property and finite induction control the actual sum's MGF on this parameter
interval. Native Chernoff at `t = ε/(2V + Cε)`, where `V = sum v_n`, gives the
upper tail; negation and the union bound give the two-sided result. A zero
denominator is handled directly by the native probability bound.

[PoissonVariance](../../OptimizationDynamics/Probability/PoissonVariance.lean)
identifies the actual chain's innovation variance from the original rows:

```text
E[(b(X_(n+1)) − Kb(X_n))² | history_n]
  = K(b²)(X_n) − (Kb(X_n))².
```

It reuses mathlib's native conditional variance identity and the existing
conditional transition theorem for the actual infinite path. The original
bounded observable derives square integrability. No conditional variance
identity is supplied by the caller.

[Bernstein](../../OptimizationDynamics/Convergence/MarkovChain/Bernstein.lean)
uses an original bounded measurable Poisson solution `b − Kb = f − c` with
`|b| ≤ M` and original row variance `K(b²) − (Kb)² ≤ σ²`. For every native
initial probability, positive horizon `n` and `ε ≥ 0`, it proves

```text
P(|average_n(f) − c| ≥ 2M/n + ε)
  ≤ 2 exp(−n ε²/(4σ² + 4Mε)).
```

Original finite stochastic rows and common minorization `K(s,t) ≥ δ η(t)` with
`0 < δ ≤ 1` construct the invariant probability `π` and the Green-series
Poisson bias. Its already proved norm bound gives `M = 2‖f‖/δ` and row variance
at most `M²`. The raw finite-chain theorem therefore proves

```text
P(|average_n(f) − E_π[f]| ≥ 4‖f‖/(δ n) + ε)
  ≤ 2 exp(−n δ² ε²/(16‖f‖² + 8δ‖f‖ε)).
```

Neither the invariant law, Poisson solution nor variance bound is an input to
this finite-chain result. The exact endpoint-event calculation is shared with
the [Azuma bound](MARKOV_CONCENTRATION.md), whose public statements are preserved.

[Regressions](../../OptimizationDynamicsTest/Probability/MarkovBernstein.lean) compute the actual
conditional innovation variance for a persistent two-state chain as `3/4`.
Its explicitly computed Poisson bias gives endpoint correction `2/n` and
exponent `−n ε²/(3 + 4ε)`. The raw row criterion constructs center `1/2` and
gives correction `8/n` and exponent `−n ε²/(64 + 16ε)`. An absorbing chain tests
zero conditional variance and a transient initial draw. The earlier Azuma and
strong-law regressions continue to test the same actual path construction.

[Time-uniform Freedman bounds](MARTINGALE_FREEDMAN.md) now cover random
predictable-variance events and actual Markov row-variance budgets. Sharper
classical constants, one-sided increment extensions, self-normalized
concentration and unbounded increments remain further scope.
