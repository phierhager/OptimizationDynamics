# Exact original linear Wiener moments

[WienerLinearMoments](../../OptimizationDynamics/Probability/WienerLinearMoments.lean)
constructs one pathwise-unique original global solution of

```text
dX_t = −a X_t dt + c X_t dW_t,    X_0 = x₀,
```

for arbitrary real `a,c,x₀`. The same actual original process has almost surely
continuous paths, genuine L² slices, and the exact identities at every `t ≥ 0`:

```text
E[X_t]   = x₀ exp(−a t),
E[X_t²]  = x₀² exp((c²−2a)t),
Var(X_t) = x₀² (exp((c²−2a)t) − exp(−2a t)).
```

The original probability, natural filtration and constructed stochastic
integral are retained. The theorem constructs the global solution before
quantifying over time. Its moment formulas are conclusions of the original
solution equation and the proved Euler convergence.

The exact second moment gives all three whole-time mean-square regimes:

| Original parameters | Actual second moment |
| --- | --- |
| `c² < 2a` | Tends to zero. |
| `c² = 2a` | Equals `x₀²` at every time. |
| `2a < c²`, `x₀ ≠ 0` | Tends to infinity. |

Zero initial data have zero first and second moments and variance. Zero
diffusion gives zero variance. These statements include time zero.

[WienerEulerMoments](../../OptimizationDynamics/Probability/WienerEulerMoments.lean)
derives the actual Euler mean recurrence from original adapted Brownian
increment centering. Every state and product integrability obligation is
derived from the raw globally Lipschitz coefficients. In the linear case,
the actual raw Euler mean is `x₀(1−a h)^N`; the previously proved second
moment is `x₀²((1−a h)²+c²h)^N`.

The proof uses the [actual original Euler strong limit](WIENER_EULER_CONVERGENCE.md).
The [mean-square limit interface](../../OptimizationDynamics/Foundations/MeasureTheory/Integral/MeanSquareLimits.lean)
transfers first and second moments from the actual Euler variables to the
same original solution. Native exponential limits identify the exact
continuous factors. Horizon restriction gives every prefix, and the
constructed global solution gives the whole time axis.

The [regressions](../../OptimizationDynamicsTest/Probability/WienerLinearMoments.lean)
check exact nonzero-noise moments and variance, constant second moments at
the boundary, growth above it, zero diffusion and zero initial data. For
`a=c=1`, the actual SDE has mean-square decay, while its original Euler
scheme with step two has mean `(-1)^N` and second moment `3^N`.

These are classical scalar linear SDE moment and mean-square stability
results; no mathematical originality is claimed. The original strong-solution
and adapted-increment components retain their [exact attribution](../UPSTREAM_COMPATIBILITY.md).
The result does not identify a lognormal law or an explicit stochastic
exponential path. [Full-time almost-sure attraction](GLOBAL_WIENER_ATTRACTION.md)
is derived separately under strict mean-square damping. Affine forcing, local
or time-dependent coefficients and multidimensional systems remain outside
these moment theorems.
