# Original Wiener Euler states and predictable steps

[WienerPredictableSteps](../../OptimizationDynamics/Probability/WienerPredictableSteps.lean)
constructs the unique original predictable `L²` class of
`Z(ω) 1_(a,b](t)` from an original `F_a`-measurable, square-integrable real
coefficient. The coefficient may be unbounded. Original Brownian independence
derives product integrability. The original terminal integral is
`Z(W_b − W_a)`, its variance and squared integrand norm are
`E[Z²](b−a)`, and its continuous integral has the simultaneous prefix formula
`Z(W_min(b,t) − W_min(a,t))` throughout the original finite horizon.

[WienerEuler](../../OptimizationDynamics/Probability/WienerEuler.lean) defines the
actual Euler states directly on the original Wiener probability:

```text
t_n = n h,
Z_0 = x₀,
Z_(n+1) = Z_n + h b(Z_n) + σ(Z_n)(W_(t_(n+1)) − W_(t_n)).
```

Borel coefficients give measurability with respect to the original past at
every grid time. Globally Lipschitz coefficients give square integrability
of every actual state, including coefficients with nonzero values at zero.
Original independence derives the one-step second-moment identity

```text
E[Z_(n+1)²] = E[(Z_n + h b(Z_n))²] + h E[σ(Z_n)²].
```

For raw real coefficients `b(x) = −a x`, `σ(x) = c x`, the exact result is

```text
E[Z_n²] = x₀² ((1−a h)² + c² h)^n.
```

[Original linear moments](WIENER_LINEAR_MOMENTS.md) also derives the exact
raw Euler mean `x₀(1−a h)^n`. The actual Euler strong limit transfers these
moments to one original global linear SDE solution, with exact whole-time
expectation, second moment, variance and mean-square regimes.

The moments tend to zero whenever the amplification factor is below one.
For positive `h`, that condition is equivalent to `a² h + c² < 2a`.
No moment recurrence or innovation-law certificate is an input. Constant
coefficients also give the exact pointwise telescoping coordinate formula.

The [continuous Euler construction](WIENER_EULER_UNIFORM.md) extends these
raw states to explicit continuous predictable paths, proves pointwise agreement
at every grid time and the exact clipped constant-coefficient formula, and
derives actual strong convergence in the expected squared uniform path norm.

The development adapts the proved unbounded-past-factor and adapted-increment
components of [the attributed MathFin source](../UPSTREAM_COMPATIBILITY.md).
The stability calculation and predictable-step identities are classical;
no mathematical originality is claimed. The exact source comparison and
limitations are recorded separately in the theorem registry.

[Regression proofs](../../OptimizationDynamicsTest/Probability/WienerEuler.lean) use the
unbounded coefficient `W_1` on `(1,3]`, verify its actual variance two, check
four quarter-time steps with nonzero constant drift and noise, and derive
contracting, boundary and growing second moments from original Brownian data.

The [original scalar convergence theorem](WIENER_EULER_CONVERGENCE.md) now
constructs the actual SDE solution and proves one mesh-independent
mean-square error bound `E[|X_(n h) − Z_n|²] ≤ C h` at every grid point
inside a fixed finite horizon, together with actual terminal mean-square
convergence on refining meshes. Path-maximum estimates, weak-error rates,
time-dependent or multidimensional coefficients and higher-order schemes
require further proofs.
