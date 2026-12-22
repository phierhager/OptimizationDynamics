# Original Wiener moments and interval energies

[WienerMoments](../../OptimizationDynamics/Probability/WienerMoments.lean) derives
square integrability of every actual drift and stochastic-integral slice from
the original predictable `L²` coefficients. Pathwise Cauchy–Schwarz and an
integrable time-energy envelope establish drift integrability. The original
conditional-expectation contraction controls the stochastic integral.

For the actual original process `X = x₀ + ∫ β ds + ∫ γ dW`, every `s ≤ T` satisfies

```text
E[X_s²] ≤ 3 (x₀² + T ‖β‖² + ‖γ‖²).
```

The theorem includes genuine slice `L²` membership. Global Lipschitz composition
preserves that membership with arbitrary nonzero coefficient values at zero.
The original strong SDE equation constructs the actual drift representative,
so the same finite-horizon bound applies to every original scalar solution.

[WienerIntervals](../../OptimizationDynamics/Probability/WienerIntervals.lean)
uses the native predictable time-band restriction. Its exact energy is
`∫_a^b E[φ_s²] ds`, and its original stochastic integral is the increment of
the actual continuous integral process. The corresponding original drift
identity and second-moment estimate are also proved. Any original coefficient
representative gives the same energy; the required time-mean integrability
is derived from its predictable `L²` class.

From original autonomous globally Lipschitz real coefficients, a deterministic
initial value and any finite nonnegative horizon, the headline theorem
constructs an actual original Wiener solution and constants `K,C ≥ 0` with

```text
E[X_s²] ≤ K                  for every s ≤ T,
E[|X_d − X_a|²] ≤ C (d−a)   for every 0 ≤ a ≤ d ≤ T.
```

Every displayed random variable is proved square-integrable. No solution,
moment bound, increment estimate or innovation law is supplied by the caller.
The estimates use the same actual solution at every time in the horizon.
The time-increment statement is a mean-square estimate, without a claim
of pathwise Hölder regularity at exponent one half.

The [strong Doob L² bound](DOOB_L2.md) also proves square integrability of
the actual continuous Wiener integral's path supremum and bounds its
expected square by four times the original predictable integrand energy.
The [path-moment extension](WIENER_EULER_UNIFORM.md) derives the actual drift
supremum bound `T ‖β‖²` and the centered Itô supremum bound
`2 T ‖β‖² + 8 ‖γ‖²`, including genuine square integrability.

For original scalar linear coefficients, the [exact moment development](WIENER_LINEAR_MOMENTS.md)
constructs one global solution and derives its actual expectation, second
moment and variance at every time, including the exact mean-square decay,
boundary and growth regimes.

The [regressions](../../OptimizationDynamicsTest/Probability/WienerMoments.lean) derive exact
sub-band energy and actual integral-increment second moment one for the
unbounded coefficient `W_1` on `(1,3]`, zero energy on a disjoint earlier band,
actual finite-horizon moment bounds for unbounded affine drift and diffusion
with nonzero origin values, and initial second moment 25 on a zero horizon.

The finite solution, integral and drift-energy proof components retain their
[exact upstream attribution](../UPSTREAM_COMPATIBILITY.md). These moment and
time-regularity estimates are classical; no mathematical originality is
claimed. They support the [proved original scalar Euler convergence and mean-square
grid error estimate](WIENER_EULER_CONVERGENCE.md). Local, time-dependent and
multidimensional coefficient classes remain outside these results.

[Nonlinear quadratic dissipativity](WIENER_DISSIPATIVE.md) further derives
actual whole-time exponential second-moment bounds, mean-square decay
and almost-sure continuous-time attraction for one original global
solution. The raw nonlinear Euler moments and their original strong limit
supply these estimates without an assumed moment equation.
