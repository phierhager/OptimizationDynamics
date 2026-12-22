# Original Euler–Maruyama mean-square convergence

[EulerMaruyama](../../OptimizationDynamics/Convergence/EulerMaruyama.lean)
starts from autonomous globally Lipschitz real drift and diffusion, a
deterministic initial value, and any finite nonnegative horizon `T`. It
constructs one actual original Wiener strong solution `X`, its original
diffusion integrand, and a constant `C ≥ 0` such that

```text
E[|X_(n h) − Z_n|²] ≤ C h       whenever n h ≤ T.
```

Here `Z` is the [raw original-coordinate Euler recursion](WIENER_EULER.md).
The same `C` and the same actual solution work for every step size and every
grid point inside the fixed horizon. Every displayed state error is proved
square-integrable. The bound is order one in mean square, equivalently
order one half for the root mean square. On the refining meshes
`h_N = T/(N+1)`, the actual Euler terminal states therefore converge in
mean square to `X_T`. Empty grids and zero step sizes or horizons are included.

The [solution receiver results](../../OptimizationDynamics/Probability/WienerEulerConvergence.lean)
apply to any actual original solution on the horizon. In particular, the
[single global solution](GLOBAL_WIENER_SDE.md) satisfies these estimates on
each of its finite restrictions.

The caller supplies coefficient Lipschitz bounds and the original initial
value. No trajectory, noise law, moment bound, coefficient-error estimate,
or convergence recurrence is an additional input.

## Constructed original integrals and errors

[WienerEulerIntegrals](../../OptimizationDynamics/Probability/WienerEulerIntegrals.lean)
constructs the native predictable frozen coefficients from the original
Euler states. The states' original-past measurability and `L²` membership,
including coefficients with nonzero origin values, are derived. Their actual
drift and original stochastic-integral sums give the original Euler state.

[WienerEulerEnergy](../../OptimizationDynamics/Probability/WienerEulerEnergy.lean)
forms the actual local coefficient differences on each original time cell.
Their supports are disjoint, so their native `L²` energies add exactly.
The original solution's [derived moments and time regularity](WIENER_MOMENTS.md)
and the raw coefficient Lipschitz inequalities bound each local energy by
its grid-state error plus a second-order local forcing term.

The original strong SDE equation then identifies `X_(n h) − Z_n` with the
original Itô process of those constructed error integrands. Its actual
second-moment bound yields the cumulative error inequality. A proved finite
cumulative Grönwall estimate gives one constant independent of the mesh.
All original solution and algorithm moments used in this argument are derived.

## Scope and attribution

The strong order of Euler–Maruyama is classical; see Higham,
*An Algorithmic Introduction to Numerical Simulation of Stochastic Differential
Equations*, SIAM Review 43(3), 525–546 (2001),
[doi:10.1137/S0036144500378302](https://doi.org/10.1137/S0036144500378302).
No mathematical originality is claimed. The exact bibliographic identification
and the scope of the source comparison are recorded in the theorem registry.
The original filtered Brownian construction, integration and strong-solution
components retain their [upstream attribution](../UPSTREAM_COMPATIBILITY.md).

The grid theorem covers scalar autonomous globally Lipschitz coefficients
and a deterministic initial value on the original Wiener probability.
The [continuous Euler extension](WIENER_EULER_UNIFORM.md) now proves explicit
continuous predictable paths agreeing with every raw grid state, genuine
square integrability of their actual uniform-path error, one expected squared
path-maximum bound of order step size, and the corresponding refinement limit.
Weak-error rates, higher-order schemes, general initial laws and local,
time-dependent or multidimensional coefficient classes remain outside these results.
