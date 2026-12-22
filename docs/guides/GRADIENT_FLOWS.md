# Constructed gradient flows and limiting targets

```lean
import OptimizationDynamics.Convergence.GradientFlow.Constructed
```

For a globally Lipschitz field `F` on a real Hilbert space, the
[constructed trajectory](../../OptimizationDynamics/Dynamics/GradientFlow/Constructed.lean)
`gradientFlow hLip x₀` is the actual global flow of `-F` through `x₀`. It satisfies
the differential equation at every real time, starts at `x₀`, and has the ordinary
restart law. The [global ODE construction](ODE_FLOWS.md) supplies the trajectory.

The path satisfies the existing `IsGradientFlow` predicate. Every other forward
solution with the same initial condition agrees with it on `[0,∞)`.
That predicate uses a right derivative at zero and constrains nonnegative times.
Its uniqueness comparison therefore has exactly that domain.

The [actual-path guarantees](../../OptimizationDynamics/Convergence/GradientFlow/Constructed.lean)
start from field and problem data:

- If `f` is convex and has gradient `F`, the actual objective gap against every
  comparator `p` is at most `‖x₀-p‖²/(2t)` for every `t>0`.
- If `F` is positively strongly monotone, continuous-field
  [Hilbert VI existence](../../OptimizationDynamics/VI/StrongMonotone/Hilbert.lean)
  constructs its unique zero `p`. Every actual path converges to this point, and
  `‖x(t)-p‖² ≤ exp(-2μt) * ‖x₀-p‖²` for every `t≥0`.
- If `f` has gradient `F`, a global lower bound `fmin`, and the PL inequality
  `2μ*(f(x)-fmin) ≤ ‖F(x)‖²` with `μ>0`, the theorem constructs a point attaining
  `fmin`. The actual objective gap is at most
  `exp(-2μt) * (f(x₀)-fmin)`, and the actual objective values converge to `fmin`.
  This PL result applies to nonconvex objectives and allows Lipschitz constant zero.

The stationary-point theorem uses Hilbert reflexivity and the existing coercive
VI construction. It supplies the point for the flow estimate. The PL theorem uses
the already proved finite-length discrete minimizing trajectory to construct
attainment, then the exact continuous-time dissipation estimate for the actual
flow. A positive auxiliary smoothness bound in this existence proof also covers
zero-smoothness input data. The continuous trajectory depends on the field and
starting point.

The [regressions](../../OptimizationDynamicsTest/Dynamics/ConstructedGradientFlow.lean) identify
the actual quadratic trajectory as `exp(-t)*x₀`, instantiate the inverse-time and
PL factories, and derive the stationary point of `F(x)=x+c` from its constructed
zero equation. Constant zero-smoothness data instantiate the PL minimum theorem.
A counterexample checks the positive-time guard in the convex rate. Two forward
solutions with different negative-time values check the exact uniqueness domain.

The existing supplied-solution estimates in `Convergence.GradientFlow.Basic`
retain their original statements. The new constructions develop the globally
Lipschitz case on complete real Hilbert spaces. Broader local/maximal existence,
weaker field regularity and further continuous-time KL convergence remain in
the research program.
