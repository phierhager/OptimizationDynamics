# Constructed Carathéodory solutions

```lean
import OptimizationDynamics.ForMathlib.Analysis.ODE.Caratheodory.WellPosed
```

Let `E` be any real Banach space and `f : ℝ → E → E`. The input
`ODE.IsCaratheodoryLipschitzOn f a b k` consists of six regularity conditions:

- `a ≤ b`;
- the real coefficient `k` is integrable on `[a,b]`;
- `k ≥ 0` almost everywhere there;
- every fixed-state section `t ↦ f t x` is almost everywhere strongly measurable;
- `t ↦ f t 0` is integrable;
- almost everywhere, simultaneously for all states,
  `‖f t x - f t y‖ ≤ k t * ‖x-y‖`.

These are conditions on the field. They contain no trajectory, solution certificate,
or assumption of integrability along unknown paths. The composition theorem derives
integrability along every continuous path using finite time-grid approximations.
The state space need not be finite dimensional or separable. The time dependence
may be discontinuous, and the integrable spatial bound may be unbounded.

`hf.exists_forward_solution x₀` proves existence on the whole finite interval.
A Bielecki conjugation of the standard Picard map on `C(Icc a b,E)` is a
`1/2` contraction, without a smallness condition on the interval or on `∫ k`.
`hf.forwardSol x₀` chooses from this public proved existence theorem. It starts
at `x₀`, is absolutely continuous, satisfies the integral equation, and solves
`x' = f t x` almost everywhere. `hf.backwardSol x₁` constructs the terminal-value
solution by time reversal and has the corresponding properties.

The standard mathlib absolute-continuity predicate is used throughout. The
[calculus extension](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean)
proves absolute continuity of Banach-valued indefinite Bochner integrals by
comparison with the scalar primitive of their norm. It also proves composition
with maps that are `C¹` along the compact curve image, using existing local
Lipschitz calculus. Conditional Banach-valued fundamental-theorem equivalences
then connect the integral and differential equations.

Uniqueness for real-line extensions is `EqOn` on `[a,b]`. Values outside the
interval are unconstrained. `hf.existsUnique_forward_solution x₀` gives ordinary
unique existence on the standard continuous-map space whose actual domain is
`Icc a b`. Uniqueness is also available directly from absolute continuity, the
a.e. differential equation and the initial or terminal value.

The constructed paths satisfy

`‖hf.forwardSol x₀ t - hf.forwardSol y₀ t‖ ≤ ‖x₀-y₀‖ * exp(∫ a..t, k)`.

There is a backward counterpart. Forward and backward endpoint maps are mutual
inverses. General perturbation estimates allow a different second field and
bound the error by initial data plus the integrated field discrepancy along
the second solution. The forward and backward scalar integral Grönwall
inequalities require an integrable coefficient.

Affine-linear fields with measurable operator coefficients and integrable
operator norms satisfy the field conditions. On real Hilbert spaces this
constructs backward affine adjoint solutions, proves homogeneous uniqueness
from vanishing at any time in the interval, and proves the endpoint adjoint
duality identity. These results supply ODE foundations for continuous control;
they do not yet prove the Pontryagin maximum principle.

The [source audit](UPSTREAM_COMPATIBILITY.md) records the exact Apache-2.0 source
revision. The adaptation uses the pinned mathlib and introduces no dependency
or toolchain change. Local spatial Lipschitz domains, Peano existence without
Lipschitz uniqueness, and differential inclusions remain further work.
