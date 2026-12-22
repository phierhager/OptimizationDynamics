# Constructed Carathéodory solutions

```lean
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Peano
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
integrability along every continuous path using shared simple-function superposition.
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
[calculus extension](../../OptimizationDynamics/Foundations/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean)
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

## Arbitrary initial times and global evolution

`hf.exists_solution_at hs x₀` constructs a finite-interval Lipschitz solution
with value `x₀` at any `s ∈ [a,b]`. `hf.solutionAt hs x₀` selects from this
public proved existence. Backward uniqueness first recovers the left endpoint;
forward uniqueness then proves agreement on the full interval. The interface
does not prescribe values of an interval solution outside its domain.

`ODE.IsLocallyCaratheodoryLipschitz f k` instead gives data on the whole time
line: `k` is locally integrable and almost everywhere nonnegative, every
fixed-state section is almost everywhere strongly measurable, the origin
values are locally integrable, and the same almost everywhere spatial
Lipschitz inequality holds simultaneously for all states. Neither `k` nor
the origin values need be bounded or globally integrable.

`hf.existsUnique_global_solution s x₀` proves ordinary unique existence on
`ℝ → E`: the curve starts at `x₀`, is absolutely continuous on every compact
interval, and solves the original equation almost everywhere on each interval.
The proof restricts actual finite-interval solutions and proves their agreement.
`hf.evolution s x₀` chooses from this public proved unique existence theorem.
Its whole-line a.e. derivative theorem, continuity, and arbitrary-orientation
integral equation are derived properties of that constructed trajectory.

Restarting at any time gives the same path. Evolution in reverse recovers the
initial state. The spatial estimate is

`‖hf.evolution s x t - hf.evolution s y t‖ ≤ ‖x-y‖ * exp(∫ min s t..max s t, k)`.

The actual evolution is jointly continuous in initial time, final time and
initial state, despite merely measurable time dependence of the field.
`hf.evolutionHomeomorph s t` is a standard homeomorphism with reverse evolution
as inverse. Factories supply the original field data for arbitrary locally
integrable forcing and affine fields with locally integrable operator coefficients.

The [global regressions](../../OptimizationDynamicsTest/Dynamics/CaratheodoryGlobal.lean)
identify actual selected paths across an indicator forcing's discontinuity,
including backward motion and agreement with an interior-initial-time interval
solution. They prove the exact whole-line evolution and inverse for `x' = t*x`,
and prove that this field admits no uniform-in-time spatial Lipschitz constant.

The [source audit](../UPSTREAM_COMPATIBILITY.md) records the exact Apache-2.0 source
revision. The adaptation uses the pinned mathlib and introduces no dependency
or toolchain change.

## Bounded fields and nonunique Peano solutions

`ODE.IsCaratheodoryBoundedOn f a b m` uses `a ≤ b`, an integrable real majorant
`m`, strongly measurable fixed-state sections, almost everywhere spatial
continuity, and the almost everywhere global value bound `∀ x, ‖f t x‖ ≤ m t`.
Nonnegativity of `m` follows from these conditions. Integrability along every
almost everywhere strongly measurable map is derived from the common
[superposition theorem](../../OptimizationDynamics/Foundations/MeasureTheory/Function/StronglyMeasurable/Caratheodory.lean).

On any proper real normed space, `hf.exists_solution_of_mem_Icc ht₀ x₀` constructs
a solution from any initial time `t₀ ∈ [a,b]`. This includes all finite-dimensional
real normed spaces. Dominated convergence makes the standard Picard map continuous;
the scalar primitive of `m` gives equicontinuity, and the integrated bound puts
its values in a common compact ball. The
[standard-map Arzelà–Ascoli corollary](../../OptimizationDynamics/Foundations/Topology/ContinuousMap/Ascoli.lean)
and the existing Schauder theorem then construct the fixed point.

`hf.solution ht₀ x₀` chooses from this public proved existence theorem. It is
continuous on the real line, absolutely continuous on `[a,b]`, has value `x₀`
at `t₀`, stays in the ball of radius `∫[a,b] m` about `x₀`, and solves the
original integral and a.e. differential equations on `[a,b]`.

These hypotheses allow multiple solutions. The
[regressions](../../OptimizationDynamicsTest/Dynamics/CaratheodoryPeano.lean) identify the
actual selected path for `x' = √(min |x| 1)` from `x₀=1` as `1+t` on `[0,1]`.
From `x₀=0`, both the zero curve and `(t/2)²` solve that same field. Their
distinctness also proves that no integrable global spatial Lipschitz weight
can satisfy the earlier interface for this field. The Lipschitz interface
continues to cover unbounded affine fields; the bounded-field interface uses
compactness of state-space balls.

Coupled feedback fields `(t,x) ↦ f t x (g t x)` have regularity factories from
their original measurable sections and L² bounds. L² growth envelopes give an
L¹ value majorant; L² Lipschitz moduli give the integrable coefficient
`max (l_f t) 0 * (1 + max (l_g t) 0)`. The combined factory also derives
integrability at the origin from growth data.

Signed L¹ comparison gives variation-of-constants estimates for scalar
inequalities with integrable forcing and coefficients of either sign. The
a.e. derivative form uses an absolutely continuous curve. The interior right
derivative form uses endpoint continuity and derivatives at every interior
point. Tests instantiate decay with coefficient `-1`, and the source's endpoint
jump example records the continuity guard.

Local spatial domains, local state-dependent growth bounds, continuation,
and differential inclusions remain further work.
