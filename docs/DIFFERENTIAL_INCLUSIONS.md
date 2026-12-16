# Constructed differential-inclusion trajectories

The autonomous inclusion `γ′(t) ∈ F(γ(t))` has actual finite-interval and global
forward solutions on finite-dimensional real normed spaces. The hypotheses concern
the original correspondence: native upper hemicontinuity, nonempty closed convex
values, and either a uniform velocity bound or a global linear growth bound
`‖v‖ ≤ C (1 + ‖x‖)` for `v ∈ F(x)`. No solution, solution family, invariant
region, or trapping estimate is an input to these existence theorems.

The Lean modules are:

- [Bounded](../OptimizationDynamics/ForMathlib/Analysis/ODE/DifferentialInclusion/Bounded.lean):
  `ODE.exists_bounded_differential_inclusion_solution` constructs Euler polygons,
  extracts a uniform limit using the shared standard continuous-map Ascoli theorem,
  and proves the original inclusion at almost every differentiability point.
  Convex averages and upper hemicontinuity identify the limit velocities. Native
  Rademacher differentiation supplies almost-everywhere derivatives. The constructed
  curve has the prescribed initial value, global Lipschitz constant `M`, and native
  `AbsolutelyContinuousOnInterval` regularity.
- [Continuation](../OptimizationDynamics/ForMathlib/Analysis/ODE/DifferentialInclusion/Continuation.lean):
  already proved unit-interval existence constructs compatible successive pieces.
  Finite-prefix Lipschitz bounds and the half-line a.e. inclusion are proved for
  the joined curve. `ODE.exists_global_bounded_differential_inclusion_solution`
  instantiates this construction with the raw bounded-correspondence engine.
  The separate unit-existence composition lemma is also reusable for time-dependent
  fields, but does not by itself prove existence from raw time-dependent data.
- [LinearGrowth](../OptimizationDynamics/ForMathlib/Analysis/ODE/DifferentialInclusion/LinearGrowth.lean):
  a radial truncation reduces the finite-interval problem to the bounded engine.
  Native absolute continuity and signed L¹ comparison derive the trapping bound,
  so the truncation agrees with the original field along the constructed path.
  `ODE.exists_marchaud_differential_inclusion_solution` constructs a global forward
  path with, for `t ≥ s`,
  `‖γ(t)‖ + 1 ≤ (‖x₀‖ + 1) exp(C (t-s))`.
- [Marchaud](../OptimizationDynamics/ForMathlib/Analysis/ODE/DifferentialInclusion/Marchaud.lean):
  `ODE.IsMarchaudMap` packages nonempty compact convex values, native upper
  hemicontinuity, and genuine global linear growth. A finite-dimensional factory
  derives these conditions from an original closed graph and the linear bound,
  reusing the existing compact-tube criterion. `hf.exists_global_solution` proves
  existence before `hf.solution` selects a curve. `hf.solution_spec` records its
  initial value, native absolute continuity on every forward compact interval,
  local Lipschitz bounds, exponential norm envelope, and original a.e. inclusion.

The bounded modules likewise expose selected actual paths and their specifications.
The global statements allow any real initial time and any initial state. They assert
existence; uniqueness generally fails for multivalued or merely upper-hemicontinuous
fields. Raw nonautonomous existence and infinite-dimensional inclusion existence
require further results.

The [regressions](../OptimizationDynamicsTest/DifferentialInclusion.lean) identify the
actual selected solution for `F(x) = {x}` as `exp(t-s) x₀`, including an unbounded
trajectory and failure of any uniform velocity bound. A genuinely multivalued inward
field forces the selected trajectory from zero to stay zero. Removing convexity from
that field gives closed, nonempty, uniformly bounded, upper-hemicontinuous values
but no absolutely continuous solution from zero on `[0,1]`.

The [source audit](UPSTREAM_COMPATIBILITY.md) records the selected Apache-2.0
arguments and native APIs. The classical Marchaud predicate deliberately includes
global linear growth; the audited source's weaker locally bounded predicate alone
does not supply this global guarantee. Dependency and toolchain pins are unchanged.
