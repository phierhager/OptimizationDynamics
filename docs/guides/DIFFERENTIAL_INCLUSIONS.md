# Constructed differential-inclusion trajectories

The autonomous inclusion `γ′(t) ∈ F(γ(t))` has actual finite-interval and global
forward solutions on finite-dimensional real normed spaces. The hypotheses concern
the original correspondence: native upper hemicontinuity, nonempty closed convex
values, and either a uniform velocity bound or a global linear growth bound
`‖v‖ ≤ C (1 + ‖x‖)` for `v ∈ F(x)`. No solution, solution family, invariant
region, or trapping estimate is an input to these existence theorems.

The Lean modules are:

- [Bounded](../../OptimizationDynamics/Foundations/Analysis/ODE/DifferentialInclusion/Bounded.lean):
  `ODE.exists_bounded_differential_inclusion_solution` constructs Euler polygons,
  extracts a uniform limit using the shared standard continuous-map Ascoli theorem,
  and proves the original inclusion at almost every differentiability point.
  Convex averages and upper hemicontinuity identify the limit velocities. Native
  Rademacher differentiation supplies almost-everywhere derivatives. The constructed
  curve has the prescribed initial value, global Lipschitz constant `M`, and native
  `AbsolutelyContinuousOnInterval` regularity.
- [Continuation](../../OptimizationDynamics/Foundations/Analysis/ODE/DifferentialInclusion/Continuation.lean):
  already proved unit-interval existence constructs compatible successive pieces.
  Finite-prefix Lipschitz bounds and the half-line a.e. inclusion are proved for
  the joined curve. `ODE.exists_global_bounded_differential_inclusion_solution`
  instantiates this construction with the raw bounded-correspondence engine.
  The separate unit-existence composition lemma is also reusable for time-dependent
  fields. The nonautonomous engine below supplies that raw existence step.
- [LinearGrowth](../../OptimizationDynamics/Foundations/Analysis/ODE/DifferentialInclusion/LinearGrowth.lean):
  a radial truncation reduces the finite-interval problem to the bounded engine.
  Native absolute continuity and signed L¹ comparison derive the trapping bound,
  so the truncation agrees with the original field along the constructed path.
  `ODE.exists_marchaud_differential_inclusion_solution` constructs a global forward
  path with, for `t ≥ s`,
  `‖γ(t)‖ + 1 ≤ (‖x₀‖ + 1) exp(C (t-s))`.
- [Marchaud](../../OptimizationDynamics/Foundations/Analysis/ODE/DifferentialInclusion/Marchaud.lean):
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
fields. General infinite-dimensional inclusion existence requires further results.

The [regressions](../../OptimizationDynamicsTest/Dynamics/DifferentialInclusion.lean) identify the
actual selected solution for `F(x) = {x}` as `exp(t-s) x₀`, including an unbounded
trajectory and failure of any uniform velocity bound. A genuinely multivalued inward
field forces the selected trajectory from zero to stay zero. Removing convexity from
that field gives closed, nonempty, uniformly bounded, upper-hemicontinuous values
but no absolutely continuous solution from zero on `[0,1]`.

The [source audit](../UPSTREAM_COMPATIBILITY.md) records the selected Apache-2.0
arguments and native APIs. The classical Marchaud predicate deliberately includes
global linear growth; the audited source's weaker locally bounded predicate alone
does not supply this global guarantee. Dependency and toolchain pins are unchanged.

## Nonautonomous fields from original space-time data

[Nonautonomous](../../OptimizationDynamics/Foundations/Analysis/ODE/DifferentialInclusion/Nonautonomous.lean)
constructs actual trajectories for `γ′(t) ∈ F(t, γ(t))` on finite-dimensional real
normed spaces. The original fibers must be nonempty and convex, and the space-time
graph `{((t,x),v) | v ∈ F(t,x)}` must be closed. On a finite interval, a uniform
linear state-growth bound suffices. For a global forward path, the coefficient
may depend on the compact time interval:

`∀ a b, ∃ C ≥ 0, ∀ t ∈ [a,b], ∀ v ∈ F(t,x), ‖v‖ ≤ C (1 + ‖x‖)`.

`ODE.exists_nonautonomous_differential_inclusion_solution` clamps time to the
requested interval inside an augmented autonomous clock-and-state correspondence.
The already proved linear-growth engine constructs a path. Native absolute
continuity and the clock's a.e. derivative of one prove that its clock equals the
original time everywhere on the interval. Projection to the state coordinate
then proves membership in the original inclusion a.e. The path has its prescribed
initial value, native absolute continuity and a finite Lipschitz constant.

`ODE.exists_global_nonautonomous_differential_inclusion_solution` constructs
successive unit-interval solutions using these original hypotheses and joins
them with the proved continuation theorem. The actual selected
`ODE.nonautonomousDifferentialInclusionSolution` has native absolute continuity
and Lipschitz bounds on every forward compact interval, and satisfies the original
inclusion a.e. on the whole forward half-line. No path, trapping certificate or
local solution family is an input.

The [nonautonomous regressions](../../OptimizationDynamicsTest/Dynamics/NonautonomousInclusion.lean)
identify the actual selected trajectory for `F(t,x) = {t*x}` as
`exp((t²-s²)/2) x₀` from every initial time `s`. A separate proof rules out a single
linear-growth coefficient uniform on the whole time line. A time-varying interval
fiber with inward radial constraint forces the actual selected path from zero
to stay zero. These statements do not claim uniqueness or a restart law for arbitrary
multivalued selections. Merely measurable time dependence, without a closed
space-time graph, remains outside this construction.
