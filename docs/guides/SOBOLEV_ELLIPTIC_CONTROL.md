# Concrete Sobolev elliptic control

[The Bessel solver](../../OptimizationDynamics/PDE/Elliptic/Bessel.lean) and
[the control module](../../OptimizationDynamics/OptimalControl/Sobolev.lean) realize
a distributional PDE and its optimal-control problem on the whole of any
finite-dimensional real inner-product space `E`. Loads and states are complex
valued; controls belong to an arbitrary real Hilbert space `U`.

## Original PDE and constructed regularity

The original differential equation is

`Ay = y - (2π)⁻² Δy = f + Bu`,

where `f ∈ L²(E;ℂ)` and `B : U →L[ℝ] L²(E;ℂ)` is the original bounded distributed
actuator. The diffusion coefficient reflects mathlib's Fourier normalization.
The operator is the actual native distributional Laplacian, not an assumed
abstract coercive form or an inverse supplied by the caller.

The proof identifies `A` with the native Bessel potential of order two. Its
native inverse of order minus two constructs `solution f` from each original
L² load. The constructed distribution belongs to native `MemSobolev 2 2` and
solves the original PDE. Uniqueness holds among all tempered distributions,
including competitors without an assumed Sobolev membership proof.

For every native H² distribution `y`, `coordinate y hy` is its unique L² Bessel
coordinate `Ay`. Injectivity of mathlib's original L² embedding proves uniqueness.
Both inverse identities are checked: the coordinate of `solution f` is `f`,
and the solution of the coordinate of every H² state is that same physical
state. Coordinate subtraction represents actual physical state subtraction.
Thus `‖coordinate y hy‖₂` is the canonical Bessel H² norm. No substitute metric
or topology is installed on the native distribution space.

## Original feasible-pair control problem

For an original desired H² state, let `z` be its unique L² Bessel coordinate.
Every H² target is represented this way. The cost is

`J(u,y) = ½ ‖y - solution z‖²_H² + α/2 ‖u‖²_U`.

This is H² tracking; it is not the physical L² state-tracking functional.
The public `objective_eq_state_error` explicitly identifies the physical state
error with its Bessel coordinate. Original feasibility `Ay=f+Bu` implies

`J(u,y) = ½ ‖Bu - (z-f)‖²_L² + α/2 ‖u‖²_U`.

The equality is proved for **every** native H² feasible distribution, not just
for a postulated state map. The original feasible-pair optimum is equivalent to
the existing quadratic tracking minimum. The constructed actual state has
canonical H² coordinate `f+Bu`, with Fréchet derivative `B` and stability

`‖state(u)-state(v)‖_H² ≤ ‖B‖ ‖u-v‖_U`.

The actual scalar reduced derivative has Riesz gradient
`B.adjoint (Bu-(z-f)) + αu`. For convex `K` and `α ≥ 0`, original optimality
is equivalent to membership in `K` and the computed variational inequality
against every admissible control. For `α > 0`, nonempty closed convex `K`
constructs a unique optimal control and its unique physical H² state, even for
unbounded `K` in an infinite-dimensional real Hilbert control space.

## Independent regression and provenance

[The regression](../../OptimizationDynamicsTest/OptimalControl/SobolevControl.lean) starts with
the actual complex interval indicator `f=1_[0,1]` on the real line. Its unit L²
norm follows from original Lebesgue measure. The scalar actuator is `Bu=u f`,
the desired physical state is `solution (3f)`, and `α=1`. Independent evaluation
of the original reduced cost gives `½(u-2)²+½u²`. Its unique unconstrained
optimum is one; the constraint `u ≤ 0` changes the optimum to zero. At that
active constraint the reduced derivative is minus two. Injectivity distinguishes
the resulting actual physical states and a nonzero state from the zero load.
All original feasible H² states are included in these optimality claims.

The five headlines are folklore. Native Fourier multiplier algebra, native
Bessel inverse identities, native Sobolev membership and the injective native
L² distribution embedding are reused from mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The optimization proof reuses the
repository's `LinearQuadratic` derivative, variational-inequality and unique
minimum theorems; it does not rebuild P0/P1 convex optimization. Public original
data and construction contracts are pinned. The axiom audit and complete
repository gates run before committing the milestone.

[Physical state-moment constraints](SOBOLEV_STATE_CONSTRAINTS.md) extend this
actual PDE problem with constructed original feasible-pair optima and finite
complementary multipliers under strict physical feasibility. The earlier
closed-control-set theorem retains its original scope.

## Coverage and remaining dependencies

Entry 24.01 advances Open→Partial for this concrete native Sobolev formulation.
Entries 24.02, 24.03, 24.06, 24.08, 24.09, 24.11 and 24.12 gain evidence for
this original whole-space elliptic problem and its H² tracking cost.

Bounded-domain H¹ formulations, traces, boundary conditions and boundary
actuators still need their own spaces and domain hypotheses. Physical L²
tracking, PDE adjoint identification, nonlinear or variable-coefficient
equations, evolution equations, pointwise state constraints, concrete finite-element
rates, and shape/topology optimization remain in the
[P2 dependency plan](P2_FORMALIZATION.md). The earlier abstract coercive weak
state/adjoint and Galerkin theorems retain their separate stated scope.
