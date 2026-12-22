# Physical Sobolev state moments and multipliers

[The state-constraint module](../../OptimizationDynamics/OptimalControl/SobolevStateConstraints.lean)
extends the [native whole-space elliptic problem](SOBOLEV_ELLIPTIC_CONTROL.md).
On a finite-dimensional real inner-product space `E`, the original state is a
complex tempered distribution satisfying

`Ay = y - (2π)⁻² Δy = f + Bu`.

The original load `f` and actuator outputs belong to native complex L²; the
control space is an arbitrary complete real Hilbert space. The native Bessel
inverse constructs its unique physical H² state. The original tracking cost is

`J(u,y) = ½ ‖y - solution z‖²_H² + α/2 ‖u‖²`.

Every H² target has an L² Bessel coordinate `z`. This is canonical Bessel H²
tracking. A separate physical L² tracking theorem is not asserted.

## Original constraints and computed observations

The original inequalities constrain the physical state:

`Re (y (φᵢ)) ≤ bᵢ`,

where `φᵢ` are original complex Schwartz tests. These are linear state moments,
including signed tests; no positivity of the tests is required. They are not
pointwise bounds on `y`.

`stateObservation φ` is the bounded real linear functional on L² loads obtained
by composing the native L² distribution embedding, the actual inverse Bessel
potential, native distribution evaluation at `φ`, and the real-part map.
`observation_of_equation` proves that **every** distribution solving the original
PDE has this computed observation. No observation operator, inverse or derivative
certificate is supplied. The actual reduced constraint derivative is

`ℓᵢ = (stateObservation φᵢ).comp B`.

The original inequalities define a derived closed convex set of controls. The
original feasible-pair optimum compares against every control in the original
control set `K` and every H² distribution satisfying its own PDE and all the
physical inequalities. It is proved equivalent to the existing Sobolev control
minimum on the intersection with the derived feasible set.

For `α > 0`, closed convex `K` and one original physically feasible control
construct the unique optimal control and its unique physical H² state.
**The family of state moments may be infinite for this existence result.**
The control set may be unbounded and infinite dimensional.

## Actual complementary multipliers

For a **finite** observation family, convex `K`, `α ≥ 0` and an original strictly
feasible control in `K`, every attained original optimum has actual multipliers
`qᵢ ≥ 0`. They satisfy the original physical complementarity equations

`qᵢ (Re (y* (φᵢ)) - bᵢ) = 0`

and the computed Lagrangian variational inequality on the original `K`:

`⟨B* (Bu* - (z-f)) + αu*, v-u*⟩ + Σᵢ qᵢ ℓᵢ(v-u*) ≥ 0`.

Conversely, this physical-state KKT system implies global optimality against
every original feasible pair. Under strict physical feasibility, the two
conditions are equivalent. Positive regularization and closed convex `K`
construct the optimum and multipliers together from the original PDE data.
For unrestricted controls, the actual continuous-dual Lagrangian derivative
is zero. Every strictly inactive observation has zero multiplier.

For any original competing feasible pair `(v,y)`, the actual multipliers give

`α/2 ‖v-u*‖² ≤ J(v,y) - J(u*,y*)`.

The primal control and physical state are unique when `α > 0`. Multiplier
uniqueness is not claimed. Strict feasibility is needed for the stated
multiplier construction, while primal existence only needs feasibility.

## Independent original-data checks

[The native regression](../../OptimizationDynamicsTest/OptimalControl/StateConstraints.lean)
starts with the discontinuous load `h = 1_[0,1]` on the real line. Its unit L²
norm is derived from Lebesgue measure. The original scalar actuator is
`Bu=u h`, forcing is zero, target is `solution (3h)`, and `α=1`.

A native smooth bump `ψ` has inner radius two, outer radius three and value one
on `[0,1]`. The original physical test is `φ=ψ-(2π)⁻²Δψ`. The original
PDE transpose identity derives `y(φ)=(Ay)(ψ)`; actual distribution integration
therefore gives `Re (state(u)(φ))=u`. No state-observation value is assumed.
The independently computed original reduced cost is `½(u-3)²+½u²`.

The physical threshold one changes the unconstrained optimum `3/2` to the
unique constrained optimum one, with actual cost `5/2`, reduced gradient
minus one and complementary multiplier one. The original native H² PDE and
comparisons against all feasible physical states are checked. A threshold two
retains the unconstrained optimum with zero multiplier. Further checks cover
nonzero forcing in the physical moment, an incompatible threshold with zero
actuator, an empty observation family, redundant active observations with
nonunique multipliers, and the physical feasible-pair quadratic error bound.

## Provenance and remaining scope

These are classical linear-quadratic state-moment optimization and Slater
multiplier arguments. The proof reuses the existing native Bessel solver,
Sobolev feasible-pair reduction, quadratic-control minimizer and finite-family
Slater theorem. Mathlib remains pinned at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The source states all hypotheses,
public construction contracts are pinned, and permanent theorem records retain
immutable proof links. The potential formalization contribution is the reusable
connection from actual physical distributional states to computed constraints,
actual multipliers and original feasible-pair guarantees. Mathematical novelty,
priority and first formalization are not claimed; no external novelty survey or
human novelty review is asserted.

Entry 24.10 is **Partial** at this actual whole-space H² state-moment scope.
Pointwise state constraints, bounded-domain traces and boundary controls, physical L² tracking, PDE realizations of adjoint
multipliers, infinite-dimensional constraint multipliers, nonlinear or evolution
state equations, and shape/topology optimization remain separate developments.
