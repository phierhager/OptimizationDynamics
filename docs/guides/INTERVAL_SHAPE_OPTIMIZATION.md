# A constructed physical Poisson shape optimum

[The shape development](../../OptimizationDynamics/OptimalControl/IntervalShape.lean)
uses the actual changing physical domain `Ω_l=(0,l)`. Admissible lengths are
`l∈[3/2,3]`. The original state equation and cost are

`-y″=1` in `Ω_l`, `y(0)=y(l)=0`,

`J(l,y)=½∫_{Ω_l}(y(x)-½)² dx + |Ω_l|/24`.

The state and its native first derivative are continuous on `[0,l]`; the
original first derivative and Poisson equation hold in the interior. This is
a classical interval problem. No state solver, optimizer, reduced cost formula
or shape derivative is supplied as an assumption.

## Original physical states and costs

The constructed state is `y_l(x)=x(l-x)/2`. Native spatial differentiation proves
the original PDE and both boundary values. For every original feasible state,
two applications of the native fundamental theorem of calculus first derive
`y′(x)=y′(0)-x` and then `y(x)=y′(0)x-x²/2`. The original right boundary forces
`y′(0)=l/2` for `l>0`. Every original feasible state consequently equals `y_l`
throughout the actual closed physical interval.

This is uniqueness **inside the physical domain**. Global extensions outside
`[0,l]` can differ. Original feasible tracking integrals are integrable, and the
native interval-integral presentation is proved equal to the original open-domain
integral and actual Lebesgue-volume penalty.

Native integration of the physical state gives

`j(l)=J(l,y_l)=l⁵/240-l³/24+l/6`.

The proof constructs and differentiates an actual polynomial primitive of the
original physical squared tracking error. Every original feasible state has
this same cost, by the derived physical-domain uniqueness.

## Actual original optimum

The exact original cost gap is

`j(l)-j(2)=(l-2)²(l³+4l²+2l-8)/240`.

The second factor is strictly positive for every `l≥3/2`. This proves global
minimality and equality exactly when `l=2`, without assuming a stationary point
or an optimality certificate. The existence theorem constructs the original
physical domain `(0,2)` and state `y_2`, with cost `2/15`, and compares them
against **every original classical feasible shape-state pair** in the admissible
family. The optimal length is unique; the physical state is unique on its domain.

The lower length restriction matters. The excluded interval of length one has
cost `31/240`, which is strictly smaller than `2/15`. No minimum over arbitrary
positive lengths is claimed.

## Domain perturbations and actual shape derivatives

The actual reference-domain deformation is `T_l(ξ)=lξ`. For `l>0`, a native
bijection maps `(0,1)` onto the original physical domain `(0,l)`. Continuity and
native derivatives give spatial Jacobian `l` and domain velocity `ξ` at the
reference coordinate.

The pulled physical state and its native material derivative are

`Y(l,ξ)=y_l(T_l(ξ))=l²ξ(1-ξ)/2`,

`∂_lY(l,ξ)=lξ(1-ξ)`.

At fixed physical coordinate, the actual Eulerian state derivative is
`z(x)=∂_ly_l(x)=x/2`. The native derivatives satisfy

`∂_lY(l,ξ)=z(T_l(ξ))+y_l′(T_l(ξ))ξ`.

Both material boundary derivatives vanish. The Eulerian derivative instead
solves the actual differentiated PDE and moving Dirichlet data

`-z″=0`, `z(0)=0`, `z(l)=-y_l′(l)=l/2`.

Thus zero material boundary derivative does not imply zero Eulerian boundary
datum. Native differentiation of the original moving-domain cost also proves

`j′(l)=(l²-2)(l²-4)/48`.

This is a derivative of the actual physical integral after solving its original
PDE. It is not a general Hadamard boundary formula or an adjoint shape theorem.

## Independent native checks and scope

[Regressions](../../OptimizationDynamicsTest/OptimalControl/IntervalShape.lean) check distinct
physical domains, volumes and states at lengths `3/2`, `2` and `3`; the original
optimal tracking integral `1/10`; costs `361/2560`, `2/15` and `31/80`; and the
positive lower-endpoint cost gap `59/7680`. They instantiate comparison against
every original feasible state and compute the cost derivative at two and three.

At `l=2, ξ=1/4`, the native material derivative is `3/8`, while the Eulerian
derivative at physical `x=1/2` is `1/4`. At the moving right boundary they are
zero and one. A zero-length deformation fails the actual reference-domain
bijection. A constructed original feasible extension agrees with the physical
state on `[0,2]` and differs outside, checking the uniqueness restriction.

All 31 public proofs carry folklore provenance. The 39 declarations have pinned
contracts, including eight indexed headlines. The reusable contribution is a
machine-checked integration of original changing domains, physical PDE states,
native tracking integrals, domain perturbations and all-feasible-pair optimization.
No mathematical originality, priority or first-formalization claim is made.

Entry 24.14 is **Partial** at this one-parameter classical real-interval scope.
General or multidimensional domains, weak Sobolev state spaces and traces,
general shape compactness and existence, adjoint/Hadamard sensitivity,
nonlinear state PDEs and shape algorithms remain. Topology and material design
require their own admissible classes and existence proofs.
