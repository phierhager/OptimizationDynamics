# Physical two-cell material design

[Transmission](../../OptimizationDynamics/OptimalControl/MaterialDesign/Transmission.lean)
constructs the original physical PDE state and computes its compliance.
[TwoCell](../../OptimizationDynamics/OptimalControl/MaterialDesign/TwoCell.lean)
constructs actual density and binary optima against every original admissible
design-state pair. These are classical material-design calculations, formalized
using native derivatives, Lebesgue integration and the existing
[interval Poisson uniqueness](INTERVAL_SHAPE_OPTIMIZATION.md).

## Original physical equation and admissibility

For `l>0`, the physical domain is `(0,2l)`. Its two cells have positive
conductivities `a,b`. The original equation is `-(k y′)′=1`, with zero physical
endpoint states. Local coordinates are `x` on the left and `ξ=2l-x` on the right.
The original cell states `u,v` satisfy

`-a u″=1`, `-b v″=1`, `u(0)=v(0)=0`,

`u(l)=v(l)`, `a u′(l)+b v′(l)=0`.

`BoundaryPoisson` requires each local state and its native first derivative to
be continuous on `[0,l]`, with the actual first derivative at every closed-cell
point and the original second derivative in the interior. This is a declared
piecewise classical admissible class. Global extensions outside those cells may
differ. `TransmissionState` imposes these original equations and interface data;
it does not assume an inverse, a state formula or an optimality certificate.

Subtracting the actual affine boundary lift and multiplying by conductivity
constructs the existing unit-load zero-boundary Poisson state. Its uniqueness
and native calculus derive, for every original feasible pair,

`p=u(l)=v(l)=l²/(a+b)`,

`u(x)=x(l-x)/(2a)+px/l`, `v(ξ)=ξ(l-ξ)/(2b)+pξ/l`.

The formulas also construct an actual feasible pair. The assembled physical
state is `y(x)=u(x)` on the left and `v(2l-x)` on the right. Every original feasible
physical state is continuous, has zero endpoint values and equals this state
throughout `[0,2l]`. Uniqueness of extensions is not asserted.

The original flux is derived as

`k(x)y′(x)=C-x`, `C=l/2+al/(a+b)`,

away from the interface. The interface singleton is Lebesgue null. Native
integration by parts therefore proves the actual weak identity

`∫₀²ˡ k y′ ψ′ = ∫₀²ˡ ψ`

for every declared classical Dirichlet test `ψ`, with continuous native first
derivative and zero endpoint values. No classical derivative at the material
interface, arbitrary Sobolev test class or general weak-solution theorem is assumed.

## Actual physical compliance and density optimum

The original compliance is the actual physical integral `J=∫₀²ˡ y(x) dx`, also
identified with the Lebesgue integral over the open PDE domain. Native interval
integration derives

`J(a,b)=l³(a+b)/(12ab)+l³/(a+b)`.

For any positive total-conductivity bound `S`, the exact gap is

`J(a,b)-4l³/(3S) = l³(a-b)²/[12ab(a+b)]`

`                         + 4l³[S-(a+b)]/[3(a+b)S]`.

When `a+b≤S`, both terms are nonnegative. Equality holds exactly when `a=b` and
the budget is saturated. This is a global comparison, with no stationarity input.

The original material densities `s,t∈[0,1]` set

`a=α+(β-α)s`, `b=α+(β-α)t`, `0<α<β`.

The actual physical density is the two-cell function taking values `s,t`. Its
native volume integral equals `l(s+t)`, so the original volume bound `≤lr` is
exactly `s+t≤r`, for `r∈[0,2]`. Pointwise interpolation gives the actual physical
conductivity. The derived total-conductivity bound is `S=2α+(β-α)r`.

The design `s=t=r/2` and its actual original transmission state attain the
original minimum `4l³/(3S)` against every original feasible density-state pair.
Equality forces both densities to be `r/2`. Thus density uniqueness and physical
state uniqueness are proved, including zero and full budgets.

This density problem is a finite-cell box extension of binary choices with a
**declared linear conductivity interpolation** (SIMP exponent one) and a positive
lower phase. It is not a homogenized effective-conductivity model or a proved
lower-semicontinuous envelope of the binary problem.

## Binary designs and strict density advantage

At budget one, the original binary class has three feasible choices: `(0,0)`,
`(1,0)` and `(0,1)`. Both one-high-phase placements are actual attained global
minima, with their original physical PDE states. Exactly those two choices
attain the binary minimum. Reflection preserves compliance and need not preserve
the physical state. The equal-density advantage is exactly

`J(α,β)-J((α+β)/2,(α+β)/2)=l³(α-β)²/[12αβ(α+β)]>0`.

[Independent native checks](../../OptimizationDynamicsTest/OptimalControl/MaterialDesign.lean)
use `l=1/2`, `α=1`, `β=3`, `r=1`. The density optimum has physical cost `1/24`;
each binary optimum has cost `13/288`, a strict gap `1/288`. The all-low cost is
`1/12`. The reflected binary physical states at `x=1/4` are respectively `1/24`
and `1/16`, so they differ. Tests check the actual physical flux, volume integral,
coefficient values, arbitrary-original-state comparisons, endpoint budgets,
non-unit domains and the original weak identity.

## Native coefficient and density sensitivities

[Material sensitivity](../../OptimizationDynamics/OptimalControl/MaterialDesign/Sensitivity.lean)
varies the original left conductivity `a`, holding `b` and the geometry fixed.
Writing `S=a+b`, native parameter differentiation gives the actual local state
variations

`zL(x)=-x(l-x)/(2a²)-lx/S²`, `zR(ξ)=-lξ/S²`.

The assembled physical state has this native parameter derivative even at the
material interface. Every family satisfying the original transmission equations
for positive conductivities has the same derivative inside the physical domain.
No parameter regularity, derivative, inverse or state-formula certificate is an
input: original physical state uniqueness derives the parameter dependence.

Native spatial derivatives verify the original linearized cell equations

`-a zL″=u″`, `-b zR″=0`,

with zero outer boundary values, matching interface traces and the differentiated
original flux condition

`u′(l)+a zL′(l)+b zR′(l)=0`.

The original state slope in this condition comes from differentiating the actual
conductivity. The physical modified flux is derived, away from the interface, as

`k z′ + 1_left y′ = lb/S²`.

Native interval integrability, singleton nullity and the fundamental theorem
therefore prove the actual linearized weak equation

`∫₀²ˡ k z′ ψ′ = -∫₀ˡ u′ ψ′`

for every declared classical Dirichlet test. The source can be the left state
of **every original feasible pair**, using its original native derivative.

Native differentiation and actual physical gradient integration give

`∂a J=-l³/(12a²)-l³/S²=-∫₀ˡ (u′)²`,

`∂b J=-l³/(12b²)-l³/S²`.

The first identity holds for the actual compliance of every original feasible
positive-parameter state family. State variations here concern the left
conductivity; the right-conductivity cost derivative follows by reflection.

For the declared interpolation with `d=β-α>0`, the left-density derivative is
`d ∂a J<0`. A material-preserving transfer `(s,t)→(s+q,t-q)` has native derivative

`d l³/12 (1/b²-1/a²)` at `q=0`.

It vanishes at the constructed equal-density optimum. Its unconstrained partial
derivatives remain negative. These derivatives concern the positive-conductivity
extension. At zero or full budgets, small nonzero transfers need not satisfy the
density box constraints. At interior budgets, sufficiently small transfers do.

[Independent native checks](../../OptimizationDynamicsTest/OptimalControl/MaterialSensitivity.lean)
compute `∂a J=-31/3456` and `∂b J=-7/384` at `l=1/2,a=3,b=1`, nonzero interface and
physical-state variations, and the nonhomogeneous differentiated interface flux.
The concrete test `ψ=x(1-x)/2` gives weak source integral `11/576` and linearized
left-hand side `-11/576`. At the half-volume density optimum, an unconstrained
partial is `-1/48` while the material-transfer derivative is zero. A feasible
unbalanced density pair has transfer derivative `4/675` and strictly larger
physical cost. Endpoint-budget tests reject false box feasibility.

## Scope and provenance

These results use folklore provenance and make no mathematical originality,
novel-proof, priority or first-formalization claim. Their contribution is reusable
machine-checked integration of original physical transmission, actual compliance
and all-feasible-pair material comparisons. The exact compiled formal types and
immutable proof sources determine each theorem's scope. No external novelty
survey, human novelty review or inferred result authorship is asserted.

Research objective 24.15 is Partial. General material/topology function spaces,
homogenized or continuum relaxed existence, weak/Sobolev states and traces,
general material sensitivity, nonlinear phase laws or SIMP powers, arbitrary cell families,
true void/topology limits and numerical optimization remain.
