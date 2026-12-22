# Constructed weak and Sobolev PDE Nash games

[EllipticGame](../../OptimizationDynamics/OptimalControl/EllipticGame.lean) and
[SobolevGame](../../OptimizationDynamics/OptimalControl/SobolevGame.lean) construct
finite-player Nash equilibria from original state equations, control operators,
forcing, targets and admissible sets. Controls range over arbitrary real Hilbert
spaces. The closed convex admissible sets are nonempty and may be unbounded.

## Coercive weak state and player adjoints

The original data are a bounded coercive real bilinear form `a` on a Hilbert
state space, loads `B i : U i →L[ℝ] StrongDual ℝ V`, forcing `f`, a common bounded
observation `C : V →L[ℝ] H`, separate targets `z i`, and a common regularization
parameter `α`. The constructed state solves, for every test vector `v`,

`a(y,v) = (Σ_i B_i u_i + f)(v)`.

Player `i` minimizes

`J_i(u) = ½ ‖C y(u) - z_i‖² + (α/2) ‖u_i‖²`.

The actual state comes from the existing coercive variational solution operator
`S`. The potential is

`Φ(u) = ½ ‖C y(u)‖² + (α/2) Σ_i ‖u_i‖² - Σ_i ⟪z_i, C S(B_i u_i)⟫`.

Every unilateral loss change equals the corresponding potential change. This
identity holds for arbitrary control constraints and arbitrary `α`. For positive
`α`, completing the control square on the native Hilbert product `PiLp 2 U`
reduces the original potential to the existing quadratic tracking problem on a
translated nonempty closed convex set. Its constructed minimizer gives an
actual Nash equilibrium. No state, inverse, optimizer, contraction, derivative
or equilibrium witness is supplied. The observation need not be injective and
no small-interaction hypothesis is imposed.

Each player has a constructed transposed weak adjoint:

`a(v,p_i) = ⟪C y(u) - z_i, C v⟫`.

The native Fréchet derivative of its actual unilateral loss is
`(B_i).flip p_i + α • innerSL ℝ u_i`. With convex controls and `0 ≤ α`, Nash
optimality is equivalent to feasibility and every player inequality

`0 ≤ (B_i(v_i-u_i))(p_i) + α ⟪u_i,v_i-u_i⟫`, for every `v_i ∈ K_i`.

`exists_state_adjoint_nash` constructs a joint control, state and player-adjoint
system satisfying these original equations, VIs and actual Nash optimality.
The form may be nonsymmetric; the transposed state solver is reused directly.

## Original whole-space Sobolev equation

The concrete state space is the native tempered distributions on a
finite-dimensional real Euclidean space. Original distributed actuators map
real Hilbert controls into native complex `Lp ℂ 2 volume`. The shared physical
state has native `MemSobolev 2 2` regularity and solves

`(I - (2π)⁻² Δ)y = f + Σ_i B_i u_i`.

This is the original Laplacian equation, using the existing proved Bessel
multiplier identification and inverse. Its native H² coordinate is exactly the
original combined L² load. The desired physical state for player `i` is
`solution (z i)`. The tracking norm is the canonical Bessel H² norm of the
physical state error, represented by the L² norm of its coordinate.

`objective_of_equation` proves equality of the original cost for every native
H² state satisfying the original equation. `IsNashControl` therefore compares a
player against every admissible unilateral control and every original feasible
physical state for that deviation. `isNashControl_iff` identifies this full
feasible-pair comparison with the existing `Game.IsNashEquilibrium` predicate.
`exists_state_nash` constructs a physical H² state and controls satisfying it.

The actual scalar unilateral derivative is represented by the computed real
Hilbert gradient

`(B_i).adjoint (f + Σ_j B_j u_j - z_i) + α • u_i`.

The corresponding player VIs are necessary and sufficient for original
feasible-pair Nash optimality on convex sets when `0 ≤ α`. This is the control
gradient in original L² load coordinates. Identification of a spatial PDE
adjoint for this H² cost remains further scope.

## Independent regressions and provenance

[The weak-game regression](../../OptimizationDynamicsTest/Game/EllipticGame.lean)
independently solves a two-player scalar state and both adjoints. With targets
zero and two, nonnegative controls and `α=1`, the Nash profile is `(0,1)` with
total loss `3/2`. The social minimizer `(2/5,2/5)` has total loss `6/5` and fails
Nash optimality. The adjoints at the shared Nash state are `1` and `-1`.
A separate coercive state equation with zero actuation and negative control
regularization has no Nash equilibrium on the unbounded control space.

[The Sobolev regression](../../OptimizationDynamicsTest/Game/SobolevGame.lean) uses the
actual indicator of `[0,1]` on the real line as both distributed actuator and
fixed forcing. Its L² norm is derived from Lebesgue measure. The physical target
coordinates are zero and three times the indicator. The independently computed
Nash controls `(0,1)` produce the physical state for twice the indicator and
losses `2` and `1`. The first player's actual derivative is `2` at its active
constraint. Its guarantee is checked against every H² distributional state
solving the deviating original Laplacian equation with load `(2+v)` times the
indicator, for every `v≥0`.

The eighteen public theorem contracts carry folklore provenance; ten headlines
have reviewed literature-index titles. Twenty-five public contracts are pinned
without altering earlier statements. The constructions reuse the existing
potential-game, quadratic-tracking, weak elliptic, Bessel and Sobolev-control
foundations. These are standard quadratic-control and potential-game arguments;
mathematical originality is not claimed. The [result registry](../RESULT_REGISTRY.md)
retains permanent identities, exact hypotheses, source history and semantic
fingerprints separately from authorship, novelty opinions and publication.

## Remaining scope

Entry 24.13 is Partial. General player-dependent observations or regularization,
nonpotential interactions, nonlinear or evolution state equations, state and
shared constraints, bounded-domain traces and boundary controls, physical L²
state tracking, concrete spatial PDE adjoints and Nash uniqueness are not
established by these results. The weak existence theorem and concrete Sobolev
realization retain their stated hypotheses; neither completes general PDE games.
