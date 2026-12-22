# Differential Game Values, Isaacs Condition, HJI, and Maximum Principles (`19.07`–`19.12`)

This document summarizes the Lean 4 formalization of Roadmap IDs `19.07` through `19.12` in
Section 19 (`OptimizationDynamics/Game/Differential/`), over arbitrary complete real Hilbert
spaces `H` and measurable control spaces. It builds directly on
`OptimizationDynamics.OptimalControl.HJB` (`BolzaControlData`, `HasJointDeriv`,
`hasDerivAt_comp_trajectory`, `hjb_trajectory_ftc`), `Nonanticipative` (`IsNonanticipative`),
and `Pontryagin` (`pontryagin_maximum_principle_ae`, `mangasarian_sufficient_optimality`).

## Modules

- `OptimizationDynamics/Game/Differential/IsaacsAndHJI.lean` (`19.07`, `19.08`, `19.09`)
- `OptimizationDynamics/Game/Differential/VerificationCoupledHJPMP.lean` (`19.10`, `19.11`, `19.12`)
- `OptimizationDynamicsTest/OptimalControl/DiffGameIsaacsHJIPMPChecked.lean` (concrete witnesses and
  `#print axioms` checks for all 12 `@[main_result]` declarations)

## Roadmap Coverage and Main Results

### `19.07` — Upper and lower game values (`[bardi1997]`)
- `differential_game_lower_le_upper_value`: Open-loop weak minimax duality
  (`lowerOpenLoopValue ≤ upperOpenLoopValue`) on actual Carathéodory trajectories of
  `ZeroSumDiffGame H U W`, plus the Elliott–Kalton causal-play inequality
  (`upperEKValue ≤ lowerEKValue`) over `IsNonanticipative` strategies.
- `differential_game_saddle_point_value_eq`: Open-loop saddle points yield equal lower and upper
  values, unique saddle values, and pairwise interchangeability.

### `19.08` — Isaacs condition (`[bardi1997]`)
- `isaacs_hamiltonian_weak_duality_and_saddle`: `H⁻ ≤ H⁺` everywhere on `ℝ × H × H`, with
  `SatisfiesIsaacsCondition` whenever the pre-Hamiltonian admits a saddle point on `U_set × W_set`.
- `isaacs_condition_separable_and_affine`: Exact Isaacs condition and additive splitting
  `H⁻ = H⁺ = inf h₁ + sup h₂` for separable dynamics and running costs.

### `19.09` — Hamilton–Jacobi–Isaacs equations (`[crandallishii1992]`, `[bardi1997]`)
- `hji_classical_solution_is_viscosity_solution`: Every `C¹` classical solution of the backward
  HJI PDE on an arbitrary real Hilbert space `H` is a Crandall–Lions viscosity solution
  (`IsHJIViscositySolution`, handling both interior `t > 0` and boundary `t = 0`).
- `hji_viscosity_dpp_solution`: Evans–Souganidis / Bardi–Capuzzo-Dolcetta derivation from
  one-step differential-game dynamic programming inequalities along differentiable trajectories via
  `hasDerivAt_comp_trajectory` and `tendsto_slope_zero_right`.

### `19.10` — Differential game verification theorems (`[bardi1997]`)
- `differential_game_hji_verification_saddle`: Smooth `C¹` HJI verification theorem via
  `hjb_trajectory_ftc` proving that saddle-realizing controls yield an exact global open-loop
  saddle point with value `W(t₀, x₀)`.
- `differential_game_hji_comparison_uniqueness`: Exact uniqueness `W₁(t₀, x₀) = W₂(t₀, x₀)` across
  saddle-verified `C¹` HJI solutions with identical terminal cost.

### `19.11` — Coupled Hamilton–Jacobi systems (`[yongzhou1999]`)
- `coupled_hj_verification_feedback_nash`: Verification of `N`-player Nash equilibria solving
  coupled Hamilton–Jacobi PDE systems on arbitrary complete real Hilbert spaces `H` (deviations
  are open-loop against fixed opponent controls `u*` rather than closed-loop feedback responses).
- `coupled_hj_two_player_zerosum_reduces_to_hji`: Exact bidirectional equivalence between the
  2-player zero-sum coupled HJ system (`V₁ = W`, `V₂ = -W`) and the scalar Isaacs HJI equation
  with pointwise saddle optimality.

### `19.12` — Differential game maximum principles (`[yongzhou1999]`)
- `differential_game_open_loop_pmp_necessary`: Multi-player open-loop Pontryagin Maximum
  Principle on coupled `N`-player dynamics `f(t, x, u)` internally constructing
  `playerInducedSystem` and invoking `pontryagin_maximum_principle_ae` with coupled adjoint
  costates.
- `differential_game_pmp_sufficient_nash`: Multi-player Mangasarian sufficient Maximum Principle
  on coupled `N`-player dynamics `f(t, x, u)` internally constructing `playerInducedSystem` and
  invoking `mangasarian_sufficient_optimality` to certify global `N`-player open-loop Nash
  equilibria.

## References

All citations reuse verified existing entries in `docs/references.bib`:
`[bardi1997]`, `[crandallishii1992]`, and `[yongzhou1999]`.
