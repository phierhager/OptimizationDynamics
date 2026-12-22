# Cooperative, Pursuit–Evasion, Approximation & HJ Bridges (`19.17`–`19.20`, `26.18`–`26.19`)

This document summarizes the Lean 4 formalization closing Section 19 (`19.17`–`19.20`) and the
differential-game / HJB / dynamic-programming cross-field bridges (`26.18`–`26.19`) over arbitrary
complete real Hilbert spaces `H`.

## Modules

1. `OptimizationDynamics/Game/Differential/CoopPursuitApproxLearn.lean` (`19.17`–`19.20`, 8
   `@[main_result]` theorems):
   - **`19.17` (Cooperative differential games):** `coop_dg_pareto_efficiency_and_idp`,
     `coop_dg_shapley_and_dynamic_core_stability` (exact permutation-based Shapley efficiency,
     symmetry, null-player axioms, and dynamic core time-consistency).
   - **`19.18` (Pursuit–evasion games):** `pursuit_evasion_barrier_and_lyapunov_capture`,
     `pursuit_evasion_isotropic_linear_capture_iff`.
   - **`19.19` (Differential game approximation):** `diff_game_euler_trajectory_error_bound`,
     `diff_game_discrete_value_convergence`.
   - **`19.20` (Learning in differential games):**
     `diff_game_continuous_fictitious_play_zero_sum`,
     `diff_game_potential_gradient_play_convergence`.
2. `OptimizationDynamics/Game/Differential/CrossFieldHJBridges.lean` (`26.18`–`26.19`, 4
   `@[main_result]` theorems):
   - **`26.18` (Differential games ↔ HJI bridge):** `diff_game_dummy_opponent_reduces_to_hjb`,
     `diff_game_hji_saddle_bridges_bellman_and_coupled_hj`.
   - **`26.19` (HJB ↔ dynamic programming bridge):** `hjb_continuous_value_iff_dpp_and_viscosity`,
     `hjb_time_discretized_bellman_operator_convergence`.
3. `OptimizationDynamicsTest/Game/CoopPELearnBridgesChecked.lean`: concrete witnesses and `#print axioms`
   checks for all 12 `@[main_result]` theorems.

## References

All citations reuse verified existing entries in `docs/references.bib`:
`[bardi1997]`, `[bellman1957]`, `[bertsekas2000]`, `[crandallishii1992]`, `[fudenberg1998]`,
`[shapley1953]`, and `[yongzhou1999]`.
