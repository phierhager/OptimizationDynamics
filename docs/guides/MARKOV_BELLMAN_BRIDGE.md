# Section 26.12 Bridge: Markov Best Responses and Bellman Optimality

This guide documents the new bridge module upgrading roadmap entry **`26.12`** (Markov best
responses ↔ Bellman optimality) from `Partial` to `Checked` on branch
`work/p0-sec26-markov-bellman-bridge-checked` (base `2321c9d`).

## New Modules

1. **`OptimizationDynamics/Game/Stochastic/MarkovBellmanBridge.lean`** (`26.12`,
   5 `@[main_result]`)
   - `stationary_deviation_value_eq_best_response_mdp` (`[maitra1996]`): exact general-measurable
     bridge between unilateral stationary deviations in `GeneralMarkovGame` and `policyOperatorBM`,
     `policyValueBM`, and `discountedReturn` of the induced `bestResponseMDP`.
   - `markov_best_response_iff_bellman_optimal` (`[maitra1996]`): four-way equivalence for any
     admissible stationary Markov kernel between stationary best-response optimality, full-history
     behavioral best-response optimality across all initial probability measures `μ₀`, equality with
     `optimalValueBM`, and Bellman optimality fixed-point feasibility.
   - `approx_markov_best_response_of_bellman_residual` (`[puterman1994]`): quantitative two-sided
     bridge between Bellman optimality residuals `‖T_i v - v‖_∞` and unilateral full-history
     deviation regret (including measurable greedy best-response extraction with
     `2 γ_i δ / (1 - γ_i)` regret).
   - `approx_mpe_iff_coupled_bellman_residual_bound` (`[puterman1994]`): two-sided global
     approximate Markov perfect equilibrium (`ε`-MPE) characterization via coupled Bellman
     optimality residuals across all players.
   - `finite_markov_game_to_general_compatibility` (`[shapley1953]`): exact embedding
     `FiniteMarkovGame.toGeneralMarkovGame` proving pointwise value equality and exact MPE
     equivalence between `Game/Stochastic/Basic.lean` and `GeneralMarkovGame.lean`.

2. **`OptimizationDynamicsTest/DecisionProcess/MarkovBellmanBridgeChecked.lean`**
   - Concrete continuous-state (`ℝ`), compact-action (`Icc 0 1`) two-player stochastic game
     witness plus `#print axioms` on all 5 `@[main_result]` declarations.

All cited keys (`maitra1996`, `puterman1994`, `shapley1953`) reuse existing canonical entries in
`docs/references.bib`.
