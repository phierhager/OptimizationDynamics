# General-State Multi-Agent Policy Gradients (`18.05`)

This note summarizes the Lean formalization upgrading roadmap item **`18.05`** (`Partial` →
`Checked`) on top of the approved general-state single-agent policy gradient stack (`15.13`,
`15.18`, `15.19`).

## Modules

1. **`OptimizationDynamics/Game/Stochastic/GeneralPolicyGradient.lean`** (`882` lines, 6
   `@[main_result]`):
   - Defines `FiniteActionMarkovGame I S A` on arbitrary measurable state spaces `S`, finite player
     sets `I`, and finite nonempty action spaces `A i`, with induced single-agent
     `bestResponseMDP` matching unilateral policy transitions, values, returns, and discounted state
     occupation measures in the common joint process.
   - Lifts `PolicyGradient.lean` (`[sutton1999]`):
     - `general_player_policy_gradient_density`
     - `general_player_policy_gradient_score`
     - `general_player_policy_gradient_advantage_baseline`
     - `general_player_policy_gradient_bochner`
   - Proves the stationary Markov Nash Bellman best-response characterization
     (`general_is_markov_nash_iff_best_response`) and lifts `PolicyGradientDomination.lean`
     (`[agarwal2021]`):
     - `general_player_nash_gap_le_concentrability`
     - `general_softmax_nash_gap_le_grad_norm`

2. **`OptimizationDynamics/Game/Stochastic/GeneralMAPGConvergence.lean`** (`1099` lines, 7
   `@[main_result]`):
   - **Markov potential games (`[leonardos2022]`, `[ding2022]`)**:
     - `markov_potential_nash_gap_eq_potential_gap` (exact deviation-gap = potential-drop identity
       and global-minimizer Nash optimality).
     - `markov_potential_pg_average_grad_norm_sq_le` (`O(1/T)` average squared gradient-norm rate).
     - `markov_potential_pg_nash_gap_rate_inv_sqrt` (`O(1/√T)` best-iterate Nash-gap convergence
       under smooth potential descent and multi-agent gradient domination).
     - `markov_potential_coordinate_npg_monotone` (unconditional potential decrease for actual
       `PosFinitePolicy.npgStep` updates) and `markov_potential_npg_nash_gap_rate_inv_steps`
       (unconditional `O(1/T)` coordinate NPG guarantee with zero descent or coverage assumptions).
   - **Two-player zero-sum games (`[daskalakis2020]`, `[cen2021]`)**:
     - `sq_l1_le_two_mul_klDiv` (sharp finite-simplex Pinsker inequality `‖p - q‖₁² ≤ 2 KL(p ‖ q)`).
     - `zero_sum_unregularized_mwu_duality_gap_le` (`O(1/T)` duality gap of unregularized
       symmetric MWU / NPG).
     - `zero_sum_regularized_peg_linear_convergence` (exact `(1 - η τ)^t` geometric KL
       contraction of entropy-regularized policy extragradient when `η (‖Q‖_∞ + τ) ≤ 1`).
     - `soft_shapley_operator_contracting` (outer `γ`-contraction of the entropy-regularized
       Shapley Bellman operator on arbitrary measurable state spaces `S`).

3. **`OptimizationDynamicsTest/Game/GeneralMAPGTest.lean`**: tests a concrete 2-player
   continuous-state (`ℝ`) team/potential `FiniteActionMarkovGame`, non-uniform Matching Pennies
   entropy-regularized PEG linear convergence (`(3/4)^t`), unregularized MWU duality gap,
   and `#print axioms` on all 13 `@[main_result]` declarations.

## Citations

Added to `docs/references.bib` (byte-canonical): `cen2021`, `daskalakis2020`, `ding2022`,
`leonardos2022`; reuses `agarwal2021` and `sutton1999`.
