# MPG Gradient Domination, Last-Iterate Zero-Sum MG, No-Regret, Markov CCE, Decentralized MARL, and CTDE (`18.13`–`18.18`)

This note summarizes the formalization of Section 18 items **`18.13`**, **`18.14`**, **`18.15`**,
**`18.16`**, **`18.17`**, and **`18.18`** (`Unassessed` → `Checked`).

## Modules

1. **`OptimizationDynamics/Game/Stochastic/MPGGradDomAndLastIterate.lean`** (`18.13`, `18.14`):
   - `mpg_simplex_gradient_domination` (`[leonardos2022]`): distribution-mismatch gradient
     domination bound reusing `markov_potential_nash_gap_eq_potential_gap` on arbitrary measurable
     state spaces `S`.
   - `mpg_pl_global_linear_rate` (`[ding2022]`): exact geometric convergence of potential error and
     full-history `nashGap` via `general_mpg_potential_nash_gap_bound` under PL domination.
   - `mpg_homogeneous_grad_domination_rate` (`[leonardos2022]`): exact `O(1/√T)` best-iterate
     full-history `nashGap` convergence under `1`-homogeneous gradient domination.
   - `zero_sum_mg_peg_last_iterate_l1` (`[cen2021]`): exact `(1 - η τ)^{t/2}` last-iterate `L¹`
     convergence composing `zero_sum_regularized_peg_linear_convergence` and
     `sq_l1_le_two_mul_klDiv` (Pinsker).
   - `zero_sum_mg_soft_shapley_last_iterate` (`[cen2021]`): exact `γ^t` last-iterate convergence
     on arbitrary measurable state spaces `S` via `soft_shapley_operator_contracting`.
   - `zero_sum_mg_extragradient_hilbert_linear` (`[wei2021]`): geometric last-iterate contraction
     of extragradient for strongly monotone Lipschitz saddle operators on real inner product spaces.

2. **`OptimizationDynamics/Game/Stochastic/NoRegretAndMarkovCCE.lean`** (`18.15`, `18.16`):
   - `no_regret_empirical_avg_is_approx_cce` (`[hart2000]`): empirical joint play of no-regret
     learners is an exact `ε`-CCE on arbitrary action spaces.
   - `no_regret_zero_sum_avg_is_approx_nash` (`[syrgkanis2015]`): time-averaged zero-sum no-regret
     play achieves exact `(ε₁ + ε₂)` duality gap over `bilinearPayoff`.
   - `hedge_external_regret_bound` (`[freund1997]`): self-contained Hedge external regret bound
     `log |A| / η + η B² T`.
   - `markov_cce_approx_blocks_multistage_deviations` (`[aumann1974]`): approximate `ε_i`-CCE
     multi-stage obedience `V_i^γ ≤ v_dev + ε_i / (1 - γ_i)` on arbitrary `GeneralMarkovGame`.
   - `v_learning_markov_cce_gap_bound` (`[jin2022]`): curse-of-multiagents-free `√(max_i |A i|)`
     Markov CCE gap bound composing `hedge_external_regret_bound`, `|A i| ≤ Amax`, and
     `markov_cce_approx_blocks_multistage_deviations` on `GeneralMarkovGame`.
   - `hedge_markov_cce_convergence_rate` (`[jin2022]`): end-to-end Hedge-to-Markov-CCE rate
     composing `hedge_external_regret_bound` and `markov_cce_approx_blocks_multistage_deviations`.

3. **`OptimizationDynamics/Game/Stochastic/DecentralizedMARLAndCTDE.lean`** (`18.17`, `18.18`):
   - `decentralized_consensus_error_contraction` (`[zhang2018]`): doubly-stochastic consensus
     disagreement contraction on arbitrary real normed spaces `H`.
   - `decentralized_average_iterate_tracking` (`[zhang2018]`): average-iterate invariance and
     Lipschitz gradient drift bound on arbitrary real normed spaces `H`.
   - `decentralized_network_td_tracking_rate` (`[zhang2018]`): coupled geometric tracking bound to
     an explicit `(D Emax + α σ²) / μ` ball on arbitrary normed groups `H`.
   - `qmix_igm_decentralized_argmax` (`[rashid2018]`): exact `QMIX` Individual-Global-Max (`IGM`)
     theorem on arbitrary action spaces `A i`.
   - `vdn_additive_igm_and_gap` (`[rashid2018]`): exact `VDN` `IGM` equivalence and additive
     suboptimality gap decomposition.
   - `ctde_counterfactual_baseline_unbiased` (`[rashid2018]`): exact CTDE counterfactual baseline
     invariance in arbitrary real vector spaces `H`.
