# Offline RL, Concentrability, Optimism, PAC-MDP, Regret, and Lower Bounds (`15.24`–`15.29`)

This note summarizes the formalization closing Section 15: items **`15.24`**, **`15.25`**,
**`15.26`**, **`15.27`**, **`15.28`**, and **`15.29`** (`Unassessed` → `Checked`).

## Modules

1. **`OptimizationDynamics/Convergence/RL/OfflineConcentrability.lean`** (`15.24`, `15.25`):
   - `single_policy_concentrability_le_all_policy` (`[munos2008]`): Radon–Nikodym domination of
     single-policy concentrability by all-policy concentrability on arbitrary measurable spaces `Ω`.
   - `concentrability_lp_change_of_measure_le` (`[munos2008]`): `L^p` (`1 < p`) concentrability
     change-of-measure bound via Hölder's inequality (`C^{1/q} ‖e‖_{L^p(μ)}`).
   - `concentrability_discounted_bellman_amplification` (`[munos2008]`): exact Munos–Szepesvári
     geometric `(1 - γ)⁻²` Bellman-error amplification.
   - `concentrability_epsilon_greedy_bound` (`[munos2008]`): sharp `|A| / ε` finite-action
     concentrability bound and support-mismatch impossibility.
   - `offline_fqi_error_propagation` (`[munos2008]`): finite-time Fitted Q-Iteration contraction
     and greedy action-value gap bound on arbitrary `(S, A)`.
   - `offline_pevi_suboptimality_le` (`[jin2021]`): Jin–Yang–Wang pessimism principle (`PEVI`)
     proving exact no-overestimation (`V̂ ≤ V*`, `V̂ ≤ V^{π̂}`) and single-policy suboptimality.
   - `offline_pevi_high_prob_bound` (`[jin2021]`): high-probability `PEVI` guarantee composing
     `offline_pevi_suboptimality_le` directly over the uniform Bellman-error coverage event.

2. **`OptimizationDynamics/Convergence/RL/OptimismAndPACMDP.lean`** (`15.26`, `15.27`):
   - `optimistic_vi_upper_bound` (`[azar2017]`): backward-induction optimism `V*_h ≤ V̄_h`.
   - `optimistic_vi_regret_decomposition` (`[azar2017]`): exact telescoping episodic regret
     decomposition into bonus sums and martingale differences.
   - `optimistic_vi_hoeffding_bonus` (`[azar2017]`): finite-sample confidence bonus
     `H √(log(2/δ) / (2 n))` reusing `hoeffding_twoSided`.
   - `pac_mdp_simulation_lemma` (`[strehl2009]`): sharp discounted Simulation Lemma
     `(ε_r + γ V_max ε_P) / (1 - γ)`.
   - `pac_mdp_escape_or_accurate` (`[strehl2009]`): known-set escape dichotomy derived from
     `pac_mdp_simulation_lemma` (`p_esc ≥ ε / (2 V_max)`).
   - `pac_mdp_sample_complexity_bound` (`[strehl2009]`): horizon-independent pigeonhole `PAC-MDP`
     bound `|S| |A| m / p_min` proved from a.e. visit caps and escape-partition expectation.

3. **`OptimizationDynamics/Convergence/RL/RLRegretBounds.lean`** (`15.28`):
   - `priorVisits`: running number of prior visits to `z t` before step `t`.
   - `visitation_inverse_sqrt_sum_le` (`[jaksch2010]`): exact `2 √(|I| T)` Cauchy–Schwarz
     visitation bonus sum bound.
   - `visitation_inverse_sum_le` (`[azar2017]`): exact `|I| (1 + log T)` harmonic visitation bound.
   - `ucbvi_episodic_regret_bound` (`[azar2017]`): explicit `UCB-VI` episodic regret bound
     `4 H √(S A H K log(2 S A H K / δ)) + ∑ ξ` composing `optimistic_vi_regret_decomposition`,
     `sum_priorVisits_eq`, and `visitation_inverse_sqrt_sum_le`.
   - `ucrl2_avg_reward_regret_bound` (`[jaksch2010]`): explicit `UCRL2` unichain regret bound
     `2 D S √(A T log(2 S A T / δ)) + ∑ ξ` over `priorVisits`.

4. **`OptimizationDynamics/LowerBound/RLSampleComplexity.lean`** (`15.29`):
   - `rl_kl_divergence_lower_bound_le_cam` (`[lattimore2020]`): Bretagnolle–Huber two-hypothesis
     sample complexity lower bound `N ≥ log(1 / (4 δ)) / (c ε²)`.
   - `mdp_contextual_minimax_regret_lower_bound` (`[jaksch2010]`): multi-state tabular MDP minimax
     regret lower bound reusing `auer_minimax_bernoulli_lower_bound`.
   - `rl_episodic_minimax_regret_lower_bound` (`[lattimore2020]`): sharp `Ω(H √(S A K))` episodic
     absorbing-chain minimax regret lower bound over `K = S * m` total episodes (`episodicMDPValue`).
   - `mdp_discounted_pac_sample_complexity_lower_bound` (`[lattimore2020]`): discounted-horizon
     Bernoulli MDP PAC sample complexity lower bound via `bernoulliKL_half_le`.
