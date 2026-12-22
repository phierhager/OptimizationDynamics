# Thompson Sampling, KL-UCB, and High-Probability EXP3 (`12.10`–`12.12`)

Formalization upgrades for roadmap entries **`12.10`**, **`12.11`**, and **`12.12`**, adding
13 `@[main_result]` (all `@[convergence]`) theorems across three new modules under
`OptimizationDynamics/Convergence/OnlineLearning/` without modifying any existing library module or
shared index file.

## `12.10` — Thompson Sampling

Module:
[`ThompsonSampling.lean`](../../OptimizationDynamics/Convergence/OnlineLearning/ThompsonSampling.lean)
(reference: `[russo2016]`).

- `ts_bayesian_regret_of_info_ratio`: Russo–Van Roy information-ratio Bayesian regret bound
  `∑ r t ≤ √(Γ T I_total)` via finite Cauchy–Schwarz.
- `ts_bayesian_regret_entropy_bound`: caps cumulative mutual information by prior Shannon entropy
  `-negEntropy p ≤ log |I|` (reusing `negEntropy` and `relativeEntropy_nonneg_of_mem` from
  `Entropy.lean`).
- `ts_information_ratio_le_half_card`: sharp one-step finite-action bound `Γ ≤ K / 2` derived
  directly from `bernoulliKL_pinsker`.
- `ts_finite_action_bayesian_regret_le`: end-to-end `√((K / 2) T log K)` bound.
- `ts_sequential_prob_bayesian_regret_le`: Bochner-expectation version on arbitrary measure spaces.

## `12.11` — KL-UCB

Module: [`KLUCB.lean`](../../OptimizationDynamics/Convergence/OnlineLearning/KLUCB.lean)
(reference: `[garivier2011]`).

- `bernoulliKL`, `bernoulliKL_pinsker` (`2 (p - q)² ≤ kl(p, q)`), `bernoulliKL_mono_right`,
  `IsKLUCBIndex`, and `kl_ucb_select_imp_bad_event` (pull-event implication directly from
  `IsKLUCBIndex`).
- `kl_ucb_chernoff_tail_le`: sharp one-sided Chernoff–KL tail bound
  `μ.real {ω | q ≤ X_bar ω} ≤ exp (-n kl(q, p))` on arbitrary probability spaces.
- `sum_exp_neg_Ico_le`: exact geometric tail sum
  `∑ n ∈ Ico n₀ T, exp (-n c) ≤ exp (-n₀ c) / (1 - exp (-c))`.
- `kl_ucb_expected_pulls_le`: probability-space expected pull bound composing
  `kl_ucb_chernoff_tail_le` with `sum_exp_neg_Ico_le`:
  `E[N_a] ≤ n₀ + ∑ t < T, μ.real (optFail t) + exp(-n₀ kl(q_a, μ_a)) / (1 - exp(-kl(q_a, μ_a)))`.
- `kl_ucb_regret_le`: distribution-dependent finite-time regret summed over finite arm sets.
- `kl_ucb_pinsker_dominates_ucb1`: proves `Δ / kl(μ_a, μ*) ≤ 1 / (2 Δ)`.

## `12.12` — EXP3 High-Probability Bounds

Module: [`Exp3HighProb.lean`](../../OptimizationDynamics/Convergence/OnlineLearning/Exp3HighProb.lean)
(reference: `[auer2002]`).

- `exp3pOptimisticLoss`, `exp3pBeta`, `exp3pPolicy`, `exp_le_one_add_add_sq`, and
  `exp3p_optimistic_loss_mgf_le` (exact one-step conditional MGF bound `≤ 1` for
  `exp3pOptimisticLoss`).
- `exp3p_realized_loss_freedman_bound`: direct application of
  `bounded_martingale_difference_freedman` on arbitrary probability spaces.
- `exp3p_biased_estimator_concentration`: Markov–Chernoff upper-confidence tail bound for
  `exp3pOptimisticLoss`.
- `exp3p_deterministic_ew_regret_le`: deterministic exponential-weights regret permitting negative
  optimistic losses (`-η ℓ̃ ≤ 1`) via `exp_le_one_add_add_sq`.
- `exp3p_high_prob_regret_le`: end-to-end `EXP3.P` theorem composing all three bounds with
  `η = β = exp3pBeta K T δ` and `p = exp3pPolicy w β`, proving simultaneous regret
  `≤ 18 √(K T log (2 K / δ))` across all arms `i* ∈ I` with probability `≥ 1 - δ`.

## Verification

Tested in
[`Section12BanditsChecked.lean`](../../OptimizationDynamicsTest/OnlineLearning/Section12BanditsChecked.lean) with
concrete instantiations and `#print axioms` checks confirming all 13 declarations depend only on
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
