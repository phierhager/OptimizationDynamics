# RL Policy Evaluation, Importance Sampling, Monte Carlo, and TD(0) (`15.01`–`15.05`)

This note summarizes the formalization of Section 15 items **`15.01`**, **`15.02`**, **`15.03`**,
**`15.04`**, and **`15.05`** (`Unassessed` → `Checked`).

## Modules

1. **`OptimizationDynamics/Convergence/RL/OffPolicyCoverage.lean`** (`15.01`, `15.02`):
   - `off_policy_importance_ratio_unbiased` (`[precup2000]`): exact Radon–Nikodym change of measure
     on arbitrary measurable action spaces `A`.
   - `off_policy_bellman_unbiased` (`[sutton2018]`): unbiasedness of importance-weighted one-step
     Bellman backups for arbitrary measurable `(S, A)`.
   - `on_policy_zero_importance_variance_eq` (`[sutton2018]`): global second-moment minimality
     `1 = E_π[1²] ≤ E_μ[ρ²]`.
   - `coverage_ratio_second_moment_le` (`[sutton2018]`): bounded density-ratio variance bound
     `E_μ[(ρ f)²] ≤ C E_π[f²]` and `E_μ[ρ²] ≤ C`.
   - `coverage_exploring_starts_lower_bound` (`[sutton2018]`): measurable exploring-starts lower
     bound and exact `|A| / ε` coverage constant for `ε`-greedy behavior policies.
   - `coverage_necessary_for_unbiased_is` (`[precup2000]`): impossibility of zero-bias reweighting
     when support coverage fails.

2. **`OptimizationDynamics/Convergence/RL/ImportanceSampling.lean`** (`15.03`):
   - `ordinary_is_unbiased_and_variance_le` (`[precup2000]`): trajectory IS unbiasedness and
     exponential `C^H` second-moment bound.
   - `per_decision_is_unbiased_eq` (`[precup2000]`): exact Precup–Sutton–Singh (2000) per-decision
     importance sampling unbiasedness via conditional expectation.
   - `per_decision_is_variance_le_ordinary` (`[precup2000]`): exact `E[X²] ≤ E[(X W)²]` variance
     dominance over ordinary IS.
   - `weighted_is_bias_and_consistency_le` (`[precup2000]`): deterministic `[0, M]` range
     preservation and finite-sample self-normalized error bound.
   - `weighted_is_ae_tendsto` (`[precup2000]`): almost-sure consistency of weighted IS.

3. **`OptimizationDynamics/Convergence/RL/MonteCarloEval.lean`** (`15.04`):
   - `mc_policy_eval_unbiased_and_mse_le` (`[sutton2018]`): unbiasedness and `σ² / n` MSE bound
     for pairwise uncorrelated episodic returns.
   - `mc_policy_eval_hoeffding_le` (`[hoeffding1963]`): non-asymptotic two-sided Hoeffding
     concentration reusing `hoeffding_twoSided`.
   - `mc_policy_eval_discounted_sample_complexity` (`[sutton2018]`): explicit
     `((R_max / (1 - γ))² / (2 ε²)) log(2 / δ)` sample complexity.
   - `mc_incremental_update_eq_average` (`[sutton2018]`): exact pointwise equivalence of the
     incremental update with the sample mean.

4. **`OptimizationDynamics/Convergence/RL/TemporalDifference.lean`** (`15.05`):
   - `td0_expected_operator_contraction` (`[tsitsiklis1997]`): `(1 - γ)`-strong monotonicity of
     `θ ↦ (θ - γ P θ) - r` on arbitrary real inner product spaces `H`.
   - `td0_tabular_l2_d_contraction` (`[tsitsiklis1997]`): weighted `L²(d)` nonexpansiveness of any
     stationary finite Markov kernel.
   - `td0_robbins_monro_ae_convergence` (`[tsitsiklis1997]`): almost-sure convergence on arbitrary
     real inner product spaces `H` reusing `ae_tendsto_of_condExp_norm_sub_sq_le`.
   - `td0_const_step_l2_rate` (`[sutton2018]`): geometric `L²` convergence to an
     `η A / (2 κ - η B)` noise ball.
