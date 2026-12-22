# Parameter-Free Online Learning, Sleeping Experts, and UCB (`12.07`–`12.09`)

This document summarizes the Lean 4 formalization upgrading roadmap entries **`12.07`**, **`12.08`**, and **`12.09`** from `Unassessed` to `Checked`.

## Modules

| Roadmap ID | Module | Scope |
| --- | --- | --- |
| `12.07` | `OptimizationDynamics/Convergence/OnlineLearning/ParameterFree.lean` | Closed-form Gaussian/KT coin betting on `ℝ` (`coin_betting_wealth_ge`, `coin_betting_1d_regret_le`) and Orabona–Pál 1D-to-Hilbert-space reduction via unit-ball projected OGD in arbitrary complete real Hilbert spaces (`parameter_free_hilbert_regret_le`). |
| `12.08` | `OptimizationDynamics/Convergence/OnlineLearning/SleepingExperts.lean` | Freund–Schapire–Singer–Warmuth sleeping-experts multiplicative weights over arbitrary (finite or countable) index types with summable strictly positive priors `π` (`∑' i, π i = 1`), exact `η T_i / 8` Hoeffding bound, optimized `√(T_i log(1 / π i) / 2)` rate, uniform finite specialization `√(T_i log |ι| / 2)`, and multiplicative loss bound. |
| `12.09` | `OptimizationDynamics/Convergence/OnlineLearning/UCB.lean` | Finite-time probability-space pseudo-regret bounds for `UCB` on arbitrary finite arm sets with sub-Gaussian tails (`ucb_suboptimal_pull_expectation_le`, `ucb_pseudo_regret_gap_dependent_le`, `ucb_pseudo_regret_gap_independent_le`) and exact `UCB1` specialization for `[0, 1]`-bounded independent rewards (`hasArmSubgaussianTails_of_iIndep_Icc`, `ucb1_bounded_pseudo_regret_le`). |
| Tests | `OptimizationDynamicsTest/OnlineLearning/ParamFreeSleepingUCBChecked.lean` | Concrete non-vacuous witnesses (parameter-free learner on `ℂ`, countable geometric-prior sleeping experts on `ℕ`, two-arm deterministic `UCB1` bandit on a probability space) and `#print axioms` verification for all 11 `@[main_result]` theorems. |

## Main Results (`11` `@[main_result]` Theorems)

### `12.07` — Parameter-Free Online Learning
- `OptimizationDynamics.OnlineLearning.coin_betting_wealth_ge`
- `OptimizationDynamics.OnlineLearning.coin_betting_1d_regret_le`
- `OptimizationDynamics.OnlineLearning.parameter_free_hilbert_regret_le`

### `12.08` — Sleeping Experts
- `OptimizationDynamics.OnlineLearning.sleeping_experts_prior_regret_le`
- `OptimizationDynamics.OnlineLearning.sleeping_experts_prior_sqrt_regret_le`
- `OptimizationDynamics.OnlineLearning.sleeping_experts_uniform_sqrt_regret_le`
- `OptimizationDynamics.OnlineLearning.sleeping_experts_multiplicative_loss_le`

### `12.09` — UCB Algorithms
- `OptimizationDynamics.OnlineLearning.ucb_suboptimal_pull_expectation_le`
- `OptimizationDynamics.OnlineLearning.ucb_pseudo_regret_gap_dependent_le`
- `OptimizationDynamics.OnlineLearning.ucb_pseudo_regret_gap_independent_le`
- `OptimizationDynamics.OnlineLearning.ucb1_bounded_pseudo_regret_le`

## References

- Existing entries: `[cesabianchi2006]`, `[freund1997]`, `[hoeffding1963]`.
- Added canonical entries in `docs/references.bib`: `[auer2002ucb]`, `[orabona2016]`.
