# General Zero-Sum Stochastic Game Value Iteration, Minimax, and Exploitability (`17.20`, `17.22`, `17.25`)

This document summarizes the `Partial` → `Checked` upgrades for roadmap entries `17.20`, `17.22`,
and `17.25`, extending `ShapleyPolicies.lean`, `Approximate.lean`, and `History.lean` from finite
state/action sets to **arbitrary measurable state spaces `S`** (no topology assumed) and **arbitrary
compact metric Borel action spaces `A, B`**, plus the undiscounted (`γ = 1`) finite-horizon case.

Modules:
- `OptimizationDynamics/Game/Stochastic/ZeroSumGeneralApprox.lean` (`17.22`, `17.25`)
- `OptimizationDynamics/Convergence/Game/ShapleyPoliciesGeneral.lean` (`17.20`)

References: `[shapley1953]`, `[maitra1996]`.

## `17.20` — General Shapley Value Iteration

- `shapley_value_iteration_residual_convergence`: geometric decay of `G.shapleyResidual (T^[n] v₀)`
  at rate `(1 + γ) γ^n ‖v₀ - G.value‖` and convergence to `0`.
- `shapley_value_iteration_policy_gap_le`: uniform geometric full-history saddle-gap bound
  `2 (1 + γ) γ^n ‖v₀ - G.value‖ / (1 - γ)` for the Borel-measurable stationary Markov kernels
  extracted at iterate `n` against every full-history behavioral opponent and initial probability
  measure `μ₀` (plus `shapley_value_iteration_exploitability_le`).
- `shapley_value_iteration_payoff_convergence`: geometric convergence of the extracted stationary
  pair's actual expected discounted payoff to `∫ s, G.value s ∂μ₀`, without assuming policy
  convergence at tied continuation games (via `shapley_value_iteration_extracted_error_le`).

## `17.22` — Stochastic Game Minimax Theory

- `history_saddle_iff_value_bounds`: characterizes full-history behavioral saddle points by
  matching `∫ s, G.value s ∂μ₀` against all opposing full-history behavioral strategies, implying
  uniqueness of equilibrium payoffs.
- `stationary_minimax_equals_history_minimax`: restricting either player to Borel-measurable
  stationary Markov kernels preserves the exact minimax and maximin game value `∫ s, G.value s ∂μ₀`.
- `finite_horizon_undiscounted_minimax_exists`: exact **undiscounted (`γ = 1`)** finite-horizon
  total-cost minimax value existence `⨅ σ, ⨆ τ = ⨆ τ, ⨅ σ = ∫ s, G.finiteHorizonValue N s ∂μ₀`
  for every horizon `N : ℕ` and initial probability measure `μ₀`, attained by Borel-measurable
  nonstationary Markov kernels via `G.withHalfDiscount.shapleyOperator ((2 : ℝ) • w)`.

## `17.25` — Dynamic Exploitability and Residual Certificates

- `minimizingKernelAt` and `maximizingKernelAt`: measurable greedy Markov kernels extracted at any
  continuation function `v : BoundedMeasurable S` via measurable Berge selection and Portmanteau
  Giry-vs-Borel measurability.
- `shapley_residual_le_value_error` and `value_error_le_shapley_residual`: two-sided equivalence
  between the Bellman residual and `‖v - G.value‖`.
- `minExploitability`, `maxExploitability`, `dynamicExploitability`: general dynamic exploitability
  functionals over full-history behavioral strategies, proved nonnegative with:
  - `dynamic_exploitability_eq_zero_iff`: zero dynamic exploitability iff full-history Nash saddle.
  - `dynamic_exploitability_le_residual`: `≤ 2 * shapleyResidual v / (1 - γ)`.
  - `history_saddle_gap_le_residual`: uniform full-history opponent saddle-gap bound.

## Regression Tests

Test module: `OptimizationDynamicsTest/Game/ZeroSumGeneralExtraChecked.lean`.
Instantiates a continuous-state (`ℝ`), compact-metric continuous-action (`Icc (-1 : ℝ) 1`)
game for `17.20`, `17.22` (including undiscounted finite-horizon minimax), and `17.25`, and prints
axioms for all nine `@[main_result]` declarations.
