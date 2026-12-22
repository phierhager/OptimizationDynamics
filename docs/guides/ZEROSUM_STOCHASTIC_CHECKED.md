# General Zero-Sum Stochastic Games (`17.17`–`17.19`)

This document summarizes the `Partial` → `Checked` upgrades for roadmap entries `17.17`, `17.18`,
and `17.19`, extending `OptimizationDynamics.Game.Stochastic.ZeroSum` and `History` from finite
state/action sets to **arbitrary measurable state spaces `S`** (no topology assumed) and **arbitrary
compact metric Borel action spaces `A, B`**.

Modules: `OptimizationDynamics/Game/Stochastic/ZeroSumGeneral.lean`,
`OptimizationDynamics/Game/Stochastic/ZeroSumGeneralValue.lean`
References: `[shapley1953]`, `[maitra1996]`.

## `17.17` — General Shapley Minimax Operator

- `GeneralZeroSumGame S A B`: joint-action `GeneralMDP S (A × B)` with fixed compact metric Borel
  nonempty action spaces `A, B`, bounded jointly measurable Carathéodory stage cost
  (`∀ s, Continuous (cost s)`), and setwise-continuous transition kernel.
- `mixedPayoff`: bilinear expected one-stage payoff over `ProbabilityMeasure A × ProbabilityMeasure B`
  with Fubini symmetry (`mixedPayoff_eq_swap`), monotonicity, Lipschitz bound, and weak-topology
  continuity.
- `one_stage_sion_minimax` and `exists_one_stage_saddle`: one-stage minimax equality and attained
  mixed saddle point at every state `s`, proved via `Minimax.sion_minimax` on weak-* compact convex
  embeddings in `WeakDual` together with compactness of `ProbabilityMeasure A × ProbabilityMeasure B`
  and Berge continuity.
- `shapleyOperator` and `shapleyOperator_eq_sup_inf`: reduces inner suprema/infima to pure actions
  for Carathéodory–Berge continuity and measurability (`ParametricOptimization.measurable_maximumValue`
  and `measurable_minimumValue`) on the compact metrizable Polish space `ProbabilityMeasure A`.

## `17.18` — Shapley Contraction Theorem and Measurable Saddle Kernels

- `shapleyOperator_contracting`: strict `G.jointModel.discount`-contraction in the supremum norm on
  the Banach space `BoundedMeasurable S`, yielding unique fixed point `G.value`.
- `shapley_value_iteration_tendsto`: uniform geometric convergence
  `‖G.shapleyOperator^[n] v₀ - G.value‖ ≤ γ^n ‖v₀ - G.value‖`.
- `exists_measurable_stationary_bellman_saddle`: Borel-measurable stationary Markov kernels
  `κA : Kernel S A`, `κB : Kernel S B` satisfying the pointwise Bellman saddle inequalities at every
  state `s`, built via `ParametricOptimization.exists_measurable_minimizer` /
  `exists_measurable_maximizer` and Portmanteau Giry-vs-Borel measurability.

## `17.19` — Zero-Sum Stochastic Game Value Existence

- `HistoryStrategy S A B C`, `stationaryHistoryStrategy`, `jointHistoryPolicy`, `historyValue`:
  full-history randomized behavioral strategies coupled via `Kernel.prod` into the Ionescu–Tulcea
  trajectory law of `GeneralMDP`.
- `exists_measurable_stationary_saddle_against_history`: for every initial probability measure
  `μ₀ : Measure S`, the constructed stationary Markov kernels attain `∫ G.value dμ₀` and guarantee
  opposite bounds against every full-history randomized behavioral opponent.
- `zeroSum_stochastic_game_value_exists`: exact minimax value equality
  `⨅ σ, ⨆ τ, G.historyValue σ τ μ₀ = ∫ s, G.value s ∂μ₀` and
  `⨆ τ, ⨅ σ, G.historyValue σ τ μ₀ = ∫ s, G.value s ∂μ₀` for every initial probability measure `μ₀`.

## Regression Tests

Test module: `OptimizationDynamicsTest/Game/ZeroSumGeneralChecked.lean`.
Instantiates an infinite continuous-state (`ℝ`), compact-metric continuous-action
(`Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1`) zero-sum stochastic game with exact value `v* ≡ 0`, and checks
`#print axioms` on all seven `@[main_result]` theorems.
