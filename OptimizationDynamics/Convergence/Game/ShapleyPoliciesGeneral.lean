/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneralApprox
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# General measurable-state Shapley value iteration (`17.20`)

Extends `OptimizationDynamics.Convergence.Game.ShapleyPolicies` from finite state and action sets
to **arbitrary measurable state spaces `S`** and **compact metric Borel action spaces `A, B`**:

* `shapley_value_iteration_residual_convergence`: geometric decay of the Shapley Bellman residual
  `G.shapleyResidual (T^[n] v₀) ≤ (1 + γ) γ^n ‖v₀ - G.value‖` and convergence to `0`.
* `shapley_value_iteration_policy_gap_le`: uniform geometric full-history saddle-gap and dynamic
  exploitability bounds for the measurable stationary Markov kernels extracted from iterate `n`
  against every full-history randomized behavioral opponent and every initial probability measure.
* `shapley_value_iteration_payoff_convergence`: geometric convergence of the extracted stationary
  pair's actual expected discounted payoff to `∫ s, G.value s ∂μ₀`, without assuming policy
  convergence at tied continuation games.
-/

public section

open Filter Function MeasureTheory Topology
open scoped NNReal

namespace OptimizationDynamics.GeneralZeroSumGame

variable {S A B : Type*} [MeasurableSpace S]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
  (G : GeneralZeroSumGame S A B)

/-- **Geometric decay of the Shapley Bellman residual (`17.20`, [shapley1953], [maitra1996]).**
Along Shapley value iteration on `BoundedMeasurable S`, the Bellman residual decays at rate
`(1 + γ) γ^n ‖v₀ - G.value‖` and converges to `0`. This differs from [shapley1953] by working on
arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result,
  cite maitra1996 "Chapter 4, value iteration residual convergence" (relation := adapted),
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "(1 + discount) * discount^n * initial value error")]
theorem shapley_value_iteration_residual_convergence (v₀ : BoundedMeasurable S) :
    (∀ n : ℕ, G.shapleyResidual (G.shapleyOperator^[n] v₀) ≤
      (1 + G.jointModel.discount) * (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖) ∧
    Tendsto (fun n : ℕ ↦ G.shapleyResidual (G.shapleyOperator^[n] v₀)) atTop (𝓝 0) := by
  have herr := (G.shapley_value_iteration_tendsto v₀).1
  have hbd : ∀ n : ℕ, G.shapleyResidual (G.shapleyOperator^[n] v₀) ≤
      (1 + G.jointModel.discount) * (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖ := fun n ↦ by
    have h1 := G.shapley_residual_le_value_error (G.shapleyOperator^[n] v₀)
    have h2 := mul_le_mul_of_nonneg_left (herr n) (by positivity :
      0 ≤ (1 : ℝ) + G.jointModel.discount)
    linarith [h1.trans h2]
  refine ⟨hbd, squeeze_zero (fun n ↦ G.shapleyResidual_nonneg _) hbd ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one G.jointModel.discount_nonneg
    G.jointModel.discount_lt_one_real).const_mul
      ((1 + (G.jointModel.discount : ℝ)) * ‖v₀ - G.value‖)
  rw [mul_zero] at ht
  exact ht.congr fun n ↦ by ring

/-- **Geometric saddle-gap and exploitability bounds for extracted value-iteration strategies
(`17.20`, [shapley1953], [maitra1996]).** At every iteration `n`, the measurable stationary Markov
kernels extracted from `G.shapleyOperator^[n] v₀` achieve a uniform geometric saddle-gap bound
against every full-history behavioral opponent and every initial probability measure `μ₀`. This
differs from [shapley1953] by working on arbitrary measurable state spaces and compact metric Borel
action spaces. -/
@[main_result,
  cite maitra1996 "Chapter 4, extracted strategy bounds from value iteration" (relation := adapted),
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "2(1+discount) discount^n initial error / (1-discount)")]
theorem shapley_value_iteration_policy_gap_le (v₀ : BoundedMeasurable S) (n : ℕ)
    (σ : HistoryStrategy S A B A) (τ : HistoryStrategy S A B B)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.historyValue
      (stationaryHistoryStrategy (G.minimizingKernelAt (G.shapleyOperator^[n] v₀))) τ μ₀ -
    G.historyValue σ
      (stationaryHistoryStrategy (G.maximizingKernelAt (G.shapleyOperator^[n] v₀))) μ₀ ≤
      2 * (1 + G.jointModel.discount) * (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖ /
        (1 - G.jointModel.discount) := by
  have hγ : 0 ≤ 1 - (G.jointModel.discount : ℝ) :=
    sub_nonneg.mpr G.jointModel.discount_lt_one_real.le
  have hres := (G.shapley_value_iteration_residual_convergence v₀).1 n
  refine (G.history_saddle_gap_le_residual (G.shapleyOperator^[n] v₀) σ τ μ₀).trans ?_
  refine div_le_div_of_nonneg_right ?_ hγ
  linarith [mul_le_mul_of_nonneg_left hres (by norm_num : (0 : ℝ) ≤ 2)]

/-- Uniform geometric dynamic exploitability bound for the stationary pair extracted from iterate
`n` of Shapley value iteration. -/
@[folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "2(1+discount) discount^n initial error / (1-discount)")]
theorem shapley_value_iteration_exploitability_le (v₀ : BoundedMeasurable S) (n : ℕ)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.dynamicExploitability
      (stationaryHistoryStrategy (G.minimizingKernelAt (G.shapleyOperator^[n] v₀)))
      (stationaryHistoryStrategy (G.maximizingKernelAt (G.shapleyOperator^[n] v₀))) μ₀ ≤
      2 * (1 + G.jointModel.discount) * (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖ /
        (1 - G.jointModel.discount) := by
  have hγ : 0 ≤ 1 - (G.jointModel.discount : ℝ) :=
    sub_nonneg.mpr G.jointModel.discount_lt_one_real.le
  have hres := (G.shapley_value_iteration_residual_convergence v₀).1 n
  refine (G.dynamic_exploitability_le_residual (G.shapleyOperator^[n] v₀) μ₀).trans ?_
  refine div_le_div_of_nonneg_right ?_ hγ
  linarith [mul_le_mul_of_nonneg_left hres (by norm_num : (0 : ℝ) ≤ 2)]

/-- Uniform geometric error bound on the actual expected discounted payoff of the stationary pair
extracted from iterate `n`. -/
@[folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "2 discount^n initial error / (1-discount)")]
theorem shapley_value_iteration_extracted_error_le (v₀ : BoundedMeasurable S) (n : ℕ)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    |G.historyValue
      (stationaryHistoryStrategy (G.minimizingKernelAt (G.shapleyOperator^[n] v₀)))
      (stationaryHistoryStrategy (G.maximizingKernelAt (G.shapleyOperator^[n] v₀))) μ₀ -
      ∫ s, G.value s ∂μ₀| ≤
      2 * (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖ / (1 - G.jointModel.discount) := by
  let w := G.shapleyOperator^[n] v₀
  let e := (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖
  have hγ : 0 < 1 - (G.jointModel.discount : ℝ) := sub_pos.mpr G.jointModel.discount_lt_one_real
  have he : ‖w - G.value‖ ≤ e := (G.shapley_value_iteration_tendsto v₀).1 n
  have hres : G.shapleyResidual w ≤ (1 + G.jointModel.discount) * e :=
    (G.shapley_residual_le_value_error w).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hint : |∫ s, w s ∂μ₀ - ∫ s, G.value s ∂μ₀| ≤ ‖w - G.value‖ := by
    have hsub : ∫ s, w s ∂μ₀ - ∫ s, G.value s ∂μ₀ = ∫ s, (w - G.value) s ∂μ₀ :=
      (integral_sub (w.integrable μ₀) (G.value.integrable μ₀)).symm
    rw [hsub]; exact (w - G.value).abs_integral_le_norm μ₀
  calc |G.historyValue
        (stationaryHistoryStrategy (G.minimizingKernelAt w))
        (stationaryHistoryStrategy (G.maximizingKernelAt w)) μ₀ - ∫ s, G.value s ∂μ₀|
      ≤ |G.historyValue
          (stationaryHistoryStrategy (G.minimizingKernelAt w))
          (stationaryHistoryStrategy (G.maximizingKernelAt w)) μ₀ - ∫ s, w s ∂μ₀| +
        |∫ s, w s ∂μ₀ - ∫ s, G.value s ∂μ₀| := abs_sub_le _ _ _
    _ ≤ G.shapleyResidual w / (1 - G.jointModel.discount) + ‖w - G.value‖ :=
        add_le_add (G.abs_history_value_extracted_sub_integral_le_residual w μ₀) hint
    _ ≤ ((1 + G.jointModel.discount) * e) / (1 - G.jointModel.discount) + e :=
        add_le_add (div_le_div_of_nonneg_right hres hγ.le) he
    _ = 2 * e / (1 - G.jointModel.discount) := by field_simp [hγ.ne']; ring
    _ = 2 * (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖ / (1 - G.jointModel.discount) := by
        dsimp only [e]; ring

/-- **Geometric convergence of extracted value-iteration payoffs (`17.20`, [shapley1953],
[maitra1996]).** The actual discounted payoff of the measurable stationary Markov pair extracted
from iterate `n` converges geometrically to `∫ s, G.value s ∂μ₀` for every initial probability
measure `μ₀`, without assuming policy convergence at ties. This differs from [shapley1953] by
working on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result,
  cite maitra1996 "Chapter 4, extracted value-iteration payoff convergence" (relation := adapted),
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "geometric extracted-policy payoff convergence")]
theorem shapley_value_iteration_payoff_convergence (v₀ : BoundedMeasurable S)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ G.historyValue
      (stationaryHistoryStrategy (G.minimizingKernelAt (G.shapleyOperator^[n] v₀)))
      (stationaryHistoryStrategy (G.maximizingKernelAt (G.shapleyOperator^[n] v₀))) μ₀)
      atTop (𝓝 (∫ s, G.value s ∂μ₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦
    (2 * ‖v₀ - G.value‖ / (1 - G.jointModel.discount)) * (G.jointModel.discount : ℝ) ^ n)
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rw [Real.dist_eq]
    exact (G.shapley_value_iteration_extracted_error_le v₀ n μ₀).trans_eq (by ring)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one G.jointModel.discount_nonneg
        G.jointModel.discount_lt_one_real).const_mul
          (2 * ‖v₀ - G.value‖ / (1 - G.jointModel.discount))

end OptimizationDynamics.GeneralZeroSumGame
