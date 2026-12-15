/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.Approximate
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Strategies extracted from Shapley iteration

The continuation iterates converge to the constructed game value. At every iteration, solving
the continuation matrix games constructs stationary strategies with a geometric saddle-gap
bound against all full-history behavioral opponents. The extracted pair's actual discounted
payoff also converges to the game value, even if the selected mixed actions change at ties.
-/

public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteZeroSumGame

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (G : FiniteZeroSumGame S A B)

/-- Shapley continuation errors contract geometrically from any initial vector. -/
@[folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "discount^n times initial value error")]
theorem shapley_value_error_le (v : S → ℝ) (n : ℕ) :
    ‖G.shapleyOperator^[n] v - G.value‖ ≤
      (G.jointModel.discount : ℝ) ^ n * ‖v - G.value‖ := by
  have hfix : G.shapleyOperator^[n] G.value = G.value :=
    (show IsFixedPt G.shapleyOperator G.value from G.value_fixed).iterate n
  simpa only [hfix, dist_eq_norm, NNReal.coe_pow] using
    (G.shapleyOperator_contracting.2.iterate n).dist_le_mul v G.value

/-- Strategies extracted from the `n`th Shapley iterate have a uniform geometric saddle-gap
guarantee against arbitrary full-history behavioral opponents and initial distributions. -/
@[main_result, folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "2(1+discount) discount^n initial error / (1-discount)")]
theorem shapley_policy_gap_le (v : S → ℝ) (n : ℕ) (p : HistoryStrategy S A B A)
    (q : HistoryStrategy S A B B) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    G.historyValue (stationaryHistoryStrategy
        (G.minimizingPolicyAt (G.shapleyOperator^[n] v))) q μ -
      G.historyValue p (stationaryHistoryStrategy
        (G.maximizingPolicyAt (G.shapleyOperator^[n] v))) μ ≤
      2 * (1 + G.jointModel.discount) * (G.jointModel.discount : ℝ) ^ n * ‖v - G.value‖ /
        (1 - G.jointModel.discount) := by
  have hγ : 0 ≤ 1 - (G.jointModel.discount : ℝ) :=
    sub_nonneg.mpr G.jointModel.discount_lt_one.le
  have hres := (G.shapleyResidual_le_value_error (G.shapleyOperator^[n] v)).trans
    (mul_le_mul_of_nonneg_left (G.shapley_value_error_le v n) (by positivity))
  apply (G.history_saddle_gap_le_residual (G.shapleyOperator^[n] v) p q hμ).trans
  apply div_le_div_of_nonneg_right _ hγ
  calc
    2 * G.shapleyResidual (G.shapleyOperator^[n] v) ≤
        2 * ((1 + G.jointModel.discount) *
          ((G.jointModel.discount : ℝ) ^ n * ‖v - G.value‖)) :=
      mul_le_mul_of_nonneg_left hres (by norm_num)
    _ = _ := by ring

/-- The extracted stationary pair's actual expected discounted payoff has a geometric
error bound around the true game value. -/
@[folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "2 discount^n initial error / (1-discount)")]
theorem shapley_extracted_value_error_le (v : S → ℝ) (n : ℕ) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    |G.historyValue (stationaryHistoryStrategy
        (G.minimizingPolicyAt (G.shapleyOperator^[n] v)))
        (stationaryHistoryStrategy (G.maximizingPolicyAt (G.shapleyOperator^[n] v))) μ -
      FiniteProbability.expectation μ G.value| ≤
        2 * (G.jointModel.discount : ℝ) ^ n * ‖v - G.value‖ / (1 - G.jointModel.discount) := by
  let w := G.shapleyOperator^[n] v
  let e := (G.jointModel.discount : ℝ) ^ n * ‖v - G.value‖
  have hγ : 0 < 1 - (G.jointModel.discount : ℝ) := sub_pos.mpr G.jointModel.discount_lt_one
  have he : ‖w - G.value‖ ≤ e := G.shapley_value_error_le v n
  have hres : G.shapleyResidual w ≤ (1 + G.jointModel.discount) * e :=
    (G.shapleyResidual_le_value_error w).trans
      (mul_le_mul_of_nonneg_left he (by positivity))
  calc
    _ ≤ |G.historyValue (stationaryHistoryStrategy (G.minimizingPolicyAt w))
          (stationaryHistoryStrategy (G.maximizingPolicyAt w)) μ -
        FiniteProbability.expectation μ w| +
        |FiniteProbability.expectation μ w - FiniteProbability.expectation μ G.value| :=
      abs_sub_le _ _ _
    _ ≤ G.shapleyResidual w / (1 - G.jointModel.discount) + ‖w - G.value‖ :=
      add_le_add (G.abs_historyValue_extracted_sub_expectation_le_residual w hμ)
        (FiniteProbability.abs_expectation_sub_le_norm hμ w G.value)
    _ ≤ ((1 + G.jointModel.discount) * e) / (1 - G.jointModel.discount) + e :=
      add_le_add (div_le_div_of_nonneg_right hres hγ.le) he
    _ = _ := by
      dsimp [e]
      field_simp [hγ.ne']
      ring

/-- The actual discounted payoff of the extracted strategies converges to the game value.
Convergence of the selected mixed actions at tied continuation games is not assumed. -/
@[main_result, folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "geometric extracted-policy payoff convergence")]
theorem shapley_extracted_value_convergence (v : S → ℝ) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    Tendsto (fun n ↦ G.historyValue (stationaryHistoryStrategy
        (G.minimizingPolicyAt (G.shapleyOperator^[n] v)))
        (stationaryHistoryStrategy (G.maximizingPolicyAt (G.shapleyOperator^[n] v))) μ)
      atTop (𝓝 (FiniteProbability.expectation μ G.value)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (g := fun n : ℕ ↦
    (2 * ‖v - G.value‖ / (1 - G.jointModel.discount)) * (G.jointModel.discount : ℝ) ^ n)
    (fun _ ↦ dist_nonneg)
  · intro n
    rw [Real.dist_eq]
    exact (G.shapley_extracted_value_error_le v n hμ).trans_eq (by ring)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one G.jointModel.discount.coe_nonneg
        (show (G.jointModel.discount : ℝ) < 1 from G.jointModel.discount_lt_one)).const_mul
          (2 * ‖v - G.value‖ / (1 - G.jointModel.discount))

end OptimizationDynamics.FiniteZeroSumGame
