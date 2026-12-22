/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Integral.Layercake
import OptimizationDynamics.Game.SupermodularInfinite
import OptimizationDynamics.Game.StrategicSubstitutesAndStatics
import OptimizationDynamics.Game.WeightedCongestion

/-!
# Verification and Axiom Checks for `10.17`, `10.18`, and `10.19`

Concrete instantiations and `#print axioms` checks for all 17 `@[main_result]` declarations in
`SupermodularInfinite`, `StrategicSubstitutesAndStatics`, and `WeightedCongestion`.
-/

namespace OptimizationDynamicsTest.SupermodularCongestionChecked

open OptimizationDynamics.Game Set MeasureTheory

/-! ## Concrete instantiations -/

/-- Three-player aggregative strategic-substitutes game on `[0, 1]^3` with
`r_i(A) = 1 / (1 + A)`. -/
example : ∃! AStar : ℝ, AStar ∈ Icc (∑ _ : Fin 3, (0 : ℝ)) (∑ _ : Fin 3, (1 : ℝ)) ∧
    ∑ _ : Fin 3, (1 / (1 + max AStar 0)) = AStar :=
  multiplayer_aggregative_substitutes_exists_unique
    (fun _ ↦ zero_le_one)
    (fun _ ↦ continuous_const.div (continuous_const.add (continuous_id.max continuous_const))
      (fun A ↦ by linarith [le_max_right A (0 : ℝ)]))
    (fun _ a b h ↦ by
      have h1 : (0 : ℝ) < 1 + max a 0 := by linarith [le_max_right a (0 : ℝ)]
      exact one_div_le_one_div_of_le h1 (by linarith [max_le_max_right (0 : ℝ) h]))
    (fun _ A ↦ ⟨by
        have hpos : (0 : ℝ) < 1 + max A 0 := by linarith [le_max_right A (0 : ℝ)]
        exact div_nonneg zero_le_one hpos.le,
      by
        have hge : (1 : ℝ) ≤ 1 + max A 0 := by linarith [le_max_right A (0 : ℝ)]
        exact (div_le_one (by linarith)).mpr hge⟩)

/-- Concrete FOSD check on `Measure.dirac 0` vs. `Measure.dirac 1` for `g x = max x 0`. -/
example : ∫⁻ s, ENNReal.ofReal (max s 0) ∂(Measure.dirac (0 : ℝ)) ≤
    ∫⁻ s, ENNReal.ofReal (max s 0) ∂(Measure.dirac (1 : ℝ)) :=
  increasing_differences_integral_fosd
    (continuous_id.max continuous_const).measurable
    (fun s ↦ le_max_right s 0)
    (fun _ _ h ↦ max_le_max_right 0 h)
    (fun t ↦ by
      simp only [Measure.dirac_apply' _ isOpen_Ioi.measurableSet, Set.indicator_apply, mem_Ioi]
      split_ifs with h1 h2
      · exact le_rfl
      · linarith
      · exact bot_le
      · exact le_rfl)

/-- Concrete 2-player 2-resource weighted affine congestion game has a pure Nash equilibrium. -/
example :
    let W : WeightedCongestionGame (Fin 2) (Fin 2) := {
      resources := Finset.univ
      strategies := fun _ ↦ {({0} : Finset (Fin 2)), {1}}
      subset_resources := fun _ _ _ ↦ Finset.subset_univ _
      strategies_nonempty := fun _ ↦ by simp
      weight := fun i ↦ if i = 0 then 1 else 2
      weight_pos := fun i ↦ by fin_cases i <;> norm_num
      cost := fun _ ℓ ↦ ℓ + 1 }
    ∃ x, W.toGame.IsNashEquilibrium x :=
  (WeightedCongestionGame.affine_weighted_exists_pure_nash _ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ℓ ↦ by ring)).1

/-- Concrete 3-player two-resource player-specific game has a pure Nash equilibrium. -/
example :
    let G : TwoResourcePlayerSpecificGame (Fin 3) := {
      cost := fun i b k ↦ (i.1 + 1 : ℝ) * (if b then k else 2 * k)
      cost_mono := fun i b _ _ h ↦ by
        have hpos : (0 : ℝ) ≤ (i.1 + 1 : ℝ) := by positivity
        split_ifs
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hpos
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left 2 h) hpos }
    ∃ x, G.toGame.IsNashEquilibrium x :=
  TwoResourcePlayerSpecificGame.two_resource_player_specific_exists_pure_nash _

/-- Concrete 2-player 3-resource weighted congestion game without any ordinal potential. -/
example : ∃ (W : WeightedCongestionGame (Fin 2) (Fin 3)),
    (∀ r, Monotone (W.cost r)) ∧
    (∀ r ℓ, 0 ≤ ℓ → 0 ≤ W.cost r ℓ) ∧
    ¬ ∃ Φ, W.toGame.IsOrdinalPotential Φ :=
  exists_weighted_congestion_no_ordinal_potential

/-! ## Axiom checks for all 17 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.Game.br_iter_brackets_nash
#print axioms OptimizationDynamics.Game.br_iter_tendsto_extremal_nash
#print axioms OptimizationDynamics.Game.supermodular_rationalizable_bracketed
#print axioms OptimizationDynamics.Game.exists_least_greatest_nash_order_interval
#print axioms OptimizationDynamics.Game.interval_comparative_statics_least_greatest

#print axioms OptimizationDynamics.Game.multiplayer_aggregative_substitutes_exists_unique
#print axioms OptimizationDynamics.Game.multiplayer_aggregative_substitutes_comparative_statics
#print axioms OptimizationDynamics.Game.increasing_differences_finset_fosd
#print axioms OptimizationDynamics.Game.increasing_differences_integral_fosd
#print axioms OptimizationDynamics.Game.ordered_normed_increasing_differences_of_fderiv

#print axioms OptimizationDynamics.Game.WeightedCongestionGame.is_weighted_potential_affine
#print axioms OptimizationDynamics.Game.WeightedCongestionGame.affine_weighted_exists_pure_nash
#print axioms OptimizationDynamics.Game.WeightedCongestionGame.exp_weighted_exists_pure_nash
#print axioms OptimizationDynamics.Game.exists_weighted_congestion_no_ordinal_potential
open TwoResourcePlayerSpecificGame in
#print axioms two_resource_player_specific_fip
open TwoResourcePlayerSpecificGame in
#print axioms two_resource_player_specific_exists_pure_nash
#print axioms OptimizationDynamics.Game.MultiClassWardrop.multi_class_beckmann_eq_wardrop

end OptimizationDynamicsTest.SupermodularCongestionChecked
