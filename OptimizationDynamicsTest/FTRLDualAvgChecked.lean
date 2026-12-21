/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.FTRLExtensions
import OptimizationDynamics.Convergence.Game.SmoothGameRVU
import OptimizationDynamics.Convergence.Game.StochasticDistributedDA

/-!
# Verification tests for `11.10`, `11.11`, and `11.12`

Concrete instantiations and `#print axioms` checks for all `@[main_result]` theorems in:
- `OptimizationDynamics.Convergence.Game.FTRLExtensions` (`11.10`)
- `OptimizationDynamics.Convergence.Game.SmoothGameRVU` (`11.11`)
- `OptimizationDynamics.Convergence.Game.StochasticDistributedDA` (`11.12`)
-/

open Finset MeasureTheory Set
open OptimizationDynamics OptimizationDynamics.Game
open scoped InnerProductSpace

section ConcreteChecks

/-- Concrete check of `unbounded_ftrl_strong_convex_regret_le` on `ℝ` with `g t = 1`, `u = 1`. -/
example :
    ∑ t ∈ range 2, ⟪(1 : ℝ), (-(1 : ℝ)⁻¹ • ∑ _k ∈ range t, (1 : ℝ)) - 1⟫_ℝ ≤
      ((1 : ℝ) / 2) * ‖(1 : ℝ)‖ ^ 2 + (1 / (2 * 1)) * ∑ _t ∈ range 2, ‖(1 : ℝ)‖ ^ 2 :=
  unbounded_ftrl_strong_convex_regret_le one_pos (fun _ ↦ (1 : ℝ)) (1 : ℝ) 2

/-- Concrete check of `adaGradNorm_proximal_ftrl_regret_le` on `ℝ` with zero gradients. -/
example :
    ∑ _t ∈ range 2, ⟪(0 : ℝ), (0 : ℝ) - 0⟫_ℝ ≤
      ((0 : ℝ) ^ 2 / (2 * 1) + 1) * Real.sqrt ((1 : ℝ) ^ 2 + ∑ _k ∈ range 2, ‖(0 : ℝ)‖ ^ 2) :=
  adaGradNorm_proximal_ftrl_regret_le (K := univ) (proj := id) (x := fun _ ↦ 0)
    (g := fun _ ↦ 0) (η := 1) (δ := 1) (D := 0) (u := 0) (T := 2)
    isMetricProjection_univ (mem_univ 0) one_pos one_pos
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Concrete check of `dynamic_regret_proximal_ftrl_le` on `ℝ` with zero gradients. -/
example :
    ∑ _t ∈ range 2, ⟪(0 : ℝ), (0 : ℝ) - 0⟫_ℝ ≤
      (‖(0 : ℝ) - 0‖ ^ 2 + 2 * 0 * ∑ _t ∈ range 2, ‖(0 : ℝ) - 0‖) / (2 * 1) +
        (1 / 2) * ∑ _t ∈ range 2, ‖(0 : ℝ)‖ ^ 2 :=
  dynamic_regret_proximal_ftrl_le (K := univ) (proj := id) (x := fun _ ↦ 0)
    (g := fun _ ↦ 0) (u := fun _ ↦ 0) (η := 1) (D := 0) (T := 2)
    isMetricProjection_univ (fun _ _ ↦ mem_univ 0) one_pos
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Concrete check of `distributedDualAveraging_regret_le` on a 1-node network with `W = 1`. -/
example :
    ∑ t ∈ range 2, ((Fintype.card (Fin 1) : ℝ)⁻¹) *
        ∑ i : Fin 1,
          ⟪(0 : ℝ), distributedDualAveragingX (1 : Matrix (Fin 1) (Fin 1) ℝ) id
            (fun _ ↦ 1) (fun _ _ ↦ (0 : ℝ)) t i - 0⟫_ℝ ≤
      ‖(0 : ℝ)‖ ^ 2 / (2 * 1) + ((0 : ℝ) ^ 2 / 2 + 0 ^ 2 / (1 - 0)) * ∑ _t ∈ range 2, (1 : ℝ) :=
  distributedDualAveraging_regret_le (W := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (K := univ) (proj := id) (η := fun _ ↦ 1) (g := fun _ _ ↦ (0 : ℝ))
    (ρ := 0) (L := 0) (u := 0) (T := 2)
    isMetricProjection_univ (mem_univ 0)
      (fun j ↦ by simp [Matrix.one_apply, Subsingleton.elim j 0]) le_rfl one_pos le_rfl
    (fun v ↦ by simp) (fun _ ↦ one_pos) (fun _ ↦ le_rfl) (fun _ _ ↦ by simp)

/-- Concrete check of `stochasticDualAveraging_expected_regret_le` on `Measure.dirac ()`. -/
example :
    let M := euclidMirrorMap (K := (univ : Set ℝ)) (proj := id) isMetricProjection_univ
    ∑ t ∈ range 1, ∫ _ω : Unit,
      (0 : StrongDual ℝ ℝ) (anytimeDualAveraging M (fun _ ↦ 1) (fun _ ↦ 0) t - 0)
        ∂Measure.dirac () ≤
      M.fenchelCoupling 0 0 / 1 + ((0 : ℝ) ^ 2 / (4 * (1 / 2))) * ∑ _t ∈ range 1, (1 : ℝ) :=
  stochasticDualAveraging_expected_regret_le (P := Measure.dirac ())
    (isQuadraticFenchelCoupling_euclidMirrorMap isMetricProjection_univ)
    (by norm_num) (fun _ ↦ one_pos) (fun _ ↦ le_rfl) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 (mem_univ 0)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ integrable_zero _ _ _)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _)

/-- Concrete check of `optimisticFTRL_multiplayer_rvu_welfare_le` for 2 players on `ℝ`. -/
example (M : Fin 2 → MirrorMapOn ℝ univ)
    (hM : ∀ i, IsQuadraticFenchelCoupling (M i) (1 / 2)) :
    let g : ℕ → Fin 2 → StrongDual ℝ ℝ := fun _ _ ↦ 0
    let m : ℕ → Fin 2 → StrongDual ℝ ℝ := fun k i ↦ match k with | 0 => 0 | k' + 1 => g k' i
    let x : ℕ → Fin 2 → ℝ :=
      fun t i ↦ optimisticFTRL (M i) 0 (fun k ↦ (1 / 4 : ℝ) • g k i)
        (fun k ↦ (1 / 4 : ℝ) • m k i) t
    ∑ i : Fin 2, ∑ t ∈ range 2, g t i (x t i - 0) ≤
      (∑ i : Fin 2, (M i).fenchelCoupling 0 0) / (1 / 4 : ℝ) +
        (1 / 4 : ℝ) / (2 * (1 / 2)) * ∑ i : Fin 2, ‖g 0 i‖ ^ 2 :=
  optimisticFTRL_multiplayer_rvu_welfare_le
    (M := M) (c := 1 / 2) (L := 1) (η := 1 / 4)
    (by norm_num) one_pos (by norm_num)
    (by
      rw [Fintype.card_fin]
      rw [le_div_iff₀ (by positivity)]
      have h : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
        rw [show 2 * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h]; norm_num)
    (fun _ ↦ 0) (fun _ _ ↦ 0) 2 (fun _ ↦ mem_univ 0)
    (fun _ _ ↦ by
      simp only [sub_self, norm_zero, sq, mul_zero, one_mul]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hM

end ConcreteChecks

-- Axiom audit for all `@[main_result]` theorems in `11.10`, `11.11`, `11.12`:
#print axioms OptimizationDynamics.Game.unbounded_ftrl_strong_convex_regret_le
#print axioms OptimizationDynamics.Game.adaGradNorm_proximal_ftrl_regret_le
#print axioms OptimizationDynamics.Game.adagrad_coord_regret_le
#print axioms OptimizationDynamics.Game.dynamic_regret_proximal_ftrl_le
#print axioms OptimizationDynamics.Game.dynamic_regret_tuned_sqrt_le
#print axioms OptimizationDynamics.Game.optimisticFTRL_multiplayer_rvu_welfare_le
#print axioms OptimizationDynamics.Game.optimisticFTRL_smooth_game_welfare_rate
#print axioms OptimizationDynamics.Game.optimisticFTRL_multiplayer_individual_regret_fourth_root
#print axioms OptimizationDynamics.Game.stochasticDualAveraging_expected_regret_le
#print axioms OptimizationDynamics.Game.stochasticDualAveraging_anytime_sqrt_regret_le
#print axioms OptimizationDynamics.Game.compositeRDA_regret_le
#print axioms OptimizationDynamics.Game.distributedDualAveraging_regret_le
#print axioms OptimizationDynamics.Game.distributedDualAveraging_sqrt_regret_le
