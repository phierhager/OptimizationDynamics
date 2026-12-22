/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.ExpConcave
import OptimizationDynamics.Convergence.OnlineLearning.OnlineNewtonStep
import OptimizationDynamics.Convergence.OnlineLearning.StronglyAdaptive

/-!
# Verification witnesses and axiom checks for Section 12 (`12.04`–`12.06`)
-/

open Matrix OptimizationDynamics.OnlineLearning

-- `12.04`: concrete dyadic partition of `[1, 6)` inside `[0, 8)`
example :
    ∃ P : List (ℕ × ℕ),
      P.Pairwise (fun a b ↦ Disjoint (dyadicInterval a.1 a.2) (dyadicInterval b.1 b.2)) ∧
      (∀ p ∈ P, p ∈ dyadicIndexSet 8) ∧
      (∀ t, t ∈ Finset.Ico 1 6 ↔ ∃ p ∈ P, t ∈ dyadicInterval p.1 p.2) ∧
      (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum ≤ 8 * Real.sqrt ((6 - 1 : ℕ) : ℝ) :=
  dyadic_interval_partition_exists_and_sqrt_sum_le (by norm_num) (by norm_num)

-- `12.05`: concrete universal affine log-loss witness on `ℝ` (`a = 1`)
example :
    IsExpConcaveOn 1 (fun x : ℝ ↦ -Real.log (inner ℝ (1 : ℝ) x)) {x : ℝ | 0 < inner ℝ (1 : ℝ) x} :=
  (exp_concave_log_loss_quadratic_lower_bound (1 : ℝ)).1

-- `12.06`: concrete `1`-dimensional rank-one log-det potential bound
example :
    let g : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      Nat.rec ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        fun t M ↦ M + Matrix.vecMulVec (g t) (g t)
    ∑ t ∈ Finset.range 4, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) ≤
      (1 : ℝ) * Real.log (1 + ((1 : ℝ) ^ 2 * 4) / (1 * 1)) := by
  have h := ons_rank_one_log_det_potential_le (d := 1) (by norm_num)
    (ε := 1) (G := 1) (by norm_num) (fun _ _ ↦ 1)
    (fun _ ↦ by simp [dotProduct]) 4
  simpa using h.2.2

-- Axiom audit for all 12 `@[main_result]` theorems (`12.04`–`12.06`)
#print axioms OptimizationDynamics.OnlineLearning.dyadic_interval_partition_exists_and_sqrt_sum_le
#print axioms OptimizationDynamics.OnlineLearning.saol_sleeping_expert_regret_le
#print axioms OptimizationDynamics.OnlineLearning.strongly_adaptive_interval_regret_le
#print axioms OptimizationDynamics.OnlineLearning.strongly_adaptive_hilbert_ogd_regret_le
#print axioms OptimizationDynamics.OnlineLearning.exp_concave_directional_curvature_le
#print axioms OptimizationDynamics.OnlineLearning.strongly_convex_implies_exp_concave_le
#print axioms OptimizationDynamics.OnlineLearning.exp_concave_log_loss_quadratic_lower_bound
#print axioms OptimizationDynamics.OnlineLearning.ewoo_mixable_regret_le
#print axioms OptimizationDynamics.OnlineLearning.ons_mahalanobis_pythagorean_le
#print axioms OptimizationDynamics.OnlineLearning.ons_rank_one_log_det_potential_le
#print axioms OptimizationDynamics.OnlineLearning.ons_regret_le
#print axioms OptimizationDynamics.OnlineLearning.ons_exp_concave_regret_le
