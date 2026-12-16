/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.LowerBound.OnlineLearning.PerturbationReuse

/-! Actual two-round causal loss, including deterministic ties and zero rate. -/

open OptimizationDynamics.ScalarPerturbation

example (w z : Fin 8 → ℝ) (hw : w ∈ OptimizationDynamics.simplex _)
    (s : ℝ) :
    ∃ d l r : ℝ, (d = -1 ∨ d = 1) ∧ (l = -1 ∨ l = 1) ∧ (r = -1 ∨ r = 1) ∧
      5 / 4 ≤ feedbackPairLoss w z 0 s d l r :=
  feedback_pair_loss_lower_bound w z hw (by norm_num) s

example : feedbackPairLoss (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 1 0 (-1) (-1) 1 = 1 := by
  norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ]

example : feedbackPairLoss (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 1 0 (-1) 1 1 = 2 := by
  norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ]

example (w z : Fin 3 → ℝ) (hw : w ∈ OptimizationDynamics.simplex _)
    {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    ∃ d l r : ℝ, (d = -1 ∨ d = 1) ∧ (l = -1 ∨ l = 1) ∧ (r = -1 ∨ r = 1) ∧
      4 / 3 ≤ feedbackPairLoss w z η s d l r := by
  have h := feedback_pair_loss_lower_bound_card w z hw hη s
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h
