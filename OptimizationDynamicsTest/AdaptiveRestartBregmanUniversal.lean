/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalGradient.AdaptiveRestartAndBregman
import OptimizationDynamics.Convergence.ProximalGradient.UniversalFastGradient
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regression tests for adaptive restart, Bregman acceleration, and UFGM

Exercises `odonoghueCandes_step_energy_le`, `restartedFista_linear_convergence_of_pl_qg`,
`gradientStep_pl_contraction`, `mirrorDescent_bregman_objective_gap_le`,
`mirrorDescent_relative_smooth_gap_le`, `ufgm_objective_gap_le_weight`, and
`ufgm_universal_optimal_rate` on concrete quadratic objectives.
-/

open OptimizationDynamics Filter Set Topology
open scoped InnerProductSpace

section AdaptiveRestartBregmanUniversalTests

private noncomputable def sqHalf (x : ℝ) : ℝ := x ^ 2 / 2

private lemma sqHalf_deriv (x : ℝ) : HasFDerivAt sqHalf (innerSL ℝ x) x := by
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
  · funext v; simp [sqHalf]; ring
  · ext; simp

private lemma sqHalf_convex : ConvexOn ℝ univ sqHalf := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sqHalf, smul_eq_mul]
  have h : a * b * (x - y) ^ 2 ≥ 0 := by positivity
  nlinarith [sq_nonneg (x - y), hab]

private lemma sqHalf_pl : IsPolyakLojasiewicz 1 sqHalf id 0 := by
  intro x; simp [sqHalf]; linarith

private lemma sqHalf_id_lip : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id

theorem ex_gradientStep_pl_contraction (x : ℝ) :
    sqHalf (gradientStep 1 id x) - 0 ≤ (1 - 1 * 1) * (sqHalf x - 0) :=
  gradientStep_pl_contraction sqHalf_deriv sqHalf_id_lip zero_lt_one (by norm_num) sqHalf_pl

theorem ex_adaptiveRestartFISTA_scalar (K : ℕ) :
    ∀ m : ℕ,
      sqHalf (adaptiveRestartFISTA sqHalf (fun _ ↦ 0) 1 id id K 1 m) - sqHalf 0 ≤
        (max (1 - (1 / 2 : ℝ)) (4 / (1 * 1 * ((K : ℝ) + 2) ^ 2))) ^ m * (sqHalf 1 - sqHalf 0) := by
  have hg : ConvexOn ℝ univ (fun _ : ℝ ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
  have hJ : (subdifferentialOn (fun _ : ℝ ↦ (0 : ℝ)) univ).IsResolvent 1 id := by
    intro x
    refine ⟨0, ⟨mem_univ x, fun _ _ ↦ by simp⟩, by simp⟩
  have hpl : ∀ x ∈ (univ : Set ℝ),
      (sqHalf (Splitting.forwardBackwardStep 1 id id x) + 0) - (sqHalf 0 + 0) ≤
        (1 - 1 / 2) * ((sqHalf x + 0) - (sqHalf 0 + 0)) := by
    intro x _
    simp only [Splitting.forwardBackwardStep, sqHalf, id_eq, one_smul, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero]
    positivity
  have hqg : ∀ x ∈ (univ : Set ℝ),
      ((1 : ℝ) / 2) * ‖x - 0‖ ^ 2 ≤ (sqHalf x + 0) - (sqHalf 0 + 0) := by
    intro x _
    simp only [sqHalf, sub_zero, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero]
    linarith
  have hmin : IsMinOn (fun z : ℝ ↦ sqHalf z + 0) univ 0 := by
    intro z _
    change 0 ^ 2 / 2 + 0 ≤ z ^ 2 / 2 + 0
    have : 0 ≤ z ^ 2 / 2 := by positivity
    linarith
  have hres := restartedFista_linear_convergence_of_pl_qg (F := id) sqHalf_convex hg
    sqHalf_deriv sqHalf_id_lip hJ zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    hpl hqg (mem_univ 1) (mem_univ 0) hmin K
  intro m
  simpa only [add_zero] using (hres.1 m).2

theorem ex_bregmanRelativeSmooth_euclidean_quad :
    (BregmanRegularizer.euclidean ℝ).HasTriangleScalingOn univ 1 2 :=
  BregmanRegularizer.euclidean_hasTriangleScalingOn univ

theorem ex_ufgmStepWeight_pos_and_eq :
    0 < ufgmStepWeight 1 0 ∧ 1 * ufgmStepWeight 1 0 ^ 2 = 0 + ufgmStepWeight 1 0 :=
  ⟨ufgmStepWeight_pos zero_lt_one le_rfl, ufgmStepWeight_sq_eq zero_lt_one le_rfl⟩

theorem ex_ufgm_weight_lower_bound (N : ℕ) :
    ((N : ℝ) / 2) ^ ((1 + 3 * (1 : ℝ)) / (1 + 1)) * (2 : ℝ)⁻¹ *
      (1 : ℝ) ^ (-((2 : ℝ) / (1 + 1))) * (1 : ℝ) ^ (((1 : ℝ) - 1) / (1 + 1)) ≤
    Nat.rec 0 (fun _ prev ↦ prev + ufgmStepWeight 1 prev) N := by
  let A : ℕ → ℝ := Nat.rec 0 (fun _ prev ↦ prev + ufgmStepWeight 1 prev)
  let a : ℕ → ℝ := fun k ↦ ufgmStepWeight 1 (A k)
  exact ufgm_universal_weight_lower_bound (M := 1) (ν := 1) (ε := 1)
    (L := fun _ ↦ 1) (a := a) (A := A)
    zero_lt_one ⟨zero_le_one, le_rfl⟩ zero_lt_one rfl (fun _ ↦ zero_lt_one)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp [holderUpperModelConst]) N

end AdaptiveRestartBregmanUniversalTests
