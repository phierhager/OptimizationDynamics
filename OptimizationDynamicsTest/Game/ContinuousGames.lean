/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.ContinuousExistence

/-!
# Regression tests for continuous-game Nash existence (`10.02`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.ContinuousGames

/-- Quadratic coupling game on `[0, 1]^2`: convex own losses in an arbitrary compact convex
interval satisfy `exists_isNashEquilibrium_of_convexOn`. -/
noncomputable def quadGame : Game Bool (fun _ ↦ ℝ) where
  strategies _ := Icc 0 1
  loss i x := (x i - x (!i) / 2 - 1 / 4) ^ 2

example : ∃ x, quadGame.IsNashEquilibrium x := by
  refine Game.exists_isNashEquilibrium_of_convexOn quadGame
    (fun _ ↦ convex_Icc 0 1) (fun _ ↦ isCompact_Icc) (fun _ ↦ ⟨0, by dsimp [quadGame]; norm_num⟩)
    (fun i ↦ Continuous.continuousOn ?_) (fun x _ i ↦ ?_)
  · dsimp [quadGame]
    fun_prop
  · dsimp [quadGame]
    have haff : (fun z : ℝ ↦ (deviate x i z i - deviate x i z (!i) / 2 - 1 / 4) ^ 2) =
        fun z ↦ (z - (x (!i) / 2 + 1 / 4)) ^ 2 := by
      funext z
      rw [Game.deviate_same, Game.deviate_of_ne x (by cases i <;> decide)]
      ring_nf
    rw [haff]
    refine ⟨convex_Icc 0 1, fun a _ b _ c d hc hd hcd ↦ ?_⟩
    simp only [smul_eq_mul]
    have hc' : d = 1 - c := by linarith
    subst hc'
    have hsq : 0 ≤ c * (1 - c) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
    nlinarith

/-- Non-convex *quasiconvex* game on `[-1, 1]^2`: `(z - x (!i) / 2)^3` is not convex on `[-1, 1]`,
yet is monotone hence quasiconvex, exercising Debreu–Glicksberg–Fan (`10.02`). -/
noncomputable def cubicGame : Game Bool (fun _ ↦ ℝ) where
  strategies _ := Icc (-1) 1
  loss i x := (x i - x (!i) / 2) ^ 3

example : ¬ ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun z : ℝ ↦ (z - 0) ^ 3) := by
  intro hconv
  have h := hconv.2 (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  norm_num at h

example : ∃ x, cubicGame.IsNashEquilibrium x := by
  refine Game.exists_isNashEquilibrium_of_quasiconvexOn cubicGame
    (fun _ ↦ convex_Icc (-1) 1) (fun _ ↦ isCompact_Icc)
    (fun _ ↦ ⟨0, by dsimp [cubicGame]; norm_num⟩)
    (fun i ↦ Continuous.continuousOn ?_) (fun x _ i ↦ ?_)
  · dsimp [cubicGame]
    fun_prop
  · dsimp [cubicGame]
    have hfun : (fun z : ℝ ↦ (deviate x i z i - deviate x i z (!i) / 2) ^ 3) =
        fun z ↦ (z - x (!i) / 2) ^ 3 := by
      funext z
      rw [Game.deviate_same, Game.deviate_of_ne x (by cases i <;> decide)]
    rw [hfun]
    refine MonotoneOn.quasiconvexOn (fun a _ b _ hab ↦ ?_) (convex_Icc (-1) 1)
    exact (by decide : Odd 3).pow_le_pow.mpr (sub_le_sub_right hab _)

end OptimizationDynamicsTest.ContinuousGames
