/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonTrajectory
import OptimizationDynamics.Convergence.Nonconvex.BFGSSuperlinear

/-!
# Regression tests for constructive L-BFGS and Wolfe BFGS trajectories (`6.17`)

Exercises `lbfgsTrajectory_linear_convergence`, `lbfgsBarzilaiBorwein_scale_bounds`,
`bfgsTrajectory_linear_convergence`, `bfgsTrajectory_dennis_more`, and
`bfgsTrajectory_superlinear_convergence`.
-/

open Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

section QuasiNewtonTrajectoryTests

private lemma half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (innerSL ℝ z) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_lbfgsTrajectory_bb_and_linear :
    (1 / 2 ^ 2 ≤ ⟪(2 : ℝ), 1⟫_ℝ / ‖(2 : ℝ)‖ ^ 2 ∧
      ⟪(2 : ℝ), 1⟫_ℝ / ‖(2 : ℝ)‖ ^ 2 ≤ 1 / 1) ∧
    (∀ n : ℕ,
      let α₁ := lbfgsLowerBound 1 1 1 1
      let β₁ := lbfgsUpperBound 1 1 1 1
      let η_min := α₁ / (1 * β₁ ^ 2)
      let traj := lbfgsTrajectory (id : ℝ → ℝ) 1 (fun _ ↦ 1) (fun _ ↦ η_min) 2
      (traj n).2.length ≤ 1 ∧
        (∀ v : ℝ, α₁ * ‖v‖ ^ 2 ≤ ⟪lbfgsInvOperator 1 (traj n).2 v, v⟫_ℝ) ∧
        ‖lbfgsInvOperator 1 (traj n).2‖ ≤ β₁ ∧
        (1 / 2 : ℝ) * (traj n).1 ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 ≤
          (1 - 1 * α₁ * η_min) ^ n * ((1 / 2 : ℝ) * 2 ^ 2 - (1 / 2 : ℝ) * 0 ^ 2)) := by
  refine ⟨?_, ?_⟩
  · exact lbfgsBarzilaiBorwein_scale_bounds (H := ℝ) (μ := 1) (L := 2) (s := (1 : ℝ)) (y := (2 : ℝ))
      one_pos (by norm_num) one_ne_zero (by simp [RCLike.inner_apply]) (by norm_num)
  · intro n
    let α₁ := lbfgsLowerBound 1 1 1 1
    let β₁ := lbfgsUpperBound 1 1 1 1
    let η_min := α₁ / (1 * β₁ ^ 2)
    have hα : 0 < α₁ := by dsimp only [α₁, lbfgsLowerBound]; norm_num
    have hβ : 0 < β₁ := by dsimp only [β₁, lbfgsUpperBound]; norm_num
    have hη_pos : 0 < η_min := by dsimp only [η_min]; positivity
    exact lbfgsTrajectory_linear_convergence (H := ℝ)
      (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := id)
      (γ := fun _ ↦ 1) (η := fun _ ↦ η_min) (x₀ := 2) (xStar := 0)
      (μ := 1) (L := 1) (γ_min := 1) (γ_max := 1) (η_min := η_min) (m := 1)
      one_pos le_rfl one_pos hη_pos
      half_sq_hasFDerivAt
      (fun u v ↦ by
        simp only [id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul]
        rw [sq])
      (by simpa using LipschitzWith.id)
      rfl
      (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      n

theorem ex_bfgsTrajectory_linear_dm_superlinear :
    (∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ,
      let traj := bfgsTrajectory (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) id (1 / 4) (3 / 4) 0
        2 (ContinuousLinearMap.id ℝ ℝ)
      (1 / 2 : ℝ) * (traj n).1 ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 ≤
        (1 - c) ^ n * ((1 / 2 : ℝ) * 2 ^ 2 - (1 / 2 : ℝ) * 0 ^ 2)) ∧
    (let traj := bfgsTrajectory (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) id (1 / 4) (3 / 4) 0
      2 (ContinuousLinearMap.id ℝ ℝ)
    let x := fun n ↦ (traj n).1
    let B := fun n ↦ (traj n).2
    let s := fun n ↦
      bfgsStepEta (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) id (1 / 4) (3 / 4) 0 (x n) (B n) •
        bfgsDir (B n) (id (x n))
    Tendsto (fun n ↦ ‖(B n - ContinuousLinearMap.id ℝ ℝ) (s n)‖ / ‖s n‖) atTop (𝓝 0)) ∧
    (let traj := bfgsTrajectory (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) id (1 / 4) (3 / 4) 0
      2 (ContinuousLinearMap.id ℝ ℝ)
    let x := fun n ↦ (traj n).1
    let B := fun n ↦ (traj n).2
    (∀ᶠ n in atTop,
      bfgsStepEta (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) id (1 / 4) (3 / 4) 0 (x n) (B n) = 1) ∧
    Tendsto (fun n ↦ ‖x (n + 1) - 0‖ / ‖x n - 0‖) atTop (𝓝 0)) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let B₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let Hess : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hB₀_sym : (B₀ : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun a b ↦ by
    simp [B₀, RCLike.inner_apply, mul_comm]
  have hB₀_pd : ∀ v : ℝ, v ≠ 0 → 0 < ⟪B₀ v, v⟫_ℝ := fun v hv ↦ by
    simp only [B₀, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    exact mul_self_pos.mpr hv
  have hmono : ∀ u v : ℝ, 1 * ‖u - v‖ ^ 2 ≤ ⟪id u - id v, u - v⟫_ℝ := fun u v ↦ by
    simp only [id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul]
    rw [sq]
  have hLip : LipschitzWith (Real.toNNReal 1) (id : ℝ → ℝ) := by
    simpa using LipschitzWith.id
  have hHessLip : LipschitzWith (Real.toNNReal 0) Hess :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [Hess]
  have hlb : ∀ z : ℝ, (0 : ℝ) ≤ f z := fun _ ↦ by dsimp only [f]; positivity
  refine ⟨?_, ?_, ?_⟩
  · exact bfgsTrajectory_linear_convergence (H := ℝ) (f := f) (g := id)
      (c₁ := 1 / 4) (c₂ := 3 / 4) (lb := 0) (x₀ := 2) (xStar := 0) (B₀ := B₀) (μ := 1) (L := 1)
      one_pos le_rfl (by norm_num) (by norm_num) (by norm_num)
      half_sq_hasFDerivAt hmono hLip hlb rfl hB₀_sym hB₀_pd
  · exact bfgsTrajectory_dennis_more (H := ℝ) (f := f) (g := id) (Hess := Hess)
      (c₁ := 1 / 4) (c₂ := 3 / 4) (lb := 0) (x₀ := 2) (xStar := 0) (B₀ := B₀)
      (μ := 1) (L := 1) (M_H := 0)
      one_pos le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      half_sq_hasFDerivAt (fun _ ↦ hasFDerivAt_id _) hmono hLip hHessLip hlb rfl hB₀_sym hB₀_pd
  · exact bfgsTrajectory_superlinear_convergence (H := ℝ) (f := f) (g := id) (Hess := Hess)
      (c₁ := 1 / 4) (c₂ := 3 / 4) (lb := 0) (x₀ := 2) (xStar := 0) (B₀ := B₀)
      (μ := 1) (L := 1) (M_H := 0)
      one_pos le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      half_sq_hasFDerivAt (fun _ ↦ hasFDerivAt_id _) hmono hLip hHessLip hlb rfl hB₀_sym hB₀_pd

end QuasiNewtonTrajectoryTests
