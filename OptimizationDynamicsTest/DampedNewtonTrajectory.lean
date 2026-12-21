/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.DampedNewtonTrajectory

/-!
# Regression tests for constructive Armijo damped Newton trajectories (`6.18`)

Exercises `dampedNewtonBacktracking_global_to_quadratic` and `dampedNewtonBacktracking_complete`.
-/

open Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

section DampedNewtonTrajectoryTests

private lemma half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (innerSL ℝ z) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_dampedNewtonBacktracking_complete_quad :
    ∃! xStar : ℝ, id xStar = 0 ∧
      (let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
      let B : ℝ → ℝ ≃L[ℝ] ℝ := fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ
      let x := dampedNewtonTrajectory f id B (1 / 4) (1 / 2) 2
      let t := fun n ↦ armijoBacktrackingStep f id B (1 / 4) (1 / 2) (x n)
      let t_min := min 1 (2 * (1 / 2) * (1 - 1 / 4) * 1 / 1)
      let r := (1 : ℝ) / (2 * 1)
      let η := min ((1 : ℝ) * r) (2 * 1 ^ 3 * (1 / 2 - 1 / 4) / (1 * 1))
      (∀ n : ℕ, t_min ≤ t n ∧ t n ≤ 1 ∧ armijoCondition f id B (1 / 4) (x n) (t n) ∧
        f (x (n + 1)) ≤ f (x n) - (1 / 4) * t_min * (1 / 1 ^ 2) * ‖id (x n)‖ ^ 2) ∧
      ∃ N : ℕ, ‖id (x N)‖ < η ∧ x N ∈ Metric.closedBall xStar r ∧
        ∀ k : ℕ,
          t (N + k) = 1 ∧
          x (N + k) ∈ Metric.closedBall xStar r ∧
          1⁻¹ * 1 * ‖x (N + k) - xStar‖ ≤ (1⁻¹ * 1 * ‖x N - xStar‖) ^ (2 ^ k)) := by
  let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
  let B : ℝ → ℝ ≃L[ℝ] ℝ := fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ
  exact dampedNewtonBacktracking_complete (H := ℝ) (f := f) (g := id) (B := B)
    (L := 1) (m := 1) (M := 1) (L₂ := 1) (c₁ := 1 / 4) (β := 1 / 2) (x₀ := 2)
    one_pos one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    half_sq_hasFDerivAt (by simpa using LipschitzWith.id) (fun _ ↦ hasFDerivAt_id _)
    (fun _ _ ↦ by simp [B])
    (fun _ v ↦ by simp only [B, ContinuousLinearEquiv.refl_apply, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith)
    (fun _ ↦ by simp [B])

theorem ex_dampedNewtonBacktracking_global_quad :
    let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let B : ℝ → ℝ ≃L[ℝ] ℝ := fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ
    let x := dampedNewtonTrajectory f id B (1 / 4) (1 / 2) 2
    let t := fun n ↦ armijoBacktrackingStep f id B (1 / 4) (1 / 2) (x n)
    let t_min := min 1 (2 * (1 / 2) * (1 - 1 / 4) * 1 / 1)
    let r := (1 : ℝ) / (2 * 1)
    let η := min ((1 : ℝ) * r) (2 * 1 ^ 3 * (1 / 2 - 1 / 4) / (1 * 1))
    (∀ n : ℕ, t_min ≤ t n ∧ t n ≤ 1 ∧ armijoCondition f id B (1 / 4) (x n) (t n) ∧
      f (x (n + 1)) ≤ f (x n) - (1 / 4) * t_min * (1 / 1 ^ 2) * ‖id (x n)‖ ^ 2) ∧
    ∃ N : ℕ, ‖id (x N)‖ < η ∧ x N ∈ Metric.closedBall 0 r ∧
      ∀ k : ℕ,
        t (N + k) = 1 ∧
        x (N + k) ∈ Metric.closedBall 0 r ∧
        1⁻¹ * 1 * ‖x (N + k) - 0‖ ≤ (1⁻¹ * 1 * ‖x N - 0‖) ^ (2 ^ k) := by
  let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
  let B : ℝ → ℝ ≃L[ℝ] ℝ := fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ
  exact dampedNewtonBacktracking_global_to_quadratic (H := ℝ) (f := f) (g := id) (B := B)
    (L := 1) (m := 1) (M := 1) (L₂ := 1) (c₁ := 1 / 4) (β := 1 / 2) (lb := 0) (x₀ := 2)
    (xStar := 0)
    one_pos one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    half_sq_hasFDerivAt (by simpa using LipschitzWith.id) (fun _ ↦ hasFDerivAt_id _)
    (fun _ _ ↦ by simp [B])
    (fun _ v ↦ by simp only [B, ContinuousLinearEquiv.refl_apply, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith)
    (fun _ ↦ by simp [B])
    (fun z ↦ by positivity) rfl

end DampedNewtonTrajectoryTests
