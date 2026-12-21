/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonAndDampedNewton

/-!
# Regression tests for BFGS / L-BFGS (`6.17`) and damped Newton (`6.18`)

Exercises `bfgsUpdate_secant`, `bfgsUpdate_symm`, `bfgsUpdate_posdef`,
`dennisMore_superlinear_convergence`, `lbfgs_uniform_posdef`, `lbfgs_linear_convergence`,
`dampedNewton_armijo_phase_decrease`, `dampedNewton_unit_step_armijo`, and
`dampedNewton_global_to_quadratic`.
-/

open Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

section QuasiNewtonDampedNewtonTests

private lemma half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (innerSL ℝ z) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_bfgsUpdate_properties :
    bfgsUpdate (ContinuousLinearMap.id ℝ ℝ) 1 2 1 = 2 ∧
    (∀ u v : ℝ,
      ⟪bfgsUpdate (ContinuousLinearMap.id ℝ ℝ) 1 2 u, v⟫_ℝ =
        ⟪u, bfgsUpdate (ContinuousLinearMap.id ℝ ℝ) 1 2 v⟫_ℝ) ∧
    (∀ v : ℝ, v ≠ 0 → 0 < ⟪bfgsUpdate (ContinuousLinearMap.id ℝ ℝ) 1 2 v, v⟫_ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact bfgsUpdate_secant (H := ℝ) (B := ContinuousLinearMap.id ℝ ℝ) (s := (1 : ℝ)) (y := (2 : ℝ))
      (by simp) (by simp)
  · intro u v
    exact bfgsUpdate_symm (B := ContinuousLinearMap.id ℝ ℝ)
      (fun a b : ℝ ↦ by simp [RCLike.inner_apply, mul_comm]) 1 2 u v
  · exact bfgsUpdate_posdef (B := ContinuousLinearMap.id ℝ ℝ)
      (fun a b : ℝ ↦ by simp [RCLike.inner_apply, mul_comm])
      (fun v hv ↦ by
        simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
        exact mul_self_pos.mpr hv)
      (s := (1 : ℝ)) (y := (2 : ℝ)) (by norm_num)

theorem ex_dennisMore_scalar :
    Tendsto (fun _ : ℕ ↦ ‖(0 : ℝ) - 0‖ / ‖(0 : ℝ) - 0‖) atTop (𝓝 0) :=
  dennisMore_superlinear_convergence
    (g := fun x : ℝ ↦ x) (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (Hstar := ContinuousLinearMap.id ℝ ℝ) (x := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ (0 : ℝ))
    (xStar := (0 : ℝ)) (μ := 1)
    one_pos (fun v ↦ by simp) (fun _ ↦ by norm_num) (fun _ ↦ by simp) rfl (hasFDerivAt_id 0)
    tendsto_const_nhds (by simp)

theorem ex_lbfgs_posDef_and_linear :
    ((∀ v : ℝ, lbfgsLowerBound 1 2 1 1 * ‖v‖ ^ 2 ≤
        ⟪lbfgsInvOperator (1 : ℝ) [((1 : ℝ), (2 : ℝ))] v, v⟫_ℝ) ∧
      ‖lbfgsInvOperator (1 : ℝ) [((1 : ℝ), (2 : ℝ))]‖ ≤ lbfgsUpperBound 1 2 1 1) ∧
    (∀ n : ℕ, (1 / 2 : ℝ) * (0 : ℝ) ^ 2 - 0 ≤
      (1 - 1 * 1 * (1 / 2 : ℝ)) ^ n * ((1 / 2 : ℝ) * 0 ^ 2 - 0)) := by
  refine ⟨?_, ?_⟩
  · exact lbfgs_uniform_posdef (H := ℝ) (μ := 1) (L := 2) (γ₀ := 1) one_pos (by norm_num) one_pos
      [((1 : ℝ), (2 : ℝ))] (fun p hp ↦ by
        simp only [List.mem_singleton] at hp
        subst hp
        norm_num)
  · intro n
    exact lbfgs_linear_convergence
      (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := id)
      (Hinv := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (x := fun _ ↦ 0) (η := fun _ ↦ 1 / 2)
      (L := 1) (μ := 1) (α := 1) (β := 1) (η_min := 1 / 2) (fStar := 0)
      one_pos one_pos one_pos one_pos (by norm_num)
      half_sq_hasFDerivAt (by simpa using LipschitzWith.id)
      (fun z ↦ by dsimp; rw [sq_abs]; nlinarith)
      (fun z ↦ by positivity)
      (fun _ v ↦ by simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]; nlinarith)
      (fun _ ↦ by simp)
      (fun _ ↦ by simp)
      (fun _ ↦ ⟨le_rfl, by norm_num⟩) n

theorem ex_dampedNewton_armijo_and_unitStep (x : ℝ) (hx : |x| ≤ 1 / 2) :
    let d := -((ContinuousLinearEquiv.refl ℝ ℝ).symm x)
    ((1 / 2 : ℝ) * (x + (1 / 2 : ℝ) • d) ^ 2 ≤
      (1 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) * ⟪x, d⟫_ℝ ∧
    (1 / 2 : ℝ) * (x + (1 / 2 : ℝ) • d) ^ 2 ≤
      (1 / 2 : ℝ) * x ^ 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) * (1 / 1 ^ 2) * ‖x‖ ^ 2) ∧
    (1 / 2 : ℝ) * (x + d) ^ 2 ≤ (1 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * ⟪x, d⟫_ℝ := by
  let B := ContinuousLinearEquiv.refl ℝ ℝ
  refine ⟨?_, ?_⟩
  · exact dampedNewton_armijo_phase_decrease (f := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (g := id)
      (B := fun _ ↦ B) (L := 1) (m := 1) (M := 1) (c₁ := 1 / 4) (t := 1 / 2)
      one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      half_sq_hasFDerivAt (by simpa using LipschitzWith.id)
      (fun _ v ↦ by simp only [B, ContinuousLinearEquiv.refl_apply, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith)
      (fun _ ↦ by simp [B]) x
  · exact dampedNewton_unit_step_armijo (f := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (g := id)
      (B := fun _ ↦ B) (m := 1) (L₂ := 1) (c₁ := 1 / 4)
      one_pos one_pos (by norm_num)
      half_sq_hasFDerivAt (fun _ ↦ hasFDerivAt_id _)
      (fun _ _ ↦ by simp [B])
      (fun _ v ↦ by simp only [B, ContinuousLinearEquiv.refl_apply, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith)
      (by norm_num; simpa [Real.norm_eq_abs] using hx)

theorem ex_dampedNewton_global_to_quadratic :
    let r := (1 : ℝ) / (2 * 1)
    let η := min ((1 : ℝ) * r) (2 * 1 ^ 3 * (1 / 2 - 1 / 4) / (1 * 1))
    ∃ _N : ℕ, ‖id (0 : ℝ)‖ < η ∧ (0 : ℝ) ∈ Metric.closedBall 0 r ∧
      ∀ k : ℕ,
        let y := (newtonStep id (fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ))^[k] (0 : ℝ)
        y ∈ Metric.closedBall 0 r ∧
          1⁻¹ * 1 * ‖y - 0‖ ≤ (1⁻¹ * 1 * ‖(0 : ℝ) - 0‖) ^ (2 ^ k) ∧
          (1 / 2 : ℝ) * (newtonStep id (fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ) y) ^ 2 ≤
            (1 / 2 : ℝ) * y ^ 2 +
              (1 / 4 : ℝ) * ⟪id y, -((ContinuousLinearEquiv.refl ℝ ℝ).symm (id y))⟫_ℝ := by
  let B := ContinuousLinearEquiv.refl ℝ ℝ
  exact dampedNewton_global_to_quadratic
    (f := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (g := id) (B := fun _ ↦ B)
    (x := fun _ ↦ 0) (L := 1) (m := 1) (M := 1) (L₂ := 1) (c₁ := 1 / 4) (t_min := 1 / 2)
    (lb := 0) (xStar := 0)
    one_pos one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    half_sq_hasFDerivAt (by simpa using LipschitzWith.id) (fun _ ↦ hasFDerivAt_id _)
    (fun _ _ ↦ by simp [B])
    (fun _ v ↦ by simp only [B, ContinuousLinearEquiv.refl_apply, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith)
    (fun z ↦ by positivity) rfl (fun _ _ ↦ by norm_num)

end QuasiNewtonDampedNewtonTests
