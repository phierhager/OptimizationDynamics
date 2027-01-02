/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.InfDimLQR
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Tests for infinite-dimensional `C₀`-semigroup LQR (`InfDimLQR`) -/

open OptimizationDynamics OptimizationDynamics.OptimalControl.InfDimLQR

@[expose] public section

/-- Scalar `C₀`-semigroup `T(t) x = exp(-t) x` on `ℝ`. -/
noncomputable def expDecaySemigroup : C0Semigroup ℝ ℝ where
  op t := Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ
  op_zero := by simp; rfl
  op_add s t _ _ := by
    ext
    change Real.exp (-(s + t)) * 1 = Real.exp (-s) * (Real.exp (-t) * 1)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  strong_continuous x := by
    change ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * x) (Set.Ici 0)
    exact ((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousOn

example : ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧
    ∀ t : ℝ, 0 ≤ t → ‖expDecaySemigroup.op t‖ ≤ M * Real.exp (-ω * t) := by
  refine datko_pazy_c0Semigroup expDecaySemigroup (C_d := 1 / 2) (by norm_num) ?_
  intro x τ hτ
  have hrew : (fun t : ℝ ↦ ‖expDecaySemigroup.op t x‖ ^ 2) =
      fun t : ℝ ↦ Real.exp (-2 * t) * x ^ 2 := by
    ext t
    change |Real.exp (-t) * x| ^ 2 = Real.exp (-2 * t) * x ^ 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [hrew, intervalIntegral.integral_mul_const]
  have hi : ∫ t in (0 : ℝ)..τ, Real.exp (-2 * t) = (1 - Real.exp (-2 * τ)) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun r ↦ -(Real.exp (-2 * r) / 2)) (Real.exp (-2 * t)) t := fun t _ ↦ by
      have h := (((Real.hasDerivAt_exp (-2 * t)).comp t
        ((hasDerivAt_id' t).const_mul (-2))).div_const 2).neg
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ)]
    simp; ring
  rw [hi]
  have hle : (1 - Real.exp (-2 * τ)) / 2 ≤ 1 / 2 := by linarith [Real.exp_pos (-2 * τ)]
  simpa only [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right hle (sq_nonneg x)

example : ∃ (K : ℝ →L[ℝ] ℝ) (P : ℝ →L[ℝ] ℝ),
    OptimizationDynamics.OptimalControl.IsPSD P ∧
    (∀ x₀ u : ℝ, (x₀ + u) ^ 2 + u ^ 2 = x₀ * P x₀ + (u - K x₀) * ((2 : ℝ) * (u - K x₀))) := by
  obtain ⟨K, P, hP, _, hcs, _⟩ := hilbert_lq_completion_of_squares
    (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    (by rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y; simp [mul_comm])
    (r := 1) zero_lt_one (fun u ↦ by simp)
  refine ⟨K, P, hP, fun x₀ u ↦ ?_⟩
  have h := hcs x₀ u
  simpa [ContinuousLinearMap.adjoint_id, Real.norm_eq_abs, sq_abs, mul_comm, two_mul] using h
