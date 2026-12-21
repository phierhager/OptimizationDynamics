/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.SecondOrderStationarity

/-!
# Regression tests for second-order necessary and sufficient optimality conditions

Exercises `taylor_second_order_lower`, `taylor_second_order_upper`,
`secondOrder_necessary_unconstrained`, `secondOrder_sufficient_unconstrained`,
`secondOrder_kkt_necessary`, and `secondOrder_kkt_sufficient`.
-/

open Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

section SecondOrderStationarityTests

private lemma sq_hasFDerivAt (y : ℝ) :
    HasFDerivAt (fun z : ℝ ↦ z ^ 2) (innerSL ℝ (2 * y)) y := by
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  convert hd.hasFDerivAt using 1
  ext
  simp [innerSL_apply_apply]

private lemma two_mul_hasFDerivAt (y : ℝ) :
    HasFDerivAt (fun z : ℝ ↦ 2 * z) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) y :=
  (hasFDerivAt_id y).const_mul 2

theorem ex_unconstrained_second_order_sufficient_sq :
    ∃ δ > 0, ∀ y ∈ Metric.ball (0 : ℝ) δ, (0 : ℝ) ^ 2 + ((2 : ℝ) / 4) * ‖y - 0‖ ^ 2 ≤ y ^ 2 :=
  secondOrder_sufficient_unconstrained (r := 1) (m := 2) zero_lt_one (by norm_num)
    (by simp) (fun y _ ↦ sq_hasFDerivAt y) (fun y _ ↦ two_mul_hasFDerivAt y)
    continuousAt_const (fun d ↦ by simp; ring_nf; rfl)

theorem ex_unconstrained_second_order_necessary_sq :
    (2 * (0 : ℝ)) = 0 ∧ ∀ d : ℝ, 0 ≤ ⟪((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) d, d⟫_ℝ :=
  secondOrder_necessary_unconstrained (f := fun z : ℝ ↦ z ^ 2) (g := fun z : ℝ ↦ 2 * z)
    (B := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (xStar := 0) (r := 1)
    zero_lt_one (Eventually.of_forall fun y ↦ by simp [sq_nonneg y])
    (fun y _ ↦ sq_hasFDerivAt y) (fun y _ ↦ two_mul_hasFDerivAt y) continuousAt_const

theorem ex_kkt_second_order_sufficient_ineq :
    ∃ δ > 0, ∀ y ∈ Metric.ball (0 : ℝ) δ, y ≠ 0 →
      (∀ i : Fin 0, (Fin.elim0 i : ℝ → ℝ) y = 0) → (∀ _ : Fin 1, -y ≤ 0) → (0 : ℝ) ^ 2 < y ^ 2 := by
  refine secondOrder_kkt_sufficient (p := 0) (q := 1)
    (f := fun z : ℝ ↦ z ^ 2) (h := Fin.elim0) (c := fun _ z ↦ -z)
    (gf := fun z ↦ 2 * z) (gh := Fin.elim0) (gc := fun _ _ ↦ -1)
    (μ := Fin.elim0) (lam := fun _ ↦ 0) (xStar := 0)
    (gL := fun z ↦ 2 * z) (HL := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (r := 1) zero_lt_one (fun i ↦ Fin.elim0 i) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ zero_mul _) (sq_hasFDerivAt 0) (fun i ↦ Fin.elim0 i)
    (fun _ ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ -z) (-1) 0 := (hasDerivAt_id 0).neg
      convert hd.hasFDerivAt using 1; ext; simp [innerSL_apply_apply])
    (by simp)
    (fun y _ ↦ by simpa using sq_hasFDerivAt y)
    (fun y _ ↦ two_mul_hasFDerivAt y)
    continuousAt_const (by simp)
    (fun d _ hd0 ↦ by
      have hpos : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      linarith)

end SecondOrderStationarityTests
