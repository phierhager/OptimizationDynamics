/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.TubeMPC
import OptimizationDynamics.Meta.Provenance

/-! # Tests for robust Tube MPC and minimal RPI sets (`TubeMPC`) -/

open Set OptimizationDynamics.OptimalControl OptimizationDynamics.OptimalControl.TubeMPC

example :
    let Z := Icc (-2 * (1 : ℝ)) (2 * 1)
    let W := Icc (-(1 : ℝ)) 1
    let AK : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    IsRPISet AK W Z ∧
    pontryaginDiff (Icc (-5) 5) Z = Icc (-(5 - 2 * 1)) (5 - 2 * 1) ∧
    { v : ℝ | ∀ e ∈ Z, v - (3 / 2 : ℝ) * e ∈ Icc (-4) 4 } = Icc (-(4 - 3 * 1)) (4 - 3 * 1) :=
  scalar_tubeMPC_exact (δ := 1) (X := 5) (U := 4) (by norm_num) (by norm_num) (by norm_num)

example :
    let v₀ : ℝ := -(5 : ℝ)
    let z₁ : ℝ := 2 * 5 + v₀
    let x₁ : ℝ := 2 * 5 + v₀ + 1 / 10
    z₁ = 5 ∧ 5 < x₁ :=
  tubeMPC_no_tightening_violates (X := 5) (δ := 1 / 10) (by norm_num)

example :
    IsRPISet ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Icc (-(1 : ℝ)) 1)
      (Metric.closedBall (0 : ℝ) (1 / (1 - 1 / 2))) :=
  mrpi_ball_isRPI _ (by norm_num) (by norm_num) (by norm_num)
    (by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      simp)
    (fun w hw ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact hw)
