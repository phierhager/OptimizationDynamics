/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate
import OptimizationDynamics.Meta.Provenance

/-! # Tests for closed-form `d`-D Fursikov–Imanuvilov Carleman estimate on a box -/

open OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate

example :
    6 * ((3 : ℕ) : ℝ) * (2 : ℝ) / (2 * (1 : ℝ)) ^ 2 = 3 * ((3 : ℕ) : ℝ) / (1 : ℝ) ^ 2 ∧
    12 * ((3 : ℕ) : ℝ) * (2 : ℝ) * (2 * (2 : ℝ)) ^ 2 / (2 * (1 : ℝ)) ^ 4 =
      6 * ((3 : ℕ) : ℝ) * (2 : ℝ) ^ 2 / (1 : ℝ) ^ 4 := by
  have h := fi_ball_lambda0_explicit (d := 3) (r := 1) (R := 2) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

example {d : ℕ} (x : Fin d → ℝ) :
    |∑ i : Fin d, ∑ j : Fin d, (if i = j then (2 : ℝ) else 0) * x i * x j| ≤
      2 * (d : ℝ) * (∑ i : Fin d, x i ^ 2) :=
  quad_form_abs_le (by norm_num) (fun i j ↦ by split_ifs <;> norm_num)
