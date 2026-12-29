/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman
import OptimizationDynamics.Meta.Provenance

/-! # Tests for `d`-dimensional Fursikov–Imanuvilov Carleman estimate -/

open OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman

example : 4 / (2 : ℝ) ^ 2 ≤ fiTheta 2 1 :=
  fiTheta_lower_bound (by norm_num) (by norm_num)

example :
    (∑ i : Fin 3, (if i = i then (-2 : ℝ) else 0)) = -2 * (3 : ℝ) :=
  (fi_ball_weight_admissible (d := 3) (r := 1) (R := 2) (by norm_num) (by norm_num)).2.2.2.2

example (s lam φ : ℝ) :
    s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ _i : Fin 4, (0 : ℝ) ^ 2) ^ 2 = 0 :=
  fi_center_zero_grad_counterexample (d := 4) s lam φ
