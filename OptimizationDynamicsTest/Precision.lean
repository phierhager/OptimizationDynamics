/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.Certificates
import Mathlib.Analysis.InnerProductSpace.Basic

/-! End-to-end certificate for a scalar oracle: error at most `1/4` needs two bits. -/

open OptimizationDynamics.Precision
open scoped BigOperators InnerProductSpace

example (b : ℕ)
    (hrobust : RobustBoxBound (0 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ bitScale b) (1 / 4)) : 2 ≤ b := by
  have hlocal (_i : Fin 1) (k : ℕ) : (3 : ℝ) ≤ 1 * (k : ℝ) +
      (∑ _j : Fin 1, (4 : ℝ) * |⟪(1 : ℝ), (1 : ℝ)⟫_ℝ|) * bitScale k := by
    have hmin := precision_coordinate_minimum (c := 1) (h := 4) (by norm_num) 1
      (by norm_num [bitScale]) (by intro _; norm_num [bitScale]) k
    norm_num [bitScale, Fin.sum_univ_one] at hmin ⊢
    exact hmin
  have hbound := precision_cost_lower_bound (0 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
    (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 3) (fun _ ↦ 4) (fun _ ↦ b)
    (1 / 4) (by intro _; norm_num) (by intro _; norm_num) hrobust hlocal
  norm_num [Fin.sum_univ_one] at hbound
  exact hbound

example : RobustBoxBound (0 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
    (fun _ ↦ bitScale 2) (1 / 4) := by
  intro z hz
  have hz0 := hz 0
  norm_num [bitScale] at hz0
  simpa [Fin.sum_univ_one] using hz0
