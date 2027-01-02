/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Systems.ContinuousHInfinity
import OptimizationDynamics.Meta.Provenance

/-! # Tests for continuous-time Bounded Real Lemma, small gain, and DGKF synthesis -/

open OptimizationDynamics.Systems.ContinuousHInfinity

example : ∃ P : ℝ, 0 ≤ P ∧ 2 * (-2 : ℝ) * P + 1 + (1 / 2 : ℝ)⁻¹ ^ 2 * P ^ 2 ≤ 0 :=
  (scalar_brl_riccati_iff (a := -2) (γ := 1 / 2) (by norm_num) (by norm_num)).mpr (by norm_num)

example : ¬ ∃ P : ℝ, 0 ≤ P ∧ 2 * (-2 : ℝ) * P + 1 + (1 / 4 : ℝ)⁻¹ ^ 2 * P ^ 2 ≤ 0 := by
  rw [scalar_brl_riccati_iff (a := -2) (γ := 1 / 4) (by norm_num) (by norm_num)]
  norm_num

example : ¬ ∃ z₁ z₂ : ℝ, z₁ = 1 + z₂ ∧ z₂ = z₁ :=
  small_gain_critical_illposed

example :
    (1 / 2 : ℝ) / (1 - (1 / 2) * (1 / 2)) * (2 + (1 / 2) * 4) = 8 / 3 := by
  norm_num
