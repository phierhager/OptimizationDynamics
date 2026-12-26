/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.TurnpikeProperty
import OptimizationDynamics.Meta.Provenance

/-! # Tests for the Porretta–Zuazua exponential turnpike property (`TurnpikeProperty`) -/

open Set OptimizationDynamics.OptimalControl.TurnpikeProperty

example {lam : ℝ} (hlam : 0 ≤ lam) :
    let ω := Real.sqrt (lam ^ 2 + 1)
    let P := ω - lam
    0 < P ∧ 1 ≤ ω ∧ lam + P = ω ∧ -2 * lam * P - P ^ 2 + 1 = 0 ∧ P / (2 * ω) ≤ 1 / 2 :=
  heat1D_riccati_exact hlam

example : ¬ ∃ (K ω : ℝ), 0 < ω ∧ ∀ T > 0,
    |(1 : ℝ)| ≤ K * (Real.exp (-ω * (T / 2)) + Real.exp (-ω * (T - T / 2))) * |(1 : ℝ)| :=
  no_turnpike_without_detectability one_ne_zero

example :
    ∫ t in (0 : ℝ)..10, (Real.exp (-(2 : ℝ) * t) + Real.exp (-(2 : ℝ) * (10 - t))) ≤ 1 := by
  have h := turnpike_exp_window_integral_le (ω := 2) (T := 10) (by norm_num) (by norm_num)
  norm_num at h
  simpa only [neg_mul] using h
