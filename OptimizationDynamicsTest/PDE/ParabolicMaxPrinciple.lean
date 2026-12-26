/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.ParabolicMaxPrinciple
import OptimizationDynamics.Meta.Provenance

/-! # Tests for parabolic maximum principle and backward-heat ill-posedness -/

open Filter Topology OptimizationDynamics.PDE.Parabolic.ParabolicMaxPrinciple

example {m : ℕ} {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    lam ^ m * Real.exp (-2 * lam * t) ≤ ((m : ℝ) / (2 * t)) ^ m :=
  heat1D_Hm_smoothing_mode m hlam ht

example :
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * Real.sin x
    (∀ t x, deriv (fun s ↦ u s x) t + deriv (deriv (fun y ↦ u t y)) x = 0) ∧
    (∀ x, u 0 x ≤ 1) ∧ (∀ t, u t 0 = 0 ∧ u t Real.pi = 0) ∧
    1 < u 1 (Real.pi / 2) :=
  backward_heat_violates_wmp zero_lt_one

example (t x : ℝ) :
    let v : ℝ → ℝ → ℝ := fun s y ↦ y ^ 2 + 2 * s
    deriv (fun s ↦ v s x) t - deriv (deriv (fun y ↦ v t y)) x = 0 ∧ v 0 x = x ^ 2 :=
  heat1D_unbounded_quadratic_solution t x
