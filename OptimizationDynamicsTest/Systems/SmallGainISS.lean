/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Systems.SmallGainISS
import OptimizationDynamics.Meta.Provenance

/-! # Tests for nonlinear ISS small-gain theorems (`SmallGainISS`) -/

open Filter Topology OptimizationDynamics.Systems.SmallGainISS

example :
    ∀ s > 0, (1 / 2 : ℝ) * s < s :=
  fun _ hs ↦ by linarith

example :
    let lam : ℝ := Real.sqrt (2 * 2) - 1
    let x₁ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.exp (lam * t)
    let x₂ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.exp (lam * t)
    0 < lam ∧
    (∀ t, HasDerivAt x₁ (-x₁ t + 2 * x₂ t) t ∧ HasDerivAt x₂ (-x₂ t + 2 * x₁ t) t) ∧
    Tendsto x₁ atTop atTop ∧ Tendsto x₂ atTop atTop :=
  linear_small_gain_supercritical_blowup (γ₁ := 2) (γ₂ := 2) (by norm_num) (by norm_num)
    (by norm_num)

example {s₁ s₂ b₁ b₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hb₂ : 0 ≤ b₂)
    (h1 : s₁ ≤ max b₁ (Real.sqrt s₂)) (h2 : s₂ ≤ max b₂ s₁) :
    s₁ ≤ max 1 (max b₁ (Real.sqrt b₂)) :=
  nonlinear_sqrt_small_gain hs₁ hs₂ hb₂ h1 h2

example :
    let x₁ : ℝ → ℝ := fun _ ↦ (2 : ℝ)
    let x₂ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    (∀ t, HasDerivAt x₁ (-x₁ t + 2 * x₂ t) t ∧ HasDerivAt x₂ (-x₂ t + (1 / 2) * x₁ t) t) ∧
    (∀ t, x₂ t = 1) :=
  linear_small_gain_critical_fails_gas (by norm_num)
