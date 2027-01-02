/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.GradientFlowRegularity
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Brezis gradient-flow smoothing and maximal monotone semigroups -/

open OptimizationDynamics.PDE.Parabolic.GradientFlowRegularity

example (u₀ : ℝ) :
    let u : ℝ → ℝ := fun t ↦ (if 0 ≤ u₀ then (1 : ℝ) else -1) * max (|u₀| - t) 0
    u 0 = u₀ ∧ ∀ t ≥ |u₀|, u t = 0 :=
  tv1D_finite_time_extinction u₀

example {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (u₀ : ℝ) :
    |(-lam * Real.exp (-lam * t) * u₀)| ≤ |u₀| / t :=
  heat1D_mode_smoothing hlam ht u₀

example :
    ¬ ∃ C : ℝ, ∀ t > 0,
      Real.sqrt ((-Real.sin t * 1 + Real.cos t * 0) ^ 2 +
        (-(Real.cos t * 1 + Real.sin t * 0)) ^ 2) ≤ C / t := by
  simpa only [skewRotation, Prod.fst_neg, Prod.snd_neg, neg_neg] using
    (skewRotation_maximal_monotone_no_smoothing (1, 0) (by simp)).2.2.2.2
