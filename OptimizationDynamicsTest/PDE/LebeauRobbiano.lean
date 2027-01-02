/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.LebeauRobbiano
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Lebeau–Robbiano spectral inequality and Miller observability (`LebeauRobbiano`) -/

open OptimizationDynamics.PDE.Parabolic.LebeauRobbiano

example :
    let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    let lam : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2
    HasSpectralInequality e lam (heatObsWeightOp lam) 1 2 (1 / 2 : ℝ) :=
  heat1D_weighted_hasSpectralInequality

example : 1 < Real.exp (-2 * (1 : ℝ) * 5) * Real.exp (4 * 5) :=
  lebeauRobbiano_gamma_one_no_damping (C₁ := 4) (T := 1) (Λ := 5) (by norm_num) (by norm_num)

example : ∃ Λ : ℝ, 0 < Λ ∧ (1000 : ℝ) < Real.exp (-2 * (1 : ℝ) * Λ) * Real.exp (4 * Λ) :=
  lebeauRobbiano_gamma_one_blowup (C₁ := 4) (T := 1) (by norm_num) 1000
