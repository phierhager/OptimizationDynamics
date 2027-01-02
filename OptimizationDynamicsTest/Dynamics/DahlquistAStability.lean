/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.DahlquistAStability

/-!
# Regression tests for A-stability, L-stability, and Dahlquist's barriers

Exercises `theta_isAStable_iff`, `theta_isLStable_iff`, `pade12_isLStable`,
`bdf2_root_locus_nonneg`, and `stiff_contrast_1000`.
-/

open OptimizationDynamics.Dynamics.DahlquistAStability

section DahlquistAStabilityTests

/-- Backward Euler is L-stable; Crank–Nicolson is A-stable but NOT L-stable. -/
example :
    IsLStable (thetaStab 1) ∧
    IsAStable (thetaStab (1 / 2)) ∧
    ¬ IsLStable (thetaStab (1 / 2)) :=
  ⟨(theta_isLStable_iff (by norm_num) le_rfl).mpr rfl,
   (theta_isAStable_iff (by norm_num) (by norm_num)).mpr le_rfl,
   fun h ↦ by
     have := (theta_isLStable_iff (by norm_num) (by norm_num)).mp h
     norm_num at this⟩

/-- Subdiagonal Padé `(1, 2)` is L-stable. -/
example : IsLStable pade12 := pade12_isLStable

/-- BDF2 root locus attains `4` at `φ = π` and `0` at `φ = 0`. -/
example :
    (3 / 2 : ℝ) - 2 * Real.cos Real.pi + (1 / 2 : ℝ) * Real.cos (2 * Real.pi) = 4 ∧
    (3 / 2 : ℝ) - 2 * Real.cos 0 + (1 / 2 : ℝ) * Real.cos (2 * 0) = 0 := by
  have h1 := (bdf2_root_locus_nonneg Real.pi).1
  have h2 := (bdf2_root_locus_nonneg 0).1
  exact ⟨by rw [h1, Real.sin_pi_div_two]; norm_num, by rw [h2]; norm_num⟩

end DahlquistAStabilityTests
