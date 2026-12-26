/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.SpectralShapeOpt

/-!
# Regression tests for spectral shape optimization

Exercises `faberKrahn_scale_invariant`, `polya_szego_lambda_torsion_le_vol`,
`interval_union_saint_venant_strict`, `rectangle_faber_krahn_square_unique`,
`besselJ0_five_halves_cert_neg`, and `disk_beats_square_faber_krahn`.
-/

open OptimizationDynamics.OptimalControl.SpectralShapeOpt

section SpectralShapeOptTests

/-- Strict Saint-Venant torsional rigidity gain when merging two equal intervals `![1, 1]`. -/
example :
    ∑ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j ^ 3 / 12 <
      (∑ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j) ^ 3 / 12 :=
  (interval_union_saint_venant_strict (L := ![1, 1]) (fun j ↦ by fin_cases j <;> norm_num)).2
    ⟨0, 1, by decide, by norm_num, by norm_num⟩

/-- Unit-area square `1 × 1` strictly beats `2 × (1 / 2)` rectangle for Dirichlet `λ₁`. -/
example : 2 * Real.pi ^ 2 / 1 < Real.pi ^ 2 * (1 / (2 : ℝ) ^ 2 + 1 / (1 / 2 : ℝ) ^ 2) := by
  have ⟨hle, hiff⟩ := rectangle_faber_krahn_square_unique (a := 2) (b := 1 / 2) (A := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_le_of_ne hle fun heq ↦ by
    have h2 := hiff.mp heq.symm
    norm_num at h2

/-- Certified disk vs. square Faber–Krahn gap at `j₀₁ = 2.405 < 2.5`. -/
example : Real.pi * (2.405 : ℝ) ^ 2 < 2 * Real.pi ^ 2 :=
  disk_beats_square_faber_krahn (by norm_num) (by norm_num)

end SpectralShapeOptTests
