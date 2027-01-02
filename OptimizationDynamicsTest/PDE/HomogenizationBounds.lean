/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.HomogenizationBounds

/-!
# Regression tests for periodic homogenization bounds

Exercises `laminate_1d_exact_harmonic_mean` on a two-phase equal-volume laminate (`a = 1`, `a = 3`),
verifying the exact harmonic mean `3/2 ≤ 2` (arithmetic mean).
-/

open MeasureTheory OptimizationDynamics.PDE.Elliptic.Homogenization

section HomogenizationBoundsTests

/-- Two-phase equal-volume 1D laminate on `Bool` with conductivities `1` and `3`:
harmonic mean `a* = 3/2 ≤ 2 = ⟨a⟩`. -/
example :
    let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false +
      (1 / 2 : ENNReal) • Measure.dirac true
    let a : Bool → ℝ := fun b ↦ if b then 3 else 1
    (∫ b, (a b)⁻¹ ∂μ)⁻¹ ≤ ∫ b, a b ∂μ := by
  intro μ a
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have h := (laminate_1d_exact_harmonic_mean μ (a := a) (α := 1) (β := 3)
    one_pos (by fun_prop) (fun b ↦ by cases b <;> norm_num [a])
    (fun b ↦ by cases b <;> norm_num [a]) 1).2.1
  exact h

end HomogenizationBoundsTests
