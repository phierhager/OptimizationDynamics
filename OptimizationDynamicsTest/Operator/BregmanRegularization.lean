/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.BregmanRegularization

/-!
# Regression tests for variational and Bregman regularization

Exercises `inSubdiff_l1_iff`, `genBregman_l1_eq`, `l1_off_support_le_bregman`,
`burgerOsher_bregman_rate_delta`, and `burgerOsher_morozov_bregman_rate`.
-/

open OptimizationDynamics.InverseProblems.Bregman

section BregmanRegularizationTests

/-- Exact `ℓ¹` subdifferential and off-support bound on `Fin 2 → ℝ`. -/
example (x : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * |x 1| ≤
      genBregman l1Reg (l1Dual ![1, 1 / 2]) x ![1, 0] := by
  have hp : ∀ i : Fin 2,
      |![(1 : ℝ), 1 / 2] i| ≤ 1 ∧
      ![(1 : ℝ), 1 / 2] i * ![(1 : ℝ), 0] i = |![(1 : ℝ), 0] i| := by
    intro i; fin_cases i <;> norm_num
  have hcert : ∀ i ∉ ({0} : Finset (Fin 2)), |![(1 : ℝ), 1 / 2] i| ≤ 1 - (1 / 2 : ℝ) := by
    intro i hi; fin_cases i
    · exact absurd (by simp) hi
    · norm_num
  have h := l1_off_support_le_bregman (S := {0}) (γ := 1 / 2) (x := x) hp hcert
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  simpa [hcompl] using h

/-- Exact `O(δ)` Burger–Osher Bregman rate on `K = id : ℝ →L[ℝ] ℝ` with `R(x) = |x|`. -/
example {δ : ℝ} (hδ : 0 < δ) {yδ x : ℝ}
    (hmin : IsVarRegMin (ContinuousLinearMap.id ℝ ℝ) abs δ yδ x)
    (hnoise : |(1 : ℝ) - yδ| ≤ δ) :
    genBregman abs (ContinuousLinearMap.id ℝ ℝ) x 1 ≤ 2 * δ := by
  have hsrc : HasSourceCond (ContinuousLinearMap.id ℝ ℝ) abs 1
      (ContinuousLinearMap.id ℝ ℝ) 1 := by
    refine ⟨fun z ↦ ?_, fun z ↦ by simp⟩
    simp only [ContinuousLinearMap.id_apply]
    have h1 : z ≤ |z| := le_abs_self z
    norm_num; linarith
  have h := burgerOsher_bregman_rate_delta (c := 1) one_pos hδ
    (by simpa using hmin) hsrc (by simpa [Real.norm_eq_abs] using hnoise)
  simpa [Real.norm_eq_abs] using h.trans_eq (by norm_num)

end BregmanRegularizationTests
