/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.SelectiveRounding
import OptimizationDynamics.Geometry.MeanWidth.IntegralPlacements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend

/-! Arithmetic edge budgets and exact integral-distance witnesses. -/

open scoped BigOperators

open OptimizationDynamics.MeanWidth.IntegralPlacements
open OptimizationDynamics.Precision.SelectiveRounding

-- The Gaussian-square points (-7,24) and (-25,0) stay exact at every dyadic scale.
example (p : ℕ) :
    ⌊(2 : ℝ) ^ p * Real.sqrt ((18 : ℝ) ^ 2 + 24 ^ 2)⌋ = (2 : ℤ) ^ p * 30 := by
  convert integer_chord_floor 3 4 0 5 ((2 : ℤ) ^ p) (by norm_num) using 1 <;> norm_num

-- Empty exceptional sets certify zero rounding error, with integer heights retained.
example {ι : Type*} (s : Finset ι) (length : ι → ℤ) (scale : ℕ) (hscale : 0 < scale) :
    (∑ i ∈ s, (length i : ℝ)) / 2 -
      (∑ i ∈ s, (⌊(scale : ℝ) * length i⌋ : ℝ)) / (2 * scale) = 0 := by
  have hr : (0 : ℝ) < scale := by exact_mod_cast hscale
  have h := half_sum_floor_error_le s ∅ (fun i ↦ (length i : ℝ)) scale hr
    (Finset.empty_subset s) (by
      intro i _ _
      exact ⟨(scale : ℤ) * length i, by simp⟩)
  exact le_antisymm (by simpa using h.2) h.1

-- An irrational edge may need refinement; exact neighboring edges add no error budget.
example : (1 + Real.sqrt 2) / 2 - 1 ≤ (1 : ℝ) / 2 := by
  have h := half_sum_floor_error_le (Finset.univ : Finset (Fin 2)) {1}
    (fun i ↦ if i = 0 then (1 : ℝ) else Real.sqrt 2) 1 (by norm_num)
    (by simp) (by
      intro i _ hi
      have : i = 0 := by fin_cases i <;> simp_all
      exact ⟨1, by simp [this]⟩)
  have hsqrt : ⌊Real.sqrt (2 : ℝ)⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num
  norm_num [Fin.sum_univ_two, hsqrt] at h
  linarith [h.2]
