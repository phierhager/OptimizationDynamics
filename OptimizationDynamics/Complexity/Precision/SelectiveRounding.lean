/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selective edge-rounding budgets

Only edges whose scaled lengths are not integral contribute to a floor-error
budget. These elementary finite-sum bounds apply to a supplied polygon
witness; they make no assertion about convex-path enumeration or its runtime.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.Precision.SelectiveRounding

/-- An exceptional set bounds the total fractional part when all other
values are supplied as exact integers. -/
@[folklore]
theorem sum_fract_le_card {ι : Type*}
    (s bad : Finset ι) (x : ι → ℝ) (hbad : bad ⊆ s)
    (hexact : ∀ i ∈ s, i ∉ bad → ∃ z : ℤ, x i = z) :
    ∑ i ∈ s, Int.fract (x i) ≤ (bad.card : ℝ) := by
  classical
  have hs : ∑ i ∈ s, Int.fract (x i) = ∑ i ∈ bad, Int.fract (x i) := by
    symm
    apply Finset.sum_subset hbad
    intro i his hin
    obtain ⟨z, hz⟩ := hexact i his hin
    simp [hz]
  rw [hs]
  calc
    _ ≤ ∑ _i ∈ bad, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (Int.fract_lt_one (x i)).le
    _ = _ := by simp

/-- A half-perimeter floor certificate charges only its nonexact edges.
Exactness outside the exceptional set is an explicit hypothesis. -/
@[main_result, folklore]
theorem half_sum_floor_error_le {ι : Type*}
    (s bad : Finset ι) (length : ι → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (hbad : bad ⊆ s)
    (hexact : ∀ i ∈ s, i ∉ bad → ∃ z : ℤ, scale * length i = z) :
    0 ≤ (∑ i ∈ s, length i) / 2 -
      (∑ i ∈ s, (⌊scale * length i⌋ : ℝ)) / (2 * scale) ∧
    (∑ i ∈ s, length i) / 2 -
      (∑ i ∈ s, (⌊scale * length i⌋ : ℝ)) / (2 * scale) ≤
        (bad.card : ℝ) / (2 * scale) := by
  classical
  have heq : (∑ i ∈ s, length i) / 2 -
      (∑ i ∈ s, (⌊scale * length i⌋ : ℝ)) / (2 * scale) =
      (∑ i ∈ s, Int.fract (scale * length i)) / (2 * scale) := by
    simp_rw [Int.fract]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [heq]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Int.fract_nonneg _) (by positivity)
  · exact div_le_div_of_nonneg_right (sum_fract_le_card s bad _ hbad hexact) (by positivity)

end OptimizationDynamics.Precision.SelectiveRounding
