/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card

/-!
# Strict upper error endpoints for nonempty exceptional sets

A nonempty finite sum of fractional parts is strictly smaller than its
cardinality. Consequently equality between a first cost's nonexact upper
endpoint and a competitor's lower endpoint can still certify strict order.
This is classical finite-sum and directed-rounding reasoning.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.Precision.SelectiveRounding

/-- A nonempty exceptional set gives a strict total floor-error endpoint.
The set may overapproximate the indices with nonzero fractional parts. -/
@[main_result, folklore]
theorem sum_fract_lt_card {ι : Type*}
    (s bad : Finset ι) (x : ι → ℝ) (hbad : bad ⊆ s) (hne : bad.Nonempty)
    (hexact : ∀ i ∈ s, i ∉ bad → ∃ z : ℤ, x i = z) :
    ∑ i ∈ s, Int.fract (x i) < (bad.card : ℝ) := by
  classical
  have heq : ∑ i ∈ s, Int.fract (x i) = ∑ i ∈ bad, Int.fract (x i) := by
    symm
    apply Finset.sum_subset hbad
    intro i his hin
    obtain ⟨z, hz⟩ := hexact i his hin
    simp [hz]
  rw [heq]
  calc
    _ < ∑ _i ∈ bad, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact (Int.fract_lt_one (x i)).le
      · obtain ⟨i, hi⟩ := hne
        exact ⟨i, hi, Int.fract_lt_one (x i)⟩
    _ = _ := by simp

end OptimizationDynamics.Precision.SelectiveRounding
