/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact rounding loss for rational directional weights

A positive rational partition of one, scaled just below a common denominator,
loses exactly one unit per weight except for the partition normalization.
This supplies the sharp capacity-precision witness for planar selection.
The floor tools are standard; the application is encoding-specific.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.Precision.DirectionalRounding

/-- A coefficient just below its integer common-denominator multiple. -/
@[folklore]
theorem floor_scaled {a : ℚ} (D j : ℤ) (ha : 0 < a) (ha' : a < 1)
    (hD : (D : ℚ) * a = j) : ⌊((D : ℚ) - 1) * a⌋ = j - 1 := by
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> nlinarith

/-- The exact total loss for any finite strictly positive rational partition.
The common-denominator numerators are supplied, not numerically inferred. -/
@[main_result, folklore]
theorem partition_floor {ι : Type*} [Fintype ι] (a : ι → ℚ) (j : ι → ℤ) (D : ℤ)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i < 1) (hsum : ∑ i, a i = 1)
    (hD : ∀ i, (D : ℚ) * a i = j i) :
    (∑ i, ⌊((D : ℚ) - 1) * a i⌋) = D - (Fintype.card ι : ℤ) := by
  have hj : (∑ i, j i) = D := by
    have hq : (∑ i, (j i : ℚ)) = D := by
      simp_rw [← hD]
      rw [← Finset.mul_sum, hsum, mul_one]
    exact_mod_cast hq
  simp_rw [floor_scaled D _ (ha _) (ha' _) (hD _)]
  rw [Finset.sum_sub_distrib, hj]
  simp

end OptimizationDynamics.Precision.DirectionalRounding
