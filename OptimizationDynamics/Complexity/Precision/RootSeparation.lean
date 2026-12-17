/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Data.Nat.Notation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Two irrational runner-up intervals

For the sites (x,1),(x,2), x=2^H, independent integer-root intervals still
overlap at every dyadic precision below H. At H their endpoints first
touch, and the nonexact first upper endpoint certifies strict true order.

This uses classical integer-root inequalities. The bound concerns that
interval protocol: comparing squared norms orders these singletons directly.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.RootSeparation

private theorem identical_low_endpoints (x t k : ℕ) (hsmall : 2 * t ≤ x) (hk : k ≤ 4) :
    Nat.sqrt ((x * x + k) * (t * t)) = x * t := by
  have hmul := Nat.mul_le_mul_right (2 * t) hsmall
  have hkmul := Nat.mul_le_mul_right (t * t) hk
  have hbound : k * (t * t) ≤ x * t + x * t := by nlinarith
  calc
    _ = Nat.sqrt ((x * t) * (x * t) + k * (t * t)) := by congr 1; ring
    _ = x * t := Nat.sqrt_add_eq _ hbound

private theorem separated_at_intrinsic_scale (x : ℕ) (hx : 2 ≤ x) :
    Nat.sqrt ((x * x + 1) * (x * x)) = x * x ∧
      Nat.sqrt ((x * x + 4) * (x * x)) = x * x + 1 := by
  have hx2 : 4 ≤ x * x := by nlinarith
  constructor
  · symm
    apply Nat.eq_sqrt.mpr
    constructor <;> nlinarith
  · symm
    apply Nat.eq_sqrt.mpr
    constructor <;> nlinarith

/-- Up to the intrinsic bit height H, the first non-strict endpoint gap
between these two irrational root intervals occurs exactly at p=H. -/
@[main_result, folklore]
theorem dyadic_halfopen_gap_iff (H p : ℕ) (hH : 1 ≤ H) (hp : p ≤ H) :
    Nat.sqrt ((((2 ^ H) * (2 ^ H)) + 1) * ((2 ^ p) * (2 ^ p))) + 1 ≤
      Nat.sqrt ((((2 ^ H) * (2 ^ H)) + 4) * ((2 ^ p) * (2 ^ p))) ↔ p = H := by
  have hx : 2 ≤ 2 ^ H := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hH
  by_cases heq : p = H
  · subst p
    obtain ⟨ha, hb⟩ := separated_at_intrinsic_scale (2 ^ H) hx
    simp [ha, hb]
  · have hlt : p < H := lt_of_le_of_ne hp heq
    have hsmall : 2 * 2 ^ p ≤ 2 ^ H := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hlt)
    rw [identical_low_endpoints _ _ 1 hsmall (by decide),
      identical_low_endpoints _ _ 4 hsmall (by decide)]
    omega

end OptimizationDynamics.Precision.RootSeparation
