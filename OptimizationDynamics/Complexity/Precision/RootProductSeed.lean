/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.ToDual

/-!
# Exact transfer of a shared root through known-square norm factors

An already classified integer norm factor can reuse the integer part of a
shared scalar root. The exact threshold accounts for both the coefficient
and the requested output scale. This is classical integer-root arithmetic;
no new general square-root algorithm or unrestricted complexity bound follows.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.RootProductSeed

/-- A known-square coefficient needs no scaled-root correction exactly when
its amplified remainder fits below the next integer-square boundary. Zero
coefficients and zero scales are included. -/
@[main_result, folklore]
theorem scaled_product_floor_iff (k s d t : ℕ) :
    Nat.sqrt ((k * k) * (s * s + d) * (t * t)) = k * s * t ↔
      k * d * t ≤ 2 * s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  let a := k * s * t
  let e := k * k * d * t * t
  have hn : (k * k) * (s * s + d) * (t * t) = a * a + e := by
    dsimp [a, e]
    ring
  change Nat.sqrt ((k * k) * (s * s + d) * (t * t)) = a ↔ _
  rw [hn, eq_comm, Nat.eq_sqrt]
  have hnext : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
  constructor
  · rintro ⟨_, hhi⟩
    rw [hnext] at hhi
    have hrem : e ≤ 2 * a := by omega
    have hfactor : (k * t) * (k * d * t) ≤ (k * t) * (2 * s) := by
      dsimp [a, e] at hrem
      convert hrem using 1 <;> ring
    by_contra hnot
    have hlt : 2 * s < k * d * t := Nat.lt_of_not_ge hnot
    have hbad := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hk ht)
    omega
  · intro h
    have hfactor := Nat.mul_le_mul_left (k * t) h
    have hrem : e ≤ 2 * a := by
      dsimp [a, e]
      convert hfactor using 1 <;> ring
    constructor
    · omega
    · rw [hnext]
      omega

end OptimizationDynamics.Precision.RootProductSeed
