/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.ToDual
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Exact interval thresholds at arbitrary integer scales

For the roots of x²+1 and x²+4, half-open independent intervals first
separate exactly when 2t>x. This extends the power-of-two fixture to every
natural magnitude and every positive integer scale. Classical integer-root
inequalities prove the characterization. Squared-norm comparison bypasses
the interval restriction; no unrestricted precision lower bound is asserted.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.RootIntervalOrder

private theorem bounded_scale_gap_iff (x t : ℕ) (ht : 1 ≤ t) (htx : t ≤ x) :
    Nat.sqrt ((x * x + 1) * (t * t)) + 1 ≤ Nat.sqrt ((x * x + 4) * (t * t)) ↔
      x < 2 * t := by
  have hmul : t * t ≤ x * t := Nat.mul_le_mul_right t htx
  have hfirst : Nat.sqrt ((x * x + 1) * (t * t)) = x * t := by
    symm
    apply Nat.eq_sqrt.mpr
    constructor <;> nlinarith
  rw [hfirst, Nat.le_sqrt]
  constructor
  · intro h
    by_contra hnot
    have hx : 2 * t ≤ x := Nat.le_of_not_gt hnot
    have hxt := Nat.mul_le_mul_right t hx
    nlinarith
  · intro h
    have hx : x + 1 ≤ 2 * t := h
    have hxt := Nat.mul_le_mul_right t hx
    nlinarith

/-- Exact threshold for independent half-open root intervals, at every
positive integer scale. Both the boundary and the unbounded-scale case occur. -/
@[main_result, folklore]
theorem halfopen_gap_iff (x t : ℕ) (ht : 1 ≤ t) :
    Nat.sqrt ((x * x + 1) * (t * t)) + 1 ≤ Nat.sqrt ((x * x + 4) * (t * t)) ↔
      x < 2 * t := by
  by_cases htx : t ≤ x
  · exact bounded_scale_gap_iff x t ht htx
  · have hxt : x + 1 ≤ t := Nat.lt_of_not_ge htx
    have hsq : x * x + 1 ≤ t * t := by nlinarith
    have hscaled := Nat.mul_le_mul_right (t * t) hsq
    have hn : Nat.sqrt ((x * x + 1) * (t * t)) ≤ t * t := by
      calc
        _ ≤ Nat.sqrt ((t * t) * (t * t)) := Nat.sqrt_le_sqrt hscaled
        _ = _ := Nat.sqrt_eq (t * t)
    constructor
    · intro _
      omega
    · intro _
      apply Nat.le_sqrt.mpr
      have hb := Nat.sqrt_le ((x * x + 1) * (t * t))
      nlinarith

/-- Every natural magnitude in one dyadic band has the same first dyadic
half-open gap. No upper bound on the queried precision p is required. -/
@[main_result, folklore]
theorem dyadic_band_gap_iff (x H p : ℕ) (hlower : 2 ^ H ≤ x)
    (hupper : x < 2 ^ (H + 1)) :
    Nat.sqrt ((x * x + 1) * ((2 ^ p) * (2 ^ p))) + 1 ≤
      Nat.sqrt ((x * x + 4) * ((2 ^ p) * (2 ^ p))) ↔ H ≤ p := by
  rw [halfopen_gap_iff x (2 ^ p) (by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le p))]
  constructor
  · intro h
    by_contra hnot
    have hp : p + 1 ≤ H := Nat.lt_of_not_ge hnot
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    have hsmall : 2 * 2 ^ p ≤ x := by
      rw [← Nat.pow_succ']
      exact hpow.trans hlower
    omega
  · intro h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right h 1)
    calc
      x < 2 ^ (H + 1) := hupper
      _ ≤ 2 ^ (p + 1) := hpow
      _ = 2 * 2 ^ p := by rw [Nat.pow_succ']

end OptimizationDynamics.Precision.RootIntervalOrder
