/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.ToDual
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend

/-!
# Exact precision threshold for a near-integer runner-up

A directed integer-root enclosure separates sqrt(x^2 - 1) from the integer
runner-up x exactly when its integer scale t is at least 2x. At t = 2^p this
is an exact fractional-bit threshold. Pell solutions x^2 - 2y^2 = 1 realize
the two competing distances by planar sites (y,y) and (x,0).

The arithmetic uses classical integer square-root and polynomial inequalities.
The optimization application is scoped to this directed gap certificate;
no precision lower bound for arbitrary exact comparison algorithms is asserted.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.RunnerIsolation

/-- The upper integer-root endpoint lies strictly below the runner-up exactly
at scales t >= 2x. This characterizes this interval-separation test. -/
@[main_result, folklore]
theorem ceil_sqrt_strict_gap_iff (x t : ℕ) (hx : 2 ≤ x) (ht : 1 ≤ t) :
    Nat.sqrt ((x * x - 1) * (t * t)) + 1 < x * t ↔ 2 * x ≤ t := by
  have hxx : 1 ≤ x * x := by nlinarith
  have hu : 2 ≤ x * t := by nlinarith
  have hpred : x * t - 1 + 1 = x * t := by omega
  have hn : (x * x - 1) * (t * t) + t * t = (x * t) * (x * t) := by
    calc
      _ = (x * x - 1 + 1) * (t * t) := by ring
      _ = (x * x) * (t * t) := by rw [Nat.sub_add_cancel hxx]
      _ = _ := by ring
  constructor
  · intro h
    have hs : Nat.sqrt ((x * x - 1) * (t * t)) < x * t - 1 := by omega
    have hb := Nat.sqrt_lt.mp hs
    by_contra hnot
    have he : t + 1 ≤ 2 * x := by omega
    have hp := Nat.mul_le_mul_right t he
    nlinarith
  · intro h
    have hp := Nat.mul_le_mul_right t h
    have hs := Nat.sqrt_le ((x * x - 1) * (t * t))
    by_contra hnot
    have hr : x * t - 1 ≤ Nat.sqrt ((x * x - 1) * (t * t)) := by omega
    have hh := Nat.mul_self_le_mul_self hr
    nlinarith

end OptimizationDynamics.Precision.RunnerIsolation
