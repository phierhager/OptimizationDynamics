/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.TransportDamping.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Stationary profiles for transport–damping

At a classical stationary slope, the floor-clamped Hamiltonian of a
vertical shift is exactly the damping gain times that shift.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

variable {A B μ s Ds : ℝ → ℝ} {x ℓ e : ℝ}

/-- The stationary equation determines the gap above the anchor. -/
theorem stationary_sub_anchor (hB : 0 < B x)
    (heq : A x * Ds x = B x * (s x - μ x)) :
    s x - μ x = A x * Ds x / B x := by
  apply (eq_div_iff hB.ne').2
  rw [mul_comm, ← heq]

/-- A stationary profile with nonnegative drift coefficient and slope is above the anchor. -/
theorem anchor_le_stationary (hB : 0 < B x) (hA : 0 ≤ A x) (hDs : 0 ≤ Ds x)
    (heq : A x * Ds x = B x * (s x - μ x)) : μ x ≤ s x :=
  sub_nonneg.mp (by rw [stationary_sub_anchor hB heq]; positivity)

/-- Shifting a stationary profile while preserving its slope leaves only the damping term. -/
theorem floorHamiltonian_stationary_add (hDs : 0 < Ds x) (hfloor : ℓ * B x ≤ Ds x)
    (heq : A x * Ds x = B x * (s x - μ x)) :
    floorHamiltonian ℓ A B μ x (s x + e) (Ds x) = B x * e / Ds x := by
  rw [floorHamiltonian_of_floor_le hfloor]
  field_simp
  nlinarith

end OptimizationDynamics.TransportDamping
