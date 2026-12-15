/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Order bounds for monotone contractions

Subsolutions and supersolutions bound the fixed point of a monotone contraction. This combines
mathlib's Banach theorem with closedness of the order and is independent of decision problems.
-/

public section

open Filter Function

namespace ContractingWith

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Preorder X] [OrderClosedTopology X] {q : NNReal} {T : X → X}

/-- A subsolution of a monotone contraction lies below its fixed point. -/
theorem le_fixedPoint_of_le (hT : ContractingWith q T) (hmono : Monotone T) {x : X}
    (hx : x ≤ T x) : x ≤ hT.fixedPoint T := by
  apply ge_of_tendsto (hT.tendsto_iterate_fixedPoint x)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact hx.trans (hmono ih)

/-- A supersolution of a monotone contraction lies above its fixed point. -/
theorem fixedPoint_le_of_le (hT : ContractingWith q T) (hmono : Monotone T) {x : X}
    (hx : T x ≤ x) : hT.fixedPoint T ≤ x := by
  apply le_of_tendsto (hT.tendsto_iterate_fixedPoint x)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (hmono ih).trans hx

end ContractingWith
