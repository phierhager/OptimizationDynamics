/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Monotone

/-!
# Forward–backward with the identity resolvent

With unit step and forward field `F x = x`, the first iterate is the zero of the field.
The named trajectory satisfies the same update predicate as any deterministic recurrence.
-/

open Function OptimizationDynamics OptimizationDynamics.Splitting

example (x₀ : ℝ) :
    IsIteration (fun _ ↦ forwardBackwardStep 1 id id) x₀ (forwardBackwardIterate 1 id id x₀) :=
  isIteration_forwardBackwardIterate 1 id id x₀

example (x₀ : ℝ) (n : ℕ) : forwardBackwardIterate 1 id id x₀ (n + 1) = 0 := by
  change (forwardBackwardStep 1 id id)^[n + 1] x₀ = 0
  rw [iterate_succ_apply']
  simp [forwardBackwardStep]
