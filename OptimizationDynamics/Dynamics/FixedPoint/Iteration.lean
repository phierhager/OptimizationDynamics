/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Logic.Function.Iterate

/-!
# Deterministic iterations

A trajectory specifies its initial state and its update at each time. For a constant step map
it is the ordinary `Function.iterate` sequence.
-/

@[expose] public section

namespace OptimizationDynamics

variable {X : Type*}

/-- A trajectory with initial state `x₀` and time-indexed step map `step`. -/
structure IsIteration (step : ℕ → X → X) (x₀ : X) (x : ℕ → X) : Prop where
  /-- The first iterate is the initial state. -/
  zero : x 0 = x₀
  /-- The supplied step map sends each iterate to the next one. -/
  succ (n : ℕ) : x (n + 1) = step n (x n)

open Function

/-- The iteration of a constant map is a trajectory for that map. -/
theorem IsIteration.iterate (T : X → X) (x₀ : X) :
    IsIteration (fun _ ↦ T) x₀ (fun n ↦ T^[n] x₀) :=
  ⟨iterate_zero_apply T x₀, fun n ↦ iterate_succ_apply' T n x₀⟩

/-- A trajectory of a constant map equals its iterates. -/
theorem IsIteration.eq_iterate {T : X → X} {x₀ : X} {x : ℕ → X}
    (h : IsIteration (fun _ ↦ T) x₀ x) (n : ℕ) : x n = T^[n] x₀ := by
  induction n with
  | zero => exact h.zero
  | succ n ih => rw [h.succ, ih, iterate_succ_apply']

end OptimizationDynamics
