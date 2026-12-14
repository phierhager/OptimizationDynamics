/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Linear-span first-order oracles

A method can choose new points using arbitrary coefficients determined from
all past oracle responses, including function values. Its next query must lie
in the span of the observed gradients, starting at zero. This condition is a
restriction on a realized trace of queries for the supplied gradient field.
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear-span restriction on an origin-started first-order trajectory. -/
def IsLinearSpanTrajectory (G : E → E) (x : ℕ → E) : Prop :=
  x 0 = 0 ∧ ∀ n, x (n + 1) ∈ Submodule.span ℝ {g | ∃ k ≤ n, g = G (x k)}

/-- If each query exposes at most the next subspace of a nested chain, so does every trajectory
    obeying the linear-span restriction. -/
theorem IsLinearSpanTrajectory.mem_submodule {G : E → E} {x : ℕ → E}
    (hx : IsLinearSpanTrajectory G x) {S : ℕ → Submodule ℝ E} (hS : Monotone S)
    (hG : ∀ n ⦃z⦄, z ∈ S n → G z ∈ S (n + 1)) (n : ℕ) : x n ∈ S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hx.1]; exact (S 0).zero_mem
    | succ n =>
      refine (Submodule.span_le.mpr ?_) (hx.2 n)
      rintro _ ⟨k, hk, rfl⟩
      exact hS (Nat.succ_le_succ hk) (hG k (ih k (Nat.lt_succ_of_le hk)))

end OptimizationDynamics
