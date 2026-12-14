/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Defs

/-!
# Halpern iteration

The anchor is held fixed and receives weight `α n` in the update. The remaining
weight is given to the image of the current point under the map `T`.

## References

* [halpern1967]
* [wittmann1992]
-/

@[expose] public section

namespace OptimizationDynamics

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Halpern's anchored iteration of `T`, starting from the anchor `u`. -/
def halpern (T : H → H) (α : ℕ → ℝ) (u : H) : ℕ → H
  | 0 => u
  | n + 1 => α n • u + (1 - α n) • T (halpern T α u n)

@[simp]
theorem halpern_zero (T : H → H) (α : ℕ → ℝ) (u : H) : halpern T α u 0 = u := rfl

theorem halpern_succ (T : H → H) (α : ℕ → ℝ) (u : H) (n : ℕ) :
    halpern T α u (n + 1) = α n • u + (1 - α n) • T (halpern T α u n) := rfl

end OptimizationDynamics
