/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.RootProductSeed

/-!
# Shared-root transfer at the exact boundary and beyond it
-/

open OptimizationDynamics.Precision.RootProductSeed

example : Nat.sqrt ((2 * 2) * (8 * 8 + 1) * (8 * 8)) = 2 * 8 * 8 := by
  exact (scaled_product_floor_iff 2 8 1 8).mpr (by decide)

example : ¬ (Nat.sqrt ((2 * 2) * (8 * 8 + 1) * (9 * 9)) = 2 * 8 * 9) := by
  rw [scaled_product_floor_iff]
  decide

example (s d t : ℕ) : Nat.sqrt ((0 * 0) * (s * s + d) * (t * t)) = 0 * s * t := by
  exact (scaled_product_floor_iff 0 s d t).mpr (by simp)
