/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.RunnerIsolation
import Mathlib.Tactic.NormNum

/-! The Pell runner-up can require arbitrarily many fractional decision bits. -/

public section

open OptimizationDynamics.Precision.RunnerIsolation

example : ¬ (Nat.sqrt ((99 * 99 - 1) * (128 * 128)) + 1 < 99 * 128) := by
  rw [ceil_sqrt_strict_gap_iff 99 128 (by norm_num) (by norm_num)]
  norm_num

example : Nat.sqrt ((99 * 99 - 1) * (256 * 256)) + 1 < 99 * 256 := by
  rw [ceil_sqrt_strict_gap_iff 99 256 (by norm_num) (by norm_num)]
  norm_num

example : 99 * 99 - 2 * 70 * 70 = (1 : ℤ) := by norm_num
