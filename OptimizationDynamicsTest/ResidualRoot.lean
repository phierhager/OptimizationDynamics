/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.ResidualRoot
import Mathlib.Tactic.NormNum

/-!
# Residual certificates: zero scale, corrected estimates and a failed shortcut
-/

open OptimizationDynamics.Precision.ResidualRoot

example : 0 * 0 + 0 = Nat.sqrt ((0 * 0 + 4) * (0 * 0)) := by
  exact (residual_iff 0 4 0 0).mpr (by decide)

example : 10 * 16 + correction 10 4 16 = Nat.sqrt ((10 * 10 + 4) * (16 * 16)) := by
  apply single_correction <;> decide

-- A wide bracket can need several corrections, so the fast rule is not universal.
example : ¬ (1 * 16 + correction 1 2 16 = Nat.sqrt ((1 * 1 + 2) * (16 * 16))) := by
  intro h
  have hs := (residual_iff 1 2 16 (correction 1 2 16)).mp h
  norm_num [correction] at hs

example (H r d u : ℕ) (hH : 9 ≤ H) (hl : 2 ^ H ≤ r) (hu : r < 2 * 2 ^ H)
    (hd : d ≤ 4)
    (h : r * (512 * 2 ^ H) + u =
      Nat.sqrt ((r * r + d) * ((512 * 2 ^ H) * (512 * 2 ^ H)))) :
    2 * H + 10 ≤ Nat.size (r * (512 * 2 ^ H) + u) ∧
      (∀ j ≤ 1025, Nat.size (j * (2 * r * (512 * 2 ^ H) + j)) ≤ 2 * H + 22) := by
  obtain ⟨_, hc, ho, _⟩ := near_square_bit_envelope H r d u hH hl hu hd h
  exact ⟨ho, hc⟩
