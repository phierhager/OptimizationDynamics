/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.RootIntervalOrder

/-!
# Integer-scale boundary, large scales and a complete dyadic band
-/

open OptimizationDynamics.Precision.RootIntervalOrder

example : ¬ (Nat.sqrt ((18 * 18 + 1) * (9 * 9)) + 1 ≤
    Nat.sqrt ((18 * 18 + 4) * (9 * 9))) := by
  rw [halfopen_gap_iff 18 9 (by decide)]
  decide

example : Nat.sqrt ((18 * 18 + 1) * (10 * 10)) + 1 ≤
    Nat.sqrt ((18 * 18 + 4) * (10 * 10)) := by
  exact (halfopen_gap_iff 18 10 (by decide)).mpr (by decide)

example : Nat.sqrt ((18 * 18 + 1) * (19 * 19)) + 1 ≤
    Nat.sqrt ((18 * 18 + 4) * (19 * 19)) := by
  exact (halfopen_gap_iff 18 19 (by decide)).mpr (by decide)

example (p : ℕ) :
    Nat.sqrt ((23 * 23 + 1) * ((2 ^ p) * (2 ^ p))) + 1 ≤
      Nat.sqrt ((23 * 23 + 4) * ((2 ^ p) * (2 ^ p))) ↔ 4 ≤ p := by
  exact dyadic_band_gap_iff 23 4 p (by decide) (by decide)
