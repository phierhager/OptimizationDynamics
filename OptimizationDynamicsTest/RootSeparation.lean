/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.Precision.RootSeparation

/-! The first half-open separation and all smaller dyadic precisions. -/

open OptimizationDynamics.Precision.RootSeparation

example (H p : ℕ) (hH : 1 ≤ H) (hp : p < H) :
    ¬ (Nat.sqrt ((((2 ^ H) * (2 ^ H)) + 1) * ((2 ^ p) * (2 ^ p))) + 1 ≤
      Nat.sqrt ((((2 ^ H) * (2 ^ H)) + 4) * ((2 ^ p) * (2 ^ p)))) := by
  intro h
  exact (Nat.ne_of_lt hp) ((dyadic_halfopen_gap_iff H p hH (Nat.le_of_lt hp)).mp h)

example (H : ℕ) (hH : 1 ≤ H) :
    Nat.sqrt ((((2 ^ H) * (2 ^ H)) + 1) * ((2 ^ H) * (2 ^ H))) + 1 ≤
      Nat.sqrt ((((2 ^ H) * (2 ^ H)) + 4) * ((2 ^ H) * (2 ^ H))) :=
  (dyadic_halfopen_gap_iff H H hH le_rfl).mpr rfl
