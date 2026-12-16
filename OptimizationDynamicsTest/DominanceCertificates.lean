/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Certificates.Dominance
public import OptimizationDynamics.Geometry.MeanWidth.CoordinateBudget
import Mathlib.Tactic.NormNum

/-! Generic label-cover induction and coordinate-budget regressions. -/

public section

namespace OptimizationDynamicsTest.DominanceCertificates

open OptimizationDynamics

example : Dominance.Covers
    (Dominance.advance 9 3 false 2 ⟨2, false, 8⟩)
    (Dominance.advance 9 3 false 2 ⟨4, true, 7⟩) := by
  apply Dominance.Covers.advance
  norm_num [Dominance.Covers]

example (start finish : ℕ) (hpath : Relation.ReflTransGen (fun a b : ℕ ↦ b = a + 1)
    start finish) : ∃ b : ℕ, True ∧ finish ≤ b := by
  apply Dominance.reachable_cover (fun a b : ℕ ↦ b = a + 1) (fun _ ↦ True)
    (fun a b ↦ a ≤ b) (start := start) (finish := finish) _ _ hpath
  · exact ⟨start, trivial, le_rfl⟩
  · intro a a' b hstep _ hcover
    exact ⟨b + 1, trivial, hstep ▸ Nat.add_le_add_right hcover 1⟩

example : (1 + (1 / 32 : ℝ) + 1 / 64) - (1 - 1 / 64) ≤ 1 / 16 := by
  exact MeanWidthBudget.coordinate_interval_width 1 (1 / 64) (1 / 32) (1 / 16)
    (by norm_num)

end OptimizationDynamicsTest.DominanceCertificates
