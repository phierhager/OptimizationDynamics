/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.LowerBound.Nonconvex.ZeroChain

/-!
# Regression tests for the nonconvex first-order zero-chain lower bound (`6.21`)

Exercises `zeroChainPsi`, `zeroChainPhi`, `nonconvexZeroChain`, `nonconvexZeroChainGrad`, and
`nonconvexZeroChain_first_order_lower_bound`.
-/

open OptimizationDynamics

section NonconvexZeroChainTests

theorem ex_zeroChain_lower_bound :
    let T := Nat.floor ((46400 : ℝ) * 1 / (46400 * 1 ^ 2))
    ∃ (f : EuclideanSpace ℝ (Fin T) → ℝ)
      (g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)),
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith (Real.toNNReal 1) g ∧
      (∀ z, f 0 - f z ≤ 46400) ∧
      ∀ {x : ℕ → EuclideanSpace ℝ (Fin T)},
        IsLinearSpanTrajectory g x → ∀ n < T, 1 ≤ ‖g (x n)‖ :=
  nonconvexZeroChain_first_order_lower_bound (Δ := 46400) (L := 1) (ε := 1)
    (by norm_num) one_pos one_pos (by norm_num)

theorem ex_zeroChain_constant_trajectory_bound :
    let T := Nat.floor ((46400 : ℝ) * 1 / (46400 * 1 ^ 2))
    ∃ (g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)),
      LipschitzWith (Real.toNNReal 1) g ∧ 1 ≤ ‖g 0‖ := by
  intro T
  obtain ⟨f, g, _, hLip, _, hlb⟩ :=
    nonconvexZeroChain_first_order_lower_bound (Δ := 46400) (L := 1) (ε := 1)
      (by norm_num) one_pos one_pos (by norm_num)
  have htraj : IsLinearSpanTrajectory g (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin T))) :=
    ⟨rfl, fun _ ↦ Submodule.zero_mem _⟩
  exact ⟨g, hLip, hlb htraj 0 (by norm_num [T])⟩

theorem ex_zeroChain_vanishing :
    zeroChainPsi 0 = 0 ∧ zeroChainPhi 0 = 1 := by
  constructor <;> simp [zeroChainPsi, zeroChainPhi]

end NonconvexZeroChainTests
