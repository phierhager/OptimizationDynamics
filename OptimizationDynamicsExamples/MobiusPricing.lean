/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Allocation.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Allocation examples with uniform types

These compact instances use the allocation payoff in the companion manuscript
[bichler2026], Proposition 2.3 and Table 1. They include two-agent first-price
procurement and homogeneous-good price competition, two-unit pay-as-bid
procurement, and two ranked slots with different exposure weights.
-/

public section

namespace OptimizationDynamicsExamples.MobiusPricing

open Set OptimizationDynamics.Game.MobiusPricing

/-- Two bidders with uniform costs. Each type wins when the other type has higher cost. -/
theorem firstPriceProcurement :
    IsMobiusPricingGame (allocationPayoff 1 id (fun c ↦ 1 - c))
      (fun c ↦ 1 - c) (fun _ ↦ 1) id := by
  simpa only [one_mul] using
    (allocationPayoff_isMobius (κ := 1) (m := id) (Q := fun c ↦ 1 - c) (q := fun _ ↦ 1)
      (fun c _ ↦ (hasDerivAt_id c).const_sub 1))

/-- The probability of winning one of two units against two uniform rivals is `1 − c²`. -/
theorem twoUnitPayAsBid :
    IsMobiusPricingGame (allocationPayoff 1 id (fun c ↦ 1 - c ^ 2))
      (fun c ↦ 1 - c ^ 2) (fun c ↦ 2 * c) id := by
  simpa only [one_mul] using
    (allocationPayoff_isMobius (κ := 1) (m := id) (Q := fun c ↦ 1 - c ^ 2)
      (q := fun c ↦ 2 * c) (fun c _ ↦ by
        have h := ((hasDerivAt_id' c).pow 2).const_sub (1 : ℝ)
        exact h.congr_deriv (by norm_num)))

/-- With two uniform rivals the two ranked slots have weights one and one third. -/
theorem twoRankAllocation :
    IsMobiusPricingGame
      (allocationPayoff 1 id (fun c ↦ (1 - c) ^ 2 + 2 / 3 * c * (1 - c)))
      (fun c ↦ (1 - c) ^ 2 + 2 / 3 * c * (1 - c)) (fun c ↦ 4 / 3 - 2 / 3 * c) id := by
  simpa only [one_mul] using
    (allocationPayoff_isMobius (κ := 1) (m := id)
      (Q := fun c ↦ (1 - c) ^ 2 + 2 / 3 * c * (1 - c))
      (q := fun c ↦ 4 / 3 - 2 / 3 * c) (fun c _ ↦ by
        have h₁ := (hasDerivAt_id c).const_sub 1
        have h₂ := (hasDerivAt_id c).const_mul (2 / 3 : ℝ)
        refine ((h₁.pow 2).add (h₂.mul h₁)).congr_deriv ?_
        simp
        ring))

/-- With inelastic demand `D` and two uniform cost types, the same allocation rule
applies to homogeneous-good price competition, with profit scaled by demand. -/
theorem homogeneousBertrand (D : ℝ) :
    IsMobiusPricingGame (allocationPayoff D id (fun c ↦ 1 - c))
      (fun c ↦ D * (1 - c)) (fun _ ↦ D) id := by
  simpa only [mul_one] using
    (allocationPayoff_isMobius (κ := D) (m := id) (Q := fun c ↦ 1 - c) (q := fun _ ↦ 1)
      (fun c _ ↦ (hasDerivAt_id c).const_sub 1))

end OptimizationDynamicsExamples.MobiusPricing
