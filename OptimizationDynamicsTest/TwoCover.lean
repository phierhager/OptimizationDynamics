/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Certificates.TwoCover
import Mathlib.Order.Basic

/-! A single distinct representative does not certify a runner-up. -/

public section

namespace OptimizationDynamicsTest.TwoCover

open OptimizationDynamics.Dominance

example : ¬ TwoCover ({0} : Set ℕ) (fun _ _ ↦ True) 1 := by
  rintro (h | ⟨b, hb, c, hc, hbc, _, _⟩)
  · exact Nat.one_ne_zero h
  · exact hbc (hb.trans hc.symm)

example {α β : Type*} [Preorder β] {s : Set α} {D : α → α → Prop}
    {a incumbent : α} {proxy actual : α → β} {lower : β}
    (ha : TwoCover s D a) (hne : a ≠ incumbent)
    (hcost : ∀ x y, D x y → proxy y ≤ proxy x)
    (hbound : ∀ b ∈ s, b ≠ incumbent → lower ≤ proxy b)
    (hproxy : proxy a ≤ actual a) : lower ≤ actual a :=
  (ha.runner_up_lower hne hcost hbound).trans hproxy

end OptimizationDynamicsTest.TwoCover
