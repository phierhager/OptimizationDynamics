/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.TDLambda

/-!
# Tests for `TD(λ)` Contraction, Approximation Bound, and Baird's Deadly Triad

Concrete smoke tests:
1. Exact contraction factors at `γ = 4/5`: `κ(4/5, 0) = 4/5`, `κ(4/5, 1/2) = 2/3 < 4/5`,
   and `κ(4/5, 1) = 0`.
2. Baird's deadly triad at `γ = 9/10, α = 1/2, θ₀ = 1`: exact `θ_t = (7/5)^t → +∞`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.DecisionProcess.Finite.TDLambda

open Filter Topology OptimizationDynamics.DecisionProcess.Finite.TDLambda

/-- Exact `κ(4/5, 1/2) = 2/3 < 4/5 = κ(4/5, 0)`. -/
theorem kappa_four_fifths_half :
    kappaLambda (4 / 5) 0 = 4 / 5 ∧
    kappaLambda (4 / 5) (1 / 2) = 2 / 3 ∧
    kappaLambda (4 / 5) 1 = 0 ∧
    kappaLambda (4 / 5) (1 / 2) < kappaLambda (4 / 5) 0 := by
  refine ⟨by norm_num [kappaLambda], by norm_num [kappaLambda], by norm_num [kappaLambda],
    kappaLambda_strict_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Baird's 2-state counterexample at `γ = 9/10, α = 1/2, θ₀ = 1` diverges as `(7/5)^t → +∞`. -/
theorem baird_concrete_diverges :
    let tdStep : ℝ → ℝ := fun θ ↦ θ + (1 / 2 : ℝ) * ((9 / 10 : ℝ) * (2 * θ) - 1 * θ) * 1
    (∀ t : ℕ, tdStep^[t] 1 = (7 / 5 : ℝ) ^ t) ∧
    Tendsto (fun t : ℕ ↦ |tdStep^[t] 1|) atTop atTop := by
  intro tdStep
  have h := baird_offpolicy_td_diverges (γ := 9 / 10) (α := 1 / 2) (θ₀ := 1)
    (by norm_num) (by norm_num) one_ne_zero
  refine ⟨fun t ↦ ?_, h.2⟩
  have ht := h.1 t
  rw [ht]; norm_num

end OptimizationDynamics.Test.DecisionProcess.Finite.TDLambda
