/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Proximal points from subgradient inequalities

In a real inner product space, `x` is the proximal point of a function `φ` at `a` (a minimizer of
`φ + ‖· - a‖² / 2`) as soon as `a - x` is a subgradient of `φ` at `x`:
`φ x + ⟪a - x, u - x⟫ ≤ φ u` for all `u`. Then the objective exceeds its value at `x` by at least
`‖u - x‖² / 2` (`add_norm_sub_sq_div_two_le_of_subgradient`). No convexity of `φ` is assumed; the
subgradient inequality is the hypothesis.

For a *ridge function* `u ↦ Γ ⟪u, k⟫` the hypothesis reduces to a scalar one: if
`a - x = θ k` and `θ` is a subgradient of `Γ` at `⟪x, k⟫`, then `x` is the proximal point
(`isMinOn_ridge_of_subgradient`).

## Main results

* `add_norm_sub_sq_div_two_le_of_subgradient`, `isMinOn_add_norm_sub_sq_div_two_of_subgradient`:
  proximal points from subgradients.
* `isMinOn_ridge_of_subgradient`: proximal points of ridge functions from scalar subgradients.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The proximal gap from a subgradient.** If `φ x + ⟪a - x, u - x⟫ ≤ φ u` for all `u`, then
`φ x + ‖x - a‖² / 2 + ‖u - x‖² / 2 ≤ φ u + ‖u - a‖² / 2` for all `u`. -/
theorem add_norm_sub_sq_div_two_le_of_subgradient {φ : H → ℝ} {a x : H}
    (hsub : ∀ u, φ x + ⟪a - x, u - x⟫_ℝ ≤ φ u) (u : H) :
    φ x + ‖x - a‖ ^ 2 / 2 + ‖u - x‖ ^ 2 / 2 ≤ φ u + ‖u - a‖ ^ 2 / 2 := by
  have h := hsub u
  have hn : ‖u - a‖ ^ 2 = ‖u - x‖ ^ 2 - 2 * ⟪u - x, a - x⟫_ℝ + ‖a - x‖ ^ 2 := by
    rw [show u - a = (u - x) - (a - x) by abel, norm_sub_sq_real]
  rw [hn, show x - a = -(a - x) by abel, norm_neg, real_inner_comm]
  linarith

/-- **Proximal points from subgradients.** If `a - x` is a subgradient of `φ` at `x`, then `x`
minimizes `φ + ‖· - a‖² / 2`. -/
theorem isMinOn_add_norm_sub_sq_div_two_of_subgradient {φ : H → ℝ} {a x : H}
    (hsub : ∀ u, φ x + ⟪a - x, u - x⟫_ℝ ≤ φ u) :
    IsMinOn (fun u ↦ φ u + ‖u - a‖ ^ 2 / 2) univ x :=
  isMinOn_univ_iff.2 fun u ↦ by
    have := add_norm_sub_sq_div_two_le_of_subgradient hsub u
    have := sq_nonneg ‖u - x‖
    linarith

/-- **Proximal points of ridge functions.** If `a - x = θ k` and `θ` is a subgradient of `Γ` at
`⟪x, k⟫` (`Γ ⟪x, k⟫ + θ (y - ⟪x, k⟫) ≤ Γ y` for all real `y`), then `x` minimizes
`Γ ⟪·, k⟫ + ‖· - a‖² / 2`. -/
theorem isMinOn_ridge_of_subgradient {Γ : ℝ → ℝ} {k a x : H} {θ : ℝ} (hx : a - x = θ • k)
    (hsub : ∀ y, Γ ⟪x, k⟫_ℝ + θ * (y - ⟪x, k⟫_ℝ) ≤ Γ y) :
    IsMinOn (fun u ↦ Γ ⟪u, k⟫_ℝ + ‖u - a‖ ^ 2 / 2) univ x :=
  isMinOn_add_norm_sub_sq_div_two_of_subgradient fun u ↦ by
    rw [hx, real_inner_smul_left, real_inner_comm (u - x) k, inner_sub_left]
    exact hsub ⟪u, k⟫_ℝ

end OptimizationDynamics
