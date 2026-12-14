/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Coordinate partial derivatives on the real plane -/

@[expose] public section

namespace Real

open scoped ContDiff

/-- The first coordinate partial derivative `∂₁ F(p) = F′(p)(1, 0)` of a function on the plane. -/
noncomputable def partialFst (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

/-- The second coordinate partial derivative `∂₂ F(p) = F′(p)(0, 1)` of a function on the plane. -/
noncomputable def partialSnd (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

/-- At a differentiability point, `partialFst` is the derivative of the first-coordinate slice. -/
theorem hasDerivAt_partialFst {F : ℝ × ℝ → ℝ} {t x : ℝ} (h : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (fun s ↦ F (s, x)) (partialFst F (t, x)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- At a differentiability point, `partialSnd` is the derivative of the second-coordinate slice. -/
theorem hasDerivAt_partialSnd {F : ℝ × ℝ → ℝ} {t x : ℝ} (h : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (fun y ↦ F (t, y)) (partialSnd F (t, x)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- The first coordinate partial derivative of a `Cⁿ` function is `Cᵐ` for `m + 1 ≤ n`. -/
theorem contDiff_partialFst {F : ℝ × ℝ → ℝ} {m n : ℕ∞ω} (hF : ContDiff ℝ n F)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialFst F) :=
  (hF.fderiv_right hmn).clm_apply contDiff_const

/-- The second coordinate partial derivative of a `Cⁿ` function is `Cᵐ` for `m + 1 ≤ n`. -/
theorem contDiff_partialSnd {F : ℝ × ℝ → ℝ} {m n : ℕ∞ω} (hF : ContDiff ℝ n F)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialSnd F) :=
  (hF.fderiv_right hmn).clm_apply contDiff_const

end Real
