/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.VariationalStability
import OptimizationDynamics.Meta.Provenance

/-!
# Skew operators

A bounded linear operator `S : E →L[ℝ] StrongDual ℝ E` is *skew* when `S x x = 0` for every `x`,
i.e. when the bilinear form `(x, y) ↦ S x y` is alternating (`LinearMap.IsAlt`,
`isAlt_toLinearMap₁₂_iff`). The canonical example is the field of a bilinear zero-sum game. A skew
operator is invisible to every monotonicity pairing, `(S x - S y) (x - y) = 0`, so it is monotone
(`isMonotoneOn_of_apply_self_eq_zero`) and adding it does not change monotonicity
(`IsMonotoneOn.add_of_apply_self_eq_zero`). In particular a mirror gradient plus a skew operator,
`F = ψ' + S` (the mirror field of a regularized bilinear saddle-point problem), is strongly
monotone relative to `ψ` with modulus exactly one at every point
(`isRelativelyStronglyMonotoneAt_gradient_add`), with no continuity or size assumption on `S`.

## Main results

* `isAlt_toLinearMap₁₂_iff`: skewness as mathlib's alternating bilinear forms.
* `apply_sub_apply_sub_eq_zero_of_apply_self_eq_zero`: the monotonicity pairing of a skew operator
  vanishes.
* `isMonotoneOn_of_apply_self_eq_zero`, `IsMonotoneOn.add_of_apply_self_eq_zero`.
* `gradient_add_apply_sub_eq_divergence_add_divergence`,
  `isRelativelyStronglyMonotoneAt_gradient_add`: `ψ' + S` is relatively strongly monotone with
  modulus one, in symmetrized form with equality.
* `exists_gradient_add_ne_gradient_sub`: for `S ≠ 0`, `ψ' + S` is not a shifted gradient.
* `isVISolution_of_eq_zero`: a feasible zero of an operator solves its variational inequality.
-/

public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : E →L[ℝ] StrongDual ℝ E}

/-- Skewness `S x x = 0` is the alternating property of the bilinear form `(x, y) ↦ S x y`. -/
theorem isAlt_toLinearMap₁₂_iff :
    LinearMap.IsAlt (ContinuousLinearMap.toLinearMap₁₂ S) ↔ ∀ x, S x x = 0 := by
  simp [LinearMap.IsAlt]

/-- The monotonicity pairing of a skew operator vanishes: `(S x - S y) (x - y) = 0`. -/
theorem apply_sub_apply_sub_eq_zero_of_apply_self_eq_zero (hS : ∀ x, S x x = 0) (x y : E) :
    (S x - S y) (x - y) = 0 := by
  rw [← map_sub]
  exact hS _

/-- A skew operator is monotone on every set, with equality in the monotonicity inequality. -/
theorem isMonotoneOn_of_apply_self_eq_zero (hS : ∀ x, S x x = 0) (s : Set E) :
    IsMonotoneOn (fun x ↦ S x) s := fun x _ y _ ↦
  (apply_sub_apply_sub_eq_zero_of_apply_self_eq_zero hS x y).ge

/-- Adding a skew operator preserves monotonicity. -/
theorem IsMonotoneOn.add_of_apply_self_eq_zero {F : E → StrongDual ℝ E} {s : Set E}
    (hF : IsMonotoneOn F s) (hS : ∀ x, S x x = 0) : IsMonotoneOn (fun x ↦ F x + S x) s :=
  fun x hx y hy ↦ by
    have h := apply_sub_apply_sub_eq_zero_of_apply_self_eq_zero hS x y
    have hsplit : (F x + S x - (F y + S y)) (x - y) =
        (F x - F y) (x - y) + (S x - S y) (x - y) := by
      simp only [sub_apply, add_apply]
      ring
    rw [hsplit, h, add_zero]
    exact hF hx hy

/-- The monotonicity pairing of `ψ' + S`, `S` skew, is the symmetrized divergence:
`((ψ' + S) x - (ψ' + S) z) (x - z) = D_ψ(x, z) + D_ψ(z, x)`. -/
theorem gradient_add_apply_sub_eq_divergence_add_divergence (ψ : BregmanRegularizer E)
    (hS : ∀ x, S x x = 0) (x z : E) :
    (ψ.gradient x + S x - (ψ.gradient z + S z)) (x - z) = ψ.divergence x z + ψ.divergence z x := by
  have h0 := apply_sub_apply_sub_eq_zero_of_apply_self_eq_zero hS x z
  rw [ψ.divergence_add_divergence_swap x z]
  simp only [sub_apply, add_apply] at h0 ⊢
  linarith

/-- **A mirror gradient plus a skew operator is relatively strongly monotone with modulus one.**
For every Bregman regularizer `ψ` and skew `S`, the operator `F = ψ' + S` satisfies
`D_ψ(z, x) ≤ (F x - F z) (x - z)` for all `x, z`: the skew part contributes nothing, and the
gradient increment is the symmetrized divergence. -/
@[main_result, folklore]
theorem isRelativelyStronglyMonotoneAt_gradient_add (ψ : BregmanRegularizer E)
    (hS : ∀ x, S x x = 0) (s : Set E) (z : E) :
    IsRelativelyStronglyMonotoneAt 1 ψ (fun x ↦ ψ.gradient x + S x) s z := fun x _ ↦ by
  have h0 := apply_sub_apply_sub_eq_zero_of_apply_self_eq_zero hS x z
  have hsym := ψ.divergence_add_divergence_swap x z
  have hsplit : (ψ.gradient x + S x - (ψ.gradient z + S z)) (x - z) =
      (ψ.gradient x - ψ.gradient z) (x - z) + (S x - S z) (x - z) := by
    simp only [sub_apply, add_apply]
    ring
  rw [hsplit, h0, add_zero, ← hsym, one_mul]
  linarith [ψ.divergence_nonneg x z]

/-- A nonzero skew operator changes the class: if `S z ≠ 0` for some `z`, then `ψ' + S` is not a
shifted gradient `ψ' - θ` for any `θ`. -/
theorem exists_gradient_add_ne_gradient_sub (ψ : BregmanRegularizer E) {z : E} (hz : S z ≠ 0)
    (θ : StrongDual ℝ E) : ∃ x, ψ.gradient x + S x ≠ ψ.gradient x - θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · exact ⟨z, by simpa using hz⟩
  · refine ⟨0, fun h ↦ hθ ?_⟩
    rw [map_zero, add_zero] at h
    exact neg_eq_zero.1 (by simpa [sub_eq_add_neg] using h.symm)

/-- A feasible zero of an operator solves its variational inequality. (A general fact about
variational inequalities, kept here next to its use for `ψ' + S`; integration may move it to
`OptimizationDynamics.VI.Basic`.) -/
theorem isVISolution_of_eq_zero {F : E → StrongDual ℝ E} {s : Set E} {z : E} (hz : z ∈ s)
    (h0 : F z = 0) : IsVISolution F s z :=
  ⟨hz, fun y _ ↦ by simp [h0]⟩

end OptimizationDynamics
