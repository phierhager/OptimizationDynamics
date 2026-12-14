/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Complexity.Interpolation.Smooth

/-!
# Finite smooth strongly convex interpolation

Subtracting `μ/2` times the squared norm replaces the data by shifted values
and gradients, and the quadratic upper model then has curvature `L - μ`.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasFDerivAt_quadratic_shift (μ : ℝ) (x : H) :
    HasFDerivAt (fun z ↦ μ / 2 * ‖z‖ ^ 2) (innerSL ℝ (μ • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ / 2) using 1
  ext d
  simp
  ring

private theorem quadratic_remainder (μ : ℝ) (x y : H) :
    μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 - ⟪μ • x, y - x⟫_ℝ = μ / 2 * ‖y - x‖ ^ 2 := by
  rw [norm_sub_sq_real y x, real_inner_smul_left, real_inner_comm x y, inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

/-- **Smooth strongly convex interpolation.** This is the shifted-gradient form of [taylor2017],
    Theorem 4, valid for `0 ≤ μ < L` on a real Hilbert space. -/
@[main_result, cite taylor2017 "Theorem 4, smooth strongly convex interpolation"
    (relation := generalizes)]
theorem smoothStronglyConvex_interpolation_iff [CompleteSpace H] [Finite I] [Nonempty I]
    {μ L : NNReal} (hμL : μ < L) (x g : I → H) (v : I → ℝ) :
    (∃ (f : H → ℝ) (F : H → H), StrongConvexOn univ (μ : ℝ) f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧ LipschitzWith L F ∧
      (∀ i, f (x i) = v i ∧ F (x i) = g i)) ↔
    ∀ i j, v j ≥ v i + ⟪g i, x j - x i⟫_ℝ + (μ : ℝ) / 2 * ‖x j - x i‖ ^ 2 +
      ((L : ℝ) - μ)⁻¹ * ‖g j - g i - (μ : ℝ) • (x j - x i)‖ ^ 2 / 2 := by
  let Q := fun z : H ↦ (μ : ℝ) / 2 * ‖z‖ ^ 2
  let v' := fun i ↦ v i - Q (x i)
  let g' := fun i ↦ g i - (μ : ℝ) • x i
  let K := L - μ
  have hK : (K : ℝ) = (L : ℝ) - μ := NNReal.coe_sub hμL.le
  have hpos : 0 < (K : ℝ) := by rw [hK]; exact sub_pos.mpr hμL
  have hg (i j : I) : g' j - g' i = g j - g i - (μ : ℝ) • (x j - x i) := by
    simp only [g', smul_sub]; abel
  have hshift (i j : I) :
      v' j ≥ v' i + ⟪g' i, x j - x i⟫_ℝ + (K : ℝ)⁻¹ * ‖g' j - g' i‖ ^ 2 / 2 ↔
      v j ≥ v i + ⟪g i, x j - x i⟫_ℝ + (μ : ℝ) / 2 * ‖x j - x i‖ ^ 2 +
        ((L : ℝ) - μ)⁻¹ * ‖g j - g i - (μ : ℝ) • (x j - x i)‖ ^ 2 / 2 := by
    rw [hK, hg, show g' i = g i - (μ : ℝ) • x i by rfl, inner_sub_left]
    have hr := quadratic_remainder (μ : ℝ) (x i) (x j)
    change Q (x j) - Q (x i) - ⟪(μ : ℝ) • x i, x j - x i⟫_ℝ = _ at hr
    dsimp only [v']
    constructor <;> intro h <;> linarith only [h, hr]
  constructor
  · rintro ⟨f, F, hf, hF, hL, hv⟩ i j
    let f' := fun z ↦ f z - Q z
    let F' := fun z ↦ F z - (μ : ℝ) • z
    have hd (z : H) : HasFDerivAt f' (innerSL ℝ (F' z)) z := by
      change HasFDerivAt (f - Q) (innerSL ℝ (F z - (μ : ℝ) • z)) z
      rw [map_sub]
      exact (hF z).sub (hasFDerivAt_quadratic_shift (μ : ℝ) z)
    have huv (u w : H) : f' w ≤ f' u + ⟪F' u, w - u⟫_ℝ + (K : ℝ) * ‖w - u‖ ^ 2 / 2 := by
      have hb := descentLemma convex_univ (mem_univ u) (mem_univ w)
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hr := quadratic_remainder (μ : ℝ) u w
      simp only [f', F', Q, inner_sub_left, hK]
      linarith only [hb, hr]
    have he := sq_gradient_sub_le_linearization_of_upper (strongConvexOn_iff_convex.mp hf)
      hd hpos huv (x i) (x j)
    change _ ≤ f (x j) - Q (x j) - (f (x i) - Q (x i)) - ⟪F' (x i), x j - x i⟫_ℝ at he
    rw [(hv i).1, (hv j).1, show F' (x i) = g' i by simp [F', g', (hv i).2],
      show F' (x j) = g' j by simp [F', g', (hv j).2]] at he
    exact (hshift i j).mp (by dsimp only [v']; linarith only [he])
  · intro h
    obtain ⟨f', F', hconv, hd, hL, hv⟩ :=
      (smoothConvex_interpolation_iff hpos x g' v').mpr fun i j ↦ (hshift i j).mpr (h i j)
    refine ⟨fun z ↦ f' z + Q z, fun z ↦ F' z + (μ : ℝ) • z, ?_, ?_, ?_, ?_⟩
    · refine strongConvexOn_iff_convex.mpr ?_
      change ConvexOn ℝ univ (fun z ↦ f' z + Q z - Q z)
      simpa only [add_sub_cancel_right] using hconv
    · intro z
      change HasFDerivAt (f' + Q) (innerSL ℝ (F' z + (μ : ℝ) • z)) z
      rw [map_add]
      exact (hd z).add (hasFDerivAt_quadratic_shift (μ : ℝ) z)
    · apply LipschitzWith.of_dist_le_mul
      intro u w
      have he := hL.dist_le_mul u w
      rw [dist_eq_norm, dist_eq_norm, hK] at he
      rw [dist_eq_norm, dist_eq_norm,
        show F' u + (μ : ℝ) • u - (F' w + (μ : ℝ) • w) = (F' u - F' w) + (μ : ℝ) • (u - w) by
          simp only [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg μ.coe_nonneg]
      linarith only [he]
    · intro i
      change f' (x i) + Q (x i) = v i ∧ F' (x i) + (μ : ℝ) • x i = g i
      rw [(hv i).1, (hv i).2]
      exact ⟨sub_add_cancel _ _, sub_add_cancel _ _⟩

@[deprecated (since := "2026-12-13")]
alias exists_stronglyConvex_smooth_interpolant_iff :=
  smoothStronglyConvex_interpolation_iff

end OptimizationDynamics
