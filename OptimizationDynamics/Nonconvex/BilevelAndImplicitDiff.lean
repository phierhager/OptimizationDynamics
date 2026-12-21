/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Bilevel Optimization, Implicit Differentiation, and Hypergradient Convergence

This module formalizes Section 6 items `6.22`, `6.23`, and `6.24`:

* **Bilevel optimization (`6.22`)**:
  * `bilevel_lowerLevel_unique`: uniqueness of strongly convex lower-level minimizers on a
    convex constraint set.
  * `bilevel_lowerLevel_lipschitz`: `(L_xy / μ)`-Lipschitz continuity of the lower-level solution
    mapping `yStar : X → Y`.
  * `bilevel_hyperobjective_lipschitz`: Lipschitz continuity of the hyperobjective
    `Φ(x) = f (x, yStar x)`.
* **Implicit differentiation of minimizers (`6.23`)**:
  * `bilevel_lowerLevel_hasFDerivAt`: Fréchet differentiability `HasFDerivAt yStar (-H.symm.comp A)`
    at `x₀` from lower-level optimality `G x (yStar x) = 0` and Lipschitz sensitivity.
  * `bilevel_hypergradient_eq`: chain-rule hypergradient
    `∇_x f - A.adjoint ((H.symm : Y →L[ℝ] Y).adjoint ∇_y f)`.
  * `bilevel_hypergradient_lipschitz`: global Lipschitz smoothness of the hypergradient mapping.
* **Hypergradient convergence (`6.24`)**:
  * `aidHypergradient`, `aid_hypergradient_error_bound`: explicit AID error bound from lower-level
    and linear-system residuals.
  * `bilevel_hypergradient_convergence`: `O(1/N + (1/N) ∑ δ_k²)` stationary rate for inexact
    hypergradient descent.
-/

@[expose] public section

open Finset Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section BilevelStructure

/-- **Uniqueness of strongly convex lower-level minimizers** `[ghadimi2018]`:
if `g : Y → ℝ` is `μ`-strongly convex on a convex set `S` (`μ > 0`), then any two minimizers
`y₁, y₂ ∈ S` of `g` on `S` coincide. -/
@[main_result, cite ghadimi2018 "Assumption 2.1 / Section 2, unique lower-level minimizer"]
theorem bilevel_lowerLevel_unique
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → ℝ} {S : Set Y} {μ : ℝ}
    (hμ : 0 < μ) (hconv : StrongConvexOn S μ g)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S)
    (hmin₁ : IsMinOn g S y₁) (hmin₂ : IsMinOn g S y₂) :
    y₁ = y₂ := by
  let ym : Y := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
  have hym : ym ∈ S :=
    hconv.1 hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num)
  have hineq := hconv.2 hy₁ hy₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 : g y₁ ≤ g ym := hmin₁ hym
  have h2 : g y₂ ≤ g ym := hmin₂ hym
  have hsq : (μ / 2) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by
    dsimp only at hineq
    simp only [smul_eq_mul] at hineq
    linarith
  have hcoeff : 0 < (μ / 2) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by positivity
  have hnorm0 : ‖y₁ - y₂‖ ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by simpa [mul_zero] using hsq) hcoeff
  have hnorm_eq : ‖y₁ - y₂‖ = 0 := by
    have : ‖y₁ - y₂‖ ^ 2 = 0 := le_antisymm hnorm0 (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/-- **Lipschitz continuity of strongly convex lower-level solution maps** `[ghadimi2018]`:
suppose `yStar x ∈ S` solves the lower-level variational inequality
`∀ y ∈ S, 0 ≤ ⟪G x (yStar x), y - yStar x⟫`, `G x` is `μ`-strongly monotone on `S`, and
`x ↦ G x y` is `L_xy`-Lipschitz. Then `yStar` is `(L_xy / μ)`-Lipschitz:
`‖yStar x₁ - yStar x₂‖ ≤ (L_xy / μ) * ‖x₁ - x₂‖`. -/
@[main_result, cite ghadimi2018 "Lemma 2.2, Lipschitz sensitivity of lower-level minimizer"]
theorem bilevel_lowerLevel_lipschitz
    {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {G : X → Y → Y} {S : Set Y} {yStar : X → Y} {μ L_xy : ℝ}
    (hμ : 0 < μ) (hL_xy : 0 ≤ L_xy)
    (hmem : ∀ x, yStar x ∈ S)
    (hVI : ∀ x, ∀ y ∈ S, 0 ≤ ⟪G x (yStar x), y - yStar x⟫_ℝ)
    (hSM : ∀ x, ∀ y₁ ∈ S, ∀ y₂ ∈ S, μ * ‖y₁ - y₂‖ ^ 2 ≤ ⟪G x y₁ - G x y₂, y₁ - y₂⟫_ℝ)
    (hLip_x : ∀ x₁ x₂ y, ‖G x₁ y - G x₂ y‖ ≤ L_xy * ‖x₁ - x₂‖)
    (x₁ x₂ : X) :
    ‖yStar x₁ - yStar x₂‖ ≤ (L_xy / μ) * ‖x₁ - x₂‖ := by
  have h1 : 0 ≤ ⟪G x₁ (yStar x₁), yStar x₂ - yStar x₁⟫_ℝ := hVI x₁ (yStar x₂) (hmem x₂)
  have h2 : 0 ≤ ⟪G x₂ (yStar x₂), yStar x₁ - yStar x₂⟫_ℝ := hVI x₂ (yStar x₁) (hmem x₁)
  have hsm := hSM x₁ (yStar x₁) (hmem x₁) (yStar x₂) (hmem x₂)
  have hadd : 0 ≤ ⟪G x₂ (yStar x₂) - G x₁ (yStar x₁), yStar x₁ - yStar x₂⟫_ℝ := by
    rw [inner_sub_left]
    have h1' : 0 ≤ -⟪G x₁ (yStar x₁), yStar x₁ - yStar x₂⟫_ℝ := by
      have heq : yStar x₂ - yStar x₁ = -(yStar x₁ - yStar x₂) := by abel
      rwa [heq, inner_neg_right] at h1
    linarith
  have hcomb : μ * ‖yStar x₁ - yStar x₂‖ ^ 2 ≤
      ⟪G x₂ (yStar x₂) - G x₁ (yStar x₂), yStar x₁ - yStar x₂⟫_ℝ := by
    have heq : ⟪G x₂ (yStar x₂) - G x₁ (yStar x₁), yStar x₁ - yStar x₂⟫_ℝ =
        ⟪G x₂ (yStar x₂) - G x₁ (yStar x₂), yStar x₁ - yStar x₂⟫_ℝ -
        ⟪G x₁ (yStar x₁) - G x₁ (yStar x₂), yStar x₁ - yStar x₂⟫_ℝ := by
      simp only [inner_sub_left]
      ring
    linarith
  have hcs : ⟪G x₂ (yStar x₂) - G x₁ (yStar x₂), yStar x₁ - yStar x₂⟫_ℝ ≤
      (L_xy * ‖x₁ - x₂‖) * ‖yStar x₁ - yStar x₂‖ := by
    calc ⟪G x₂ (yStar x₂) - G x₁ (yStar x₂), yStar x₁ - yStar x₂⟫_ℝ
        ≤ ‖G x₂ (yStar x₂) - G x₁ (yStar x₂)‖ * ‖yStar x₁ - yStar x₂‖ :=
          real_inner_le_norm _ _
      _ ≤ (L_xy * ‖x₂ - x₁‖) * ‖yStar x₁ - yStar x₂‖ :=
          mul_le_mul_of_nonneg_right (hLip_x x₂ x₁ (yStar x₂)) (norm_nonneg _)
      _ = (L_xy * ‖x₁ - x₂‖) * ‖yStar x₁ - yStar x₂‖ := by rw [norm_sub_rev]
  by_cases h0 : ‖yStar x₁ - yStar x₂‖ = 0
  · rw [h0]
    exact mul_nonneg (div_nonneg hL_xy hμ.le) (norm_nonneg _)
  · have hpos : 0 < ‖yStar x₁ - yStar x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : μ * ‖yStar x₁ - yStar x₂‖ ≤ L_xy * ‖x₁ - x₂‖ := by nlinarith
    have hdiv : ‖yStar x₁ - yStar x₂‖ ≤ (L_xy * ‖x₁ - x₂‖) / μ :=
      (le_div_iff₀' hμ).mpr (by linarith [hmul])
    exact hdiv.trans_eq (div_mul_eq_mul_div L_xy μ ‖x₁ - x₂‖).symm

/-- **Lipschitz continuity of the bilevel hyperobjective** `[ghadimi2018]`:
if `f : X × Y → ℝ` is `L_fx`-Lipschitz in `x` and `L_fy`-Lipschitz in `y`, and `yStar` is
`L_y`-Lipschitz, then `Φ(x) = f (x, yStar x)` is `(L_fx + L_fy * L_y)`-Lipschitz. -/
@[main_result, cite ghadimi2018 "Lemma 2.2, hyperobjective continuity"]
theorem bilevel_hyperobjective_lipschitz
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X × Y → ℝ} {yStar : X → Y} {L_fx L_fy L_y : ℝ}
    (hfy : 0 ≤ L_fy)
    (hLip_fx : ∀ x₁ x₂ y, |f (x₁, y) - f (x₂, y)| ≤ L_fx * ‖x₁ - x₂‖)
    (hLip_fy : ∀ x y₁ y₂, |f (x, y₁) - f (x, y₂)| ≤ L_fy * ‖y₁ - y₂‖)
    (hLip_y : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (x₁ x₂ : X) :
    |f (x₁, yStar x₁) - f (x₂, yStar x₂)| ≤ (L_fx + L_fy * L_y) * ‖x₁ - x₂‖ := by
  calc |f (x₁, yStar x₁) - f (x₂, yStar x₂)|
      = |(f (x₁, yStar x₁) - f (x₂, yStar x₁)) + (f (x₂, yStar x₁) - f (x₂, yStar x₂))| := by
        ring_nf
    _ ≤ |f (x₁, yStar x₁) - f (x₂, yStar x₁)| + |f (x₂, yStar x₁) - f (x₂, yStar x₂)| :=
        abs_add_le _ _
    _ ≤ L_fx * ‖x₁ - x₂‖ + L_fy * ‖yStar x₁ - yStar x₂‖ :=
        add_le_add (hLip_fx x₁ x₂ (yStar x₁)) (hLip_fy x₂ (yStar x₁) (yStar x₂))
    _ ≤ L_fx * ‖x₁ - x₂‖ + L_fy * (L_y * ‖x₁ - x₂‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hLip_y x₁ x₂) hfy)
    _ = (L_fx + L_fy * L_y) * ‖x₁ - x₂‖ := by ring

end BilevelStructure

section ImplicitDifferentiation

/-- **Implicit differentiation of strongly convex minimizers** `[ghadimi2018]`:
suppose `G : X → Y → Y` satisfies `G x (yStar x) = 0` near `x₀`, `yStar` is locally Lipschitz
at `x₀` (`‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖`), and `(x, y) ↦ G x y` is Fréchet
differentiable at `(x₀, yStar x₀)` with partial derivatives `A : X →L[ℝ] Y` and invertible
`H : Y ≃L[ℝ] Y`. Then `yStar` is Fréchet differentiable at `x₀` with derivative
`-((H.symm : Y →L[ℝ] Y).comp A)`. -/
@[main_result, cite ghadimi2018 "Lemma 2.1, implicit derivative of lower-level minimizer"]
theorem bilevel_lowerLevel_hasFDerivAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y → Y} {yStar : X → Y} {x₀ : X}
    {A : X →L[ℝ] Y} {H : Y ≃L[ℝ] Y} {C : ℝ}
    (hC : 0 ≤ C)
    (hroot : ∀ᶠ x in 𝓝 x₀, G x (yStar x) = 0)
    (hLip : ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖)
    (hG : HasFDerivAt (fun p : X × Y ↦ G p.1 p.2) (A.coprod (H : Y →L[ℝ] Y)) (x₀, yStar x₀)) :
    HasFDerivAt yStar (-((H.symm : Y →L[ℝ] Y).comp A)) x₀ := by
  have hx₀_root : G x₀ (yStar x₀) = 0 := hroot.self_of_nhds
  have hy_cont : Tendsto yStar (𝓝 x₀) (𝓝 (yStar x₀)) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlipδ⟩ := Metric.eventually_nhds_iff.mp hLip
    refine ⟨min δ (ε / (C + 1)), lt_min hδ (div_pos hε (by positivity)), fun {x} hx ↦ ?_⟩
    have hxδ : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hxε : dist x x₀ < ε / (C + 1) := lt_of_lt_of_le hx (min_le_right _ _)
    rw [dist_eq_norm] at hxε ⊢
    calc ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖ := hlipδ hxδ
      _ ≤ (C + 1) * ‖x - x₀‖ := by gcongr; linarith
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hp_tendsto : Tendsto (fun x : X ↦ (x, yStar x)) (𝓝 x₀) (𝓝 (x₀, yStar x₀)) :=
    tendsto_id.prodMk_nhds hy_cont
  have hG_tendsto :
      Tendsto (fun p : X × Y ↦
          ‖p - (x₀, yStar x₀)‖⁻¹ *
            ‖G p.1 p.2 - G x₀ (yStar x₀) -
              (A (p.1 - x₀) + H (p.2 - yStar x₀))‖)
        (𝓝 (x₀, yStar x₀)) (𝓝 0) := by
    have h := hasFDerivAt_iff_tendsto.mp hG
    simpa [ContinuousLinearMap.coprod_apply] using h
  have hG_comp := hG_tendsto.comp hp_tendsto
  rw [hasFDerivAt_iff_tendsto]
  let B : ℝ := ‖(H.symm : Y →L[ℝ] Y)‖ * (1 + C)
  have hB_nn : 0 ≤ B := mul_nonneg (norm_nonneg _) (by linarith)
  let θ : X → ℝ := fun x ↦
    B * (‖(x, yStar x) - (x₀, yStar x₀)‖⁻¹ *
      ‖G x (yStar x) - G x₀ (yStar x₀) - (A (x - x₀) + H (yStar x - yStar x₀))‖)
  have hθ_lim : Tendsto θ (𝓝 x₀) (𝓝 0) := by
    simpa [θ, mul_zero] using hG_comp.const_mul B
  have hle : ∀ᶠ x in 𝓝 x₀,
      ‖x - x₀‖⁻¹ *
        ‖yStar x - yStar x₀ - (-((H.symm : Y →L[ℝ] Y).comp A)) (x - x₀)‖ ≤ θ x := by
    filter_upwards [hroot, hLip] with x hx_root hx_lip
    have hid : yStar x - yStar x₀ - (-((H.symm : Y →L[ℝ] Y).comp A)) (x - x₀) =
        -(H.symm (G x (yStar x) - G x₀ (yStar x₀) - (A (x - x₀) + H (yStar x - yStar x₀)))) := by
      rw [hx_root, hx₀_root, sub_zero, zero_sub, map_neg, neg_neg, map_add,
        ContinuousLinearEquiv.symm_apply_apply]
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      abel
    have hnorm_diff :
        ‖yStar x - yStar x₀ - (-((H.symm : Y →L[ℝ] Y).comp A)) (x - x₀)‖ ≤
          ‖(H.symm : Y →L[ℝ] Y)‖ *
            ‖G x (yStar x) - G x₀ (yStar x₀) - (A (x - x₀) + H (yStar x - yStar x₀))‖ := by
      rw [hid, norm_neg]
      exact (H.symm : Y →L[ℝ] Y).le_opNorm _
    have hp_norm : ‖(x, yStar x) - (x₀, yStar x₀)‖ ≤ (1 + C) * ‖x - x₀‖ := by
      change max ‖x - x₀‖ ‖yStar x - yStar x₀‖ ≤ (1 + C) * ‖x - x₀‖
      exact max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
        (hx_lip.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    by_cases hx0 : x - x₀ = 0
    · have hy0 : yStar x - yStar x₀ = 0 := by
        rw [hx0, norm_zero, mul_zero] at hx_lip
        exact norm_eq_zero.mp (le_antisymm hx_lip (norm_nonneg _))
      simp only [hx0, hy0, norm_zero, inv_zero, zero_mul, sub_zero, map_zero, θ]
      exact mul_nonneg hB_nn (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    · have hx_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hx0
      have h1C_pos : 0 < 1 + C := by linarith
      have hp_ge : ‖x - x₀‖ ≤ ‖(x, yStar x) - (x₀, yStar x₀)‖ := le_max_left _ _
      have hp_pos : 0 < ‖(x, yStar x) - (x₀, yStar x₀)‖ := lt_of_lt_of_le hx_pos hp_ge
      have hinv_le : ‖x - x₀‖⁻¹ ≤ (1 + C) * ‖(x, yStar x) - (x₀, yStar x₀)‖⁻¹ := by
        have h1 := inv_anti₀ hp_pos hp_norm
        rw [mul_inv] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 h1C_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ h1C_pos.ne', one_mul] at h2
        exact h2
      calc ‖x - x₀‖⁻¹ * ‖yStar x - yStar x₀ - (-((H.symm : Y →L[ℝ] Y).comp A)) (x - x₀)‖
          ≤ ((1 + C) * ‖(x, yStar x) - (x₀, yStar x₀)‖⁻¹) *
              (‖(H.symm : Y →L[ℝ] Y)‖ *
                ‖G x (yStar x) - G x₀ (yStar x₀) - (A (x - x₀) + H (yStar x - yStar x₀))‖) :=
            mul_le_mul hinv_le hnorm_diff (norm_nonneg _) (by positivity)
        _ = θ x := by dsimp only [θ, B]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hθ_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hle

/-- **Exact hypergradient chain-rule formula** `[ghadimi2018]`:
given `HasFDerivAt yStar (-((H.symm : Y →L[ℝ] Y).comp A)) x₀` and
`HasFDerivAt f ((innerSL ℝ gx).coprod (innerSL ℝ gy)) (x₀, yStar x₀)`, the hyperobjective
`Φ(x) = f (x, yStar x)` is Fréchet differentiable at `x₀` with gradient
`gx - A.adjoint ((H.symm : Y →L[ℝ] Y).adjoint gy)`. -/
@[main_result,
  cite ghadimi2018 "Lemma 2.1, exact hypergradient via adjoint implicit differentiation"]
theorem bilevel_hypergradient_eq
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : X × Y → ℝ} {yStar : X → Y} {x₀ : X}
    {gx : X} {gy : Y} {A : X →L[ℝ] Y} {H : Y ≃L[ℝ] Y}
    (hy : HasFDerivAt yStar (-((H.symm : Y →L[ℝ] Y).comp A)) x₀)
    (hf : HasFDerivAt f ((innerSL ℝ gx).coprod (innerSL ℝ gy)) (x₀, yStar x₀)) :
    HasFDerivAt (fun x ↦ f (x, yStar x))
      (innerSL ℝ (gx - A.adjoint ((H.symm : Y →L[ℝ] Y).adjoint gy))) x₀ := by
  have hpair : HasFDerivAt (fun x : X ↦ (x, yStar x))
      ((ContinuousLinearMap.id ℝ X).prod (-((H.symm : Y →L[ℝ] Y).comp A))) x₀ :=
    (hasFDerivAt_id x₀).prodMk hy
  have hcomp := hf.comp x₀ hpair
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, neg_apply,
    innerSL_apply_apply, inner_sub_left, inner_neg_right, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Helper: resolvent identity `‖H₁.symm - H₂.symm‖ ≤ ‖H₁.symm‖ * ‖H₁ - H₂‖ * ‖H₂.symm‖`. -/
private theorem inv_sub_inv_norm_le
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H₁ H₂ : Y ≃L[ℝ] Y} :
    ‖(H₁.symm : Y →L[ℝ] Y) - (H₂.symm : Y →L[ℝ] Y)‖ ≤
      ‖(H₁.symm : Y →L[ℝ] Y)‖ * ‖(H₁ : Y →L[ℝ] Y) - (H₂ : Y →L[ℝ] Y)‖ *
        ‖(H₂.symm : Y →L[ℝ] Y)‖ := by
  have hid : (H₁.symm : Y →L[ℝ] Y) - (H₂.symm : Y →L[ℝ] Y) =
      ((H₁.symm : Y →L[ℝ] Y).comp ((H₂ : Y →L[ℝ] Y) - (H₁ : Y →L[ℝ] Y))).comp
        (H₂.symm : Y →L[ℝ] Y) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hid]
  calc ‖((H₁.symm : Y →L[ℝ] Y).comp ((H₂ : Y →L[ℝ] Y) - (H₁ : Y →L[ℝ] Y))).comp
          (H₂.symm : Y →L[ℝ] Y)‖
      ≤ ‖(H₁.symm : Y →L[ℝ] Y).comp ((H₂ : Y →L[ℝ] Y) - (H₁ : Y →L[ℝ] Y))‖ *
          ‖(H₂.symm : Y →L[ℝ] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖(H₁.symm : Y →L[ℝ] Y)‖ * ‖(H₂ : Y →L[ℝ] Y) - (H₁ : Y →L[ℝ] Y)‖) *
          ‖(H₂.symm : Y →L[ℝ] Y)‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖(H₁.symm : Y →L[ℝ] Y)‖ * ‖(H₁ : Y →L[ℝ] Y) - (H₂ : Y →L[ℝ] Y)‖ *
          ‖(H₂.symm : Y →L[ℝ] Y)‖ := by rw [norm_sub_rev]

/-- **Lipschitz continuity of the bilevel hypergradient** `[ghadimi2018]`:
under Lipschitz continuity of `∇_x f`, `∇_y f`, `∇_{xy}² g`, and `∇_{yy}² g`, uniform
invertibility `‖H⁻¹‖ ≤ μ⁻¹`, bounded upper-level gradient `‖∇_y f‖ ≤ M_y`, bounded cross
Jacobian `‖∇_{xy}² g‖ ≤ M_xy`, and `L_y`-Lipschitzness of `yStar`, the hypergradient
`hypergrad x = gx x (yStar x) - (A x (yStar x)).adjoint ((H x (yStar x)).symm.adjoint ...)`
is `(1 + L_y) * (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy)`-
Lipschitz. -/
@[main_result, cite ghadimi2018 "Lemma 2.2, L_Phi-smoothness of the bilevel hyperobjective"]
theorem bilevel_hypergradient_lipschitz
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {gx : X → Y → X} {gy : X → Y → Y}
    {A : X → Y → X →L[ℝ] Y} {H : X → Y → Y ≃L[ℝ] Y}
    {yStar : X → Y}
    {μ M_y M_xy L_fx L_fy L_xy L_yy L_y : ℝ}
    (hμ : 0 < μ) (hMy : 0 ≤ M_y) (hMxy : 0 ≤ M_xy)
    (hLfx : 0 ≤ L_fx) (hLfy : 0 ≤ L_fy) (hLxy : 0 ≤ L_xy) (hLyy : 0 ≤ L_yy)
    (hH_inv : ∀ x y, ‖((H x y).symm : Y →L[ℝ] Y)‖ ≤ μ⁻¹)
    (hgy_bd : ∀ x y, ‖gy x y‖ ≤ M_y)
    (hA_bd : ∀ x y, ‖A x y‖ ≤ M_xy)
    (hgx_lip : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L_fx * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hgy_lip : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L_fy * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hA_lip : ∀ x₁ x₂ y₁ y₂, ‖A x₁ y₁ - A x₂ y₂‖ ≤ L_xy * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hH_lip : ∀ x₁ x₂ y₁ y₂,
      ‖(H x₁ y₁ : Y →L[ℝ] Y) - (H x₂ y₂ : Y →L[ℝ] Y)‖ ≤ L_yy * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hy_lip : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (x₁ x₂ : X) :
    let hypergrad := fun x ↦
      gx x (yStar x) -
        (A x (yStar x)).adjoint (((H x (yStar x)).symm : Y →L[ℝ] Y).adjoint (gy x (yStar x)))
    ‖hypergrad x₁ - hypergrad x₂‖ ≤
      ((1 + L_y) * (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy)) *
        ‖x₁ - x₂‖ := by
  intro hypergrad
  let y₁ := yStar x₁
  let y₂ := yStar x₂
  let d := ‖x₁ - x₂‖ + ‖y₁ - y₂‖
  have hd_le : d ≤ (1 + L_y) * ‖x₁ - x₂‖ := by
    dsimp only [d, y₁, y₂]
    linarith [hy_lip x₁ x₂]
  have hd_nn : 0 ≤ d := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let v₁ := ((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint (gy x₁ y₁)
  let v₂ := ((H x₂ y₂).symm : Y →L[ℝ] Y).adjoint (gy x₂ y₂)
  have hv₁_norm : ‖v₁‖ ≤ μ⁻¹ * M_y := by
    dsimp only [v₁]
    calc ‖((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint (gy x₁ y₁)‖
        ≤ ‖((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint‖ * ‖gy x₁ y₁‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖((H x₁ y₁).symm : Y →L[ℝ] Y)‖ * ‖gy x₁ y₁‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ μ⁻¹ * M_y :=
          mul_le_mul (hH_inv x₁ y₁) (hgy_bd x₁ y₁) (norm_nonneg _) (inv_nonneg.mpr hμ.le)
  have hv_diff : ‖v₁ - v₂‖ ≤ (μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * d := by
    have hsplit : v₁ - v₂ =
        ((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint (gy x₁ y₁ - gy x₂ y₂) +
        (((H x₁ y₁).symm : Y →L[ℝ] Y) - ((H x₂ y₂).symm : Y →L[ℝ] Y)).adjoint (gy x₂ y₂) := by
      simp only [v₁, v₂, map_sub, sub_apply]
      abel
    have h1 : ‖((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint (gy x₁ y₁ - gy x₂ y₂)‖ ≤ μ⁻¹ * (L_fy * d) := by
      calc ‖((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint (gy x₁ y₁ - gy x₂ y₂)‖
          ≤ ‖((H x₁ y₁).symm : Y →L[ℝ] Y).adjoint‖ * ‖gy x₁ y₁ - gy x₂ y₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖((H x₁ y₁).symm : Y →L[ℝ] Y)‖ * ‖gy x₁ y₁ - gy x₂ y₂‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ μ⁻¹ * (L_fy * d) :=
            mul_le_mul (hH_inv x₁ y₁) (hgy_lip x₁ x₂ y₁ y₂) (norm_nonneg _) (inv_nonneg.mpr hμ.le)
    have hinv_d : ‖((H x₁ y₁).symm : Y →L[ℝ] Y) - ((H x₂ y₂).symm : Y →L[ℝ] Y)‖ ≤
        μ⁻¹ ^ 2 * (L_yy * d) := by
      calc ‖((H x₁ y₁).symm : Y →L[ℝ] Y) - ((H x₂ y₂).symm : Y →L[ℝ] Y)‖
          ≤ ‖((H x₁ y₁).symm : Y →L[ℝ] Y)‖ *
              ‖(H x₁ y₁ : Y →L[ℝ] Y) - (H x₂ y₂ : Y →L[ℝ] Y)‖ *
              ‖((H x₂ y₂).symm : Y →L[ℝ] Y)‖ := inv_sub_inv_norm_le
        _ ≤ μ⁻¹ * (L_yy * d) * μ⁻¹ :=
            mul_le_mul
              (mul_le_mul (hH_inv x₁ y₁) (hH_lip x₁ x₂ y₁ y₂)
                (norm_nonneg _) (inv_nonneg.mpr hμ.le))
              (hH_inv x₂ y₂) (norm_nonneg _) (by positivity)
        _ = μ⁻¹ ^ 2 * (L_yy * d) := by ring
    have h2 :
        ‖(((H x₁ y₁).symm : Y →L[ℝ] Y) - ((H x₂ y₂).symm : Y →L[ℝ] Y)).adjoint
            (gy x₂ y₂)‖ ≤
          M_y * (μ⁻¹ ^ 2 * (L_yy * d)) := by
      calc _ ≤ ‖(((H x₁ y₁).symm : Y →L[ℝ] Y) - ((H x₂ y₂).symm : Y →L[ℝ] Y)).adjoint‖ *
              ‖gy x₂ y₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖((H x₁ y₁).symm : Y →L[ℝ] Y) - ((H x₂ y₂).symm : Y →L[ℝ] Y)‖ * ‖gy x₂ y₂‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (μ⁻¹ ^ 2 * (L_yy * d)) * M_y :=
            mul_le_mul hinv_d (hgy_bd x₂ y₂) (norm_nonneg _) (by positivity)
        _ = M_y * (μ⁻¹ ^ 2 * (L_yy * d)) := by ring
    calc ‖v₁ - v₂‖ ≤ _ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ μ⁻¹ * (L_fy * d) + M_y * (μ⁻¹ ^ 2 * (L_yy * d)) := add_le_add h1 h2
      _ = (μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * d := by ring
  have hterm_split :
      hypergrad x₁ - hypergrad x₂ =
        (gx x₁ y₁ - gx x₂ y₂) -
        ((A x₁ y₁).adjoint (v₁ - v₂) + ((A x₁ y₁) - (A x₂ y₂)).adjoint v₂) := by
    dsimp only [hypergrad, y₁, y₂, v₁, v₂]
    simp only [map_sub, sub_apply]
    abel
  have hA_diff_norm : ‖((A x₁ y₁) - (A x₂ y₂)).adjoint v₂‖ ≤ (μ⁻¹ * M_y * L_xy) * d := by
    have hv₂_norm : ‖v₂‖ ≤ μ⁻¹ * M_y := by
      dsimp only [v₂]
      calc ‖((H x₂ y₂).symm : Y →L[ℝ] Y).adjoint (gy x₂ y₂)‖
          ≤ ‖((H x₂ y₂).symm : Y →L[ℝ] Y).adjoint‖ * ‖gy x₂ y₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖((H x₂ y₂).symm : Y →L[ℝ] Y)‖ * ‖gy x₂ y₂‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ μ⁻¹ * M_y :=
            mul_le_mul (hH_inv x₂ y₂) (hgy_bd x₂ y₂) (norm_nonneg _) (inv_nonneg.mpr hμ.le)
    calc ‖((A x₁ y₁) - (A x₂ y₂)).adjoint v₂‖
        ≤ ‖((A x₁ y₁) - (A x₂ y₂)).adjoint‖ * ‖v₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x₁ y₁ - A x₂ y₂‖ * ‖v₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (L_xy * d) * (μ⁻¹ * M_y) :=
          mul_le_mul (hA_lip x₁ x₂ y₁ y₂) hv₂_norm (norm_nonneg _) (by positivity)
      _ = (μ⁻¹ * M_y * L_xy) * d := by ring
  have hA_v_norm :
      ‖(A x₁ y₁).adjoint (v₁ - v₂)‖ ≤ M_xy * ((μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * d) := by
    calc ‖(A x₁ y₁).adjoint (v₁ - v₂)‖
        ≤ ‖(A x₁ y₁).adjoint‖ * ‖v₁ - v₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x₁ y₁‖ * ‖v₁ - v₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ M_xy * ((μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * d) :=
          mul_le_mul (hA_bd x₁ y₁) hv_diff (norm_nonneg _) hMxy
  have hc_nn : 0 ≤ L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy := by
    positivity
  calc ‖hypergrad x₁ - hypergrad x₂‖
      ≤ ‖gx x₁ y₁ - gx x₂ y₂‖ +
          (‖(A x₁ y₁).adjoint (v₁ - v₂)‖ + ‖((A x₁ y₁) - (A x₂ y₂)).adjoint v₂‖) := by
        rw [hterm_split]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L_fx * d + (M_xy * ((μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * d) + (μ⁻¹ * M_y * L_xy) * d) :=
        add_le_add (hgx_lip x₁ x₂ y₁ y₂) (add_le_add hA_v_norm hA_diff_norm)
    _ = (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy) * d := by ring
    _ ≤ (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy) *
          ((1 + L_y) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hd_le hc_nn
    _ = ((1 + L_y) * (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy)) *
          ‖x₁ - x₂‖ := by ring

end ImplicitDifferentiation

section HypergradientConvergence

/-- Approximate Implicit Differentiation (AID) hypergradient estimator at `(x, yHat)` with
approximate adjoint linear-system solution `vHat`. -/
noncomputable def aidHypergradient
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (gx : X) (A : X →L[ℝ] Y) (vHat : Y) : X :=
  gx - A.adjoint vHat

/-- **Approximate implicit differentiation (AID) hypergradient error bound** `[ghadimi2018]`:
for approximate lower-level solution `yHat` and approximate adjoint vector `vHat`, the error
`‖aidHypergradient (gx x yHat) (A x yHat) vHat - hypergrad‖` is bounded linearly by `‖yHat - yStar‖`
and the linear-system residual `‖(H x yHat : Y →L[ℝ] Y).adjoint vHat - gy x yHat‖`. -/
@[main_result, cite ghadimi2018 "Lemma 2.2 / Theorem 2.1, AID hypergradient approximation error"]
theorem aid_hypergradient_error_bound
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {gx : X → Y → X} {gy : X → Y → Y}
    {A : X → Y → X →L[ℝ] Y} {H : X → Y → Y ≃L[ℝ] Y}
    {x : X} {yStar yHat vHat : Y}
    {μ M_y M_xy L_fx L_fy L_xy L_yy : ℝ}
    (hμ : 0 < μ) (hMxy : 0 ≤ M_xy)
    (hH_inv : ∀ y, ‖((H x y).symm : Y →L[ℝ] Y)‖ ≤ μ⁻¹)
    (hgy_bd : ‖gy x yStar‖ ≤ M_y)
    (hA_bd : ‖A x yHat‖ ≤ M_xy)
    (hgx_lip : ‖gx x yHat - gx x yStar‖ ≤ L_fx * ‖yHat - yStar‖)
    (hgy_lip : ‖gy x yHat - gy x yStar‖ ≤ L_fy * ‖yHat - yStar‖)
    (hA_lip : ‖A x yHat - A x yStar‖ ≤ L_xy * ‖yHat - yStar‖)
    (hH_lip : ‖(H x yHat : Y →L[ℝ] Y) - (H x yStar : Y →L[ℝ] Y)‖ ≤ L_yy * ‖yHat - yStar‖) :
    let hypergrad :=
      gx x yStar - (A x yStar).adjoint (((H x yStar).symm : Y →L[ℝ] Y).adjoint (gy x yStar))
    let res := ‖((H x yHat : Y →L[ℝ] Y).adjoint) vHat - gy x yHat‖
    ‖aidHypergradient (gx x yHat) (A x yHat) vHat - hypergrad‖ ≤
      (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy) *
          ‖yHat - yStar‖ +
        (M_xy * μ⁻¹) * res := by
  intro hypergrad res
  have hLyy_nn : 0 ≤ L_yy * ‖yHat - yStar‖ := (norm_nonneg _).trans hH_lip
  have hLxy_nn : 0 ≤ L_xy * ‖yHat - yStar‖ := (norm_nonneg _).trans hA_lip
  let vStar := ((H x yStar).symm : Y →L[ℝ] Y).adjoint (gy x yStar)
  let vExactHat := ((H x yHat).symm : Y →L[ℝ] Y).adjoint (gy x yHat)
  have hv_res : ‖vHat - vExactHat‖ ≤ μ⁻¹ * res := by
    have hid : vHat - vExactHat =
        ((H x yHat).symm : Y →L[ℝ] Y).adjoint
          (((H x yHat : Y →L[ℝ] Y).adjoint) vHat - gy x yHat) := by
      dsimp only [vExactHat]
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        show (H x yHat : Y →L[ℝ] Y).comp ((H x yHat).symm : Y →L[ℝ] Y) =
          ContinuousLinearMap.id ℝ Y by ext w; simp,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    rw [hid]
    calc ‖((H x yHat).symm : Y →L[ℝ] Y).adjoint
            (((H x yHat : Y →L[ℝ] Y).adjoint) vHat - gy x yHat)‖
        ≤ ‖((H x yHat).symm : Y →L[ℝ] Y).adjoint‖ * res := ContinuousLinearMap.le_opNorm _ _
      _ = ‖((H x yHat).symm : Y →L[ℝ] Y)‖ * res := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ μ⁻¹ * res := mul_le_mul_of_nonneg_right (hH_inv yHat) (norm_nonneg _)
  have hv_hat_star :
      ‖vExactHat - vStar‖ ≤ (μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * ‖yHat - yStar‖ := by
    have hsplit : vExactHat - vStar =
        ((H x yHat).symm : Y →L[ℝ] Y).adjoint (gy x yHat - gy x yStar) +
        (((H x yHat).symm : Y →L[ℝ] Y) - ((H x yStar).symm : Y →L[ℝ] Y)).adjoint (gy x yStar) := by
      dsimp only [vExactHat, vStar]
      simp only [map_sub, sub_apply]
      abel
    have h1 : ‖((H x yHat).symm : Y →L[ℝ] Y).adjoint (gy x yHat - gy x yStar)‖ ≤
        μ⁻¹ * (L_fy * ‖yHat - yStar‖) := by
      calc _ ≤ ‖((H x yHat).symm : Y →L[ℝ] Y).adjoint‖ * ‖gy x yHat - gy x yStar‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖((H x yHat).symm : Y →L[ℝ] Y)‖ * ‖gy x yHat - gy x yStar‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ μ⁻¹ * (L_fy * ‖yHat - yStar‖) :=
            mul_le_mul (hH_inv yHat) hgy_lip (norm_nonneg _) (inv_nonneg.mpr hμ.le)
    have hinv_d : ‖((H x yHat).symm : Y →L[ℝ] Y) - ((H x yStar).symm : Y →L[ℝ] Y)‖ ≤
        μ⁻¹ ^ 2 * (L_yy * ‖yHat - yStar‖) := by
      calc ‖((H x yHat).symm : Y →L[ℝ] Y) - ((H x yStar).symm : Y →L[ℝ] Y)‖
          ≤ ‖((H x yHat).symm : Y →L[ℝ] Y)‖ *
              ‖(H x yHat : Y →L[ℝ] Y) - (H x yStar : Y →L[ℝ] Y)‖ *
              ‖((H x yStar).symm : Y →L[ℝ] Y)‖ := inv_sub_inv_norm_le
        _ ≤ μ⁻¹ * (L_yy * ‖yHat - yStar‖) * μ⁻¹ :=
            mul_le_mul
              (mul_le_mul (hH_inv yHat) hH_lip (norm_nonneg _) (inv_nonneg.mpr hμ.le))
              (hH_inv yStar) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hμ.le) hLyy_nn)
        _ = μ⁻¹ ^ 2 * (L_yy * ‖yHat - yStar‖) := by ring
    have h2 :
        ‖(((H x yHat).symm : Y →L[ℝ] Y) - ((H x yStar).symm : Y →L[ℝ] Y)).adjoint (gy x yStar)‖ ≤
          M_y * (μ⁻¹ ^ 2 * (L_yy * ‖yHat - yStar‖)) := by
      calc _ ≤ ‖(((H x yHat).symm : Y →L[ℝ] Y) - ((H x yStar).symm : Y →L[ℝ] Y)).adjoint‖ *
              ‖gy x yStar‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖((H x yHat).symm : Y →L[ℝ] Y) - ((H x yStar).symm : Y →L[ℝ] Y)‖ * ‖gy x yStar‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (μ⁻¹ ^ 2 * (L_yy * ‖yHat - yStar‖)) * M_y :=
            mul_le_mul hinv_d hgy_bd (norm_nonneg _) (mul_nonneg (by positivity) hLyy_nn)
        _ = M_y * (μ⁻¹ ^ 2 * (L_yy * ‖yHat - yStar‖)) := by ring
    calc ‖vExactHat - vStar‖ ≤ _ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ μ⁻¹ * (L_fy * ‖yHat - yStar‖) + M_y * (μ⁻¹ ^ 2 * (L_yy * ‖yHat - yStar‖)) :=
          add_le_add h1 h2
      _ = (μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * ‖yHat - yStar‖ := by ring
  have hv_tot : ‖vHat - vStar‖ ≤
      (μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * ‖yHat - yStar‖ + μ⁻¹ * res := by
    have htri : ‖vHat - vStar‖ ≤ ‖vHat - vExactHat‖ + ‖vExactHat - vStar‖ := by
      rw [show vHat - vStar = (vHat - vExactHat) + (vExactHat - vStar) by abel]
      exact norm_add_le _ _
    linarith
  have hsplit : aidHypergradient (gx x yHat) (A x yHat) vHat - hypergrad =
      (gx x yHat - gx x yStar) -
      ((A x yHat).adjoint (vHat - vStar) + ((A x yHat) - (A x yStar)).adjoint vStar) := by
    dsimp only [aidHypergradient, hypergrad, vStar]
    simp only [map_sub, sub_apply]
    abel
  have hA_diff_norm : ‖((A x yHat) - (A x yStar)).adjoint vStar‖ ≤
      (μ⁻¹ * M_y * L_xy) * ‖yHat - yStar‖ := by
    have hvStar_norm : ‖vStar‖ ≤ μ⁻¹ * M_y := by
      dsimp only [vStar]
      calc ‖((H x yStar).symm : Y →L[ℝ] Y).adjoint (gy x yStar)‖
          ≤ ‖((H x yStar).symm : Y →L[ℝ] Y).adjoint‖ * ‖gy x yStar‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖((H x yStar).symm : Y →L[ℝ] Y)‖ * ‖gy x yStar‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ μ⁻¹ * M_y := mul_le_mul (hH_inv yStar) hgy_bd (norm_nonneg _) (inv_nonneg.mpr hμ.le)
    calc ‖((A x yHat) - (A x yStar)).adjoint vStar‖
        ≤ ‖((A x yHat) - (A x yStar)).adjoint‖ * ‖vStar‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x yHat - A x yStar‖ * ‖vStar‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (L_xy * ‖yHat - yStar‖) * (μ⁻¹ * M_y) :=
          mul_le_mul hA_lip hvStar_norm (norm_nonneg _) hLxy_nn
      _ = (μ⁻¹ * M_y * L_xy) * ‖yHat - yStar‖ := by ring
  have hA_v_norm : ‖(A x yHat).adjoint (vHat - vStar)‖ ≤
      M_xy * ((μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * ‖yHat - yStar‖ + μ⁻¹ * res) := by
    calc ‖(A x yHat).adjoint (vHat - vStar)‖
        ≤ ‖(A x yHat).adjoint‖ * ‖vHat - vStar‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A x yHat‖ * ‖vHat - vStar‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ M_xy * ((μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * ‖yHat - yStar‖ + μ⁻¹ * res) :=
          mul_le_mul hA_bd hv_tot (norm_nonneg _) hMxy
  calc ‖aidHypergradient (gx x yHat) (A x yHat) vHat - hypergrad‖
      ≤ ‖gx x yHat - gx x yStar‖ +
          (‖(A x yHat).adjoint (vHat - vStar)‖ + ‖((A x yHat) - (A x yStar)).adjoint vStar‖) := by
        rw [hsplit]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L_fx * ‖yHat - yStar‖ +
          (M_xy * ((μ⁻¹ * L_fy + M_y * μ⁻¹ ^ 2 * L_yy) * ‖yHat - yStar‖ + μ⁻¹ * res) +
            (μ⁻¹ * M_y * L_xy) * ‖yHat - yStar‖) :=
        add_le_add hgx_lip (add_le_add hA_v_norm hA_diff_norm)
    _ = (L_fx + M_xy * μ⁻¹ * L_fy + μ⁻¹ * M_y * L_xy + M_xy * M_y * μ⁻¹ ^ 2 * L_yy) *
            ‖yHat - yStar‖ + (M_xy * μ⁻¹) * res := by ring

/-- **Hypergradient convergence under inexact hypergradients** `[ghadimi2018]`:
for `L_Φ`-smooth hyperobjective `Φ : X → ℝ` with gradient `hypergrad` bounded below by `lb`,
inexact hypergradient descent `x (k + 1) = x k - α • gHat k` with `0 < α ≤ 1 / L_Φ` and error
`‖gHat k - hypergrad (x k)‖ ≤ δ k` achieves
`∃ k < N, ‖hypergrad (x k)‖² ≤ 2 * (Φ (x 0) - lb) / (α * N) + (∑ k ∈ range N, δ k ^ 2) / N`. -/
@[main_result, cite ghadimi2018 "Theorem 2.2, O(1/N + sum delta_k^2 / N) hypergradient rate"]
theorem bilevel_hypergradient_convergence
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Φ : X → ℝ} {hypergrad : X → X} {x gHat : ℕ → X} {δ : ℕ → ℝ}
    {L_Φ α lb : ℝ} {N : ℕ}
    (hL : 0 < L_Φ) (hα : 0 < α) (hα_le : α ≤ 1 / L_Φ) (hN : 0 < N)
    (hΦ : ∀ z, HasFDerivAt Φ (innerSL ℝ (hypergrad z)) z)
    (hLip : LipschitzWith (Real.toNNReal L_Φ) hypergrad)
    (hlb : ∀ z, lb ≤ Φ z)
    (hstep : ∀ k, x (k + 1) = x k - α • gHat k)
    (hδ : ∀ k, ‖gHat k - hypergrad (x k)‖ ≤ δ k) :
    ∃ k < N,
      ‖hypergrad (x k)‖ ^ 2 ≤
        2 * (Φ (x 0) - lb) / (α * (N : ℝ)) + (∑ k ∈ range N, δ k ^ 2) / (N : ℝ) := by
  have hone : ∀ k,
      (α / 2) * ‖hypergrad (x k)‖ ^ 2 ≤ Φ (x k) - Φ (x (k + 1)) + (α / 2) * δ k ^ 2 := by
    intro k
    have hF : ∀ z ∈ (univ : Set X), HasFDerivAt Φ (innerSL ℝ (hypergrad z)) z := fun z _ ↦ hΦ z
    have hLF : LipschitzOnWith (Real.toNNReal L_Φ) (fun z ↦ innerSL ℝ (hypergrad z)) univ := by
      intro u _ v _
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L_Φ hL.le, ← map_sub]
      have hnorm : ‖innerSL ℝ (hypergrad u - hypergrad v)‖ ≤ ‖hypergrad u - hypergrad v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
          rw [innerSL_apply_apply, Real.norm_eq_abs]
          exact abs_real_inner_le_norm _ _
      have hlip_uv : ‖hypergrad u - hypergrad v‖ ≤ L_Φ * ‖u - v‖ := by
        have h1 := hLip.dist_le_mul u v
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L_Φ hL.le] at h1
      exact hnorm.trans hlip_uv
    have hdesc := descentLemma_fderiv convex_univ (mem_univ (x k)) (mem_univ (x (k + 1))) hF hLF
    have hstep_sub : x (k + 1) - x k = -(α • gHat k) := by
      rw [hstep k]
      abel
    rw [hstep_sub, innerSL_apply_apply, inner_neg_right, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg hα.le, Real.coe_toNNReal L_Φ hL.le] at hdesc
    have hLα : (L_Φ * (α * ‖gHat k‖) ^ 2) / 2 ≤ (α / 2) * ‖gHat k‖ ^ 2 := by
      have hLα1 : L_Φ * α ≤ 1 := by
        calc L_Φ * α ≤ L_Φ * (1 / L_Φ) := mul_le_mul_of_nonneg_left hα_le hL.le
          _ = 1 := mul_one_div_cancel hL.ne'
      calc (L_Φ * (α * ‖gHat k‖) ^ 2) / 2
          = ((L_Φ * α) * α / 2) * ‖gHat k‖ ^ 2 := by ring
        _ ≤ (1 * α / 2) * ‖gHat k‖ ^ 2 := by gcongr
        _ = (α / 2) * ‖gHat k‖ ^ 2 := by ring
    have hsq_id : ‖gHat k - hypergrad (x k)‖ ^ 2 =
        ‖gHat k‖ ^ 2 - 2 * ⟪hypergrad (x k), gHat k⟫_ℝ + ‖hypergrad (x k)‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hδ_sq : ‖gHat k - hypergrad (x k)‖ ^ 2 ≤ δ k ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hδ k) 2
    nlinarith [mul_le_mul_of_nonneg_left hδ_sq (div_nonneg hα.le (by norm_num : (0 : ℝ) ≤ 2))]
  have hsum :
      (α / 2) * (∑ k ∈ range N, ‖hypergrad (x k)‖ ^ 2) ≤
        Φ (x 0) - Φ (x N) + (α / 2) * (∑ k ∈ range N, δ k ^ 2) := by
    have hs := Finset.sum_le_sum (s := range N) fun k _ ↦ hone k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ Φ (x k)) N,
      ← Finset.mul_sum] at hs
    exact hs
  have hgap : Φ (x 0) - Φ (x N) ≤ Φ (x 0) - lb := sub_le_sub_left (hlb (x N)) _
  have hsum_bd :
      (α / 2) * (∑ k ∈ range N, ‖hypergrad (x k)‖ ^ 2) ≤
        (Φ (x 0) - lb) + (α / 2) * (∑ k ∈ range N, δ k ^ 2) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : (range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
  by_contra hnone
  push Not at hnone
  have hlt :
      ∑ k ∈ range N, (2 * (Φ (x 0) - lb) / (α * (N : ℝ)) + (∑ j ∈ range N, δ j ^ 2) / (N : ℝ)) <
        ∑ k ∈ range N, ‖hypergrad (x k)‖ ^ 2 :=
    Finset.sum_lt_sum (fun k hk ↦ (hnone k (Finset.mem_range.mp hk)).le)
      ⟨0, Finset.mem_range.mpr hN, hnone 0 hN⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hleft_eq :
      (N : ℝ) * (2 * (Φ (x 0) - lb) / (α * (N : ℝ)) + (∑ j ∈ range N, δ j ^ 2) / (N : ℝ)) =
        2 * (Φ (x 0) - lb) / α + ∑ j ∈ range N, δ j ^ 2 := by
    field_simp [hN_pos.ne', hα.ne']
  rw [hleft_eq] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < α / 2)
  have hrhs : (α / 2) * (2 * (Φ (x 0) - lb) / α + ∑ j ∈ range N, δ j ^ 2) =
      (Φ (x 0) - lb) + (α / 2) * ∑ j ∈ range N, δ j ^ 2 := by
    field_simp [hα.ne']
  linarith

end HypergradientConvergence

end OptimizationDynamics
