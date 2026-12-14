/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Prox.Existence
import OptimizationDynamics.Prox.MoreauEnvelope
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Finite smooth convex interpolation

The data consist of query points, gradients, and function values. The finite
pairwise inequality is necessary and sufficient for an everywhere differentiable
convex interpolant with a globally Lipschitz gradient. The construction uses the
proximal map of the maximum of the affine parts of the dual quadratic supports.
-/

public section

open Set Finset
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite smooth convex interpolation theorem of [taylor2017], Theorem 4 at `μ = 0`.
The same finite criteria construct an interpolant in a real Hilbert space. -/
@[main_result, cite taylor2017 "Theorem 4, μ = 0" (relation := generalizes)]
theorem smoothConvex_interpolation_iff [CompleteSpace H] [Finite I] [Nonempty I]
    {L : NNReal} (hL : 0 < (L : ℝ))
    (x g : I → H) (v : I → ℝ) :
    (∃ (f : H → ℝ) (F : H → H), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧ LipschitzWith L F ∧
      (∀ i, f (x i) = v i ∧ F (x i) = g i)) ↔
    ∀ i j, v j ≥ v i + ⟪g i, x j - x i⟫_ℝ + (L : ℝ)⁻¹ * ‖g j - g i‖ ^ 2 / 2 := by
  constructor
  · rintro ⟨f, F, hf, hF, hLip, hi⟩ i j
    have h := smoothConvex_interpolationInequality hf hF hLip hL (x i) (x j)
    rw [(hi i).1, (hi j).1, (hi i).2, (hi j).2] at h
    linarith
  intro hpair
  let := Fintype.ofFinite I
  let a := fun i ↦ x i - (L : ℝ)⁻¹ • g i
  let ℓ := fun i y ↦ ⟪a i, y⟫_ℝ + (L : ℝ)⁻¹ * ‖g i‖ ^ 2 / 2 - v i
  let k := fun y ↦ univ.sup' univ_nonempty (fun i ↦ ℓ i y)
  have hterm (i : I) (y : H) : ℓ i y ≤ k y :=
    le_sup' (fun j ↦ ℓ j y) (mem_univ i)
  have hk : ConvexOn ℝ (Set.univ : Set H) k := by
    refine ⟨convex_univ, fun u _ w _ s t hs ht hst ↦ ?_⟩
    apply sup'_le _ _ fun i _ ↦ ?_
    have heq : ℓ i (s • u + t • w) = s * ℓ i u + t * ℓ i w := by
      simp only [ℓ, inner_add_right, real_inner_smul_right]
      linear_combination -( ((L : ℝ)⁻¹ * ‖g i‖ ^ 2 / 2) - v i) * hst
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hterm i u) hs)
      (mul_le_mul_of_nonneg_left (hterm i w) ht)
  have hcont : Continuous k := Continuous.finset_sup'_apply univ_nonempty fun i _ ↦ by
    dsimp [ℓ]
    fun_prop
  have hepi : IsClosed {p : H × ℝ | p.1 ∈ Set.univ ∧ k p.1 ≤ p.2} := by
    simpa only [Set.mem_univ, true_and, Function.comp_apply] using
      isClosed_le (hcont.comp continuous_fst) continuous_snd
  have havail (z : H) : ∃ p, p ∈ (subdifferentialOn k Set.univ).resolvent L z := by
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hk hL]
    exact proximalPoints_nonempty hk Set.univ_nonempty hepi hL
  choose J hJ using havail
  let f := fun z : H ↦ (L : ℝ) / 2 * ‖z‖ ^ 2 - moreauEnvelope L k Set.univ ((L : ℝ) • z)
  let F := fun z : H ↦ J ((L : ℝ) • z)
  let Φ := fun (y z : H) ↦ ⟪z, y⟫_ℝ - k y - (L : ℝ)⁻¹ * ‖y‖ ^ 2 / 2
  have hshift (y z : H) : (L : ℝ) / 2 * ‖z‖ ^ 2 - proximalObjective L k ((L : ℝ) • z) y =
      Φ y z := by
    simp only [proximalObjective, Φ, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg L.coe_nonneg,
      real_inner_smul_right, real_inner_comm y z]
    field_simp [hL.ne']
    ring
  have hval (z : H) : f z = Φ (F z) z := by
    dsimp [f, F]
    rw [moreauEnvelope_eq_proximalObjective hk hL hJ, hshift]
  have hmax (y z : H) : Φ y z ≤ f z := by
    rw [← hshift, hval, ← hshift]
    apply sub_le_sub_left
    have hj := hJ ((L : ℝ) • z)
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hk hL] at hj
    exact hj.2 (Set.mem_univ y)
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ w _ s t hs ht hst ↦ ?_⟩
    let y := F (s • u + t • w)
    rw [hval]
    change Φ y (s • u + t • w) ≤ s * f u + t * f w
    have heq : Φ y (s • u + t • w) = s * Φ y u + t * Φ y w := by
      simp only [Φ, inner_add_left, real_inner_smul_left]
      linear_combination (k y + (L : ℝ)⁻¹ * ‖y‖ ^ 2 / 2) * hst
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmax y u) hs)
      (mul_le_mul_of_nonneg_left (hmax y w) ht)
  refine ⟨f, F, hconv, fun z ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hscale := ((L : ℝ) • ContinuousLinearMap.id ℝ H).hasFDerivAt (x := z)
    have hnorm := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul ((L : ℝ) / 2)
    have hm := (hasGradientAt_moreauEnvelope hk hL hJ ((L : ℝ) • z)).hasFDerivAt.comp z hscale
    convert hnorm.sub hm using 1
    · rfl
    · ext d
      simp [F, SetValuedOperator.yosida]
      field_simp [hL.ne']
      ring
  · apply LipschitzWith.of_dist_le_mul
    intro u w
    have h := FirmlyNonexpansive.norm_sub_le (SetValuedOperator.IsResolvent.firmlyNonexpansive hJ
      (isMonotone_subdifferentialOn k Set.univ) L.coe_nonneg)
      ((L : ℝ) • u) ((L : ℝ) • w)
    simpa only [F, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg L.coe_nonneg] using h
  · have heq (j : I) : k (g j) = ℓ j (g j) := by
      refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (hterm j (g j))
      have hh := hpair j i
      simp only [ℓ, a, inner_sub_left, real_inner_smul_left]
      rw [norm_sub_sq_real (g i) (g j), inner_sub_right] at hh
      simp only [real_inner_self_eq_norm_sq]
      rw [real_inner_comm (x i) (g j), real_inner_comm (x j) (g j)] at hh
      linarith only [hh]
    have hsub : a i ∈ subdifferentialOn k Set.univ (g i) := by
      refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
      rw [heq, inner_sub_right]
      have h := hterm i y
      dsimp [ℓ] at h ⊢
      linarith
    have hF : F (x i) = g i := by
      symm
      apply SetValuedOperator.IsResolvent.eq_of_residual_mem hJ
        (isMonotone_subdifferentialOn k Set.univ) hL
      simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hL.ne', one_smul, a] using hsub
    refine ⟨?_, hF⟩
    rw [hval, hF, show Φ (g i) (x i) = v i by
      dsimp only [Φ]
      rw [heq]
      simp only [ℓ, a, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring]

@[deprecated (since := "2026-12-13")]
alias exists_smoothConvex_interpolant_iff := smoothConvex_interpolation_iff

end OptimizationDynamics
