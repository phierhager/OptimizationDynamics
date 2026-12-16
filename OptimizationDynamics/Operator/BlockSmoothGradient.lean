/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/BlockDescent.lean
and RestartedDescent.lean, formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819
(see [paperlib2026v] and [paperlib2026y]).
Changes: standard PiLp slices, finite Jensen, shared derivative descent and interpolation,
and a supplied numerical upper bound on block constants, without parallel block objects.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Operator.SmoothGradient
import Mathlib.Analysis.Calculus.FDeriv.Add
import OptimizationDynamics.Meta.Provenance

/-! # Block quadratic models and derived full-gradient regularity -/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- The actual coordinate slice has a quadratic upper model. This differs from
[paperlib2026v] by applying the shared derivative descent lemma to an ordinary
`PiLp.single` coordinate, without a parallel block-family or regularity predicate. -/
@[main_result, cite paperlib2026v (relation := adapted)]
theorem blockGradient_slice_objective_le {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : ι → ℝ} (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (i : ι) (x : PiLp 2 E) (h : E i) :
    f (x + PiLp.single 2 i h) ≤ f x + ⟪g x i, h⟫_ℝ + L i * ‖h‖ ^ 2 / 2 := by
  let J : E i →L[ℝ] PiLp 2 E := (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single (R := ℝ) (φ := E) i)
  have hJ (v : E i) : J v = PiLp.single 2 i v := rfl
  have hinner (a : PiLp 2 E) (v : E i) : ⟪a, J v⟫_ℝ = ⟪a i, v⟫_ℝ := by
    rw [hJ, PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  let G : E i → E i := fun u ↦ g (x + J u) i
  have hgrad (u : E i) : HasFDerivAt (fun v ↦ f (x + J v)) (innerSL ℝ (G u)) u := by
    convert! (hF (x + J u)).comp u ((J.hasFDerivAt (x := u)).const_add x) using 1
    ext v
    change ⟪g (x + J u) i, v⟫_ℝ = ⟪g (x + J u), J v⟫_ℝ
    exact (hinner _ v).symm
  have hGlip : LipschitzWith ⟨L i, hL i⟩ G := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have htrans : (x + J v) + J (u - v) = x + J u := by rw [map_sub]; abel
    have hh := hLip i (x + J v) (u - v)
    rw [← hJ, htrans] at hh
    simpa only [G, dist_eq_norm, NNReal.coe_mk] using! hh
  have hmodel := descentLemma convex_univ (mem_univ (0 : E i)) (mem_univ h)
    (fun u _ ↦ hgrad u) hGlip.lipschitzOnWith
  simpa only [G, map_zero, add_zero, sub_zero, NNReal.coe_mk] using! hmodel

/-- Convexity turns the block quadratic models into a global quadratic upper model
with constant `card ι * B` when every block constant is at most `B`. This differs from
[paperlib2026y] by using finite Jensen on the existing product and a plain numerical
bound rather than a maximum-block or weighted-space object. -/
@[main_result, cite paperlib2026y (relation := adapted)]
theorem blockGradient_global_objective_le_of_convex [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : ∀ i, L i ≤ B) (x d : PiLp 2 E) :
    f (x + d) ≤ f x + ⟪g x, d⟫_ℝ + (Fintype.card ι : ℝ) * B * ‖d‖ ^ 2 / 2 := by
  let M : ℝ := Fintype.card ι
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hweights : ∑ _ : ι, M⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hM.ne'
  have hsum : (∑ i, M⁻¹ • (x + PiLp.single 2 i (M • d i))) = x + d := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_add]
    rw [Finset.sum_add_distrib]
    have hconst : (∑ _ : ι, M⁻¹ • x j) = x j := by
      rw [← Finset.sum_smul, hweights, one_smul]
    rw [hconst, Finset.sum_eq_single j]
    · simp [smul_smul, hM.ne']
    · intro i _ hij
      simp [PiLp.single_eq_of_ne 2 hij.symm]
    · simp
  have hjensen := hf.map_sum_le (t := Finset.univ) (w := fun _ : ι ↦ M⁻¹)
    (p := fun i ↦ x + PiLp.single 2 i (M • d i))
    (fun _ _ ↦ inv_nonneg.mpr hM.le) hweights (fun _ _ ↦ mem_univ _)
  simp only [smul_eq_mul] at hjensen
  rw [hsum] at hjensen
  have hterm (i : ι) : M⁻¹ * f (x + PiLp.single 2 i (M • d i)) ≤
      M⁻¹ * f x + ⟪g x i, d i⟫_ℝ + M * B * ‖d i‖ ^ 2 / 2 := by
    have hh := mul_le_mul_of_nonneg_left
      (blockGradient_slice_objective_le hF hL hLip i x (M • d i)) (inv_nonneg.mpr hM.le)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hM.le, mul_pow] at hh
    have heq : M⁻¹ * (f x + M * ⟪g x i, d i⟫_ℝ + L i * (M ^ 2 * ‖d i‖ ^ 2) / 2) =
        M⁻¹ * f x + ⟪g x i, d i⟫_ℝ + M * L i * ‖d i‖ ^ 2 / 2 := by
      field_simp
    rw [heq] at hh
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB i) hM.le) (sq_nonneg ‖d i‖)
    linarith only [hh, hmul]
  have htotal := hjensen.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  have hconst : (∑ _ : ι, M⁻¹ * f x) = f x := by
    rw [← Finset.sum_mul, hweights, one_mul]
  have hsq : (∑ i, M * B * ‖d i‖ ^ 2 / 2) = M * B * ‖d‖ ^ 2 / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
  simpa only [Finset.sum_add_distrib, hconst, ← PiLp.inner_apply, hsq] using! htotal

/-- Actual convex block gradient regularity implies full-gradient Lipschitzness.
This differs from [paperlib2026y] by reusing the shared smooth convex interpolation
theorem and the standard product norm. No full-gradient regularity, finite dimension,
ambient completeness, or separate block-family object is supplied. -/
@[main_result, cite paperlib2026y (relation := adapted)]
theorem lipschitzWith_gradient_of_convex_block_regular [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B) :
    LipschitzWith ⟨(Fintype.card ι : ℝ) * B, by positivity⟩ g := by
  let C : NNReal := ⟨(Fintype.card ι : ℝ) * B, by positivity⟩
  have hC : 0 < (C : ℝ) := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hB
  have hupper (u v : PiLp 2 E) : f v ≤
      f u + ⟪g u, v - u⟫_ℝ + (C : ℝ) * ‖v - u‖ ^ 2 / 2 := by
    simpa only [C, NNReal.coe_mk, add_sub_cancel] using!
      blockGradient_global_objective_le_of_convex hF hL hLip hf hbound u (v - u)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h₁ := sq_gradient_sub_le_linearization_of_upper hf hF hC hupper x y
  have h₂ := sq_gradient_sub_le_linearization_of_upper hf hF hC hupper y x
  rw [norm_sub_rev (g y), ← neg_sub x y, inner_neg_right] at h₁
  have hcoc : (C : ℝ)⁻¹ * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    rw [inner_sub_left]
    linarith only [h₁, h₂]
  have hcs := hcoc.trans (real_inner_le_norm _ _)
  rcases eq_or_ne (g x - g y) 0 with hz | hn
  · rw [hz, norm_zero]
    positivity
  · have hpos : 0 < ‖g x - g y‖ := norm_pos_iff.mpr hn
    have hh : ((C : ℝ)⁻¹ * ‖g x - g y‖) * ‖g x - g y‖ ≤ ‖x - y‖ * ‖g x - g y‖ := by
      nlinarith only [hcs]
    have hdiv := le_of_mul_le_mul_right hh hpos
    simpa only [C, NNReal.coe_mk] using (inv_mul_le_iff₀ hC).mp hdiv

end OptimizationDynamics
