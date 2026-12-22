/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/CaratheodoryMarchaud.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ae]).
Changes: native absolute continuity and correspondence predicates, scalar norm-growth
comparison, and derived finite-horizon trapping for the raw linearly growing inclusion.
-/

module

import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Peano
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Bounded
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Continuation

/-! # Differential inclusions with linear growth

Radial truncation supplies bounded correspondence data. A derived Grönwall bound
keeps the actual truncated trajectory inside the original field's region.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

private noncomputable def radialClip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E := if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private theorem radialClip_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialClip R x = x := ite_eq_left hx

private theorem radialClip_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) :
    radialClip R x = (R / ‖x‖) • x := by
  rcases hx.eq_or_lt with heq | hlt
  · rw [radialClip_fixed heq.symm.le, ← heq, div_self hR.ne', one_smul]
  · exact ite_eq_right (not_le_of_gt hlt)

private theorem norm_radialClip_exterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) : ‖radialClip R x‖ = R := by
  rw [radialClip_smul hR hx, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
    div_mul_cancel₀ R (hR.trans_le hx).ne']

private theorem norm_radialClip_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x : E) : ‖radialClip R x‖ ≤ R ∧ ‖radialClip R x‖ ≤ ‖x‖ := by
  rcases le_total ‖x‖ R with hx | hx
  · rw [radialClip_fixed hx]
    exact ⟨hx, le_rfl⟩
  · rw [norm_radialClip_exterior hR hx]
    exact ⟨le_rfl, hx⟩

private theorem continuous_radialClip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : Continuous (radialClip R : E → E) := by
  let A : Set E := {x | ‖x‖ ≤ R}
  let B : Set E := {x | R ≤ ‖x‖}
  have hA : IsClosed A := isClosed_Iic.preimage continuous_norm
  have hB : IsClosed B := isClosed_Ici.preimage continuous_norm
  have hAB : A ∪ B = univ := by
    ext x
    simp only [A, B, mem_union, mem_ofPred_eq, mem_univ]
    exact iff_true_intro (le_total _ _)
  have hcA : ContinuousOn (radialClip R) A :=
    continuousOn_id.congr fun x hx ↦ radialClip_fixed hx
  have hcB : ContinuousOn (radialClip R) B :=
    ((continuousOn_const.div continuous_norm.continuousOn fun x hx ↦ (hR.trans_le hx).ne').smul
      continuousOn_id).congr fun x hx ↦ radialClip_smul hR hx
  exact continuousOn_univ.mp (hAB ▸ ContinuousOn.union_of_isClosed hcA hcB hA hB)

private theorem norm_derivative_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} {v : E} {r : ℝ} (hd : HasDerivAt γ v t)
    (hn : HasDerivAt (fun u ↦ ‖γ u‖) r t) : r ≤ ‖v‖ := by
  apply le_of_tendsto_of_tendsto hn.tendsto_slope_zero_right hd.tendsto_slope_zero_right.norm
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.mpr hh.le)

private theorem norm_linear_growth_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ C * (1 + ‖γ t‖)) :
    ∀ t ∈ Icc a b, ‖γ t‖ + 1 ≤ (‖γ a‖ + 1) * Real.exp (C * (t - a)) := by
  have hn : AbsolutelyContinuousOnInterval (fun t ↦ ‖γ t‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hγ
  have hu : AbsolutelyContinuousOnInterval (fun t ↦ ‖γ t‖ + 1) a b :=
    hn.add (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hnd : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ ‖γ r‖) (deriv (fun r ↦ ‖γ r‖) t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hn.ae_differentiableAt] with t ht hmem
    exact (ht (uIcc_of_le hab ▸ hmem)).hasDerivAt
  have hdu : ∀ᵐ t ∂volume.restrict (Ioo a b),
      deriv (fun r ↦ ‖γ r‖ + 1) t ≤ C * (‖γ t‖ + 1) + 0 := by
    have hsub : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hv,
      ae_mono (Measure.restrict_mono hsub le_rfl) hnd] with t ⟨v, hd, hbound⟩ hn'
    rw [deriv_add_const, add_zero]
    have hh := (norm_derivative_le hd hn').trans hbound
    rw [add_comm 1] at hh
    exact hh
  have hh := le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le hu
    (integrableOn_zero (ε' := ℝ)) (integrableOn_const (hs := measure_Icc_lt_top.ne)) hdu
  intro t ht
  simpa only [zero_mul, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) C] using hh t ht

/-- **Constructed finite-interval existence under linear growth.** Original native
upper-hemicontinuous, nonempty closed convex correspondence data with linear velocity
growth construct an actual solution and its exponential norm bound. This differs from
[paperlib2026ae] by deriving the truncation's trapping bound from the original growth data,
using native absolute continuity, and requiring no input solution or trapping certificate. -/
@[main_result, cite paperlib2026ae "CaratheodoryMarchaudExistence" (relation := adapted)]
theorem exists_linear_growth_differential_inclusion_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {C : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖))
    {a b : ℝ} (hab : a < b) (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧ (∃ K : NNReal, LipschitzWith K γ) ∧
      AbsolutelyContinuousOnInterval γ a b ∧
      (∀ t ∈ Icc a b, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp ((C : ℝ) * (t - a))) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  let R := (‖x₀‖ + 1) * Real.exp ((C : ℝ) * (b - a))
  have hR : 0 < R := mul_pos (by positivity) (Real.exp_pos _)
  let G := fun x ↦ F (radialClip R x)
  have hG : UpperHemicontinuous G := hF.comp (continuous_radialClip hR)
  let M : NNReal := ⟨(C : ℝ) * (1 + R), by positivity⟩
  have hG_bound (x v : E) (hv : v ∈ G x) : ‖v‖ ≤ M := by
    change ‖v‖ ≤ (C : ℝ) * (1 + R)
    exact (hbound (radialClip R x) v hv).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (norm_radialClip_le hR x).1 1) C.coe_nonneg)
  obtain ⟨γ, hγa, hLip, hAC, hvel⟩ := exists_bounded_differential_inclusion_solution
    hG (fun x ↦ hne (radialClip R x)) (fun x ↦ hclosed (radialClip R x))
    (fun x ↦ hconv (radialClip R x)) hG_bound hab x₀
  have hvel_growth : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ (C : ℝ) * (1 + ‖γ t‖) := by
    filter_upwards [hvel] with t ⟨v, hd, hv⟩
    exact ⟨v, hd, (hbound (radialClip R (γ t)) v hv).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (norm_radialClip_le hR (γ t)).2 1) C.coe_nonneg)⟩
  have hnorm := norm_linear_growth_bound hab.le hAC hvel_growth
  have hinside : ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := by
    intro t ht
    have hh := hnorm t ht
    rw [hγa] at hh
    have he : Real.exp ((C : ℝ) * (t - a)) ≤ Real.exp ((C : ℝ) * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) C.coe_nonneg)
    have hmax := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖x₀‖ + 1)
    change ‖γ t‖ ≤ (‖x₀‖ + 1) * Real.exp ((C : ℝ) * (b - a))
    linarith
  refine ⟨γ, hγa, ⟨M, hLip⟩, hAC, ?_, ?_⟩
  · intro t ht
    simpa only [hγa] using hnorm t ht
  · filter_upwards [hvel, ae_restrict_mem measurableSet_Icc] with t ⟨v, hd, hv⟩ ht
    exact ⟨v, hd, by simpa only [G, radialClip_fixed (hinside t ht)] using hv⟩

/-- **Global forward Marchaud existence from original linear-growth data.**
Native upper hemicontinuity, nonempty closed convex values and a global linear velocity
bound construct a locally Lipschitz, locally absolutely continuous trajectory and its
exponential norm envelope. This differs from [paperlib2026ae] by deriving finite-horizon
trapping and global continuation from the original linear-growth data, with no input
trajectory, local solution family or trapping certificate. -/
@[main_result, cite paperlib2026ae "CaratheodoryMarchaudExistence" (relation := adapted)]
theorem exists_marchaud_differential_inclusion_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : UpperHemicontinuous F) (hne : ∀ x, (F x).Nonempty)
    (hclosed : ∀ x, IsClosed (F x)) (hconv : ∀ x, Convex ℝ (F x))
    {C : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖))
    (s : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      (∀ t ≥ s, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp ((C : ℝ) * (t - s))) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  have hex : ∀ k : ℕ, ∀ y : E, ∃ σ : ℝ → E, σ (s + k) = y ∧
      (∃ K : NNReal, LipschitzWith K σ) ∧
      ∀ᵐ t ∂volume.restrict (Icc (s + k) (s + (k + 1 : ℕ))),
        ∃ v, HasDerivAt σ v t ∧ v ∈ F (σ t) := by
    intro k y
    obtain ⟨σ, hσ, hLip, _, _, hmem⟩ := exists_linear_growth_differential_inclusion_solution
      hF hne hclosed hconv hbound (a := s + k) (b := s + (k + 1 : ℕ))
      (by push_cast; linarith) y
    exact ⟨σ, hσ, hLip, hmem⟩
  obtain ⟨γ, hγs, hAC, hLip, hmem⟩ :=
    global_differential_inclusion_existence_of_unit_existence (fun _ ↦ F) s x₀ hex
  refine ⟨γ, hγs, hAC, hLip, ?_, hmem⟩
  intro t ht
  have hv : ∀ᵐ r ∂volume.restrict (Icc s t),
      ∃ v, HasDerivAt γ v r ∧ ‖v‖ ≤ (C : ℝ) * (1 + ‖γ r‖) := by
    have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hmem] with r ⟨v, hd, hv⟩
    exact ⟨v, hd, hbound (γ r) v hv⟩
  simpa only [hγs] using norm_linear_growth_bound ht (hAC t ht) hv t (right_mem_Icc.mpr ht)

end ODE
