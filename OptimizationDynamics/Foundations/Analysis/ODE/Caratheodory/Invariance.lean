/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/CaratheodoryMarchaud.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ae]).
Changes: native absolute continuity and scalar FTC, a scalar barrier theorem,
strict exterior conditions, arbitrary ball centers, and actual constructed trajectories.
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Peano
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance

/-! # Forward invariance for actual measurable-time ODE evolution

A last-exit argument and the native scalar fundamental theorem of calculus prove
barrier preservation. The field criterion applies to constructed global trajectories.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-- Independent locally integrable forcing preserves the original spatial Lipschitz data. -/
@[folklore]
theorem IsLocallyCaratheodoryLipschitz.add_forcing {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {g : ℝ → E} (hg : LocallyIntegrable g volume) :
    IsLocallyCaratheodoryLipschitz (fun t x ↦ f t x + g t) k :=
  ⟨hf.1, hf.2.1, fun x ↦ (hf.2.2.1 x).add hg.aestronglyMeasurable,
    hf.2.2.2.1.add hg, hf.2.2.2.2.mono fun t ht x y ↦ by
      simpa only [add_sub_add_right_eq_sub] using ht x y⟩

/-- Original drift data and a locally integrable input construct the driven field data. -/
@[folklore]
theorem IsLocallyCaratheodoryLipschitz.add_linear_input {H U : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    (B : U →L[ℝ] H) {u : ℝ → U} (hu : LocallyIntegrable u volume) :
    IsLocallyCaratheodoryLipschitz (fun t x ↦ f t x + B (u t)) k :=
  hf.add_forcing fun t ↦ B.integrableAtFilter_comp (hu t)

/-- **Scalar absolutely continuous barrier preservation.** Nonpositive a.e. derivative
strictly above a barrier prevents crossing it from below. This differs from the ball
criterion in [paperlib2026ae] by isolating a scalar theorem, using native absolute
continuity and FTC, and imposing the derivative condition only on the strict exterior. -/
@[main_result, cite paperlib2026ae "Closed-Ball Positive Invariance" (relation := adapted)]
theorem le_of_absolutelyContinuousOnInterval_ae_deriv_nonpos_above
    {u : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (ha : u a ≤ R)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), R < u t → deriv u t ≤ 0) :
    ∀ t ∈ Icc a b, u t ≤ R := by
  intro t ht
  by_contra! hgt
  have hc : ContinuousOn u (Icc a b) := by simpa only [uIcc_of_le hab] using hu.continuousOn
  let S := Icc a t ∩ u ⁻¹' Iic R
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let τ := sSup S
  have hτ : τ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hτt : τ < t := lt_of_le_of_ne hτ.1.2 fun heq ↦ by
    have hh : u t ≤ R := heq ▸ hτ.2
    exact (not_le_of_gt hgt) hh
  have hsub : Icc τ t ⊆ Icc a b := Icc_subset_Icc hτ.1.1 ht.2
  have husub : uIcc τ t ⊆ uIcc a b := by
    simpa only [uIcc_of_le hτt.le, uIcc_of_le hab] using hsub
  have huτ : AbsolutelyContinuousOnInterval u τ t := hu.mono husub
  have hnonpos : ∀ᵐ r ∂volume.restrict (Icc τ t), deriv u r ≤ 0 := by
    have hne : ∀ᵐ r : ℝ, r ≠ τ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hd,
      ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with r hdr hr hrne
    apply hdr
    by_contra! hrR
    have hrS : r ∈ S := ⟨⟨hτ.1.1.trans hr.1, hr.2⟩, hrR⟩
    exact (not_le_of_gt (hr.1.lt_of_ne' hrne)) (le_csSup hS_bdd hrS)
  have hint := intervalIntegral.integral_mono_ae_restrict hτt.le
    huτ.intervalIntegrable_deriv (intervalIntegrable_const (c := (0 : ℝ))) hnonpos
  rw [huτ.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
  have hτR : u τ ≤ R := hτ.2
  linarith

/-- An absolutely continuous Hilbert-space curve stays in a closed ball when its velocity
has nonpositive radial component outside that ball. This differs from [paperlib2026ae]
by using native absolute continuity, an explicit a.e. derivative, and a strict exterior
condition; no integral-velocity representation or completeness is assumed. -/
@[cite paperlib2026ae "Closed-Ball Positive Invariance" (relation := adapted)]
theorem norm_le_of_absolutelyContinuousOnInterval_ae_inner_nonpos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ → H} {a b R : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hR : 0 ≤ R) (ha : ‖γ a‖ ≤ R)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt γ v t ∧ (R < ‖γ t‖ → inner ℝ (γ t) v ≤ 0)) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := by
  have hsq : AbsolutelyContinuousOnInterval (fun t ↦ ‖γ t‖ ^ 2) a b :=
    hγ.comp_of_contDiffAt (φ := fun x ↦ ‖x‖ ^ 2)
      (fun _ _ ↦ (contDiff_norm_sq ℝ (n := 1) (E := H)).contDiffAt)
  have hbound := le_of_absolutelyContinuousOnInterval_ae_deriv_nonpos_above hab hsq
    (show ‖γ a‖ ^ 2 ≤ R ^ 2 by nlinarith [norm_nonneg (γ a)]) (by
      filter_upwards [hd] with t ⟨v, hv, hr⟩ ht
      rw [hv.norm_sq.deriv]
      have hrt : R < ‖γ t‖ := by nlinarith [norm_nonneg (γ t)]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hr hrt))
  intro t ht
  have hh := hbound t ht
  nlinarith [norm_nonneg (γ t)]

/-- **Forward invariance of closed balls for actual Carathéodory evolution.** The original
field has nonpositive radial component on the strict exterior almost everywhere in forward
time. This differs from [paperlib2026ae] by constructing the trajectory from the original
locally integrable field data, allowing arbitrary centers and infinite-dimensional Hilbert
spaces, and deriving the invariant-set assertion without a supplied trapping certificate. -/
@[main_result, cite paperlib2026ae "Closed-Ball Positive Invariance" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closedBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {s t : ℝ} (hst : s ≤ t) (c : H) (R : ℝ)
    (hinner : ∀ᵐ r ∂volume.restrict (Ici s),
      ∀ x, R < ‖x - c‖ → inner ℝ (x - c) (f r x) ≤ 0) :
    MapsTo (fun x ↦ hf.evolution s x t) (Metric.closedBall c R) (Metric.closedBall c R) := by
  intro x hx
  have hxR : ‖x - c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hR : 0 ≤ R := (norm_nonneg _).trans hxR
  have hγ : AbsolutelyContinuousOnInterval (fun r ↦ hf.evolution s x r - c) s t :=
    (hf.absolutelyContinuousOnInterval_evolution s x s t).sub
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hbound := norm_le_of_absolutelyContinuousOnInterval_ae_inner_nonpos hst hγ hR
    (by simpa only [hf.evolution_initial] using hxR) (by
      have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
      filter_upwards [hf.ae_hasDerivAt_evolution s x s t,
        ae_mono (Measure.restrict_mono hsub le_rfl) hinner] with r hd hr
      exact ⟨f r (hf.evolution s x r), hd.sub_const c, hr (hf.evolution s x r)⟩)
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hbound t (right_mem_Icc.mpr hst)

/-- **Affine exponential comparison for native absolutely continuous functions.**
This differs from [paperlib2026ae] by using the existing signed L¹ comparison theorem
and the native absolute-continuity predicate, with no supplied primitive representation. -/
@[main_result, cite paperlib2026ae "Affine Exponential Comparison" (relation := adapted)]
theorem le_affine_exp_of_absolutelyContinuousOnInterval_ae_deriv_le
    {u : ℝ → ℝ} {a b μ C : ℝ} (hμ : 0 < μ) (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), deriv u t ≤ -μ * u t + C) :
    ∀ t ∈ Icc a b,
      u t ≤ u a * Real.exp (-μ * (t - a)) + (C / μ) * (1 - Real.exp (-μ * (t - a))) := by
  let g := fun t ↦ u t - C / μ
  have hg : AbsolutelyContinuousOnInterval g a b :=
    hu.sub (LipschitzWith.const (C / μ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hgd : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv g t ≤ (-μ) * g t + 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hd] with t ht
    have hid : (-μ) * (u t - C / μ) = -μ * u t + C := by field_simp; ring
    simpa only [g, deriv_sub_const, add_zero, hid] using ht
  have hbound := le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le hg
    (integrableOn_zero (ε' := ℝ)) (integrableOn_const (hs := measure_Icc_lt_top.ne)) hgd
  intro t ht
  have hh : u t - C / μ ≤ (u a - C / μ) * Real.exp (-μ * (t - a)) := by
    simpa only [g, zero_mul, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) (-μ)] using hbound t ht
  nlinarith

/-- **Quantitative dissipativity for actual Carathéodory trajectories.** An a.e. quadratic
radial bound on the original field gives the exact exponential squared-distance envelope.
This differs from [paperlib2026ae] by deriving the Lyapunov derivative along the constructed
trajectory at any center, rather than assuming a curve or its dissipation certificate. -/
@[main_result, cite paperlib2026ae "Quadratic Lyapunov ultimate boundedness" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_quadratic_dissipativity_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {s t μ C : ℝ} (hst : s ≤ t) (hμ : 0 < μ) (c x : H)
    (hinner : ∀ᵐ r ∂volume.restrict (Ici s), ∀ y,
      inner ℝ (y - c) (f r y) ≤ -μ * ‖y - c‖ ^ 2 + C) :
    ‖hf.evolution s x t - c‖ ^ 2 ≤
      ‖x - c‖ ^ 2 * Real.exp (-(2 * μ) * (t - s)) +
        (C / μ) * (1 - Real.exp (-(2 * μ) * (t - s))) := by
  have hγ : AbsolutelyContinuousOnInterval (fun r ↦ hf.evolution s x r - c) s t :=
    (hf.absolutelyContinuousOnInterval_evolution s x s t).sub
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hsq : AbsolutelyContinuousOnInterval (fun r ↦ ‖hf.evolution s x r - c‖ ^ 2) s t :=
    hγ.comp_of_contDiffAt (φ := fun y ↦ ‖y‖ ^ 2)
      (fun _ _ ↦ (contDiff_norm_sq ℝ (n := 1) (E := H)).contDiffAt)
  have hderiv : ∀ᵐ r ∂volume.restrict (Icc s t),
      deriv (fun u ↦ ‖hf.evolution s x u - c‖ ^ 2) r ≤
        -(2 * μ) * ‖hf.evolution s x r - c‖ ^ 2 + 2 * C := by
    have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
    filter_upwards [hf.ae_hasDerivAt_evolution s x s t,
      ae_mono (Measure.restrict_mono hsub le_rfl) hinner] with r hd hr
    rw [(hd.sub_const c).norm_sq.deriv]
    nlinarith [hr (hf.evolution s x r)]
  have hh := le_affine_exp_of_absolutelyContinuousOnInterval_ae_deriv_le
    (by positivity : 0 < 2 * μ) hsq hderiv t (right_mem_Icc.mpr hst)
  have hratio : (2 * C) / (2 * μ) = C / μ := by ring
  simpa only [hf.evolution_initial, hratio] using hh

/-- **Input-to-state estimate for actual dissipative Carathéodory evolution.** The drift's
original a.e. radial dissipation, a locally integrable input, and its a.e. norm bound
construct the driven trajectory and give exponential transient decay plus an explicit
input gain. This differs from [paperlib2026ae] by deriving the Lyapunov inequality from
original drift, input and bounded-linear coupling data, without an assumed trajectory. -/
@[main_result, cite paperlib2026ae "Quadratic Lyapunov ultimate boundedness" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_norm_sub_le_of_bounded_input
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : ℝ → H → H} {k : ℝ → ℝ}
    (hf : IsLocallyCaratheodoryLipschitz f k) (B : U →L[ℝ] H)
    {u : ℝ → U} (hu : LocallyIntegrable u volume) {s t μ M : ℝ}
    (hst : s ≤ t) (hμ : 0 < μ) (hM : 0 ≤ M) (c x : H)
    (hd : ∀ᵐ r ∂volume.restrict (Ici s),
      ∀ y, inner ℝ (y - c) (f r y) ≤ -μ * ‖y - c‖ ^ 2)
    (hb : ∀ᵐ r ∂volume.restrict (Ici s), ‖u r‖ ≤ M) :
    ‖(hf.add_linear_input B hu).evolution s x t - c‖ ≤
      ‖x - c‖ * Real.exp (-(μ / 2) * (t - s)) + ‖B‖ * M / μ := by
  let G := ‖B‖ * M
  have hG : 0 ≤ G := mul_nonneg (norm_nonneg _) hM
  have hinner : ∀ᵐ r ∂volume.restrict (Ici s), ∀ y,
      inner ℝ (y - c) (f r y + B (u r)) ≤ -(μ / 2) * ‖y - c‖ ^ 2 + G ^ 2 / (2 * μ) := by
    filter_upwards [hd, hb] with r hr hbr
    intro y
    have hBu : ‖B (u r)‖ ≤ G :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbr (norm_nonneg _))
    have hforcing : inner ℝ (y - c) (B (u r)) ≤ ‖y - c‖ * G :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBu (norm_nonneg _))
    have hyoung := two_mul_le_add_mul_sq (a := ‖y - c‖) (b := G) hμ
    have hC : G ^ 2 / (2 * μ) = μ⁻¹ * G ^ 2 / 2 := by ring
    rw [inner_add_right, hC]
    nlinarith [hr y]
  have hh := (hf.add_linear_input B hu).evolution_quadratic_dissipativity_bound hst
    (by positivity : 0 < μ / 2) c x hinner
  have hratio : (G ^ 2 / (2 * μ)) / (μ / 2) = (G / μ) ^ 2 := by ring
  have hexponent : -(2 * (μ / 2)) * (t - s) = -μ * (t - s) := by ring
  rw [hratio, hexponent] at hh
  let e := Real.exp (-(μ / 2) * (t - s))
  have he : 0 ≤ e := Real.exp_nonneg _
  have he2 : e ^ 2 = Real.exp (-μ * (t - s)) := by
    dsimp [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← he2] at hh
  have hcross : 0 ≤ ‖x - c‖ * e * (G / μ) := by positivity
  have hnonneg : 0 ≤ ‖x - c‖ * e + G / μ := by positivity
  change ‖(hf.add_linear_input B hu).evolution s x t - c‖ ≤ ‖x - c‖ * e + G / μ
  nlinarith [sq_nonneg (G / μ * e), norm_nonneg
    ((hf.add_linear_input B hu).evolution s x t - c)]

/-- Actual bounded-input trajectories eventually enter every strict enlargement of the
explicit input-gain ball. This differs from [paperlib2026ae] by deriving the ultimate bound
from original drift, input and coupling data and the constructed input-to-state estimate. -/
@[cite paperlib2026ae "Quadratic Lyapunov ultimate boundedness" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.eventually_norm_sub_lt_of_bounded_input
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : ℝ → H → H} {k : ℝ → ℝ}
    (hf : IsLocallyCaratheodoryLipschitz f k) (B : U →L[ℝ] H)
    {u : ℝ → U} (hu : LocallyIntegrable u volume) {s μ M : ℝ}
    (hμ : 0 < μ) (hM : 0 ≤ M) (c x : H)
    (hd : ∀ᵐ r ∂volume.restrict (Ici s),
      ∀ y, inner ℝ (y - c) (f r y) ≤ -μ * ‖y - c‖ ^ 2)
    (hb : ∀ᵐ r ∂volume.restrict (Ici s), ‖u r‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ‖(hf.add_linear_input B hu).evolution s x t - c‖ < ‖B‖ * M / μ + ε := by
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-(μ / 2) * (t - s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (half_pos hμ)))
  have hlim : Tendsto (fun t : ℝ ↦ ‖x - c‖ * Real.exp (-(μ / 2) * (t - s)) + ‖B‖ * M / μ)
      atTop (𝓝 (‖B‖ * M / μ)) := by
    simpa only [mul_zero, zero_add] using (he.const_mul ‖x - c‖).add_const (‖B‖ * M / μ)
  filter_upwards [eventually_ge_atTop s,
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with t ht hlt
  exact (hf.evolution_norm_sub_le_of_bounded_input B hu ht hμ hM c x hd hb).trans_lt hlt

end ODE
