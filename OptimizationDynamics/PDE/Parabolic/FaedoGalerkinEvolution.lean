/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Contracting
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
public import OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Faedo–Galerkin & Lions–Magenes Non-Autonomous Parabolic Evolution

Formalizes existence, energy estimates, backward adjoint well-posedness, and stability for
non-autonomous linear parabolic evolution equations on an arbitrary separable Gelfand triple
`E : EvolutionTriple V H` (reusing `EvolutionTriple` and `nonautonomous_parabolic_energy_le`
from `LionsMagenesTrace` and weak sequential compactness from `EberleinSmulian`), following
[evans2010], §7.1.2, and [brezis2011]:

1. **Gelfand Triple Density (`dualEmbed_denseRange`)**: `E.dualEmbed : H →L[ℝ] StrongDual ℝ V`
   has dense range for any `EvolutionTriple V H`.
2. **Exact Fubini Energy Identity (`bochner_norm_sq_sub`, `bochner_exp_norm_sq_sub`)**:
   for any Bochner antiderivative `c(t) = c₀ + ∫₀ᵗ h(s) ds` with `h ∈ L¹(0, T; E)`.
3. **Global Carathéodory Linear ODE (`linear_caratheodory_ode_exists`)**:
   solves `c(t) = c₀ + ∫₀ᵗ (g(s) - A(s) c(s)) ds` globally on `[0, T]` via the Banach fixed-point
   theorem in the Bielecki weighted norm (zero time-differentiability assumption on `A`).
4. **Faedo–Galerkin Existence (`faedo_galerkin_exists`)**:
   zero symmetry and zero time-differentiability assumptions on `a(t)`; extracts a weakly
   convergent subsequence in `Lp V 2 (volume.restrict (Icc 0 T))`, passes to the limit against all
   `v ∈ V` and `φ ∈ C¹([0, T])` with `φ(T) = 0`, and inherits the exponentially weighted energy
   bound via weak lower semicontinuity.
5. **Backward Adjoint Existence (`faedo_galerkin_adjoint_exists`)** and **Energy Stability
   (`parabolic_energy_equality_and_stability`)**.

Cites only verified keys [evans2010] and [brezis2011].
-/

@[expose] public section

set_option linter.style.longFile 1800

noncomputable section

open Metric Set Filter Topology MeasureTheory Module
open scoped BigOperators InnerProductSpace ENNReal

namespace OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution

open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace

/-! ### Section 1: Gelfand triple density, small helpers, and Fubini energy identity -/

section Helpers

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Density of `E.dualEmbed : H →L[ℝ] StrongDual ℝ V` from injectivity of `E.ι` and reflexivity
of the Hilbert space `V`. -/
theorem dualEmbed_denseRange (E : EvolutionTriple V H) : DenseRange E.dualEmbed := by
  let R := LinearMap.range E.dualEmbed.toLinearMap
  have hcl : R.topologicalClosure = ⊤ := by
    let e := InnerProductSpace.toDual ℝ V
    let S : Submodule ℝ V := Submodule.map e.symm.toLinearMap R
    have hS_orth : Sᗮ = ⊥ := eq_bot_iff.mpr fun v hv ↦
      E.ι_injective (by
        have hmem : e.symm (E.dualEmbed (E.ι v)) ∈ S :=
          ⟨E.dualEmbed (E.ι v), ⟨E.ι v, rfl⟩, rfl⟩
        have h0 : ⟪e.symm (E.dualEmbed (E.ι v)), v⟫_ℝ = 0 := hv _ hmem
        have heq : ⟪e.symm (E.dualEmbed (E.ι v)), v⟫_ℝ = E.dualEmbed (E.ι v) v := by
          rw [← InnerProductSpace.toDual_apply_apply]
          exact congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ v) (e.apply_symm_apply _)
        rw [heq, E.dualEmbed_apply, inner_self_eq_zero] at h0
        simpa [map_zero] using h0)
    have hS_dense : S.topologicalClosure = ⊤ := by
      rw [← Submodule.bot_orthogonal_eq_top, ← hS_orth, Submodule.orthogonal_orthogonal_eq_closure]
    rw [eq_top_iff]; intro ℓ _
    have hmem : e.symm ℓ ∈ S.topologicalClosure := hS_dense ▸ trivial
    have himg : e (e.symm ℓ) ∈ R.topologicalClosure :=
      closure_minimal (by
        rintro _ ⟨_, ⟨ℓ', hℓ', rfl⟩, rfl⟩
        exact Submodule.le_topologicalClosure R (by simpa using hℓ'))
        (Submodule.isClosed_topologicalClosure R)
        (image_closure_subset_closure_image e.continuous ⟨e.symm ℓ, hmem, rfl⟩)
    simpa using himg
  intro ℓ
  have : ℓ ∈ R.topologicalClosure := hcl.symm ▸ Submodule.mem_top
  exact this

private lemma continuousOn_bound_nonneg {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, |f s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).isBounded.subset_closedBall 0
  refine ⟨max B 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have h1 := mem_closedBall_zero_iff.mp (hB ⟨s, hs, rfl⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private lemma norm_continuousOn_bound_nonneg {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ‖f s‖ ≤ B := by
  obtain ⟨B, hB, hbd⟩ := continuousOn_bound_nonneg hf.norm
  exact ⟨B, hB, fun s hs ↦ by simpa [abs_of_nonneg (norm_nonneg _)] using hbd s hs⟩

private lemma aestronglyMeasurable_dite_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (c : C(Icc (0 : ℝ) T, E)) {s_set : Set ℝ} (hs_sub : s_set ⊆ Icc 0 T)
    (hs_meas : MeasurableSet s_set) :
    AEStronglyMeasurable (fun s ↦ if hs : s ∈ Icc 0 T then c ⟨s, hs⟩ else 0)
      (volume.restrict s_set) := by
  refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) hs_meas
  have hsT : s ∈ Icc 0 T := hs_sub hs
  have hsub : ContinuousWithinAt (fun x : Icc (0 : ℝ) T ↦ c x) univ ⟨s, hsT⟩ :=
    c.continuous.continuousWithinAt
  rw [Metric.continuousWithinAt_iff] at hsub ⊢
  intro ε hε; obtain ⟨δ, hδ, hd⟩ := hsub ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  simp only [hs_sub hr, hsT, ↓reduceDIte]
  exact hd trivial (by simpa [Subtype.dist_eq] using hdist)

private lemma aestronglyMeasurable_clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {A : ℝ → E →L[ℝ] F} {u : ℝ → E}
    (hA : AEStronglyMeasurable A μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun s ↦ A s (u s)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
    (hA.prodMk hu)

private lemma lp_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (z : Lp E 2 μ) : Integrable (fun s ↦ ‖z s‖ ^ 2) μ :=
  ((Lp.memLp z).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
    (Eventually.of_forall fun _ ↦ Real.rpow_two _)

private lemma l2_norm_sq_eq_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} (z : Lp E 2 μ) :
    ‖z‖ ^ 2 = ∫ s, ‖z s‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

private lemma lp_norm_sq_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (z : Lp E 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ‖z‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖z s‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral z, intervalIntegral.integral_of_le hT,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma lp_norm_integrable_Ioc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (z : Lp E 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn (fun s ↦ ‖z s‖) (Ioc 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
  have h1 : Integrable (fun s ↦ ‖z s‖) (volume.restrict (Icc 0 T)) :=
    ((Lp.memLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  exact h1.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

private lemma lp_integral_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (z : Lp E 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∫ s in (0 : ℝ)..T, ‖z s‖ ≤ Real.sqrt T * ‖z‖ := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hsq_int : Integrable (fun s ↦ ‖z s‖ ^ 2) μT := lp_integrable_norm_sq z
  have h_int : Integrable (fun s ↦ ‖z s‖) μT :=
    ((Lp.memLp (μ := μT) z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hcs : ∀ a : ℝ, 0 ≤ a →
      2 * a * ∫ s, ‖z s‖ ∂μT ≤ a ^ 2 * T + ‖z‖ ^ 2 := fun a ha ↦ by
    have hpt : ∀ s : ℝ, 2 * a * ‖z s‖ ≤ a ^ 2 + ‖z s‖ ^ 2 := fun s ↦ by
      nlinarith [sq_nonneg (a - ‖z s‖)]
    have hle := integral_mono (h_int.const_mul (2 * a))
      ((integrable_const (a ^ 2) (μ := μT)).add hsq_int) hpt
    rw [integral_const_mul] at hle
    have hadd : ∫ s, (a ^ 2 + ‖z s‖ ^ 2) ∂μT = a ^ 2 * T + ‖z‖ ^ 2 := by
      rw [integral_add (integrable_const (a ^ 2) (μ := μT)) hsq_int, integral_const,
        ← l2_norm_sq_eq_integral (μ := μT) z]
      have hvol : μT.real univ = T := by simp [μT, Measure.real, Real.volume_Icc, hT]
      rw [hvol, smul_eq_mul, mul_comm]
    exact hle.trans_eq hadd
  by_cases hT0 : T = 0
  · subst hT0; simp
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hspec := hcs (‖z‖ / Real.sqrt T) (by positivity)
    have hsqT : (‖z‖ / Real.sqrt T) ^ 2 * T = ‖z‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hTpos.le, div_mul_cancel₀ _ hTpos.ne']
    rw [hsqT] at hspec
    have hpos : 0 < 2 * (‖z‖ / Real.sqrt T) ∨ ‖z‖ = 0 := by
      by_cases hz : ‖z‖ = 0
      · exact Or.inr hz
      · exact Or.inl (mul_pos two_pos (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
          (Real.sqrt_pos.mpr hTpos)))
    rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rcases hpos with hp | hz0
    · have hmul : 2 * (‖z‖ / Real.sqrt T) * ∫ s, ‖z s‖ ∂μT ≤
          2 * (‖z‖ / Real.sqrt T) * (Real.sqrt T * ‖z‖) := by
        have : 2 * (‖z‖ / Real.sqrt T) * (Real.sqrt T * ‖z‖) = 2 * ‖z‖ ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr hTpos).ne']
        linarith
      have hle2 : 2 * (‖z‖ / Real.sqrt T) * ∫ s, ‖z s‖ ∂μT ≤ 2 * ‖z‖ ^ 2 := by linarith [hspec]
      exact le_of_mul_le_mul_left (by linarith [hle2, hmul]) hp
    · have hsq0 : ∫ s, ‖z s‖ ^ 2 ∂μT = 0 := by rw [← l2_norm_sq_eq_integral z, hz0]; norm_num
      have hae : (fun s ↦ ‖z s‖ ^ 2) =ᵐ[μT] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hsq0
      have h0 : ∫ s, ‖z s‖ ∂μT = 0 :=
        integral_eq_zero_of_ae (hae.mono fun s hs ↦ sq_eq_zero_iff.mp hs)
      rw [h0, hz0, mul_zero]

private lemma measurePreserving_sub_left_Icc (T : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ T - s)
      (volume.restrict (Icc 0 T)) (volume.restrict (Icc 0 T)) := by
  have hmp := Measure.measurePreserving_sub_left (μ := (volume : Measure ℝ)) T
  have hpre : (fun s : ℝ ↦ T - s) ⁻¹' Icc 0 T = Icc 0 T := by
    ext s; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hm : Measurable (fun s : ℝ ↦ T - s) := measurable_const.sub measurable_id
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
    show (fun x : ℝ ↦ T - x) ⁻¹' s ∩ Icc 0 T = (fun x : ℝ ↦ T - x) ⁻¹' (s ∩ Icc 0 T) by
      rw [Set.preimage_inter, hpre],
    ← Measure.map_apply hm (hs.inter measurableSet_Icc), hmp.map_eq]

/-- **Exact Fubini Energy Identity** for any Bochner antiderivative
`c(t) = c₀ + ∫₀ᵗ h(s) ds` with `h ∈ L¹(0, T; E)` in a real Hilbert space `E`:
`‖c(t)‖² - ‖c₀‖² = 2 ∫₀ᵗ ⟪h(s), c(s)⟫ ds` for all `t ∈ [0, T]`. -/
theorem bochner_norm_sq_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {h : ℝ → E} {c₀ : E}
    (hh : IntegrableOn h (Icc 0 T) volume) :
    let c : ℝ → E := fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, h s
    ∀ t ∈ Icc 0 T,
      ‖c t‖ ^ 2 - ‖c₀‖ ^ 2 = 2 * ∫ s in (0 : ℝ)..t, ⟪h s, c s⟫_ℝ := by
  intro c t ht
  have hht : IntegrableOn h (Icc 0 t) volume := hh.mono_set (Icc_subset_Icc le_rfl ht.2)
  have hh_u : IntervalIntegrable h volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact hht.mono_set Ioc_subset_Icc_self
  set d : E := ∫ s in (0 : ℝ)..t, h s
  have hnorm_expand : ‖c t‖ ^ 2 - ‖c₀‖ ^ 2 = 2 * ⟪d, c₀⟫_ℝ + ‖d‖ ^ 2 := by
    change ‖c₀ + d‖ ^ 2 - ‖c₀‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_comm c₀ d]; ring
  have hlin : ∫ s in (0 : ℝ)..t, ⟪h s, c₀⟫_ℝ = ⟪d, c₀⟫_ℝ := by
    calc ∫ s in (0 : ℝ)..t, ⟪h s, c₀⟫_ℝ
        = ∫ s in (0 : ℝ)..t, ⟪c₀, h s⟫_ℝ :=
          intervalIntegral.integral_congr fun _ _ ↦ real_inner_comm _ _
      _ = ⟪c₀, d⟫_ℝ := (innerSL ℝ c₀).intervalIntegral_comp_comm hh_u
      _ = ⟪d, c₀⟫_ℝ := real_inner_comm _ _
  have hquad : ‖d‖ ^ 2 = 2 * ∫ s in (0 : ℝ)..t, ⟪h s, ∫ r in (0 : ℝ)..s, h r⟫_ℝ := by
    let μt : Measure ℝ := volume.restrict (Icc 0 t)
    have hht' : Integrable h μt := hht
    have hd_eq : d = ∫ s, h s ∂μt := by
      change (∫ s in (0 : ℝ)..t, h s) = _
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ⟪h p.1, h p.2⟫_ℝ) (μt.prod μt) :=
      (hht'.norm.mul_prod hht'.norm).mono'
        (hht'.aestronglyMeasurable.comp_fst.inner hht'.aestronglyMeasurable.comp_snd)
        (Eventually.of_forall fun p ↦ abs_real_inner_le_norm (h p.1) (h p.2))
    have hsq_fub : ‖d‖ ^ 2 = ∫ p : ℝ × ℝ, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt) := by
      rw [integral_prod _ hprod_int, ← real_inner_self_eq_norm_sq, hd_eq]
      calc ⟪∫ s, h s ∂μt, ∫ r, h r ∂μt⟫_ℝ
          = (innerSL ℝ (∫ r, h r ∂μt)) (∫ s, h s ∂μt) := real_inner_comm _ _
        _ = ∫ s, (innerSL ℝ (∫ r, h r ∂μt)) (h s) ∂μt :=
            ((innerSL ℝ (∫ r, h r ∂μt)).integral_comp_comm hht').symm
        _ = ∫ s, ⟪h s, ∫ r, h r ∂μt⟫_ℝ ∂μt :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
        _ = ∫ s, ∫ r, ⟪h s, h r⟫_ℝ ∂μt ∂μt :=
            integral_congr_ae (Eventually.of_forall fun s ↦
              ((innerSL ℝ (h s)).integral_comp_comm hht').symm)
    let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    let S₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
    have hsplit : ∫ p, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt) =
        (∫ p in S₁, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt)) +
          ∫ p in S₂, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt) := by
      rw [← setIntegral_union (s := S₁) (t := S₂)
        (Set.disjoint_left.mpr fun _ (h1 : _ ≤ _) (h2 : _ < _) ↦ not_lt_of_ge h1 h2) hS₂
        hprod_int.integrableOn hprod_int.integrableOn,
        show S₁ ∪ S₂ = Set.univ from Set.eq_univ_iff_forall.mpr fun p ↦ le_or_gt p.2 p.1,
        setIntegral_univ]
    have hdiag_zero : (μt.prod μt) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have h0 : ∀ s : ℝ, μt {r : ℝ | s = r} = 0 := fun s ↦ by
        rw [show ({r : ℝ | s = r} : Set ℝ) = {s} by ext r; exact eq_comm]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
      simp
    have hsym_eq : ∫ p in S₂, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt) =
        ∫ p in S₁, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt) := by
      have h1 := (Measure.measurePreserving_swap (μ := μt) (ν := μt)).setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding (fun p : ℝ × ℝ ↦ ⟪h p.1, h p.2⟫_ℝ) S₂
      rw [← h1]
      have hae : (Prod.swap ⁻¹' S₂ : Set (ℝ × ℝ)) =ᵐ[μt.prod μt] S₁ := by
        change ∀ᵐ p ∂(μt.prod μt), (p ∈ Prod.swap ⁻¹' S₂) = (p ∈ S₁)
        rw [ae_iff]
        refine measure_mono_null (t := {p : ℝ × ℝ | p.1 = p.2}) (fun p hp ↦ ?_) hdiag_zero
        simp only [Set.mem_ofPred_eq] at hp ⊢
        by_contra hne
        exact hp (propext ⟨fun hlt : p.2 < p.1 ↦ le_of_lt hlt,
          fun hle : p.2 ≤ p.1 ↦ lt_of_le_of_ne hle (Ne.symm hne)⟩)
      rw [setIntegral_congr_set hae]
      exact setIntegral_congr_fun hS₁ fun _ _ ↦ real_inner_comm _ _
    have hS₁_eval : ∫ p in S₁, ⟪h p.1, h p.2⟫_ℝ ∂(μt.prod μt) =
        ∫ s in (0 : ℝ)..t, ⟪h s, ∫ r in (0 : ℝ)..s, h r⟫_ℝ := by
      rw [← integral_indicator hS₁, integral_prod _ (hprod_int.indicator hS₁),
        intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [show (fun r ↦ S₁.indicator (fun p : ℝ × ℝ ↦ ⟪h p.1, h p.2⟫_ℝ) (s, r)) =
          (Iic s).indicator (fun r ↦ ⟪h s, h r⟫_ℝ) by
            ext r; by_cases hr : r ≤ s <;> simp [S₁, hr],
        integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic s ∩ Icc 0 t = Icc 0 s by ext r; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]
      exact (innerSL ℝ (h s)).intervalIntegral_comp_comm
        (hh_u.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl hs.2))
    rw [hsq_fub, hsplit, hsym_eq, hS₁_eval]; ring
  have hsplit_c : ∫ s in (0 : ℝ)..t, ⟪h s, c s⟫_ℝ =
      (∫ s in (0 : ℝ)..t, ⟪h s, c₀⟫_ℝ) + ∫ s in (0 : ℝ)..t, ⟪h s, ∫ r in (0 : ℝ)..s, h r⟫_ℝ := by
    have hi1 : IntervalIntegrable (fun s ↦ ⟪h s, c₀⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      refine (((innerSL ℝ c₀).integrable_comp (hht.mono_set Ioc_subset_Icc_self))).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    have hcont_int : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, h r) (Icc 0 t) :=
      (intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le ht.1]; exact hht)).mono (by rw [uIcc_of_le ht.1])
    obtain ⟨B, hB_nn, hB⟩ := norm_continuousOn_bound_nonneg hcont_int
    have hi2 : IntervalIntegrable (fun s ↦ ⟪h s, ∫ r in (0 : ℝ)..s, h r⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      refine ((hht.mono_set Ioc_subset_Icc_self).norm.const_mul B).mono'
        ((hht.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.inner
          ((hcont_int.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      calc ‖⟪h s, ∫ r in (0 : ℝ)..s, h r⟫_ℝ‖
          ≤ ‖h s‖ * ‖∫ r in (0 : ℝ)..s, h r‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h s‖ * B := mul_le_mul_of_nonneg_left (hB s (Ioc_subset_Icc_self hs)) (norm_nonneg _)
        _ = B * ‖h s‖ := mul_comm _ _
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ inner_add_right _ _ _
  rw [hnorm_expand, hsplit_c, hlin, hquad]; ring

/-- Exponentially weighted **Bochner energy identity** for `c(t) = c₀ + ∫₀ᵗ h(s) ds`:
`e^{-2 λ t} ‖c(t)‖² - ‖c₀‖² = ∫₀ᵗ e^{-2 λ s} (2 ⟪h s, c s⟫ - 2 λ ‖c s‖²) ds`. -/
lemma bochner_exp_norm_sq_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T lam : ℝ} {h : ℝ → E} {c₀ : E}
    (hh : IntegrableOn h (Icc 0 T) volume) :
    let c : ℝ → E := fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, h s
    ∀ t ∈ Icc 0 T,
      Real.exp (-2 * lam * t) * ‖c t‖ ^ 2 - ‖c₀‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (2 * ⟪h s, c s⟫_ℝ - 2 * lam * ‖c s‖ ^ 2) := by
  intro c t ht
  have hht : IntegrableOn h (Icc 0 t) volume := hh.mono_set (Icc_subset_Icc le_rfl ht.2)
  have hh_u : IntervalIntegrable h volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact hht.mono_set Ioc_subset_Icc_self
  have hc_cont : ContinuousOn c (Icc 0 t) :=
    continuousOn_const.add
      ((intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le ht.1]; exact hht)).mono (by rw [uIcc_of_le ht.1]))
  obtain ⟨B, hB_nn, hB⟩ := norm_continuousOn_bound_nonneg hc_cont
  let g : ℝ → ℝ := fun s ↦ 2 * ⟪h s, c s⟫_ℝ
  let φ : ℝ → ℝ := fun s ↦ ‖c₀‖ ^ 2 + ∫ r in (0 : ℝ)..s, g r
  have hg_int : IntervalIntegrable g volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine ((hht.mono_set Ioc_subset_Icc_self).norm.const_mul (2 * B)).mono'
      (aestronglyMeasurable_const.mul
        ((hht.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.inner
          ((hc_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    calc ‖g s‖ = 2 * |⟪h s, c s⟫_ℝ| := by
          dsimp [g]; rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (‖h s‖ * ‖c s‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
      _ ≤ 2 * (‖h s‖ * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hB s (Ioc_subset_Icc_self hs)) (norm_nonneg _)) two_pos.le
      _ = 2 * B * ‖h s‖ := by ring
  have hφ_eq : ∀ s ∈ Icc 0 t, φ s = ‖c s‖ ^ 2 := fun s hs ↦ by
    have he := bochner_norm_sq_sub (c₀ := c₀) hh s ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [φ, g]; rw [intervalIntegral.integral_const_mul]; linarith
  let μt : Measure ℝ := volume.restrict (Icc 0 t)
  have hg_m : Integrable g μt :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hg_int)
  have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-2 * lam * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨Be, hBe_nn, hBe⟩ := continuousOn_bound_nonneg (he_cont.continuousOn (s := Icc 0 t))
  have hφ_m : Integrable (fun s ↦ Real.exp (-2 * lam * s) * g s) μt :=
    (hg_m.norm.const_mul Be).mono' (he_cont.aestronglyMeasurable.mul hg_m.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hBe s hs) (norm_nonneg _))
  have hFub : ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (-2 * lam * φ s) =
      Real.exp (-2 * lam * t) * φ t - φ 0 -
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * g s := by
    have hde : ∀ r : ℝ,
        HasDerivAt (fun s ↦ Real.exp (-2 * lam * s)) (-2 * lam * Real.exp (-2 * lam * r)) r :=
      fun r ↦ ((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id' r).const_mul (-2 * lam))).congr_deriv
        (by ring)
    have hconst : ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) * ‖c₀‖ ^ 2 =
        (Real.exp (-2 * lam * t) - 1) * ‖c₀‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hde r)
          ((continuous_const.mul he_cont).intervalIntegrable 0 t), mul_zero, Real.exp_zero]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        (-2 * lam * Real.exp (-2 * lam * p.1)) * g p.2) (μt.prod μt) :=
      (((continuous_const.mul he_cont).continuousOn.integrableOn_Icc).norm.mul_prod hg_m.norm).mono'
        (((continuous_const.mul he_cont).aestronglyMeasurable.comp_fst).mul
          hg_m.aestronglyMeasurable.comp_snd)
        (Eventually.of_forall fun p ↦ by rw [norm_mul]; exact le_rfl)
    let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
    have hiter : ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) *
          (∫ r in (0 : ℝ)..s, g r) =
        ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * g r := by
      have h1 : ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) *
            (∫ r in (0 : ℝ)..s, g r) =
          ∫ p in S₁, (-2 * lam * Real.exp (-2 * lam * p.1)) * g p.2 ∂(μt.prod μt) := by
        rw [← integral_indicator hS₁, integral_prod _ (hprod_int.indicator hS₁),
          intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [show (fun r ↦ S₁.indicator (fun p : ℝ × ℝ ↦
            (-2 * lam * Real.exp (-2 * lam * p.1)) * g p.2) (s, r)) =
            (Iic s).indicator (fun r ↦ (-2 * lam * Real.exp (-2 * lam * s)) * g r) by
              ext r; by_cases hr : r ≤ s <;> simp [S₁, hr],
          integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          show Iic s ∩ Icc 0 t = Icc 0 s by ext r; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1,
          intervalIntegral.integral_const_mul]
        dsimp only [g]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h2 : ∫ p in S₁, (-2 * lam * Real.exp (-2 * lam * p.1)) * g p.2 ∂(μt.prod μt) =
          ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * g r := by
        rw [← integral_indicator hS₁, integral_prod_symm _ (hprod_int.indicator hS₁),
          intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [show (fun s ↦ S₁.indicator (fun p : ℝ × ℝ ↦
            (-2 * lam * Real.exp (-2 * lam * p.1)) * g p.2) (s, r)) =
            (Ici r).indicator (fun s ↦ (-2 * lam * Real.exp (-2 * lam * s)) * g r) by
              ext s; by_cases hs : r ≤ s <;> simp [S₁, hs],
          integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          show Ici r ∩ Icc 0 t = Icc r t by ext s; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans h1, h2⟩⟩,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
          intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hde s)
            ((continuous_const.mul he_cont).intervalIntegrable r t)]
      exact h1.trans h2
    have hsplit_lhs : ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (-2 * lam * φ s) =
        (∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) * ‖c₀‖ ^ 2) +
          ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) * (∫ r in (0 : ℝ)..s, g r) := by
      have hi_c : IntervalIntegrable
          (fun s ↦ (-2 * lam * Real.exp (-2 * lam * s)) * ‖c₀‖ ^ 2) volume 0 t :=
        ((continuous_const.mul he_cont).mul continuous_const).intervalIntegrable 0 t
      have hi_g : IntervalIntegrable
          (fun s ↦ (-2 * lam * Real.exp (-2 * lam * s)) * (∫ r in (0 : ℝ)..s, g r)) volume 0 t :=
        (((continuous_const.mul he_cont).continuousOn.mul
          ((intervalIntegral.continuousOn_primitive_interval
            (by rw [uIcc_of_le ht.1]; exact hg_m)).mono
            (by rw [uIcc_of_le ht.1]))).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      rw [← intervalIntegral.integral_add hi_c hi_g]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [φ]; ring
    have hsplit_rhs :
        ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * g r =
        Real.exp (-2 * lam * t) * (∫ r in (0 : ℝ)..t, g r) -
          ∫ r in (0 : ℝ)..t, Real.exp (-2 * lam * r) * g r := by
      have hi2 : IntervalIntegrable (fun r ↦ Real.exp (-2 * lam * r) * g r) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
        exact hφ_m.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      rw [show (fun r ↦ (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * g r) =
          (fun r ↦ Real.exp (-2 * lam * t) * g r - Real.exp (-2 * lam * r) * g r) by
            ext r; ring,
        intervalIntegral.integral_sub (hg_int.const_mul _) hi2, intervalIntegral.integral_const_mul]
    rw [hsplit_lhs, hconst, hiter, hsplit_rhs]
    dsimp [φ]; rw [intervalIntegral.integral_same, add_zero]; ring
  have hi_g : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact hφ_m.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hi_φ : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * (-2 * lam * φ s)) volume 0 t :=
    ((he_cont.continuousOn.mul
      (continuousOn_const.mul ((hc_cont.norm.pow 2).congr fun s hs ↦ hφ_eq s hs))).mono
      (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hφ0 : φ 0 = ‖c₀‖ ^ 2 := by simp [φ]
  have hφt : φ t = ‖c t‖ ^ 2 := hφ_eq t ⟨ht.1, le_rfl⟩
  calc Real.exp (-2 * lam * t) * ‖c t‖ ^ 2 - ‖c₀‖ ^ 2
      = Real.exp (-2 * lam * t) * φ t - φ 0 := by rw [hφt, hφ0]
    _ = (∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * g s) +
          ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (-2 * lam * φ s) := by linarith
    _ = ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (g s - 2 * lam * φ s) := by
          rw [← intervalIntegral.integral_add hi_g hi_φ]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (2 * ⟪h s, c s⟫_ℝ - 2 * lam * ‖c s‖ ^ 2) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.1] at hs; rw [hφ_eq s hs]

/-- Integration by parts for a scalar Bochner antiderivative `α(t) = α₀ + ∫₀ᵗ h(s) ds` against
`φ ∈ C¹([0, T])` with `φ(T) = 0`. -/
lemma scalar_ibp_of_integral {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ} {α₀ : ℝ}
    (hh : IntegrableOn h (Icc 0 T) volume) {φ : ℝ → ℝ}
    (hφ_d : ∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s)
    (hφ'_c : ContinuousOn (deriv φ) (Icc 0 T))
    (hφT : φ T = 0) :
    -(∫ s in (0 : ℝ)..T, (α₀ + ∫ r in (0 : ℝ)..s, h r) * deriv φ s) =
      φ 0 * α₀ + ∫ s in (0 : ℝ)..T, h s * φ s := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have hh_m : Integrable h μT := hh
  have hh_u : IntervalIntegrable h volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]; exact hh.mono_set Ioc_subset_Icc_self
  have hconst : ∫ s in (0 : ℝ)..T, α₀ * deriv φ s = -φ 0 * α₀ := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hφ_d r (by rwa [uIcc_of_le hT] at hr))
        (hφ'_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable, hφT]
    ring
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv φ p.1 * h p.2) (μT.prod μT) :=
    ((hφ'_c.integrableOn_Icc).norm.mul_prod hh_m.norm).mono'
      (((hφ'_c.aestronglyMeasurable measurableSet_Icc).comp_fst).mul
        hh_m.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ by rw [norm_mul])
  let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
  have hiter : ∫ s in (0 : ℝ)..T, (∫ r in (0 : ℝ)..s, h r) * deriv φ s =
      -(∫ r in (0 : ℝ)..T, h r * φ r) := by
    have h1 : ∫ s in (0 : ℝ)..T, (∫ r in (0 : ℝ)..s, h r) * deriv φ s =
        ∫ p in S₁, deriv φ p.1 * h p.2 ∂(μT.prod μT) := by
      rw [← integral_indicator hS₁, integral_prod _ (hprod_int.indicator hS₁),
        intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [show (fun r ↦ S₁.indicator (fun p : ℝ × ℝ ↦ deriv φ p.1 * h p.2) (s, r)) =
          (Iic s).indicator (fun r ↦ deriv φ s * h r) by
            ext r; by_cases hr : r ≤ s <;> simp [S₁, hr],
        integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic s ∩ Icc 0 T = Icc 0 s by ext r; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1,
        intervalIntegral.integral_const_mul, mul_comm]
    have h2 : ∫ p in S₁, deriv φ p.1 * h p.2 ∂(μT.prod μT) = -(∫ r in (0 : ℝ)..T, h r * φ r) := by
      rw [← integral_indicator hS₁, integral_prod_symm _ (hprod_int.indicator hS₁),
        intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [show (fun s ↦ S₁.indicator (fun p : ℝ × ℝ ↦ deriv φ p.1 * h p.2) (s, r)) =
          (Ici r).indicator (fun s ↦ deriv φ s * h r) by
            ext s; by_cases hs : r ≤ s <;> simp [S₁, hs],
        integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        show Ici r ∩ Icc 0 T = Icc r T by ext s; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans h1, h2⟩⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hφ_d s (by rw [uIcc_of_le hr.2] at hs; exact ⟨hr.1.trans hs.1, hs.2⟩))
          (hφ'_c.mono
            (by rw [uIcc_of_le hr.2]; exact Icc_subset_Icc hr.1 le_rfl)).intervalIntegrable,
        hφT]
      ring
    exact h1.trans h2
  have hi1 : IntervalIntegrable (fun s ↦ α₀ * deriv φ s) volume 0 T :=
    ((continuousOn_const.mul hφ'_c).mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ (∫ r in (0 : ℝ)..s, h r) * deriv φ s) volume 0 T :=
    ((((intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le hT]; exact hh)).mono
      (by rw [uIcc_of_le hT])).mul hφ'_c).mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hsplit : ∫ s in (0 : ℝ)..T, (α₀ + ∫ r in (0 : ℝ)..s, h r) * deriv φ s =
      (∫ s in (0 : ℝ)..T, α₀ * deriv φ s) +
        ∫ s in (0 : ℝ)..T, (∫ r in (0 : ℝ)..s, h r) * deriv φ s := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsplit, hconst, hiter]; ring

end Helpers

/-! ### Section 2: Global Carathéodory linear ODE via Bielecki contraction -/

section GalerkinODE

/-- Global solution of the Carathéodory linear integral equation
`c(t) = c₀ + ∫₀ᵗ (g(s) - A(s) c(s)) ds` on `[0, T]` in any complete normed real space `E`,
for any bounded measurable operator family `A : ℝ → E →L[ℝ] E` and `g ∈ L¹(0, T; E)`. -/
theorem linear_caratheodory_ode_exists {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (A : ℝ → E →L[ℝ] E) (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (g : ℝ → E) (hg : IntegrableOn g (Icc 0 T) volume) (c₀ : E) :
    ∃ c : C(Icc (0 : ℝ) T, E),
      ∀ t : Icc (0 : ℝ) T,
        c t = c₀ + ∫ s in (0 : ℝ)..t.1,
          (g s - A s (if hs : s ∈ Icc 0 T then c ⟨s, hs⟩ else 0)) := by
  set w : ℝ := 2 * M + 1
  have hw_pos : 0 < w := by linarith
  let toW : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun c ↦
    ⟨fun t ↦ Real.exp (-w * t.1) • c t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul c.continuous⟩
  let fromW : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun c ↦
    ⟨fun t ↦ Real.exp (w * t.1) • c t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul c.continuous⟩
  have hAc_int_on : ∀ (c : C(Icc (0 : ℝ) T, E)) {s : Set ℝ}, s ⊆ Icc 0 T → MeasurableSet s →
      IntegrableOn (fun r ↦ A r (if hr : r ∈ Icc 0 T then c ⟨r, hr⟩ else 0)) s volume :=
    fun c s hs_sub hs_m ↦ by
      have : IsFiniteMeasure (volume.restrict s) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono hs_sub).trans_lt measure_Icc_lt_top⟩
      refine (integrableOn_const
        (hs := (lt_of_le_of_lt (measure_mono (μ := volume) hs_sub) measure_Icc_lt_top).ne)
        (C := M * ‖c‖)).mono'
        (aestronglyMeasurable_clm_apply (hA_meas.mono_set hs_sub)
          (aestronglyMeasurable_dite_Icc c hs_sub hs_m)) ?_
      filter_upwards [ae_restrict_mem hs_m] with r hr
      simp only [hs_sub hr, ↓reduceDIte]
      exact ((A r).le_opNorm _).trans
        (mul_le_mul (hA_bd r (hs_sub hr)) (c.norm_coe_le_norm ⟨r, hs_sub hr⟩) (norm_nonneg _) hM)
  let Φ : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun y ↦
    let c := fromW y
    have hF_int : IntervalIntegrable
        (fun r ↦ g r - A r (if hr : r ∈ Icc 0 T then c ⟨r, hr⟩ else 0)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact (hg.mono_set Ioc_subset_Icc_self).sub
        (hAc_int_on c Ioc_subset_Icc_self measurableSet_Ioc)
    let F : ℝ → E := fun s ↦ c₀ + ∫ r in (0 : ℝ)..s,
      (g r - A r (if hr : r ∈ Icc 0 T then c ⟨r, hr⟩ else 0))
    have hF_c : ContinuousOn F (Icc 0 T) :=
      continuousOn_const.add
        ((intervalIntegral.continuousOn_primitive_interval
          (by rw [uIcc_of_le hT]
              exact hg.sub (hAc_int_on c Subset.rfl measurableSet_Icc))).mono
          (by rw [uIcc_of_le hT]))
    toW ⟨fun t ↦ F t.1, hF_c.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    set c₁ := fromW y₁
    set c₂ := fromW y₂
    have hsub_t : Ioc 0 t.1 ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2)
    have hgi : ∀ c : C(Icc (0 : ℝ) T, E), IntervalIntegrable
        (fun s ↦ g s - A s (if hs : s ∈ Icc 0 T then c ⟨s, hs⟩ else 0)) volume 0 t.1 := fun c ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1]
      exact (hg.mono_set hsub_t).sub (hAc_int_on c hsub_t measurableSet_Ioc)
    have hval : (Φ y₁ - Φ y₂) t = Real.exp (-w * t.1) •
        ∫ s in (0 : ℝ)..t.1, A s (if hs : s ∈ Icc 0 T then c₂ ⟨s, hs⟩ - c₁ ⟨s, hs⟩ else 0) := by
      change Real.exp (-w * t.1) • (c₀ + ∫ s in (0 : ℝ)..t.1, _) -
          Real.exp (-w * t.1) • (c₀ + ∫ s in (0 : ℝ)..t.1, _) = _
      rw [← smul_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hgi c₁) (hgi c₂)]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      simp only [hsT, ↓reduceDIte, map_sub]; abel
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hdiff_i : IntervalIntegrable (fun s ↦
        ‖A s (if hs : s ∈ Icc 0 T then c₂ ⟨s, hs⟩ - c₁ ⟨s, hs⟩ else 0)‖) volume 0 t.1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1]
      exact (hAc_int_on (c₂ - c₁) hsub_t measurableSet_Ioc).norm
    have hbd_int : ‖∫ s in (0 : ℝ)..t.1,
        A s (if hs : s ∈ Icc 0 T then c₂ ⟨s, hs⟩ - c₁ ⟨s, hs⟩ else 0)‖ ≤
        ∫ s in (0 : ℝ)..t.1, M * ‖y₁ - y₂‖ * Real.exp (w * s) :=
      (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
        intervalIntegral.integral_mono_on t.2.1 hdiff_i
          ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
            0 t.1)
          fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
            simp only [hsT, ↓reduceDIte]
            have hcy : ‖c₂ ⟨s, hsT⟩ - c₁ ⟨s, hsT⟩‖ = Real.exp (w * s) * ‖(y₁ - y₂) ⟨s, hsT⟩‖ := by
              change ‖Real.exp (w * s) • y₂ ⟨s, hsT⟩ - Real.exp (w * s) • y₁ ⟨s, hsT⟩‖ = _
              rw [← smul_sub, norm_smul, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _), norm_sub_rev]; rfl
            calc ‖A s (c₂ ⟨s, hsT⟩ - c₁ ⟨s, hsT⟩)‖
                ≤ ‖A s‖ * ‖c₂ ⟨s, hsT⟩ - c₁ ⟨s, hsT⟩‖ := (A s).le_opNorm _
              _ ≤ M * (Real.exp (w * s) * ‖y₁ - y₂‖) := by
                  rw [hcy]
                  exact mul_le_mul (hA_bd s hsT)
                    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨s, hsT⟩)
                      (Real.exp_pos _).le) (by positivity) hM
              _ = M * ‖y₁ - y₂‖ * Real.exp (w * s) := by ring
    have hftc : ∫ s in (0 : ℝ)..t.1, Real.exp (w * s) = (Real.exp (w * t.1) - 1) / w := by
      have hcexp : Continuous (fun s : ℝ ↦ Real.exp (w * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (((Real.hasDerivAt_exp (w * s)).comp s
          ((hasDerivAt_id' s).const_mul w)).div_const w).congr_deriv
            (by rw [mul_one, mul_div_cancel_right₀ _ hw_pos.ne']))
        (hcexp.intervalIntegrable 0 t.1)
      simpa [mul_zero, Real.exp_zero, sub_div] using this
    rw [intervalIntegral.integral_const_mul, hftc] at hbd_int
    have hexp : Real.exp (-w * t.1) * (Real.exp (w * t.1) - 1) ≤ 1 := by
      rw [mul_sub, ← Real.exp_add, show -w * t.1 + w * t.1 = 0 by ring, Real.exp_zero, mul_one]
      linarith [Real.exp_pos (-w * t.1)]
    have hMw : M / w ≤ 1 / 2 := (div_le_div_iff₀ hw_pos two_pos).mpr (by dsimp [w]; linarith)
    exact (mul_le_mul_of_nonneg_left hbd_int (Real.exp_pos _).le).trans <|
      calc Real.exp (-w * t.1) * (M * ‖y₁ - y₂‖ * ((Real.exp (w * t.1) - 1) / w))
          = (M / w) * (Real.exp (-w * t.1) * (Real.exp (w * t.1) - 1)) * ‖y₁ - y₂‖ := by ring
        _ ≤ (1 / 2) * 1 * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hMw hexp
                (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
                  (Real.one_le_exp (mul_nonneg hw_pos.le t.2.1)))) (by norm_num))
              (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by ring
  have : Nonempty C(Icc (0 : ℝ) T, E) := ⟨0⟩
  let ystar := hcontract.fixedPoint Φ
  have hfix : Φ ystar = ystar := hcontract.fixedPoint_isFixedPt
  refine ⟨fromW ystar, fun t ↦ ?_⟩
  have ht := congrArg (fun z : C(Icc (0 : ℝ) T, E) ↦ Real.exp (w * t.1) • z t) hfix.symm
  change Real.exp (w * t.1) • ystar t =
    Real.exp (w * t.1) • (Real.exp (-w * t.1) • (c₀ + ∫ s in (0 : ℝ)..t.1, _)) at ht
  rwa [smul_smul, ← Real.exp_add, show w * t.1 + -w * t.1 = 0 by ring, Real.exp_zero,
    one_smul] at ht

end GalerkinODE

/-! ### Section 3: Faedo–Galerkin parabolic existence, energy bound, and adjoint -/

section FaedoGalerkin

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak parabolic solution on `[0, T]` for `E : EvolutionTriple V H`, bilinear form `a`,
initial datum `u₀ : H`, and forcing `f : Lp V 2 (volume.restrict (Icc 0 T))` (identified with
`L²(0, T; V*)` via Riesz `InnerProductSpace.toDual ℝ V`). -/
def IsWeakParabolicSol (E : EvolutionTriple V H) {T : ℝ}
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (u₀ : H)
    (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) : Prop :=
  ∀ (v : V) (φ : ℝ → ℝ),
    ContinuousOn φ (Icc 0 T) →
    (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
    ContinuousOn (deriv φ) (Icc 0 T) →
    φ T = 0 →
    -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) +
      (∫ s in (0 : ℝ)..T, a s (u s) v * φ s) =
      φ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s

/-- Helper CLM `z ↦ ∫₀ᵀ ⟪E.ι (z s), E.ι v⟫ φ'(s) ds` on `Lp V 2 μT`. -/
private def weakTestCLM₁ (E : EvolutionTriple V H) {T : ℝ} (hT : 0 ≤ T)
    (v : V) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 T)) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) →L[ℝ] ℝ :=
  let hB := continuousOn_bound_nonneg hψ
  let B := hB.choose
  have hB_nn : 0 ≤ B := hB.choose_spec.1
  have hB_le : ∀ s ∈ Icc 0 T, |ψ s| ≤ B := hB.choose_spec.2
  have hi : ∀ z : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
      IntervalIntegrable (fun s ↦ ⟪E.ι (z s), E.ι v⟫_ℝ * ψ s) volume 0 T := fun z ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hz := lp_norm_integrable_Ioc z
    have hzm : AEStronglyMeasurable (fun s ↦ z s) (volume.restrict (Ioc 0 T)) :=
      (Lp.memLp z).aestronglyMeasurable.mono_set Ioc_subset_Icc_self
    refine (hz.const_mul (‖E.ι‖ * ‖E.ι v‖ * B)).mono'
      (((E.ι.continuous.comp_aestronglyMeasurable hzm).inner aestronglyMeasurable_const).mul
        ((hψ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Real.norm_eq_abs]
    calc |⟪E.ι (z s), E.ι v⟫_ℝ| * |ψ s|
        ≤ (‖E.ι‖ * ‖z s‖ * ‖E.ι v‖) * B :=
          mul_le_mul ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
            (hB_le s (Ioc_subset_Icc_self hs)) (abs_nonneg _) (by positivity)
      _ = ‖E.ι‖ * ‖E.ι v‖ * B * ‖z s‖ := by ring
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ s in (0 : ℝ)..T, ⟪E.ι (z s), E.ι v⟫_ℝ * ψ s
      map_add' := fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂),
          intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add z₁ z₂] with s hs
        rw [hs, Pi.add_apply, map_add, inner_add_left, add_mul]
      map_smul' := fun r z ↦ by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc, RingHom.id_apply, smul_eq_mul,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r z] with s hs
        rw [hs, Pi.smul_apply, map_smul, inner_smul_left, RCLike.conj_to_real]; ring }
    (‖E.ι‖ * ‖E.ι v‖ * B * Real.sqrt T)
    fun z ↦ by
      have hle := (intervalIntegral.norm_integral_le_integral_norm hT).trans <|
        intervalIntegral.integral_mono_on hT (hi z).norm
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
            (lp_norm_integrable_Ioc z)).const_mul (‖E.ι‖ * ‖E.ι v‖ * B))
          fun s hs ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            calc |⟪E.ι (z s), E.ι v⟫_ℝ| * |ψ s|
                ≤ (‖E.ι‖ * ‖z s‖ * ‖E.ι v‖) * B :=
                  mul_le_mul ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                    (hB_le s hs) (abs_nonneg _) (by positivity)
              _ = ‖E.ι‖ * ‖E.ι v‖ * B * ‖z s‖ := by ring
      rw [intervalIntegral.integral_const_mul] at hle
      have hpos : 0 ≤ ‖E.ι‖ * ‖E.ι v‖ * B := by positivity
      exact hle.trans
        ((mul_le_mul_of_nonneg_left (lp_integral_norm_le hT z) hpos).trans_eq (by ring))

/-- Helper CLM `z ↦ ∫₀ᵀ a s (z s) v * φ s ds` on `Lp V 2 μT`. -/
private def weakTestCLM₂ {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (v : V) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) →L[ℝ] ℝ :=
  let hB := continuousOn_bound_nonneg hφ
  let B := hB.choose
  have hB_nn : 0 ≤ B := hB.choose_spec.1
  have hB_le : ∀ s ∈ Icc 0 T, |φ s| ≤ B := hB.choose_spec.2
  have hi : ∀ z : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
      IntervalIntegrable (fun s ↦ a s (z s) v * φ s) volume 0 T := fun z ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hz := lp_norm_integrable_Ioc z
    have hzm : AEStronglyMeasurable (fun s ↦ z s) (volume.restrict (Ioc 0 T)) :=
      (Lp.memLp z).aestronglyMeasurable.mono_set Ioc_subset_Icc_self
    refine (hz.const_mul (M * ‖v‖ * B)).mono'
      ((aestronglyMeasurable_clm_apply
        (aestronglyMeasurable_clm_apply (hA_meas.mono_set Ioc_subset_Icc_self) hzm)
        aestronglyMeasurable_const).mul
        ((hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Real.norm_eq_abs]
    calc |a s (z s) v| * |φ s|
        ≤ (M * ‖z s‖ * ‖v‖) * B :=
          mul_le_mul (hA_bd s (Ioc_subset_Icc_self hs) _ _) (hB_le s (Ioc_subset_Icc_self hs))
            (abs_nonneg _) (by positivity)
      _ = M * ‖v‖ * B * ‖z s‖ := by ring
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ s in (0 : ℝ)..T, a s (z s) v * φ s
      map_add' := fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂),
          intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add z₁ z₂] with s hs
        rw [hs, Pi.add_apply, map_add, add_apply, add_mul]
      map_smul' := fun r z ↦ by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc, RingHom.id_apply, smul_eq_mul,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r z] with s hs
        rw [hs, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]; ring }
    (M * ‖v‖ * B * Real.sqrt T)
    fun z ↦ by
      have hle := (intervalIntegral.norm_integral_le_integral_norm hT).trans <|
        intervalIntegral.integral_mono_on hT (hi z).norm
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
            (lp_norm_integrable_Ioc z)).const_mul (M * ‖v‖ * B))
          fun s hs ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            calc |a s (z s) v| * |φ s|
                ≤ (M * ‖z s‖ * ‖v‖) * B :=
                  mul_le_mul (hA_bd s hs _ _) (hB_le s hs) (abs_nonneg _) (by positivity)
              _ = M * ‖v‖ * B * ‖z s‖ := by ring
      rw [intervalIntegral.integral_const_mul] at hle
      have hpos : 0 ≤ M * ‖v‖ * B := by positivity
      exact hle.trans
        ((mul_le_mul_of_nonneg_left (lp_integral_norm_le hT z) hpos).trans_eq (by ring))

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
/-- Exponential weighting CLM `z ↦ (s ↦ e^{-lam * s} • z s)` on `Lp V 2 μT`. -/
private lemma expWeight_memLp {T : ℝ} (lam : ℝ)
    (z : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun s ↦ Real.exp (-lam * s) • z s) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  have he : Continuous (fun s : ℝ ↦ Real.exp (-lam * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨B, _, hB_le⟩ := continuousOn_bound_nonneg (he.continuousOn (s := Icc 0 T))
  refine (((Lp.memLp z).norm).const_mul B).mono'
    (he.aestronglyMeasurable.smul (Lp.memLp z).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB_le s hs) (norm_nonneg _)

private def expWeightCLM {T : ℝ} (lam : ℝ) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) →L[ℝ]
      Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  let he : Continuous (fun s : ℝ ↦ Real.exp (-lam * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  let hB := continuousOn_bound_nonneg (he.continuousOn (s := Icc 0 T))
  let B := hB.choose
  have hB_nn : 0 ≤ B := hB.choose_spec.1
  have hB_le : ∀ s ∈ Icc 0 T, |Real.exp (-lam * s)| ≤ B := hB.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun z ↦ (expWeight_memLp lam z).toLp _
      map_add' := fun z₁ z₂ ↦ Lp.ext (by
        filter_upwards [(expWeight_memLp lam (z₁ + z₂)).coeFn_toLp,
          (expWeight_memLp lam z₁).coeFn_toLp, (expWeight_memLp lam z₂).coeFn_toLp,
          Lp.coeFn_add z₁ z₂,
          Lp.coeFn_add ((expWeight_memLp lam z₁).toLp _) ((expWeight_memLp lam z₂).toLp _)]
          with s h1 h2 h3 ha1 ha2
        rw [h1, ha2, Pi.add_apply, h2, h3, ha1, Pi.add_apply, smul_add])
      map_smul' := fun r z ↦ Lp.ext (by
        filter_upwards [(expWeight_memLp lam (r • z)).coeFn_toLp,
          (expWeight_memLp lam z).coeFn_toLp,
          Lp.coeFn_smul r z, Lp.coeFn_smul r ((expWeight_memLp lam z).toLp _)]
          with s h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, smul_comm]) }
    B fun z ↦ by
      let y : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) := (expWeight_memLp lam z).toLp _
      have hsq : ‖y‖ ^ 2 ≤ (B * ‖z‖) ^ 2 := by
        rw [mul_pow, l2_norm_sq_eq_integral y, l2_norm_sq_eq_integral z, ← integral_const_mul]
        refine integral_mono_ae (lp_integrable_norm_sq y)
          ((lp_integrable_norm_sq z).const_mul (B ^ 2)) ?_
        filter_upwards [(expWeight_memLp lam z).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with s hs hsI
        rw [hs, norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hB_le s hsI) 2) (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hB_nn (norm_nonneg z))

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
private lemma expWeightCLM_norm_sq {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (z : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ‖expWeightCLM lam z‖ ^ 2 = ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖z s‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral (expWeightCLM lam z), intervalIntegral.integral_of_le hT,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [(expWeight_memLp lam z).coeFn_toLp] with s hs
  change ‖((expWeight_memLp lam z).toLp _) s‖ ^ 2 = _
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

omit [TopologicalSpace.SeparableSpace V] in
/-- One finite-dimensional Faedo–Galerkin step on a finite-dimensional subspace `W ≤ V`. -/
private lemma galerkin_step_exists (E : EvolutionTriple V H)
    {T α lam M : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (hcoerc : ∀ s ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a s v v + lam * ‖E.ι v‖ ^ 2)
    (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (Wm : Submodule ℝ V) [FiniteDimensional ℝ Wm] :
    let Hm := Submodule.map E.ι.toLinearMap Wm
    haveI : FiniteDimensional ℝ Hm := Module.Finite.map Wm E.ι.toLinearMap
    haveI : CompleteSpace Hm := FiniteDimensional.complete ℝ Hm
    ∃ u_m : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
      (∀ (v : V), v ∈ Wm → ∀ (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ T = 0 →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u_m s), E.ι v⟫_ℝ * deriv φ s) +
          (∫ s in (0 : ℝ)..T, a s (u_m s) v * φ s) =
          φ 0 * ⟪Hm.starProjection u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s) ∧
      α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖u_m s‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2 := by
  dsimp only
  set Hm := Submodule.map E.ι.toLinearMap Wm
  have : FiniteDimensional ℝ Hm := Module.Finite.map Wm E.ι.toLinearMap
  have : CompleteSpace Hm := FiniteDimensional.complete ℝ Hm
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  set r := Module.finrank ℝ Hm
  let b : OrthonormalBasis (Fin r) ℝ Hm := stdOrthonormalBasis ℝ Hm
  let v : Fin r → V := fun j ↦ Classical.choose (b j).2
  have hv_mem : ∀ j : Fin r, v j ∈ Wm := fun j ↦ (Classical.choose_spec (b j).2).1
  have hιv : ∀ j : Fin r, E.ι (v j) = (b j : H) := fun j ↦ (Classical.choose_spec (b j).2).2
  have hιv_orth : Orthonormal ℝ (fun j ↦ E.ι (v j)) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simp_rw [hιv]; exact orthonormal_iff_ite.mp b.orthonormal i j
  let synth : EuclideanSpace ℝ (Fin r) →L[ℝ] V :=
    ∑ j : Fin r, (EuclideanSpace.proj j).smulRight (v j)
  have hsynth_apply : ∀ c : EuclideanSpace ℝ (Fin r), synth c = ∑ j : Fin r, c.ofLp j • v j :=
    fun c ↦ by simp [synth, ContinuousLinearMap.smulRight_apply]
  have hsynth_inner : ∀ c d : EuclideanSpace ℝ (Fin r),
      ⟪E.ι (synth c), E.ι (synth d)⟫_ℝ = ⟪c, d⟫_ℝ := fun c d ↦ by
    rw [hsynth_apply, hsynth_apply, map_sum, map_sum, sum_inner]
    simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hιv_orth.1 i]; ring
    · intro l _ hli
      simp [(orthonormal_iff_ite.mp hιv_orth i l).trans (ite_eq_right hli.symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsynth_ι_isom : ∀ c : EuclideanSpace ℝ (Fin r), ‖E.ι (synth c)‖ = ‖c‖ := fun c ↦ by
    have hsq : ‖E.ι (synth c)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hsynth_inner]
    nlinarith [norm_nonneg (E.ι (synth c)), norm_nonneg c]
  let Aop : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    LinearMap.mkContinuous
      { toFun := fun B ↦ LinearMap.toContinuousLinearMap
          { toFun := fun c ↦ WithLp.toLp 2 fun i : Fin r ↦ B (synth c) (v i)
            map_add' := fun _ _ ↦ by ext i; simp [map_add]
            map_smul' := fun _ _ ↦ by ext i; simp [map_smul] }
        map_add' := fun _ _ ↦ by ext c i; simp
        map_smul' := fun _ _ ↦ by ext c i; simp }
      (‖synth‖ * Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2)) fun B ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ by
          have hsq : ‖WithLp.toLp 2 fun i : Fin r ↦ B (synth c) (v i)‖ ^ 2 ≤
              (‖synth‖ * Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2) * ‖B‖ * ‖c‖) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin r, ‖B (synth c) (v i)‖ ^ 2
                ≤ ∑ i : Fin r, (‖B‖ * ‖synth‖ * ‖c‖) ^ 2 * ‖v i‖ ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦ by
                    have h1 : ‖B (synth c) (v i)‖ ≤ ‖B‖ * ‖synth‖ * ‖c‖ * ‖v i‖ :=
                      ((B (synth c)).le_opNorm (v i)).trans <| by
                        have hb := (B.le_opNorm (synth c)).trans
                          (mul_le_mul_of_nonneg_left (synth.le_opNorm c) (norm_nonneg B))
                        rw [← mul_assoc] at hb
                        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
                    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
                    rwa [mul_pow] at h2
              _ = (‖B‖ * ‖synth‖ * ‖c‖) ^ 2 * ∑ i : Fin r, ‖v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
              _ = (‖synth‖ * Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2) * ‖B‖ * ‖c‖) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
                    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
          change ‖WithLp.toLp 2 fun i : Fin r ↦ B (synth c) (v i)‖ ≤ _
          nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin r ↦ B (synth c) (v i)),
            show 0 ≤ ‖synth‖ * Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2) * ‖B‖ * ‖c‖ by positivity]
  let Am : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) := fun s ↦ Aop (a s)
  let Km : ℝ := M * ‖synth‖ * Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2)
  have hKm_nn : 0 ≤ Km := by positivity
  have hAm_bd : ∀ s ∈ Icc 0 T, ‖Am s‖ ≤ Km := fun s hs ↦
    ContinuousLinearMap.opNorm_le_bound _ hKm_nn fun c ↦ by
      have hsq : ‖Am s c‖ ^ 2 ≤ (Km * ‖c‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow]
        calc ∑ i : Fin r, ‖(Am s c).ofLp i‖ ^ 2
            ≤ ∑ i : Fin r, (M * ‖synth‖ * ‖c‖) ^ 2 * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have h3 : |a s (synth c) (v i)| ≤ (M * ‖synth‖ * ‖c‖) * ‖v i‖ :=
                (hA_bd s hs _ _).trans (by
                  have h1 := mul_le_mul_of_nonneg_left (synth.le_opNorm c) hM
                  rw [← mul_assoc] at h1
                  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
              rw [mul_pow] at h4; simpa [Am, Aop, Real.norm_eq_abs] using h4
          _ = (M * ‖synth‖ * ‖c‖) ^ 2 * ∑ i : Fin r, ‖v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = Km ^ 2 * ‖c‖ ^ 2 := by
              dsimp [Km]
              rw [mul_pow, mul_pow, mul_pow,
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
      nlinarith [norm_nonneg (Am s c), mul_nonneg hKm_nn (norm_nonneg c)]
  have hAm_meas : AEStronglyMeasurable Am μT := Aop.continuous.comp_aestronglyMeasurable hA_meas
  let adj : V →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin r ↦ ⟪y, v i⟫_ℝ
        map_add' := fun _ _ ↦ by ext i; simp [inner_add_left]
        map_smul' := fun _ _ ↦ by ext i; simp [inner_smul_left] }
      (Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2)) fun y ↦ by
        have hsq : ‖WithLp.toLp 2 fun i : Fin r ↦ ⟪y, v i⟫_ℝ‖ ^ 2 ≤
            (Real.sqrt (∑ i : Fin r, ‖v i‖ ^ 2) * ‖y‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖⟪y, v i⟫_ℝ‖ ≤ ‖v i‖ * ‖y‖ := by
            rw [mul_comm]; exact abs_real_inner_le_norm _ _
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rwa [mul_pow] at h2
        exact le_of_sq_le_sq hsq (by positivity)
  let gm : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦ adj (f s)
  have hf_l1 : Integrable (f : ℝ → V) μT := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgm_int : IntegrableOn gm (Icc 0 T) volume := adj.integrable_comp hf_l1
  let c₀ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun i : Fin r ↦ ⟪E.ι (v i), u₀⟫_ℝ
  have hιc₀ : E.ι (synth c₀) = Hm.starProjection u₀ := by
    have hrepr := (b.sum_repr' (Hm.orthogonalProjectionOnto u₀)).symm
    calc E.ι (synth c₀)
        = ∑ i : Fin r, ⟪E.ι (v i), u₀⟫_ℝ • (b i : H) := by
            rw [hsynth_apply, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hιv]; simp [c₀, hιv]
      _ = ∑ i : Fin r, ⟪b i, Hm.orthogonalProjectionOnto u₀⟫_ℝ • (b i : H) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have horth : ⟪(b i : H), u₀ - Hm.starProjection u₀⟫_ℝ = 0 :=
                Submodule.inner_right_of_mem_orthogonal (b i).2
                  (Hm.sub_starProjection_mem_orthogonal u₀)
              rw [inner_sub_right, sub_eq_zero] at horth
              exact congrArg (· • (b i : H)) (by rw [hιv i, horth]; rfl)
      _ = (Hm.orthogonalProjectionOnto u₀ : H) := by
          have hcoe : (Hm.orthogonalProjectionOnto u₀ : H) =
              ∑ i : Fin r, ⟪b i, Hm.orthogonalProjectionOnto u₀⟫_ℝ • (b i : H) := by
            simpa [Submodule.coe_sum, b.repr_apply_apply] using congrArg Subtype.val hrepr
          exact hcoe.symm
  have hc₀_norm : ‖c₀‖ ≤ ‖u₀‖ := by
    rw [← hsynth_ι_isom c₀, hιc₀]; exact Hm.norm_orthogonalProjectionOnto_apply_le u₀
  obtain ⟨cm, hcm⟩ := linear_caratheodory_ode_exists hT hKm_nn Am hAm_meas hAm_bd gm hgm_int c₀
  let ce : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦ if hs : s ∈ Icc 0 T then cm ⟨s, hs⟩ else 0
  let rhs : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦ gm s - Am s (ce s)
  have hrhs_int : IntegrableOn rhs (Icc 0 T) volume :=
    hgm_int.sub <| (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Km * ‖cm‖)).mono'
      (aestronglyMeasurable_clm_apply hAm_meas
        (aestronglyMeasurable_dite_Icc cm Subset.rfl measurableSet_Icc))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp only [ce, hs, ↓reduceDIte]
        exact ((Am s).le_opNorm _).trans
          (mul_le_mul (hAm_bd s hs) (cm.norm_coe_le_norm ⟨s, hs⟩) (norm_nonneg _) hKm_nn))
  let cext : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦ c₀ + ∫ r in (0 : ℝ)..s, rhs r
  have hce_eq : ∀ s ∈ Icc 0 T, ce s = cext s := fun s hs ↦ by
    simp only [ce, hs, ↓reduceDIte]; exact hcm ⟨s, hs⟩
  have hcext_c : ContinuousOn cext (Icc 0 T) :=
    continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hT]; exact hrhs_int)).mono (by rw [uIcc_of_le hT]))
  obtain ⟨Bc, hBc_nn, hBc⟩ := norm_continuousOn_bound_nonneg hcext_c
  have hum_memLp : MemLp (fun s ↦ synth (cext s)) 2 μT :=
    MemLp.of_bound (synth.continuous.comp_aestronglyMeasurable
      (hcext_c.aestronglyMeasurable measurableSet_Icc)) (‖synth‖ * Bc) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (synth.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBc s hs) (norm_nonneg _)))
  let um : Lp V 2 μT := hum_memLp.toLp (fun s ↦ synth (cext s))
  have hum_ae : ∀ᵐ s ∂μT, um s = synth (cext s) := hum_memLp.coeFn_toLp
  have hinner_d : ∀ (s : ℝ), s ∈ Icc 0 T → ∀ d : EuclideanSpace ℝ (Fin r),
      ⟪d, rhs s⟫_ℝ = ⟪f s, synth d⟫_ℝ - a s (synth (cext s)) (synth d) := fun s hs d ↦ by
    change ⟪d, gm s - Am s (ce s)⟫_ℝ = _
    rw [hce_eq s hs, inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, hsynth_apply]
    simp only [star_trivial, inner_sum, inner_smul_right, map_sum, map_smul, smul_eq_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [gm, adj, Am, Aop, LinearMap.mkContinuous_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp]
      ring
  have henergy_um : α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖um s‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2 := by
    have hexp := bochner_exp_norm_sq_sub (c₀ := c₀) (lam := lam) hrhs_int T ⟨hT, le_rfl⟩
    have hpt : ∀ s ∈ Icc 0 T,
        Real.exp (-2 * lam * s) * (2 * ⟪rhs s, cext s⟫_ℝ - 2 * lam * ‖cext s‖ ^ 2) ≤
          α⁻¹ * (Real.exp (-2 * lam * s) * ‖f s‖ ^ 2) -
          α * (Real.exp (-2 * lam * s) * ‖synth (cext s)‖ ^ 2) := fun s hs ↦ by
      rw [real_inner_comm, hinner_d s hs (cext s), ← hsynth_ι_isom (cext s)]
      have hc := hcoerc s hs (synth (cext s))
      have hfu : 2 * ⟪f s, synth (cext s)⟫_ℝ ≤ α * ‖synth (cext s)‖ ^ 2 + α⁻¹ * ‖f s‖ ^ 2 := by
        have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (f s) (synth (cext s)))
        have hsq := sq_nonneg (Real.sqrt α * ‖synth (cext s)‖ - (Real.sqrt α)⁻¹ * ‖f s‖)
        have hex : (Real.sqrt α * ‖synth (cext s)‖ - (Real.sqrt α)⁻¹ * ‖f s‖) ^ 2 =
            α * ‖synth (cext s)‖ ^ 2 + α⁻¹ * ‖f s‖ ^ 2 - 2 * (‖f s‖ * ‖synth (cext s)‖) := by
          rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hα.le]
          calc α * ‖synth (cext s)‖ ^ 2 -
                2 * (Real.sqrt α * ‖synth (cext s)‖) * ((Real.sqrt α)⁻¹ * ‖f s‖) +
                α⁻¹ * ‖f s‖ ^ 2
              = α * ‖synth (cext s)‖ ^ 2 + α⁻¹ * ‖f s‖ ^ 2 -
                2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖f s‖ * ‖synth (cext s)‖) := by ring
            _ = _ := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', mul_one]
        linarith
      have hmul := mul_le_mul_of_nonneg_left
        (show 2 * (⟪f s, synth (cext s)⟫_ℝ - a s (synth (cext s)) (synth (cext s))) -
            2 * lam * ‖E.ι (synth (cext s))‖ ^ 2 ≤
            α⁻¹ * ‖f s‖ ^ 2 - α * ‖synth (cext s)‖ ^ 2 by linarith)
        (Real.exp_pos (-2 * lam * s)).le
      linarith
    have he_c : Continuous (fun s : ℝ ↦ Real.exp (-2 * lam * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    obtain ⟨Be, hBe_nn, hBe⟩ := continuousOn_bound_nonneg (he_c.continuousOn (s := Icc 0 T))
    have hi_l : IntervalIntegrable (fun s ↦
        Real.exp (-2 * lam * s) * (2 * ⟪rhs s, cext s⟫_ℝ - 2 * lam * ‖cext s‖ ^ 2))
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine (((hrhs_int.mono_set Ioc_subset_Icc_self).norm.const_mul (2 * Be * Bc)).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := 2 * |lam| * Be * Bc ^ 2))).mono'
        (he_c.aestronglyMeasurable.mul
          ((aestronglyMeasurable_const.mul
            ((hrhs_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.inner
              ((hcext_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))).sub
            (aestronglyMeasurable_const.mul
              (((hcext_c.mono Ioc_subset_Icc_self).norm.pow 2).aestronglyMeasurable
                measurableSet_Ioc)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsI := Ioc_subset_Icc_self hs
      rw [norm_mul, Real.norm_eq_abs]
      have htri : |2 * ⟪rhs s, cext s⟫_ℝ - 2 * lam * ‖cext s‖ ^ 2| ≤
          2 * Bc * ‖rhs s‖ + 2 * |lam| * Bc ^ 2 := by
        calc |2 * ⟪rhs s, cext s⟫_ℝ - 2 * lam * ‖cext s‖ ^ 2|
            ≤ |2 * ⟪rhs s, cext s⟫_ℝ| + |2 * lam * ‖cext s‖ ^ 2| := abs_sub _ _
          _ = 2 * |⟪rhs s, cext s⟫_ℝ| + 2 * |lam| * ‖cext s‖ ^ 2 := by
              rw [abs_mul (2 : ℝ), abs_of_pos (two_pos (α := ℝ)),
                abs_mul (2 * lam), abs_mul (2 : ℝ),
                abs_of_pos (two_pos (α := ℝ)), abs_of_nonneg (sq_nonneg ‖cext s‖)]
          _ ≤ 2 * (‖rhs s‖ * Bc) + 2 * |lam| * Bc ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (hBc s hsI) (norm_nonneg _))) two_pos.le)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBc s hsI) 2)
                  (by positivity))
          _ = 2 * Bc * ‖rhs s‖ + 2 * |lam| * Bc ^ 2 := by ring
      calc |Real.exp (-2 * lam * s)| * |2 * ⟪rhs s, cext s⟫_ℝ - 2 * lam * ‖cext s‖ ^ 2|
          ≤ Be * (2 * Bc * ‖rhs s‖ + 2 * |lam| * Bc ^ 2) :=
            mul_le_mul (hBe s hsI) htri (abs_nonneg _) hBe_nn
        _ = 2 * Be * Bc * ‖rhs s‖ + 2 * |lam| * Be * Bc ^ 2 := by ring
    have hi_f : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * ‖f s‖ ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hf2 := (lp_integrable_norm_sq f).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      refine (hf2.const_mul Be).mono' (he_c.aestronglyMeasurable.mul hf2.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f s‖)]
      exact mul_le_mul_of_nonneg_right (hBe s (Ioc_subset_Icc_self hs)) (sq_nonneg _)
    have hi_u : IntervalIntegrable
        (fun s ↦ Real.exp (-2 * lam * s) * ‖synth (cext s)‖ ^ 2) volume 0 T :=
      ((he_c.continuousOn.mul ((synth.continuous.comp_continuousOn hcext_c).norm.pow 2)).mono
        (by rw [uIcc_of_le hT])).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hT hi_l
      ((hi_f.const_mul α⁻¹).sub (hi_u.const_mul α)) hpt
    rw [intervalIntegral.integral_sub (hi_f.const_mul _) (hi_u.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hu_eq : ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖um s‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖synth (cext s)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_; filter_upwards [hum_ae] with s hs; rw [hs]
    rw [hu_eq]
    have h0_le : ‖c₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc₀_norm 2
    linarith [mul_nonneg (Real.exp_pos (-2 * lam * T)).le (sq_nonneg ‖cext T‖)]
  have hweak_um : ∀ (v_test : V), v_test ∈ Wm → ∀ (φ : ℝ → ℝ),
      ContinuousOn φ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
      ContinuousOn (deriv φ) (Icc 0 T) →
      φ T = 0 →
      -(∫ s in (0 : ℝ)..T, ⟪E.ι (um s), E.ι v_test⟫_ℝ * deriv φ s) +
        (∫ s in (0 : ℝ)..T, a s (um s) v_test * φ s) =
        φ 0 * ⟪Hm.starProjection u₀, E.ι v_test⟫_ℝ +
          ∫ s in (0 : ℝ)..T, ⟪f s, v_test⟫_ℝ * φ s := by
    intro v_test hv_test φ hφ_c hφ_d hφ'_c hφT
    have hmemH : E.ι v_test ∈ Hm := ⟨v_test, hv_test, rfl⟩
    let d : EuclideanSpace ℝ (Fin r) := b.repr ⟨E.ι v_test, hmemH⟩
    have hd_synth : synth d = v_test := E.ι_injective (by
      rw [hsynth_apply, map_sum]
      calc ∑ x : Fin r, E.ι (d.ofLp x • v x)
          = ∑ i : Fin r, d.ofLp i • E.ι (v i) := Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
        _ = ∑ i : Fin r, (b.repr ⟨E.ι v_test, hmemH⟩ i) • (b i : H) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hιv i]
        _ = E.ι v_test := by
            have := b.sum_repr' ⟨E.ι v_test, hmemH⟩
            simpa [b.repr_apply_apply] using congrArg Subtype.val this)
    let hd_clm : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := innerSL ℝ d
    have hibp := scalar_ibp_of_integral hT (α₀ := hd_clm c₀)
      (hd_clm.integrable_comp hrhs_int) hφ_d hφ'_c hφT
    have h1 : ∀ s ∈ Icc 0 T,
        hd_clm c₀ + ∫ r in (0 : ℝ)..s, hd_clm (rhs r) = ⟪E.ι (synth (cext s)), E.ι v_test⟫_ℝ :=
      fun s hs ↦ by
        rw [hd_clm.intervalIntegral_comp_comm
          (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
              exact hrhs_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2))),
          ← map_add]
        change ⟪d, cext s⟫_ℝ = _
        rw [← hd_synth, real_inner_comm, hsynth_inner]
    have h2 : hd_clm c₀ = ⟪Hm.starProjection u₀, E.ι v_test⟫_ℝ := by
      change ⟪d, c₀⟫_ℝ = _; rw [← hιc₀, ← hd_synth, hsynth_inner, real_inner_comm]
    have hL_eq : ∫ s in (0 : ℝ)..T, ⟪E.ι (um s), E.ι v_test⟫_ℝ * deriv φ s =
        ∫ s in (0 : ℝ)..T, (hd_clm c₀ + ∫ r in (0 : ℝ)..s, hd_clm (rhs r)) * deriv φ s := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hum_ae, ae_restrict_mem measurableSet_Icc] with s hs hsI
      rw [hs, h1 s hsI]
    obtain ⟨Bφ, hBφ_nn, hBφ⟩ := continuousOn_bound_nonneg hφ_c
    have hif : IntervalIntegrable (fun s ↦ ⟪f s, v_test⟫_ℝ * φ s) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine ((lp_norm_integrable_Ioc f).const_mul (‖v_test‖ * Bφ)).mono'
        ((((Lp.memLp f).aestronglyMeasurable.mono_set Ioc_subset_Icc_self).inner
          aestronglyMeasurable_const).mul
          ((hφ_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Real.norm_eq_abs]
      calc |⟪f s, v_test⟫_ℝ| * |φ s|
          ≤ (‖f s‖ * ‖v_test‖) * Bφ :=
            mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s (Ioc_subset_Icc_self hs))
              (abs_nonneg _) (by positivity)
        _ = ‖v_test‖ * Bφ * ‖f s‖ := by ring
    have hia : IntervalIntegrable (fun s ↦ a s (um s) v_test * φ s) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine ((lp_norm_integrable_Ioc um).const_mul (M * ‖v_test‖ * Bφ)).mono'
        ((aestronglyMeasurable_clm_apply
          (aestronglyMeasurable_clm_apply (hA_meas.mono_set Ioc_subset_Icc_self)
            ((Lp.memLp um).aestronglyMeasurable.mono_set Ioc_subset_Icc_self))
          aestronglyMeasurable_const).mul
          ((hφ_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Real.norm_eq_abs]
      calc |a s (um s) v_test| * |φ s|
          ≤ (M * ‖um s‖ * ‖v_test‖) * Bφ :=
            mul_le_mul (hA_bd s (Ioc_subset_Icc_self hs) _ _) (hBφ s (Ioc_subset_Icc_self hs))
              (abs_nonneg _) (by positivity)
        _ = M * ‖v_test‖ * Bφ * ‖um s‖ := by ring
    have hR_eq : ∫ s in (0 : ℝ)..T, hd_clm (rhs s) * φ s =
        (∫ s in (0 : ℝ)..T, ⟪f s, v_test⟫_ℝ * φ s) -
          ∫ s in (0 : ℝ)..T, a s (um s) v_test * φ s := by
      rw [← intervalIntegral.integral_sub hif hia,
        intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hum_ae, ae_restrict_mem measurableSet_Icc] with s hs hsI
      change ⟪d, rhs s⟫_ℝ * φ s = _
      rw [hinner_d s hsI d, hd_synth, hs]; ring
    rw [hL_eq, hibp, h2, hR_eq]; ring
  exact ⟨um, hweak_um, henergy_um⟩

/-- **Faedo–Galerkin / Lions–Magenes Existence Theorem** for non-autonomous linear parabolic PDEs
on an arbitrary separable Gelfand triple `E : EvolutionTriple V H` (zero symmetry assumption,
zero time-differentiability assumption on `a(t)`).

Adapts [evans2010], §7.1.2 Theorems 1–3, and [brezis2011], Ch. 10.
Adapted; differs from [evans2010] in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7, Section 7.1.2 (Faedo–Galerkin existence)"
  (relation := adapted)]
theorem faedo_galerkin_exists (E : EvolutionTriple V H)
    {T α lam M : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (hcoerc : ∀ s ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a s v v + lam * ‖E.ι v‖ ^ 2)
    (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∃ u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
      IsWeakParabolicSol E a u₀ f u ∧
      α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖u s‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2 := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  obtain ⟨s_dense, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense V
  obtain ⟨w, hw_range⟩ := hs_count.exists_eq_range hs_dense.nonempty
  let W : ℕ → Submodule ℝ V := fun m ↦ Submodule.span ℝ (w '' Set.Iio m)
  have hW_mono : Monotone W := fun _ _ hmn ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  have hW_fd : ∀ m : ℕ, FiniteDimensional ℝ (W m) := fun m ↦
    Module.Finite.span_of_finite ℝ ((Set.finite_lt_nat m).image w)
  let Hm : ℕ → Submodule ℝ H := fun m ↦ Submodule.map E.ι.toLinearMap (W m)
  have : ∀ m : ℕ, FiniteDimensional ℝ (Hm m) := fun m ↦ by
    have := hW_fd m; exact Module.Finite.map (W m) E.ι.toLinearMap
  have : ∀ m : ℕ, CompleteSpace (Hm m) := fun m ↦ FiniteDimensional.complete ℝ _
  have hgal : ∀ m : ℕ, ∃ u_m : Lp V 2 μT,
      (∀ (v : V), v ∈ W m → ∀ (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ T = 0 →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u_m s), E.ι v⟫_ℝ * deriv φ s) +
          (∫ s in (0 : ℝ)..T, a s (u_m s) v * φ s) =
          φ 0 * ⟪(Hm m).starProjection u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s) ∧
      α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖u_m s‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2 := fun m ↦ by
    have := hW_fd m
    exact galerkin_step_exists E hT hα hM a hA_meas hA_bd hcoerc u₀ f (W m)
  choose um hweak_um henergy_um using hgal
  set expMin : ℝ := Real.exp (-2 * |lam| * T)
  set R_rhs : ℝ := ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2
  have hunif_L2 : ∀ m : ℕ, ‖um m‖ ^ 2 ≤ (α * expMin)⁻¹ * R_rhs := fun m ↦ by
    have hlow : expMin * ∫ s in (0 : ℝ)..T, ‖um m s‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖um m s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      have he_c : Continuous (fun s : ℝ ↦ Real.exp (-2 * lam * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      obtain ⟨Be, hBe_nn, hBe⟩ := continuousOn_bound_nonneg (he_c.continuousOn (s := Icc 0 T))
      refine intervalIntegral.integral_mono_on hT
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          ((lp_integrable_norm_sq (um m)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))).const_mul expMin)
        (by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
          refine (((lp_integrable_norm_sq (um m)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).const_mul Be).mono'
            (he_c.aestronglyMeasurable.mul
              ((lp_integrable_norm_sq (um m)).mono_measure
                (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖um m s‖)]
          exact mul_le_mul_of_nonneg_right (hBe s (Ioc_subset_Icc_self hs)) (sq_nonneg _))
        fun s hs ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr
            (by nlinarith [le_abs_self lam, abs_nonneg lam, hs.1, hs.2])) (sq_nonneg _)
    rw [lp_norm_sq_eq_intervalIntegral hT (um m)]
    exact (le_inv_mul_iff₀ (mul_pos hα (Real.exp_pos _))).mpr
      (calc α * expMin * ∫ s in (0 : ℝ)..T, ‖um m s‖ ^ 2
          = α * (expMin * ∫ s in (0 : ℝ)..T, ‖um m s‖ ^ 2) := by ring
        _ ≤ α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖um m s‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hlow hα.le
        _ ≤ R_rhs := henergy_um m)
  have hbdd : Bornology.IsBounded (range um) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt ((α * expMin)⁻¹ * R_rhs), by
      rintro _ ⟨m, rfl⟩; rw [mem_closedBall_zero_iff]
      have hnn := (sq_nonneg ‖um m‖).trans (hunif_L2 m)
      exact le_of_sq_le_sq ((hunif_L2 m).trans_eq (Real.sq_sqrt hnn).symm) (Real.sqrt_nonneg _)⟩
  obtain ⟨u, idx, hidx, hweak_lim⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence (E := Lp V 2 μT) hbdd
  have hproj_tend : Tendsto (fun m : ℕ ↦ (Hm m).starProjection u₀) atTop (𝓝 u₀) := by
    have hdH : Dense (⋃ m : ℕ, (Hm m : Set H)) := by
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro y
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (E.ι_dense y) (ε / 2) (by linarith)
      obtain ⟨z, hz_mem, hz_d⟩ :=
        Metric.mem_closure_iff.mp (hs_dense v) (ε / (2 * (‖E.ι‖ + 1))) (by positivity)
      rw [hw_range] at hz_mem; obtain ⟨n, rfl⟩ := hz_mem
      refine ⟨E.ι (w n), Set.mem_iUnion.mpr ⟨n + 1, ⟨w n,
        Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩, rfl⟩⟩, ?_⟩
      calc dist y (E.ι (w n)) ≤ dist y (E.ι v) + dist (E.ι v) (E.ι (w n)) := dist_triangle _ _ _
        _ ≤ dist y (E.ι v) + ‖E.ι‖ * dist v (w n) :=
            add_le_add le_rfl (by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact E.ι.le_opNorm _)
        _ < ε / 2 + (‖E.ι‖ + 1) * (ε / (2 * (‖E.ι‖ + 1))) :=
            add_lt_add_of_lt_of_le hv
              (mul_le_mul (by linarith) hz_d.le dist_nonneg (by positivity))
        _ = ε := by field_simp [show ‖E.ι‖ + 1 ≠ 0 by positivity]; ring
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp (hdH u₀) ε hε
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hy_mem
    refine ⟨N, fun m hm ↦ ?_⟩
    have hy_Hm : y ∈ Hm m := Submodule.map_mono (hW_mono hm) hN
    rw [dist_eq_norm, norm_sub_rev]
    have horth : ⟪u₀ - (Hm m).starProjection u₀, (Hm m).starProjection u₀ - y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        ((Hm m).sub_mem ((Hm m).starProjection_apply_mem u₀) hy_Hm)
        ((Hm m).sub_starProjection_mem_orthogonal u₀)
    have hpyth : ‖u₀ - y‖ ^ 2 = ‖u₀ - (Hm m).starProjection u₀‖ ^ 2 +
        ‖(Hm m).starProjection u₀ - y‖ ^ 2 := by
      rw [show u₀ - y = (u₀ - (Hm m).starProjection u₀) +
        ((Hm m).starProjection u₀ - y) by abel, norm_add_sq_real, horth]; ring
    exact (show ‖u₀ - (Hm m).starProjection u₀‖ ≤ ‖u₀ - y‖ by
      nlinarith [norm_nonneg (u₀ - (Hm m).starProjection u₀), norm_nonneg (u₀ - y)]).trans_lt
      (by simpa [dist_eq_norm] using hy_dist)
  have hweak_pass : IsWeakParabolicSol E a u₀ f u := by
    intro v φ hφ_c hφ_d hφ'_c hφT
    have hdense_pass : ∀ (n : ℕ) (z : V), z ∈ W n →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) +
          (∫ s in (0 : ℝ)..T, a s (u s) z * φ s) =
          φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s := fun n z hz ↦ by
      let L₁ := weakTestCLM₁ E hT z hφ'_c
      let L₂ := weakTestCLM₂ hT hM a hA_meas hA_bd z hφ_c
      have hLHS : Tendsto (fun k ↦ -L₁ (um (idx k)) + L₂ (um (idx k))) atTop
          (𝓝 (-L₁ u + L₂ u)) :=
        (((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip L₁).tendsto _).comp
          hweak_lim).neg.add
        (((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip L₂).tendsto _).comp
          hweak_lim)
      have hRHS : Tendsto (fun k ↦
          φ 0 * ⟪(Hm (idx k)).starProjection u₀, E.ι z⟫_ℝ +
            ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s) atTop
          (𝓝 (φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s)) :=
        (((hproj_tend.comp hidx.tendsto_atTop).inner tendsto_const_nhds).const_mul _).add
          tendsto_const_nhds
      have hev : ∀ᶠ k in atTop, -L₁ (um (idx k)) + L₂ (um (idx k)) =
          φ 0 * ⟪(Hm (idx k)).starProjection u₀, E.ι z⟫_ℝ +
            ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s := by
        filter_upwards [eventually_ge_atTop n] with k hk
        exact hweak_um (idx k) z (hW_mono (hk.trans (hidx.id_le k)) hz) φ hφ_c hφ_d hφ'_c hφT
      exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
    obtain ⟨Bd, hBd_nn, hBd⟩ := continuousOn_bound_nonneg hφ'_c
    obtain ⟨Bφ, hBφ_nn, hBφ⟩ := continuousOn_bound_nonneg hφ_c
    have hcont_lin : ∀ (g : V → ℝ),
        (∀ z₁ z₂, g (z₁ + z₂) = g z₁ + g z₂) → (∀ r z, g (r • z) = r * g z) →
        (∃ C : ℝ, ∀ z : V, |g z| ≤ C * ‖z‖) → Continuous g := fun g ha hs ⟨C, hC⟩ ↦
      (LinearMap.mkContinuous ({ toFun := g, map_add' := ha, map_smul' := hs } : V →ₗ[ℝ] ℝ) C
        fun z ↦ hC z).continuous
    have hc1 : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) volume 0 T :=
        fun z ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
          refine ((lp_norm_integrable_Ioc u).const_mul (‖E.ι‖ * ‖E.ι z‖ * Bd)).mono'
            (((E.ι.continuous.comp_aestronglyMeasurable
              ((Lp.memLp u).aestronglyMeasurable.mono_set Ioc_subset_Icc_self)).inner
              aestronglyMeasurable_const).mul
              ((hφ'_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_mul, Real.norm_eq_abs]
          calc |⟪E.ι (u s), E.ι z⟫_ℝ| * |deriv φ s|
              ≤ (‖E.ι‖ * ‖u s‖ * ‖E.ι z‖) * Bd :=
                mul_le_mul ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                  (hBd s (Ioc_subset_Icc_self hs)) (abs_nonneg _) (by positivity)
            _ = ‖E.ι‖ * ‖E.ι z‖ * Bd * ‖u s‖ := by ring
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_add, inner_add_right, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_smul, inner_smul_right]; ring)
        ⟨‖E.ι‖ ^ 2 * Bd * (∫ s in (0 : ℝ)..T, ‖u s‖), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT).trans <|
            intervalIntegral.integral_mono_on hT (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
                (lp_norm_integrable_Ioc u)).const_mul (‖E.ι‖ ^ 2 * Bd * ‖z‖))
              fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                calc |⟪E.ι (u s), E.ι z⟫_ℝ| * |deriv φ s|
                    ≤ (‖E.ι‖ * ‖u s‖ * (‖E.ι‖ * ‖z‖)) * Bd :=
                      mul_le_mul ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul (E.ι.le_opNorm _) (E.ι.le_opNorm _)
                          (norm_nonneg _) (by positivity)))
                        (hBd s hs) (abs_nonneg _) (by positivity)
                  _ = ‖E.ι‖ ^ 2 * Bd * ‖z‖ * ‖u s‖ := by ring
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hc2 : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, a s (u s) z * φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ a s (u s) z * φ s) volume 0 T := fun z ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        refine ((lp_norm_integrable_Ioc u).const_mul (M * ‖z‖ * Bφ)).mono'
          ((aestronglyMeasurable_clm_apply
            (aestronglyMeasurable_clm_apply (hA_meas.mono_set Ioc_subset_Icc_self)
              ((Lp.memLp u).aestronglyMeasurable.mono_set Ioc_subset_Icc_self))
            aestronglyMeasurable_const).mul
            ((hφ_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_mul, Real.norm_eq_abs]
        calc |a s (u s) z| * |φ s|
            ≤ (M * ‖u s‖ * ‖z‖) * Bφ :=
              mul_le_mul (hA_bd s (Ioc_subset_Icc_self hs) _ _) (hBφ s (Ioc_subset_Icc_self hs))
                (abs_nonneg _) (by positivity)
          _ = M * ‖z‖ * Bφ * ‖u s‖ := by ring
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_add, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_smul, smul_eq_mul]; ring)
        ⟨M * Bφ * (∫ s in (0 : ℝ)..T, ‖u s‖), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT).trans <|
            intervalIntegral.integral_mono_on hT (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
                (lp_norm_integrable_Ioc u)).const_mul (M * Bφ * ‖z‖))
              fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                calc |a s (u s) z| * |φ s|
                    ≤ (M * ‖u s‖ * ‖z‖) * Bφ :=
                      mul_le_mul (hA_bd s hs _ _) (hBφ s hs) (abs_nonneg _) (by positivity)
                  _ = M * Bφ * ‖z‖ * ‖u s‖ := by ring
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hc3 : Continuous fun z : V ↦ ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s := by
      have hi : ∀ z : V, IntervalIntegrable (fun s ↦ ⟪f s, z⟫_ℝ * φ s) volume 0 T := fun z ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        refine ((lp_norm_integrable_Ioc f).const_mul (‖z‖ * Bφ)).mono'
          ((((Lp.memLp f).aestronglyMeasurable.mono_set Ioc_subset_Icc_self).inner
            aestronglyMeasurable_const).mul
            ((hφ_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_mul, Real.norm_eq_abs]
        calc |⟪f s, z⟫_ℝ| * |φ s|
            ≤ (‖f s‖ * ‖z‖) * Bφ :=
              mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s (Ioc_subset_Icc_self hs))
                (abs_nonneg _) (by positivity)
          _ = ‖z‖ * Bφ * ‖f s‖ := by ring
      refine hcont_lin _ (fun z₁ z₂ ↦ by
        rw [← intervalIntegral.integral_add (hi z₁) (hi z₂)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_add_right, add_mul])
        (fun r z ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [inner_smul_right]; ring)
        ⟨Bφ * (∫ s in (0 : ℝ)..T, ‖f s‖), fun z ↦ by
          have hle := (intervalIntegral.norm_integral_le_integral_norm hT).trans <|
            intervalIntegral.integral_mono_on hT (hi z).norm
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
                (lp_norm_integrable_Ioc f)).const_mul (Bφ * ‖z‖))
              fun s hs ↦ by
                rw [norm_mul, Real.norm_eq_abs]
                calc |⟪f s, z⟫_ℝ| * |φ s|
                    ≤ (‖f s‖ * ‖z‖) * Bφ :=
                      mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                        (abs_nonneg _) (by positivity)
                  _ = Bφ * ‖z‖ * ‖f s‖ := by ring
          rw [intervalIntegral.integral_const_mul] at hle
          rw [← Real.norm_eq_abs]; linarith⟩
    have hcont_all : Continuous (fun z : V ↦
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι z⟫_ℝ * deriv φ s) +
          (∫ s in (0 : ℝ)..T, a s (u s) z * φ s) -
          (φ 0 * ⟪u₀, E.ι z⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪f s, z⟫_ℝ * φ s)) :=
      (hc1.neg.add hc2).sub
        ((continuous_const.mul (continuous_const.inner E.ι.continuous)).add hc3)
    exact sub_eq_zero.mp <| closure_minimal (s := ⋃ n : ℕ, (W n : Set V))
      (by rintro z hz; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
          exact sub_eq_zero.mpr (hdense_pass n z hn))
      (isClosed_singleton.preimage hcont_all)
      (closure_mono (fun z hz ↦ by
        rw [hw_range] at hz; obtain ⟨n, rfl⟩ := hz
        exact Set.mem_iUnion.mpr ⟨n + 1, Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩⟩)
        (hs_dense v))
  have henergy_u : α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖u s‖ ^ 2 ≤ R_rhs := by
    let g_wt : Lp V 2 μT →L[ℝ] Lp V 2 μT := expWeightCLM lam
    have hinner_tend : Tendsto (fun k ↦ ⟪g_wt u, g_wt (um (idx k))⟫_ℝ) atTop
        (𝓝 (‖g_wt u‖ ^ 2)) := by
      have h := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
        ((innerSL ℝ (g_wt u)).comp g_wt)).tendsto _).comp hweak_lim
      refine (h.congr fun k ↦ ?_).trans_eq ?_
      · change ⟪g_wt u, g_wt (um (idx k))⟫_ℝ = _; rfl
      · exact congrArg 𝓝 (real_inner_self_eq_norm_sq (g_wt u))
    have hnn : 0 ≤ α⁻¹ * R_rhs := by
      have hsq := (le_inv_mul_iff₀ hα).mpr (henergy_um 0)
      rw [← expWeightCLM_norm_sq hT lam (um 0)] at hsq
      exact (sq_nonneg _).trans hsq
    have h1 : ‖g_wt u‖ ^ 2 ≤ ‖g_wt u‖ * Real.sqrt (α⁻¹ * R_rhs) :=
      le_of_tendsto hinner_tend (Eventually.of_forall fun k ↦ by
        have hsq : ‖g_wt (um (idx k))‖ ^ 2 ≤ α⁻¹ * R_rhs := by
          rw [expWeightCLM_norm_sq hT lam]; exact (le_inv_mul_iff₀ hα).mpr (henergy_um (idx k))
        exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_left
            (le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt hnn).symm) (Real.sqrt_nonneg _))
            (norm_nonneg _)))
    have h2 : ‖g_wt u‖ ≤ Real.sqrt (α⁻¹ * R_rhs) := by
      by_cases h0 : ‖g_wt u‖ = 0
      · rw [h0]; exact Real.sqrt_nonneg _
      · exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have h3 : ‖g_wt u‖ ^ 2 ≤ α⁻¹ * R_rhs := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2; rwa [Real.sq_sqrt hnn] at this
    rw [expWeightCLM_norm_sq hT lam] at h3
    exact (le_inv_mul_iff₀ hα).mp h3
  exact ⟨u, hweak_pass, henergy_u⟩

/-- **Backward Adjoint Parabolic Existence Theorem** via time reversal `t ↦ T - t` and
transpose bilinear form `a*(t)(u, v) := a(T - t)(v, u)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7, Section 7.1.2 (Adjoint parabolic evolution)"
  (relation := adapted)]
theorem faedo_galerkin_adjoint_exists (E : EvolutionTriple V H)
    {T α lam M : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (hcoerc : ∀ s ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a s v v + lam * ‖E.ι v‖ ^ 2)
    (ψ_T : H) (q_in : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∃ ψ : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
      ∀ (v : V) (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ 0 = 0 →
        (∫ s in (0 : ℝ)..T, ⟪E.ι (ψ s), E.ι v⟫_ℝ * deriv φ s) +
          (∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s) =
          φ T * ⟪ψ_T, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪q_in s, v⟫_ℝ * φ s := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have hmp := measurePreserving_sub_left_Icc T
  let astar : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun s ↦ (a (T - s)).flip
  let flipL : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.flip
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun B ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u ↦
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg u))
            fun v ↦ by
              calc ‖B v u‖ ≤ ‖B v‖ * ‖u‖ := (B v).le_opNorm u
                _ ≤ (‖B‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg u)
                _ = ‖B‖ * ‖u‖ * ‖v‖ := by ring
  have hastar_meas : AEStronglyMeasurable astar μT :=
    flipL.continuous.comp_aestronglyMeasurable
      (hA_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
  have hq_rev_mem : MemLp (fun s ↦ q_in (T - s)) 2 μT :=
    (Lp.memLp (μ := μT) q_in).comp_measurePreserving hmp
  let q_rev : Lp V 2 μT := hq_rev_mem.toLp (fun s ↦ q_in (T - s))
  obtain ⟨u, hu_weak, _⟩ := faedo_galerkin_exists E hT hα hM astar hastar_meas
    (fun s hs u v ↦ by
      have hs' : T - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa [astar, mul_assoc, mul_comm, mul_left_comm] using hA_bd (T - s) hs' v u)
    (fun s hs v ↦ hcoerc (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ v)
    ψ_T q_rev
  have hψ_mem : MemLp (fun s ↦ u (T - s)) 2 μT := (Lp.memLp u).comp_measurePreserving hmp
  let ψ : Lp V 2 μT := hψ_mem.toLp (fun s ↦ u (T - s))
  refine ⟨ψ, fun v φ hφ_c hφ_d hφ'_c hφ0 ↦ ?_⟩
  let χ : ℝ → ℝ := fun s ↦ φ (T - s)
  have hχ_d : ∀ s ∈ Icc 0 T, HasDerivAt χ (-deriv φ (T - s)) s := fun s hs ↦
    ((hφ_d (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
      ((hasDerivAt_const s T).sub (hasDerivAt_id' s))).congr_deriv (by ring)
  have hχ'_eq : ∀ s ∈ Icc 0 T, deriv χ s = -deriv φ (T - s) := fun s hs ↦ (hχ_d s hs).deriv
  have hw := hu_weak v χ
    (hφ_c.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2], by change T - s ≤ T; linarith [hs.1]⟩)
    (fun s hs ↦ by rw [hχ'_eq s hs]; exact hχ_d s hs)
    (((hφ'_c.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2],
        by change T - s ≤ T; linarith [hs.1]⟩).neg).congr
      fun s hs ↦ hχ'_eq s hs)
    (by simp [χ, hφ0])
  have hsub1 : ∫ s in (0 : ℝ)..T, ⟪E.ι (ψ s), E.ι v⟫_ℝ * deriv φ s =
      -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv χ s) := by
    have h1 : ∫ s in (0 : ℝ)..T, ⟪E.ι (ψ s), E.ι v⟫_ℝ * deriv φ s =
        ∫ s in (0 : ℝ)..T, ⟪E.ι (u (T - s)), E.ι v⟫_ℝ * deriv φ s := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by filter_upwards [hψ_mem.coeFn_toLp] with s hs; rw [hs])
    rw [h1, ← intervalIntegral.integral_neg]
    have h2 : ∫ s in (0 : ℝ)..T, -(⟪E.ι (u s), E.ι v⟫_ℝ * deriv χ s) =
        ∫ s in (0 : ℝ)..T, -(⟪E.ι (u (T - s)), E.ι v⟫_ℝ * deriv χ (T - s)) := by
      have := intervalIntegral.integral_comp_sub_left
        (f := fun r ↦ -(⟪E.ι (u r), E.ι v⟫_ℝ * deriv χ r)) (a := 0) (b := T) T
      simpa using this.symm
    rw [h2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hT] at hs
    rw [hχ'_eq (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]; ring
  have hsub2 : ∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s =
      ∫ s in (0 : ℝ)..T, astar s (u s) v * χ s := by
    have h1 : ∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s =
        ∫ s in (0 : ℝ)..T, a s v (u (T - s)) * φ s := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by filter_upwards [hψ_mem.coeFn_toLp] with s hs; rw [hs])
    rw [h1]
    have := intervalIntegral.integral_comp_sub_left
      (f := fun r ↦ astar r (u r) v * χ r) (a := 0) (b := T) T
    rw [show T - T = 0 by ring, sub_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [astar, χ, sub_sub_cancel]
  have hsub3 : ∫ s in (0 : ℝ)..T, ⟪q_in s, v⟫_ℝ * φ s =
      ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s := by
    have h1 : ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s =
        ∫ s in (0 : ℝ)..T, ⟪q_in (T - s), v⟫_ℝ * χ s := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by filter_upwards [hq_rev_mem.coeFn_toLp] with s hs; rw [hs])
    rw [h1]
    have := intervalIntegral.integral_comp_sub_left
      (f := fun r ↦ ⟪q_in r, v⟫_ℝ * φ r) (a := 0) (b := T) T
    rw [show T - T = 0 by ring, sub_zero] at this
    rw [← this]
  rw [hsub1, hsub2, hsub3, show φ T = χ 0 by simp [χ]]; exact hw

omit [TopologicalSpace.SeparableSpace V] in
/-- **Exact Energy Equality and Continuous-Dependence Stability** for Bochner-regular
parabolic solutions on any Gelfand triple `E : EvolutionTriple V H` (directly reusing
`nonautonomous_parabolic_energy_le` from `LionsMagenesTrace`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7, Section 7.1.2 (Parabolic energy identity & uniqueness)"
  (relation := adapted)]
theorem parabolic_energy_equality_and_stability (E : EvolutionTriple V H)
    {T α lam : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hcoerc : ∀ r ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a r v v + lam * ‖E.ι v‖ ^ 2)
    {u₁ u₂ : ℝ → V} {g₁ g₂ f₁ f₂ : ℝ → StrongDual ℝ V}
    (hw₁ : ∀ r ∈ Icc 0 T, ∀ v : V, g₁ r v + a r (u₁ r) v = f₁ r v)
    (hw₂ : ∀ r ∈ Icc 0 T, ∀ v : V, g₂ r v + a r (u₂ r) v = f₂ r v)
    (henergy : ∀ r ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖E.ι (u₁ s - u₂ s)‖ ^ 2) (2 * (g₁ r - g₂ r) (u₁ r - u₂ r)) r)
    (hu_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖u₁ r - u₂ r‖ ^ 2) (Icc 0 T))
    (hf_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖f₁ r - f₂ r‖ ^ 2) (Icc 0 T))
    (hg_c : ContinuousOn (fun r ↦ (g₁ r - g₂ r) (u₁ r - u₂ r)) (Icc 0 T)) :
    Real.exp (-2 * lam * T) * ‖E.ι (u₁ T - u₂ T)‖ ^ 2 +
        α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u₁ r - u₂ r‖ ^ 2 ≤
      ‖E.ι (u₁ 0 - u₂ 0)‖ ^ 2 +
        α⁻¹ * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖f₁ r - f₂ r‖ ^ 2 :=
  nonautonomous_parabolic_energy_le E hT hα a hcoerc
    (u := fun r ↦ u₁ r - u₂ r) (g := fun r ↦ g₁ r - g₂ r) (f := fun r ↦ f₁ r - f₂ r)
    (fun r hr v ↦ by
      change (g₁ r v - g₂ r v) + a r (u₁ r - u₂ r) v = f₁ r v - f₂ r v
      rw [map_sub, sub_apply]; linarith [hw₁ r hr v, hw₂ r hr v])
    henergy hu_c hf_c hg_c

end FaedoGalerkin

end OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
