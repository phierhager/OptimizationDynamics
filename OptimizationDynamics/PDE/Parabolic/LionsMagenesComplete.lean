/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
public import OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Complete Lions–Magenes Well-Posedness for Non-Autonomous Parabolic PDEs

Upgrades `FaedoGalerkinEvolution.lean` to the full textbook Lions–Magenes / Evans §5.9.2 Thm. 3
and §7.1.2 Thms. 1–4 theory with **zero** `HasDerivAt ‖u‖²`, **zero** `ContinuousOn`, **zero**
symmetry, and **zero** time-differentiability hypotheses on `a(t)`:

1. **Elementary `C¹` Mollifier & `L²` Convergence** (`moll`, `mollEps`, `mollConv`,
   `mollConv_L2_le`, `mollConv_tendsto_L2`).
2. **Lions–Magenes Space `W(0, T) ↪ C([0, T], H)` & Exact Energy Equality**
   (`lions_magenes_interior_energy`, `lions_magenes_energy_eq`, `lions_magenes_ibp`):
   - `ũ ∈ C([0, T], H)` with `ũ 0 = u₀`, `ũ =ᵐ ι ∘ u`,
   - exact energy equality `‖ũ t‖² - ‖ũ s‖² = 2 ∫_s^t ⟪g r, u r⟫ dr` for ALL `s, t ∈ [0, T]`,
   - exact weak scalar FTC `⟪ũ t, ι v⟫ - ⟪ũ s, ι v⟫ = ∫_s^t ⟪g r, v⟫ dr` for ALL `s, t ∈ [0, T]`,
   - polarized IBP `⟪ũ t, ṽ t⟫ - ⟪ũ s, ṽ s⟫ = ∫_s^t (⟪g_u, v⟫ + ⟪g_v, u⟫) dr`.
   Proved via interior `C¹` mollification + even/odd reflection at both `0` and `T`.
3. **Full Parabolic Well-Posedness & Weak Green's Formula**
   (`lions_magenes_parabolic_wellposed`, `lions_magenes_adjoint_duality`):
   - existence of `u ∈ L²(0, T; V)`, weak time derivative `g = f - A u ∈ L²(0, T; V)` with
     `‖g‖ ≤ ‖f‖ + M ‖u‖`, and `ũ ∈ C([0, T], H)` with `ũ 0 = u₀`,
   - **unconditional uniqueness** among ALL `IsWeakParabolicSol E a u₀ f`,
   - exact energy equality for ALL `t ∈ [0, T]`,
   - exponentially weighted `C([0, T], H) × L²(0, T; V)` stability bound for ALL `t ∈ [0, T]`,
   - exact weak-form adjoint duality `⟪ũ T, ψ_T⟫ - ⟪u₀, ψ̃ 0⟫ = ∫₀ᵀ (⟪f, ψ⟫ - ⟪q, u⟫) dr`.

Cites only verified keys [evans2010] and [brezis2011].
-/

@[expose] public section

set_option linter.style.longFile 3400

noncomputable section

open Metric Set Filter Topology MeasureTheory Module
open scoped BigOperators InnerProductSpace ENNReal

namespace OptimizationDynamics.PDE.Parabolic.LionsMagenesComplete

open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution

/-! ### Section 0: Compact shared helpers -/

section Helpers

private lemma continuousOn_bound_nonneg {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, |φ s| ≤ B := by
  by_cases hne : (Icc a b).Nonempty
  · obtain ⟨_, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ.norm
    exact ⟨|φ _| , abs_nonneg _, fun s hs ↦ by simpa [Real.norm_eq_abs] using hmax hs⟩
  · exact ⟨0, le_rfl, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

private lemma lp_sq_integrable {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    (z : Lp E 2 μ) : Integrable (fun s ↦ ‖z s‖ ^ 2) μ :=
  ((Lp.memLp z).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
    (Eventually.of_forall fun _ ↦ Real.rpow_two _)

private lemma aestronglyMeasurable_union_Icc {E : Type*} [NormedAddCommGroup E]
    {a b c : ℝ} {f : ℝ → E}
    (h1 : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (h2 : AEStronglyMeasurable f (volume.restrict (Icc b c))) :
    AEStronglyMeasurable f (volume.restrict (Icc a b ∪ Icc b c)) :=
  (h1.add_measure h2).mono_measure (Measure.restrict_union_le (Icc a b) (Icc b c))

private lemma l1_of_l2 {V : Type*} [NormedAddCommGroup V] {a b : ℝ} {u : ℝ → V}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc a b) volume) :
    IntegrableOn u (Icc a b) volume :=
  ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).add hu2).mono' hu_m
    (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u s‖ - 1), norm_nonneg (u s)])

private lemma l2_inner_integrable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} {p q : ℝ → V}
    (hp_m : AEStronglyMeasurable p (volume.restrict (Icc a b)))
    (hp2 : IntegrableOn (fun s ↦ ‖p s‖ ^ 2) (Icc a b) volume)
    (hq_m : AEStronglyMeasurable q (volume.restrict (Icc a b)))
    (hq2 : IntegrableOn (fun s ↦ ‖q s‖ ^ 2) (Icc a b) volume) :
    IntegrableOn (fun s ↦ ⟪p s, q s⟫_ℝ) (Icc a b) volume :=
  (hp2.add hq2).mono' (hp_m.inner hq_m) (Eventually.of_forall fun s ↦ by
    change |⟪p s, q s⟫_ℝ| ≤ ‖p s‖ ^ 2 + ‖q s‖ ^ 2
    nlinarith [abs_real_inner_le_norm (p s) (q s), sq_nonneg (‖p s‖ - ‖q s‖)])

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {a b p q : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc a b) volume)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) : IntervalIntegrable f volume p q := by
  rw [intervalIntegrable_iff]
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hp hq))

private lemma continuousOn_eq_of_ae_eq {H : Type*} [NormedAddCommGroup H]
    {a b : ℝ} (hab : a < b) {f₁ f₂ : ℝ → H}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b))
    (hae : ∀ᵐ r ∂(volume.restrict (Icc a b)), f₁ r = f₂ r) :
    ∀ t ∈ Icc a b, f₁ t = f₂ t := by
  intro t ht
  by_contra hne
  have hpos_t : 0 < ‖f₁ t - f₂ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp
    ((hf₁.sub hf₂).continuousWithinAt ht) (‖f₁ t - f₂ t‖ / 2) (by linarith)
  let a' := max a (t - δ / 2)
  let b' := min b (t + δ / 2)
  have hlt : a' < b' := lt_min (max_lt hab (by linarith [ht.2]))
    (max_lt (by linarith [ht.1]) (by linarith))
  have hpos : 0 < volume (Icc a' b') := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hnull : volume {r ∈ Icc a' b' | f₁ r ≠ f₂ r} = 0 :=
    measure_mono_null (s := {r ∈ Icc a' b' | f₁ r ≠ f₂ r}) (t := {r | ¬f₁ r = f₂ r} ∩ Icc a b)
      (fun r hr ↦ ⟨hr.2, hsub hr.1⟩)
      (by
        have h0 : (volume.restrict (Icc a b)) {r | ¬f₁ r = f₂ r} = 0 :=
          (ae_iff (μ := volume.restrict (Icc a b))).mp hae
        rw [Measure.restrict_apply' measurableSet_Icc] at h0
        exact h0)
  have ⟨r, hr, heqr⟩ : ∃ r ∈ Icc a' b', f₁ r = f₂ r := by
    by_contra hall; push Not at hall
    have : {r ∈ Icc a' b' | f₁ r ≠ f₂ r} = Icc a' b' := by
      ext r; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall r h⟩⟩
    rw [this] at hnull; exact hpos.ne' hnull
  have hdist : dist r t < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1, le_max_right a (t - δ / 2)],
      by linarith [hr.2, min_le_right b (t + δ / 2)]⟩
  have hlt_n := hd (hsub hr) hdist
  rw [dist_eq_norm, Pi.sub_apply, Pi.sub_apply, heqr, sub_self, zero_sub, norm_neg] at hlt_n
  linarith

private lemma scalar_exp_ibp {t lam φ₀ : ℝ} (ht : 0 ≤ t) {h φ : ℝ → ℝ}
    (hh : IntegrableOn h (Icc 0 t) volume)
    (hφ_eq : ∀ s ∈ Icc 0 t, φ₀ + ∫ r in (0 : ℝ)..s, h r = φ s) :
    Real.exp (-2 * lam * t) * φ t - φ₀ =
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (h s - 2 * lam * φ s) := by
  let μt : Measure ℝ := volume.restrict (Icc 0 t)
  have he_c : Continuous (fun s : ℝ ↦ Real.exp (-2 * lam * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hde : ∀ r : ℝ,
      HasDerivAt (fun s ↦ Real.exp (-2 * lam * s)) (-2 * lam * Real.exp (-2 * lam * r)) r :=
    fun r ↦ ((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id' r).const_mul (-2 * lam))).congr_deriv
      (by ring)
  have hfe_c : Continuous (fun s : ℝ ↦ -2 * lam * Real.exp (-2 * lam * s)) :=
    continuous_const.mul he_c
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      (-2 * lam * Real.exp (-2 * lam * p.1)) * h p.2) (μt.prod μt) :=
    (hfe_c.continuousOn.integrableOn_Icc.norm.mul_prod hh.norm).mono'
      (hfe_c.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ by rw [norm_mul])
  let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
  have hiter : ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) *
        (∫ r in (0 : ℝ)..s, h r) =
      ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * h r := by
    have h1 : ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) *
          (∫ r in (0 : ℝ)..s, h r) =
        ∫ p in S₁, (-2 * lam * Real.exp (-2 * lam * p.1)) * h p.2 ∂(μt.prod μt) := by
      rw [← integral_indicator hS₁, integral_prod _ (hprod.indicator hS₁),
        intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [show (fun r ↦ S₁.indicator (fun p : ℝ × ℝ ↦
          (-2 * lam * Real.exp (-2 * lam * p.1)) * h p.2) (s, r)) =
          (Iic s).indicator (fun r ↦ (-2 * lam * Real.exp (-2 * lam * s)) * h r) by
            ext r; by_cases hr : r ≤ s <;> simp [S₁, hr],
        integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic s ∩ Icc 0 t = Icc 0 s by ext r; exact ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a⟩,
          fun ⟨a, b⟩ ↦ ⟨b, a, b.trans hs.2⟩⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1,
        intervalIntegral.integral_const_mul]
    have h2 : ∫ p in S₁, (-2 * lam * Real.exp (-2 * lam * p.1)) * h p.2 ∂(μt.prod μt) =
        ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * h r := by
      rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁),
        intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [show (fun s ↦ S₁.indicator (fun p : ℝ × ℝ ↦
          (-2 * lam * Real.exp (-2 * lam * p.1)) * h p.2) (s, r)) =
          (Ici r).indicator (fun s ↦ (-2 * lam * Real.exp (-2 * lam * s)) * h r) by
            ext s; by_cases hs : r ≤ s <;> simp [S₁, hs],
        integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        show Ici r ∩ Icc 0 t = Icc r t by ext s; exact ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩,
          fun ⟨a, b⟩ ↦ ⟨a, hr.1.trans a, b⟩⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hde s)
          ((continuous_const.mul he_c).intervalIntegrable r t)]
    exact h1.trans h2
  have hconst : ∫ s in (0 : ℝ)..t, (-2 * lam * Real.exp (-2 * lam * s)) * φ₀ =
      (Real.exp (-2 * lam * t) - 1) * φ₀ := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hde r)
        ((continuous_const.mul he_c).intervalIntegrable 0 t), mul_zero, Real.exp_zero]
  obtain ⟨Be, _, hBe⟩ := continuousOn_bound_nonneg (he_c.continuousOn (s := Icc 0 t))
  have hi_eh : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * h s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((hh.norm.const_mul Be).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).mono'
      ((he_c.aestronglyMeasurable.mul hh.aestronglyMeasurable).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hBe s (Ioc_subset_Icc_self hs)) (norm_nonneg _))
  have hi_h : IntervalIntegrable h volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc hh ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  have hφ_c : ContinuousOn φ (Icc 0 t) :=
    (continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le ht]; exact hh)).mono (by rw [uIcc_of_le ht]))).congr
      fun s hs ↦ (hφ_eq s hs).symm
  have hi_eφ : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * (-2 * lam * φ s))
      volume 0 t :=
    ((he_c.continuousOn.mul (continuousOn_const.mul hφ_c)).mono
      (by rw [uIcc_of_le ht])).intervalIntegrable
  have hs1 : ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (-2 * lam * φ s) =
      (Real.exp (-2 * lam * t) - 1) * φ₀ +
      ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * h r := by
    have hcongr1 : ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (-2 * lam * φ s) =
        ∫ s in (0 : ℝ)..t,
          ((-2 * lam * Real.exp (-2 * lam * s)) * φ₀ +
            (-2 * lam * Real.exp (-2 * lam * s)) * (∫ r in (0 : ℝ)..s, h r)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; rw [← hφ_eq s hs]; ring
    have hi_c1 : IntervalIntegrable (fun s ↦ (-2 * lam * Real.exp (-2 * lam * s)) * φ₀)
        volume 0 t :=
      ((continuous_const.mul he_c).mul continuous_const).intervalIntegrable 0 t
    have hi_c2 : IntervalIntegrable (fun s ↦
        (-2 * lam * Real.exp (-2 * lam * s)) * (∫ r in (0 : ℝ)..s, h r)) volume 0 t :=
      (((continuous_const.mul he_c).continuousOn.mul
        ((intervalIntegral.continuousOn_primitive_interval
          (by rw [uIcc_of_le ht]; exact hh)).mono (by rw [uIcc_of_le ht]))).mono
        (by rw [uIcc_of_le ht])).intervalIntegrable
    rw [hcongr1, intervalIntegral.integral_add hi_c1 hi_c2, hconst, hiter]
  have hs2 : ∫ r in (0 : ℝ)..t, (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * h r =
      Real.exp (-2 * lam * t) * (∫ r in (0 : ℝ)..t, h r) -
      ∫ r in (0 : ℝ)..t, Real.exp (-2 * lam * r) * h r := by
    rw [show (fun r ↦ (Real.exp (-2 * lam * t) - Real.exp (-2 * lam * r)) * h r) =
        (fun r ↦ Real.exp (-2 * lam * t) * h r - Real.exp (-2 * lam * r) * h r) by ext r; ring,
      intervalIntegral.integral_sub (hi_h.const_mul _) hi_eh, intervalIntegral.integral_const_mul]
  have hadd : (∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * h s) +
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (-2 * lam * φ s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * (h s - 2 * lam * φ s) := by
    rw [← intervalIntegral.integral_add hi_eh hi_eφ]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hφt := hφ_eq t ⟨ht, le_rfl⟩
  rw [← hadd, hs1, hs2, ← hφt]
  ring

private lemma interval_cs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c d : ℝ} (hcd : c ≤ d) {p q : ℝ → V}
    (hp_m : AEStronglyMeasurable p (volume.restrict (Icc c d)))
    (hp2 : IntegrableOn (fun r ↦ ‖p r‖ ^ 2) (Icc c d) volume)
    (hq_m : AEStronglyMeasurable q (volume.restrict (Icc c d)))
    (hq2 : IntegrableOn (fun r ↦ ‖q r‖ ^ 2) (Icc c d) volume) :
    ∫ r in c..d, |⟪p r, q r⟫_ℝ| ≤
      Real.sqrt (∫ r in c..d, ‖p r‖ ^ 2) * Real.sqrt (∫ r in c..d, ‖q r‖ ^ 2) := by
  have hp_nn : 0 ≤ ∫ r in c..d, ‖p r‖ ^ 2 :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
  have hq_nn : 0 ≤ ∫ r in c..d, ‖q r‖ ^ 2 :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
  have hlam : ∀ α : ℝ, 0 < α →
      2 * ∫ r in c..d, |⟪p r, q r⟫_ℝ| ≤
        α * (∫ r in c..d, ‖p r‖ ^ 2) + α⁻¹ * (∫ r in c..d, ‖q r‖ ^ 2) := fun α hα ↦ by
    have hi_pq : IntervalIntegrable (fun r ↦ 2 * |⟪p r, q r⟫_ℝ|) volume c d :=
      intervalIntegrable_of_integrableOn_Icc
        (((l2_inner_integrable hp_m hp2 hq_m hq2).norm).const_mul 2)
        ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
    have hi_p := intervalIntegrable_of_integrableOn_Icc hp2 ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
    have hi_q := intervalIntegrable_of_integrableOn_Icc hq2 ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_p.const_mul _) (hi_q.const_mul _)]
    refine intervalIntegral.integral_mono_on hcd hi_pq
      ((hi_p.const_mul _).add (hi_q.const_mul _)) fun r _ ↦ ?_
    have hsq : 0 ≤ (Real.sqrt α * ‖p r‖ - (Real.sqrt α)⁻¹ * ‖q r‖) ^ 2 := sq_nonneg _
    have hex : (Real.sqrt α * ‖p r‖ - (Real.sqrt α)⁻¹ * ‖q r‖) ^ 2 =
        α * ‖p r‖ ^ 2 + α⁻¹ * ‖q r‖ ^ 2 - 2 * (‖p r‖ * ‖q r‖) := by
      rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hα.le]
      calc α * ‖p r‖ ^ 2 - 2 * (Real.sqrt α * ‖p r‖) * ((Real.sqrt α)⁻¹ * ‖q r‖) +
            α⁻¹ * ‖q r‖ ^ 2
          = α * ‖p r‖ ^ 2 + α⁻¹ * ‖q r‖ ^ 2 -
            2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖p r‖ * ‖q r‖) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', mul_one]
    nlinarith [abs_real_inner_le_norm (p r) (q r)]
  set P := ∫ r in c..d, ‖p r‖ ^ 2
  set Q := ∫ r in c..d, ‖q r‖ ^ 2
  by_cases hP : P = 0
  · rw [hP, Real.sqrt_zero, zero_mul]
    refine le_of_forall_pos_le_add fun δ hδ ↦ by
      rw [zero_add]
      have := hlam (Q / (2 * δ) + 1) (by positivity)
      rw [hP, mul_zero, zero_add] at this
      have hqle : (Q / (2 * δ) + 1)⁻¹ * Q ≤ 2 * δ := by
        have hpos : 0 < Q / (2 * δ) + 1 := by positivity
        rw [inv_mul_le_iff₀ hpos]
        have hmul : (Q / (2 * δ) + 1) * (2 * δ) = Q + 2 * δ := by field_simp [hδ.ne']
        linarith
      linarith
  · by_cases hQ : Q = 0
    · rw [hQ, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ by
        rw [zero_add]
        have := hlam (2 * δ / (P + 1)) (by positivity)
        rw [hQ, mul_zero, add_zero] at this
        have hple : 2 * δ / (P + 1) * P ≤ 2 * δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hp_nn]
        linarith
    · have hPp : 0 < P := lt_of_le_of_ne hp_nn (Ne.symm hP)
      have hQp : 0 < Q := lt_of_le_of_ne hq_nn (Ne.symm hQ)
      have := hlam (Real.sqrt Q / Real.sqrt P) (by positivity)
      have heq : Real.sqrt Q / Real.sqrt P * P + (Real.sqrt Q / Real.sqrt P)⁻¹ * Q =
          2 * (Real.sqrt P * Real.sqrt Q) := by
        have hsp : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hPp).ne'
        have hsq : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQp).ne'
        calc Real.sqrt Q / Real.sqrt P * P + (Real.sqrt Q / Real.sqrt P)⁻¹ * Q
            = Real.sqrt Q / Real.sqrt P * Real.sqrt P ^ 2 +
              Real.sqrt P / Real.sqrt Q * Real.sqrt Q ^ 2 := by
                rw [Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn, inv_div]
          _ = 2 * (Real.sqrt P * Real.sqrt Q) := by field_simp [hsp, hsq]; ring
      linarith

end Helpers

/-! ### Section 1: Elementary `C¹` mollifier and `L²` convolution convergence -/

section Mollifier

/-- Elementary `C¹` compactly supported even bump kernel on `ℝ`, normalized to `∫ η = 1`. -/
def moll (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (15 / 16 : ℝ) * (1 - r ^ 2) ^ 2 else 0

/-- Continuous derivative of `moll`, supported in `[-1, 1]`. -/
def mollDeriv (r : ℝ) : ℝ :=
  if |r| ≤ 1 then -(15 / 4 : ℝ) * r * (1 - r ^ 2) else 0

/-- Rescaled mollifier `η_ε(r) := ε⁻¹ * η(r / ε)`. -/
def mollEps (ε r : ℝ) : ℝ := ε⁻¹ * moll (r / ε)

/-- Derivative of `mollEps`: `η_ε'(r) = ε⁻² * η'(r / ε)`. -/
def mollEpsDeriv (ε r : ℝ) : ℝ := (ε ^ 2)⁻¹ * mollDeriv (r / ε)

lemma moll_nonneg (r : ℝ) : 0 ≤ moll r := by unfold moll; split_ifs <;> positivity

lemma moll_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ |r|) : moll r = 0 := by
  unfold moll; split_ifs with h
  · have hsq : r ^ 2 = 1 := by rw [← sq_abs, le_antisymm h hr]; norm_num
    rw [hsq]; norm_num
  · rfl

lemma mollDeriv_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ |r|) : mollDeriv r = 0 := by
  unfold mollDeriv; split_ifs with h
  · have hsq : r ^ 2 = 1 := by rw [← sq_abs, le_antisymm h hr]; norm_num
    rw [hsq]; norm_num
  · rfl

lemma moll_continuous : Continuous moll := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  by_cases h1 : |r| < 1
  · have hev : ∀ᶠ x in 𝓝 r, moll x = (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds h1] with x hx
      unfold moll; exact ite_eq_left (le_of_lt hx)
    exact ((continuous_const.mul
      ((continuous_const.sub (continuous_pow 2)).pow 2)).continuousAt).congr
      (hev.mono fun _ hx ↦ hx.symm)
  · by_cases h2 : 1 < |r|
    · have hev : ∀ᶠ x in 𝓝 r, moll x = 0 := by
        filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds h2] with x hx
        exact moll_eq_zero_of_one_le (le_of_lt hx)
      exact continuousAt_const.congr (hev.mono fun _ hx ↦ hx.symm)
    · have hsq : r ^ 2 = 1 := by
        rw [← sq_abs, le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)]; norm_num
      rw [ContinuousAt, moll_eq_zero_of_one_le (le_of_not_gt h1), Metric.tendsto_nhds]
      intro ε hε
      have hc : Continuous (fun x : ℝ ↦ (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2) :=
        continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow 2)
      filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto r) ε hε] with x hx
      unfold moll; split_ifs
      · simpa [hsq] using hx
      · simpa using hε

lemma mollDeriv_continuous : Continuous mollDeriv := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  by_cases h1 : |r| < 1
  · have hev : ∀ᶠ x in 𝓝 r, mollDeriv x = -(15 / 4 : ℝ) * x * (1 - x ^ 2) := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds h1] with x hx
      unfold mollDeriv; exact ite_eq_left (le_of_lt hx)
    exact (((continuous_const.mul continuous_id).mul
      (continuous_const.sub (continuous_pow 2))).continuousAt).congr
      (hev.mono fun _ hx ↦ hx.symm)
  · by_cases h2 : 1 < |r|
    · have hev : ∀ᶠ x in 𝓝 r, mollDeriv x = 0 := by
        filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds h2] with x hx
        exact mollDeriv_eq_zero_of_one_le (le_of_lt hx)
      exact continuousAt_const.congr (hev.mono fun _ hx ↦ hx.symm)
    · have hsq : r ^ 2 = 1 := by
        rw [← sq_abs, le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)]; norm_num
      rw [ContinuousAt, mollDeriv_eq_zero_of_one_le (le_of_not_gt h1), Metric.tendsto_nhds]
      intro ε hε
      have hc : Continuous (fun x : ℝ ↦ -(15 / 4 : ℝ) * x * (1 - x ^ 2)) :=
        (continuous_const.mul continuous_id).mul (continuous_const.sub (continuous_pow 2))
      filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto r) ε hε] with x hx
      unfold mollDeriv; split_ifs
      · simpa [hsq, Real.dist_eq] using hx
      · simpa using hε

lemma moll_hasDerivAt (r : ℝ) : HasDerivAt moll (mollDeriv r) r := by
  by_cases h1 : |r| < 1
  · have hev : moll =ᶠ[𝓝 r] fun x ↦ (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds h1] with x hx
      unfold moll; exact ite_eq_left (le_of_lt hx)
    have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    rw [show mollDeriv r = -(15 / 4 : ℝ) * r * (1 - r ^ 2) by
      unfold mollDeriv; exact ite_eq_left (le_of_lt h1)]
    exact (((hp.pow 2).const_mul (15 / 16 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · by_cases h2 : 1 < |r|
    · have hev : moll =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds h2] with x hx
        exact moll_eq_zero_of_one_le (le_of_lt hx)
      rw [mollDeriv_eq_zero_of_one_le (le_of_lt h2)]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : |r| = 1 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      have hsq : r ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      rw [mollDeriv_eq_zero_of_one_le (le_of_eq heq.symm), hasDerivAt_iff_tendsto_slope_zero]
      have hlim0 : Tendsto (fun t : ℝ ↦ (15 / 16 : ℝ) * |t| * (2 + |t|) ^ 2) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ (15 / 16 : ℝ) * |t| * (2 + |t|) ^ 2) :=
          (continuous_const.mul continuous_abs).mul ((continuous_const.add continuous_abs).pow 2)
        simpa using hc.tendsto 0
      refine squeeze_zero_norm (fun t ↦ ?_) (tendsto_nhdsWithin_of_tendsto_nhds hlim0)
      rw [moll_eq_zero_of_one_le (le_of_eq heq.symm), sub_zero, smul_eq_mul,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold moll; split_ifs with h
      · have hdiff : |1 - (r + t) ^ 2| ≤ |t| * (2 + |t|) := by
          rw [show 1 - (r + t) ^ 2 = -t * (2 * r + t) by nlinarith [hsq], abs_mul, abs_neg]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
          calc |2 * r + t| ≤ |2 * r| + |t| := abs_add_le _ _
            _ = 2 + |t| := by rw [abs_mul, abs_of_pos (two_pos (α := ℝ)), heq, mul_one]
        by_cases ht : t = 0
        · simp [ht]
        · rw [abs_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16), abs_pow]
          calc |t|⁻¹ * ((15 / 16 : ℝ) * |1 - (r + t) ^ 2| ^ 2)
              ≤ |t|⁻¹ * ((15 / 16 : ℝ) * (|t| * (2 + |t|)) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (by norm_num)) (by positivity)
            _ = (15 / 16 : ℝ) * |t| * (2 + |t|) ^ 2 := by
                have hne : |t| ≠ 0 := abs_ne_zero.mpr ht
                field_simp [hne]
      · rw [abs_zero, mul_zero]; positivity

lemma moll_integral_eq_one : ∫ r in (-1 : ℝ)..1, moll r = 1 := by
  have hcongr : ∫ r in (-1 : ℝ)..1, moll r =
      ∫ r in (-1 : ℝ)..1, (15 / 16 : ℝ) * (1 - r ^ 2) ^ 2 :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
      unfold moll; exact ite_eq_left (abs_le.mpr hr)
  rw [hcongr]
  have hd : ∀ r ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (15 / 16 : ℝ) * (x - 2 * x ^ 3 / 3 + x ^ 5 / 5))
        ((15 / 16 : ℝ) * (1 - r ^ 2) ^ 2) r := fun r _ ↦
    (((hasDerivAt_id' r).sub (((hasDerivAt_pow 3 r).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 5 r).div_const 5) |>.const_mul (15 / 16 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).intervalIntegrable
      (-1) 1)]
  norm_num

lemma mollEps_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 ≤ mollEps ε r :=
  mul_nonneg (inv_nonneg.mpr hε.le) (moll_nonneg _)

lemma mollEps_eq_zero {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ |r|) : mollEps ε r = 0 := by
  unfold mollEps
  rw [moll_eq_zero_of_one_le (by rw [abs_div, abs_of_pos hε]; exact (one_le_div hε).mpr hr),
    mul_zero]

lemma mollEps_hasDerivAt {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (mollEps ε) (mollEpsDeriv ε r) r := by
  have hd0 : HasDerivAt (fun x : ℝ ↦ moll (x / ε)) (mollDeriv (r / ε) * (1 / ε)) r :=
    HasDerivAt.comp (h₂ := moll) (h := fun x : ℝ ↦ x / ε) r
      (moll_hasDerivAt (r / ε)) ((hasDerivAt_id' r).div_const ε)
  have hd : HasDerivAt (fun x : ℝ ↦ ε⁻¹ * moll (x / ε))
      (ε⁻¹ * (mollDeriv (r / ε) * (1 / ε))) r := hd0.const_mul ε⁻¹
  have heq : ε⁻¹ * (mollDeriv (r / ε) * (1 / ε)) = mollEpsDeriv ε r := by
    unfold mollEpsDeriv; field_simp [hε.ne']
  rw [← heq]; exact hd

lemma mollEps_continuous {ε : ℝ} (_hε : 0 < ε) : Continuous (mollEps ε) :=
  continuous_const.mul (moll_continuous.comp (continuous_id.div_const ε))

lemma mollEpsDeriv_continuous {ε : ℝ} (_hε : 0 < ε) : Continuous (mollEpsDeriv ε) :=
  continuous_const.mul (mollDeriv_continuous.comp (continuous_id.div_const ε))

lemma mollEps_bound {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |mollEps ε r| ≤ ε⁻¹ * (15 / 16) := by
  unfold mollEps moll
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    have h1 : (r / ε) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [h, abs_nonneg (r / ε)]
    have h2 : (1 - (r / ε) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r / ε), h1]
    linarith
  · norm_num

lemma mollEpsDeriv_bound {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |mollEpsDeriv ε r| ≤ (ε ^ 2)⁻¹ * (15 / 4) := by
  unfold mollEpsDeriv mollDeriv
  rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε 2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    have h1 : (r / ε) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [h, abs_nonneg (r / ε)]
    have h2 : |1 - (r / ε) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (r / ε)]
    calc (15 / 4 : ℝ) * |r / ε| * |1 - (r / ε) ^ 2|
        ≤ (15 / 4 : ℝ) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) h2 (abs_nonneg _) (by norm_num)
      _ = 15 / 4 := by norm_num
  · norm_num

lemma mollEps_integral_eq_one {ε : ℝ} (hε : 0 < ε) : ∫ r in (-ε)..ε, mollEps ε r = 1 := by
  unfold mollEps
  rw [intervalIntegral.integral_const_mul]
  have hcv := intervalIntegral.integral_comp_div (f := moll) (a := -ε) (b := ε) hε.ne'
  rw [show -ε / ε = -1 by field_simp [hε.ne'], div_self hε.ne'] at hcv
  rw [hcv, moll_integral_eq_one, smul_eq_mul, mul_one, inv_mul_cancel₀ hε.ne']

lemma mollEps_integral_window {ε t a b : ℝ} (hε : 0 < ε) (hl : a + ε ≤ t) (hr : t + ε ≤ b) :
    ∫ s in a..b, mollEps ε (t - s) = 1 := by
  have hc : Continuous (fun s : ℝ ↦ mollEps ε (t - s)) :=
    (mollEps_continuous hε).comp (continuous_const.sub continuous_id)
  have hz1 : ∫ s in a..(t - ε), mollEps ε (t - s) = 0 := by
    rw [show ∫ s in a..(t - ε), mollEps ε (t - s) = ∫ _s in a..(t - ε), (0 : ℝ) from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith : a ≤ t - ε)] at hs
        exact mollEps_eq_zero hε (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])]
    exact intervalIntegral.integral_zero
  have hz2 : ∫ s in (t + ε)..b, mollEps ε (t - s) = 0 := by
    rw [show ∫ s in (t + ε)..b, mollEps ε (t - s) = ∫ _s in (t + ε)..b, (0 : ℝ) from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr] at hs
        exact mollEps_eq_zero hε (by rw [abs_of_nonpos (by linarith [hs.1])]; linarith [hs.1])]
    exact intervalIntegral.integral_zero
  have hsub1 : ∫ s in a..b, mollEps ε (t - s) = ∫ s in (t - ε)..(t + ε), mollEps ε (t - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable a (t - ε)) (hc.intervalIntegrable (t - ε) b),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (t - ε) (t + ε)) (hc.intervalIntegrable (t + ε) b),
        hz1, hz2, zero_add, add_zero]
  rw [hsub1]
  have hcv := intervalIntegral.integral_comp_sub_left (f := mollEps ε) (a := t - ε) (b := t + ε) t
  rw [show t - (t + ε) = -ε by ring, show t - (t - ε) = ε by ring] at hcv
  rw [hcv, mollEps_integral_eq_one hε]

/-- `C¹` time mollification of `u : ℝ → V` over `[a, b]`:
`u_ε(t) := ∫ s in a..b, mollEps ε (t - s) • u s`. -/
def mollConv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b ε : ℝ) (u : ℝ → V) (t : ℝ) : V :=
  ∫ s in a..b, mollEps ε (t - s) • u s

/-- Derivative of `mollConv`: `∫ s in a..b, mollEpsDeriv ε (t - s) • u s`. -/
def mollConvDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b ε : ℝ) (u : ℝ → V) (t : ℝ) : V :=
  ∫ s in a..b, mollEpsDeriv ε (t - s) • u s

private lemma mollConv_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b ε : ℝ} (hε : 0 < ε) {u : ℝ → V} (hu : IntegrableOn u (Icc a b) volume) (t : ℝ) :
    IntegrableOn (fun s ↦ mollEps ε (t - s) • u s) (Icc a b) volume :=
  (hu.norm.const_mul (ε⁻¹ * (15 / 16))).mono'
    (((mollEps_continuous hε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hu.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mollEps_bound hε _) (norm_nonneg _))

private lemma mollConvDeriv_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b ε : ℝ} (hε : 0 < ε) {u : ℝ → V} (hu : IntegrableOn u (Icc a b) volume) (t : ℝ) :
    IntegrableOn (fun s ↦ mollEpsDeriv ε (t - s) • u s) (Icc a b) volume :=
  (hu.norm.const_mul ((ε ^ 2)⁻¹ * (15 / 4))).mono'
    (((mollEpsDeriv_continuous hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mollEpsDeriv_bound hε _) (norm_nonneg _))

@[nolint unusedArguments]
lemma mollConv_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {u : ℝ → V} (hu : IntegrableOn u (Icc a b) volume) :
    Continuous (mollConv a b ε u) := by
  have hc := MeasureTheory.continuous_of_dominated
    (F := fun t s ↦ mollEps ε (t - s) • u s) (μ := volume.restrict (Icc a b))
    (bound := fun s ↦ (ε⁻¹ * (15 / 16)) * ‖u s‖)
    (fun t ↦ (((mollEps_continuous hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hu.aestronglyMeasurable))
    (fun t ↦ Eventually.of_forall fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mollEps_bound hε _) (norm_nonneg _))
    (hu.norm.const_mul _)
    (Eventually.of_forall fun s ↦
      ((mollEps_continuous hε).comp (continuous_id.sub continuous_const)).smul continuous_const)
  exact hc.congr fun t ↦ by
    unfold mollConv
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

@[nolint unusedArguments]
lemma mollConvDeriv_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {u : ℝ → V} (hu : IntegrableOn u (Icc a b) volume) :
    Continuous (mollConvDeriv a b ε u) := by
  have hc := MeasureTheory.continuous_of_dominated
    (F := fun t s ↦ mollEpsDeriv ε (t - s) • u s) (μ := volume.restrict (Icc a b))
    (bound := fun s ↦ ((ε ^ 2)⁻¹ * (15 / 4)) * ‖u s‖)
    (fun t ↦ (((mollEpsDeriv_continuous hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hu.aestronglyMeasurable))
    (fun t ↦ Eventually.of_forall fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mollEpsDeriv_bound hε _) (norm_nonneg _))
    (hu.norm.const_mul _)
    (Eventually.of_forall fun s ↦
      ((mollEpsDeriv_continuous hε).comp
        (continuous_id.sub continuous_const)).smul continuous_const)
  exact hc.congr fun t ↦ by
    unfold mollConvDeriv
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma mollConv_sub_eq_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {u : ℝ → V}
    (hu : IntegrableOn u (Icc a b) volume) {s t : ℝ} (hst : s ≤ t) :
    mollConv a b ε u t - mollConv a b ε u s = ∫ r in s..t, mollConvDeriv a b ε u r := by
  let μab : Measure ℝ := volume.restrict (Icc a b)
  let μst : Measure ℝ := volume.restrict (Icc s t)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ mollEpsDeriv ε (p.1 - p.2) • u p.2) (μst.prod μab) :=
    ((integrable_const ((ε ^ 2)⁻¹ * (15 / 4) : ℝ) (μ := μst)).mul_prod hu.norm).mono'
      (((mollEpsDeriv_continuous hε).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
        hu.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mollEpsDeriv_bound hε _) (norm_nonneg _))
  have hi_t := intervalIntegrable_of_integrableOn_Icc (mollConv_integrable hε hu t)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have hi_s := intervalIntegrable_of_integrableOn_Icc (mollConv_integrable hε hu s)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  calc mollConv a b ε u t - mollConv a b ε u s
      = ∫ x in a..b, (mollEps ε (t - x) - mollEps ε (s - x)) • u x := by
          unfold mollConv; rw [← intervalIntegral.integral_sub hi_t hi_s]
          exact intervalIntegral.integral_congr fun _ _ ↦ (sub_smul _ _ _).symm
    _ = ∫ x, (∫ r, mollEpsDeriv ε (r - x) • u x ∂μst) ∂μab := by
          rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [integral_smul_const, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hst]
          have hftc : ∫ r in s..t, mollEpsDeriv ε (r - x) =
              mollEps ε (t - x) - mollEps ε (s - x) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun r ↦ mollEps ε (r - x))
              (f' := fun r ↦ mollEpsDeriv ε (r - x))
              (fun r _ ↦ (HasDerivAt.comp (h₂ := mollEps ε) (h := fun r ↦ r - x) r
                (mollEps_hasDerivAt hε (r - x))
                ((hasDerivAt_id' r).sub (hasDerivAt_const r x))).congr_deriv (by
                  rw [sub_zero, mul_one]))
              (Continuous.intervalIntegrable
                ((mollEpsDeriv_continuous hε).comp
                  (continuous_id.sub (continuous_const (y := x)))) s t)
          rw [hftc]
    _ = ∫ r, (∫ x, mollEpsDeriv ε (r - x) • u x ∂μab) ∂μst := (integral_integral_swap hprod).symm
    _ = ∫ r in s..t, mollConvDeriv a b ε u r := by
          rw [intervalIntegral.integral_of_le hst, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
          unfold mollConvDeriv
          rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma mollConv_L2_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b c d ε : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hε : 0 < ε)
    (hl : a + ε ≤ c) (hr : d + ε ≤ b) {u : ℝ → V}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc a b) volume) :
    IntegrableOn (fun t ↦ ‖mollConv a b ε u t‖ ^ 2) (Icc c d) volume ∧
      ∫ t in c..d, ‖mollConv a b ε u t‖ ^ 2 ≤ ∫ s in a..b, ‖u s‖ ^ 2 := by
  let μab : Measure ℝ := volume.restrict (Icc a b)
  let μcd : Measure ℝ := volume.restrict (Icc c d)
  have hu1 := l1_of_l2 hu_m hu2
  have hpt : ∀ t ∈ Icc c d, ‖mollConv a b ε u t‖ ^ 2 ≤
      ∫ s in a..b, mollEps ε (t - s) * ‖u s‖ ^ 2 := fun t ht ↦ by
    have hsum1 := mollEps_integral_window (t := t) (a := a) (b := b) hε
      (by linarith [hl, ht.1]) (by linarith [ht.2, hr])
    have hη_nn : ∀ s : ℝ, 0 ≤ mollEps ε (t - s) := fun s ↦ mollEps_nonneg hε _
    have hi_η : Integrable (fun s ↦ mollEps ε (t - s)) μab :=
      ((mollEps_continuous hε).comp
        (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc
    have hi_ηu : Integrable (fun s ↦ mollEps ε (t - s) * ‖u s‖) μab :=
      (hu1.norm.const_mul (ε⁻¹ * (15 / 16))).mono'
        (((mollEps_continuous hε).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hu1.norm.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by
          rw [norm_mul, Real.norm_eq_abs, norm_norm]
          exact mul_le_mul_of_nonneg_right (mollEps_bound hε _) (norm_nonneg _))
    have hi_ηu2 : Integrable (fun s ↦ mollEps ε (t - s) * ‖u s‖ ^ 2) μab :=
      (hu2.const_mul (ε⁻¹ * (15 / 16))).mono'
        (((mollEps_continuous hε).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hu2.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u s‖)]
          exact mul_le_mul_of_nonneg_right (mollEps_bound hε _) (sq_nonneg _))
    have hnorm_le : ‖mollConv a b ε u t‖ ≤ ∫ s, mollEps ε (t - s) * ‖u s‖ ∂μab := by
      unfold mollConv
      calc ‖∫ s in a..b, mollEps ε (t - s) • u s‖
          ≤ ∫ s in a..b, ‖mollEps ε (t - s) • u s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ = ∫ s, mollEps ε (t - s) * ‖u s‖ ∂μab := by
            rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
            exact integral_congr_ae (Eventually.of_forall fun s ↦ by
              dsimp only
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_nn s)])
    have hjensen : ∀ α : ℝ,
        2 * α * (∫ s, mollEps ε (t - s) * ‖u s‖ ∂μab) - α ^ 2 ≤
          ∫ s, mollEps ε (t - s) * ‖u s‖ ^ 2 ∂μab := fun α ↦ by
      have hle : ∫ s, (2 * α * (mollEps ε (t - s) * ‖u s‖) - α ^ 2 * mollEps ε (t - s)) ∂μab ≤
          ∫ s, mollEps ε (t - s) * ‖u s‖ ^ 2 ∂μab :=
        integral_mono ((hi_ηu.const_mul (2 * α)).sub (hi_η.const_mul (α ^ 2))) hi_ηu2
          fun s ↦ by
            have : 0 ≤ mollEps ε (t - s) * (‖u s‖ - α) ^ 2 := mul_nonneg (hη_nn s) (sq_nonneg _)
            dsimp only [Pi.sub_apply]; linarith
      have hsum1' : ∫ s, mollEps ε (t - s) ∂μab = 1 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
        exact hsum1
      rw [integral_sub (hi_ηu.const_mul _) (hi_η.const_mul _), integral_const_mul,
        integral_const_mul, hsum1', mul_one] at hle
      exact hle
    have hsq := hjensen (∫ s, mollEps ε (t - s) * ‖u s‖ ∂μab)
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (by linarith)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ mollEps ε (p.1 - p.2) * ‖u p.2‖ ^ 2) (μcd.prod μab) :=
    ((integrable_const (ε⁻¹ * (15 / 16) : ℝ) (μ := μcd)).mul_prod hu2).mono'
      (((mollEps_continuous hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hu2.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖u p.2‖)]
        exact mul_le_mul_of_nonneg_right (mollEps_bound hε _) (sq_nonneg _))
  have hint_lhs : IntegrableOn (fun t ↦ ‖mollConv a b ε u t‖ ^ 2) (Icc c d) volume :=
    ((mollConv_continuous hab hε hu1).norm.pow 2).continuousOn.integrableOn_Icc
  refine ⟨hint_lhs, ?_⟩
  rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  calc ∫ t, ‖mollConv a b ε u t‖ ^ 2 ∂μcd
      ≤ ∫ t, (∫ s, mollEps ε (t - s) * ‖u s‖ ^ 2 ∂μab) ∂μcd :=
        integral_mono_ae hint_lhs hprod.integral_prod_left (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have := hpt t ht
          rwa [intervalIntegral.integral_of_le hab,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc] at this)
    _ = ∫ s, (∫ t, mollEps ε (t - s) * ‖u s‖ ^ 2 ∂μcd) ∂μab := integral_integral_swap hprod
    _ ≤ ∫ s, ‖u s‖ ^ 2 ∂μab := by
        refine integral_mono_ae hprod.integral_prod_right hu2 (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [integral_mul_const]
        have hle1 : ∫ t, mollEps ε (t - s) ∂μcd ≤ 1 := by
          have hc := mollEps_continuous hε
          calc ∫ t, mollEps ε (t - s) ∂μcd
              = ∫ t in c..d, mollEps ε (t - s) := by
                  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                    ← intervalIntegral.integral_of_le hcd]
            _ = ∫ r in (c - s)..(d - s), mollEps ε r :=
                  intervalIntegral.integral_comp_sub_right (f := mollEps ε) (a := c) (b := d) s
            _ ≤ ∫ r in (min (c - s) (-ε))..(max (d - s) ε), mollEps ε r :=
                  intervalIntegral.integral_mono_interval
                    (min_le_left (c - s) (-ε)) (sub_le_sub_right hcd s) (le_max_left (d - s) ε)
                    (Eventually.of_forall fun r ↦ mollEps_nonneg hε r)
                    (hc.intervalIntegrable _ _)
            _ = ∫ r in (-ε)..ε, mollEps ε r := by
                  have h1 := min_le_right (c - s) (-ε)
                  have h2 := le_max_right (d - s) ε
                  rw [← intervalIntegral.integral_add_adjacent_intervals
                        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
                      ← intervalIntegral.integral_add_adjacent_intervals
                        (hc.intervalIntegrable (-ε) ε) (hc.intervalIntegrable _ _)]
                  have hz1 : ∫ r in (min (c - s) (-ε))..(-ε), mollEps ε r = 0 := by
                    rw [show ∫ r in (min (c - s) (-ε))..(-ε), mollEps ε r =
                        ∫ _r in (min (c - s) (-ε))..(-ε), (0 : ℝ) from
                      intervalIntegral.integral_congr fun r hr ↦ by
                        rw [uIcc_of_le h1] at hr
                        exact mollEps_eq_zero hε
                          (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.2])]
                    exact intervalIntegral.integral_zero
                  have hz2 : ∫ r in ε..(max (d - s) ε), mollEps ε r = 0 := by
                    rw [show ∫ r in ε..(max (d - s) ε), mollEps ε r =
                        ∫ _r in ε..(max (d - s) ε), (0 : ℝ) from
                      intervalIntegral.integral_congr fun r hr ↦ by
                        rw [uIcc_of_le h2] at hr
                        exact mollEps_eq_zero hε
                          (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.1])]
                    exact intervalIntegral.integral_zero
                  rw [hz1, hz2, zero_add, add_zero]
            _ = 1 := mollEps_integral_eq_one hε
        calc (∫ t, mollEps ε (t - s) ∂μcd) * ‖u s‖ ^ 2
            ≤ 1 * ‖u s‖ ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
          _ = ‖u s‖ ^ 2 := one_mul _

/-- **`L²` convergence of time mollification** on any strict interior `[c, d] ⊂ (a, b)`. -/
theorem mollConv_tendsto_L2 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hac : a < c) (hdb : d < b)
    {u : ℝ → V} (hu_m : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc a b) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ t in c..d, ‖mollConv a b ε u t - u t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hu_mem : MemLp u 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq_norm hu_m).mpr hu2
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  set ρ : ℝ := Real.sqrt η / 4
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨v, _, hv_approx, hv_cont, hv_mem⟩ :=
    hu_mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (by simpa using hρ_pos : ENNReal.ofReal ρ ≠ 0)
  have hdiff_lp : MemLp (fun s ↦ v s - u s) 2 (volume.restrict (Icc a b)) := hv_mem.sub hu_mem
  have hdiff_2 : IntegrableOn (fun s ↦ ‖v s - u s‖ ^ 2) (Icc a b) volume :=
    (memLp_two_iff_integrable_sq_norm (hv_cont.aestronglyMeasurable.sub hu_m)).mp hdiff_lp
  have hv_l2 : ∫ s in a..b, ‖v s - u s‖ ^ 2 ≤ ρ ^ 2 := by
    have hsq : (∫⁻ s, ‖(u - v) s‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Icc a b))) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal ρ := by
      have heq := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
        (f := u - v) (μ := volume.restrict (Icc a b))
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (hu_m.sub hv_cont.aestronglyMeasurable)
      rw [heq] at hv_approx
      simpa using hv_approx
    have hlin : ∫⁻ s, ‖(u - v) s‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Icc a b)) ≤
        ENNReal.ofReal (ρ ^ 2) := by
      have h1 := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at h1
      exact h1.trans_eq (by rw [ENNReal.rpow_two, ENNReal.ofReal_pow hρ_pos.le 2])
    have hto : ENNReal.ofReal (∫ s in Icc a b, ‖v s - u s‖ ^ 2) =
        ∫⁻ s in Icc a b, ‖(u - v) s‖ₑ ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun s ↦ by
        rw [Pi.sub_apply, norm_sub_rev, ENNReal.ofReal_pow (norm_nonneg _),
          ← ofReal_norm, ← ENNReal.rpow_natCast]; norm_num
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ρ)).mp (hto.le.trans hlin)
  have hv_uc : UniformContinuousOn v (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hv_cont.continuousOn
  set L : ℝ := max (d - c) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp hv_uc (ρ / Real.sqrt L) (by positivity)
  refine ⟨min δ₀ (min (c - a) (b - d)),
    lt_min hδ₀_pos (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)), fun ε hε_pos hε_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hε : 0 < ε := hε_pos
  have hε_lt' : ε < min δ₀ (min (c - a) (b - d)) := by
    simpa [Real.dist_eq, abs_of_pos hε] using hε_lt
  have hε_d : ε < δ₀ := hε_lt'.trans_le (min_le_left _ _)
  have hl : a + ε ≤ c := by
    have : ε < c - a := (hε_lt'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    linarith
  have hr : d + ε ≤ b := by
    have : ε < b - d := (hε_lt'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    linarith
  have hv_int : IntegrableOn v (Icc a b) volume := hv_cont.continuousOn.integrableOn_Icc
  have hu_int := l1_of_l2 hu_m hu2
  have hterm1 : ∫ t in c..d, ‖mollConv a b ε (u - v) t‖ ^ 2 ≤ ρ ^ 2 :=
    (mollConv_L2_le hab hcd hε hl hr (hu_m.sub hv_cont.aestronglyMeasurable)
      (by simpa [Pi.sub_apply, norm_sub_rev] using hdiff_2)).2.trans
      (by simpa [Pi.sub_apply, norm_sub_rev] using hv_l2)
  have hterm2_pt : ∀ t ∈ Icc c d, ‖mollConv a b ε v t - v t‖ ≤ ρ / Real.sqrt L := fun t ht ↦ by
    have hwin := mollEps_integral_window (t := t) (a := a) (b := b) hε
      (by linarith [hl, ht.1]) (by linarith [ht.2, hr])
    have hrew : mollConv a b ε v t - v t = ∫ s in a..b, mollEps ε (t - s) • (v s - v t) := by
      unfold mollConv
      have hi1 := intervalIntegrable_of_integrableOn_Icc (mollConv_integrable hε hv_int t)
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      have hi2 : IntervalIntegrable (fun s ↦ mollEps ε (t - s) • v t) volume a b :=
        (((mollEps_continuous hε).comp (continuous_const.sub continuous_id)).smul
          continuous_const).intervalIntegrable a b
      have hvt : v t = ∫ s in a..b, mollEps ε (t - s) • v t := by
        rw [intervalIntegral.integral_smul_const, hwin, one_smul]
      calc (∫ s in a..b, mollEps ε (t - s) • v s) - v t
          = (∫ s in a..b, mollEps ε (t - s) • v s) - ∫ s in a..b, mollEps ε (t - s) • v t := by
              rw [← hvt]
        _ = ∫ s in a..b, (mollEps ε (t - s) • v s - mollEps ε (t - s) • v t) :=
              (intervalIntegral.integral_sub hi1 hi2).symm
        _ = ∫ s in a..b, mollEps ε (t - s) • (v s - v t) :=
              intervalIntegral.integral_congr fun _ _ ↦ (smul_sub _ _ _).symm
    rw [hrew]
    calc ‖∫ s in a..b, mollEps ε (t - s) • (v s - v t)‖
        ≤ ∫ s in a..b, ‖mollEps ε (t - s) • (v s - v t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, mollEps ε (t - s) * (ρ / Real.sqrt L) :=
          intervalIntegral.integral_mono_on hab
            (intervalIntegrable_of_integrableOn_Icc
              ((mollConv_integrable hε (hv_int.sub (integrableOn_const (hs := by simp))) t).norm)
              ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
            ((((mollEps_continuous hε).comp
              (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable a b)
            fun s hs ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mollEps_nonneg hε _)]
              by_cases hdist : |t - s| < ε
              · refine mul_le_mul_of_nonneg_left ?_ (mollEps_nonneg hε _)
                have huc := hδ₀ s hs t ⟨by linarith [hl, ht.1], by linarith [hr, ht.2]⟩
                  (by rw [Real.dist_eq, abs_sub_comm]; exact hdist.trans hε_d)
                simpa [dist_eq_norm] using huc.le
              · rw [mollEps_eq_zero hε (le_of_not_gt hdist), zero_mul, zero_mul]
      _ = ρ / Real.sqrt L := by rw [intervalIntegral.integral_mul_const, hwin, one_mul]
  have hcm_v : Continuous (mollConv a b ε v) := mollConv_continuous hab hε hv_int
  have hcm_u : Continuous (mollConv a b ε u) := mollConv_continuous hab hε hu_int
  have hterm2 : ∫ t in c..d, ‖mollConv a b ε v t - v t‖ ^ 2 ≤ ρ ^ 2 := by
    calc ∫ t in c..d, ‖mollConv a b ε v t - v t‖ ^ 2
        ≤ ∫ _t in c..d, (ρ / Real.sqrt L) ^ 2 :=
          intervalIntegral.integral_mono_on hcd
            (((hcm_v.sub hv_cont).norm.pow 2).intervalIntegrable c d)
            intervalIntegrable_const fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hterm2_pt t ht) 2
      _ = (d - c) * (ρ ^ 2 / L) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, div_pow, Real.sq_sqrt hL_pos.le]
      _ ≤ L * (ρ ^ 2 / L) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = ρ ^ 2 := mul_div_cancel₀ _ hL_pos.ne'
  have hi_tot : IntervalIntegrable (fun t ↦ ‖mollConv a b ε u t - u t‖ ^ 2) volume c d :=
    intervalIntegrable_of_integrableOn_Icc
      ((((hcm_u.norm.pow 2).continuousOn.integrableOn_Icc.add
        (hu2.mono_set (Icc_subset_Icc hac.le hdb.le))).const_mul 2).mono'
        ((hcm_u.aestronglyMeasurable.sub
          (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
        (Eventually.of_forall fun t ↦ by
          change |‖mollConv a b ε u t - u t‖ ^ 2| ≤ 2 * (‖mollConv a b ε u t‖ ^ 2 + ‖u t‖ ^ 2)
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (mollConv a b ε u t) (u t)) 2,
            sq_nonneg (‖mollConv a b ε u t‖ - ‖u t‖)]))
      ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
  have hi_1 := intervalIntegrable_of_integrableOn_Icc
    (mollConv_L2_le hab hcd hε hl hr (hu_m.sub hv_cont.aestronglyMeasurable)
      (by simpa [Pi.sub_apply, norm_sub_rev] using hdiff_2)).1
    ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
  have hi_2 : IntervalIntegrable (fun t ↦ ‖mollConv a b ε v t - v t‖ ^ 2) volume c d :=
    (((hcm_v.sub hv_cont).norm.pow 2).intervalIntegrable c d)
  have hi_3 := intervalIntegrable_of_integrableOn_Icc hdiff_2
    ⟨hac.le, by linarith⟩ ⟨by linarith, hdb.le⟩
  have hterm3 : ∫ t in c..d, ‖v t - u t‖ ^ 2 ≤ ρ ^ 2 :=
    (intervalIntegral.integral_mono_interval hac.le hcd hdb.le
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (intervalIntegrable_of_integrableOn_Icc hdiff_2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)).trans hv_l2
  have hbound : ∫ t in c..d, ‖mollConv a b ε u t - u t‖ ^ 2 ≤ 9 * ρ ^ 2 := by
    have hle := intervalIntegral.integral_mono_on hcd hi_tot
      (((hi_1.add hi_2).add hi_3).const_mul 3) fun t _ ↦ by
        have hlin : mollConv a b ε u t - mollConv a b ε v t = mollConv a b ε (u - v) t := by
          unfold mollConv
          rw [← intervalIntegral.integral_sub
            (intervalIntegrable_of_integrableOn_Icc (mollConv_integrable hε hu_int t)
              ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
            (intervalIntegrable_of_integrableOn_Icc (mollConv_integrable hε hv_int t)
              ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)]
          exact intervalIntegral.integral_congr fun _ _ ↦ (smul_sub _ _ _).symm
        have hdecomp : mollConv a b ε u t - u t =
            mollConv a b ε (u - v) t + (mollConv a b ε v t - v t) + (v t - u t) := by
          rw [← hlin]; abel
        rw [hdecomp]
        have htri : ‖mollConv a b ε (u - v) t + (mollConv a b ε v t - v t) + (v t - u t)‖ ≤
            ‖mollConv a b ε (u - v) t‖ + ‖mollConv a b ε v t - v t‖ + ‖v t - u t‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          sq_nonneg (‖mollConv a b ε (u - v) t‖ - ‖mollConv a b ε v t - v t‖),
          sq_nonneg (‖mollConv a b ε (u - v) t‖ - ‖v t - u t‖),
          sq_nonneg (‖mollConv a b ε v t - v t‖ - ‖v t - u t‖)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi_1.add hi_2) hi_3,
      intervalIntegral.integral_add hi_1 hi_2] at hle
    linarith
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _)]
  have h9 : 9 * ρ ^ 2 = (9 / 16) * η := by dsimp [ρ]; rw [div_pow, Real.sq_sqrt hη.le]; ring
  linarith

end Mollifier

/-! ### Section 2: Lions–Magenes `W(0, T) ↪ C([0, T], H)` embedding & exact energy equality -/

section LionsMagenesEmbedding

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak time derivative on `(a, b)` against `C¹` test functions vanishing at both endpoints. -/
def HasWeakTimeDeriv (E : EvolutionTriple V H) (a b : ℝ) (u g : ℝ → V) : Prop :=
  ∀ (v : V) (φ : ℝ → ℝ),
    ContinuousOn φ (Icc a b) →
    (∀ s ∈ Icc a b, HasDerivAt φ (deriv φ s) s) →
    ContinuousOn (deriv φ) (Icc a b) →
    φ a = 0 → φ b = 0 →
    -(∫ s in a..b, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) = ∫ s in a..b, ⟪g s, v⟫_ℝ * φ s

/-- Weak time derivative with initial condition `u₀ : H` on `[0, T]`. -/
def HasWeakTimeDerivInit (E : EvolutionTriple V H) (T : ℝ) (u₀ : H) (u g : ℝ → V) : Prop :=
  ∀ (v : V) (φ : ℝ → ℝ),
    ContinuousOn φ (Icc 0 T) →
    (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
    ContinuousOn (deriv φ) (Icc 0 T) →
    φ T = 0 →
    -(∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) =
      φ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪g s, v⟫_ℝ * φ s

/-- **Interior Lions–Magenes Embedding, Exact Energy Identity & Weak Scalar FTC** on any strict
interior `[c, d] ⊂ (a, b)` (zero `HasDerivAt ‖u‖²`, zero `ContinuousOn` hypothesis!). -/
theorem lions_magenes_interior_energy (E : EvolutionTriple V H)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hac : a < c) (hdb : d < b)
    {u g : ℝ → V}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc a b) volume)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hg2 : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc a b) volume)
    (hw : HasWeakTimeDeriv E a b u g) :
    ∃ u_tilde : ℝ → H,
      ContinuousOn u_tilde (Icc c d) ∧
      (∀ᵐ t ∂(volume.restrict (Icc c d)), u_tilde t = E.ι (u t)) ∧
      (∀ s ∈ Icc c d, ∀ t ∈ Icc c d,
        ‖u_tilde t‖ ^ 2 - ‖u_tilde s‖ ^ 2 = 2 * ∫ r in s..t, ⟪g r, u r⟫_ℝ) ∧
      (∀ s ∈ Icc c d, ∀ t ∈ Icc c d, ∀ v : V,
        ⟪u_tilde t, E.ι v⟫_ℝ - ⟪u_tilde s, E.ι v⟫_ℝ = ∫ r in s..t, ⟪g r, v⟫_ℝ) := by
  let μab : Measure ℝ := volume.restrict (Icc a b)
  let μcd : Measure ℝ := volume.restrict (Icc c d)
  have hu1 := l1_of_l2 hu_m hu2
  have hg1 := l1_of_l2 hg_m hg2
  have hgu_int := (l2_inner_integrable hg_m hg2 hu_m hu2).mono_set (Icc_subset_Icc hac.le hdb.le)
  have hmin : 0 < min (c - a) (b - d) := lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)
  let ε : ℕ → ℝ := fun n ↦ min (c - a) (b - d) / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos hmin (by positivity)
  have hε_l : ∀ n, a + ε n ≤ c := fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [(div_le_self hmin.le h1).trans (min_le_left (c - a) (b - d))]
  have hε_r : ∀ n, d + ε n ≤ b := fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [(div_le_self hmin.le h1).trans (min_le_right (c - a) (b - d))]
  have hε_tend : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hε_pos)
  have hu_L2_tend := (mollConv_tendsto_L2 hab.le hcd.le hac hdb hu_m hu2).comp hε_tend
  have hg_L2_tend := (mollConv_tendsto_L2 hab.le hcd.le hac hdb hg_m hg2).comp hε_tend
  have hF_cont : ∀ n, Continuous (mollConv a b (ε n) u) := fun n ↦
    mollConv_continuous hab.le (hε_pos n) hu1
  have hG_cont : ∀ n, Continuous (mollConv a b (ε n) g) := fun n ↦
    mollConv_continuous hab.le (hε_pos n) hg1
  have hrel_k : ∀ (k : ℕ) (r : ℝ), r ∈ Icc c d → ∀ v : V,
      ⟪E.ι (mollConvDeriv a b (ε k) u r), E.ι v⟫_ℝ = ⟪mollConv a b (ε k) g r, v⟫_ℝ :=
    fun k r hr' v ↦ by
      let φ : ℝ → ℝ := fun x ↦ mollEps (ε k) (r - x)
      have hφ_d : ∀ x : ℝ, HasDerivAt φ (-mollEpsDeriv (ε k) (r - x)) x := fun x ↦
        ((mollEps_hasDerivAt (hε_pos k) (r - x)).comp x
          ((hasDerivAt_const x r).sub (hasDerivAt_id' x))).congr_deriv (by ring)
      have hφ'_eq : ∀ x : ℝ, deriv φ x = -mollEpsDeriv (ε k) (r - x) := fun x ↦ (hφ_d x).deriv
      have hweak := hw v φ
        ((mollEps_continuous (hε_pos k)).comp (continuous_const.sub continuous_id)).continuousOn
        (fun x _ ↦ by rw [hφ'_eq x]; exact hφ_d x)
        ((((mollEpsDeriv_continuous (hε_pos k)).comp
          (continuous_const.sub continuous_id)).neg).congr fun x ↦ (hφ'_eq x).symm).continuousOn
        (mollEps_eq_zero (hε_pos k)
          (by rw [abs_of_nonneg (by linarith [hε_l k, hr'.1])]; linarith [hε_l k, hr'.1]))
        (mollEps_eq_zero (hε_pos k)
          (by rw [abs_of_nonpos (by linarith [hε_r k, hr'.2])]; linarith [hε_r k, hr'.2]))
      have hi_u := intervalIntegrable_of_integrableOn_Icc
        (mollConvDeriv_integrable (hε_pos k) hu1 r) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
      have hi_g := intervalIntegrable_of_integrableOn_Icc (mollConv_integrable (hε_pos k) hg1 r)
        ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
      have hL : ⟪E.ι (mollConvDeriv a b (ε k) u r), E.ι v⟫_ℝ =
          -(∫ x in a..b, ⟪E.ι (u x), E.ι v⟫_ℝ * deriv φ x) := by
        unfold mollConvDeriv
        have hi_ιu : IntervalIntegrable (fun x ↦ E.ι (mollEpsDeriv (ε k) (r - x) • u x))
            volume a b :=
          intervalIntegrable_of_integrableOn_Icc
            (E.ι.integrable_comp (mollConvDeriv_integrable (hε_pos k) hu1 r))
            ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
        rw [← E.ι.intervalIntegral_comp_comm hi_u, real_inner_comm]
        have hcomm := (innerSL ℝ (E.ι v)).intervalIntegral_comp_comm hi_ιu
        change ⟪E.ι v, ∫ x in a..b, E.ι (mollEpsDeriv (ε k) (r - x) • u x)⟫_ℝ = _
        change (innerSL ℝ (E.ι v)) (∫ x in a..b, E.ι (mollEpsDeriv (ε k) (r - x) • u x)) = _
        rw [← hcomm, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          change ⟪E.ι v, E.ι (mollEpsDeriv (ε k) (r - x) • u x)⟫_ℝ = _
          rw [map_smul, inner_smul_right, real_inner_comm (E.ι v), hφ'_eq x]; ring
      have hR : ⟪mollConv a b (ε k) g r, v⟫_ℝ = ∫ x in a..b, ⟪g x, v⟫_ℝ * φ x := by
        unfold mollConv
        rw [real_inner_comm]
        have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hi_g
        change (innerSL ℝ v) (∫ s in a..b, mollEps (ε k) (r - s) • g s) = _
        rw [← hcomm]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          change ⟪v, mollEps (ε k) (r - x) • g x⟫_ℝ = _
          rw [inner_smul_right, real_inner_comm v]; dsimp [φ]; ring
      rw [hL, hR, hweak]
  let F : ℕ → C(Icc c d, H) := fun n ↦
    ⟨fun t ↦ E.ι (mollConv a b (ε n) u t.1),
      E.ι.continuous.comp ((hF_cont n).comp continuous_subtype_val)⟩
  have hdiff_bd : ∀ n m : ℕ,
      ‖F n - F m‖ ^ 2 ≤
        ((d - c)⁻¹ * ‖E.ι‖ ^ 2 + 1) *
          (∫ s in c..d, ‖mollConv a b (ε n) u s - mollConv a b (ε m) u s‖ ^ 2) +
        (∫ s in c..d, ‖mollConv a b (ε n) g s - mollConv a b (ε m) g s‖ ^ 2) := fun n m ↦ by
    have hL_pos : 0 < d - c := sub_pos.mpr hcd
    set du : ℝ → V := fun s ↦ mollConv a b (ε n) u s - mollConv a b (ε m) u s
    set dg : ℝ → V := fun s ↦ mollConv a b (ε n) g s - mollConv a b (ε m) g s
    set du' : ℝ → V := fun r ↦ mollConvDeriv a b (ε n) u r - mollConvDeriv a b (ε m) u r
    have hdu_c : Continuous du := (hF_cont n).sub (hF_cont m)
    have hdg_c : Continuous dg := (hG_cont n).sub (hG_cont m)
    have hdu'_c : Continuous du' :=
      (mollConvDeriv_continuous hab.le (hε_pos n) hu1).sub
        (mollConvDeriv_continuous hab.le (hε_pos m) hu1)
    have hrel : ∀ r ∈ Icc c d, ∀ v : V, ⟪E.ι (du' r), E.ι v⟫_ℝ = ⟪dg r, v⟫_ℝ := fun r hr' v ↦ by
      rw [map_sub, inner_sub_left, hrel_k n r hr' v, hrel_k m r hr' v, ← inner_sub_left]
    have hcurve : ∀ p q : ℝ, p ≤ q → E.ι (du q) - E.ι (du p) = ∫ r in p..q, E.ι (du' r) :=
      fun p q hpq ↦ by
        rw [E.ι.intervalIntegral_comp_comm (hdu'_c.intervalIntegrable p q),
          show ∫ r in p..q, du' r = du q - du p by
            dsimp [du', du]
            rw [intervalIntegral.integral_sub
              ((mollConvDeriv_continuous hab.le (hε_pos n) hu1).intervalIntegrable p q)
              ((mollConvDeriv_continuous hab.le (hε_pos m) hu1).intervalIntegrable p q),
              ← mollConv_sub_eq_integral hab.le (hε_pos n) hu1 hpq,
              ← mollConv_sub_eq_integral hab.le (hε_pos m) hu1 hpq]; abel,
          map_sub]
        simp only [du, map_sub]
    have hdiff_en_le : ∀ (p q : ℝ), p ∈ Icc c d → q ∈ Icc c d → p ≤ q →
        ‖E.ι (du q)‖ ^ 2 - ‖E.ι (du p)‖ ^ 2 = 2 * ∫ r in p..q, ⟪dg r, du r⟫_ℝ :=
      fun p q hp hq hpq ↦ by
        have hbn := bochner_norm_sq_sub (c₀ := E.ι (du p))
          (h := fun r ↦ E.ι (du' (p + r))) (T := q - p)
          (E.ι.continuous.comp (hdu'_c.comp
            (continuous_const.add continuous_id))).continuousOn.integrableOn_Icc
          (q - p) ⟨sub_nonneg.mpr hpq, le_rfl⟩
        dsimp only at hbn
        have hc_eq : ∀ r : ℝ, 0 ≤ r →
            E.ι (du p) + ∫ x in (0 : ℝ)..r, E.ι (du' (p + x)) = E.ι (du (p + r)) := fun r hr0 ↦ by
          have hcv := intervalIntegral.integral_comp_add_left
            (f := fun y ↦ E.ι (du' y)) (a := 0) (b := r) p
          rw [add_zero] at hcv; rw [hcv, ← hcurve p (p + r) (by linarith)]; abel
        rw [hc_eq (q - p) (sub_nonneg.mpr hpq), add_sub_cancel] at hbn
        have hR : ∫ r in (0 : ℝ)..(q - p),
              ⟪E.ι (du' (p + r)), E.ι (du p) + ∫ x in (0 : ℝ)..r, E.ι (du' (p + x))⟫_ℝ =
            ∫ r in p..q, ⟪dg r, du r⟫_ℝ := by
          have h1 : ∫ r in (0 : ℝ)..(q - p),
                ⟪E.ι (du' (p + r)), E.ι (du p) + ∫ x in (0 : ℝ)..r, E.ι (du' (p + x))⟫_ℝ =
              ∫ r in (0 : ℝ)..(q - p), ⟪dg (p + r), du (p + r)⟫_ℝ :=
            intervalIntegral.integral_congr fun r hr' ↦ by
              rw [uIcc_of_le (sub_nonneg.mpr hpq)] at hr'
              rw [hc_eq r hr'.1,
                hrel (p + r) ⟨by linarith [hp.1, hr'.1], by linarith [hq.2, hr'.2]⟩]
          have hcv := intervalIntegral.integral_comp_add_left
            (f := fun y ↦ ⟪dg y, du y⟫_ℝ) (a := 0) (b := q - p) p
          rw [add_zero, add_sub_cancel] at hcv
          exact h1.trans hcv
        rwa [hR] at hbn
    have hpt_bd : ∀ t : Icc c d, ‖(F n - F m) t‖ ^ 2 ≤
        ((d - c)⁻¹ * ‖E.ι‖ ^ 2 + 1) * (∫ s in c..d, ‖du s‖ ^ 2) + (∫ s in c..d, ‖dg s‖ ^ 2) :=
      fun t ↦ by
        have hsub_le : ∀ s ∈ Icc c d, ‖E.ι (du t.1)‖ ^ 2 ≤
            ‖E.ι‖ ^ 2 * ‖du s‖ ^ 2 + (∫ r in c..d, ‖dg r‖ ^ 2) + (∫ r in c..d, ‖du r‖ ^ 2) :=
          fun s hs ↦ by
            have hιs : ‖E.ι (du s)‖ ^ 2 ≤ ‖E.ι‖ ^ 2 * ‖du s‖ ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) (E.ι.le_opNorm (du s)) 2
              rwa [mul_pow] at this
            have hpt_c : ∀ r : ℝ, 2 * |⟪dg r, du r⟫_ℝ| ≤ ‖dg r‖ ^ 2 + ‖du r‖ ^ 2 := fun r ↦ by
              nlinarith [abs_real_inner_le_norm (dg r) (du r), sq_nonneg (‖dg r‖ - ‖du r‖)]
            have h1 : ‖E.ι (du t.1)‖ ^ 2 - ‖E.ι (du s)‖ ^ 2 ≤
                ∫ r in c..d, (‖dg r‖ ^ 2 + ‖du r‖ ^ 2) := by
              by_cases hst : s ≤ t.1
              · rw [hdiff_en_le s t.1 hs t.2 hst, ← intervalIntegral.integral_const_mul]
                exact (intervalIntegral.integral_mono_on hst
                  ((continuous_const.mul (hdg_c.inner hdu_c)).intervalIntegrable s t.1)
                  (((hdg_c.norm.pow 2).add (hdu_c.norm.pow 2)).intervalIntegrable s t.1)
                  fun r _ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le).trans
                    (hpt_c r)).trans (intervalIntegral.integral_mono_interval hs.1 hst t.2.2
                  (Eventually.of_forall fun r ↦ add_nonneg (sq_nonneg ‖dg r‖) (sq_nonneg ‖du r‖))
                  (((hdg_c.norm.pow 2).add (hdu_c.norm.pow 2)).intervalIntegrable c d))
              · have hts : t.1 ≤ s := le_of_not_ge hst
                have heq := hdiff_en_le t.1 s t.2 hs hts
                rw [show ‖E.ι (du t.1)‖ ^ 2 - ‖E.ι (du s)‖ ^ 2 =
                    ∫ r in t.1..s, 2 * (-⟪dg r, du r⟫_ℝ) by
                  rw [show ∫ r in t.1..s, 2 * (-⟪dg r, du r⟫_ℝ) =
                      -(2 * ∫ r in t.1..s, ⟪dg r, du r⟫_ℝ) by
                    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
                    exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
                  linarith]
                exact (intervalIntegral.integral_mono_on hts
                  ((continuous_const.mul (hdg_c.inner hdu_c).neg).intervalIntegrable t.1 s)
                  (((hdg_c.norm.pow 2).add (hdu_c.norm.pow 2)).intervalIntegrable t.1 s)
                  fun r _ ↦ (mul_le_mul_of_nonneg_left (neg_le_abs _) two_pos.le).trans
                    (hpt_c r)).trans (intervalIntegral.integral_mono_interval t.2.1 hts hs.2
                  (Eventually.of_forall fun r ↦ add_nonneg (sq_nonneg ‖dg r‖) (sq_nonneg ‖du r‖))
                  (((hdg_c.norm.pow 2).add (hdu_c.norm.pow 2)).intervalIntegrable c d))
            have hadd_i : ∫ r in c..d, (‖dg r‖ ^ 2 + ‖du r‖ ^ 2) =
                (∫ r in c..d, ‖dg r‖ ^ 2) + ∫ r in c..d, ‖du r‖ ^ 2 :=
              intervalIntegral.integral_add ((hdg_c.norm.pow 2).intervalIntegrable c d)
                ((hdu_c.norm.pow 2).intervalIntegrable c d)
            linarith
        have havg : (∫ _s in c..d, ‖E.ι (du t.1)‖ ^ 2) ≤
            ∫ s in c..d, (‖E.ι‖ ^ 2 * ‖du s‖ ^ 2 +
              ((∫ r in c..d, ‖dg r‖ ^ 2) + (∫ r in c..d, ‖du r‖ ^ 2))) :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((((hdu_c.norm.pow 2).const_mul (‖E.ι‖ ^ 2)).add
              continuous_const).intervalIntegrable c d)
            fun s hs ↦ by linarith [hsub_le s hs]
        have havg_add : ∫ s in c..d, (‖E.ι‖ ^ 2 * ‖du s‖ ^ 2 +
              ((∫ r in c..d, ‖dg r‖ ^ 2) + (∫ r in c..d, ‖du r‖ ^ 2))) =
            ‖E.ι‖ ^ 2 * (∫ s in c..d, ‖du s‖ ^ 2) +
              (d - c) * ((∫ r in c..d, ‖dg r‖ ^ 2) + ∫ r in c..d, ‖du r‖ ^ 2) := by
          have hi_du1 : IntervalIntegrable (fun s ↦ ‖E.ι‖ ^ 2 * ‖du s‖ ^ 2) volume c d :=
            ((hdu_c.norm.pow 2).const_mul (‖E.ι‖ ^ 2)).intervalIntegrable c d
          have hi_dc : IntervalIntegrable
              (fun _s : ℝ ↦ (∫ r in c..d, ‖dg r‖ ^ 2) + ∫ r in c..d, ‖du r‖ ^ 2) volume c d :=
            intervalIntegrable_const
          rw [intervalIntegral.integral_add hi_du1 hi_dc,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        rw [intervalIntegral.integral_const, smul_eq_mul, havg_add] at havg
        have hdiv := (le_inv_mul_iff₀ hL_pos).mpr havg
        rw [show (F n - F m) t = E.ι (du t.1) from (map_sub E.ι _ _).symm]
        have hsimp : (d - c)⁻¹ * (‖E.ι‖ ^ 2 * (∫ s in c..d, ‖du s‖ ^ 2) +
              (d - c) * ((∫ r in c..d, ‖dg r‖ ^ 2) + ∫ r in c..d, ‖du r‖ ^ 2)) =
            ((d - c)⁻¹ * ‖E.ι‖ ^ 2 + 1) * (∫ s in c..d, ‖du s‖ ^ 2) +
            (∫ s in c..d, ‖dg s‖ ^ 2) := by field_simp [hL_pos.ne']; ring
        linarith
    have hRHS_nn : 0 ≤ ((d - c)⁻¹ * ‖E.ι‖ ^ 2 + 1) * (∫ s in c..d, ‖du s‖ ^ 2) +
        (∫ s in c..d, ‖dg s‖ ^ 2) :=
      add_nonneg (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ sq_nonneg _))
        (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ sq_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) ((ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
      fun t ↦ le_of_sq_le_sq ((hpt_bd t).trans_eq (Real.sq_sqrt hRHS_nn).symm)
        (Real.sqrt_nonneg _)) 2).trans_eq (Real.sq_sqrt hRHS_nn)
  have hcauchy_L2 : ∀ (w : ℝ → V) (_hw_m : AEStronglyMeasurable w μab)
      (_hw2 : IntegrableOn (fun s ↦ ‖w s‖ ^ 2) (Icc a b) volume)
      (_hw_tend : Tendsto (fun n ↦ ∫ s in c..d, ‖mollConv a b (ε n) w s - w s‖ ^ 2) atTop (𝓝 0)),
      ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        ∫ s in c..d, ‖mollConv a b (ε n) w s - mollConv a b (ε m) w s‖ ^ 2 < η := by
    intro w hw_m hw2 hw_tend η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_tend (η / 4) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have h1 := hN n hn; have h2 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ sq_nonneg _)] at h1 h2
    have hw1 := l1_of_l2 hw_m hw2
    have hc_fn : ∀ k, Continuous (mollConv a b (ε k) w) := fun k ↦
      mollConv_continuous hab.le (hε_pos k) hw1
    have hi_k : ∀ k, IntervalIntegrable
        (fun s ↦ ‖mollConv a b (ε k) w s - w s‖ ^ 2) volume c d := fun k ↦
      intervalIntegrable_of_integrableOn_Icc
        ((((hc_fn k).norm.pow 2).continuousOn.integrableOn_Icc.add
          (hw2.mono_set (Icc_subset_Icc hac.le hdb.le))).const_mul 2 |>.mono'
          (((hc_fn k).aestronglyMeasurable.sub
            (hw_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
          (Eventually.of_forall fun s ↦ by
            change |‖mollConv a b (ε k) w s - w s‖ ^ 2| ≤
              2 * (‖mollConv a b (ε k) w s‖ ^ 2 + ‖w s‖ ^ 2)
            rw [abs_of_nonneg (sq_nonneg _)]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_le (mollConv a b (ε k) w s) (w s)) 2,
              sq_nonneg (‖mollConv a b (ε k) w s‖ - ‖w s‖)]))
        ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩
    have hle : ∫ s in c..d, ‖mollConv a b (ε n) w s - mollConv a b (ε m) w s‖ ^ 2 ≤
        ∫ s in c..d,
          2 * (‖mollConv a b (ε n) w s - w s‖ ^ 2 + ‖mollConv a b (ε m) w s - w s‖ ^ 2) :=
      intervalIntegral.integral_mono_on hcd.le
        ((((hc_fn n).sub (hc_fn m)).norm.pow 2).intervalIntegrable c d)
        (((hi_k n).add (hi_k m)).const_mul 2) fun s _ ↦ by
          have htri : ‖mollConv a b (ε n) w s - mollConv a b (ε m) w s‖ ≤
              ‖mollConv a b (ε n) w s - w s‖ + ‖mollConv a b (ε m) w s - w s‖ := by
            rw [show mollConv a b (ε n) w s - mollConv a b (ε m) w s =
              (mollConv a b (ε n) w s - w s) - (mollConv a b (ε m) w s - w s) by abel]
            exact norm_sub_le _ _
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
            sq_nonneg (‖mollConv a b (ε n) w s - w s‖ - ‖mollConv a b (ε m) w s - w s‖)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi_k n) (hi_k m)] at hle
    linarith
  have hF_cauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]; intro η hη
    set K : ℝ := (d - c)⁻¹ * ‖E.ι‖ ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨N₁, hN₁⟩ := hcauchy_L2 u hu_m hu2 hu_L2_tend (η ^ 2 / (2 * K)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hcauchy_L2 g hg_m hg2 hg_L2_tend (η ^ 2 / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hK1 := mul_lt_mul_of_pos_left
      (hN₁ n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)) hK_pos
    have hsimp : K * (η ^ 2 / (2 * K)) = η ^ 2 / 2 := by field_simp [hK_pos.ne']
    rw [hsimp] at hK1
    exact lt_of_pow_lt_pow_left₀ 2 hη.le (by
      linarith [hdiff_bd n m, hN₂ n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)])
  obtain ⟨Flim, hFlim⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  let u_tilde : ℝ → H := fun t ↦ if ht : t ∈ Icc c d then Flim ⟨t, ht⟩ else 0
  have hcont_ut : ContinuousOn u_tilde (Icc c d) := fun t ht ↦ by
    rw [Metric.continuousWithinAt_iff]; intro η hη
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp
      (Flim.continuous.continuousWithinAt (s := univ) (x := ⟨t, ht⟩)) η hη
    exact ⟨δ, hδ, fun r hr hdist ↦ by
      simp only [u_tilde, hr, ht, ↓reduceDIte]
      exact hd trivial (by simpa [Subtype.dist_eq] using hdist)⟩
  have hpt_tend : ∀ t ∈ Icc c d, Tendsto (fun n ↦ E.ι (mollConv a b (ε n) u t))
      atTop (𝓝 (u_tilde t)) := fun t ht ↦ by
    have htend_eval : Tendsto (fun n ↦ F n ⟨t, ht⟩) atTop (𝓝 (Flim ⟨t, ht⟩)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ContinuousMap.norm_coe_le_norm (F n - Flim) ⟨t, ht⟩)
        (tendsto_iff_norm_sub_tendsto_zero.mp hFlim))
    rw [show u_tilde t = Flim ⟨t, ht⟩ by simp only [u_tilde, ht, ↓reduceDIte]]
    exact htend_eval
  have hae_eq : ∀ᵐ t ∂μcd, u_tilde t = E.ι (u t) := by
    have hi_ut : IntegrableOn (fun t ↦ ‖u_tilde t - E.ι (u t)‖ ^ 2) (Icc c d) volume :=
      ((((hcont_ut.norm.pow 2).integrableOn_Icc).add
        (((hu2.mono_set (Icc_subset_Icc hac.le hdb.le)).const_mul (‖E.ι‖ ^ 2)).mono'
          ((E.ι.continuous.comp_aestronglyMeasurable
            (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
          (Eventually.of_forall fun t ↦ by
            change |‖E.ι (u t)‖ ^ 2| ≤ ‖E.ι‖ ^ 2 * ‖u t‖ ^ 2
            rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (E.ι.le_opNorm _) 2))).const_mul 2).mono'
        (((hcont_ut.aestronglyMeasurable measurableSet_Icc).sub
          (E.ι.continuous.comp_aestronglyMeasurable
            (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le)))).norm.pow 2)
        (Eventually.of_forall fun t ↦ by
          change |‖u_tilde t - E.ι (u t)‖ ^ 2| ≤ 2 * (‖u_tilde t‖ ^ 2 + ‖E.ι (u t)‖ ^ 2)
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u_tilde t) (E.ι (u t))) 2,
            sq_nonneg (‖u_tilde t‖ - ‖E.ι (u t)‖)])
    have hzero_int : ∫ t, ‖u_tilde t - E.ι (u t)‖ ^ 2 ∂μcd = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      have htend_rhs : Tendsto (fun n ↦
          2 * (∫ t in c..d, ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2) +
          2 * ‖E.ι‖ ^ 2 * (∫ t in c..d, ‖mollConv a b (ε n) u t - u t‖ ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦
            ∫ t in c..d, ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ sq_nonneg _)
            (fun n ↦ by
              have hci : IntervalIntegrable
                  (fun t ↦ ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2) volume c d :=
                (((hcont_ut.sub
                  (E.ι.continuous.comp (hF_cont n)).continuousOn).norm.pow 2).mono
                  (by rw [uIcc_of_le hcd.le])).intervalIntegrable
              calc ∫ t in c..d, ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2
                  ≤ ∫ _t in c..d, ‖Flim - F n‖ ^ 2 :=
                    intervalIntegral.integral_mono_on hcd.le hci
                      intervalIntegrable_const fun t ht ↦ by
                        rw [show u_tilde t - E.ι (mollConv a b (ε n) u t) = (Flim - F n) ⟨t, ht⟩
                          by dsimp only [u_tilde, F, ContinuousMap.coe_sub, Pi.sub_apply,
                               ContinuousMap.coe_mk]
                             rw [dite_eq_left ht]]
                        exact pow_le_pow_left₀ (norm_nonneg _)
                          (ContinuousMap.norm_coe_le_norm (Flim - F n) ⟨t, ht⟩) 2
                _ = (d - c) * ‖Flim - F n‖ ^ 2 := by
                  rw [intervalIntegral.integral_const, smul_eq_mul])
            (by simpa [norm_sub_rev] using
              ((tendsto_iff_norm_sub_tendsto_zero.mp hFlim).pow 2).const_mul (d - c))
        simpa using (h1.const_mul 2).add (hu_L2_tend.const_mul (2 * ‖E.ι‖ ^ 2))
      refine ge_of_tendsto htend_rhs (Eventually.of_forall fun n ↦ ?_)
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd.le]
      have h1i : IntervalIntegrable (fun t ↦ ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2)
          volume c d :=
        (((hcont_ut.sub (E.ι.continuous.comp (hF_cont n)).continuousOn).norm.pow 2).mono
          (by rw [uIcc_of_le hcd.le])).intervalIntegrable
      have h2i : IntervalIntegrable (fun t ↦ ‖mollConv a b (ε n) u t - u t‖ ^ 2) volume c d :=
        intervalIntegrable_of_integrableOn_Icc
          ((((hF_cont n).norm.pow 2).continuousOn.integrableOn_Icc.add
            (hu2.mono_set (Icc_subset_Icc hac.le hdb.le))).const_mul 2 |>.mono'
            (((hF_cont n).aestronglyMeasurable.sub
              (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
            (Eventually.of_forall fun t ↦ by
              change |‖mollConv a b (ε n) u t - u t‖ ^ 2| ≤
                2 * (‖mollConv a b (ε n) u t‖ ^ 2 + ‖u t‖ ^ 2)
              rw [abs_of_nonneg (sq_nonneg _)]
              nlinarith [pow_le_pow_left₀ (norm_nonneg _)
                (norm_sub_le (mollConv a b (ε n) u t) (u t)) 2,
                sq_nonneg (‖mollConv a b (ε n) u t‖ - ‖u t‖)]))
          ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩
      calc ∫ t in c..d, ‖u_tilde t - E.ι (u t)‖ ^ 2
          ≤ ∫ t in c..d, (2 * ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2 +
              2 * ‖E.ι‖ ^ 2 * ‖mollConv a b (ε n) u t - u t‖ ^ 2) :=
            intervalIntegral.integral_mono_on hcd.le
              (intervalIntegrable_of_integrableOn_Icc hi_ut ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩)
              ((h1i.const_mul 2).add (h2i.const_mul (2 * ‖E.ι‖ ^ 2))) fun t _ ↦ by
                have htri : ‖u_tilde t - E.ι (u t)‖ ≤
                    ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ +
                    ‖E.ι‖ * ‖mollConv a b (ε n) u t - u t‖ := by
                  rw [show u_tilde t - E.ι (u t) = (u_tilde t - E.ι (mollConv a b (ε n) u t)) +
                    E.ι (mollConv a b (ε n) u t - u t) by rw [map_sub]; abel]
                  exact (norm_add_le _ _).trans (add_le_add le_rfl (E.ι.le_opNorm _))
                nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
                  sq_nonneg (‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ -
                    ‖E.ι‖ * ‖mollConv a b (ε n) u t - u t‖)]
        _ = 2 * (∫ t in c..d, ‖u_tilde t - E.ι (mollConv a b (ε n) u t)‖ ^ 2) +
              2 * ‖E.ι‖ ^ 2 * (∫ t in c..d, ‖mollConv a b (ε n) u t - u t‖ ^ 2) := by
            rw [intervalIntegral.integral_add (h1i.const_mul _) (h2i.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi_ut).mp hzero_int).mono
      fun t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  -- Helper: pointwise energy + scalar FTC on `[c, d]` for each `n`.
  have hstep_en : ∀ n s t, s ∈ Icc c d → t ∈ Icc c d →
      ‖E.ι (mollConv a b (ε n) u t)‖ ^ 2 - ‖E.ι (mollConv a b (ε n) u s)‖ ^ 2 =
        2 * ∫ r in s..t, ⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ := by
    have haux : ∀ (n : ℕ) (p q : ℝ), p ∈ Icc c d → q ∈ Icc c d → p ≤ q →
        ‖E.ι (mollConv a b (ε n) u q)‖ ^ 2 - ‖E.ι (mollConv a b (ε n) u p)‖ ^ 2 =
          2 * ∫ r in p..q, ⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ :=
      fun n p q hp hq hpq ↦ by
        have hbn := bochner_norm_sq_sub (c₀ := E.ι (mollConv a b (ε n) u p))
          (h := fun r ↦ E.ι (mollConvDeriv a b (ε n) u (p + r))) (T := q - p)
          (E.ι.continuous.comp ((mollConvDeriv_continuous hab.le (hε_pos n) hu1).comp
            (continuous_const.add continuous_id))).continuousOn.integrableOn_Icc
          (q - p) ⟨sub_nonneg.mpr hpq, le_rfl⟩
        dsimp only at hbn
        have hc_eq : ∀ r : ℝ, 0 ≤ r →
            E.ι (mollConv a b (ε n) u p) +
              ∫ x in (0 : ℝ)..r, E.ι (mollConvDeriv a b (ε n) u (p + x)) =
            E.ι (mollConv a b (ε n) u (p + r)) := fun r hr0 ↦ by
          have hcv := intervalIntegral.integral_comp_add_left
            (f := fun y ↦ E.ι (mollConvDeriv a b (ε n) u y)) (a := 0) (b := r) p
          rw [add_zero] at hcv
          rw [hcv, E.ι.intervalIntegral_comp_comm
              ((mollConvDeriv_continuous hab.le (hε_pos n) hu1).intervalIntegrable p (p + r)),
            ← mollConv_sub_eq_integral hab.le (hε_pos n) hu1 (by linarith : p ≤ p + r), map_sub]
          abel
        rw [hc_eq (q - p) (sub_nonneg.mpr hpq), add_sub_cancel] at hbn
        have hR : ∫ r in (0 : ℝ)..(q - p),
              ⟪E.ι (mollConvDeriv a b (ε n) u (p + r)),
                E.ι (mollConv a b (ε n) u p) +
                  ∫ x in (0 : ℝ)..r, E.ι (mollConvDeriv a b (ε n) u (p + x))⟫_ℝ =
            ∫ r in p..q, ⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ := by
          have h1 : ∫ r in (0 : ℝ)..(q - p),
                ⟪E.ι (mollConvDeriv a b (ε n) u (p + r)),
                  E.ι (mollConv a b (ε n) u p) +
                    ∫ x in (0 : ℝ)..r, E.ι (mollConvDeriv a b (ε n) u (p + x))⟫_ℝ =
              ∫ r in (0 : ℝ)..(q - p),
                ⟪mollConv a b (ε n) g (p + r), mollConv a b (ε n) u (p + r)⟫_ℝ :=
            intervalIntegral.integral_congr fun r hr' ↦ by
              rw [uIcc_of_le (sub_nonneg.mpr hpq)] at hr'
              rw [hc_eq r hr'.1,
                hrel_k n (p + r) ⟨by linarith [hp.1, hr'.1], by linarith [hq.2, hr'.2]⟩]
          have hcv := intervalIntegral.integral_comp_add_left
            (f := fun y ↦ ⟪mollConv a b (ε n) g y, mollConv a b (ε n) u y⟫_ℝ)
            (a := 0) (b := q - p) p
          rw [add_zero, add_sub_cancel] at hcv
          exact h1.trans hcv
        rwa [hR] at hbn
    intro n s t hs ht
    by_cases hst : s ≤ t
    · exact haux n s t hs ht hst
    · rw [intervalIntegral.integral_symm]; linarith [haux n t s ht hs (le_of_not_ge hst)]
  refine ⟨u_tilde, hcont_ut, hae_eq, fun s hs t ht ↦ ?_, fun s hs t ht v ↦ ?_⟩
  · have hLHS := ((hpt_tend t ht).norm.pow 2).sub ((hpt_tend s hs).norm.pow 2)
    have hRHS : Tendsto (fun n ↦
        2 * ∫ r in s..t, ⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ)
        atTop (𝓝 (2 * ∫ r in s..t, ⟪g r, u r⟫_ℝ)) := by
      refine Tendsto.const_mul 2 (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
      set hG := Real.sqrt (∫ r in c..d, ‖g r‖ ^ 2)
      set hU := Real.sqrt (∫ r in a..b, ‖u r‖ ^ 2)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by
          have h1 := ((Real.continuous_sqrt.tendsto 0).comp hg_L2_tend).mul_const hU
          have h2 := ((Real.continuous_sqrt.tendsto 0).comp hu_L2_tend).const_mul hG
          simpa using h1.add h2)
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub
        (((hG_cont n).inner (hF_cont n)).intervalIntegrable s t)
        (intervalIntegrable_of_integrableOn_Icc hgu_int hs ht)]
      have hi_abs := intervalIntegrable_of_integrableOn_Icc
        ((((hG_cont n).inner (hF_cont n)).continuousOn.integrableOn_Icc.sub hgu_int).norm)
        ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩
      have hst_le : |∫ r in s..t,
            (⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ - ⟪g r, u r⟫_ℝ)| ≤
          ∫ r in c..d, |⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ - ⟪g r, u r⟫_ℝ| := by
        by_cases hst : s ≤ t
        · exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
            (intervalIntegral.integral_mono_interval hs.1 hst ht.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs)
        · rw [intervalIntegral.integral_symm, abs_neg]
          exact (intervalIntegral.abs_integral_le_integral_abs (le_of_not_ge hst)).trans
            (intervalIntegral.integral_mono_interval ht.1 (le_of_not_ge hst) hs.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs)
      have hgn_2 : IntegrableOn (fun r ↦ ‖mollConv a b (ε n) g r - g r‖ ^ 2) (Icc c d) volume :=
        (((hG_cont n).norm.pow 2).continuousOn.integrableOn_Icc.add
          (hg2.mono_set (Icc_subset_Icc hac.le hdb.le))).const_mul 2 |>.mono'
          (((hG_cont n).aestronglyMeasurable.sub
            (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
          (Eventually.of_forall fun r ↦ by
            change |‖mollConv a b (ε n) g r - g r‖ ^ 2| ≤
              2 * (‖mollConv a b (ε n) g r‖ ^ 2 + ‖g r‖ ^ 2)
            rw [abs_of_nonneg (sq_nonneg _)]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_le (mollConv a b (ε n) g r) (g r)) 2,
              sq_nonneg (‖mollConv a b (ε n) g r‖ - ‖g r‖)])
      have hun_2 : IntegrableOn (fun r ↦ ‖mollConv a b (ε n) u r - u r‖ ^ 2) (Icc c d) volume :=
        (((hF_cont n).norm.pow 2).continuousOn.integrableOn_Icc.add
          (hu2.mono_set (Icc_subset_Icc hac.le hdb.le))).const_mul 2 |>.mono'
          (((hF_cont n).aestronglyMeasurable.sub
            (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
          (Eventually.of_forall fun r ↦ by
            change |‖mollConv a b (ε n) u r - u r‖ ^ 2| ≤
              2 * (‖mollConv a b (ε n) u r‖ ^ 2 + ‖u r‖ ^ 2)
            rw [abs_of_nonneg (sq_nonneg _)]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_le (mollConv a b (ε n) u r) (u r)) 2,
              sq_nonneg (‖mollConv a b (ε n) u r‖ - ‖u r‖)])
      have hi1 : IntervalIntegrable
          (fun r ↦ |⟪mollConv a b (ε n) g r - g r, mollConv a b (ε n) u r⟫_ℝ|) volume c d :=
        intervalIntegrable_of_integrableOn_Icc
          ((l2_inner_integrable
            ((hG_cont n).aestronglyMeasurable.sub (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le)))
            hgn_2 (hF_cont n).aestronglyMeasurable
            ((hF_cont n).norm.pow 2).continuousOn.integrableOn_Icc).norm)
          ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩
      have hi2 : IntervalIntegrable
          (fun r ↦ |⟪g r, mollConv a b (ε n) u r - u r⟫_ℝ|) volume c d :=
        intervalIntegrable_of_integrableOn_Icc
          ((l2_inner_integrable
            (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le))
            (hg2.mono_set (Icc_subset_Icc hac.le hdb.le))
            ((hF_cont n).aestronglyMeasurable.sub (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le)))
            hun_2).norm)
          ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩
      have htri : ∫ r in c..d, |⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ -
            ⟪g r, u r⟫_ℝ| ≤
          (∫ r in c..d, |⟪mollConv a b (ε n) g r - g r, mollConv a b (ε n) u r⟫_ℝ|) +
          (∫ r in c..d, |⟪g r, mollConv a b (ε n) u r - u r⟫_ℝ|) := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_mono_on hcd.le hi_abs (hi1.add hi2) fun r _ ↦ ?_
        rw [show ⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ - ⟪g r, u r⟫_ℝ =
          ⟪mollConv a b (ε n) g r - g r, mollConv a b (ε n) u r⟫_ℝ +
          ⟪g r, mollConv a b (ε n) u r - u r⟫_ℝ by rw [inner_sub_left, inner_sub_right]; ring]
        exact abs_add_le _ _
      have hc1 := interval_cs hcd.le
        ((hG_cont n).aestronglyMeasurable.sub (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le)))
        hgn_2 (hF_cont n).aestronglyMeasurable
        ((hF_cont n).norm.pow 2).continuousOn.integrableOn_Icc
      have hc2 := interval_cs hcd.le
        (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le))
        (hg2.mono_set (Icc_subset_Icc hac.le hdb.le))
        ((hF_cont n).aestronglyMeasurable.sub (hu_m.mono_set (Icc_subset_Icc hac.le hdb.le)))
        hun_2
      have hun_le := Real.sqrt_le_sqrt
        (mollConv_L2_le hab.le hcd.le (hε_pos n) (hε_l n) (hε_r n) hu_m hu2).2
      have h1_le := mul_le_mul_of_nonneg_left hun_le
        (Real.sqrt_nonneg (∫ r in c..d, ‖mollConv a b (ε n) g r - g r‖ ^ 2))
      calc |∫ r in s..t, (⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ - ⟪g r, u r⟫_ℝ)|
          ≤ ∫ r in c..d, |⟪mollConv a b (ε n) g r, mollConv a b (ε n) u r⟫_ℝ - ⟪g r, u r⟫_ℝ| :=
              hst_le
        _ ≤ (∫ r in c..d, |⟪mollConv a b (ε n) g r - g r, mollConv a b (ε n) u r⟫_ℝ|) +
              ∫ r in c..d, |⟪g r, mollConv a b (ε n) u r - u r⟫_ℝ| := htri
        _ ≤ Real.sqrt (∫ r in c..d, ‖mollConv a b (ε n) g r - g r‖ ^ 2) *
              Real.sqrt (∫ r in c..d, ‖mollConv a b (ε n) u r‖ ^ 2) +
              hG * Real.sqrt (∫ r in c..d, ‖mollConv a b (ε n) u r - u r‖ ^ 2) :=
              add_le_add hc1 hc2
        _ ≤ Real.sqrt (∫ r in c..d, ‖mollConv a b (ε n) g r - g r‖ ^ 2) * hU +
              hG * Real.sqrt (∫ r in c..d, ‖mollConv a b (ε n) u r - u r‖ ^ 2) :=
              add_le_add h1_le le_rfl
    exact tendsto_nhds_unique (hLHS.congr fun n ↦ hstep_en n s t hs ht) hRHS
  · have hL_t : Tendsto
        (fun n ↦ ⟪E.ι (mollConv a b (ε n) u t), E.ι v⟫_ℝ -
          ⟪E.ι (mollConv a b (ε n) u s), E.ι v⟫_ℝ)
        atTop (𝓝 (⟪u_tilde t, E.ι v⟫_ℝ - ⟪u_tilde s, E.ι v⟫_ℝ)) :=
      ((hpt_tend t ht).inner (tendsto_const_nhds (x := E.ι v))).sub
        ((hpt_tend s hs).inner (tendsto_const_nhds (x := E.ι v)))
    have hgv_int : IntegrableOn (fun r ↦ ⟪g r, v⟫_ℝ) (Icc c d) volume :=
      (IntegrableOn.mono_set ((innerSL ℝ v).integrable_comp hg1)
        (Icc_subset_Icc hac.le hdb.le)).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    have hR_t : Tendsto (fun n ↦ ∫ r in s..t, ⟪mollConv a b (ε n) g r, v⟫_ℝ)
        atTop (𝓝 (∫ r in s..t, ⟪g r, v⟫_ℝ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by
            have h1 := ((Real.continuous_sqrt.tendsto 0).comp hg_L2_tend).mul_const
              (Real.sqrt ((d - c) * ‖v‖ ^ 2))
            simpa using h1))
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub
        (((hG_cont n).inner continuous_const).intervalIntegrable s t)
        (intervalIntegrable_of_integrableOn_Icc hgv_int hs ht)]
      simp_rw [← inner_sub_left]
      have hgn_2 : IntegrableOn (fun r ↦ ‖mollConv a b (ε n) g r - g r‖ ^ 2) (Icc c d) volume :=
        (((hG_cont n).norm.pow 2).continuousOn.integrableOn_Icc.add
          (hg2.mono_set (Icc_subset_Icc hac.le hdb.le))).const_mul 2 |>.mono'
          (((hG_cont n).aestronglyMeasurable.sub
            (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le))).norm.pow 2)
          (Eventually.of_forall fun r ↦ by
            change |‖mollConv a b (ε n) g r - g r‖ ^ 2| ≤
              2 * (‖mollConv a b (ε n) g r‖ ^ 2 + ‖g r‖ ^ 2)
            rw [abs_of_nonneg (sq_nonneg _)]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_le (mollConv a b (ε n) g r) (g r)) 2,
              sq_nonneg (‖mollConv a b (ε n) g r‖ - ‖g r‖)])
      have hi_abs := intervalIntegrable_of_integrableOn_Icc
        ((l2_inner_integrable
          ((hG_cont n).aestronglyMeasurable.sub (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le)))
          hgn_2 aestronglyMeasurable_const (integrableOn_const (hs := by simp))).norm)
        ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩
      have hst_le : |∫ r in s..t, ⟪mollConv a b (ε n) g r - g r, v⟫_ℝ| ≤
          ∫ r in c..d, |⟪mollConv a b (ε n) g r - g r, v⟫_ℝ| := by
        by_cases hst : s ≤ t
        · exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
            (intervalIntegral.integral_mono_interval hs.1 hst ht.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs)
        · rw [intervalIntegral.integral_symm, abs_neg]
          exact (intervalIntegral.abs_integral_le_integral_abs (le_of_not_ge hst)).trans
            (intervalIntegral.integral_mono_interval ht.1 (le_of_not_ge hst) hs.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs)
      have hcs := interval_cs hcd.le
        ((hG_cont n).aestronglyMeasurable.sub (hg_m.mono_set (Icc_subset_Icc hac.le hdb.le)))
        hgn_2 aestronglyMeasurable_const (integrableOn_const (hs := by simp))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hcs
      have hcs' : ∫ r in c..d, |⟪mollConv a b (ε n) g r - g r, v⟫_ℝ| ≤
          Real.sqrt (∫ r in c..d, ‖mollConv a b (ε n) g r - g r‖ ^ 2) *
            Real.sqrt ((d - c) * ‖v‖ ^ 2) := by
        simpa only [Pi.sub_apply] using hcs
      exact hst_le.trans (hcs'.trans_eq (by
        rw [Real.sqrt_mul (sub_nonneg.mpr hcd.le), Real.sqrt_sq (norm_nonneg v)]))
    have hstep : ∀ n, ⟪E.ι (mollConv a b (ε n) u t), E.ι v⟫_ℝ -
        ⟪E.ι (mollConv a b (ε n) u s), E.ι v⟫_ℝ = ∫ r in s..t, ⟪mollConv a b (ε n) g r, v⟫_ℝ :=
      fun n ↦ by
        have hcv : ∀ p q : ℝ, p ≤ q → p ∈ Icc c d → q ∈ Icc c d →
            ⟪E.ι (mollConv a b (ε n) u q), E.ι v⟫_ℝ - ⟪E.ι (mollConv a b (ε n) u p), E.ι v⟫_ℝ =
              ∫ r in p..q, ⟪mollConv a b (ε n) g r, v⟫_ℝ := fun p q hpq hp hq ↦ by
          have hdu'_c := mollConvDeriv_continuous hab.le (hε_pos n) hu1
          have hi : IntervalIntegrable (mollConvDeriv a b (ε n) u) volume p q :=
            hdu'_c.intervalIntegrable p q
          have hi_ι : IntervalIntegrable (fun r ↦ E.ι (mollConvDeriv a b (ε n) u r)) volume p q :=
            (E.ι.continuous.comp hdu'_c).intervalIntegrable p q
          rw [← inner_sub_left, ← map_sub, mollConv_sub_eq_integral hab.le (hε_pos n) hu1 hpq,
            ← E.ι.intervalIntegral_comp_comm hi, real_inner_comm]
          have hcomm := (innerSL ℝ (E.ι v)).intervalIntegral_comp_comm hi_ι
          change (innerSL ℝ (E.ι v)) (∫ r in p..q, E.ι (mollConvDeriv a b (ε n) u r)) = _
          rw [← hcomm]
          exact intervalIntegral.integral_congr fun r hr' ↦ by
            rw [uIcc_of_le hpq] at hr'
            change ⟪E.ι v, E.ι (mollConvDeriv a b (ε n) u r)⟫_ℝ = _
            rw [real_inner_comm, hrel_k n r ⟨hp.1.trans hr'.1, hr'.2.trans hq.2⟩ v]
        by_cases hst : s ≤ t
        · exact hcv s t hst hs ht
        · rw [intervalIntegral.integral_symm]; linarith [hcv t s (le_of_not_ge hst) ht hs]
    exact tendsto_nhds_unique (hL_t.congr hstep) hR_t

/-- **Full Lions–Magenes Embedding & Exact Energy Equality on `[0, T]`**
(Evans §5.9.2 Theorem 3 / Lions–Magenes Vol. I Ch. I Theorem 3.1) via even/odd reflection at both
endpoints `0` and `T` — **zero** `HasDerivAt`, **zero** `ContinuousOn` assumption!
Adapted from [lionsmagenes1972]; differs from the cited statement in formalization scope. -/
@[main_result, cite lionsmagenes1972 "Volume I, Ch. I, Theorem 3.1 (Lions–Magenes embedding)"
  (relation := adapted)]
theorem lions_magenes_energy_eq (E : EvolutionTriple V H)
    {T : ℝ} (hT : 0 < T) (u₀ : H)
    (u g : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hw : HasWeakTimeDerivInit E T u₀ u g) :
    ∃ u_tilde : ℝ → H,
      ContinuousOn u_tilde (Icc 0 T) ∧
      u_tilde 0 = u₀ ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), u_tilde t = E.ι (u t)) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖u_tilde t‖ ^ 2 - ‖u_tilde s‖ ^ 2 = 2 * ∫ r in s..t, ⟪g r, u r⟫_ℝ) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ v : V,
        ⟪u_tilde t, E.ι v⟫_ℝ - ⟪u_tilde s, E.ι v⟫_ℝ = ∫ r in s..t, ⟪g r, v⟫_ℝ) := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have hu_m : AEStronglyMeasurable (u : ℝ → V) μT := (Lp.memLp u).aestronglyMeasurable
  have hg_m : AEStronglyMeasurable (g : ℝ → V) μT := (Lp.memLp g).aestronglyMeasurable
  have hu2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T) volume := lp_sq_integrable u
  have hg2 : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc 0 T) volume := lp_sq_integrable g
  have hu1 := l1_of_l2 hu_m hu2
  have hg1 := l1_of_l2 hg_m hg2
  have hgu_int := l2_inner_integrable hg_m hg2 hu_m hu2
  have hgv_int : ∀ v : V, IntegrableOn (fun r ↦ ⟪g r, v⟫_ℝ) (Icc 0 T) volume := fun v ↦
    ((innerSL ℝ v).integrable_comp hg1).congr (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  -- Step 1: Even/odd reflection around `0` to `(-T, T)`.
  let u_ev : ℝ → V := fun s ↦ u |s|
  let g_od : ℝ → V := fun s ↦ if 0 ≤ s then g s else -g (-s)
  have hmp_neg : MeasurePreserving (fun s : ℝ ↦ -s)
      (volume.restrict (Icc (-T) 0)) (volume.restrict (Icc 0 T)) := by
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs,
      show (fun x : ℝ ↦ -x) ⁻¹' s ∩ Icc (-T) 0 = (fun x : ℝ ↦ -x) ⁻¹' (s ∩ Icc 0 T) by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
          fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩,
      ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
  have hsplit_L : Icc (-T) T = Icc (-T) 0 ∪ Icc 0 T := by
    ext s; simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨a, b⟩
      by_cases h : s ≤ 0
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨le_of_not_ge h, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨by linarith, by linarith⟩
  have huev_m : AEStronglyMeasurable u_ev (volume.restrict (Icc (-T) T)) := by
    rw [hsplit_L]
    exact aestronglyMeasurable_union_Icc
      ((hu_m.comp_quasiMeasurePreserving hmp_neg.quasiMeasurePreserving).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp [u_ev, abs_of_nonpos hs.2]))
      (hu_m.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp [u_ev, abs_of_nonneg hs.1]))
  have hgod_m : AEStronglyMeasurable g_od (volume.restrict (Icc (-T) T)) := by
    rw [hsplit_L]
    exact aestronglyMeasurable_union_Icc
      (((hg_m.comp_quasiMeasurePreserving hmp_neg.quasiMeasurePreserving).neg).congr (by
        have h0 : ∀ᵐ s ∂(volume.restrict (Icc (-T) 0)), s ≠ 0 := by
          rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} by ext; simp]
          exact nonpos_iff_eq_zero.mp
            ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
        filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with s hne hs
        simp [g_od, not_le.mpr (lt_of_le_of_ne hs.2 hne)]))
      (hg_m.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; simp [g_od, hs.1]))
  have huev_2 : IntegrableOn (fun s ↦ ‖u_ev s‖ ^ 2) (Icc (-T) T) volume := by
    rw [hsplit_L]
    have hL : IntegrableOn (fun s ↦ ‖u_ev s‖ ^ 2) (Icc (-T) 0) volume :=
      IntegrableOn.congr_fun (hmp_neg.integrable_comp_of_integrable hu2)
        (fun s hs ↦ by simp [u_ev, abs_of_nonpos hs.2]) measurableSet_Icc
    have hR : IntegrableOn (fun s ↦ ‖u_ev s‖ ^ 2) (Icc 0 T) volume :=
      IntegrableOn.congr_fun hu2
        (fun s hs ↦ by simp [u_ev, abs_of_nonneg hs.1]) measurableSet_Icc
    exact hL.union hR
  have hgod_2 : IntegrableOn (fun s ↦ ‖g_od s‖ ^ 2) (Icc (-T) T) volume := by
    rw [hsplit_L]
    have hL : IntegrableOn (fun s ↦ ‖g_od s‖ ^ 2) (Icc (-T) 0) volume :=
      IntegrableOn.congr_fun (hmp_neg.integrable_comp_of_integrable hg2)
        (fun s hs ↦ by
          dsimp [g_od]; split_ifs with h
          · have := le_antisymm hs.2 h; subst this; simp
          · simp) measurableSet_Icc
    have hR : IntegrableOn (fun s ↦ ‖g_od s‖ ^ 2) (Icc 0 T) volume :=
      IntegrableOn.congr_fun hg2 (fun s hs ↦ by simp [g_od, hs.1]) measurableSet_Icc
    exact hL.union hR
  have hweak_ev : HasWeakTimeDeriv E (-T) T u_ev g_od := by
    intro v φ hφ_c hφ_d hφ'_c hφa hφb
    let ψ : ℝ → ℝ := fun s ↦ φ s - φ (-s)
    have hψ_d : ∀ s ∈ Icc 0 T, HasDerivAt ψ (deriv φ s + deriv φ (-s)) s := fun s hs ↦
      ((hφ_d s ⟨by linarith [hs.1], hs.2⟩).sub
        ((hφ_d (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
          (hasDerivAt_neg s))).congr_deriv
        (by ring)
    have hψ'_eq : ∀ s ∈ Icc 0 T, deriv ψ s = deriv φ s + deriv φ (-s) :=
      fun s hs ↦ (hψ_d s hs).deriv
    have hψ_w := hw v ψ
      ((hφ_c.mono (Icc_subset_Icc (by linarith) le_rfl)).sub
        (hφ_c.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (fun s hs ↦ by rw [hψ'_eq s hs]; exact hψ_d s hs)
      (((hφ'_c.mono (Icc_subset_Icc (by linarith) le_rfl)).add
        (hφ'_c.comp continuous_neg.continuousOn
          fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)).congr fun s hs ↦ hψ'_eq s hs)
      (by dsimp [ψ]; rw [hφb, hφa, sub_self])
    simp only [ψ, neg_zero, sub_self, zero_mul, zero_add] at hψ_w
    have hu_l1 := (l1_of_l2 huev_m huev_2).norm
    have hg_l1 := (l1_of_l2 hgod_m hgod_2).norm
    have hL : ∫ s in (-T)..T, ⟪E.ι (u_ev s), E.ι v⟫_ℝ * deriv φ s =
        ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv ψ s := by
      obtain ⟨Bd, _, hBd⟩ := continuousOn_bound_nonneg hφ'_c
      have hi_u : IntegrableOn (fun s ↦ ⟪E.ι (u_ev s), E.ι v⟫_ℝ * deriv φ s) (Icc (-T) T) volume :=
        (hu_l1.const_mul (‖E.ι‖ * ‖E.ι v‖ * Bd)).mono'
          (((E.ι.continuous.comp_aestronglyMeasurable huev_m).inner
            aestronglyMeasurable_const).mul (hφ'_c.aestronglyMeasurable measurableSet_Icc))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              rw [norm_mul, Real.norm_eq_abs]
              calc |⟪E.ι (u_ev s), E.ι v⟫_ℝ| * |deriv φ s|
                  ≤ (‖E.ι‖ * ‖u_ev s‖ * ‖E.ι v‖) * Bd :=
                    mul_le_mul ((abs_real_inner_le_norm _ _).trans
                      (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                      (hBd s hs) (abs_nonneg _) (by positivity)
                _ = ‖E.ι‖ * ‖E.ι v‖ * Bd * ‖u_ev s‖ := by ring)
      have hi1 := intervalIntegrable_of_integrableOn_Icc hi_u
        ⟨le_rfl, by linarith⟩ ⟨by linarith, hT.le⟩
      have hi2 := intervalIntegrable_of_integrableOn_Icc hi_u
        ⟨by linarith, hT.le⟩ ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hneg : ∫ s in (-T)..0, ⟪E.ι (u_ev s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ (-s) := by
        have hcv := intervalIntegral.integral_comp_neg
          (f := fun s ↦ ⟪E.ι (u_ev s), E.ι v⟫_ℝ * deriv φ s) (a := 0) (b := T)
        rw [neg_zero] at hcv; rw [← hcv]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs; simp [u_ev, abs_neg, abs_of_nonneg hs.1]
      have hpos : ∫ s in (0 : ℝ)..T, ⟪E.ι (u_ev s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs; simp [u_ev, abs_of_nonneg hs.1]
      have hi_a : IntervalIntegrable (fun s ↦ ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) volume 0 T :=
        hi2.congr fun s hs ↦ by
          rw [uIoc_of_le hT.le] at hs; simp [u_ev, abs_of_nonneg hs.1.le]
      have hi_b : IntervalIntegrable (fun s ↦ ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ (-s)) volume 0 T := by
        have hmp_pos : MeasurePreserving (fun s : ℝ ↦ -s)
            (volume.restrict (Icc 0 T)) (volume.restrict (Icc (-T) 0)) := by
          refine ⟨measurable_neg, ?_⟩; ext s hs
          rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
            Measure.restrict_apply hs,
            show (fun x : ℝ ↦ -x) ⁻¹' s ∩ Icc 0 T = (fun x : ℝ ↦ -x) ⁻¹' (s ∩ Icc (-T) 0) by
              ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
                fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩,
            ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
            (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
        have hi_neg := hmp_pos.integrable_comp_of_integrable
          (hi_u.mono_set (Icc_subset_Icc le_rfl hT.le))
        exact (intervalIntegrable_of_integrableOn_Icc hi_neg ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩).congr
          fun s hs ↦ by rw [uIoc_of_le hT.le] at hs; simp [u_ev, abs_neg, abs_of_nonneg hs.1.le]
      rw [hneg, hpos, add_comm, ← intervalIntegral.integral_add hi_a hi_b]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs; rw [hψ'_eq s hs]; ring
    have hR : ∫ s in (-T)..T, ⟪g_od s, v⟫_ℝ * φ s = ∫ s in (0 : ℝ)..T, ⟪g s, v⟫_ℝ * ψ s := by
      obtain ⟨Bφ, _, hBφ⟩ := continuousOn_bound_nonneg hφ_c
      have hi_g : IntegrableOn (fun s ↦ ⟪g_od s, v⟫_ℝ * φ s) (Icc (-T) T) volume :=
        (hg_l1.const_mul (‖v‖ * Bφ)).mono'
          ((hgod_m.inner aestronglyMeasurable_const).mul
            (hφ_c.aestronglyMeasurable measurableSet_Icc))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              rw [norm_mul, Real.norm_eq_abs]
              calc |⟪g_od s, v⟫_ℝ| * |φ s| ≤ (‖g_od s‖ * ‖v‖) * Bφ :=
                    mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                      (abs_nonneg _) (by positivity)
                _ = ‖v‖ * Bφ * ‖g_od s‖ := by ring)
      have hi1 := intervalIntegrable_of_integrableOn_Icc hi_g
        ⟨le_rfl, by linarith⟩ ⟨by linarith, hT.le⟩
      have hi2 := intervalIntegrable_of_integrableOn_Icc hi_g
        ⟨by linarith, hT.le⟩ ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hneg : ∫ s in (-T)..0, ⟪g_od s, v⟫_ℝ * φ s =
          ∫ s in (0 : ℝ)..T, -(⟪g s, v⟫_ℝ * φ (-s)) := by
        have hcv := intervalIntegral.integral_comp_neg
          (f := fun s ↦ ⟪g_od s, v⟫_ℝ * φ s) (a := 0) (b := T)
        rw [neg_zero] at hcv
        rw [← hcv, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          simp [g_od, not_le.mpr (neg_lt_zero.mpr hs.1), inner_neg_left]
      have hpos : ∫ s in (0 : ℝ)..T, ⟪g_od s, v⟫_ℝ * φ s =
          ∫ s in (0 : ℝ)..T, ⟪g s, v⟫_ℝ * φ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs; simp [g_od, hs.1]
      have hi_a : IntervalIntegrable (fun s ↦ ⟪g s, v⟫_ℝ * φ s) volume 0 T :=
        hi2.congr fun s hs ↦ by rw [uIoc_of_le hT.le] at hs; simp [g_od, hs.1.le]
      have hi_b : IntervalIntegrable (fun s ↦ -(⟪g s, v⟫_ℝ * φ (-s))) volume 0 T := by
        have hmp_pos : MeasurePreserving (fun s : ℝ ↦ -s)
            (volume.restrict (Icc 0 T)) (volume.restrict (Icc (-T) 0)) := by
          refine ⟨measurable_neg, ?_⟩; ext s hs
          rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
            Measure.restrict_apply hs,
            show (fun x : ℝ ↦ -x) ⁻¹' s ∩ Icc 0 T = (fun x : ℝ ↦ -x) ⁻¹' (s ∩ Icc (-T) 0) by
              ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
                fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩,
            ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
            (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
        have hi_neg := hmp_pos.integrable_comp_of_integrable
          (hi_g.mono_set (Icc_subset_Icc le_rfl hT.le))
        exact (intervalIntegrable_of_integrableOn_Icc hi_neg ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩).congr
          fun s hs ↦ by
            rw [uIoc_of_le hT.le] at hs
            simp [g_od, not_le.mpr (neg_lt_zero.mpr hs.1), inner_neg_left]
      rw [hneg, hpos, add_comm, ← intervalIntegral.integral_add hi_a hi_b]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [ψ]; ring
    rw [hL, hR, hψ_w]
  obtain ⟨wL, hwL_c, hwL_ae, hwL_en, hwL_ftc⟩ :=
    lions_magenes_interior_energy E (a := -T) (b := T) (c := -T / 2) (d := T / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
      huev_m huev_2 hgod_m hgod_2 hweak_ev
  -- Identify `wL 0 = u₀` using `C¹` quadratic cutoff `φ(s) := (1 - 2s / T)²` on `[0, T / 2]`.
  have hwL_0 : wL 0 = u₀ := by
    have horth : ∀ v : V, ⟪wL 0 - u₀, E.ι v⟫_ℝ = 0 := fun v ↦ by
      let φ : ℝ → ℝ := fun s ↦ if s ≤ T / 2 then (1 - 2 * s / T) ^ 2 else 0
      let φ' : ℝ → ℝ := fun s ↦ if s ≤ T / 2 then -4 / T * (1 - 2 * s / T) else 0
      have hφ_d : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
        by_cases h1 : s < T / 2
        · have hev : φ =ᶠ[𝓝 s] fun x ↦ (1 - 2 * x / T) ^ 2 := by
            filter_upwards [isOpen_Iio.mem_nhds h1] with x hx
            dsimp [φ]; exact ite_eq_left (le_of_lt hx)
          have hl : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x / T) (-2 / T) s :=
            ((hasDerivAt_const s (1 : ℝ)).sub
              (((hasDerivAt_id' s).const_mul 2).div_const T)).congr_deriv (by ring)
          rw [show φ' s = -4 / T * (1 - 2 * s / T) by dsimp [φ']; exact ite_eq_left (le_of_lt h1)]
          exact ((hl.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hev
        · by_cases h2 : T / 2 < s
          · have hev : φ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds h2] with x hx
              dsimp [φ]; exact ite_eq_right (not_le_of_gt hx)
            rw [show φ' s = 0 by dsimp [φ']; exact ite_eq_right (not_le_of_gt h2)]
            exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
          · have heq : s = T / 2 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
            subst heq
            rw [show φ' (T / 2) = 0 by
              dsimp [φ']; rw [ite_eq_left le_rfl]; field_simp [hT.ne']; ring,
              hasDerivAt_iff_tendsto_slope_zero]
            have hlim0 : Tendsto (fun t : ℝ ↦ (4 / T ^ 2) * |t|) (𝓝 0) (𝓝 0) := by
              have hc : Continuous (fun t : ℝ ↦ (4 / T ^ 2) * |t|) :=
                continuous_const.mul continuous_abs
              simpa using hc.tendsto 0
            refine squeeze_zero_norm (fun t ↦ ?_) (hlim0.mono_left nhdsWithin_le_nhds)
            rw [show φ (T / 2) = 0 by
              dsimp [φ]; rw [ite_eq_left le_rfl]; field_simp [hT.ne']; ring,
              sub_zero, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            dsimp [φ]; split_ifs
            · by_cases ht : t = 0
              · simp [ht]
              · rw [show 1 - 2 * (T / 2 + t) / T = -2 * t / T by field_simp [hT.ne']; ring,
                  abs_inv, abs_pow, abs_div, abs_mul, abs_neg, abs_of_pos (two_pos (α := ℝ)),
                  abs_of_pos hT, div_pow]
                have hne : |t| ≠ 0 := abs_ne_zero.mpr ht
                exact (by field_simp [hne, hT.ne']; ring : _ = (4 / T ^ 2) * |t|).le
            · rw [abs_zero, mul_zero]; positivity
      have hφ'_eq : ∀ s, deriv φ s = φ' s := fun s ↦ (hφ_d s).deriv
      have hφ'_c : Continuous φ' := by
        refine continuous_iff_continuousAt.mpr fun s ↦ ?_
        by_cases h1 : s < T / 2
        · have hev : φ' =ᶠ[𝓝 s] fun x ↦ -4 / T * (1 - 2 * x / T) := by
            filter_upwards [isOpen_Iio.mem_nhds h1] with x hx
            dsimp [φ']; exact ite_eq_left (le_of_lt hx)
          exact ((continuous_const.mul (continuous_const.sub
            ((continuous_const.mul continuous_id).div_const T))).continuousAt).congr
            (hev.mono fun _ hx ↦ hx.symm)
        · by_cases h2 : T / 2 < s
          · have hev : φ' =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds h2] with x hx
              dsimp [φ']; exact ite_eq_right (not_le_of_gt hx)
            exact continuousAt_const.congr (hev.mono fun _ hx ↦ hx.symm)
          · have heq : s = T / 2 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
            subst heq
            have hv0 : -4 / T * (1 - 2 * (T / 2) / T) = 0 := by field_simp [hT.ne']; ring
            rw [ContinuousAt, show φ' (T / 2) = 0 by dsimp [φ']; rw [ite_eq_left le_rfl, hv0],
              Metric.tendsto_nhds]; intro ε hε
            have hc : Continuous (fun x : ℝ ↦ -4 / T * (1 - 2 * x / T)) :=
              continuous_const.mul (continuous_const.sub
                ((continuous_const.mul continuous_id).div_const T))
            filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto (T / 2)) ε hε] with x hx
            dsimp [φ']; split_ifs
            · simpa [hv0] using hx
            · simpa using hε
      have hφ_c : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ_d s).continuousAt
      have htest := hw v φ hφ_c.continuousOn
        (fun s _ ↦ by rw [hφ'_eq s]; exact hφ_d s)
        (hφ'_c.congr fun s ↦ (hφ'_eq s).symm).continuousOn
        (by dsimp [φ]; rw [ite_eq_right (by linarith)])
      have hφ0 : φ 0 = 1 := by dsimp [φ]; rw [ite_eq_left (by linarith)]; norm_num
      have hφT2 : φ (T / 2) = 0 := by dsimp [φ]; rw [ite_eq_left le_rfl]; field_simp [hT.ne']; ring
      have hgv_w : ∀ s ∈ Icc (0 : ℝ) (T / 2),
          ⟪wL s, E.ι v⟫_ℝ = ⟪wL 0, E.ι v⟫_ℝ + ∫ r in (0 : ℝ)..s, ⟪g r, v⟫_ℝ := fun s hs ↦ by
        have := hwL_ftc 0 ⟨by linarith, by linarith⟩ s ⟨by linarith [hs.1], hs.2⟩ v
        have hcongr : ∫ r in (0 : ℝ)..s, ⟪g_od r, v⟫_ℝ = ∫ r in (0 : ℝ)..s, ⟪g r, v⟫_ℝ :=
          intervalIntegral.integral_congr fun r hr' ↦ by
            rw [uIcc_of_le hs.1] at hr'; simp [g_od, hr'.1]
        linarith
      have hL_cut : ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..(T / 2), ⟪wL s, E.ι v⟫_ℝ * deriv φ s := by
        obtain ⟨Bd, _, hBd⟩ := continuousOn_bound_nonneg (hφ'_c.continuousOn (s := Icc 0 T))
        have hi_int : IntegrableOn (fun s ↦ ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) (Icc 0 T) volume :=
          (hu1.norm.const_mul (‖E.ι‖ * ‖E.ι v‖ * Bd)).mono'
            (((E.ι.continuous.comp_aestronglyMeasurable hu_m).inner
              aestronglyMeasurable_const).mul
              (hφ'_c.congr fun s ↦ (hφ'_eq s).symm).aestronglyMeasurable)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s| ≤ _
                rw [abs_mul, hφ'_eq s]
                calc |⟪E.ι (u s), E.ι v⟫_ℝ| * |φ' s|
                    ≤ (‖E.ι‖ * ‖u s‖ * ‖E.ι v‖) * Bd :=
                      mul_le_mul ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                        (hBd s hs) (abs_nonneg _) (by positivity)
                  _ = ‖E.ι‖ * ‖E.ι v‖ * Bd * ‖u s‖ := by ring)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hi_int (p := 0) (q := T / 2)
            ⟨le_rfl, hT.le⟩ ⟨by linarith [hT], by linarith [hT]⟩)
          (intervalIntegrable_of_integrableOn_Icc hi_int (p := T / 2) (q := T)
            ⟨by linarith [hT], by linarith [hT]⟩ ⟨hT.le, le_rfl⟩),
          show ∫ s in (T / 2)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s = 0 by
            rw [intervalIntegral.integral_of_le (by linarith [hT])]
            exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              rw [hφ'_eq s]; dsimp [φ']; rw [ite_eq_right (not_le_of_gt hs.1), mul_zero],
          add_zero, intervalIntegral.integral_of_le (by linarith [hT]),
          intervalIntegral.integral_of_le (by linarith [hT])]
        refine integral_congr_ae ?_
        have hsub : Ioc 0 (T / 2) ⊆ Icc (-T / 2) (T / 2) :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith [hT]) le_rfl)
        have hae := hwL_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with s hs hsI
        rw [hs]; simp [u_ev, abs_of_nonneg hsI.1.le]
      have hR_cut : ∫ s in (0 : ℝ)..T, ⟪g s, v⟫_ℝ * φ s =
          ∫ s in (0 : ℝ)..(T / 2), ⟪g s, v⟫_ℝ * φ s := by
        obtain ⟨Bφ, _, hBφ⟩ := continuousOn_bound_nonneg (hφ_c.continuousOn (s := Icc 0 T))
        have hi_int : IntegrableOn (fun s ↦ ⟪g s, v⟫_ℝ * φ s) (Icc 0 T) volume :=
          ((hgv_int v).norm.const_mul Bφ).mono'
            ((hgv_int v).aestronglyMeasurable.mul hφ_c.aestronglyMeasurable)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |⟪g s, v⟫_ℝ * φ s| ≤ Bφ * |⟪g s, v⟫_ℝ|
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hBφ s hs) (abs_nonneg _))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hi_int (p := 0) (q := T / 2)
            ⟨le_rfl, hT.le⟩ ⟨by linarith [hT], by linarith [hT]⟩)
          (intervalIntegrable_of_integrableOn_Icc hi_int (p := T / 2) (q := T)
            ⟨by linarith [hT], by linarith [hT]⟩ ⟨hT.le, le_rfl⟩),
          show ∫ s in (T / 2)..T, ⟪g s, v⟫_ℝ * φ s = 0 by
            rw [intervalIntegral.integral_of_le (by linarith [hT])]
            exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              dsimp [φ]; rw [ite_eq_right (not_le_of_gt hs.1), mul_zero],
          add_zero]
      have hibp := scalar_ibp_of_integral (by linarith : 0 ≤ T / 2) (α₀ := ⟪wL 0, E.ι v⟫_ℝ)
        ((hgv_int v).mono_set (Icc_subset_Icc le_rfl (by linarith)))
        (fun s _ ↦ by rw [hφ'_eq s]; exact hφ_d s)
        (hφ'_c.congr fun s ↦ (hφ'_eq s).symm).continuousOn hφT2
      have hL_eq : ∫ s in (0 : ℝ)..(T / 2), ⟪wL s, E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..(T / 2), (⟪wL 0, E.ι v⟫_ℝ + ∫ r in (0 : ℝ)..s, ⟪g r, v⟫_ℝ) * deriv φ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by linarith)] at hs; rw [hgv_w s hs]
      rw [hL_cut, hR_cut, hL_eq, hφ0, one_mul] at htest
      rw [hφ0, one_mul] at hibp
      rw [inner_sub_left]; linarith
    have hzero : ⟪wL 0 - u₀, wL 0 - u₀⟫_ℝ = 0 :=
      congrFun (E.ι_dense.equalizer (continuous_const.inner continuous_id)
        continuous_const (funext horth)) (wL 0 - u₀)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  -- Step 2: Middle overlap `[T / 4, 3T / 4] ⊂ (0, T)`.
  have hw_open : HasWeakTimeDeriv E 0 T u g := fun v φ hφ_c hφ_d hφ'_c hφ0 hφT ↦ by
    have := hw v φ hφ_c hφ_d hφ'_c hφT; simpa [hφ0] using this
  obtain ⟨wM, hwM_c, hwM_ae, _, _⟩ :=
    lions_magenes_interior_energy E (a := 0) (b := T) (c := T / 4) (d := 3 * T / 4)
      hT (by linarith) (by linarith) (by linarith) hu_m hu2 hg_m hg2 hw_open
  -- Step 3: Even/odd reflection around `T` to `(0, 2T)`.
  let u_ref : ℝ → V := fun s ↦ u (T - |s - T|)
  let g_ref : ℝ → V := fun s ↦ if s ≤ T then g s else -g (2 * T - s)
  have hmp_ref : MeasurePreserving (fun s : ℝ ↦ 2 * T - s)
      (volume.restrict (Icc T (2 * T))) (volume.restrict (Icc 0 T)) := by
    have hm : Measurable (fun s : ℝ ↦ 2 * T - s) := measurable_const.sub measurable_id
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
      show (fun x : ℝ ↦ 2 * T - x) ⁻¹' s ∩ Icc T (2 * T) =
          (fun x : ℝ ↦ 2 * T - x) ⁻¹' (s ∩ Icc 0 T) by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
          fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩,
      ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * T)).map_eq]
  have hsplit_R : Icc 0 (2 * T) = Icc 0 T ∪ Icc T (2 * T) := by
    ext s; simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨a, b⟩
      by_cases h : s ≤ T
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨le_of_not_ge h, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨by linarith, by linarith⟩
  have huref_m : AEStronglyMeasurable u_ref (volume.restrict (Icc 0 (2 * T))) := by
    rw [hsplit_R]
    exact aestronglyMeasurable_union_Icc
      (hu_m.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp [u_ref, abs_of_nonpos (by linarith [hs.2] : s - T ≤ 0)]))
      ((hu_m.comp_quasiMeasurePreserving hmp_ref.quasiMeasurePreserving).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp [u_ref, abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - T),
          show T - (s - T) = 2 * T - s by ring]))
  have hgref_m : AEStronglyMeasurable g_ref (volume.restrict (Icc 0 (2 * T))) := by
    rw [hsplit_R]
    exact aestronglyMeasurable_union_Icc
      (hg_m.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; simp [g_ref, hs.2]))
      (((hg_m.comp_quasiMeasurePreserving hmp_ref.quasiMeasurePreserving).neg).congr (by
        have hT0 : ∀ᵐ s ∂(volume.restrict (Icc T (2 * T))), s ≠ T := by
          rw [ae_iff, show {a : ℝ | ¬a ≠ T} = {T} by ext; simp]
          exact nonpos_iff_eq_zero.mp
            ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
        filter_upwards [hT0, ae_restrict_mem measurableSet_Icc] with s hne hs
        simp [g_ref, not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hne))]))
  have huref_2 : IntegrableOn (fun s ↦ ‖u_ref s‖ ^ 2) (Icc 0 (2 * T)) volume := by
    rw [hsplit_R]
    have hL : IntegrableOn (fun s ↦ ‖u_ref s‖ ^ 2) (Icc 0 T) volume :=
      IntegrableOn.congr_fun hu2 (fun s hs ↦ by
        simp [u_ref, abs_of_nonpos (by linarith [hs.2] : s - T ≤ 0)]) measurableSet_Icc
    have hR : IntegrableOn (fun s ↦ ‖u_ref s‖ ^ 2) (Icc T (2 * T)) volume :=
      IntegrableOn.congr_fun (hmp_ref.integrable_comp_of_integrable hu2) (fun s hs ↦ by
        simp [u_ref, abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - T),
          show T - (s - T) = 2 * T - s by ring]) measurableSet_Icc
    exact hL.union hR
  have hgref_2 : IntegrableOn (fun s ↦ ‖g_ref s‖ ^ 2) (Icc 0 (2 * T)) volume := by
    rw [hsplit_R]
    have hL : IntegrableOn (fun s ↦ ‖g_ref s‖ ^ 2) (Icc 0 T) volume :=
      IntegrableOn.congr_fun hg2 (fun s hs ↦ by simp [g_ref, hs.2]) measurableSet_Icc
    have hR : IntegrableOn (fun s ↦ ‖g_ref s‖ ^ 2) (Icc T (2 * T)) volume :=
      IntegrableOn.congr_fun (hmp_ref.integrable_comp_of_integrable hg2) (fun s hs ↦ by
        dsimp [g_ref]; split_ifs with h
        · have heq : s = T := le_antisymm h hs.1; rw [heq, show 2 * T - T = T by ring]
        · simp) measurableSet_Icc
    exact hL.union hR
  have hweak_ref : HasWeakTimeDeriv E 0 (2 * T) u_ref g_ref := by
    intro v φ hφ_c hφ_d hφ'_c hφ0 hφ2T
    let ψ : ℝ → ℝ := fun s ↦ φ s - φ (2 * T - s)
    have hψ_d : ∀ s ∈ Icc 0 T, HasDerivAt ψ (deriv φ s + deriv φ (2 * T - s)) s := fun s hs ↦
      ((hφ_d s ⟨hs.1, by linarith [hs.2]⟩).sub
        ((hφ_d (2 * T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
          ((hasDerivAt_const s (2 * T)).sub (hasDerivAt_id' s)))).congr_deriv (by ring)
    have hψ'_eq : ∀ s ∈ Icc 0 T, deriv ψ s = deriv φ s + deriv φ (2 * T - s) :=
      fun s hs ↦ (hψ_d s hs).deriv
    have hψ_w := hw v ψ
      ((hφ_c.mono (Icc_subset_Icc le_rfl (by linarith))).sub
        (hφ_c.comp (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ ⟨by change 0 ≤ 2 * T - s; linarith [hs.2],
            by change 2 * T - s ≤ 2 * T; linarith [hs.1]⟩))
      (fun s hs ↦ by rw [hψ'_eq s hs]; exact hψ_d s hs)
      (((hφ'_c.mono (Icc_subset_Icc le_rfl (by linarith))).add
        (hφ'_c.comp (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ ⟨by change 0 ≤ 2 * T - s; linarith [hs.2],
            by change 2 * T - s ≤ 2 * T; linarith [hs.1]⟩)).congr fun s hs ↦ hψ'_eq s hs)
      (by dsimp [ψ]; rw [show 2 * T - T = T by ring, sub_self])
    rw [show ψ 0 = 0 by dsimp [ψ]; rw [hφ0, sub_zero, hφ2T, sub_self], zero_mul, zero_add] at hψ_w
    have hu_l1 := (l1_of_l2 huref_m huref_2).norm
    have hg_l1 := (l1_of_l2 hgref_m hgref_2).norm
    have hL : ∫ s in (0 : ℝ)..(2 * T), ⟪E.ι (u_ref s), E.ι v⟫_ℝ * deriv φ s =
        ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv ψ s := by
      obtain ⟨Bd, _, hBd⟩ := continuousOn_bound_nonneg hφ'_c
      have hi_u : IntegrableOn (fun s ↦ ⟪E.ι (u_ref s), E.ι v⟫_ℝ * deriv φ s)
          (Icc 0 (2 * T)) volume :=
        (hu_l1.const_mul (‖E.ι‖ * ‖E.ι v‖ * Bd)).mono'
          (((E.ι.continuous.comp_aestronglyMeasurable huref_m).inner
            aestronglyMeasurable_const).mul (hφ'_c.aestronglyMeasurable measurableSet_Icc))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              rw [norm_mul, Real.norm_eq_abs]
              calc |⟪E.ι (u_ref s), E.ι v⟫_ℝ| * |deriv φ s|
                  ≤ (‖E.ι‖ * ‖u_ref s‖ * ‖E.ι v‖) * Bd :=
                    mul_le_mul ((abs_real_inner_le_norm _ _).trans
                      (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                      (hBd s hs) (abs_nonneg _) (by positivity)
                _ = ‖E.ι‖ * ‖E.ι v‖ * Bd * ‖u_ref s‖ := by ring)
      have hi1 := intervalIntegrable_of_integrableOn_Icc hi_u
        ⟨le_rfl, by linarith⟩ ⟨hT.le, by linarith⟩
      have hi2 := intervalIntegrable_of_integrableOn_Icc hi_u
        ⟨hT.le, by linarith⟩ ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hpos : ∫ s in (0 : ℝ)..T, ⟪E.ι (u_ref s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs
          simp [u_ref, abs_of_nonpos (by linarith [hs.2] : s - T ≤ 0)]
      have href_i : ∫ s in T..(2 * T), ⟪E.ι (u_ref s), E.ι v⟫_ℝ * deriv φ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ (2 * T - s) := by
        have hcv := intervalIntegral.integral_comp_sub_left
          (f := fun s ↦ ⟪E.ι (u_ref s), E.ι v⟫_ℝ * deriv φ s) (a := 0) (b := T) (2 * T)
        rw [show 2 * T - T = T by ring, sub_zero] at hcv; rw [← hcv]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs
          simp [u_ref, show 2 * T - s - T = T - s by ring,
            abs_of_nonneg (by linarith [hs.2] : 0 ≤ T - s)]
      have hi_a : IntervalIntegrable (fun s ↦ ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s) volume 0 T :=
        hi1.congr fun s hs ↦ by
          rw [uIoc_of_le hT.le] at hs; simp [u_ref, abs_of_nonpos (by linarith [hs.2] : s - T ≤ 0)]
      have hi_b : IntervalIntegrable (fun s ↦ ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ (2 * T - s))
          volume 0 T := by
        have hmp_fwd : MeasurePreserving (fun s : ℝ ↦ 2 * T - s)
            (volume.restrict (Icc 0 T)) (volume.restrict (Icc T (2 * T))) := by
          have hm : Measurable (fun s : ℝ ↦ 2 * T - s) := measurable_const.sub measurable_id
          refine ⟨hm, ?_⟩; ext s hs
          rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
            show (fun x : ℝ ↦ 2 * T - x) ⁻¹' s ∩ Icc 0 T =
                (fun x : ℝ ↦ 2 * T - x) ⁻¹' (s ∩ Icc T (2 * T)) by
              ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
                fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩,
            ← Measure.map_apply hm (hs.inter measurableSet_Icc),
            (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * T)).map_eq]
        have hcomp := hmp_fwd.integrable_comp_of_integrable
          (hi_u.mono_set (Icc_subset_Icc hT.le le_rfl))
        exact (intervalIntegrable_of_integrableOn_Icc hcomp ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩).congr
          fun s hs ↦ by
            rw [uIoc_of_le hT.le] at hs
            simp [u_ref, show 2 * T - s - T = T - s by ring,
              abs_of_nonneg (by linarith [hs.2] : 0 ≤ T - s)]
      rw [hpos, href_i, ← intervalIntegral.integral_add hi_a hi_b]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs; rw [hψ'_eq s hs]; ring
    have hR : ∫ s in (0 : ℝ)..(2 * T), ⟪g_ref s, v⟫_ℝ * φ s =
        ∫ s in (0 : ℝ)..T, ⟪g s, v⟫_ℝ * ψ s := by
      obtain ⟨Bφ, _, hBφ⟩ := continuousOn_bound_nonneg hφ_c
      have hi_g : IntegrableOn (fun s ↦ ⟪g_ref s, v⟫_ℝ * φ s) (Icc 0 (2 * T)) volume :=
        (hg_l1.const_mul (‖v‖ * Bφ)).mono'
          ((hgref_m.inner aestronglyMeasurable_const).mul
            (hφ_c.aestronglyMeasurable measurableSet_Icc))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              rw [norm_mul, Real.norm_eq_abs]
              calc |⟪g_ref s, v⟫_ℝ| * |φ s| ≤ (‖g_ref s‖ * ‖v‖) * Bφ :=
                    mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                      (abs_nonneg _) (by positivity)
                _ = ‖v‖ * Bφ * ‖g_ref s‖ := by ring)
      have hi1 := intervalIntegrable_of_integrableOn_Icc hi_g
        ⟨le_rfl, by linarith⟩ ⟨hT.le, by linarith⟩
      have hi2 := intervalIntegrable_of_integrableOn_Icc hi_g
        ⟨hT.le, by linarith⟩ ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hpos : ∫ s in (0 : ℝ)..T, ⟪g_ref s, v⟫_ℝ * φ s =
          ∫ s in (0 : ℝ)..T, ⟪g s, v⟫_ℝ * φ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs; simp [g_ref, hs.2]
      have href_i : ∫ s in T..(2 * T), ⟪g_ref s, v⟫_ℝ * φ s =
          ∫ s in (0 : ℝ)..T, -(⟪g s, v⟫_ℝ * φ (2 * T - s)) := by
        have hcv := intervalIntegral.integral_comp_sub_left
          (f := fun s ↦ ⟪g_ref s, v⟫_ℝ * φ s) (a := 0) (b := T) (2 * T)
        rw [show 2 * T - T = T by ring, sub_zero] at hcv
        rw [← hcv, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp [g_ref, show ¬(2 * T - s ≤ T) by linarith [hs.2], inner_neg_left]
      have hi_a : IntervalIntegrable (fun s ↦ ⟪g s, v⟫_ℝ * φ s) volume 0 T :=
        hi1.congr fun s hs ↦ by rw [uIoc_of_le hT.le] at hs; simp [g_ref, hs.2]
      have hi_b : IntervalIntegrable (fun s ↦ -(⟪g s, v⟫_ℝ * φ (2 * T - s))) volume 0 T := by
        have hmp_fwd : MeasurePreserving (fun s : ℝ ↦ 2 * T - s)
            (volume.restrict (Icc 0 T)) (volume.restrict (Icc T (2 * T))) := by
          have hm : Measurable (fun s : ℝ ↦ 2 * T - s) := measurable_const.sub measurable_id
          refine ⟨hm, ?_⟩; ext s hs
          rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
            show (fun x : ℝ ↦ 2 * T - x) ⁻¹' s ∩ Icc 0 T =
                (fun x : ℝ ↦ 2 * T - x) ⁻¹' (s ∩ Icc T (2 * T)) by
              ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
              exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
                fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩,
            ← Measure.map_apply hm (hs.inter measurableSet_Icc),
            (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * T)).map_eq]
        have hcomp := hmp_fwd.integrable_comp_of_integrable
          (hi_g.mono_set (Icc_subset_Icc hT.le le_rfl))
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
        exact IntegrableOn.congr_fun (IntegrableOn.mono_set hcomp Ioo_subset_Icc_self)
          (fun s hs ↦ by
            simp [g_ref, show ¬(2 * T - s ≤ T) by linarith [hs.2], inner_neg_left])
          measurableSet_Ioo
      rw [hpos, href_i, ← intervalIntegral.integral_add hi_a hi_b]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [ψ]; ring
    rw [hL, hR, hψ_w]
  obtain ⟨wR, hwR_c, hwR_ae, hwR_en, hwR_ftc⟩ :=
    lions_magenes_interior_energy E (a := 0) (b := 2 * T) (c := T / 2) (d := 3 * T / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
      huref_m huref_2 hgref_m hgref_2 hweak_ref
  -- Step 4: Glue `wL` on `[0, T / 2]` and `wR` on `[T / 2, T]` via `wM`.
  have hwLM_mid : wL (T / 2) = wM (T / 2) :=
    continuousOn_eq_of_ae_eq (by linarith : T / 4 < T / 2)
      (hwL_c.mono (Icc_subset_Icc (by linarith) le_rfl))
      (hwM_c.mono (Icc_subset_Icc le_rfl (by linarith)))
      (by filter_upwards [hwL_ae.filter_mono (ae_mono (Measure.restrict_mono
              (Icc_subset_Icc (by linarith) le_rfl) le_rfl)),
            hwM_ae.filter_mono (ae_mono (Measure.restrict_mono
              (Icc_subset_Icc le_rfl (by linarith)) le_rfl)),
            ae_restrict_mem measurableSet_Icc] with s h1 h2 hsI
          rw [h1, h2]; simp [u_ev, abs_of_nonneg (by linarith [hsI.1] : 0 ≤ s)])
      (T / 2) ⟨by linarith, le_rfl⟩
  have hwMR_mid : wM (T / 2) = wR (T / 2) :=
    continuousOn_eq_of_ae_eq (by linarith : T / 2 < 3 * T / 4)
      (hwM_c.mono (Icc_subset_Icc (by linarith) le_rfl))
      (hwR_c.mono (Icc_subset_Icc le_rfl (by linarith)))
      (by filter_upwards [hwM_ae.filter_mono (ae_mono (Measure.restrict_mono
              (Icc_subset_Icc (by linarith) le_rfl) le_rfl)),
            hwR_ae.filter_mono (ae_mono (Measure.restrict_mono
              (Icc_subset_Icc le_rfl (by linarith)) le_rfl)),
            ae_restrict_mem measurableSet_Icc] with s h1 h2 hsI
          rw [h1, h2]; simp [u_ref, abs_of_nonpos (by linarith [hsI.2] : s - T ≤ 0)])
      (T / 2) ⟨le_rfl, by linarith⟩
  have hwLR_mid : wL (T / 2) = wR (T / 2) := hwLM_mid.trans hwMR_mid
  let u_tilde : ℝ → H := fun t ↦ if t ≤ T / 2 then wL t else wR t
  have hut_L : ∀ t ∈ Icc 0 (T / 2), u_tilde t = wL t := fun t ht ↦ ite_eq_left ht.2
  have hut_R : ∀ t ∈ Icc (T / 2) T, u_tilde t = wR t := fun t ht ↦ by
    dsimp [u_tilde]; split_ifs with h
    · rw [le_antisymm h ht.1]; exact hwLR_mid
    · rfl
  have hL_en : ∀ s ∈ Icc 0 (T / 2), ∀ t ∈ Icc 0 (T / 2),
      ‖wL t‖ ^ 2 - ‖wL s‖ ^ 2 = 2 * ∫ r in s..t, ⟪g r, u r⟫_ℝ := fun s hs t ht ↦ by
    have he := hwL_en s ⟨by linarith [hs.1], hs.2⟩ t ⟨by linarith [ht.1], ht.2⟩
    have hc : ∫ r in s..t, ⟪g_od r, u_ev r⟫_ℝ = ∫ r in s..t, ⟪g r, u r⟫_ℝ :=
      intervalIntegral.integral_congr fun r hr' ↦ by
        have hr0 : 0 ≤ r := by
          rcases le_total s t with hst | hts
          · rw [uIcc_of_le hst] at hr'; exact hs.1.trans hr'.1
          · rw [uIcc_of_ge hts] at hr'; exact ht.1.trans hr'.1
        simp [g_od, u_ev, hr0, abs_of_nonneg hr0]
    rwa [hc] at he
  have hR_en : ∀ s ∈ Icc (T / 2) T, ∀ t ∈ Icc (T / 2) T,
      ‖wR t‖ ^ 2 - ‖wR s‖ ^ 2 = 2 * ∫ r in s..t, ⟪g r, u r⟫_ℝ := fun s hs t ht ↦ by
    have he := hwR_en s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩
    have hc : ∫ r in s..t, ⟪g_ref r, u_ref r⟫_ℝ = ∫ r in s..t, ⟪g r, u r⟫_ℝ :=
      intervalIntegral.integral_congr fun r hr' ↦ by
        have hrT : r ≤ T := by
          rcases le_total s t with hst | hts
          · rw [uIcc_of_le hst] at hr'; exact hr'.2.trans ht.2
          · rw [uIcc_of_ge hts] at hr'; exact hr'.2.trans hs.2
        simp [g_ref, u_ref, hrT, abs_of_nonpos (by linarith [hrT] : r - T ≤ 0)]
    rwa [hc] at he
  have hL_ftc : ∀ s ∈ Icc 0 (T / 2), ∀ t ∈ Icc 0 (T / 2), ∀ v : V,
      ⟪wL t, E.ι v⟫_ℝ - ⟪wL s, E.ι v⟫_ℝ = ∫ r in s..t, ⟪g r, v⟫_ℝ := fun s hs t ht v ↦ by
    have he := hwL_ftc s ⟨by linarith [hs.1], hs.2⟩ t ⟨by linarith [ht.1], ht.2⟩ v
    have hc : ∫ r in s..t, ⟪g_od r, v⟫_ℝ = ∫ r in s..t, ⟪g r, v⟫_ℝ :=
      intervalIntegral.integral_congr fun r hr' ↦ by
        have hr0 : 0 ≤ r := by
          rcases le_total s t with hst | hts
          · rw [uIcc_of_le hst] at hr'; exact hs.1.trans hr'.1
          · rw [uIcc_of_ge hts] at hr'; exact ht.1.trans hr'.1
        simp [g_od, hr0]
    rwa [hc] at he
  have hR_ftc : ∀ s ∈ Icc (T / 2) T, ∀ t ∈ Icc (T / 2) T, ∀ v : V,
      ⟪wR t, E.ι v⟫_ℝ - ⟪wR s, E.ι v⟫_ℝ = ∫ r in s..t, ⟪g r, v⟫_ℝ := fun s hs t ht v ↦ by
    have he := hwR_ftc s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩ v
    have hc : ∫ r in s..t, ⟪g_ref r, v⟫_ℝ = ∫ r in s..t, ⟪g r, v⟫_ℝ :=
      intervalIntegral.integral_congr fun r hr' ↦ by
        have hrT : r ≤ T := by
          rcases le_total s t with hst | hts
          · rw [uIcc_of_le hst] at hr'; exact hr'.2.trans ht.2
          · rw [uIcc_of_ge hts] at hr'; exact hr'.2.trans hs.2
        simp [g_ref, hrT]
    rwa [hc] at he
  have hsplit_T : Icc 0 T = Icc 0 (T / 2) ∪ Icc (T / 2) T := by
    ext t; simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨a, b⟩
      by_cases h : t ≤ T / 2
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨le_of_not_ge h, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨by linarith, by linarith⟩
  have hut_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), u_tilde t = E.ι (u t) := by
    have hsub1 : ∀ᵐ t ∂(volume.restrict (Icc 0 (T / 2))), u_tilde t = E.ι (u t) := by
      filter_upwards [hwL_ae.filter_mono (ae_mono (Measure.restrict_mono
          (Icc_subset_Icc (by linarith) le_rfl) le_rfl)),
          ae_restrict_mem measurableSet_Icc] with t ht htI
      rw [hut_L t htI, ht]; simp [u_ev, abs_of_nonneg htI.1]
    have hsub2 : ∀ᵐ t ∂(volume.restrict (Icc (T / 2) T)), u_tilde t = E.ι (u t) := by
      filter_upwards [hwR_ae.filter_mono (ae_mono (Measure.restrict_mono
          (Icc_subset_Icc le_rfl (by linarith)) le_rfl)),
          ae_restrict_mem measurableSet_Icc] with t ht htI
      rw [hut_R t htI, ht]; simp [u_ref, abs_of_nonpos (by linarith [htI.2] : t - T ≤ 0)]
    have hμ : volume.restrict (Icc 0 T) ≤
        volume.restrict (Icc 0 (T / 2)) + volume.restrict (Icc (T / 2) T) := by
      have hsub := Measure.restrict_union_le (μ := volume) (Icc 0 (T / 2)) (Icc (T / 2) T)
      rwa [← hsplit_T] at hsub
    exact ae_mono hμ (ae_add_measure_iff.mpr ⟨hsub1, hsub2⟩)
  refine ⟨u_tilde, ?_, by rw [hut_L 0 ⟨le_rfl, by linarith⟩, hwL_0], hut_ae, ?_, ?_⟩
  · rw [hsplit_T]
    exact ((hwL_c.mono (Icc_subset_Icc (by linarith) le_rfl)).congr hut_L).union_of_isClosed
      ((hwR_c.mono (Icc_subset_Icc le_rfl (by linarith))).congr hut_R) isClosed_Icc isClosed_Icc
  · intro s hs t ht
    by_cases hsL : s ≤ T / 2
    · by_cases htL : t ≤ T / 2
      · rw [hut_L s ⟨hs.1, hsL⟩, hut_L t ⟨ht.1, htL⟩]; exact hL_en s ⟨hs.1, hsL⟩ t ⟨ht.1, htL⟩
      · rw [hut_L s ⟨hs.1, hsL⟩, hut_R t ⟨le_of_not_ge htL, ht.2⟩]
        have h1 := hL_en s ⟨hs.1, hsL⟩ (T / 2) ⟨by linarith, le_rfl⟩
        have h2 := hR_en (T / 2) ⟨le_rfl, by linarith⟩ t ⟨le_of_not_ge htL, ht.2⟩
        rw [hwLR_mid] at h1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hgu_int (p := s) (q := T / 2) hs
            ⟨by linarith [hT], by linarith [hT]⟩)
          (intervalIntegrable_of_integrableOn_Icc hgu_int (p := T / 2) (q := t)
            ⟨by linarith [hT], by linarith [hT]⟩ ht)
        linarith
    · by_cases htL : t ≤ T / 2
      · rw [hut_R s ⟨le_of_not_ge hsL, hs.2⟩, hut_L t ⟨ht.1, htL⟩]
        have h1 := hR_en s ⟨le_of_not_ge hsL, hs.2⟩ (T / 2) ⟨le_rfl, by linarith⟩
        have h2 := hL_en (T / 2) ⟨by linarith, le_rfl⟩ t ⟨ht.1, htL⟩
        rw [hwLR_mid] at h2
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hgu_int (p := s) (q := T / 2) hs
            ⟨by linarith [hT], by linarith [hT]⟩)
          (intervalIntegrable_of_integrableOn_Icc hgu_int (p := T / 2) (q := t)
            ⟨by linarith [hT], by linarith [hT]⟩ ht)
        linarith
      · rw [hut_R s ⟨le_of_not_ge hsL, hs.2⟩, hut_R t ⟨le_of_not_ge htL, ht.2⟩]
        exact hR_en s ⟨le_of_not_ge hsL, hs.2⟩ t ⟨le_of_not_ge htL, ht.2⟩
  · intro s hs t ht v
    by_cases hsL : s ≤ T / 2
    · by_cases htL : t ≤ T / 2
      · rw [hut_L s ⟨hs.1, hsL⟩, hut_L t ⟨ht.1, htL⟩]; exact hL_ftc s ⟨hs.1, hsL⟩ t ⟨ht.1, htL⟩ v
      · rw [hut_L s ⟨hs.1, hsL⟩, hut_R t ⟨le_of_not_ge htL, ht.2⟩]
        have h1 := hL_ftc s ⟨hs.1, hsL⟩ (T / 2) ⟨by linarith, le_rfl⟩ v
        have h2 := hR_ftc (T / 2) ⟨le_rfl, by linarith⟩ t ⟨le_of_not_ge htL, ht.2⟩ v
        rw [hwLR_mid] at h1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc (hgv_int v) (p := s) (q := T / 2) hs
            ⟨by linarith [hT], by linarith [hT]⟩)
          (intervalIntegrable_of_integrableOn_Icc (hgv_int v) (p := T / 2) (q := t)
            ⟨by linarith [hT], by linarith [hT]⟩ ht)
        linarith
    · by_cases htL : t ≤ T / 2
      · rw [hut_R s ⟨le_of_not_ge hsL, hs.2⟩, hut_L t ⟨ht.1, htL⟩]
        have h1 := hR_ftc s ⟨le_of_not_ge hsL, hs.2⟩ (T / 2) ⟨le_rfl, by linarith⟩ v
        have h2 := hL_ftc (T / 2) ⟨by linarith, le_rfl⟩ t ⟨ht.1, htL⟩ v
        rw [hwLR_mid] at h2
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc (hgv_int v) (p := s) (q := T / 2) hs
            ⟨by linarith [hT], by linarith [hT]⟩)
          (intervalIntegrable_of_integrableOn_Icc (hgv_int v) (p := T / 2) (q := t)
            ⟨by linarith [hT], by linarith [hT]⟩ ht)
        linarith
      · rw [hut_R s ⟨le_of_not_ge hsL, hs.2⟩, hut_R t ⟨le_of_not_ge htL, ht.2⟩]
        exact hR_ftc s ⟨le_of_not_ge hsL, hs.2⟩ t ⟨le_of_not_ge htL, ht.2⟩ v

/-- **Polarized Lions–Magenes Integration by Parts** for any two `W(0, T)` functions.
Adapted from [lionsmagenes1972]; differs from the cited statement in formalization scope. -/
@[main_result, cite lionsmagenes1972 "Volume I, Ch. I, Theorem 3.1 (Polarized IBP)"
  (relation := adapted)]
theorem lions_magenes_ibp (E : EvolutionTriple V H)
    {T : ℝ} (hT : 0 < T) {u₀ v₀ : H}
    {u g_u v g_v : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    (hu : HasWeakTimeDerivInit E T u₀ u g_u)
    (hv : HasWeakTimeDerivInit E T v₀ v g_v)
    {u_tilde v_tilde : ℝ → H}
    (hut_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), u_tilde t = E.ι (u t))
    (hvt_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), v_tilde t = E.ι (v t))
    (hut_c : ContinuousOn u_tilde (Icc 0 T))
    (hvt_c : ContinuousOn v_tilde (Icc 0 T)) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ⟪u_tilde t, v_tilde t⟫_ℝ - ⟪u_tilde s, v_tilde s⟫_ℝ =
        ∫ r in s..t, (⟪g_u r, v r⟫_ℝ + ⟪g_v r, u r⟫_ℝ) := by
  let μT := volume.restrict (Icc (0 : ℝ) T)
  have hsum : HasWeakTimeDerivInit E T (u₀ + v₀) ((u + v : Lp V 2 μT)) ((g_u + g_v : Lp V 2 μT)) :=
    fun w φ hφ_c hφ_d hφ'_c hφT ↦ by
      obtain ⟨Bd, _, hBd⟩ := continuousOn_bound_nonneg hφ'_c
      obtain ⟨Bφ, _, hBφ⟩ := continuousOn_bound_nonneg hφ_c
      have hi1 : ∀ z : Lp V 2 μT, IntervalIntegrable
          (fun r ↦ ⟪E.ι (z r), E.ι w⟫_ℝ * deriv φ r) volume 0 T := fun z ↦
        intervalIntegrable_of_integrableOn_Icc
          ((((Lp.memLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
              (‖E.ι‖ * ‖E.ι w‖ * Bd)).mono'
            (((E.ι.continuous.comp_aestronglyMeasurable
              (Lp.memLp z).aestronglyMeasurable).inner aestronglyMeasurable_const).mul
              (hφ'_c.aestronglyMeasurable measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
                change |⟪E.ι (z r), E.ι w⟫_ℝ * deriv φ r| ≤ _
                rw [abs_mul]
                calc |⟪E.ι (z r), E.ι w⟫_ℝ| * |deriv φ r|
                    ≤ (‖E.ι‖ * ‖z r‖ * ‖E.ι w‖) * Bd :=
                      mul_le_mul ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                        (hBd r hr) (abs_nonneg _) (by positivity)
                  _ = ‖E.ι‖ * ‖E.ι w‖ * Bd * ‖z r‖ := by ring))
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      have hi2 : ∀ z : Lp V 2 μT, IntervalIntegrable (fun r ↦ ⟪z r, w⟫_ℝ * φ r) volume 0 T :=
        fun z ↦ intervalIntegrable_of_integrableOn_Icc
          ((((Lp.memLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
              (‖w‖ * Bφ)).mono'
            (((Lp.memLp z).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
              (hφ_c.aestronglyMeasurable measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
                change |⟪z r, w⟫_ℝ * φ r| ≤ _
                rw [abs_mul]
                calc |⟪z r, w⟫_ℝ| * |φ r| ≤ (‖z r‖ * ‖w‖) * Bφ :=
                      mul_le_mul (abs_real_inner_le_norm _ _) (hBφ r hr)
                        (abs_nonneg _) (by positivity)
                  _ = ‖w‖ * Bφ * ‖z r‖ := by ring))
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      have hL : ∫ r in (0 : ℝ)..T, ⟪E.ι ((u + v : Lp V 2 μT) r), E.ι w⟫_ℝ * deriv φ r =
          (∫ r in (0 : ℝ)..T, ⟪E.ι (u r), E.ι w⟫_ℝ * deriv φ r) +
          ∫ r in (0 : ℝ)..T, ⟪E.ι (v r), E.ι w⟫_ℝ * deriv φ r := by
        rw [← intervalIntegral.integral_add (hi1 u) (hi1 v),
          intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by filter_upwards [Lp.coeFn_add u v] with r hr
                                    rw [hr, Pi.add_apply, map_add, inner_add_left, add_mul])
      have hR : ∫ r in (0 : ℝ)..T, ⟪(g_u + g_v : Lp V 2 μT) r, w⟫_ℝ * φ r =
          (∫ r in (0 : ℝ)..T, ⟪g_u r, w⟫_ℝ * φ r) +
          ∫ r in (0 : ℝ)..T, ⟪g_v r, w⟫_ℝ * φ r := by
        rw [← intervalIntegral.integral_add (hi2 g_u) (hi2 g_v),
          intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by filter_upwards [Lp.coeFn_add g_u g_v] with r hr
                                    rw [hr, Pi.add_apply, inner_add_left, add_mul])
      rw [hL, hR, inner_add_left]
      linarith [hu w φ hφ_c hφ_d hφ'_c hφT, hv w φ hφ_c hφ_d hφ'_c hφT]
  obtain ⟨u1, hu1_c, _, hu1_ae, hu1_en, _⟩ := lions_magenes_energy_eq E hT u₀ u g_u hu
  obtain ⟨v1, hv1_c, _, hv1_ae, hv1_en, _⟩ := lions_magenes_energy_eq E hT v₀ v g_v hv
  obtain ⟨s1, hs1_c, _, hs1_ae, hs1_en, _⟩ :=
    lions_magenes_energy_eq E hT (u₀ + v₀) (u + v) (g_u + g_v) hsum
  have heq_u := continuousOn_eq_of_ae_eq hT hut_c hu1_c
    (by filter_upwards [hut_ae, hu1_ae] with r h1 h2; rw [h1, h2])
  have heq_v := continuousOn_eq_of_ae_eq hT hvt_c hv1_c
    (by filter_upwards [hvt_ae, hv1_ae] with r h1 h2; rw [h1, h2])
  have heq_s := continuousOn_eq_of_ae_eq hT hs1_c (hut_c.add hvt_c)
    (by filter_upwards [hs1_ae, hut_ae, hvt_ae, Lp.coeFn_add u v] with r h1 h2 h3 ha
        rw [h1, ha, Pi.add_apply, map_add, ← h2, ← h3, Pi.add_apply])
  intro s hs t ht
  have hs_eq := hs1_en s hs t ht
  have hu_eq := hu1_en s hs t ht
  have hv_eq := hv1_en s hs t ht
  rw [heq_s t ht, heq_s s hs, Pi.add_apply, Pi.add_apply,
    norm_add_sq_real, norm_add_sq_real] at hs_eq
  rw [← heq_u t ht, ← heq_u s hs] at hu_eq
  rw [← heq_v t ht, ← heq_v s hs] at hv_eq
  have hi : ∀ p q : Lp V 2 μT, IntervalIntegrable (fun r ↦ ⟪p r, q r⟫_ℝ) volume s t := fun p q ↦
    intervalIntegrable_of_integrableOn_Icc
      (l2_inner_integrable (Lp.memLp p).aestronglyMeasurable (lp_sq_integrable p)
        (Lp.memLp q).aestronglyMeasurable (lp_sq_integrable q)) hs ht
  have hsum_int : ∫ r in s..t, ⟪(g_u + g_v) r, (u + v) r⟫_ℝ =
      (∫ r in s..t, ⟪g_u r, u r⟫_ℝ) + (∫ r in s..t, ⟪g_v r, v r⟫_ℝ) +
      ∫ r in s..t, (⟪g_u r, v r⟫_ℝ + ⟪g_v r, u r⟫_ℝ) := by
    have hsub : uIoc s t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    rw [show ∫ r in s..t, ⟪(g_u + g_v) r, (u + v) r⟫_ℝ =
          ∫ r in s..t, (⟪g_u r, u r⟫_ℝ + ⟪g_v r, v r⟫_ℝ + (⟪g_u r, v r⟫_ℝ + ⟪g_v r, u r⟫_ℝ)) by
        by_cases hst : s ≤ t
        · rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
          have hsub' : Ioc s t ⊆ Icc 0 T := by simpa [uIoc_of_le hst] using hsub
          refine integral_congr_ae ?_
          filter_upwards [(Lp.coeFn_add g_u g_v).filter_mono
              (ae_mono (Measure.restrict_mono hsub' le_rfl)),
            (Lp.coeFn_add u v).filter_mono
              (ae_mono (Measure.restrict_mono hsub' le_rfl))] with r h1 h2
          rw [h1, h2, Pi.add_apply, Pi.add_apply, inner_add_left, inner_add_right, inner_add_right]
          ring
        · have hts : t ≤ s := le_of_not_ge hst
          rw [intervalIntegral.integral_symm t s, intervalIntegral.integral_symm t s,
            intervalIntegral.integral_of_le hts, intervalIntegral.integral_of_le hts]
          have hsub' : Ioc t s ⊆ Icc 0 T := by simpa [uIoc_of_ge hts] using hsub
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [(Lp.coeFn_add g_u g_v).filter_mono
              (ae_mono (Measure.restrict_mono hsub' le_rfl)),
            (Lp.coeFn_add u v).filter_mono
              (ae_mono (Measure.restrict_mono hsub' le_rfl))] with r h1 h2
          rw [h1, h2, Pi.add_apply, Pi.add_apply, inner_add_left, inner_add_right, inner_add_right]
          ring,
      intervalIntegral.integral_add ((hi g_u u).add (hi g_v v)) ((hi g_u v).add (hi g_v u)),
      intervalIntegral.integral_add (hi g_u u) (hi g_v v)]
  linarith

end LionsMagenesEmbedding

/-! ### Section 3: Full Lions–Magenes parabolic well-posedness & weak Green's formula -/

section FullWellPosedness

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [TopologicalSpace.SeparableSpace V] in
lemma formApplyLp_memLp {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun s ↦ (InnerProductSpace.toDual ℝ V).symm (a s (u s)))
      2 (volume.restrict (Icc (0 : ℝ) T)) := by
  let μT := volume.restrict (Icc (0 : ℝ) T)
  let R : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
    LinearMap.mkContinuous
      { toFun := fun B ↦
          LinearMap.mkContinuous
            ((InnerProductSpace.toDual ℝ V).symm.toLinearMap.comp B.toLinearMap)
            ‖B‖ fun v ↦ by
              change ‖(InnerProductSpace.toDual ℝ V).symm (B v)‖ ≤ ‖B‖ * ‖v‖
              rw [LinearIsometryEquiv.norm_map]; exact B.le_opNorm v
        map_add' := fun _ _ ↦ by ext v; simp [map_add]
        map_smul' := fun _ _ ↦ by ext v; simp [map_smul] }
      1 fun B ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ by
          change ‖(InnerProductSpace.toDual ℝ V).symm (B v)‖ ≤ ‖B‖ * ‖v‖
          rw [LinearIsometryEquiv.norm_map]; exact B.le_opNorm v
  have hAu_m : AEStronglyMeasurable (fun s ↦ R (a s) (u s)) μT :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.comp_aestronglyMeasurable
      ((R.continuous.comp_aestronglyMeasurable hA_meas).prodMk (Lp.memLp u).aestronglyMeasurable)
  refine ((Lp.memLp u).norm.const_mul M).mono' hAu_m ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hB : ‖a s (u s)‖ ≤ M * ‖u s‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ hA_bd s hs (u s) v
  change ‖(InnerProductSpace.toDual ℝ V).symm (a s (u s))‖ ≤ _
  rwa [LinearIsometryEquiv.norm_map]

/-- Riesz representative of `s ↦ a(s; u(s), ·) ∈ V*` in `L²(0, T; V)`. -/
def formApplyLp {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  (formApplyLp_memLp hM a hA_meas hA_bd u).toLp _

omit [TopologicalSpace.SeparableSpace V] in
private lemma formApplyLp_inner_fn {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (w : ℝ → V) :
    ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      ⟪formApplyLp hM a hA_meas hA_bd u s, w s⟫_ℝ = a s (u s) (w s) := by
  filter_upwards [MemLp.coeFn_toLp (formApplyLp_memLp hM a hA_meas hA_bd u)] with s hto
  change ⟪(formApplyLp_memLp hM a hA_meas hA_bd u).toLp _ s, w s⟫_ℝ = _
  rw [hto, ← InnerProductSpace.toDual_apply_apply]
  exact congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ (w s))
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)

omit [TopologicalSpace.SeparableSpace V] in
private lemma formApplyLp_inner {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (v : V) :
    ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      ⟪formApplyLp hM a hA_meas hA_bd u s, v⟫_ℝ = a s (u s) v :=
  formApplyLp_inner_fn hM a hA_meas hA_bd u (fun _ ↦ v)

omit [TopologicalSpace.SeparableSpace V] in
private lemma formApplyLp_norm_le {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ‖formApplyLp hM a hA_meas hA_bd u‖ ≤ M * ‖u‖ := by
  have hsq : ‖formApplyLp hM a hA_meas hA_bd u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def,
      ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae
      ((lp_sq_integrable (formApplyLp hM a hA_meas hA_bd u)).congr
        (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm))
      (((lp_sq_integrable u).congr
        (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)).const_mul _) ?_
    filter_upwards [MemLp.coeFn_toLp (formApplyLp_memLp hM a hA_meas hA_bd u),
      ae_restrict_mem measurableSet_Icc] with s hto hs
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
    change ‖(formApplyLp_memLp hM a hA_meas hA_bd u).toLp _ s‖ ^ 2 ≤ _
    rw [hto, LinearIsometryEquiv.norm_map]
    have hB : ‖a s (u s)‖ ≤ M * ‖u s‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ hA_bd s hs (u s) v
    exact pow_le_pow_left₀ (norm_nonneg _) hB 2
  exact le_of_sq_le_sq hsq (by positivity)

/-- Riesz representative `g := f - A u ∈ L²(0, T; V)` of `u'(t) = f(t) - A(t) u(t) ∈ V*`. -/
def weakTimeDerivOfForm {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (f u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  f - formApplyLp hM a hA_meas hA_bd u

omit [TopologicalSpace.SeparableSpace V] in
lemma weakTimeDerivOfForm_inner {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (f u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (v : V) :
    ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      ⟪weakTimeDerivOfForm hM a hA_meas hA_bd f u s, v⟫_ℝ = ⟪f s, v⟫_ℝ - a s (u s) v := by
  filter_upwards [Lp.coeFn_sub f (formApplyLp hM a hA_meas hA_bd u),
    formApplyLp_inner hM a hA_meas hA_bd u v] with s hsub hA
  change ⟪(f - formApplyLp hM a hA_meas hA_bd u) s, v⟫_ℝ = _
  rw [hsub, Pi.sub_apply, inner_sub_left, hA]

omit [TopologicalSpace.SeparableSpace V] in
lemma weakTimeDerivOfForm_norm_le {T M : ℝ} (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (f u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ‖weakTimeDerivOfForm hM a hA_meas hA_bd f u‖ ≤ ‖f‖ + M * ‖u‖ :=
  (norm_sub_le _ _).trans (add_le_add le_rfl (formApplyLp_norm_le hM a hA_meas hA_bd u))

omit [TopologicalSpace.SeparableSpace V] in
lemma isWeakParabolicSol_iff_hasWeakTimeDerivInit (E : EvolutionTriple V H)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (u₀ : H) (f u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IsWeakParabolicSol E a u₀ f u ↔
      HasWeakTimeDerivInit E T u₀ u (weakTimeDerivOfForm hM a hA_meas hA_bd f u) := by
  have heq : ∀ (v : V) (φ : ℝ → ℝ), ContinuousOn φ (Icc 0 T) →
      ∫ s in (0 : ℝ)..T, ⟪weakTimeDerivOfForm hM a hA_meas hA_bd f u s, v⟫_ℝ * φ s =
      (∫ s in (0 : ℝ)..T, ⟪f s, v⟫_ℝ * φ s) - ∫ s in (0 : ℝ)..T, a s (u s) v * φ s :=
    fun v φ hφ_c ↦ by
      obtain ⟨Bφ, _, hBφ⟩ := continuousOn_bound_nonneg hφ_c
      have hif : IntervalIntegrable (fun s ↦ ⟪f s, v⟫_ℝ * φ s) volume 0 T :=
        intervalIntegrable_of_integrableOn_Icc
          ((((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
              (‖v‖ * Bφ)).mono'
            (((Lp.memLp f).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
              (hφ_c.aestronglyMeasurable measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |⟪f s, v⟫_ℝ * φ s| ≤ _
                rw [abs_mul]
                calc |⟪f s, v⟫_ℝ| * |φ s| ≤ (‖f s‖ * ‖v‖) * Bφ :=
                      mul_le_mul (abs_real_inner_le_norm _ _) (hBφ s hs)
                        (abs_nonneg _) (by positivity)
                  _ = ‖v‖ * Bφ * ‖f s‖ := by ring))
          ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      have hia : IntervalIntegrable (fun s ↦ a s (u s) v * φ s) volume 0 T :=
        intervalIntegrable_of_integrableOn_Icc
          ((((Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
              (M * ‖v‖ * Bφ)).mono'
            (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
                (F := ℝ)).continuous.comp_aestronglyMeasurable
                (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
                  (F := V →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
                  (hA_meas.prodMk (Lp.memLp u).aestronglyMeasurable)).prodMk
                  aestronglyMeasurable_const)).mul (hφ_c.aestronglyMeasurable measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |a s (u s) v * φ s| ≤ _
                rw [abs_mul]
                calc |a s (u s) v| * |φ s| ≤ (M * ‖u s‖ * ‖v‖) * Bφ :=
                      mul_le_mul (hA_bd s hs _ _) (hBφ s hs) (abs_nonneg _) (by positivity)
                  _ = M * ‖v‖ * Bφ * ‖u s‖ := by ring))
          ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      rw [← intervalIntegral.integral_sub hif hia,
        intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by
        filter_upwards [weakTimeDerivOfForm_inner hM a hA_meas hA_bd f u v] with s hs
        rw [hs, sub_mul])
  exact ⟨fun h v φ h1 h2 h3 h4 ↦ by rw [heq v φ h1]; linarith [h v φ h1 h2 h3 h4],
    fun h v φ h1 h2 h3 h4 ↦ by have := h v φ h1 h2 h3 h4; rw [heq v φ h1] at this; linarith⟩

/-- **Full Lions–Magenes Parabolic Well-Posedness Theorem** (Evans §7.1.2 Theorems 1–4 /
Lions–Magenes Vol. I Ch. III Theorem 1.2) on an arbitrary separable Hilbert Gelfand triple.
Adapted from [lionsmagenes1972]; differs from the cited statement in formalization scope. -/
@[main_result, cite lionsmagenes1972
  "Volume I, Ch. III, Theorem 1.2 (Parabolic well-posedness)"
  (relation := adapted)]
theorem lions_magenes_parabolic_wellposed (E : EvolutionTriple V H)
    {T α lam M : ℝ} (hT : 0 < T) (hα : 0 < α) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    (hcoerc : ∀ s ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a s v v + lam * ‖E.ι v‖ ^ 2)
    (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∃ (u g : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (u_tilde : ℝ → H),
      IsWeakParabolicSol E a u₀ f u ∧
      HasWeakTimeDerivInit E T u₀ u g ∧
      ContinuousOn u_tilde (Icc 0 T) ∧
      u_tilde 0 = u₀ ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), u_tilde t = E.ι (u t)) ∧
      (∀ t ∈ Icc 0 T,
        ‖u_tilde t‖ ^ 2 - ‖u₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, a s (u s) (u s) =
          2 * ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ) ∧
      (∀ u' : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)),
        IsWeakParabolicSol E a u₀ f u' → u' = u) ∧
      (∀ t ∈ Icc 0 T,
        Real.exp (-2 * lam * t) * ‖u_tilde t‖ ^ 2 +
          α * ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * ‖u s‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2) ∧
      ‖g‖ ≤ ‖f‖ + M * ‖u‖ := by
  let μT := volume.restrict (Icc (0 : ℝ) T)
  obtain ⟨u, hu_weak, _⟩ := faedo_galerkin_exists E hT.le hα hM a hA_meas hA_bd hcoerc u₀ f
  let g := weakTimeDerivOfForm hM a hA_meas hA_bd f u
  have hg_weak := (isWeakParabolicSol_iff_hasWeakTimeDerivInit E hT.le hM a hA_meas hA_bd u₀ f u).mp
    hu_weak
  obtain ⟨u_tilde, hut_c, hut_0, hut_ae, hut_en, _⟩ := lions_magenes_energy_eq E hT u₀ u g hg_weak
  have hgu_pt : ∀ᵐ s ∂μT, ⟪g s, u s⟫_ℝ = ⟪f s, u s⟫_ℝ - a s (u s) (u s) := by
    filter_upwards [Lp.coeFn_sub f (formApplyLp hM a hA_meas hA_bd u),
      formApplyLp_inner_fn hM a hA_meas hA_bd u u] with s hsub hA
    change ⟪(f - formApplyLp hM a hA_meas hA_bd u) s, u s⟫_ℝ = _
    rw [hsub, Pi.sub_apply, inner_sub_left, hA]
  have hgu_int := l2_inner_integrable (Lp.memLp g).aestronglyMeasurable (lp_sq_integrable g)
    (Lp.memLp u).aestronglyMeasurable (lp_sq_integrable u)
  have hfu_int := l2_inner_integrable (Lp.memLp f).aestronglyMeasurable (lp_sq_integrable f)
    (Lp.memLp u).aestronglyMeasurable (lp_sq_integrable u)
  have hAuu_int : IntegrableOn (fun s ↦ a s (u s) (u s)) (Icc 0 T) volume :=
    ((lp_sq_integrable u).const_mul M).mono'
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).continuous.comp_aestronglyMeasurable
        (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
          (F := V →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
          (hA_meas.prodMk (Lp.memLp u).aestronglyMeasurable)).prodMk
          (Lp.memLp u).aestronglyMeasurable))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          simpa [sq, mul_assoc] using hA_bd s hs (u s) (u s))
  have hen_exact : ∀ t ∈ Icc 0 T,
      ‖u_tilde t‖ ^ 2 - ‖u₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, a s (u s) (u s) =
        2 * ∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ := fun t ht ↦ by
    have h0 := hut_en 0 ⟨le_rfl, hT.le⟩ t ht
    rw [hut_0] at h0
    have hcongr : ∫ s in (0 : ℝ)..t, ⟪g s, u s⟫_ℝ =
        (∫ s in (0 : ℝ)..t, ⟪f s, u s⟫_ℝ) - ∫ s in (0 : ℝ)..t, a s (u s) (u s) := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_of_integrableOn_Icc hfu_int ⟨le_rfl, hT.le⟩ ht)
        (intervalIntegrable_of_integrableOn_Icc hAuu_int ⟨le_rfl, hT.le⟩ ht),
        intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (hgu_pt.filter_mono (ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
    rw [hcongr] at h0; linarith
  have hwt_bound : ∀ t ∈ Icc 0 T,
      Real.exp (-2 * lam * t) * ‖u_tilde t‖ ^ 2 +
        α * ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * ‖u s‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2 := fun t ht ↦ by
    have hexp := scalar_exp_ibp ht.1 (lam := lam) (φ₀ := ‖u₀‖ ^ 2)
      (h := fun s ↦ 2 * ⟪g s, u s⟫_ℝ) (φ := fun s ↦ ‖u_tilde s‖ ^ 2)
      ((hgu_int.mono_set (Icc_subset_Icc le_rfl ht.2)).const_mul 2)
      (fun s hs ↦ by
        have := hut_en 0 ⟨le_rfl, hT.le⟩ s ⟨hs.1, hs.2.trans ht.2⟩
        rw [hut_0] at this; rw [intervalIntegral.integral_const_mul]; linarith)
    have he_c : Continuous (fun s : ℝ ↦ Real.exp (-2 * lam * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    obtain ⟨Be, _, hBe⟩ := continuousOn_bound_nonneg (he_c.continuousOn (s := Icc 0 t))
    have hi_l : IntervalIntegrable (fun s ↦
        Real.exp (-2 * lam * s) * (2 * ⟪g s, u s⟫_ℝ - 2 * lam * ‖u_tilde s‖ ^ 2)) volume 0 t :=
      ((intervalIntegrable_of_integrableOn_Icc
          (((hgu_int.mono_set (Icc_subset_Icc le_rfl ht.2)).const_mul 2).norm.const_mul Be |>.mono'
            (he_c.aestronglyMeasurable.mul
              ((hgu_int.mono_set (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable.const_mul 2))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |Real.exp (-2 * lam * s) * (2 * ⟪g s, u s⟫_ℝ)| ≤ Be * ‖2 * ⟪g s, u s⟫_ℝ‖
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hBe s hs) (abs_nonneg _)))
          ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).sub
        (((he_c.continuousOn.mul ((continuousOn_const (c := 2 * lam)).mul
          ((hut_c.mono (Icc_subset_Icc le_rfl ht.2)).norm.pow 2))).mono
          (by rw [uIcc_of_le ht.1])).intervalIntegrable)).congr fun _ _ ↦ by
            dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; ring
    have hi_u : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * ‖u s‖ ^ 2) volume 0 t :=
      intervalIntegrable_of_integrableOn_Icc
        ((IntegrableOn.mono_set (lp_sq_integrable u)
            (Icc_subset_Icc le_rfl ht.2)).const_mul Be |>.mono'
          (he_c.aestronglyMeasurable.mul
            (IntegrableOn.mono_set (lp_sq_integrable u)
              (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              change |Real.exp (-2 * lam * s) * ‖u s‖ ^ 2| ≤ Be * ‖u s‖ ^ 2
              rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (by simpa [abs_of_pos (Real.exp_pos _)] using hBe s hs) (sq_nonneg _)))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have hi_f : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam * s) * ‖f s‖ ^ 2) volume 0 t :=
      intervalIntegrable_of_integrableOn_Icc
        ((IntegrableOn.mono_set (lp_sq_integrable f)
            (Icc_subset_Icc le_rfl ht.2)).const_mul Be |>.mono'
          (he_c.aestronglyMeasurable.mul
            (IntegrableOn.mono_set (lp_sq_integrable f)
              (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              change |Real.exp (-2 * lam * s) * ‖f s‖ ^ 2| ≤ Be * ‖f s‖ ^ 2
              rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (by simpa [abs_of_pos (Real.exp_pos _)] using hBe s hs) (sq_nonneg _)))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have hmono : ∫ s in (0 : ℝ)..t,
          Real.exp (-2 * lam * s) * (2 * ⟪g s, u s⟫_ℝ - 2 * lam * ‖u_tilde s‖ ^ 2) ≤
        α⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * ‖f s‖ ^ 2) -
        α * (∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s) * ‖u s‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi_f.const_mul _) (hi_u.const_mul _),
        intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi_l)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          ((hi_f.const_mul α⁻¹).sub (hi_u.const_mul α))) ?_
      have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
      filter_upwards [hgu_pt.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
        hut_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
        ae_restrict_mem measurableSet_Ioc] with s hgs hus hsI
      rw [hgs, hus]
      have hfu : 2 * ⟪f s, u s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + α⁻¹ * ‖f s‖ ^ 2 := by
        have hsq := sq_nonneg (Real.sqrt α * ‖u s‖ - (Real.sqrt α)⁻¹ * ‖f s‖)
        have hex : (Real.sqrt α * ‖u s‖ - (Real.sqrt α)⁻¹ * ‖f s‖) ^ 2 =
            α * ‖u s‖ ^ 2 + α⁻¹ * ‖f s‖ ^ 2 - 2 * (‖f s‖ * ‖u s‖) := by
          rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hα.le]
          calc α * ‖u s‖ ^ 2 - 2 * (Real.sqrt α * ‖u s‖) * ((Real.sqrt α)⁻¹ * ‖f s‖) +
                α⁻¹ * ‖f s‖ ^ 2
              = α * ‖u s‖ ^ 2 + α⁻¹ * ‖f s‖ ^ 2 -
                2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖f s‖ * ‖u s‖) := by ring
            _ = _ := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', mul_one]
        nlinarith [abs_real_inner_le_norm (f s) (u s), le_abs_self ⟪f s, u s⟫_ℝ]
      linarith [mul_le_mul_of_nonneg_left
        (show 2 * (⟪f s, u s⟫_ℝ - a s (u s) (u s)) - 2 * lam * ‖E.ι (u s)‖ ^ 2 ≤
          α⁻¹ * ‖f s‖ ^ 2 - α * ‖u s‖ ^ 2 by linarith [hcoerc s (hsub hsI) (u s)])
        (Real.exp_pos (-2 * lam * s)).le]
    linarith
  have huniq : ∀ u' : Lp V 2 μT, IsWeakParabolicSol E a u₀ f u' → u' = u := by
    intro u' hu'_weak
    let w : Lp V 2 μT := u' - u
    let gw : Lp V 2 μT := weakTimeDerivOfForm hM a hA_meas hA_bd 0 w
    have hw_weak : IsWeakParabolicSol E a 0 0 w := fun v φ hφ_c hφ_d hφ'_c hφT ↦ by
      obtain ⟨Bd, _, hBd⟩ := continuousOn_bound_nonneg hφ'_c
      obtain ⟨Bφ, _, hBφ⟩ := continuousOn_bound_nonneg hφ_c
      have hi1 : ∀ z : Lp V 2 μT, IntervalIntegrable
          (fun s ↦ ⟪E.ι (z s), E.ι v⟫_ℝ * deriv φ s) volume 0 T := fun z ↦
        intervalIntegrable_of_integrableOn_Icc
          ((((Lp.memLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
              (‖E.ι‖ * ‖E.ι v‖ * Bd)).mono'
            (((E.ι.continuous.comp_aestronglyMeasurable
              (Lp.memLp z).aestronglyMeasurable).inner aestronglyMeasurable_const).mul
              (hφ'_c.aestronglyMeasurable measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |⟪E.ι (z s), E.ι v⟫_ℝ * deriv φ s| ≤ _
                rw [abs_mul]
                calc |⟪E.ι (z s), E.ι v⟫_ℝ| * |deriv φ s|
                    ≤ (‖E.ι‖ * ‖z s‖ * ‖E.ι v‖) * Bd :=
                      mul_le_mul ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul_of_nonneg_right (E.ι.le_opNorm _) (norm_nonneg _)))
                        (hBd s hs) (abs_nonneg _) (by positivity)
                  _ = ‖E.ι‖ * ‖E.ι v‖ * Bd * ‖z s‖ := by ring))
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      have hi2 : ∀ z : Lp V 2 μT, IntervalIntegrable (fun s ↦ a s (z s) v * φ s) volume 0 T :=
        fun z ↦ intervalIntegrable_of_integrableOn_Icc
          ((((Lp.memLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.const_mul
              (M * ‖v‖ * Bφ)).mono'
            (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
              (F := ℝ)).continuous.comp_aestronglyMeasurable
              (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
                (F := V →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
                (hA_meas.prodMk (Lp.memLp z).aestronglyMeasurable)).prodMk
                aestronglyMeasurable_const)).mul (hφ_c.aestronglyMeasurable measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |a s (z s) v * φ s| ≤ _
                rw [abs_mul]
                calc |a s (z s) v| * |φ s| ≤ (M * ‖z s‖ * ‖v‖) * Bφ :=
                      mul_le_mul (hA_bd s hs _ _) (hBφ s hs) (abs_nonneg _) (by positivity)
                  _ = M * ‖v‖ * Bφ * ‖z s‖ := by ring))
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      have hL : ∫ s in (0 : ℝ)..T, ⟪E.ι (w s), E.ι v⟫_ℝ * deriv φ s =
          (∫ s in (0 : ℝ)..T, ⟪E.ι (u' s), E.ι v⟫_ℝ * deriv φ s) -
          ∫ s in (0 : ℝ)..T, ⟪E.ι (u s), E.ι v⟫_ℝ * deriv φ s := by
        rw [← intervalIntegral.integral_sub (hi1 u') (hi1 u),
          intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub u' u] with s hs
                                    rw [hs, Pi.sub_apply, map_sub, inner_sub_left, sub_mul])
      have hR : ∫ s in (0 : ℝ)..T, a s (w s) v * φ s =
          (∫ s in (0 : ℝ)..T, a s (u' s) v * φ s) - ∫ s in (0 : ℝ)..T, a s (u s) v * φ s := by
        rw [← intervalIntegral.integral_sub (hi2 u') (hi2 u),
          intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub u' u] with s hs
                                    rw [hs, Pi.sub_apply, map_sub, sub_apply, sub_mul])
      have h0 : ∫ s in (0 : ℝ)..T, ⟪(0 : Lp V 2 μT) s, v⟫_ℝ * φ s = 0 := by
        rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_eq_zero_of_ae (by
          filter_upwards [Lp.coeFn_zero V 2 μT] with s hs
          change ⟪(0 : Lp V 2 μT) s, v⟫_ℝ * φ s = 0
          rw [hs, Pi.zero_apply, inner_zero_left, zero_mul])
      rw [hL, hR, h0, inner_zero_left, mul_zero, add_zero]
      linarith [hu'_weak v φ hφ_c hφ_d hφ'_c hφT, hu_weak v φ hφ_c hφ_d hφ'_c hφT]
    have hgw_weak :=
      (isWeakParabolicSol_iff_hasWeakTimeDerivInit E hT.le hM a hA_meas hA_bd 0 0 w).mp
      hw_weak
    obtain ⟨wt, hwt_c, hwt_0, hwt_ae, hwt_en, _⟩ :=
      lions_magenes_energy_eq E hT 0 w gw hgw_weak
    have h0_eq : ∀ᵐ s ∂μT, ⟪gw s, w s⟫_ℝ = -a s (w s) (w s) := by
      filter_upwards [Lp.coeFn_sub (0 : Lp V 2 μT) (formApplyLp hM a hA_meas hA_bd w),
        Lp.coeFn_zero V 2 μT, formApplyLp_inner_fn hM a hA_meas hA_bd w w] with s hsub hz hA
      change ⟪((0 : Lp V 2 μT) - formApplyLp hM a hA_meas hA_bd w) s, w s⟫_ℝ = _
      rw [hsub, Pi.sub_apply, hz, Pi.zero_apply, zero_sub, inner_neg_left, hA]
    have hgw_int := l2_inner_integrable (Lp.memLp gw).aestronglyMeasurable (lp_sq_integrable gw)
      (Lp.memLp w).aestronglyMeasurable (lp_sq_integrable w)
    have hexp := scalar_exp_ibp hT.le (lam := lam) (φ₀ := 0)
      (h := fun s ↦ 2 * ⟪gw s, w s⟫_ℝ) (φ := fun s ↦ ‖wt s‖ ^ 2)
      (hgw_int.const_mul 2)
      (fun s hs ↦ by
        have := hwt_en 0 ⟨le_rfl, hT.le⟩ s hs
        rw [hwt_0, norm_zero, zero_pow two_ne_zero, sub_zero] at this
        rw [intervalIntegral.integral_const_mul]; linarith)
    have he_c : Continuous (fun s : ℝ ↦ Real.exp (-2 * lam * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    obtain ⟨Be, _, hBe⟩ := continuousOn_bound_nonneg (he_c.continuousOn (s := Icc 0 T))
    have hi_w := intervalIntegrable_of_integrableOn_Icc
      ((lp_sq_integrable w).const_mul Be |>.mono'
        (he_c.aestronglyMeasurable.mul (lp_sq_integrable w).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            change |Real.exp (-2 * lam * s) * ‖w s‖ ^ 2| ≤ Be * ‖w s‖ ^ 2
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (by simpa [abs_of_pos (Real.exp_pos _)] using hBe s hs)
              (sq_nonneg _)))
      ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
    have hi_l : IntervalIntegrable (fun s ↦
        Real.exp (-2 * lam * s) * (2 * ⟪gw s, w s⟫_ℝ - 2 * lam * ‖wt s‖ ^ 2)) volume 0 T :=
      ((intervalIntegrable_of_integrableOn_Icc
          ((hgw_int.const_mul 2).norm.const_mul Be |>.mono'
            (he_c.aestronglyMeasurable.mul (hgw_int.aestronglyMeasurable.const_mul 2))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                change |Real.exp (-2 * lam * s) * (2 * ⟪gw s, w s⟫_ℝ)| ≤ Be * ‖2 * ⟪gw s, w s⟫_ℝ‖
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hBe s hs) (abs_nonneg _)))
          ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩).sub
        (((he_c.continuousOn.mul ((continuousOn_const (c := 2 * lam)).mul
          (hwt_c.norm.pow 2))).mono
          (by rw [uIcc_of_le hT.le])).intervalIntegrable)).congr fun _ _ ↦ by
            dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; ring
    have hle0 : Real.exp (-2 * lam * T) * ‖wt T‖ ^ 2 ≤
        -(α * ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) * ‖w s‖ ^ 2) := by
      rw [show Real.exp (-2 * lam * T) * ‖wt T‖ ^ 2 = ∫ s in (0 : ℝ)..T,
          Real.exp (-2 * lam * s) * (2 * ⟪gw s, w s⟫_ℝ - 2 * lam * ‖wt s‖ ^ 2) by linarith,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hi_l)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hi_w.const_mul α).neg) ?_
      filter_upwards [h0_eq.filter_mono
          (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)),
        hwt_ae.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)),
        ae_restrict_mem measurableSet_Ioc] with s hgs hws hsI
      rw [hgs, hws]
      linarith [mul_le_mul_of_nonneg_left
        (show 2 * -a s (w s) (w s) - 2 * lam * ‖E.ι (w s)‖ ^ 2 ≤ -(α * ‖w s‖ ^ 2)
          by nlinarith [hcoerc s (Ioc_subset_Icc_self hsI) (w s), sq_nonneg ‖w s‖, hα])
        (Real.exp_pos (-2 * lam * s)).le]
    have hzero_int : ∫ s, Real.exp (-2 * lam * s) * ‖w s‖ ^ 2 ∂μT = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact le_antisymm
        (by nlinarith [mul_nonneg (Real.exp_pos (-2 * lam * T)).le (sq_nonneg ‖wt T‖)])
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity)
    have hwae0 := (integral_eq_zero_iff_of_nonneg
      (fun s ↦ mul_nonneg (Real.exp_pos (-2 * lam * s)).le (sq_nonneg ‖w s‖))
      ((integrableOn_Icc_iff_integrableOn_Ioc' (by simp : volume ({0} : Set ℝ) ≠ ∞)).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hi_w))).mp hzero_int
    exact sub_eq_zero.mp <| Lp.ext <| by
      filter_upwards [hwae0, Lp.coeFn_zero V 2 μT] with s hs hz
      rw [hz, Pi.zero_apply]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hs).resolve_left (Real.exp_pos _).ne'))
  exact ⟨u, g, u_tilde, hu_weak, hg_weak, hut_c, hut_0, hut_ae, hen_exact, huniq, hwt_bound,
    weakTimeDerivOfForm_norm_le hM a hA_meas hA_bd f u⟩

omit [TopologicalSpace.SeparableSpace V] in
/-- **Exact Weak-Form Green's Formula / Adjoint Duality** (zero `HasDerivAt`, zero
`ContinuousOn` assumption!): for ANY weak forward solution `(u, u₀, f)` and ANY weak backward
adjoint solution `(ψ, ψ_T, q)`,
`⟪ũ T, ψ_T⟫_H - ⟪u₀, ψ̃ 0⟫_H = ∫₀ᵀ (⟪f r, ψ r⟫ - ⟪q r, u r⟫) dr`.
Adapted from [lionsmagenes1972]; differs from the cited statement in formalization scope. -/
@[main_result, cite lionsmagenes1972 "Volume I, Ch. III, Section 1 (Weak parabolic adjoint duality)"
  (relation := adapted)]
theorem lions_magenes_adjoint_duality (E : EvolutionTriple V H)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hA_bd : ∀ s ∈ Icc 0 T, ∀ u v : V, |a s u v| ≤ M * ‖u‖ * ‖v‖)
    {u₀ ψ_T : H}
    {f q u ψ : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    {u_tilde ψ_tilde : ℝ → H}
    (hu_weak : IsWeakParabolicSol E a u₀ f u)
    (hψ_weak : ∀ (v : V) (φ : ℝ → ℝ),
      ContinuousOn φ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
      ContinuousOn (deriv φ) (Icc 0 T) →
      φ 0 = 0 →
      (∫ s in (0 : ℝ)..T, ⟪E.ι (ψ s), E.ι v⟫_ℝ * deriv φ s) +
        (∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s) =
        φ T * ⟪ψ_T, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s)
    (hut_c : ContinuousOn u_tilde (Icc 0 T)) (hut_0 : u_tilde 0 = u₀)
    (hut_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), u_tilde t = E.ι (u t))
    (hψt_c : ContinuousOn ψ_tilde (Icc 0 T)) (hψt_T : ψ_tilde T = ψ_T)
    (hψt_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ψ_tilde t = E.ι (ψ t)) :
    ⟪u_tilde T, ψ_T⟫_ℝ - ⟪u₀, ψ_tilde 0⟫_ℝ =
      ∫ r in (0 : ℝ)..T, (⟪f r, ψ r⟫_ℝ - ⟪q r, u r⟫_ℝ) := by
  let μT := volume.restrict (Icc (0 : ℝ) T)
  let g_u : Lp V 2 μT := weakTimeDerivOfForm hM a hA_meas hA_bd f u
  let aflip : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun s ↦ (a s).flip
  have haflip_meas : AEStronglyMeasurable aflip μT := by
    let flipL : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
      LinearMap.mkContinuous
        { toFun := ContinuousLinearMap.flip, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 fun B ↦ by
          rw [one_mul]
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦
            ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg x))
              fun y ↦ by
                calc ‖B y x‖ ≤ ‖B y‖ * ‖x‖ := (B y).le_opNorm x
                  _ ≤ (‖B‖ * ‖y‖) * ‖x‖ :=
                    mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg x)
                  _ = ‖B‖ * ‖x‖ * ‖y‖ := by ring
    exact flipL.continuous.comp_aestronglyMeasurable hA_meas
  have haflip_bd : ∀ s ∈ Icc 0 T, ∀ x y : V, |aflip s x y| ≤ M * ‖x‖ * ‖y‖ := fun s hs x y ↦ by
    change |a s y x| ≤ _; simpa [mul_assoc, mul_comm, mul_left_comm] using hA_bd s hs y x
  let g_ψ : Lp V 2 μT := -weakTimeDerivOfForm hM aflip haflip_meas haflip_bd q ψ
  have hgu_w := (isWeakParabolicSol_iff_hasWeakTimeDerivInit E hT.le hM a hA_meas hA_bd u₀ f u).mp
    hu_weak
  have hgψ_w : HasWeakTimeDerivInit E T (ψ_tilde 0) ψ g_ψ := by
    have hrev_mp : MeasurePreserving (fun s : ℝ ↦ T - s) μT μT := by
      have hm : Measurable (fun s : ℝ ↦ T - s) := measurable_const.sub measurable_id
      refine ⟨hm, ?_⟩
      ext s hs
      have hpre : (fun x : ℝ ↦ T - x) ⁻¹' Icc 0 T = Icc 0 T := by
        ext x; simp only [Set.mem_preimage, Set.mem_Icc]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
        show (fun x : ℝ ↦ T - x) ⁻¹' s ∩ Icc 0 T = (fun x : ℝ ↦ T - x) ⁻¹' (s ∩ Icc 0 T) by
          rw [Set.preimage_inter, hpre],
        ← Measure.map_apply hm (hs.inter measurableSet_Icc),
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).map_eq]
    let ψ_rev : Lp V 2 μT := ((Lp.memLp ψ).comp_measurePreserving hrev_mp).toLp (ψ ∘ fun s ↦ T - s)
    let q_rev : Lp V 2 μT := ((Lp.memLp q).comp_measurePreserving hrev_mp).toLp (q ∘ fun s ↦ T - s)
    let astar : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun s ↦ aflip (T - s)
    have hastar_m : AEStronglyMeasurable astar μT :=
      haflip_meas.comp_quasiMeasurePreserving hrev_mp.quasiMeasurePreserving
    have hastar_bd : ∀ s ∈ Icc 0 T, ∀ x y : V, |astar s x y| ≤ M * ‖x‖ * ‖y‖ := fun s hs x y ↦
      haflip_bd (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x y
    have hrev_sol : IsWeakParabolicSol E astar ψ_T q_rev ψ_rev := by
      intro v χ hχ_c hχ_d hχ'_c hχT
      let φ : ℝ → ℝ := fun s ↦ χ (T - s)
      have hφ_d : ∀ s ∈ Icc 0 T, HasDerivAt φ (-deriv χ (T - s)) s := fun s hs ↦
        ((hχ_d (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
          ((hasDerivAt_const s T).sub (hasDerivAt_id' s))).congr_deriv (by ring)
      have hφ'_eq : ∀ s ∈ Icc 0 T, deriv φ s = -deriv χ (T - s) := fun s hs ↦ (hφ_d s hs).deriv
      have hw := hψ_weak v φ
        (hχ_c.comp (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2], by change T - s ≤ T; linarith [hs.1]⟩)
        (fun s hs ↦ by rw [hφ'_eq s hs]; exact hφ_d s hs)
        (((hχ'_c.comp (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ ⟨by change 0 ≤ T - s; linarith [hs.2],
            by change T - s ≤ T; linarith [hs.1]⟩).neg).congr fun s hs ↦ hφ'_eq s hs)
        (by simp [φ, hχT])
      have hs1 : ∫ s in (0 : ℝ)..T, ⟪E.ι (ψ_rev s), E.ι v⟫_ℝ * deriv χ s =
          -(∫ s in (0 : ℝ)..T, ⟪E.ι (ψ s), E.ι v⟫_ℝ * deriv φ s) := by
        rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          show ∫ s, ⟪E.ι (ψ_rev s), E.ι v⟫_ℝ * deriv χ s ∂μT =
            ∫ s, ⟪E.ι (ψ (T - s)), E.ι v⟫_ℝ * deriv χ s ∂μT from
              integral_congr_ae (by
                filter_upwards [MemLp.coeFn_toLp
                  ((Lp.memLp ψ).comp_measurePreserving hrev_mp)] with s hs
                dsimp only [ψ_rev]; rw [hs]; rfl),
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
          ← intervalIntegral.integral_neg]
        have hcv := intervalIntegral.integral_comp_sub_left
          (f := fun r ↦ -(⟪E.ι (ψ r), E.ι v⟫_ℝ * deriv φ r)) (a := 0) (b := T) T
        rw [show T - T = 0 by ring, sub_zero] at hcv; rw [← hcv]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs
          rw [hφ'_eq (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]; ring
      have hs2 : ∫ s in (0 : ℝ)..T, astar s (ψ_rev s) v * χ s =
          ∫ s in (0 : ℝ)..T, a s v (ψ s) * φ s := by
        rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          show ∫ s, astar s (ψ_rev s) v * χ s ∂μT =
            ∫ s, astar s (ψ (T - s)) v * χ s ∂μT from
              integral_congr_ae (by
                filter_upwards [MemLp.coeFn_toLp
                  ((Lp.memLp ψ).comp_measurePreserving hrev_mp)] with s hs
                dsimp only [ψ_rev]; rw [hs]; rfl),
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
        have hcv := intervalIntegral.integral_comp_sub_left
          (f := fun r ↦ a r v (ψ r) * φ r) (a := 0) (b := T) T
        rw [show T - T = 0 by ring, sub_zero] at hcv; rw [← hcv]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp [astar, aflip, φ, sub_sub_cancel]
      have hs3 : ∫ s in (0 : ℝ)..T, ⟪q_rev s, v⟫_ℝ * χ s =
          ∫ s in (0 : ℝ)..T, ⟪q s, v⟫_ℝ * φ s := by
        rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          show ∫ s, ⟪q_rev s, v⟫_ℝ * χ s ∂μT =
            ∫ s, ⟪q (T - s), v⟫_ℝ * χ s ∂μT from
              integral_congr_ae (by
                filter_upwards [MemLp.coeFn_toLp
                  ((Lp.memLp q).comp_measurePreserving hrev_mp)] with s hs
                dsimp only [q_rev]; rw [hs]; rfl),
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
        have hcv := intervalIntegral.integral_comp_sub_left
          (f := fun r ↦ ⟪q r, v⟫_ℝ * φ r) (a := 0) (b := T) T
        rw [show T - T = 0 by ring, sub_zero] at hcv; rw [← hcv]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp [φ, sub_sub_cancel]
      rw [hs1, hs2, hs3, neg_neg, show χ 0 = φ T by simp [φ]]; exact hw
    have hrev_w := (isWeakParabolicSol_iff_hasWeakTimeDerivInit E hT.le hM astar hastar_m
      hastar_bd ψ_T q_rev ψ_rev).mp hrev_sol
    obtain ⟨p_tilde, hpt_c, _, hpt_ae, _, hpt_ftc⟩ :=
      lions_magenes_energy_eq E hT ψ_T ψ_rev
        (weakTimeDerivOfForm hM astar hastar_m hastar_bd q_rev ψ_rev) hrev_w
    have hpt_eq : ∀ s ∈ Icc 0 T, p_tilde (T - s) = ψ_tilde s :=
      continuousOn_eq_of_ae_eq hT
        (hpt_c.comp (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ ⟨by change 0 ≤ T - r; linarith [hr.2], by change T - r ≤ T; linarith [hr.1]⟩)
        hψt_c
        (by filter_upwards [hrev_mp.quasiMeasurePreserving.ae hpt_ae,
              hrev_mp.quasiMeasurePreserving.ae
                (MemLp.coeFn_toLp ((Lp.memLp ψ).comp_measurePreserving hrev_mp)),
              hψt_ae] with r h1 h2 h3
            change p_tilde (T - r) = E.ι (ψ_rev (T - r)) at h1
            change ψ_rev (T - r) = ψ (T - (T - r)) at h2
            rw [h1, h2, sub_sub_cancel, h3])
    have hpT : p_tilde T = ψ_tilde 0 := by simpa using hpt_eq 0 ⟨le_rfl, hT.le⟩
    intro v φ hφ_c hφ_d hφ'_c hφT
    have hψ_w_int : ∀ s ∈ Icc 0 T,
        ⟪ψ_tilde s, E.ι v⟫_ℝ = ⟪ψ_tilde 0, E.ι v⟫_ℝ + ∫ r in (0 : ℝ)..s, ⟪g_ψ r, v⟫_ℝ :=
      fun s hs ↦ by
        have hft := hpt_ftc (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ T ⟨hT.le, le_rfl⟩ v
        rw [hpT, hpt_eq s hs] at hft
        have hcongr : ∫ r in (T - s)..T,
              ⟪weakTimeDerivOfForm hM astar hastar_m hastar_bd q_rev ψ_rev r, v⟫_ℝ =
            -(∫ r in (0 : ℝ)..s, ⟪g_ψ r, v⟫_ℝ) := by
          have hcv := intervalIntegral.integral_comp_sub_left
            (f := fun r ↦ ⟪g_ψ r, v⟫_ℝ) (a := T - s) (b := T) T
          rw [show T - T = 0 by ring, show T - (T - s) = s by ring] at hcv
          rw [← hcv, ← intervalIntegral.integral_neg,
            intervalIntegral.integral_of_le (by linarith [hs.1] : T - s ≤ T),
            intervalIntegral.integral_of_le (by linarith [hs.1] : T - s ≤ T)]
          have hsub : Ioc (T - s) T ⊆ Icc 0 T :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith [hs.2] : 0 ≤ T - s) le_rfl)
          refine integral_congr_ae ?_
          filter_upwards
            [(weakTimeDerivOfForm_inner hM astar hastar_m hastar_bd q_rev ψ_rev v).filter_mono
                (ae_mono (Measure.restrict_mono hsub le_rfl)),
              (hrev_mp.quasiMeasurePreserving.ae
                (weakTimeDerivOfForm_inner hM aflip haflip_meas haflip_bd q ψ v)).filter_mono
                  (ae_mono (Measure.restrict_mono hsub le_rfl)),
              (MemLp.coeFn_toLp ((Lp.memLp q).comp_measurePreserving hrev_mp)).filter_mono
                (ae_mono (Measure.restrict_mono hsub le_rfl)),
              (MemLp.coeFn_toLp ((Lp.memLp ψ).comp_measurePreserving hrev_mp)).filter_mono
                (ae_mono (Measure.restrict_mono hsub le_rfl)),
              (hrev_mp.quasiMeasurePreserving.ae
                (Lp.coeFn_neg (weakTimeDerivOfForm hM aflip haflip_meas haflip_bd q ψ))).filter_mono
                  (ae_mono (Measure.restrict_mono hsub le_rfl))]
            with r h1 h2 h3 h4 h5
          rw [h1]
          dsimp only [q_rev, ψ_rev]
          rw [h3, h4]
          change _ = -⟪(-weakTimeDerivOfForm hM aflip haflip_meas haflip_bd q ψ) (T - r), v⟫_ℝ
          rw [h5, Pi.neg_apply, inner_neg_left, neg_neg, h2]
          rfl
        rw [hcongr] at hft; linarith
    have hgv_int : IntegrableOn (fun r ↦ ⟪g_ψ r, v⟫_ℝ) (Icc 0 T) volume :=
      ((innerSL ℝ v).integrable_comp ((Lp.memLp g_ψ).integrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))).congr (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    have hibp := scalar_ibp_of_integral hT.le (α₀ := ⟪ψ_tilde 0, E.ι v⟫_ℝ) hgv_int hφ_d hφ'_c hφT
    have hL_eq : ∫ s in (0 : ℝ)..T, ⟪E.ι (ψ s), E.ι v⟫_ℝ * deriv φ s =
        ∫ s in (0 : ℝ)..T, (⟪ψ_tilde 0, E.ι v⟫_ℝ + ∫ r in (0 : ℝ)..s, ⟪g_ψ r, v⟫_ℝ) *
          deriv φ s := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (by
        filter_upwards [hψt_ae, ae_restrict_mem measurableSet_Icc] with s hs hsI
        rw [← hs, hψ_w_int s hsI])
    rw [hL_eq]; exact hibp
  have hibp := lions_magenes_ibp E hT hgu_w hgψ_w hut_ae hψt_ae hut_c hψt_c
    0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩
  rw [hut_0, hψt_T] at hibp
  rw [hibp, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hgu_pt : ∀ᵐ r ∂μT, ⟪g_u r, ψ r⟫_ℝ = ⟪f r, ψ r⟫_ℝ - a r (u r) (ψ r) := by
    filter_upwards [Lp.coeFn_sub f (formApplyLp hM a hA_meas hA_bd u),
      formApplyLp_inner_fn hM a hA_meas hA_bd u ψ] with r hsub hA
    change ⟪(f - formApplyLp hM a hA_meas hA_bd u) r, ψ r⟫_ℝ = _
    rw [hsub, Pi.sub_apply, inner_sub_left, hA]
  have hgψ_pt : ∀ᵐ r ∂μT, ⟪g_ψ r, u r⟫_ℝ = a r (u r) (ψ r) - ⟪q r, u r⟫_ℝ := by
    filter_upwards [Lp.coeFn_neg (weakTimeDerivOfForm hM aflip haflip_meas haflip_bd q ψ),
      Lp.coeFn_sub q (formApplyLp hM aflip haflip_meas haflip_bd ψ),
      formApplyLp_inner_fn hM aflip haflip_meas haflip_bd ψ u] with r hneg hsub hA
    change ⟪(-weakTimeDerivOfForm hM aflip haflip_meas haflip_bd q ψ) r, u r⟫_ℝ = _
    rw [hneg, Pi.neg_apply, inner_neg_left]
    change -⟪(q - formApplyLp hM aflip haflip_meas haflip_bd ψ) r, u r⟫_ℝ = _
    rw [hsub, Pi.sub_apply, inner_sub_left, hA]
    change -(⟪q r, u r⟫_ℝ - a r (u r) (ψ r)) = _; ring
  exact integral_congr_ae (by filter_upwards [hgu_pt, hgψ_pt] with r h1 h2; rw [h1, h2]; ring)

end FullWellPosedness

end OptimizationDynamics.PDE.Parabolic.LionsMagenesComplete
