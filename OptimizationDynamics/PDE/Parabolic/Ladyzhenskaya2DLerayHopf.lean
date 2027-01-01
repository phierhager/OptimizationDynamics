/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Foundations.Analysis.AubinLions
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev
public import OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
public import OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
public import OptimizationDynamics.PDE.Parabolic.NavierStokesEvolution
public import OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional 2D Ladyzhenskaya Inequality on `H₀¹(Ω)` and Leray–Hopf Weak Solutions

Upgrades `Ladyzhenskaya2DLerayHopf` from `C¹` rectangles and compactness-only extraction to the
full Sobolev `H₀¹(Ω)` Ladyzhenskaya inequality (exact constant `2`) and genuine weak Navier–Stokes
solution identification (Temam 1997, Ch. III, Thm. 3.1 & Lemma 3.3):

1. **1D Agmon / Gagliardo–Nirenberg inequalities**:
   - `sup_sq_le_two_l2_deriv_1d` and `sup_sq_le_general_1d` (`C¹` versions);
   - `sup_sq_le_two_l2_deriv_1d_w12`: weak-derivative `W^{1,2}(a, b)` version for
     `f(x) = ∫_a^x g(s) ds` with `g ∈ L²(a, b)`.
2. **2D Ladyzhenskaya inequality (exact constant `2`)**:
   - `ladyzhenskaya_2d_dirichlet_box`: `C¹` version on `[a₁, b₁] × [a₂, b₂]`;
   - `ladyzhenskaya_2d_c1c_box`: compactly supported `C_c¹(Ω)` version on a 2D box;
   - `ladyzhenskaya_2d_boxH1Zero`: **full `H₀¹(Ω)` (`BoxH1Zero a b`)** version via density of
     `C_c¹(Ω)` (`denseRange_embedC1cH1Zero`) and Fatou's lemma, proving both `u ∈ L⁴(Ω)` and
     `∫_Ω u⁴ ≤ 2 ‖u‖_{L²}² (‖∂₀ u‖_{L²}² + ‖∂₁ u‖_{L²}²)`;
   - `ladyzhenskaya_2d_H1Zero_open`: **universal `H₀¹(Ω)` inequality on ANY open set `Ω ⊆ ℝ²`**
     (bounded or unbounded!) with the exact same constant `2`;
   - `ladyzhenskaya_2d_convection_bound_open`: exact trilinear 2D convection estimate
     `∫_Ω |u · gv · w| ≤ √2 √(‖u‖₂ ‖∇u‖₂) ‖gv‖₂ √(‖w‖₂ ‖∇w‖₂)` via Hölder `L⁴ × L² × L⁴`.
3. **2D Leray–Hopf Galerkin compactness & weak-solution identification**:
   - `galerkin_ns_uniform_energy_bounds` & `ns_2d_leray_hopf_compactness`: strong `L²(0, T; H)`
     subsequence via `AubinLions.aubin_lions_lp`;
   - `ns_2d_leray_hopf_weak_sol_of_galerkin`: identifies the limit `u_lim ∈ L²(0, T; V)` with
     `E.ι ∘ u_lim =ᵐ w`, passes to the limit in the weak 2D Navier–Stokes equation for all
     `v ∈ V` and `φ ∈ C¹([0, T])` with `φ T = 0`, verifies the uniform `L^∞(0, T; H)` bound,
     proves the sharp Leray–Hopf energy inequality via weak l.s.c., and constructs the
     `L²(0, T; V*)` weak time derivative!

## References

* [temam1997]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

set_option linter.style.longFile 2100

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal
open OptimizationDynamics
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution
open OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D

namespace OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf

/-! ### Section 1: 1D Agmon / Gagliardo–Nirenberg (`C¹` and `W^{1,2}`) -/

section OneDimAgmon

/-- Elementary Cauchy–Schwarz inequality for continuous real functions on `[a, b]`. -/
lemma intervalIntegral_abs_mul_le_sqrt {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ s in a..b, |f s * g s| ≤
      Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2)) := by
  have hi_f2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b :=
    ((hf.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hi_g2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
    ((hg.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hi_fg : IntervalIntegrable (fun s ↦ |f s * g s|) volume a b :=
    (((hf.mul hg).abs).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  set A : ℝ := ∫ s in a..b, f s ^ 2
  set B : ℝ := ∫ s in a..b, g s ^ 2
  set C : ℝ := ∫ s in a..b, |f s * g s|
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun s _ ↦ abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (t * |f s| - |g s|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (t * |f s| - |g s|) ^ 2) =
        fun s ↦ t ^ 2 * f s ^ 2 - 2 * t * |f s * g s| + g s ^ 2 := by
      ext s
      have : (|f s| : ℝ) ^ 2 = f s ^ 2 := sq_abs _
      have : (|g s| : ℝ) ^ 2 = g s ^ 2 := sq_abs _
      rw [abs_mul]; nlinarith
    rw [hexp, intervalIntegral.integral_add
        ((hi_f2.const_mul (t ^ 2)).sub (hi_fg.const_mul (2 * t))) hi_g2,
      intervalIntegral.integral_sub (hi_f2.const_mul (t ^ 2)) (hi_fg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hcs : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hC_pos : 0 < C := by
        by_contra hle; push Not at hle; have : C = 0 := le_antisymm hle hC_nn; rw [this] at hgt
        simp at hgt
      have := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at this
      have hrew : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have := hquad (C / A)
      have hmul : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      nlinarith [mul_nonneg hA_pos.le this]
  exact (Real.le_sqrt hC_nn (mul_nonneg hA_nn hB_nn)).mpr hcs

/-- **Unconditional 1D Agmon / Gagliardo–Nirenberg inequality (Dirichlet endpoint `f a = 0`)**:
for any `C¹` function `f` on `[a, b]` with `f a = 0`,
`(f x)² ≤ 2 √((∫_a^b f²) (∫_a^b f'²))` for every `x ∈ [a, b]`. -/
theorem sup_sq_le_two_l2_deriv_1d {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ}
    (hf_d : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf'_c : ContinuousOn f' (Icc a b))
    (hfa : f a = 0) :
    ∀ x ∈ Icc a b,
      f x ^ 2 ≤ 2 * Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, f' s ^ 2)) := by
  have hf_c : ContinuousOn f (Icc a b) := fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt
  intro x hx
  have hsq_d : ∀ s ∈ uIcc a x, HasDerivAt (fun r ↦ f r ^ 2) (2 * (f s * f' s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hx.1] at hs
    have hd := (hf_d s ⟨hs.1, hs.2.trans hx.2⟩).pow 2
    exact hd.congr_deriv (by ring)
  have hi_ff' : IntervalIntegrable (fun s ↦ 2 * (f s * f' s)) volume a x :=
    ((continuousOn_const.mul (hf_c.mul hf'_c)).mono (by
      rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d hi_ff'
  rw [hfa, zero_pow two_ne_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hle_abs : ∫ s in a..x, f s * f' s ≤ ∫ s in a..b, |f s * f' s| := by
    have h1 : ∫ s in a..x, f s * f' s ≤ ∫ s in a..x, |f s * f' s| :=
      intervalIntegral.integral_mono_on hx.1
        (((hf_c.mul hf'_c).mono (by
          rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        ((((hf_c.mul hf'_c).abs).mono (by
          rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        (fun s _ ↦ le_abs_self _)
    have h2 : ∫ s in a..x, |f s * f' s| ≤ ∫ s in a..b, |f s * f' s| := by
      have hi1 : IntervalIntegrable (fun s ↦ |f s * f' s|) volume a x :=
        ((((hf_c.mul hf'_c).abs).mono (by
          rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
      have hi2 : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x b :=
        ((((hf_c.mul hf'_c).abs).mono (by
          rw [Set.uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn : 0 ≤ ∫ s in x..b, |f s * f' s| :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
      linarith
    exact h1.trans h2
  have hcs := intervalIntegral_abs_mul_le_sqrt hab hf_c hf'_c
  linarith

/-- **Unconditional 1D Agmon inequality for Sobolev `W^{1,2}(a, b)` functions with `f(a) = 0`**:
for any `g ∈ L²(a, b)` and `f(x) = ∫_a^x g(s) ds`,
`(f x)² ≤ 2 √((∫_a^b f²) (∫_a^b g²))` for every `x ∈ [a, b]`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem sup_sq_le_two_l2_deriv_1d_w12 {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    let f : ℝ → ℝ := fun x ↦ ∫ s in a..x, g s
    ∀ x ∈ Icc a b,
      f x ^ 2 ≤ 2 * Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2)) := by
  intro f x hx
  have hmp : MeasurePreserving (fun s : ℝ ↦ a + s)
      (volume.restrict (Icc 0 (b - a))) (volume.restrict (Icc a b)) := by
    have hm := measurePreserving_add_left (volume : Measure ℝ) a
    have hpre : (fun s : ℝ ↦ a + s) ⁻¹' Icc a b = Icc 0 (b - a) := by
      ext s; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hadd_m : Measurable (fun s : ℝ ↦ a + s) := measurable_const.add measurable_id
    refine ⟨hadd_m, ?_⟩
    ext S hS
    rw [Measure.map_apply hadd_m hS,
      Measure.restrict_apply (hS.preimage hadd_m),
      Measure.restrict_apply hS,
      show (fun s : ℝ ↦ a + s) ⁻¹' S ∩ Icc 0 (b - a) =
        (fun s : ℝ ↦ a + s) ⁻¹' (S ∩ Icc a b) by rw [preimage_inter, hpre],
      ← Measure.map_apply hadd_m (hS.inter measurableSet_Icc),
      hm.map_eq]
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Icc 0 (b - a))) := ⟨by simp⟩
  let gs : ℝ → ℝ := fun s ↦ g (a + s)
  have hgs_mem : MemLp gs 2 (volume.restrict (Icc 0 (b - a))) := hg.comp_measurePreserving hmp
  have hgs_int : IntegrableOn gs (Icc 0 (b - a)) volume :=
    hgs_mem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hboch := bochner_norm_sq_sub (E := ℝ) (T := b - a) (h := gs) (c₀ := 0) hgs_int
    (x - a) ⟨sub_nonneg.mpr hx.1, sub_le_sub_right hx.2 a⟩
  have hshift_f : ∀ r : ℝ, ∫ s in (0 : ℝ)..r, gs s = f (a + r) := fun r ↦ by
    dsimp only [gs, f]
    have := intervalIntegral.integral_comp_add_left (f := g) (a := 0) (b := r) a
    simpa only [add_zero] using this
  have hnorm_eq : ∀ r : ℝ, ‖(0 : ℝ) + ∫ s in (0 : ℝ)..r, gs s‖ ^ 2 = f (a + r) ^ 2 := fun r ↦ by
    rw [zero_add, Real.norm_eq_abs, sq_abs, hshift_f]
  rw [hnorm_eq (x - a), show a + (x - a) = x by ring, norm_zero, zero_pow two_ne_zero, sub_zero]
    at hboch
  have hfx : f x ^ 2 = 2 * ∫ s in (0 : ℝ)..(x - a), gs s * f (a + s) := by
    rw [hboch]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only
    rw [zero_add, hshift_f, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; ring
  have hg2 : IntegrableOn (fun s ↦ g s ^ 2) (Icc a b) volume :=
    (hg.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
      (Eventually.of_forall fun s ↦ by
        dsimp only
        rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs])
  have hf_cont : ContinuousOn f (Icc a b) := by
    have hg1 : IntegrableOn g (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (intervalIntegral.continuousOn_primitive_interval hg1).mono (by rw [uIcc_of_le hab])
  have hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Icc a b) volume :=
    (hf_cont.pow 2).integrableOn_Icc
  have hfg_int : IntegrableOn (fun s ↦ |f s * g s|) (Icc a b) volume :=
    ((hf2.add hg2).const_mul (1 / 2)).mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((hf_cont.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f s| - |g s|), sq_abs (f s), sq_abs (g s)])
  have hle_abs : ∫ s in (0 : ℝ)..(x - a), gs s * f (a + s) ≤ ∫ s in Icc a b, |f s * g s| := by
    have h1 : ∫ s in (0 : ℝ)..(x - a), gs s * f (a + s) = ∫ s in a..x, f s * g s := by
      have := intervalIntegral.integral_comp_add_left (f := fun s ↦ f s * g s) (a := 0)
        (b := x - a) a
      rw [add_zero, add_sub_cancel] at this
      rw [← this]; exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [gs]; ring
    rw [h1, intervalIntegral.integral_of_le hx.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    calc ∫ s in Icc a x, f s * g s
        ≤ ∫ s in Icc a x, |f s * g s| :=
          integral_mono_ae
            ((IntegrableOn.mono_set hfg_int (Icc_subset_Icc le_rfl hx.2)).mono'
              (((hf_cont.mono (Icc_subset_Icc le_rfl hx.2)).aestronglyMeasurable
                measurableSet_Icc).mul
                (hg.aestronglyMeasurable.mono_set (Icc_subset_Icc le_rfl hx.2)))
              (Eventually.of_forall fun s ↦ le_rfl))
            (IntegrableOn.mono_set hfg_int (Icc_subset_Icc le_rfl hx.2))
            (Eventually.of_forall fun s ↦ le_abs_self _)
      _ ≤ ∫ s in Icc a b, |f s * g s| :=
          setIntegral_mono_set hfg_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Icc_subset_Icc le_rfl hx.2).eventuallyLE
  have hcs : ∫ s in Icc a b, |f s * g s| ≤
      Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2)) := by
    set A := ∫ s in Icc a b, f s ^ 2
    set B := ∫ s in Icc a b, g s ^ 2
    set C := ∫ s in Icc a b, |f s * g s|
    have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    have hC : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
    have hq : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := fun r ↦ by
      have hnn : 0 ≤ ∫ s in Icc a b, (r * |f s| - |g s|) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun s ↦ (r * |f s| - |g s|) ^ 2) =
          fun s ↦ r ^ 2 * f s ^ 2 - 2 * r * |f s * g s| + g s ^ 2 := by
        ext s; rw [abs_mul]; nlinarith [sq_abs (f s), sq_abs (g s)]
      rw [hexp,
        integral_add (f := fun s ↦ r ^ 2 * f s ^ 2 - 2 * r * |f s * g s|)
          (g := fun s ↦ g s ^ 2) ((hf2.const_mul (r ^ 2)).sub (hfg_int.const_mul (2 * r))) hg2,
        integral_sub (f := fun s ↦ r ^ 2 * f s ^ 2)
          (g := fun s ↦ 2 * r * |f s * g s|) (hf2.const_mul (r ^ 2)) (hfg_int.const_mul (2 * r)),
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hsq : C ^ 2 ≤ A * B := by
      by_cases hA0 : A = 0
      · by_contra hgt; push Not at hgt; rw [hA0, zero_mul] at hgt
        have hC_pos : 0 < C := by
          by_contra hle; push Not at hle; rw [le_antisymm hle hC] at hgt; simp at hgt
        have := hq ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at this
        have hr : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
        linarith
      · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have := hq (C / A)
        have hr : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
          field_simp [hA_pos.ne']; ring
        nlinarith [mul_nonneg hA_pos.le this]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (Real.le_sqrt hC (mul_nonneg hA hB)).mpr hsq
  linarith

/-- **Unconditional 1D Agmon inequality (no boundary condition — covers periodic `𝕋²`)**. -/
theorem sup_sq_le_general_1d {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ}
    (hf_d : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf'_c : ContinuousOn f' (Icc a b)) :
    ∀ x ∈ Icc a b,
      f x ^ 2 ≤ (b - a)⁻¹ * (∫ s in a..b, f s ^ 2) +
        2 * Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, f' s ^ 2)) := by
  have hf_c : ContinuousOn f (Icc a b) := fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) (hf_c.pow 2)
  have hmin_bd : f x₀ ^ 2 ≤ (b - a)⁻¹ * ∫ s in a..b, f s ^ 2 := by
    have hconst : ∫ _s in a..b, f x₀ ^ 2 = (b - a) * f x₀ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hm : ∫ _s in a..b, f x₀ ^ 2 ≤ ∫ s in a..b, f s ^ 2 :=
      intervalIntegral.integral_mono_on hab.le
        intervalIntegrable_const
        (((hf_c.pow 2).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable)
        fun s hs ↦ hmin hs
    rw [hconst] at hm
    have hba : 0 < b - a := sub_pos.mpr hab
    have := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hba.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at this
  intro x hx
  have hstep : f x ^ 2 - f x₀ ^ 2 ≤ 2 * ∫ s in a..b, |f s * f' s| := by
    rcases le_total x₀ x with h | h
    · have hsq_d : ∀ s ∈ uIcc x₀ x, HasDerivAt (fun r ↦ f r ^ 2) (2 * (f s * f' s)) s :=
        fun s hs ↦ by
          rw [Set.uIcc_of_le h] at hs
          exact ((hf_d s ⟨hx₀.1.trans hs.1, hs.2.trans hx.2⟩).pow 2).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun s ↦ 2 * (f s * f' s)) volume x₀ x :=
        ((continuousOn_const.mul (hf_c.mul hf'_c)).mono (by
          rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d hi
      rw [intervalIntegral.integral_const_mul] at hftc
      have habs : ∫ s in x₀..x, f s * f' s ≤ ∫ s in a..b, |f s * f' s| := by
        have h1 : ∫ s in x₀..x, f s * f' s ≤ ∫ s in x₀..x, |f s * f' s| :=
          intervalIntegral.integral_mono_on h
            (((hf_c.mul hf'_c).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable)
            ((((hf_c.mul hf'_c).abs).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable)
            fun s _ ↦ le_abs_self _
        have hiL : IntervalIntegrable (fun s ↦ |f s * f' s|) volume a x₀ :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx₀.1]; exact Icc_subset_Icc le_rfl hx₀.2)).intervalIntegrable)
        have hiM : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x₀ x :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable)
        have hiR : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x b :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable)
        have hsum1 := intervalIntegral.integral_add_adjacent_intervals hiL hiM
        have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR
        have hnnL : 0 ≤ ∫ s in a..x₀, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx₀.1 fun _ _ ↦ abs_nonneg _
        have hnnR : 0 ≤ ∫ s in x..b, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
        linarith
      linarith
    · have hsq_d : ∀ s ∈ uIcc x x₀, HasDerivAt (fun r ↦ f r ^ 2) (2 * (f s * f' s)) s :=
        fun s hs ↦ by
          rw [Set.uIcc_of_le h] at hs
          exact ((hf_d s ⟨hx.1.trans hs.1, hs.2.trans hx₀.2⟩).pow 2).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun s ↦ 2 * (f s * f' s)) volume x x₀ :=
        ((continuousOn_const.mul (hf_c.mul hf'_c)).mono (by
          rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d hi
      rw [intervalIntegral.integral_const_mul] at hftc
      have habs : -(∫ s in x..x₀, f s * f' s) ≤ ∫ s in a..b, |f s * f' s| := by
        have h1 : -(∫ s in x..x₀, f s * f' s) ≤ ∫ s in x..x₀, |f s * f' s| := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_mono_on h
            ((((hf_c.mul hf'_c).neg).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable)
            ((((hf_c.mul hf'_c).abs).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable)
            fun s _ ↦ neg_le_abs _
        have hiL : IntervalIntegrable (fun s ↦ |f s * f' s|) volume a x :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        have hiM : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x x₀ :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable)
        have hiR : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x₀ b :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx₀.2]; exact Icc_subset_Icc hx₀.1 le_rfl)).intervalIntegrable)
        have hsum1 := intervalIntegral.integral_add_adjacent_intervals hiL hiM
        have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR
        have hnnL : 0 ≤ ∫ s in a..x, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
        have hnnR : 0 ≤ ∫ s in x₀..b, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx₀.2 fun _ _ ↦ abs_nonneg _
        linarith
      linarith
  have hcs := intervalIntegral_abs_mul_le_sqrt hab.le hf_c hf'_c
  linarith

end OneDimAgmon

/-! ### Section 2: 2D Ladyzhenskaya inequality (`C¹`, `BoxH1Zero`, and arbitrary open `Ω ⊆ ℝ²`) -/

section Ladyzhenskaya2D

/-- **Unconditional 2D Ladyzhenskaya inequality on `[a₁, b₁] × [a₂, b₂]` (exact constant `2`)**
for `C¹` functions vanishing on `{x = a₁} ∪ {y = a₂}`. -/
theorem ladyzhenskaya_2d_dirichlet_box {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u ux uy : ℝ → ℝ → ℝ}
    (hux_d : ∀ y ∈ Icc a₂ b₂, ∀ x ∈ Icc a₁ b₁, HasDerivAt (fun s ↦ u s y) (ux x y) x)
    (huy_d : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, HasDerivAt (fun s ↦ u x s) (uy x y) y)
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hux_c : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (huy_c : ContinuousOn (fun p : ℝ × ℝ ↦ uy p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hbc_x : ∀ y ∈ Icc a₂ b₂, u a₁ y = 0)
    (hbc_y : ∀ x ∈ Icc a₁ b₁, u x a₂ = 0) :
    ∫ y in a₂..b₂, (∫ x in a₁..b₁, u x y ^ 4) ≤
      2 * (∫ y in a₂..b₂, ∫ x in a₁..b₁, u x y ^ 2) *
        ((∫ y in a₂..b₂, ∫ x in a₁..b₁, ux x y ^ 2) +
         (∫ x in a₁..b₁, ∫ y in a₂..b₂, uy x y ^ 2)) := by
  let A₁ : ℝ → ℝ := fun y ↦ ∫ x in a₁..b₁, u x y ^ 2
  let B₁ : ℝ → ℝ := fun y ↦ ∫ x in a₁..b₁, ux x y ^ 2
  let A₂ : ℝ → ℝ := fun x ↦ ∫ y in a₂..b₂, u x y ^ 2
  let B₂ : ℝ → ℝ := fun x ↦ ∫ y in a₂..b₂, uy x y ^ 2
  let f₁ : ℝ → ℝ := fun y ↦ Real.sqrt (A₁ y)
  let g₁ : ℝ → ℝ := fun y ↦ Real.sqrt (B₁ y)
  let f₂ : ℝ → ℝ := fun x ↦ Real.sqrt (A₂ x)
  let g₂ : ℝ → ℝ := fun x ↦ Real.sqrt (B₂ x)
  have hcont_int_x : ∀ {φ : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) →
      ContinuousOn (fun y ↦ ∫ x in a₁..b₁, φ x y) (Icc a₂ b₂) := fun {φ} hφ ↦ by
    have hcomp : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ
    have hrew : (fun y ↦ ∫ x in a₁..b₁, φ x y) = fun y ↦ ∫ x in Ioc a₁ b₁, φ x y := by
      ext y; exact intervalIntegral.integral_of_le h₁
    rw [hrew]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · intro y hy
      exact ((hφ.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hy⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hM (x, y) ⟨Ioc_subset_Icc_self hx, hy⟩
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hφ.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨Ioc_subset_Icc_self hx, hy⟩
  have hcont_int_y : ∀ {φ : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) →
      ContinuousOn (fun x ↦ ∫ y in a₂..b₂, φ x y) (Icc a₁ b₁) := fun {φ} hφ ↦ by
    have hcomp : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ
    have hrew : (fun x ↦ ∫ y in a₂..b₂, φ x y) = fun x ↦ ∫ y in Ioc a₂ b₂, φ x y := by
      ext x; exact intervalIntegral.integral_of_le h₂
    rw [hrew]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · intro x hx
      exact ((hφ.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨hx, hy⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hM (x, y) ⟨hx, Ioc_subset_Icc_self hy⟩
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hφ.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hy⟩
  have hA₁_c : ContinuousOn A₁ (Icc a₂ b₂) := hcont_int_x (hu_c.pow 2)
  have hB₁_c : ContinuousOn B₁ (Icc a₂ b₂) := hcont_int_x (hux_c.pow 2)
  have hA₂_c : ContinuousOn A₂ (Icc a₁ b₁) := hcont_int_y (hu_c.pow 2)
  have hB₂_c : ContinuousOn B₂ (Icc a₁ b₁) := hcont_int_y (huy_c.pow 2)
  have hf₁_c : ContinuousOn f₁ (Icc a₂ b₂) := Real.continuous_sqrt.comp_continuousOn hA₁_c
  have hg₁_c : ContinuousOn g₁ (Icc a₂ b₂) := Real.continuous_sqrt.comp_continuousOn hB₁_c
  have hf₂_c : ContinuousOn f₂ (Icc a₁ b₁) := Real.continuous_sqrt.comp_continuousOn hA₂_c
  have hg₂_c : ContinuousOn g₂ (Icc a₁ b₁) := Real.continuous_sqrt.comp_continuousOn hB₂_c
  have hpt : ∀ y ∈ Icc a₂ b₂, ∀ x ∈ Icc a₁ b₁,
      u x y ^ 4 ≤ (2 * (f₁ y * g₁ y)) * (2 * (f₂ x * g₂ x)) := fun y hy x hx ↦ by
    have h1 := sup_sq_le_two_l2_deriv_1d h₁ (hux_d y hy)
      (hux_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hy⟩)
      (hbc_x y hy) x hx
    have h2 := sup_sq_le_two_l2_deriv_1d h₂ (huy_d x hx)
      (huy_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx, hs⟩)
      (hbc_y x hx) y hy
    rw [Real.sqrt_mul (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _)] at h1
    rw [Real.sqrt_mul (intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _)] at h2
    calc u x y ^ 4 = u x y ^ 2 * u x y ^ 2 := by ring
      _ ≤ (2 * (f₁ y * g₁ y)) * (2 * (f₂ x * g₂ x)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hsep : ∫ y in a₂..b₂, (∫ x in a₁..b₁, u x y ^ 4) ≤
      4 * (∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x) := by
    have hinner : ∀ y ∈ Icc a₂ b₂,
        ∫ x in a₁..b₁, u x y ^ 4 ≤ (2 * (f₁ y * g₁ y)) * (2 * ∫ x in a₁..b₁, f₂ x * g₂ x) :=
      fun y hy ↦ by
        have hm := intervalIntegral.integral_mono_on (μ := volume) h₁
          (((hu_c.pow 4).comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hy⟩).mono (by rw [Set.uIcc_of_le h₁])).intervalIntegrable
          ((continuousOn_const.mul (continuousOn_const.mul (hf₂_c.mul hg₂_c))).mono
            (by rw [Set.uIcc_of_le h₁])).intervalIntegrable
          (fun x hx ↦ hpt y hy x hx)
        have hrew : ∫ x in a₁..b₁, (2 * (f₁ y * g₁ y)) * (2 * (f₂ x * g₂ x)) =
            (2 * (f₁ y * g₁ y)) * (2 * ∫ x in a₁..b₁, f₂ x * g₂ x) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [← hrew]; exact hm
    have houter := intervalIntegral.integral_mono_on (μ := volume) h₂
      (((hcont_int_x (hu_c.pow 4)).mono (by rw [Set.uIcc_of_le h₂])).intervalIntegrable)
      (((continuousOn_const.mul (hf₁_c.mul hg₁_c)).mul_const _).mono
        (by rw [Set.uIcc_of_le h₂])).intervalIntegrable
      hinner
    rw [intervalIntegral.integral_mul_const] at houter
    dsimp only [Pi.mul_apply] at houter
    rw [intervalIntegral.integral_const_mul] at houter
    linarith
  have hcs1 : ∫ y in a₂..b₂, f₁ y * g₁ y ≤
      Real.sqrt ((∫ y in a₂..b₂, A₁ y) * (∫ y in a₂..b₂, B₁ y)) := by
    have heq : (fun y ↦ f₁ y * g₁ y) = fun y ↦ |f₁ y * g₁ y| := by
      ext y; exact (abs_of_nonneg (by positivity)).symm
    have hf1_sq : (fun y ↦ f₁ y ^ 2) = A₁ := by
      ext y; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _)
    have hg1_sq : (fun y ↦ g₁ y ^ 2) = B₁ := by
      ext y; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _)
    rw [heq]
    have h := intervalIntegral_abs_mul_le_sqrt h₂ hf₁_c hg₁_c
    rw [show (fun s ↦ f₁ s ^ 2) = A₁ from hf1_sq, show (fun s ↦ g₁ s ^ 2) = B₁ from hg1_sq] at h
    exact h
  have hcs2 : ∫ x in a₁..b₁, f₂ x * g₂ x ≤
      Real.sqrt ((∫ x in a₁..b₁, A₂ x) * (∫ x in a₁..b₁, B₂ x)) := by
    have heq : (fun x ↦ f₂ x * g₂ x) = fun x ↦ |f₂ x * g₂ x| := by
      ext x; exact (abs_of_nonneg (by positivity)).symm
    have hf2_sq : (fun x ↦ f₂ x ^ 2) = A₂ := by
      ext x; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _)
    have hg2_sq : (fun x ↦ g₂ x ^ 2) = B₂ := by
      ext x; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _)
    rw [heq]
    have h := intervalIntegral_abs_mul_le_sqrt h₁ hf₂_c hg₂_c
    rw [show (fun s ↦ f₂ s ^ 2) = A₂ from hf2_sq, show (fun s ↦ g₂ s ^ 2) = B₂ from hg2_sq] at h
    exact h
  have hfubini : ∫ x in a₁..b₁, A₂ x = ∫ y in a₂..b₂, A₁ y := by
    dsimp only [A₁, A₂]
    simp_rw [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]
    have hint_prod : Integrable (Function.uncurry fun x y ↦ u x y ^ 2)
        ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
      rw [Measure.prod_restrict]
      exact ((hu_c.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint_prod
  set E : ℝ := ∫ y in a₂..b₂, A₁ y
  set G₁ : ℝ := ∫ y in a₂..b₂, B₁ y
  set G₂ : ℝ := ∫ x in a₁..b₁, B₂ x
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg h₂ fun _ _ ↦
    intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _
  have hG1_nn : 0 ≤ G₁ := intervalIntegral.integral_nonneg h₂ fun _ _ ↦
    intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _
  have hG2_nn : 0 ≤ G₂ := intervalIntegral.integral_nonneg h₁ fun _ _ ↦
    intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _
  have hprod : (∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x) ≤
      E * (Real.sqrt G₁ * Real.sqrt G₂) := by
    rw [hfubini] at hcs2
    calc (∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x)
        ≤ Real.sqrt (E * G₁) * Real.sqrt (E * G₂) :=
          mul_le_mul hcs1 hcs2 (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ by positivity)
            (Real.sqrt_nonneg _)
      _ = (Real.sqrt E * Real.sqrt G₁) * (Real.sqrt E * Real.sqrt G₂) := by
          rw [Real.sqrt_mul hE_nn G₁, Real.sqrt_mul hE_nn G₂]
      _ = (Real.sqrt E * Real.sqrt E) * (Real.sqrt G₁ * Real.sqrt G₂) := by ring
      _ = E * (Real.sqrt G₁ * Real.sqrt G₂) := by rw [Real.mul_self_sqrt hE_nn]
  have hamgm : 2 * (Real.sqrt G₁ * Real.sqrt G₂) ≤ G₁ + G₂ := by
    have hsq : 0 ≤ (Real.sqrt G₁ - Real.sqrt G₂) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hG1_nn, Real.sq_sqrt hG2_nn]
  calc ∫ y in a₂..b₂, (∫ x in a₁..b₁, u x y ^ 4)
      ≤ 4 * ((∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x)) := by linarith
    _ ≤ 4 * (E * (Real.sqrt G₁ * Real.sqrt G₂)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 2 * E * (2 * (Real.sqrt G₁ * Real.sqrt G₂)) := by ring
    _ ≤ 2 * E * (G₁ + G₂) :=
        mul_le_mul_of_nonneg_left hamgm (by linarith)

/-- Helper: convert `∫ y in faceDomain a b i, ∫ s in a i..b i, F (slicePoint i s y)` to the
double interval integral on a 2D box `a, b : Fin 2 → ℝ`. -/
private lemma box2d_integral_eq_double {a b : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j)
    {F : BoxSpace 1 → ℝ} (hF : Continuous F) :
    ∫ x in boxDomain a b, F x =
      ∫ y in (a 1)..(b 1), ∫ x in (a 0)..(b 0), F (WithLp.toLp 2 ![x, y]) := by
  rw [integral_box_eq_fubini a b 0 hab hF]
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e.symm ⁻¹' faceDomain a b 0 = Ioo (a 1) (b 1) := by
    ext y; simp [e, faceDomain, Fin.succAbove]
  rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding _ (faceDomain a b 0), hpre,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab 1)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1; ext j; fin_cases j <;> simp [slicePoint, e]

private lemma box2d_integral_eq_double_swap {a b : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j)
    {F : BoxSpace 1 → ℝ} (hF : Continuous F) :
    ∫ x in boxDomain a b, F x =
      ∫ x in (a 0)..(b 0), ∫ y in (a 1)..(b 1), F (WithLp.toLp 2 ![x, y]) := by
  rw [integral_box_eq_fubini a b 1 hab hF]
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e.symm ⁻¹' faceDomain a b 1 = Ioo (a 0) (b 0) := by
    ext x; simp [e, faceDomain, Fin.succAbove]
  rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding _ (faceDomain a b 1), hpre,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab 0)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  congr 1; ext j; fin_cases j <;> simp [slicePoint, e, Fin.insertNth, Fin.succAboveCases]

/-- **2D Ladyzhenskaya inequality for `C_c¹(Ω)` functions on any 2D box `Ω`**. -/
theorem ladyzhenskaya_2d_c1c_box {a b : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j)
    (φ : c1cSubmodule a b) :
    ∫ x in boxDomain a b, φ.1 x ^ 4 ≤
      2 * (∫ x in boxDomain a b, φ.1 x ^ 2) *
        ((∫ x in boxDomain a b, partialDeriv 0 φ.1 x ^ 2) +
         (∫ x in boxDomain a b, partialDeriv 1 φ.1 x ^ 2)) := by
  have hφ_cd : ContDiff ℝ (1 : ℕ∞) φ.1 := c1c_contDiff φ
  let u : ℝ → ℝ → ℝ := fun x y ↦ φ.1 (WithLp.toLp 2 ![x, y])
  let ux : ℝ → ℝ → ℝ := fun x y ↦ partialDeriv 0 φ.1 (WithLp.toLp 2 ![x, y])
  let uy : ℝ → ℝ → ℝ := fun x y ↦ partialDeriv 1 φ.1 (WithLp.toLp 2 ![x, y])
  have hpt_cont : Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : BoxSpace 1)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have hslice_x : ∀ y x : ℝ, HasDerivAt (fun s ↦ u s y) (ux x y) x := fun y x ↦ by
    have heq : (fun s ↦ u s y) = fun s ↦ φ.1 (slicePoint 0 s (fun _ ↦ y)) := by
      ext s; dsimp only [u]; refine congrArg φ.1 (PiLp.ext fun j : Fin 2 ↦ ?_)
      fin_cases j
      · change s = slicePoint 0 s (fun _ ↦ y) 0; simp [slicePoint]
      · change y = slicePoint 0 s (fun _ ↦ y) 1; simp [slicePoint]
    have hd := slice_hasDerivAt hφ_cd 0 (fun _ ↦ y) x
    have hpt : slicePoint 0 x (fun _ ↦ y) = WithLp.toLp 2 ![x, y] := by
      refine PiLp.ext fun j : Fin 2 ↦ ?_
      fin_cases j
      · change slicePoint 0 x (fun _ ↦ y) 0 = x; simp [slicePoint]
      · change slicePoint 0 x (fun _ ↦ y) 1 = y; simp [slicePoint]
    rw [heq]; rwa [hpt] at hd
  have hslice_y : ∀ x y : ℝ, HasDerivAt (fun s ↦ u x s) (uy x y) y := fun x y ↦ by
    have heq : (fun s ↦ u x s) = fun s ↦ φ.1 (slicePoint 1 s (fun _ ↦ x)) := by
      ext s; dsimp only [u]; refine congrArg φ.1 (PiLp.ext fun j : Fin 2 ↦ ?_)
      fin_cases j
      · change x = slicePoint 1 s (fun _ ↦ x) 0; simp [slicePoint]; rfl
      · change s = slicePoint 1 s (fun _ ↦ x) 1; simp [slicePoint]
    have hd := slice_hasDerivAt hφ_cd 1 (fun _ ↦ x) y
    have hpt : slicePoint 1 y (fun _ ↦ x) = WithLp.toLp 2 ![x, y] := by
      refine PiLp.ext fun j : Fin 2 ↦ ?_
      fin_cases j
      · change slicePoint 1 y (fun _ ↦ x) 0 = x; simp [slicePoint]; rfl
      · change slicePoint 1 y (fun _ ↦ x) 1 = y; simp [slicePoint]
    rw [heq]; rwa [hpt] at hd
  have hbc_x : ∀ y ∈ Icc (a 1) (b 1), u (a 0) y = 0 := fun y _ ↦
    Function.notMem_support.mp fun hs ↦ lt_irrefl (a 0) ((φ.2.2 (subset_tsupport _ hs)) 0).1
  have hbc_y : ∀ x ∈ Icc (a 0) (b 0), u x (a 1) = 0 := fun x _ ↦
    Function.notMem_support.mp fun hs ↦ lt_irrefl (a 1) ((φ.2.2 (subset_tsupport _ hs)) 1).1
  have hmain := ladyzhenskaya_2d_dirichlet_box (hab 0) (hab 1)
    (fun y _ x _ ↦ hslice_x y x) (fun x _ y _ ↦ hslice_y x y)
    (hφ_cd.continuous.comp hpt_cont).continuousOn
    ((continuous_partialDeriv hφ_cd).comp hpt_cont).continuousOn
    ((continuous_partialDeriv hφ_cd).comp hpt_cont).continuousOn
    hbc_x hbc_y
  dsimp only [u, ux, uy] at hmain
  rw [← box2d_integral_eq_double hab (F := fun x ↦ φ.1 x ^ 4) (hφ_cd.continuous.pow 4),
    ← box2d_integral_eq_double hab (F := fun x ↦ φ.1 x ^ 2) (hφ_cd.continuous.pow 2),
    ← box2d_integral_eq_double hab (F := fun x ↦ partialDeriv 0 φ.1 x ^ 2)
      ((continuous_partialDeriv hφ_cd).pow 2),
    ← box2d_integral_eq_double_swap hab (F := fun x ↦ partialDeriv 1 φ.1 x ^ 2)
      ((continuous_partialDeriv hφ_cd).pow 2)] at hmain
  exact hmain

/-- **2D Ladyzhenskaya inequality for ALL `u ∈ H₀¹(Ω)` (`BoxH1Zero a b`) on any 2D open box `Ω`**
(exact textbook constant `2`, proved via density of `C_c¹(Ω)` and Fatou's lemma):
1. `u ∈ L⁴(Ω)` (`MemLp (h1ZeroVal a b u) 4 (boxMeasure a b)`);
2. `∫_Ω u⁴ ≤ 2 ‖u‖_{L²(Ω)}² (‖∂₀ u‖_{L²(Ω)}² + ‖∂₁ u‖_{L²(Ω)}²)`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem ladyzhenskaya_2d_boxH1Zero {a b : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j)
    (u : BoxH1Zero a b) :
    MemLp (h1ZeroVal a b u) 4 (boxMeasure a b) ∧
    ∫ x in boxDomain a b, h1ZeroVal a b u x ^ 4 ≤
      2 * ‖h1ZeroVal a b u‖ ^ 2 *
        (‖h1ZeroGrad a b 0 u‖ ^ 2 + ‖h1ZeroGrad a b 1 u‖ ^ 2) := by
  let μ := boxMeasure a b
  obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp (denseRange_embedC1cH1Zero a b u)
  choose φ hφ using fun n ↦ hseq.1 n
  have hlim_u : Tendsto (fun n ↦ embedC1cH1Zero a b (φ n)) atTop (𝓝 u) := by
    simpa only [hφ] using hseq.2
  have hlim_v : Tendsto (fun n ↦ h1ZeroVal a b (embedC1cH1Zero a b (φ n))) atTop
      (𝓝 (h1ZeroVal a b u)) := ((h1ZeroVal a b).continuous.tendsto u).comp hlim_u
  have hlim_g0 : Tendsto (fun n ↦ h1ZeroGrad a b 0 (embedC1cH1Zero a b (φ n))) atTop
      (𝓝 (h1ZeroGrad a b 0 u)) := ((h1ZeroGrad a b 0).continuous.tendsto u).comp hlim_u
  have hlim_g1 : Tendsto (fun n ↦ h1ZeroGrad a b 1 (embedC1cH1Zero a b (φ n))) atTop
      (𝓝 (h1ZeroGrad a b 1 u)) := ((h1ZeroGrad a b 1).continuous.tendsto u).comp hlim_u
  have htm : TendstoInMeasure μ
      (fun n ↦ (h1ZeroVal a b (embedC1cH1Zero a b (φ n)) : BoxSpace 1 → ℝ))
      atTop (h1ZeroVal a b u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by
      have h := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hlim_v)
      rw [ENNReal.ofReal_zero] at h
      refine h.congr fun n ↦ ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (h1ZeroVal a b (embedC1cH1Zero a b (φ n))) (h1ZeroVal a b u)]
        with x hx
      exact hx)
  obtain ⟨ψ, hψ, hψ_ae⟩ := htm.exists_seq_tendsto_ae
  have hlint_n : ∀ n,
      ∫⁻ x, ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n))) x‖ₑ ^ (4 : ℝ) ∂μ ≤
        ENNReal.ofReal (2 * ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2 *
          (‖h1ZeroGrad a b 0 (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2 +
           ‖h1ZeroGrad a b 1 (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2)) := fun n ↦ by
    set f := φ (ψ n)
    have hf_cd : ContDiff ℝ (1 : ℕ∞) f.1 := c1c_contDiff f
    have h4_eq : ∫⁻ x, ‖h1ZeroVal a b (embedC1cH1Zero a b f) x‖ₑ ^ (4 : ℝ) ∂μ =
        ENNReal.ofReal (∫ x in boxDomain a b, f.1 x ^ 4) := by
      have hcongr : ∫⁻ x, ‖h1ZeroVal a b (embedC1cH1Zero a b f) x‖ₑ ^ (4 : ℝ) ∂μ =
          ∫⁻ x, ENNReal.ofReal (f.1 x ^ 4) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_box_of_continuous a b hf_cd.continuous).coeFn_toLp] with x hx
        rw [h1ZeroVal_embedC1cH1Zero, hx, Real.enorm_eq_ofReal_abs,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        congr 1; exact (by ring : |f.1 x| ^ 4 = (|f.1 x| ^ 2) ^ 2) ▸ by rw [sq_abs]; ring
      have hint4 : Integrable (fun x ↦ f.1 x ^ 4) μ :=
        IntegrableOn.mono_set
          ((hf_cd.continuous.pow 4).continuousOn.integrableOn_compact (isCompact_boxClosure a b))
          (boxDomain_subset_boxClosure a b)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint4
        (Eventually.of_forall fun x ↦ by positivity)]
      rfl
    have hnorm_v : ‖h1ZeroVal a b (embedC1cH1Zero a b f)‖ ^ 2 =
        ∫ x in boxDomain a b, f.1 x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_box_integral]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_box_of_continuous a b hf_cd.continuous).coeFn_toLp] with x hx
      rw [h1ZeroVal_embedC1cH1Zero, hx]; ring
    have hnorm_g : ∀ i : Fin 2, ‖h1ZeroGrad a b i (embedC1cH1Zero a b f)‖ ^ 2 =
        ∫ x in boxDomain a b, partialDeriv i f.1 x ^ 2 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_box_integral]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_box_of_continuous a b (continuous_partialDeriv hf_cd)).coeFn_toLp]
        with x hx
      rw [h1ZeroGrad_embedC1cH1Zero, hx]; ring
    rw [h4_eq, hnorm_v, hnorm_g 0, hnorm_g 1]
    exact ENNReal.ofReal_le_ofReal (ladyzhenskaya_2d_c1c_box hab f)
  let R : ℝ := 2 * ‖h1ZeroVal a b u‖ ^ 2 * (‖h1ZeroGrad a b 0 u‖ ^ 2 + ‖h1ZeroGrad a b 1 u‖ ^ 2)
  have hR_lim : Tendsto (fun n ↦
      ENNReal.ofReal (2 * ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2 *
        (‖h1ZeroGrad a b 0 (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2 +
         ‖h1ZeroGrad a b 1 (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2))) atTop (𝓝 (ENNReal.ofReal R)) :=
    ENNReal.tendsto_ofReal <|
      (((hlim_v.comp hψ.tendsto_atTop).norm.pow 2).const_mul 2).mul
        (((hlim_g0.comp hψ.tendsto_atTop).norm.pow 2).add
          ((hlim_g1.comp hψ.tendsto_atTop).norm.pow 2))
  have hfatou : ∫⁻ x, ‖h1ZeroVal a b u x‖ₑ ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal R := by
    have hliminf_eq : ∀ᵐ x ∂μ,
        ‖h1ZeroVal a b u x‖ₑ ^ (4 : ℝ) =
          liminf (fun n ↦ ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n))) x‖ₑ ^ (4 : ℝ)) atTop :=
      hψ_ae.mono fun x hx ↦
        (((ENNReal.continuous_rpow_const (y := (4 : ℝ))).tendsto _).comp hx.enorm).liminf_eq.symm
    calc ∫⁻ x, ‖h1ZeroVal a b u x‖ₑ ^ (4 : ℝ) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n))) x‖ₑ ^ (4 : ℝ))
            atTop ∂μ := lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun n ↦
            ∫⁻ x, ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n))) x‖ₑ ^ (4 : ℝ) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            ((Lp.memLp _).aestronglyMeasurable.enorm.pow_const (4 : ℝ))
      _ ≤ liminf (fun n ↦ ENNReal.ofReal
            (2 * ‖h1ZeroVal a b (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2 *
              (‖h1ZeroGrad a b 0 (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2 +
               ‖h1ZeroGrad a b 1 (embedC1cH1Zero a b (φ (ψ n)))‖ ^ 2))) atTop :=
          liminf_le_liminf (Eventually.of_forall hlint_n)
      _ = ENNReal.ofReal R := hR_lim.liminf_eq
  have hmem4 : MemLp (h1ZeroVal a b u) 4 μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.memLp _).aestronglyMeasurable]
    have h4 : (4 : ℝ≥0∞).toReal = (4 : ℝ) := by norm_num
    rw [h4]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hmem4, ?_⟩
  have hint4 : Integrable (fun x ↦ h1ZeroVal a b u x ^ 4) μ :=
    (hmem4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by ring : |h1ZeroVal a b u x| ^ 4 = (|h1ZeroVal a b u x| ^ 2) ^ 2) ▸
          by rw [sq_abs]; ring)
  have hofReal_le : ENNReal.ofReal (∫ x, h1ZeroVal a b u x ^ 4 ∂μ) ≤ ENNReal.ofReal R := by
    rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ ↦ by positivity)]
    refine (lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)).le.trans hfatou
    rw [Real.enorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1; calc (h1ZeroVal a b u x) ^ 4 = ((h1ZeroVal a b u x) ^ 2) ^ 2 := by ring
      _ = (|h1ZeroVal a b u x| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |h1ZeroVal a b u x| ^ 4 := by ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le

/-! #### Arbitrary open domain `Ω ⊆ ℝ²` (bounded or unbounded!) -/

/-- Lebesgue measure restricted to an open set `Ω ⊆ ℝ²`. -/
def openMeasure2D (Ω : Set (BoxSpace 1)) : Measure (BoxSpace 1) :=
  (volume : Measure (BoxSpace 1)).restrict Ω

/-- Ambient Hilbert space `L²(Ω) × L²(Ω)²` for `H₀¹(Ω)` on an arbitrary open set `Ω ⊆ ℝ²`. -/
abbrev OpenSobolevAmbient2D (Ω : Set (BoxSpace 1)) :=
  PiLp 2 (fun _ : Option (Fin 2) ↦ Lp ℝ 2 (openMeasure2D Ω))

/-- Compactly supported `C_c¹(Ω)` functions on an arbitrary open set `Ω ⊆ ℝ²`. -/
def c1cOpen2D (Ω : Set (BoxSpace 1)) : Submodule ℝ (BoxSpace 1 → ℝ) where
  carrier := {φ | ContDiff ℝ (1 : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}
  zero_mem' := ⟨show ContDiff ℝ (1 : ℕ∞) (0 : BoxSpace 1 → ℝ) from contDiff_const,
    HasCompactSupport.zero, by simp⟩
  add_mem' {φ ψ} hφ hψ :=
    ⟨(hφ.1 : ContDiff ℝ (1 : ℕ∞) φ).add (hψ.1 : ContDiff ℝ (1 : ℕ∞) ψ),
     hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
  smul_mem' c φ hφ :=
    ⟨(hφ.1 : ContDiff ℝ (1 : ℕ∞) φ).const_smul c,
     hφ.2.1.smul_left,
     (tsupport_smul_subset_right (fun _ ↦ c) φ).trans hφ.2.2⟩

lemma memLp_open_of_c1c {Ω : Set (BoxSpace 1)} {f : BoxSpace 1 → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    MemLp f 2 (openMeasure2D Ω) := by
  have hf_int : Integrable (fun x ↦ f x ^ 2) (openMeasure2D Ω) := by
    have hc : IntegrableOn (fun x ↦ f x ^ 2) (tsupport f) volume :=
      (hf.pow 2).continuousOn.integrableOn_compact hsupp
    have hi : Integrable ((tsupport f).indicator (fun x ↦ f x ^ 2)) volume :=
      (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr hc
    have heq : (tsupport f).indicator (fun x ↦ f x ^ 2) = fun x ↦ f x ^ 2 := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · have h0 : f x = 0 := Function.notMem_support.mp (notMem_subset (subset_tsupport _) hx)
        simp [hx, h0]
    rw [heq] at hi
    exact hi.mono_measure Measure.restrict_le_self
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(openMeasure2D Ω) < ⊤ := by
    have heq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(openMeasure2D Ω) =
        ENNReal.ofReal (∫ x, f x ^ 2 ∂(openMeasure2D Ω)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq]; exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

lemma hasCompactSupport_partialDeriv {i : Fin 2} {φ : BoxSpace 1 → ℝ}
    (hsupp : HasCompactSupport φ) :
    HasCompactSupport (partialDeriv i φ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 :=
      (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)) fun y hy ↦
        Function.notMem_support.mp (notMem_subset (subset_tsupport _) hy)
    apply hx; dsimp only [partialDeriv]
    rw [hev.fderiv_eq]; simp

private lemma toLp_partialDeriv_add {Ω : Set (BoxSpace 1)} {i : Fin 2}
    {φ ψ : BoxSpace 1 → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hψ : ContDiff ℝ (1 : ℕ∞) ψ)
    (hsφ : HasCompactSupport φ) (hsψ : HasCompactSupport ψ) :
    (memLp_open_of_c1c (Ω := Ω) (continuous_partialDeriv (i := i) (hφ.add hψ))
      (hasCompactSupport_partialDeriv (hsφ.add hsψ))).toLp (partialDeriv i (φ + ψ)) =
    (memLp_open_of_c1c (Ω := Ω) (continuous_partialDeriv (i := i) hφ)
      (hasCompactSupport_partialDeriv hsφ)).toLp (partialDeriv i φ) +
    (memLp_open_of_c1c (Ω := Ω) (continuous_partialDeriv (i := i) hψ)
      (hasCompactSupport_partialDeriv hsψ)).toLp (partialDeriv i ψ) := by
  let h1 := memLp_open_of_c1c (Ω := Ω) (continuous_partialDeriv (i := i) hφ)
    (hasCompactSupport_partialDeriv hsφ)
  let h2 := memLp_open_of_c1c (Ω := Ω) (continuous_partialDeriv (i := i) hψ)
    (hasCompactSupport_partialDeriv hsψ)
  let h12 := memLp_open_of_c1c (Ω := Ω) (continuous_partialDeriv (i := i) (hφ.add hψ))
    (hasCompactSupport_partialDeriv (hsφ.add hsψ))
  have hfun : partialDeriv i (φ + ψ) = partialDeriv i φ + partialDeriv i ψ :=
    partialDeriv_add hφ hψ
  refine Lp.ext ?_
  filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h1.toLp _) (h2.toLp _),
    h1.coeFn_toLp, h2.coeFn_toLp] with x hx ha hx1 hx2
  calc (h12.toLp (partialDeriv i (φ + ψ))) x
      = partialDeriv i (φ + ψ) x := hx
    _ = partialDeriv i φ x + partialDeriv i ψ x := congrFun hfun x
    _ = (h1.toLp (partialDeriv i φ)) x + (h2.toLp (partialDeriv i ψ)) x := by rw [hx1, hx2]
    _ = (h1.toLp (partialDeriv i φ) + h2.toLp (partialDeriv i ψ)) x := by rw [ha, Pi.add_apply]

private lemma toLp_partialDeriv_smul {Ω : Set (BoxSpace 1)} {i : Fin 2} (c : ℝ)
    {φ : BoxSpace 1 → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    (hm1 : MemLp (partialDeriv i φ) 2 (openMeasure2D Ω))
    (hmc : MemLp (partialDeriv i (c • φ)) 2 (openMeasure2D Ω)) :
    hmc.toLp (partialDeriv i (c • φ)) = c • hm1.toLp (partialDeriv i φ) := by
  have hfun : partialDeriv i (c • φ) = c • partialDeriv i φ := partialDeriv_smul c hφ
  refine Lp.ext ?_
  filter_upwards [hmc.coeFn_toLp, Lp.coeFn_smul c (hm1.toLp _), hm1.coeFn_toLp] with x hx hs hx1
  calc (hmc.toLp (partialDeriv i (c • φ))) x
      = partialDeriv i (c • φ) x := hx
    _ = c • partialDeriv i φ x := congrFun hfun x
    _ = c • (hm1.toLp (partialDeriv i φ)) x := by rw [hx1]
    _ = (c • hm1.toLp (partialDeriv i φ)) x := by rw [hs, Pi.smul_apply]

/-- Linear embedding of `C_c¹(Ω)` into `OpenSobolevAmbient2D Ω`. -/
def embedC1cOpen2D (Ω : Set (BoxSpace 1)) : c1cOpen2D Ω →ₗ[ℝ] OpenSobolevAmbient2D Ω where
  toFun φ := WithLp.toLp 2 fun k : Option (Fin 2) ↦ match k with
    | none => (memLp_open_of_c1c (φ.2.1 : ContDiff ℝ (1 : ℕ∞) φ.1).continuous φ.2.2.1).toLp φ.1
    | some i => (memLp_open_of_c1c (continuous_partialDeriv φ.2.1)
        (hasCompactSupport_partialDeriv φ.2.2.1)).toLp (partialDeriv i φ.1)
  map_add' φ ψ := PiLp.ext fun k ↦ by
    rcases k with _ | i
    · exact (MemLp.toLp_add
        (memLp_open_of_c1c (Ω := Ω) (φ.2.1 : ContDiff ℝ (1 : ℕ∞) φ.1).continuous φ.2.2.1)
        (memLp_open_of_c1c (Ω := Ω) (ψ.2.1 : ContDiff ℝ (1 : ℕ∞) ψ.1).continuous ψ.2.2.1)).symm
    · exact toLp_partialDeriv_add φ.2.1 ψ.2.1 φ.2.2.1 ψ.2.2.1
  map_smul' c φ := PiLp.ext fun k ↦ by
    rcases k with _ | i
    · exact (MemLp.toLp_const_smul c
        (memLp_open_of_c1c (Ω := Ω) (φ.2.1 : ContDiff ℝ (1 : ℕ∞) φ.1).continuous φ.2.2.1)).symm
    · exact toLp_partialDeriv_smul c φ.2.1
        (memLp_open_of_c1c (continuous_partialDeriv (i := i) φ.2.1)
          (hasCompactSupport_partialDeriv φ.2.2.1))
        (memLp_open_of_c1c (continuous_partialDeriv (i := i) (φ.2.1.const_smul c))
          (hasCompactSupport_partialDeriv φ.2.2.1.smul_left))

/-- **The Sobolev space `H₀¹(Ω)` on an arbitrary open set `Ω ⊆ ℝ²`** (bounded or unbounded),
defined as the closure of `C_c¹(Ω)` in `L²(Ω) × L²(Ω)²`. -/
def OpenH1Zero2D (Ω : Set (BoxSpace 1)) : Submodule ℝ (OpenSobolevAmbient2D Ω) :=
  (LinearMap.range (embedC1cOpen2D Ω)).topologicalClosure

/-- Value projection `H₀¹(Ω) →L[ℝ] L²(Ω)`. -/
def openH1ZeroVal (Ω : Set (BoxSpace 1)) :
    OpenH1Zero2D Ω →L[ℝ] Lp ℝ 2 (openMeasure2D Ω) :=
  (PiLp.proj 2 (fun _ : Option (Fin 2) ↦ Lp ℝ 2 (openMeasure2D Ω)) none).comp
    (OpenH1Zero2D Ω).subtypeL

/-- Weak partial derivative `∂_i : H₀¹(Ω) →L[ℝ] L²(Ω)`. -/
def openH1ZeroGrad (Ω : Set (BoxSpace 1)) (i : Fin 2) :
    OpenH1Zero2D Ω →L[ℝ] Lp ℝ 2 (openMeasure2D Ω) :=
  (PiLp.proj 2 (fun _ : Option (Fin 2) ↦ Lp ℝ 2 (openMeasure2D Ω)) (some i)).comp
    (OpenH1Zero2D Ω).subtypeL

/-- **Universal 2D Ladyzhenskaya inequality on ANY open set `Ω ⊆ ℝ²` (bounded or unbounded!)**
for all `u ∈ H₀¹(Ω)` with the exact textbook constant `2` (independent of `Ω`!):
1. `u ∈ L⁴(Ω)` (`MemLp (openH1ZeroVal Ω u) 4 (openMeasure2D Ω)`);
2. `∫_Ω u⁴ ≤ 2 ‖u‖_{L²(Ω)}² (‖∂₀ u‖_{L²(Ω)}² + ‖∂₁ u‖_{L²(Ω)}²)`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem ladyzhenskaya_2d_H1Zero_open (Ω : Set (BoxSpace 1)) (u : OpenH1Zero2D Ω) :
    MemLp (openH1ZeroVal Ω u) 4 (openMeasure2D Ω) ∧
    ∫ x in Ω, openH1ZeroVal Ω u x ^ 4 ≤
      2 * ‖openH1ZeroVal Ω u‖ ^ 2 *
        (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2) := by
  let μ := openMeasure2D Ω
  obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp u.2
  choose φ hφ using fun n ↦ hseq.1 n
  let em : ℕ → OpenH1Zero2D Ω := fun n ↦
    ⟨embedC1cOpen2D Ω (φ n), Submodule.le_topologicalClosure _ ⟨φ n, rfl⟩⟩
  have hlim_u : Tendsto em atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr (by simpa only [em, hφ] using hseq.2)
  have hlim_v := ((openH1ZeroVal Ω).continuous.tendsto u).comp hlim_u
  have hlim_g0 := ((openH1ZeroGrad Ω 0).continuous.tendsto u).comp hlim_u
  have hlim_g1 := ((openH1ZeroGrad Ω 1).continuous.tendsto u).comp hlim_u
  have htm : TendstoInMeasure μ (fun n ↦ (openH1ZeroVal Ω (em n) : BoxSpace 1 → ℝ))
      atTop (openH1ZeroVal Ω u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by
      have h := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hlim_v)
      rw [ENNReal.ofReal_zero] at h
      refine h.congr fun n ↦ ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (openH1ZeroVal Ω (em n)) (openH1ZeroVal Ω u)))
  obtain ⟨ψ, hψ, hψ_ae⟩ := htm.exists_seq_tendsto_ae
  have hcc_ineq : ∀ f : c1cOpen2D Ω,
      ∫ x in Ω, f.1 x ^ 4 ≤
        2 * (∫ x in Ω, f.1 x ^ 2) *
          ((∫ x in Ω, partialDeriv 0 f.1 x ^ 2) + (∫ x in Ω, partialDeriv 1 f.1 x ^ 2)) :=
    fun f ↦ by
      obtain ⟨r, hr⟩ := f.2.2.1.isCompact.isBounded.subset_closedBall (0 : BoxSpace 1)
      let R : ℝ := max r 0 + 1
      have hR_pos : 0 < R := by dsimp only [R]; positivity
      let a : Fin 2 → ℝ := fun _ ↦ -R
      let b : Fin 2 → ℝ := fun _ ↦ R
      have hsub_box : tsupport f.1 ⊆ boxDomain a b := fun x hx ↦ fun j ↦ by
        have hxb := mem_closedBall_zero_iff.mp (hr hx)
        have hcoord : |x j| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        have : |x j| < R :=
          lt_of_le_of_lt (hcoord.trans (hxb.trans (le_max_left r 0))) (by linarith)
        exact ⟨by linarith [(abs_lt.mp this).1], (abs_lt.mp this).2⟩
      have heq_int : ∀ {g : BoxSpace 1 → ℝ}, tsupport g ⊆ tsupport f.1 →
          ∫ x in Ω, g x = ∫ x in boxDomain a b, g x := fun {g} hg ↦ by
        have h1 : ∫ x in Ω, g x = ∫ x, g x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
            Function.notMem_support.mp fun hm ↦ hx (f.2.2.2 (hg (subset_tsupport _ hm)))
        have h2 : ∫ x in boxDomain a b, g x = ∫ x, g x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
            Function.notMem_support.mp fun hm ↦ hx (hsub_box (hg (subset_tsupport _ hm)))
        exact h1.trans h2.symm
      have hts_pow : ∀ k : ℕ, 0 < k → tsupport (fun x ↦ f.1 x ^ k) ⊆ tsupport f.1 :=
        fun k hk ↦ closure_minimal (fun x hx ↦ subset_tsupport f.1 <|
          show f.1 x ≠ 0 from fun h0 ↦ hx (by simp [h0, hk.ne'])) (isClosed_tsupport f.1)
      have hts_pd : ∀ i : Fin 2, tsupport (fun x ↦ partialDeriv i f.1 x ^ 2) ⊆ tsupport f.1 :=
        fun i ↦ closure_minimal (fun x hx ↦ by
          by_contra hnot
          have hev : f.1 =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot) fun y hy ↦
              Function.notMem_support.mp (fun h ↦ hy (subset_tsupport _ h))
          exact hx (by simp [partialDeriv, hev.fderiv_eq])) (isClosed_tsupport f.1)
      let hf_box : c1cSubmodule a b := ⟨f.1, f.2.1, hsub_box⟩
      have hbox := ladyzhenskaya_2d_c1c_box (a := a) (b := b) (fun _ ↦ by linarith) hf_box
      dsimp only [hf_box] at hbox
      rwa [← heq_int (hts_pow 4 (by norm_num)), ← heq_int (hts_pow 2 (by norm_num)),
        ← heq_int (hts_pd 0), ← heq_int (hts_pd 1)] at hbox
  have hlint_n : ∀ n,
      ∫⁻ x, ‖openH1ZeroVal Ω (em (ψ n)) x‖ₑ ^ (4 : ℝ) ∂μ ≤
        ENNReal.ofReal (2 * ‖openH1ZeroVal Ω (em (ψ n))‖ ^ 2 *
          (‖openH1ZeroGrad Ω 0 (em (ψ n))‖ ^ 2 + ‖openH1ZeroGrad Ω 1 (em (ψ n))‖ ^ 2)) := fun n ↦ by
    set f := φ (ψ n)
    have hf_cd : ContDiff ℝ (1 : ℕ∞) f.1 := f.2.1
    have h4_eq : ∫⁻ x, ‖openH1ZeroVal Ω (em (ψ n)) x‖ₑ ^ (4 : ℝ) ∂μ =
        ENNReal.ofReal (∫ x in Ω, f.1 x ^ 4) := by
      have hcongr : ∫⁻ x, ‖openH1ZeroVal Ω (em (ψ n)) x‖ₑ ^ (4 : ℝ) ∂μ =
          ∫⁻ x, ENNReal.ofReal (f.1 x ^ 4) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_open_of_c1c hf_cd.continuous f.2.2.1).coeFn_toLp] with x hx
        have hval : openH1ZeroVal Ω (em (ψ n)) x = f.1 x := by
          change ((memLp_open_of_c1c hf_cd.continuous f.2.2.1).toLp f.1) x = f.1 x; exact hx
        rw [hval, Real.enorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]
        congr 1; exact (by ring : |f.1 x| ^ 4 = (|f.1 x| ^ 2) ^ 2) ▸ by rw [sq_abs]; ring
      have hint4 : Integrable (fun x ↦ f.1 x ^ 4) μ := by
        have hc : IntegrableOn (fun x ↦ f.1 x ^ 4) (tsupport f.1) volume :=
          (hf_cd.continuous.pow 4).continuousOn.integrableOn_compact f.2.2.1
        have hi : Integrable ((tsupport f.1).indicator (fun x ↦ f.1 x ^ 4)) volume :=
          (integrable_indicator_iff (isClosed_tsupport f.1).measurableSet).mpr hc
        have heq : (tsupport f.1).indicator (fun x ↦ f.1 x ^ 4) = fun x ↦ f.1 x ^ 4 := by
          ext x; by_cases hx : x ∈ tsupport f.1
          · simp [hx]
          · have h0 : f.1 x = 0 := Function.notMem_support.mp (fun h ↦ hx (subset_tsupport _ h))
            simp [hx, h0]
        rw [heq] at hi
        exact hi.mono_measure Measure.restrict_le_self
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint4
        (Eventually.of_forall fun _ ↦ by positivity)]
      rfl
    have hnorm_v : ‖openH1ZeroVal Ω (em (ψ n))‖ ^ 2 = ∫ x in Ω, f.1 x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_open_of_c1c hf_cd.continuous f.2.2.1).coeFn_toLp] with x hx
      have hval : openH1ZeroVal Ω (em (ψ n)) x = f.1 x := by
        change ((memLp_open_of_c1c hf_cd.continuous f.2.2.1).toLp f.1) x = f.1 x; exact hx
      rw [hval]; simp [sq]
    have hnorm_g : ∀ i : Fin 2, ‖openH1ZeroGrad Ω i (em (ψ n))‖ ^ 2 =
        ∫ x in Ω, partialDeriv i f.1 x ^ 2 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_open_of_c1c (continuous_partialDeriv hf_cd)
        (hasCompactSupport_partialDeriv f.2.2.1)).coeFn_toLp] with x hx
      have hval : openH1ZeroGrad Ω i (em (ψ n)) x = partialDeriv i f.1 x := by
        change ((memLp_open_of_c1c (continuous_partialDeriv hf_cd)
          (hasCompactSupport_partialDeriv f.2.2.1)).toLp (partialDeriv i f.1)) x = _
        exact hx
      rw [hval]; simp [sq]
    rw [h4_eq, hnorm_v, hnorm_g 0, hnorm_g 1]
    exact ENNReal.ofReal_le_ofReal (hcc_ineq f)
  let R : ℝ := 2 * ‖openH1ZeroVal Ω u‖ ^ 2 *
    (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)
  have hR_lim : Tendsto (fun n ↦ ENNReal.ofReal
      (2 * ‖openH1ZeroVal Ω (em (ψ n))‖ ^ 2 *
        (‖openH1ZeroGrad Ω 0 (em (ψ n))‖ ^ 2 + ‖openH1ZeroGrad Ω 1 (em (ψ n))‖ ^ 2)))
      atTop (𝓝 (ENNReal.ofReal R)) :=
    ENNReal.tendsto_ofReal <|
      (((hlim_v.comp hψ.tendsto_atTop).norm.pow 2).const_mul 2).mul
        (((hlim_g0.comp hψ.tendsto_atTop).norm.pow 2).add
          ((hlim_g1.comp hψ.tendsto_atTop).norm.pow 2))
  have hfatou : ∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal R := by
    have hliminf_eq : ∀ᵐ x ∂μ,
        ‖openH1ZeroVal Ω u x‖ₑ ^ (4 : ℝ) =
          liminf (fun n ↦ ‖openH1ZeroVal Ω (em (ψ n)) x‖ₑ ^ (4 : ℝ)) atTop :=
      hψ_ae.mono fun x hx ↦
        (((ENNReal.continuous_rpow_const (y := (4 : ℝ))).tendsto _).comp hx.enorm).liminf_eq.symm
    calc ∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ ^ (4 : ℝ) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ‖openH1ZeroVal Ω (em (ψ n)) x‖ₑ ^ (4 : ℝ)) atTop ∂μ :=
          lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun n ↦ ∫⁻ x, ‖openH1ZeroVal Ω (em (ψ n)) x‖ₑ ^ (4 : ℝ) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            (Lp.memLp _).aestronglyMeasurable.enorm.pow_const (4 : ℝ)
      _ ≤ liminf (fun n ↦ ENNReal.ofReal
            (2 * ‖openH1ZeroVal Ω (em (ψ n))‖ ^ 2 *
              (‖openH1ZeroGrad Ω 0 (em (ψ n))‖ ^ 2 + ‖openH1ZeroGrad Ω 1 (em (ψ n))‖ ^ 2))) atTop :=
          liminf_le_liminf (Eventually.of_forall hlint_n)
      _ = ENNReal.ofReal R := hR_lim.liminf_eq
  have hmem4 : MemLp (openH1ZeroVal Ω u) 4 μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.memLp _).aestronglyMeasurable]
    have h4 : (4 : ℝ≥0∞).toReal = (4 : ℝ) := by norm_num
    rw [h4]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hmem4, ?_⟩
  have hint4 : Integrable (fun x ↦ openH1ZeroVal Ω u x ^ 4) μ :=
    (hmem4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by ring : |openH1ZeroVal Ω u x| ^ 4 = (|openH1ZeroVal Ω u x| ^ 2) ^ 2) ▸
          by rw [sq_abs]; ring)
  have hofReal_le : ENNReal.ofReal (∫ x, openH1ZeroVal Ω u x ^ 4 ∂μ) ≤ ENNReal.ofReal R := by
    rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ ↦ by positivity)]
    refine (lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)).le.trans hfatou
    rw [Real.enorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1; calc (openH1ZeroVal Ω u x) ^ 4 = ((openH1ZeroVal Ω u x) ^ 2) ^ 2 := by ring
      _ = (|openH1ZeroVal Ω u x| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |openH1ZeroVal Ω u x| ^ 4 := by ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le

set_option maxHeartbeats 400000 in
-- Two iterated Hölder steps + 2D Ladyzhenskaya + ENNReal rpow algebra
/-- **Trilinear 2D Navier–Stokes convection estimate on `H₀¹(Ω)` (Temam Ch. III, Lemma 3.3)**:
for any open `Ω ⊆ ℝ²`, `u, w ∈ H₀¹(Ω)`, and `gv ∈ L²(Ω)`:
`∫_Ω |u x * gv x * w x| ≤ √2 * √(‖u‖₂ * ‖∇u‖₂) * ‖gv‖₂ * √(‖w‖₂ * ‖∇w‖₂)`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem ladyzhenskaya_2d_convection_bound_open (Ω : Set (BoxSpace 1))
    (u w : OpenH1Zero2D Ω) (gv : Lp ℝ 2 (openMeasure2D Ω)) :
    ∫ x in Ω, |openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x| ≤
      Real.sqrt 2 *
        Real.sqrt (‖openH1ZeroVal Ω u‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)) *
        ‖gv‖ *
        Real.sqrt (‖openH1ZeroVal Ω w‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 w‖ ^ 2 + ‖openH1ZeroGrad Ω 1 w‖ ^ 2)) := by
  let μ := openMeasure2D Ω
  obtain ⟨hu4, _⟩ := ladyzhenskaya_2d_H1Zero_open Ω u
  obtain ⟨hw4, _⟩ := ladyzhenskaya_2d_H1Zero_open Ω w
  have hl4_bd : ∀ z : OpenH1Zero2D Ω,
      (∫⁻ x, ‖openH1ZeroVal Ω z x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ≤
        (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          ENNReal.ofReal (Real.sqrt (‖openH1ZeroVal Ω z‖ *
            Real.sqrt (‖openH1ZeroGrad Ω 0 z‖ ^ 2 + ‖openH1ZeroGrad Ω 1 z‖ ^ 2))) := fun z ↦ by
    obtain ⟨hz4, hlz⟩ := ladyzhenskaya_2d_H1Zero_open Ω z
    have hint4 : Integrable (fun x ↦ openH1ZeroVal Ω z x ^ 4) μ :=
      (hz4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [Real.norm_eq_abs,
            show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact (by ring : |openH1ZeroVal Ω z x| ^ 4 = (|openH1ZeroVal Ω z x| ^ 2) ^ 2) ▸
            by rw [sq_abs]; ring)
    have hl_eq : ∫⁻ x, ‖openH1ZeroVal Ω z x‖ₑ ^ (4 : ℝ) ∂μ =
        ENNReal.ofReal (∫ x, openH1ZeroVal Ω z x ^ 4 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _)]
      congr 1; calc |openH1ZeroVal Ω z x| ^ 4 = (|openH1ZeroVal Ω z x| ^ 2) ^ 2 := by ring
        _ = (openH1ZeroVal Ω z x ^ 2) ^ 2 := by rw [sq_abs]
        _ = openH1ZeroVal Ω z x ^ 4 := by ring
    rw [hl_eq]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlz) (by norm_num)).trans_eq ?_
    have h2e : (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4), h2e,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    set a := ‖openH1ZeroVal Ω z‖
    set b := ‖openH1ZeroGrad Ω 0 z‖ ^ 2 + ‖openH1ZeroGrad Ω 1 z‖ ^ 2
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := by positivity
    rw [show 2 * a ^ 2 * b = 2 * (a ^ 2 * b) by ring,
      Real.mul_rpow (by norm_num) (mul_nonneg (sq_nonneg a) hb)]
    congr 1
    rw [show a ^ 2 * b = (a * Real.sqrt b) ^ 2 by rw [mul_pow, Real.sq_sqrt hb],
      ← Real.rpow_natCast (a * Real.sqrt b) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hprod_le : ∫⁻ x, ‖openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x‖ₑ ∂μ ≤
      ENNReal.ofReal (Real.sqrt 2 *
        Real.sqrt (‖openH1ZeroVal Ω u‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)) *
        ‖gv‖ *
        Real.sqrt (‖openH1ZeroVal Ω w‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 w‖ ^ 2 + ‖openH1ZeroGrad Ω 1 w‖ ^ 2))) := by
    have hholder1 : ∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ * ‖openH1ZeroVal Ω w x‖ₑ * ‖gv x‖ₑ ∂μ ≤
        (∫⁻ x, (‖openH1ZeroVal Ω u x‖ₑ * ‖openH1ZeroVal Ω w x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖gv x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hu4.aestronglyMeasurable.enorm.mul hw4.aestronglyMeasurable.enorm)
        (Lp.memLp gv).aestronglyMeasurable.enorm
    have hholder2 : ∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ ^ (2 : ℝ) * ‖openH1ZeroVal Ω w x‖ₑ ^ (2 : ℝ) ∂μ ≤
        (∫⁻ x, (‖openH1ZeroVal Ω u x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, (‖openH1ZeroVal Ω w x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hu4.aestronglyMeasurable.enorm.pow_const 2)
        (hw4.aestronglyMeasurable.enorm.pow_const 2)
    have hrew_l : ∫⁻ x, ‖openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x‖ₑ ∂μ =
        ∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ * ‖openH1ZeroVal Ω w x‖ₑ * ‖gv x‖ₑ ∂μ :=
      lintegral_congr_ae (Eventually.of_forall fun x ↦ by simp [enorm_mul]; ring)
    have hrew_sq : ∫⁻ x, (‖openH1ZeroVal Ω u x‖ₑ * ‖openH1ZeroVal Ω w x‖ₑ) ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ ^ (2 : ℝ) * ‖openH1ZeroVal Ω w x‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_congr_ae (Eventually.of_forall fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
    have hrew_4 : ∀ z : OpenH1Zero2D Ω,
        ((∫⁻ x, (‖openH1ZeroVal Ω z x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
        (∫⁻ x, ‖openH1ZeroVal Ω z x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := fun z ↦ by
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
      congr 1; exact lintegral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul]; norm_num)
    have hgv_eq : (∫⁻ x, ‖gv x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖gv‖ := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.memLp gv).aestronglyMeasurable]
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2, ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
        have hlt := (Lp.memLp gv).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (Lp.memLp gv).aestronglyMeasurable, h2] at hlt
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlt
        exact lt_irrefl _ hlt)
    rw [hrew_l]
    refine hholder1.trans ?_
    rw [hrew_sq, hgv_eq]
    calc (∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ ^ (2 : ℝ) *
            ‖openH1ZeroVal Ω w x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
            * ENNReal.ofReal ‖gv‖
        ≤ ((∫⁻ x, (‖openH1ZeroVal Ω u x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ x, (‖openH1ZeroVal Ω w x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal ‖gv‖ := by gcongr
      _ = (∫⁻ x, ‖openH1ZeroVal Ω u x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
            (∫⁻ x, ‖openH1ZeroVal Ω w x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
            ENNReal.ofReal ‖gv‖ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hrew_4 u, hrew_4 w]
      _ ≤ ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * ENNReal.ofReal (Real.sqrt (‖openH1ZeroVal Ω u‖ *
            Real.sqrt (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)))) *
          ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * ENNReal.ofReal (Real.sqrt (‖openH1ZeroVal Ω w‖ *
            Real.sqrt (‖openH1ZeroGrad Ω 0 w‖ ^ 2 + ‖openH1ZeroGrad Ω 1 w‖ ^ 2)))) *
          ENNReal.ofReal ‖gv‖ := by gcongr <;> exact hl4_bd _
      _ = ENNReal.ofReal (Real.sqrt 2 *
            Real.sqrt (‖openH1ZeroVal Ω u‖ *
              Real.sqrt (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)) *
            ‖gv‖ *
            Real.sqrt (‖openH1ZeroVal Ω w‖ *
              Real.sqrt (‖openH1ZeroGrad Ω 0 w‖ ^ 2 + ‖openH1ZeroGrad Ω 1 w‖ ^ 2))) := by
          have h2 : (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) =
              ENNReal.ofReal (Real.sqrt 2) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
              show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← Real.sqrt_eq_rpow]
          have hpack : ∀ (x y w : ℝ), 0 ≤ x → 0 ≤ y →
              ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * ENNReal.ofReal x) *
                ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * ENNReal.ofReal w) * ENNReal.ofReal y =
              ENNReal.ofReal (Real.sqrt 2 * x * y * w) := by
            intro x y w hx hy
            calc ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * ENNReal.ofReal x) *
                  ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * ENNReal.ofReal w) * ENNReal.ofReal y
                = ((2 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (2 : ℝ≥0∞) ^ (1 / 4 : ℝ)) *
                    ENNReal.ofReal x * ENNReal.ofReal y * ENNReal.ofReal w := by
                  simp only [mul_left_comm, mul_comm]
              _ = ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal x *
                    ENNReal.ofReal y * ENNReal.ofReal w := by rw [h2]
              _ = ENNReal.ofReal (Real.sqrt 2 * x) * ENNReal.ofReal y * ENNReal.ofReal w := by
                  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
              _ = ENNReal.ofReal (Real.sqrt 2 * x * y) * ENNReal.ofReal w := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg 2) hx)]
              _ = ENNReal.ofReal (Real.sqrt 2 * x * y * w) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hx) hy)]
          exact hpack _ ‖gv‖ _ (Real.sqrt_nonneg _) (norm_nonneg _)
  have hint_abs : Integrable (fun x ↦ |openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x|) μ :=
    ⟨continuous_abs.comp_aestronglyMeasurable
        ((hu4.aestronglyMeasurable.mul (Lp.memLp gv).aestronglyMeasurable).mul
          hw4.aestronglyMeasurable), by
      change ∫⁻ x, ‖|openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x|‖ₑ ∂μ < ⊤
      simpa only [Real.enorm_eq_ofReal_abs, abs_abs] using hprod_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hofReal : ENNReal.ofReal (∫ x, |openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x| ∂μ) ≤
      ENNReal.ofReal (Real.sqrt 2 *
        Real.sqrt (‖openH1ZeroVal Ω u‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)) *
        ‖gv‖ *
        Real.sqrt (‖openH1ZeroVal Ω w‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 w‖ ^ 2 + ‖openH1ZeroGrad Ω 1 w‖ ^ 2))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine (lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)).le.trans hprod_le
    rw [Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))
      (Real.sqrt_nonneg _))).mp hofReal

end Ladyzhenskaya2D

/-! ### Section 3: Leray–Hopf compactness AND weak Navier–Stokes solution identification -/

section LerayHopfCompactness

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- Uniform `L^∞(0, T; H)` and `L²(0, T; V)` energy bounds for a sequence of Galerkin
Navier–Stokes curves with uniformly bounded initial energy and forcing. -/
theorem galerkin_ns_uniform_energy_bounds (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν T R₀ Rf : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {f : ℕ → ℝ → StrongDual ℝ V} {u u' : ℕ → ℝ → V}
    (hsol : ∀ n, IsNSEvolutionCurve B ι ν T (f n) (u n) (u' n))
    (hinit : ∀ n, ‖ι (u n 0)‖ ^ 2 ≤ R₀ ^ 2)
    (hforce : ∀ n, ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 ≤ Rf ^ 2) :
    let E : ℝ := R₀ ^ 2 + (1 / ν) * Rf ^ 2
    (∀ n, ∀ t ∈ Icc (0 : ℝ) T, ‖ι (u n t)‖ ^ 2 ≤ E) ∧
    (∀ n, ∫ s in (0 : ℝ)..T, ‖u n s‖ ^ 2 ≤ E / ν) := by
  intro E
  have hle_t : ∀ n, ∀ t ∈ Icc (0 : ℝ) T,
      ‖ι (u n t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u n s‖ ^ 2 ≤ E := fun n t ht ↦ by
    have hap := ns_evolution_apriori_bound hν (hsol n) ht
    have hft_le : ∫ s in (0 : ℝ)..t, ‖f n s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 := by
      have h1 : IntervalIntegrable (fun s ↦ ‖f n s‖ ^ 2) volume 0 t :=
        (((hsol n).cont_f.norm.pow 2).mono (by
          rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
      have h2 : IntervalIntegrable (fun s ↦ ‖f n s‖ ^ 2) volume t T :=
        (((hsol n).cont_f.norm.pow 2).mono (by
          rw [Set.uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hnn : 0 ≤ ∫ s in t..T, ‖f n s‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
      linarith
    have h1 := mul_le_mul_of_nonneg_left (hft_le.trans (hforce n)) (by positivity : 0 ≤ 1 / ν)
    dsimp only [E]; linarith [hinit n]
  refine ⟨fun n t ht ↦ ?_, fun n ↦ ?_⟩
  · have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, ‖u n s‖ ^ 2 :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    linarith [hle_t n t ht]
  · have hT_bd := hle_t n T (right_mem_Icc.mpr hT)
    rw [le_div_iff₀ hν]
    linarith [sq_nonneg ‖ι (u n T)‖]

/-- **2D Leray–Hopf strong `L²(0, T; H)` compactness theorem via `AubinLions.aubin_lions_lp`**. -/
theorem ns_2d_leray_hopf_compactness (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    (j : H →L[ℝ] StrongDual ℝ V)
    (hi : IsCompactOperator ι) (hj : Function.Injective j)
    (hdual : ∀ (h : H) (v : V), j h v = ⟪h, ι v⟫_ℝ)
    {ν T R₀ Rf C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (_hR₀ : 0 ≤ R₀) (hRf : 0 ≤ Rf) (hCL : 0 ≤ C_L)
    {f : ℕ → ℝ → StrongDual ℝ V} {u u' : ℕ → ℝ → V}
    (hsol : ∀ n, IsNSEvolutionCurve B ι ν T (f n) (u n) (u' n))
    (hinit : ∀ n, ‖ι (u n 0)‖ ^ 2 ≤ R₀ ^ 2)
    (hforce : ∀ n, ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 ≤ Rf ^ 2)
    (hLady : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      |B.form (u n t) (u n t) v| ≤ C_L * ‖ι (u n t)‖ * ‖u n t‖ * ‖v‖) :
    ∃ (φ : ℕ → ℕ) (w : Lp H (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) T))),
      StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ ι (u (φ n) t) - w t)
        (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) T))) atTop (𝓝 0) := by
  let E : ℝ := R₀ ^ 2 + (1 / ν) * Rf ^ 2
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨hH_bd, hV_bd⟩ := galerkin_ns_uniform_energy_bounds B ι hν hT.le hsol hinit hforce
  let M₀ : ℝ := Real.sqrt (E / ν)
  have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
  let M₁ : ℝ := Real.sqrt T * (Rf + (ν + C_L * Real.sqrt E) * M₀)
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hu_mem : ∀ n, MemLp (u n) (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) T)) := fun n ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsol n).cont_u
    exact MemLp.of_bound
      ((hsol n).cont_u.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)
  have hu_lp : ∀ n, ∫ t in Icc (0 : ℝ) T, ‖u n t‖ ^ (2 : ℝ) ≤ M₀ ^ (2 : ℝ) := fun n ↦ by
    have heq : ∫ t in Icc (0 : ℝ) T, ‖u n t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖u n t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
    simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [heq, show M₀ ^ (2 : ℕ) = E / ν from Real.sq_sqrt (by positivity)]
    exact hV_bd n
  let v : ℕ → ℝ → StrongDual ℝ V := fun n t ↦ j (ι (u' n t))
  have hv_int : ∀ n, IntegrableOn (v n) (Icc (0 : ℝ) T) volume := fun n ↦
    (j.continuous.comp_continuousOn
      (ι.continuous.comp_continuousOn (hsol n).cont_u')).integrableOn_Icc
  have hv_l1 : ∀ n, ∫ r in Icc (0 : ℝ) T, ‖v n r‖ ≤ M₁ := fun n ↦ by
    have hpt : ∀ r ∈ Icc (0 : ℝ) T,
        ‖v n r‖ ≤ ‖f n r‖ + (ν + C_L * Real.sqrt E) * ‖u n r‖ := fun r hr ↦ by
      have hH_le : ‖ι (u n r)‖ ≤ Real.sqrt E :=
        (Real.le_sqrt (norm_nonneg _) hE_nn).mpr (hH_bd n r hr)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      dsimp only [v]
      rw [hdual]
      have hpde := (hsol n).pde r hr w
      have heq : ⟪ι (u' n r), ι w⟫_ℝ = f n r w - ν * ⟪u n r, w⟫_ℝ - B.form (u n r) (u n r) w := by
        linarith
      rw [heq]
      have h1 : |f n r w| ≤ ‖f n r‖ * ‖w‖ := (f n r).le_opNorm w
      have h2 : |ν * ⟪u n r, w⟫_ℝ| ≤ ν * ‖u n r‖ * ‖w‖ := by
        rw [abs_mul, abs_of_pos hν]
        have := abs_real_inner_le_norm (u n r) w
        nlinarith
      have h3 : |B.form (u n r) (u n r) w| ≤ C_L * Real.sqrt E * ‖u n r‖ * ‖w‖ :=
        (hLady n r hr w).trans (by
          have ha := mul_le_mul_of_nonneg_left hH_le hCL
          have hb := mul_le_mul_of_nonneg_right ha (norm_nonneg (u n r))
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg w))
      have htri : |f n r w - ν * ⟪u n r, w⟫_ℝ - B.form (u n r) (u n r) w| ≤
          |f n r w| + |ν * ⟪u n r, w⟫_ℝ| + |B.form (u n r) (u n r) w| := by
        calc _ ≤ |f n r w - ν * ⟪u n r, w⟫_ℝ| + |B.form (u n r) (u n r) w| := abs_sub _ _
          _ ≤ |f n r w| + |ν * ⟪u n r, w⟫_ℝ| + |B.form (u n r) (u n r) w| := by
                linarith [abs_sub (f n r w) (ν * ⟪u n r, w⟫_ℝ)]
      rw [Real.norm_eq_abs]
      linarith
    have hcs_1 : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) →
        ∫ r in (0 : ℝ)..T, |g r| ≤ Real.sqrt T * Real.sqrt (∫ r in (0 : ℝ)..T, g r ^ 2) :=
      fun {g} hg ↦ by
        have h := intervalIntegral_abs_mul_le_sqrt hT.le (f := fun _ ↦ (1 : ℝ))
          continuousOn_const hg
        simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          mul_one] at h
        rwa [Real.sqrt_mul hT.le] at h
    have hv_c : ContinuousOn (v n) (Icc (0 : ℝ) T) :=
      j.continuous.comp_continuousOn (ι.continuous.comp_continuousOn (hsol n).cont_u')
    have hmono : ∫ r in Icc (0 : ℝ) T, ‖v n r‖ ≤
        ∫ r in (0 : ℝ)..T, (‖f n r‖ + (ν + C_L * Real.sqrt E) * ‖u n r‖) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact intervalIntegral.integral_mono_on hT.le
        ((hv_c.norm.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable)
        ((((hsol n).cont_f.norm).add (continuousOn_const.mul (hsol n).cont_u.norm)).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
        hpt
    have hsplit : ∫ r in (0 : ℝ)..T, (‖f n r‖ + (ν + C_L * Real.sqrt E) * ‖u n r‖) =
        (∫ r in (0 : ℝ)..T, |‖f n r‖|) +
        (ν + C_L * Real.sqrt E) * (∫ r in (0 : ℝ)..T, |‖u n r‖|) := by
      have hi_f : IntervalIntegrable (fun r ↦ ‖f n r‖) volume 0 T :=
        ((hsol n).cont_f.norm.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hi_u : IntervalIntegrable (fun r ↦ (ν + C_L * Real.sqrt E) * ‖u n r‖) volume 0 T :=
        ((continuousOn_const.mul (hsol n).cont_u.norm).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      rw [intervalIntegral.integral_add hi_f hi_u, intervalIntegral.integral_const_mul]
      simp only [abs_norm]
    have hcf : ∫ r in (0 : ℝ)..T, |‖f n r‖| ≤ Real.sqrt T * Rf :=
      (hcs_1 (hsol n).cont_f.norm).trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (hforce n)).trans_eq (Real.sqrt_sq hRf)) (Real.sqrt_nonneg _))
    have hcu : ∫ r in (0 : ℝ)..T, |‖u n r‖| ≤ Real.sqrt T * M₀ :=
      (hcs_1 (hsol n).cont_u.norm).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hV_bd n)) (Real.sqrt_nonneg _))
    calc ∫ r in Icc (0 : ℝ) T, ‖v n r‖
        ≤ (∫ r in (0 : ℝ)..T, |‖f n r‖|) +
            (ν + C_L * Real.sqrt E) * (∫ r in (0 : ℝ)..T, |‖u n r‖|) := by linarith
      _ ≤ Real.sqrt T * Rf + (ν + C_L * Real.sqrt E) * (Real.sqrt T * M₀) := by
            linarith [mul_le_mul_of_nonneg_left hcu (by positivity : 0 ≤ ν + C_L * Real.sqrt E)]
      _ = M₁ := by dsimp only [M₁]; ring
  have hftc : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      j (ι (u n t)) - j (ι (u n s)) = ∫ r in s..t, v n r := fun n s hs t ht ↦ by
    have hsub : uIcc s t ⊆ Icc (0 : ℝ) T := fun r hr ↦ by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hd : ∀ r ∈ uIcc s t, HasDerivAt (fun τ ↦ j (ι (u n τ))) (v n r) r := fun r hr ↦
      j.hasFDerivAt.comp_hasDerivAt r ((hsol n).hasDeriv r (hsub hr))
    have hiv : IntervalIntegrable (v n) volume s t :=
      ((j.continuous.comp_continuousOn
        (ι.continuous.comp_continuousOn (hsol n).cont_u')).mono hsub).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiv).symm
  exact aubin_lions_lp hi hj hT (by norm_num) hM₀_nn hM₁_nn hu_mem hu_lp hv_int hv_l1 hftc

/-- **Full 2D Leray–Hopf weak solution identification from Aubin–Lions compactness
(Temam 1997, Ch. III, Thm. 3.1):**
given a sequence of evolution curves `(u_n, u_n')` with uniformly bounded initial energy
`‖E.ι (u_n 0)‖ ≤ R₀`, `E.ι (u_n 0) → u₀` in `H`, forcing `f_n → f` in `L²(0, T; V*)`, and the
2D Ladyzhenskaya estimate on `B`, extracts a subsequence converging weakly in `L²(0, T; V)` and
strongly in `L²(0, T; H)` to a genuine **weak 2D Navier–Stokes solution** `(uLim, g)` with:
- `uLim ∈ L²(0, T; V)`,
- `‖E.ι (uLim s)‖ ≤ √E` a.e. (`uLim ∈ L^∞(0, T; H)`),
- exact weak 2D Navier–Stokes equation for ALL `v ∈ V` and `φ ∈ C¹([0, T])` with `φ T = 0`,
- `L²(0, T; V*)` weak time derivative `g = f - ν A uLim - B(uLim, uLim)` a.e.,
- Leray–Hopf energy bound `ν ∫₀ᵀ ‖uLim s‖² ≤ R₀² + ν⁻¹ ∫₀ᵀ ‖f s‖²`!
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
theorem ns_2d_leray_hopf_weak_sol_of_galerkin (E : EvolutionTriple V H)
    (B : NavierStokesConvection V) (hi : IsCompactOperator E.ι)
    {ν T R₀ Rf C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR₀ : 0 ≤ R₀) (hRf : 0 ≤ Rf) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    {u₀ : H} {f : ℕ → ℝ → StrongDual ℝ V}
    {fLim : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    {u u' : ℕ → ℝ → V}
    (hsol : ∀ n, IsNSEvolutionCurve B E.ι ν T (f n) (u n) (u' n))
    (hinit_bd : ∀ n, ‖E.ι (u n 0)‖ ^ 2 ≤ R₀ ^ 2)
    (hinit_lim : Tendsto (fun n ↦ E.ι (u n 0)) atTop (𝓝 u₀))
    (hforce_bd : ∀ n, ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 ≤ Rf ^ 2)
    (hforce_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T,
      ‖(InnerProductSpace.toDual ℝ V).symm (f n s) - fLim s‖ ^ 2) atTop (𝓝 0)) :
    let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    let E_bd : ℝ := R₀ ^ 2 + (1 / ν) * Rf ^ 2
    ∃ (φ : ℕ → ℕ) (uLim g : Lp V 2 μT),
      StrictMono φ ∧
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖E.ι (u (φ n) s - uLim s)‖ ^ 2) atTop (𝓝 0) ∧
      (∀ᵐ s ∂μT, ‖E.ι (uLim s)‖ ^ 2 ≤ E_bd) ∧
      (∫ s in (0 : ℝ)..T, ‖uLim s‖ ^ 2 ≤ E_bd / ν) ∧
      (∀ (v : V) (ψ : ℝ → ℝ),
        ContinuousOn ψ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt ψ (deriv ψ s) s) →
        ContinuousOn (deriv ψ) (Icc 0 T) →
        ψ T = 0 →
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (uLim s), E.ι v⟫_ℝ * deriv ψ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪uLim s, v⟫_ℝ * ψ s) +
          (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * ψ s) =
          ψ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪fLim s, v⟫_ℝ * ψ s) ∧
      (∀ᵐ s ∂μT, ∀ v : V,
        ⟪g s, v⟫_ℝ = ⟪fLim s, v⟫_ℝ - ν * ⟪uLim s, v⟫_ℝ - B.form (uLim s) (uLim s) v) := by
  intro μT E_bd
  have hE_nn : 0 ≤ E_bd := by dsimp only [E_bd]; positivity
  have hLady_self : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      |B.form (u n t) (u n t) v| ≤ C_L * ‖E.ι (u n t)‖ * ‖u n t‖ * ‖v‖ := fun n t _ v ↦
    ladyzhenskaya_self_bound B E.ι hLady (u n t) v
  obtain ⟨hH_bd, hV_bd⟩ := galerkin_ns_uniform_energy_bounds B E.ι hν hT.le hsol hinit_bd hforce_bd
  obtain ⟨φ₁, w_raw, hφ₁, hw_lim⟩ := ns_2d_leray_hopf_compactness B E.ι E.dualEmbed hi
    E.dualEmbed_injective (fun h v ↦ E.dualEmbed_apply h v) hν hT hR₀ hRf hCL hsol
    hinit_bd hforce_bd hLady_self
  have hw_mem : MemLp (w_raw : ℝ → H) 2 μT := by
    have h := Lp.memLp w_raw; rw [memLp_iff] at h ⊢
    have heq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    exact lt_of_eq_of_lt (congrArg (fun p ↦ eLpNorm (w_raw : ℝ → H) p μT) heq.symm) h
  let w : Lp H 2 μT := hw_mem.toLp w_raw
  have hu_mem : ∀ n, MemLp (u n) 2 μT := fun n ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsol n).cont_u
    exact MemLp.of_bound ((hsol n).cont_u.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)
  let uLp : ℕ → Lp V 2 μT := fun n ↦ (hu_mem n).toLp (u n)
  let M₀ : ℝ := Real.sqrt (E_bd / ν)
  have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
  have huLp_norm : ∀ n, ‖uLp n‖ ≤ M₀ := fun n ↦ by
    have hsq : ‖uLp n‖ ^ 2 ≤ M₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        show M₀ ^ 2 = E_bd / ν from Real.sq_sqrt (by positivity)]
      have heq : ∫ s, ⟪uLp n s, uLp n s⟫_ℝ ∂μT = ∫ s in (0 : ℝ)..T, ‖u n s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae ((hu_mem n).coeFn_toLp.mono fun s hs ↦ by
          dsimp only; rw [hs, real_inner_self_eq_norm_sq])
      rw [heq]; exact hV_bd n
    nlinarith [norm_nonneg (uLp n), hM₀_nn]
  have hbdd : Bornology.IsBounded (range fun n ↦ uLp (φ₁ n)) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M₀, by
      rintro _ ⟨n, rfl⟩; rw [mem_closedBall_zero_iff]; exact huLp_norm (φ₁ n)⟩
  obtain ⟨uLim, φ₂, hφ₂, hweak⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence (E := Lp V 2 μT) hbdd
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  -- Identify `w =ᵐ E.ι ∘ uLim`!
  have hι_mem : ∀ z : Lp V 2 μT, MemLp (fun s ↦ E.ι (z s)) 2 μT := fun z ↦
    ((Lp.memLp z).norm.const_mul ‖E.ι‖).mono'
      (E.ι.continuous.comp_aestronglyMeasurable (Lp.memLp z).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ E.ι.le_opNorm _)
  let ιLp : Lp V 2 μT →L[ℝ] Lp H 2 μT :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (hι_mem z).toLp _
        map_add' := fun z₁ z₂ ↦ Lp.ext (by
          filter_upwards [(hι_mem (z₁ + z₂)).coeFn_toLp, (hι_mem z₁).coeFn_toLp,
            (hι_mem z₂).coeFn_toLp, Lp.coeFn_add z₁ z₂,
            Lp.coeFn_add ((hι_mem z₁).toLp _) ((hι_mem z₂).toLp _)] with s h1 h2 h3 ha1 ha2
          rw [h1, ha2, Pi.add_apply, h2, h3, ha1, Pi.add_apply, map_add])
        map_smul' := fun r z ↦ Lp.ext (by
          filter_upwards [(hι_mem (r • z)).coeFn_toLp, (hι_mem z).coeFn_toLp,
            Lp.coeFn_smul r z, Lp.coeFn_smul r ((hι_mem z).toLp _)] with s h1 h2 hs1 hs2
          rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, map_smul]) }
      ‖E.ι‖ fun z ↦ by
        have hsq : ‖(hι_mem z).toLp (fun s ↦ E.ι (z s))‖ ^ 2 ≤ (‖E.ι‖ * ‖z‖) ^ 2 := by
          rw [mul_pow, ← real_inner_self_eq_norm_sq ((hι_mem z).toLp (fun s ↦ E.ι (z s))),
            ← real_inner_self_eq_norm_sq z, L2.inner_def, L2.inner_def, ← integral_const_mul]
          refine integral_mono_ae
            (((Lp.memLp ((hι_mem z).toLp (fun s ↦ E.ι (z s)))).integrable_norm_rpow
                (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
              (Eventually.of_forall fun s ↦ by
                dsimp only
                rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two,
                  real_inner_self_eq_norm_sq]))
            ((((Lp.memLp z).integrable_norm_rpow
                (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).congr
              (Eventually.of_forall fun s ↦ by
                dsimp only
                rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two,
                  real_inner_self_eq_norm_sq])).const_mul (‖E.ι‖ ^ 2)) ?_
          filter_upwards [(hι_mem z).coeFn_toLp] with s hs
          rw [hs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (E.ι.le_opNorm _) 2
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hw_tend : Tendsto (fun n ↦ ιLp (uLp (φ n))) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hw_lim.comp hφ₂.tendsto_atTop)
    simp only [ENNReal.toReal_zero] at hto
    refine hto.congr fun n ↦ ?_
    rw [Lp.norm_def]
    dsimp only [Function.comp_def]
    apply congrArg ENNReal.toReal
    have heq2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    refine (congrArg
      (fun p ↦ eLpNorm (fun t ↦ E.ι (u (φ₁ (φ₂ n)) t) - w_raw t) p μT) heq2).trans ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ιLp (uLp (φ n))) w, (hι_mem (uLp (φ n))).coeFn_toLp,
      (hu_mem (φ n)).coeFn_toLp, hw_mem.coeFn_toLp] with s h1 h2' h3 h4
    rw [h1, Pi.sub_apply]
    change E.ι (u (φ n) s) - w_raw s = ((hι_mem (uLp (φ n))).toLp _) s - w s
    rw [h2', h3, h4]
  have hw_eq : w = ιLp uLim := by
    have heq : ∀ ℓ : StrongDual ℝ (Lp H 2 μT), ℓ (w - ιLp uLim) = 0 := fun ℓ ↦ by
      rw [map_sub, sub_eq_zero]
      have h1 := (ℓ.continuous.tendsto w).comp hw_tend
      have h2 := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
        (ℓ.comp ιLp)).tendsto _).comp hweak
      exact tendsto_nhds_unique h1 h2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq (innerSL ℝ (w - ιLp uLim))))
  rw [hw_eq] at hw_tend
  have hstrong_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖E.ι (u (φ n) s - uLim s)‖ ^ 2)
      atTop (𝓝 0) := by
    have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend).pow 2
    simp only [zero_pow two_ne_zero] at hn
    refine hn.congr fun n ↦ ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ιLp (uLp (φ n))) (ιLp uLim),
      (hι_mem (uLp (φ n))).coeFn_toLp, (hι_mem uLim).coeFn_toLp,
      (hu_mem (φ n)).coeFn_toLp] with s h1 h2 h3 h4
    rw [real_inner_self_eq_norm_sq, h1, Pi.sub_apply]
    change ‖((hι_mem (uLp (φ n))).toLp _) s - ((hι_mem uLim).toLp _) s‖ ^ 2 = _
    rw [h2, h3, h4, map_sub]
  -- `L^∞(0, T; H)` bound on `uLim` via a.e. subsequence of `ιLp (uLp (φ n)) → ιLp uLim`.
  have hH_ae : ∀ᵐ s ∂μT, ‖E.ι (uLim s)‖ ^ 2 ≤ E_bd := by
    have htm : TendstoInMeasure μT (fun n ↦ (ιLp (uLp (φ n)) : ℝ → H)) atTop (ιLp uLim) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by
        have h := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend)
        rw [ENNReal.ofReal_zero] at h
        refine h.congr fun n ↦ ?_
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
        exact eLpNorm_congr_ae (Lp.coeFn_sub (ιLp (uLp (φ n))) (ιLp uLim)))
    obtain ⟨ψ, hψ, hψ_ae⟩ := htm.exists_seq_tendsto_ae
    have hae_k : ∀ᵐ s ∂μT, ∀ k, ιLp (uLp (φ (ψ k))) s = E.ι (u (φ (ψ k)) s) :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [(hι_mem (uLp (φ (ψ k)))).coeFn_toLp, (hu_mem (φ (ψ k))).coeFn_toLp]
          with s h1 h2
        exact h1.trans (congrArg E.ι h2)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_k, (hι_mem uLim).coeFn_toLp, hψ_ae]
      with s hs hk hu htend
    have hlim := (htend.norm.pow 2)
    have hlim' : Tendsto (fun k ↦ ‖E.ι (u (φ (ψ k)) s)‖ ^ 2) atTop (𝓝 (‖E.ι (uLim s)‖ ^ 2)) := by
      have hu' : (ιLp uLim) s = E.ι (uLim s) := hu
      have h1 : (fun k ↦ ‖(ιLp (uLp (φ (ψ k)))) s‖ ^ 2) = fun k ↦ ‖E.ι (u (φ (ψ k)) s)‖ ^ 2 := by
        ext k; rw [hk k]
      rw [← hu', ← h1]; exact hlim
    exact le_of_tendsto hlim' (Eventually.of_forall fun k ↦ hH_bd (φ (ψ k)) s hs)
  -- `L²(0, T; V)` energy bound on `uLim` via weak l.s.c.
  have hV_lim : ‖uLim‖ ≤ M₀ := by
    have hsq : ‖uLim‖ ^ 2 ≤ M₀ ^ 2 := by
      have h1 : ‖uLim‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖uLim s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT.le,
          ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
      rw [h1]
      refine leray_energy_lsc_L2 hT.le ⟨hT.le, le_rfl⟩ (fun n ↦ ?_) hweak
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
      change ∫ s, ‖uLp (φ n) s‖ ^ 2 ∂μT ≤ M₀ ^ 2
      have heq : ∫ s, ‖uLp (φ n) s‖ ^ 2 ∂μT = ∫ s in (0 : ℝ)..T, ‖u (φ n) s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae ((hu_mem (φ n)).coeFn_toLp.mono fun s hs ↦ by
          dsimp only [uLp]; rw [hs])
      rw [heq, show M₀ ^ 2 = E_bd / ν from Real.sq_sqrt (by positivity)]
      exact hV_bd (φ n)
    nlinarith [norm_nonneg uLim, hM₀_nn]
  have hV_lim_int : ∫ s in (0 : ℝ)..T, ‖uLim s‖ ^ 2 ≤ E_bd / ν := by
    have h1 : ‖uLim‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖uLim s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT.le,
        ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
    rw [← h1, show E_bd / ν = M₀ ^ 2 from (Real.sq_sqrt (by positivity)).symm]
    exact pow_le_pow_left₀ (norm_nonneg _) hV_lim 2
  -- Construct `g ∈ L²(0, T; V*)` weak time derivative.
  have hH_ae_sqrt : ∀ᵐ s ∂μT, ‖E.ι (uLim s)‖ ≤ Real.sqrt E_bd :=
    hH_ae.mono fun s hs ↦ (Real.le_sqrt (norm_nonneg _) hE_nn).mpr hs
  obtain ⟨g, hg⟩ := exists_ns_weak_time_deriv E B hT.le hCL hE_nn hLady fLim uLim hH_ae_sqrt
  -- Pass to the limit in the weak formulation!
  have hweak_sol : ∀ (v : V) (ψ : ℝ → ℝ),
      ContinuousOn ψ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivAt ψ (deriv ψ s) s) →
      ContinuousOn (deriv ψ) (Icc 0 T) →
      ψ T = 0 →
      -(∫ s in (0 : ℝ)..T, ⟪E.ι (uLim s), E.ι v⟫_ℝ * deriv ψ s) +
        ν * (∫ s in (0 : ℝ)..T, ⟪uLim s, v⟫_ℝ * ψ s) +
        (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * ψ s) =
        ψ 0 * ⟪u₀, E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪fLim s, v⟫_ℝ * ψ s := by
    intro v ψ hψ_c hψ_d hψ'_c hψT
    obtain ⟨Bψ_r, hBψ_r⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_c
    let Bψ : ℝ := max Bψ_r 0
    have hBψ_nn : 0 ≤ Bψ := le_max_right _ _
    have hBψ : ∀ s ∈ Icc 0 T, |ψ s| ≤ Bψ := fun s hs ↦
      (by simpa only [Real.norm_eq_abs] using hBψ_r s hs : |ψ s| ≤ Bψ_r).trans (le_max_left _ _)
    obtain ⟨Bd_r, hBd_r⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ'_c
    let Bd : ℝ := max Bd_r 0
    have hBd_nn : 0 ≤ Bd := le_max_right _ _
    have hBd : ∀ s ∈ Icc 0 T, |deriv ψ s| ≤ Bd := fun s hs ↦
      (by simpa only [Real.norm_eq_abs] using hBd_r s hs : |deriv ψ s| ≤ Bd_r).trans
        (le_max_left _ _)
    have hweak_n : ∀ n,
        -(∫ s in (0 : ℝ)..T, ⟪E.ι (uLp (φ n) s), E.ι v⟫_ℝ * deriv ψ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪uLp (φ n) s, v⟫_ℝ * ψ s) +
          (∫ s in (0 : ℝ)..T, B.form (uLp (φ n) s) (uLp (φ n) s) v * ψ s) =
          ψ 0 * ⟪E.ι (u (φ n) 0), E.ι v⟫_ℝ + ∫ s in (0 : ℝ)..T, f (φ n) s v * ψ s := fun n ↦ by
      have hibp : ∫ s in (0 : ℝ)..T, ⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ * ψ s =
          -ψ 0 * ⟪E.ι (u (φ n) 0), E.ι v⟫_ℝ -
            ∫ s in (0 : ℝ)..T, ⟪E.ι (u (φ n) s), E.ι v⟫_ℝ * deriv ψ s := by
        have hpd : ∀ s ∈ uIcc (0 : ℝ) T,
            HasDerivAt (fun r ↦ ⟪E.ι (u (φ n) r), E.ι v⟫_ℝ * ψ r)
              (⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ * ψ s + ⟪E.ι (u (φ n) s), E.ι v⟫_ℝ * deriv ψ s) s :=
          fun s hs ↦ by
            rw [uIcc_of_le hT.le] at hs
            exact (((hsol (φ n)).hasDeriv s hs).inner ℝ (hasDerivAt_const s (E.ι v))).congr_deriv
              (by simp) |>.mul (hψ_d s hs)
        have hi1 : IntervalIntegrable (fun s ↦ ⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ * ψ s) volume 0 T :=
          (((E.ι.continuous.comp_continuousOn (hsol (φ n)).cont_u').inner continuousOn_const).mul
            hψ_c |>.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s ↦ ⟪E.ι (u (φ n) s), E.ι v⟫_ℝ * deriv ψ s) volume 0 T :=
          (((E.ι.continuous.comp_continuousOn (hsol (φ n)).cont_u).inner continuousOn_const).mul
            hψ'_c |>.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpd (hi1.add hi2)
        rw [hψT, mul_zero, zero_sub, intervalIntegral.integral_add hi1 hi2] at hftc
        linarith
      have hcongr1 : ∫ s in (0 : ℝ)..T, ⟪E.ι (uLp (φ n) s), E.ι v⟫_ℝ * deriv ψ s =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (u (φ n) s), E.ι v⟫_ℝ * deriv ψ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae ((hu_mem (φ n)).coeFn_toLp.mono fun s hs ↦ by
          dsimp only [uLp]; rw [hs])
      have hcongr2 : ∫ s in (0 : ℝ)..T, ⟪uLp (φ n) s, v⟫_ℝ * ψ s =
          ∫ s in (0 : ℝ)..T, ⟪u (φ n) s, v⟫_ℝ * ψ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae ((hu_mem (φ n)).coeFn_toLp.mono fun s hs ↦ by
          dsimp only [uLp]; rw [hs])
      have hcongr3 : ∫ s in (0 : ℝ)..T, B.form (uLp (φ n) s) (uLp (φ n) s) v * ψ s =
          ∫ s in (0 : ℝ)..T, B.form (u (φ n) s) (u (φ n) s) v * ψ s := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae ((hu_mem (φ n)).coeFn_toLp.mono fun s hs ↦ by
          dsimp only [uLp]; rw [hs])
      have hpde_int : (∫ s in (0 : ℝ)..T, ⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ * ψ s) +
          ν * (∫ s in (0 : ℝ)..T, ⟪u (φ n) s, v⟫_ℝ * ψ s) +
          (∫ s in (0 : ℝ)..T, B.form (u (φ n) s) (u (φ n) s) v * ψ s) =
          ∫ s in (0 : ℝ)..T, f (φ n) s v * ψ s := by
        have hi1 : IntervalIntegrable (fun s ↦ ⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ * ψ s) volume 0 T :=
          (((E.ι.continuous.comp_continuousOn (hsol (φ n)).cont_u').inner continuousOn_const).mul
            hψ_c |>.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s ↦ ν * (⟪u (φ n) s, v⟫_ℝ * ψ s)) volume 0 T :=
          ((continuousOn_const.mul (((hsol (φ n)).cont_u.inner continuousOn_const).mul hψ_c)).mono
            (by rw [uIcc_of_le hT.le])).intervalIntegrable
        have hi3 : IntervalIntegrable (fun s ↦ B.form (u (φ n) s) (u (φ n) s) v * ψ s) volume 0 T :=
          ((((B.form.continuous.comp_continuousOn (hsol (φ n)).cont_u).clm_apply
            (hsol (φ n)).cont_u).clm_apply continuousOn_const).mul hψ_c |>.mono
            (by rw [uIcc_of_le hT.le])).intervalIntegrable
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2,
          ← intervalIntegral.integral_add (hi1.add hi2) hi3]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hT.le] at hs
        have hp := (hsol (φ n)).pde s hs v
        have hpe : ⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ + ν * ⟪u (φ n) s, v⟫_ℝ +
            B.form (u (φ n) s) (u (φ n) s) v = f (φ n) s v := by
          simpa only [real_inner_comm (E.ι v)] using hp
        calc ⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ * ψ s + ν * (⟪u (φ n) s, v⟫_ℝ * ψ s) +
              B.form (u (φ n) s) (u (φ n) s) v * ψ s
            = (⟪E.ι (u' (φ n) s), E.ι v⟫_ℝ + ν * ⟪u (φ n) s, v⟫_ℝ +
                B.form (u (φ n) s) (u (φ n) s) v) * ψ s := by ring
          _ = f (φ n) s v * ψ s := congrArg (· * ψ s) hpe
      rw [hcongr1, hcongr2, hcongr3]; linarith
    have hstr_uLp : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖E.ι (uLp (φ n) s - uLim s)‖ ^ 2)
        atTop (𝓝 0) :=
      hstrong_int.congr fun n ↦ by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact integral_congr_ae ((hu_mem (φ n)).coeFn_toLp.mono fun s hs ↦ by
          dsimp only [uLp]; rw [hs])
    have hB_lim := ns_convection_limit_L2 B E.ι hT.le hM₀_nn hCL hLady
      (fun n ↦ huLp_norm (φ n)) hV_lim hstr_uLp v hψ_c
    have h1_mem : MemLp (fun s ↦ deriv ψ s • (InnerProductSpace.toDual ℝ V).symm
        (E.dualEmbed (E.ι v))) 2 μT :=
      MemLp.of_bound
        ((hψ'_c.aestronglyMeasurable measurableSet_Icc).smul aestronglyMeasurable_const)
        (Bd * ‖(InnerProductSpace.toDual ℝ V).symm (E.dualEmbed (E.ι v))‖)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hBd s hs) (norm_nonneg _))
    have h2_mem : MemLp (fun s ↦ ψ s • v) 2 μT :=
      MemLp.of_bound
        ((hψ_c.aestronglyMeasurable measurableSet_Icc).smul aestronglyMeasurable_const)
        (Bψ * ‖v‖) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hBψ s hs) (norm_nonneg _))
    have hL1_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ⟪E.ι (uLp (φ n) s), E.ι v⟫_ℝ * deriv ψ s)
        atTop (𝓝 (∫ s in (0 : ℝ)..T, ⟪E.ι (uLim s), E.ι v⟫_ℝ * deriv ψ s)) := by
      have heq : ∀ z : Lp V 2 μT, ⟪z, h1_mem.toLp _⟫_ℝ =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (z s), E.ι v⟫_ℝ * deriv ψ s := fun z ↦ by
        rw [L2.inner_def, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae (h1_mem.coeFn_toLp.mono fun s hs ↦ ?_)
        dsimp only; rw [hs, real_inner_smul_right]
        have hr : ⟪z s, (InnerProductSpace.toDual ℝ V).symm (E.dualEmbed (E.ι v))⟫_ℝ =
            ⟪E.ι (z s), E.ι v⟫_ℝ := by
          rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
          have := congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ (z s))
            ((InnerProductSpace.toDual ℝ V).apply_symm_apply (E.dualEmbed (E.ι v)))
          rw [this, E.dualEmbed_apply, real_inner_comm]
        rw [hr]; ring
      have heq' : ∀ z : Lp V 2 μT, ⟪h1_mem.toLp _, z⟫_ℝ =
          ∫ s in (0 : ℝ)..T, ⟪E.ι (z s), E.ι v⟫_ℝ * deriv ψ s := fun z ↦
        (real_inner_comm _ _).trans (heq z)
      have hw := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
        (innerSL ℝ (h1_mem.toLp _))).tendsto _).comp hweak
      change Tendsto (fun n ↦ ⟪h1_mem.toLp _, uLp (φ n)⟫_ℝ) atTop
        (𝓝 ⟪h1_mem.toLp _, uLim⟫_ℝ) at hw
      simpa only [heq'] using hw
    have hL2_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ⟪uLp (φ n) s, v⟫_ℝ * ψ s)
        atTop (𝓝 (∫ s in (0 : ℝ)..T, ⟪uLim s, v⟫_ℝ * ψ s)) := by
      have heq : ∀ z : Lp V 2 μT, ⟪z, h2_mem.toLp _⟫_ℝ =
          ∫ s in (0 : ℝ)..T, ⟪z s, v⟫_ℝ * ψ s := fun z ↦ by
        rw [L2.inner_def, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae (h2_mem.coeFn_toLp.mono fun s hs ↦ ?_)
        dsimp only; rw [hs, real_inner_smul_right]; ring
      have heq' : ∀ z : Lp V 2 μT, ⟪h2_mem.toLp _, z⟫_ℝ =
          ∫ s in (0 : ℝ)..T, ⟪z s, v⟫_ℝ * ψ s := fun z ↦
        (real_inner_comm _ _).trans (heq z)
      have hw := ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp V 2 μT)).flip
        (innerSL ℝ (h2_mem.toLp _))).tendsto _).comp hweak
      change Tendsto (fun n ↦ ⟪h2_mem.toLp _, uLp (φ n)⟫_ℝ) atTop
        (𝓝 ⟪h2_mem.toLp _, uLim⟫_ℝ) at hw
      simpa only [heq'] using hw
    have hf_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, f (φ n) s v * ψ s)
        atTop (𝓝 (∫ s in (0 : ℝ)..T, ⟪fLim s, v⟫_ℝ * ψ s)) := by
      have hsub : Tendsto (fun n ↦ (∫ s in (0 : ℝ)..T, f (φ n) s v * ψ s) -
          (∫ s in (0 : ℝ)..T, ⟪fLim s, v⟫_ℝ * ψ s)) atTop (𝓝 0) := by
        have hrhs : Tendsto (fun n ↦ Bψ * ‖v‖ * Real.sqrt T *
            Real.sqrt (∫ s in (0 : ℝ)..T,
              ‖(InnerProductSpace.toDual ℝ V).symm (f (φ n) s) - fLim s‖ ^ 2)) atTop (𝓝 0) := by
          have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
            (hforce_lim.comp hφ.tendsto_atTop)
          simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using hs.const_mul _
        refine squeeze_zero_norm (fun n ↦ ?_) hrhs
        let gn : ℝ → V := fun s ↦ (InnerProductSpace.toDual ℝ V).symm (f (φ n) s)
        have hgn_c : ContinuousOn gn (Icc 0 T) :=
          (InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn (hsol (φ n)).cont_f
        have hi1 : IntervalIntegrable (fun s ↦ f (φ n) s v * ψ s) volume 0 T :=
          ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
            ((hsol (φ n)).cont_f.prodMk continuousOn_const)).mul hψ_c |>.mono
            (by rw [uIcc_of_le hT.le])).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s ↦ ⟪fLim s, v⟫_ℝ * ψ s) volume 0 T := by
          have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
            (IntegrableOn.mono_set
              ((((Lp.memLp fLim).integrable (by norm_num)).norm.const_mul (‖v‖ * Bψ)).mono'
                (((Lp.memLp fLim).aestronglyMeasurable.inner aestronglyMeasurable_const).mul
                  (hψ_c.aestronglyMeasurable measurableSet_Icc))
                ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                  rw [norm_mul, Real.norm_eq_abs]
                  exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBψ s hs)
                    (abs_nonneg _) (by positivity)).trans_eq (by ring)))
              Ioc_subset_Icc_self)
        rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub hi1 hi2]
        have hpt : ∀ s ∈ Icc 0 T, |f (φ n) s v * ψ s - ⟪fLim s, v⟫_ℝ * ψ s| ≤
            Bψ * ‖v‖ * ‖gn s - fLim s‖ := fun s hs ↦ by
          have hr : f (φ n) s v = ⟪gn s, v⟫_ℝ := by
            dsimp only [gn]; rw [← InnerProductSpace.toDual_apply_apply]
            exact (congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ v)
              ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)).symm
          rw [hr, ← sub_mul, ← inner_sub_left, abs_mul]
          exact (mul_le_mul (abs_real_inner_le_norm _ _) (hBψ s hs)
            (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hsq_int : IntegrableOn (fun s ↦ ‖gn s - fLim s‖ ^ 2) (Icc 0 T) volume := by
          have hm1 : MemLp gn 2 μT := by
            obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgn_c
            exact MemLp.of_bound (hgn_c.aestronglyMeasurable measurableSet_Icc) C
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hC s hs)
          exact ((hm1.sub (Lp.memLp fLim)).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun _ ↦ Real.rpow_two _)
        have h1_int : IntegrableOn (fun s ↦ ‖gn s - fLim s‖) (Icc 0 T) volume := by
          have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
          exact ((hgn_c.aestronglyMeasurable measurableSet_Icc).sub
            (Lp.memLp fLim).aestronglyMeasurable) |> fun hm ↦
            ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).add hsq_int).mono' hm.norm
              (Eventually.of_forall fun s ↦ by
                rw [Real.norm_eq_abs, abs_norm]; dsimp only [Pi.add_apply]
                nlinarith [sq_nonneg (‖gn s - fLim s‖ - 1)])
        have hcs : ∫ s in (0 : ℝ)..T, ‖gn s - fLim s‖ ≤
            Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖gn s - fLim s‖ ^ 2) := by
          have hset : ∀ r : ℝ, 0 ≤ r ^ 2 * T - 2 * r * (∫ s in Icc 0 T, ‖gn s - fLim s‖) +
              (∫ s in Icc 0 T, ‖gn s - fLim s‖ ^ 2) := fun r ↦ by
            have hnn : 0 ≤ ∫ s in Icc 0 T, (r - ‖gn s - fLim s‖) ^ 2 :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have hexp : (fun s ↦ (r - ‖gn s - fLim s‖) ^ 2) =
                fun s ↦ r ^ 2 - 2 * r * ‖gn s - fLim s‖ + ‖gn s - fLim s‖ ^ 2 := by ext s; ring
            rw [hexp,
              integral_add (f := fun s ↦ r ^ 2 - 2 * r * ‖gn s - fLim s‖)
                (g := fun s ↦ ‖gn s - fLim s‖ ^ 2)
                ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub (h1_int.const_mul _))
                hsq_int,
              integral_sub (f := fun _ ↦ r ^ 2)
                (g := fun s ↦ 2 * r * ‖gn s - fLim s‖)
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) (h1_int.const_mul _),
              setIntegral_const, show volume.real (Icc (0 : ℝ) T) = T by
                simp [Measure.real, Real.volume_Icc, hT.le], smul_eq_mul,
              integral_const_mul] at hnn
            linarith
          set C := ∫ s in Icc 0 T, ‖gn s - fLim s‖
          set B_ := ∫ s in Icc 0 T, ‖gn s - fLim s‖ ^ 2
          have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
          have hB : 0 ≤ B_ := integral_nonneg fun _ ↦ sq_nonneg _
          have hsq : C ^ 2 ≤ T * B_ := by
            have h0 := hset (C / T)
            have hr : T * ((C / T) ^ 2 * T - 2 * (C / T) * C + B_) = T * B_ - C ^ 2 := by
              field_simp [hT.ne']; ring
            linarith [mul_nonneg hT.le h0, hr]
          rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
            ← Real.sqrt_mul hT.le]
          exact (Real.le_sqrt hC (mul_nonneg hT.le hB)).mpr hsq
        calc |∫ s in (0 : ℝ)..T, (f (φ n) s v * ψ s - ⟪fLim s, v⟫_ℝ * ψ s)|
            ≤ ∫ s in (0 : ℝ)..T, |f (φ n) s v * ψ s - ⟪fLim s, v⟫_ℝ * ψ s| :=
              intervalIntegral.abs_integral_le_integral_abs hT.le
          _ ≤ ∫ s in (0 : ℝ)..T, Bψ * ‖v‖ * ‖gn s - fLim s‖ :=
              intervalIntegral.integral_mono_on hT.le (hi1.sub hi2).abs
                (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
                  (IntegrableOn.mono_set h1_int Ioc_subset_Icc_self)).const_mul (Bψ * ‖v‖)) hpt
          _ = Bψ * ‖v‖ * ∫ s in (0 : ℝ)..T, ‖gn s - fLim s‖ :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ Bψ * ‖v‖ * (Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖gn s - fLim s‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = _ := by ring
      simpa only [sub_add_cancel, zero_add] using
        hsub.add_const (∫ s in (0 : ℝ)..T, ⟪fLim s, v⟫_ℝ * ψ s)
    have hLHS := (hL1_lim.neg.add (hL2_lim.const_mul ν)).add hB_lim
    have hRHS :=
      (((hinit_lim.comp hφ.tendsto_atTop).inner
        (tendsto_const_nhds (x := E.ι v))).const_mul (ψ 0)).add hf_lim
    exact tendsto_nhds_unique (hLHS.congr fun n ↦ hweak_n n) hRHS
  exact ⟨φ, uLim, g, hφ, hstrong_int, hH_ae, hV_lim_int, hweak_sol, hg⟩

end LerayHopfCompactness

end OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf
