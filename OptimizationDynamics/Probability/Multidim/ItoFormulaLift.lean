/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry
import OptimizationDynamics.Probability.Multidim.ItoFormulaCore

/-! # Approximation Infrastructure for the General `L²` Multidimensional Itô Formula (`4.20`)

This module provides the `L¹`/`L²` approximation, continuity, and integrability lemmas used to lift
`multi_ito_formula_simple` from `T`-bounded simple predictable coefficients to general
`PredictableL2 μ ℱ T` drift and diffusion kernels.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section ItoFormulaLiftHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Helper abbreviation for the `a`-th coordinate diffusion kernel `(∂_a F)(s, X_s) H_{a,j}(s)` in
`PredictableL2 μ ℱ T`. -/
abbrev multiItoDiffTerm (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) (F : MultiItoSmoothData d)
    {X : ℝ≥0 → Ω → MultiState d} (hX : IsStronglyPredictable ℱ X)
    (a : Fin d) (φ : PredictableL2 μ ℱ T) : PredictableL2 μ ℱ T :=
  (multiItoDiffTerm_memLp (μ := μ) T ℱ F hX a φ).toLp _

private lemma timeMeasure_restrict_Ioc_singleton (T t : ℝ≥0) :
    (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) {t} = 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [Measure.restrict_apply (MeasurableSet.singleton 0)]
    have hdisj : ({0} : Set ℝ≥0) ∩ Set.Ioc 0 T = ∅ := by ext x; simp
    rw [hdisj, measure_empty]
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht
    have hle : ∀ n : ℕ, timeMeasure {t} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      let a : ℝ≥0 := ⟨max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)), le_max_left _ _⟩
      have ha_lt : a < t := by
        rw [← NNReal.coe_lt_coe]
        change max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)) < t
        refine max_lt (NNReal.coe_pos.mpr ht_pos) ?_
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      calc timeMeasure {t}
          ≤ timeMeasure (Set.Ioc a t) := measure_mono (Set.singleton_subset_iff.mpr ⟨ha_lt, le_rfl⟩)
        _ = ENNReal.ofReal ((t : ℝ) - (a : ℝ)) := timeMeasure_Ioc a t
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (a : ℝ) := le_max_right _ _
            linarith
    have ht0 : timeMeasure {t} = 0 := by
      refine le_antisymm ?_ (zero_le (a := timeMeasure {t}))
      have h_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero, one_div] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      exact le_of_tendsto_of_tendsto tendsto_const_nhds h_lim (Eventually.of_forall hle)
    rw [Measure.restrict_apply (MeasurableSet.singleton t)]
    exact le_antisymm ((measure_mono Set.inter_subset_left).trans ht0.le)
      (zero_le (a := timeMeasure ({t} ∩ Set.Ioc 0 T)))

/-- Continuity in `t ∈ [0, T]` of `t ↦ ∫ s in Ioc 0 t, g s ∂timeMeasure` for any function `g`
integrable on `(0, T]`. -/
lemma continuousOn_setIntegral_Ioc_of_integrableOn (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg_int : IntegrableOn g (Set.Ioc (0 : ℝ≥0) T) timeMeasure) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂timeMeasure)
      (Set.Icc (0 : ℝ≥0) T) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let ν := timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)
  let F_err : ℝ≥0 → ℝ≥0 → ℝ := fun u s ↦
    (Set.Ioc (min u t) (max u t)).indicator (fun r ↦ |g r|) s
  have hF_meas : ∀ u, AEStronglyMeasurable (F_err u) ν := fun u ↦
    hg_int.aestronglyMeasurable.norm.indicator measurableSet_Ioc
  have hF_bound : ∀ u, ∀ᵐ s ∂ν, ‖F_err u s‖ ≤ |g s| := fun u ↦ ae_of_all _ fun s ↦ by
    by_cases hs : s ∈ Set.Ioc (min u t) (max u t)
    · simp [F_err, hs, abs_abs]
    · simp [F_err, hs, abs_nonneg]
  have h_ae_lim : ∀ᵐ s ∂ν, Tendsto (fun u ↦ F_err u s) (𝓝[Set.Icc (0 : ℝ≥0) T] t) (𝓝 0) := by
    have hne : ∀ᵐ s ∂ν, s ≠ t := by
      change ν ({s | ¬ s ≠ t}) = 0
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        timeMeasure_restrict_Ioc_singleton T t
    filter_upwards [hne] with s hs_ne
    have h_ev : ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ≥0) T] t, F_err u s = 0 := by
      have hball : {u : ℝ≥0 | dist u t < dist s t / 2} ∈ 𝓝 t :=
        Metric.ball_mem_nhds t (half_pos (dist_pos.mpr hs_ne))
      filter_upwards [nhdsWithin_le_nhds hball] with u hu
      have hnot : s ∉ Set.Ioc (min u t) (max u t) := by
        intro ⟨h1, h2⟩
        have hdist : dist s t ≤ dist u t := by
          rcases le_total u t with hut | htu
          · rw [min_eq_left hut] at h1
            rw [max_eq_right hut] at h2
            rw [NNReal.dist_eq, NNReal.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h2)),
              abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hut))]
            linarith [show (u : ℝ) ≤ s from NNReal.coe_le_coe.mpr h1.le]
          · rw [min_eq_right htu] at h1
            rw [max_eq_left htu] at h2
            rw [NNReal.dist_eq, NNReal.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h1.le)),
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htu))]
            linarith [show (s : ℝ) ≤ u from NNReal.coe_le_coe.mpr h2]
        linarith [show dist u t < dist s t / 2 from hu, dist_pos.mpr hs_ne]
      simp [F_err, hnot]
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have h_tend_zero : Tendsto (fun u ↦ ∫ s, F_err u s ∂ν) (𝓝[Set.Icc (0 : ℝ≥0) T] t) (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (F := F_err)
      (fun r ↦ |g r|) (l := 𝓝[Set.Icc (0 : ℝ≥0) T] t) (μ := ν)
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hg_int.norm h_ae_lim
    simpa using hlim
  have h_le_err : ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ≥0) T] t,
      ‖(∫ s in Set.Ioc (0 : ℝ≥0) u, g s ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂timeMeasure)‖ ≤ ∫ s, F_err u s ∂ν := by
    refine eventually_nhdsWithin_of_forall fun u hu ↦ ?_
    rw [Real.norm_eq_abs]
    have h_eq_ind : ∀ a b : ℝ≥0, b ≤ T →
        ∫ s in Set.Ioc a b, |g s| ∂timeMeasure =
          ∫ s, (Set.Ioc a b).indicator (fun r ↦ |g r|) s ∂ν := by
      intro a b hbT
      have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc (zero_le (a := a)) hbT
      calc ∫ s in Set.Ioc a b, |g s| ∂timeMeasure
          = ∫ s in Set.Ioc a b, |g s| ∂ν := by
              change _ = ∫ s in Set.Ioc a b, |g s| ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T))
              rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
        _ = ∫ s, (Set.Ioc a b).indicator (fun r ↦ |g r|) s ∂ν :=
            (integral_indicator (μ := ν) measurableSet_Ioc).symm
    rcases le_total u t with hut | htu
    · have h_it : IntegrableOn g (Set.Ioc (0 : ℝ≥0) t) timeMeasure :=
        hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
      have h_iu : IntegrableOn g (Set.Ioc (0 : ℝ≥0) u) timeMeasure :=
        hg_int.mono_set (Set.Ioc_subset_Ioc_right hu.2)
      have h_ut : IntegrableOn g (Set.Ioc u t) timeMeasure :=
        h_it.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := u)))
      have hsplit : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 u ∪ Set.Ioc u t :=
        (Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := u)) hut).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) u) (Set.Ioc u t) :=
        Set.Ioc_disjoint_Ioc_of_le (le_refl u)
      have hdiff : (∫ s in Set.Ioc (0 : ℝ≥0) u, g s ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂timeMeasure) =
          - ∫ s in Set.Ioc u t, g s ∂timeMeasure := by
        conv_lhs => rw [hsplit, setIntegral_union hdisj measurableSet_Ioc h_iu h_ut]
        ring
      rw [hdiff, abs_neg, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [Real.norm_eq_abs, F_err, min_eq_left hut, max_eq_right hut]
      exact h_eq_ind u t ht.2
    · have h_iu : IntegrableOn g (Set.Ioc (0 : ℝ≥0) u) timeMeasure :=
        hg_int.mono_set (Set.Ioc_subset_Ioc_right hu.2)
      have h_it : IntegrableOn g (Set.Ioc (0 : ℝ≥0) t) timeMeasure :=
        hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
      have h_tu : IntegrableOn g (Set.Ioc t u) timeMeasure :=
        h_iu.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := t)))
      have hsplit : Set.Ioc (0 : ℝ≥0) u = Set.Ioc 0 t ∪ Set.Ioc t u :=
        (Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := t)) htu).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) t) (Set.Ioc t u) :=
        Set.Ioc_disjoint_Ioc_of_le (le_refl t)
      have hdiff : (∫ s in Set.Ioc (0 : ℝ≥0) u, g s ∂timeMeasure) -
          (∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂timeMeasure) =
          ∫ s in Set.Ioc t u, g s ∂timeMeasure := by
        conv_lhs => rw [hsplit, setIntegral_union hdisj measurableSet_Ioc h_it h_tu]
        ring
      rw [hdiff, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [Real.norm_eq_abs, F_err, min_eq_right htu, max_eq_left htu]
      exact h_eq_ind t u hu.2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_le_err h_tend_zero

/-- Spatial global Lipschitz bound for `F ∈ C^{1,2}_b`: `|F.f t x - F.f t y| ≤ F.bound * ‖x - y‖`.
-/
lemma MultiItoSmoothData.abs_sub_le {d : ℕ} (F : MultiItoSmoothData d)
    (t : ℝ) (x y : MultiState d) :
    |F.f t x - F.f t y| ≤ F.bound * ‖x - y‖ := by
  have hdiff : ∀ z ∈ (Set.univ : Set (MultiState d)),
      DifferentiableAt ℝ (fun w : MultiState d ↦ F.f t w) z :=
    fun z _ ↦ (F.hasFDerivAt_x t z).differentiableAt
  have hbound : ∀ z ∈ (Set.univ : Set (MultiState d)),
      ‖fderiv ℝ (fun w ↦ F.f t w) z‖ ≤ F.bound := by
    intro z _
    rw [(F.hasFDerivAt_x t z).fderiv]
    exact F.fx_bound t z
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (x := y) (y := x) trivial trivial
  simpa [Real.norm_eq_abs] using hmv

/-- Temporal global Lipschitz bound for `F ∈ C^{1,2}_b`: `|F.f t x - F.f s x| ≤ F.bound * |t - s|`.
-/
lemma MultiItoSmoothData.abs_sub_time_le {d : ℕ} (F : MultiItoSmoothData d)
    (t s : ℝ) (x : MultiState d) :
    |F.f t x - F.f s x| ≤ F.bound * |t - s| := by
  have hdiff : ∀ r ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ F.f u x) r :=
    fun r _ ↦ (F.hasDerivAt_t r x).differentiableAt
  have hbound : ∀ r ∈ (Set.univ : Set ℝ), ‖deriv (fun u ↦ F.f u x) r‖ ≤ F.bound := by
    intro r _
    rw [(F.hasDerivAt_t r x).deriv, Real.norm_eq_abs]
    exact F.ft_bound r x
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (x := s) (y := t) trivial trivial
  simpa [Real.norm_eq_abs] using hmv

lemma scalarDriftMod_sub_ae (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g₁ g₂ : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      scalarDriftMod T ℱ g₁ t ω - scalarDriftMod T ℱ g₂ t ω =
        scalarDriftMod T ℱ (g₁ - g₂) t ω := by
  have h1 := scalarDriftMod_eq_setIntegral_all T ℱ g₁
  have h2 := scalarDriftMod_eq_setIntegral_all T ℱ g₂
  have h12 := scalarDriftMod_eq_setIntegral_all T ℱ (g₁ - g₂)
  have h_sub_trim : (⇑(g₁ - g₂) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ ⇑g₁ z - ⇑g₂ z := Lp.coeFn_sub g₁ g₂
  have h_sub_prod : (⇑(g₁ - g₂) : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ ⇑g₁ z - ⇑g₂ z := ae_eq_of_ae_eq_trim h_sub_trim
  have h_swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_sub_prod
  have h_slice_sub : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T),
      ⇑(g₁ - g₂) (s, ω) = ⇑g₁ (s, ω) - ⇑g₂ (s, ω) :=
    Measure.ae_ae_of_ae_prod h_swap
  have h1_prod := (memLp_prod_of_lp T ℱ g₁).integrable one_le_two
  have h2_prod := (memLp_prod_of_lp T ℱ g₂).integrable one_le_two
  filter_upwards [h1, h2, h12, h_slice_sub, h1_prod.prod_left_ae, h2_prod.prod_left_ae] with
      ω hω1 hω2 hω12 hsub hi1 hi2 t htT
  rw [hω1 t htT, hω2 t htT, hω12 t htT]
  have hi1_t : IntegrableOn (fun s ↦ ⇑g₁ (s, ω)) (Set.Ioc 0 t) timeMeasure :=
    hi1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  have hi2_t : IntegrableOn (fun s ↦ ⇑g₂ (s, ω)) (Set.Ioc 0 t) timeMeasure :=
    hi2.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  rw [← integral_sub hi1_t hi2_t]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hsub_t : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 t)),
      ⇑(g₁ - g₂) (s, ω) = ⇑g₁ (s, ω) - ⇑g₂ (s, ω) :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) hsub
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub_t] with s hs_mem hs
  exact (hs_mem hs).symm

/-- `L²` approximation bound between simple-coefficient multidimensional step processes and a
general `L²` Itô process. -/
lemma stepMultiProcess_sub_multiItoProcess_l2_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) {X₀ : Ω → MultiState d}
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hU : ∀ a, ‖simpleAssemblyT (μ := μ) T ℱ (U a) - b a‖ ≤ ε)
    (hV : ∀ a j, ‖simpleAssemblyT (μ := μ) T ℱ (V a j) - H a j‖ ≤ ε)
    {t : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, ‖stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) t ω -
        multiItoProcess hW T X₀ b H t ω‖ ^ 2 ∂μ ≤
      (2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * ε ^ 2 := by
  let bU : Fin d → PredictableL2 μ ℱ T := fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a)
  let HV : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ simpleAssemblyT (μ := μ) T ℱ (V a j)
  let dB : Fin d → PredictableL2 μ ℱ T := fun a ↦ bU a - b a
  let dH : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ HV a j - H a j
  have h_ae_step : (fun ω ↦ stepMultiProcess hW X₀ (fun a ↦ (U a).val)
      (fun a j ↦ (V a j).val) t ω) =ᵐ[μ] fun ω ↦ multiItoProcess hW T X₀ bU HV t ω := by
    filter_upwards [stepMultiProcess_ae_eq_multiItoProcess hW T X₀ U V] with ω hω
    exact hω t htT
  have h_drift_eq : (fun ω ↦ multiDriftProcess T ℱ bU t ω - multiDriftProcess T ℱ b t ω) =ᵐ[μ]
      multiDriftProcess T ℱ dB t := by
    have ha : ∀ᵐ ω ∂μ, ∀ a : Fin d,
        scalarDriftMod T ℱ (bU a) t ω - scalarDriftMod T ℱ (b a) t ω =
          scalarDriftMod T ℱ (dB a) t ω :=
      ae_all_iff.mpr fun a ↦
        (scalarDriftMod_sub_ae T ℱ (bU a) (b a)).mono fun ω hω ↦ hω t htT
    filter_upwards [ha] with ω hω
    ext a
    exact hω a
  have h_ito_eq : (fun ω ↦ multiItoIntegralAt hW T HV t ω - multiItoIntegralAt hW T H t ω) =ᵐ[μ]
      multiItoIntegralAt hW T dH t := by
    have ha : ∀ a : Fin d, (fun ω ↦ multiItoIntegralAt hW T HV t ω a -
        multiItoIntegralAt hW T H t ω a) =ᵐ[μ] fun ω ↦ multiItoIntegralAt hW T dH t ω a := by
      intro a
      have h_sub_ae : ∀ j : Fin m, (fun ω ↦
          ((itoProcessCLM (hW.brownian j) T t (hW.measurable j) (HV a j) : Ω → ℝ) ω -
            (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω)) =ᵐ[μ]
          fun ω ↦ (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
            (HV a j - H a j) : Ω → ℝ) ω := by
        intro j
        filter_upwards [Lp.coeFn_sub
          (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (HV a j))
          (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j))] with ω hω
        rw [← map_sub] at hω
        exact hω.symm
      filter_upwards [multiItoIntegralAt_coord_ae_eq hW T HV htT a,
        multiItoIntegralAt_coord_ae_eq hW T H htT a,
        multiItoIntegralAt_coord_ae_eq hW T dH htT a,
        ae_all_iff.mpr h_sub_ae] with ω h1 h2 h3 h4
      rw [h1, h2, h3, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ h4 j
    filter_upwards [ae_all_iff.mpr ha] with ω hω
    ext a
    exact hω a
  have h_mem_dB : MemLp (multiDriftProcess T ℱ dB t) 2 μ := by
    simpa [multiDriftProcess_zero] using
      multiDriftProcess_memLp_sub T ℱ dB (zero_le (a := t)) htT
  have h_mem_dH : MemLp (multiItoIntegralAt hW T dH t) 2 μ :=
    multiItoIntegralAt_memLp hW T dH htT
  have h_norm_eq : (fun ω ↦ ‖stepMultiProcess hW X₀ (fun a ↦ (U a).val)
      (fun a j ↦ (V a j).val) t ω - multiItoProcess hW T X₀ b H t ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖(multiDriftProcess T ℱ bU t ω - multiDriftProcess T ℱ b t ω) +
        (multiItoIntegralAt hW T HV t ω - multiItoIntegralAt hW T H t ω)‖ ^ 2 := by
    filter_upwards [h_ae_step] with ω hω
    rw [hω]
    simp only [multiItoProcess]
    congr 2
    abel
  have h_norm_d : (fun ω ↦ ‖(multiDriftProcess T ℱ bU t ω - multiDriftProcess T ℱ b t ω) +
      (multiItoIntegralAt hW T HV t ω - multiItoIntegralAt hW T H t ω)‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖multiDriftProcess T ℱ dB t ω + multiItoIntegralAt hW T dH t ω‖ ^ 2 := by
    filter_upwards [h_drift_eq, h_ito_eq] with ω hb hh
    rw [hb, hh]
  have h_pw_le : ∀ ω, ‖multiDriftProcess T ℱ dB t ω + multiItoIntegralAt hW T dH t ω‖ ^ 2 ≤
      2 * ‖multiDriftProcess T ℱ dB t ω‖ ^ 2 + 2 * ‖multiItoIntegralAt hW T dH t ω‖ ^ 2 := by
    intro ω
    have htr := norm_add_le (multiDriftProcess T ℱ dB t ω) (multiItoIntegralAt hW T dH t ω)
    have hsq : ‖multiDriftProcess T ℱ dB t ω + multiItoIntegralAt hW T dH t ω‖ ^ 2 ≤
        (‖multiDriftProcess T ℱ dB t ω‖ + ‖multiItoIntegralAt hW T dH t ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖multiDriftProcess T ℱ dB t ω‖ - ‖multiItoIntegralAt hW T dH t ω‖)]
  have hint_rhs : Integrable (fun ω ↦ 2 * ‖multiDriftProcess T ℱ dB t ω‖ ^ 2 +
      2 * ‖multiItoIntegralAt hW T dH t ω‖ ^ 2) μ :=
    (h_mem_dB.norm.integrable_sq.const_mul 2).add (h_mem_dH.norm.integrable_sq.const_mul 2)
  have hint_lhs : Integrable (fun ω ↦
      ‖multiDriftProcess T ℱ dB t ω + multiItoIntegralAt hW T dH t ω‖ ^ 2) μ :=
    (h_mem_dB.add h_mem_dH).norm.integrable_sq
  have h_drift_le : ∫ ω, ‖multiDriftProcess T ℱ dB t ω‖ ^ 2 ∂μ ≤ (T : ℝ) * (d : ℝ) * ε ^ 2 := by
    have h0 := multiDriftProcess_norm_sq_sub_le T ℱ dB (zero_le (a := t)) htT
    simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
    refine h0.trans ?_
    calc (t : ℝ) * ∑ a : Fin d,
          ∫ z in Set.Ioc (0 : ℝ≥0) t ×ˢ Set.univ, (dB a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
        ≤ (T : ℝ) * ∑ a : Fin d, ‖dB a‖ ^ 2 := by
          refine mul_le_mul (NNReal.coe_le_coe.mpr htT) (Finset.sum_le_sum fun a _ ↦ ?_)
            (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg
          rw [MathFin.lp_two_norm_sq (dB a)]
          exact setIntegral_le_integral (Lp.memLp (dB a)).integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ (T : ℝ) * ∑ _a : Fin d, ε ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) T.coe_nonneg
          exact pow_le_pow_left₀ (norm_nonneg _) (hU a) 2
      _ = (T : ℝ) * (d : ℝ) * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h_ito_le : ∫ ω, ‖multiItoIntegralAt hW T dH t ω‖ ^ 2 ∂μ ≤ (d : ℝ) * (m : ℝ) * ε ^ 2 := by
    rw [multiItoIntegralAt_isometry hW T dH htT]
    calc ∑ a : Fin d, ∑ j : Fin m,
          ∫ z in Set.Ioc (0 : ℝ≥0) t ×ˢ Set.univ, (dH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
        ≤ ∑ a : Fin d, ∑ j : Fin m, ‖dH a j‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [MathFin.lp_two_norm_sq (dH a j)]
          exact setIntegral_le_integral (Lp.memLp (dH a j)).integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ ∑ _a : Fin d, ∑ _j : Fin m, ε ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hV a j) 2
      _ = (d : ℝ) * (m : ℝ) * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∫ ω, ‖stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) t ω -
        multiItoProcess hW T X₀ b H t ω‖ ^ 2 ∂μ
      = ∫ ω, ‖multiDriftProcess T ℱ dB t ω + multiItoIntegralAt hW T dH t ω‖ ^ 2 ∂μ :=
        integral_congr_ae (h_norm_eq.trans h_norm_d)
    _ ≤ ∫ ω, (2 * ‖multiDriftProcess T ℱ dB t ω‖ ^ 2 +
          2 * ‖multiItoIntegralAt hW T dH t ω‖ ^ 2) ∂μ :=
        integral_mono hint_lhs hint_rhs h_pw_le
    _ = 2 * ∫ ω, ‖multiDriftProcess T ℱ dB t ω‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖multiItoIntegralAt hW T dH t ω‖ ^ 2 ∂μ := by
        rw [integral_add (h_mem_dB.norm.integrable_sq.const_mul 2)
          (h_mem_dH.norm.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((T : ℝ) * (d : ℝ) * ε ^ 2) + 2 * ((d : ℝ) * (m : ℝ) * ε ^ 2) := by
        linarith
    _ = (2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * ε ^ 2 := by ring

lemma stepMultiProcess_sub_memLp (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (X₀ : Ω → MultiState d) (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {t : ℝ≥0} (htT : t ≤ T) :
    MemLp (fun ω ↦ stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) t ω -
      multiItoProcess hW T X₀ b H t ω) 2 μ := by
  have h1 : MemLp (fun ω ↦ stepMultiProcess hW X₀ (fun a ↦ (U a).val)
      (fun a j ↦ (V a j).val) t ω - X₀ ω) 2 μ := by
    have h_eq : (fun ω ↦ stepMultiProcess hW X₀ (fun a ↦ (U a).val)
        (fun a j ↦ (V a j).val) t ω - X₀ ω) =ᵐ[μ] fun ω ↦
        multiDriftProcess T ℱ (fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a)) t ω +
          multiItoIntegralAt hW T (fun a j ↦ simpleAssemblyT (μ := μ) T ℱ (V a j)) t ω := by
      filter_upwards [stepMultiProcess_ae_eq_multiItoProcess hW T X₀ U V] with ω hω
      rw [hω t htT]
      simp only [multiItoProcess]
      abel
    have hd : MemLp (multiDriftProcess T ℱ
        (fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a)) t) 2 μ := by
      simpa [multiDriftProcess_zero] using
        multiDriftProcess_memLp_sub T ℱ
          (fun a ↦ simpleAssemblyT (μ := μ) T ℱ (U a)) (zero_le (a := t)) htT
    exact (hd.add (multiItoIntegralAt_memLp hW T
      (fun a j ↦ simpleAssemblyT (μ := μ) T ℱ (V a j)) htT)).ae_eq h_eq.symm
  have h2 : MemLp (fun ω ↦ multiItoProcess hW T X₀ b H t ω - X₀ ω) 2 μ := by
    have h_eq : (fun ω ↦ multiItoProcess hW T X₀ b H t ω - X₀ ω) =
        fun ω ↦ multiDriftProcess T ℱ b t ω + multiItoIntegralAt hW T H t ω := by
      ext ω; simp only [multiItoProcess]; abel
    have hd : MemLp (multiDriftProcess T ℱ b t) 2 μ := by
      simpa [multiDriftProcess_zero] using
        multiDriftProcess_memLp_sub T ℱ b (zero_le (a := t)) htT
    rw [h_eq]; exact hd.add (multiItoIntegralAt_memLp hW T H htT)
  have hsub : (fun ω ↦ (stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) t ω -
      X₀ ω) - (multiItoProcess hW T X₀ b H t ω - X₀ ω)) =
      fun ω ↦ stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val) t ω -
        multiItoProcess hW T X₀ b H t ω := by
    ext ω; abel
  exact hsub ▸ (h1.sub h2)

private lemma stepMultiProcess_prod_lintegral_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ a, ‖simpleAssemblyT (μ := μ) T ℱ (U a) - b a‖ ≤ ε)
    (hV : ∀ a j, ‖simpleAssemblyT (μ := μ) T ℱ (V a j) - H a j‖ ≤ ε) :
    ∫⁻ z, ENNReal.ofReal (‖stepMultiProcess hW X₀ (fun a ↦ (U a).val)
        (fun a j ↦ (V a j).val) z.1 z.2 - multiItoProcess hW T X₀ b H z.1 z.2‖ ^ 2)
      ∂((timeMeasureT T).prod μ) ≤
      ENNReal.ofReal ((T : ℝ) * (2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)) * ε ^ 2) := by
  let X_u := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a j ↦ (V a j).val)
  let X := multiItoProcess hW T X₀ b H
  let C : ℝ := 2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)
  have hX_pred : IsStronglyPredictable ℱ X := multiItoProcess_isStronglyPredictable hW T hX₀ b H
  have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ‖X_u z.1 z.2 - X z.1 z.2‖ ^ 2) := by
    have h1 : StronglyMeasurable (Function.uncurry X_u) :=
      (stepMultiProcess_isStronglyPredictable hW hX₀ _ _).mono ℱ.predictable_le_prod
    have h2 : StronglyMeasurable (Function.uncurry X) := hX_pred.mono ℱ.predictable_le_prod
    exact (h1.sub h2).norm.pow 2
  have hm : Measurable (fun z : ℝ≥0 × Ω ↦ ENNReal.ofReal (‖X_u z.1 z.2 - X z.1 z.2‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp hsm.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  have h_inner : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ ω, ENNReal.ofReal (‖X_u t ω - X t ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (C * ε ^ 2) := by
    intro t ht
    have hint := (stepMultiProcess_sub_memLp hW T X₀ U V b H ht.2).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (stepMultiProcess_sub_multiItoProcess_l2_le hW T U V b H hε hU hV ht.2)
  calc ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (‖X_u t ω - X t ω‖ ^ 2) ∂μ ∂(timeMeasureT T)
      = ∫⁻ t in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ ω, ENNReal.ofReal (‖X_u t ω - X t ω‖ ^ 2) ∂μ ∂timeMeasure := rfl
    _ ≤ ∫⁻ _t in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal (C * ε ^ 2) ∂timeMeasure :=
        setLIntegral_mono_ae (by fun_prop) (ae_of_all _ h_inner)
    _ = ENNReal.ofReal (C * ε ^ 2) * timeMeasure (Set.Ioc (0 : ℝ≥0) T) :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal ((T : ℝ) * C * ε ^ 2) := by
        rw [timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Almost-everywhere product convergence `(timeMeasureT T).prod μ`-a.e. of dyadically
approximating simple multidimensional step processes to the general `L²` Itô process. -/
lemma stepMultiProcess_prod_ae_tendsto
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : ℕ → Fin d → TBoundedSP T ℱ) (V : ℕ → Fin d → Fin m → TBoundedSP T ℱ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    (hU : ∀ n a, ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖ ≤ (2⁻¹ : ℝ) ^ n)
    (hV : ∀ n a j, ‖simpleAssemblyT (μ := μ) T ℱ (V n a j) - H a j‖ ≤ (2⁻¹ : ℝ) ^ n) :
    ∀ᵐ z ∂((timeMeasureT T).prod μ),
      Tendsto (fun n ↦ stepMultiProcess hW X₀ (fun a ↦ (U n a).val)
        (fun a j ↦ (V n a j).val) z.1 z.2) atTop (𝓝 (multiItoProcess hW T X₀ b H z.1 z.2)) := by
  let Xₙ : ℕ → ℝ≥0 → Ω → MultiState d := fun n ↦
    stepMultiProcess hW X₀ (fun a ↦ (U n a).val) (fun a j ↦ (V n a j).val)
  let X := multiItoProcess hW T X₀ b H
  let C : ℝ := 2 * (T : ℝ) * (d : ℝ) + 2 * (d : ℝ) * (m : ℝ)
  have hX_pred : IsStronglyPredictable ℱ X :=
    multiItoProcess_isStronglyPredictable hW T hX₀ b H
  have hsm : ∀ n, StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2) := by
    intro n
    have h1 : StronglyMeasurable (Function.uncurry (Xₙ n)) :=
      (stepMultiProcess_isStronglyPredictable hW hX₀ _ _).mono ℱ.predictable_le_prod
    have h2 : StronglyMeasurable (Function.uncurry X) := hX_pred.mono ℱ.predictable_le_prod
    exact (h1.sub h2).norm.pow 2
  have h_lint_le : ∀ n,
      ∫⁻ z, ENNReal.ofReal (‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2) ∂((timeMeasureT T).prod μ) ≤
        ENNReal.ofReal ((T : ℝ) * C * (4⁻¹ : ℝ) ^ n) := by
    intro n
    calc ∫⁻ z, ENNReal.ofReal (‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2) ∂((timeMeasureT T).prod μ)
        ≤ ENNReal.ofReal ((T : ℝ) * C * ((2⁻¹ : ℝ) ^ n) ^ 2) :=
          stepMultiProcess_prod_lintegral_le hW T hX₀ (U n) (V n) b H
            (by positivity) (hU n) (hV n)
      _ = ENNReal.ofReal ((T : ℝ) * C * (4⁻¹ : ℝ) ^ n) := by
          congr 2
          rw [← pow_mul, mul_comm n 2, pow_mul]
          norm_num
  have h_sum_lt : ∫⁻ z, ∑' n, ENNReal.ofReal (‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2)
      ∂((timeMeasureT T).prod μ) < ⊤ := by
    let f : ℕ → ℝ≥0 × Ω → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal (‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2)
    have hf_meas : ∀ n, AEMeasurable (f n) ((timeMeasureT T).prod μ) := fun n ↦
      (ENNReal.continuous_ofReal.measurable.comp (hsm n).measurable).aemeasurable
    change ∫⁻ z, ∑' n, f n z ∂((timeMeasureT T).prod μ) < ⊤
    rw [lintegral_tsum hf_meas]
    have hsum_real : Summable (fun n ↦ (T : ℝ) * C * (4⁻¹ : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (r := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_left _
    calc ∑' n, ∫⁻ z, f n z ∂((timeMeasureT T).prod μ)
        ≤ ∑' n, ENNReal.ofReal ((T : ℝ) * C * (4⁻¹ : ℝ) ^ n) := ENNReal.tsum_le_tsum h_lint_le
      _ = ENNReal.ofReal (∑' n, (T : ℝ) * C * (4⁻¹ : ℝ) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
    ENNReal.continuous_ofReal.measurable.comp (hsm n).measurable) h_sum_lt.ne] with z hz
  have h_zero_sq : Tendsto (fun n ↦ ‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2) atTop (𝓝 0) := by
    have ht := (ENNReal.summable_toReal hz.ne).tendsto_atTop_zero
    refine ht.congr (fun n ↦ ?_)
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h_sqrt : Tendsto (fun n ↦ √(‖Xₙ n z.1 z.2 - X z.1 z.2‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h_zero_sq
  have h_zero_norm : Tendsto (fun n ↦ ‖Xₙ n z.1 z.2 - X z.1 z.2‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h_sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h_zero_norm

omit [IsProbabilityMeasure μ] in
lemma multiItoDiffCoeff_sub_norm_le
    (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) (F : MultiItoSmoothData d)
    {X₁ X₂ : ℝ≥0 → Ω → MultiState d}
    (hX₁ : IsStronglyPredictable ℱ X₁) (hX₂ : IsStronglyPredictable ℱ X₂)
    (H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T) (j : Fin m) :
    ‖multiItoDiffCoeff T ℱ F hX₁ H₁ j - multiItoDiffCoeff T ℱ F hX₂ H₂ j‖ ≤
      ∑ a : Fin d, (F.bound * ‖H₁ a j - H₂ a j‖ +
        ‖multiItoDiffTerm T ℱ F hX₁ a (H₂ a j) - multiItoDiffTerm T ℱ F hX₂ a (H₂ a j)‖) := by
  have hsplit : multiItoDiffCoeff T ℱ F hX₁ H₁ j - multiItoDiffCoeff T ℱ F hX₂ H₂ j =
      ∑ a : Fin d, ((multiItoDiffTerm T ℱ F hX₁ a (H₁ a j) -
        multiItoDiffTerm T ℱ F hX₁ a (H₂ a j)) +
        (multiItoDiffTerm T ℱ F hX₁ a (H₂ a j) -
          multiItoDiffTerm T ℱ F hX₂ a (H₂ a j))) := by
    simp only [multiItoDiffCoeff, multiItoDiffTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    abel
  rw [hsplit]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hae : (fun z ↦ (multiItoDiffTerm T ℱ F hX₁ a (H₁ a j) -
      multiItoDiffTerm T ℱ F hX₁ a (H₂ a j)) z) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ F.fx (z.1 : ℝ) (X₁ z.1 z.2) (basisVec d a) * (H₁ a j - H₂ a j) z := by
    filter_upwards [Lp.coeFn_sub (multiItoDiffTerm T ℱ F hX₁ a (H₁ a j))
        (multiItoDiffTerm T ℱ F hX₁ a (H₂ a j)),
      (multiItoDiffTerm_memLp T ℱ F hX₁ a (H₁ a j)).coeFn_toLp,
      (multiItoDiffTerm_memLp T ℱ F hX₁ a (H₂ a j)).coeFn_toLp,
      Lp.coeFn_sub (H₁ a j) (H₂ a j)] with z hz1 h1 h2 hd
    change (multiItoDiffTerm T ℱ F hX₁ a (H₁ a j)) z = _ at h1
    change (multiItoDiffTerm T ℱ F hX₁ a (H₂ a j)) z = _ at h2
    rw [hz1, Pi.sub_apply, h1, h2, hd, Pi.sub_apply]
    ring
  have hsq : ‖multiItoDiffTerm T ℱ F hX₁ a (H₁ a j) -
      multiItoDiffTerm T ℱ F hX₁ a (H₂ a j)‖ ^ 2 ≤ (F.bound * ‖H₁ a j - H₂ a j‖) ^ 2 := by
    rw [lp_two_norm_sq, mul_pow, lp_two_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).integrable_sq
      ((Lp.memLp _).integrable_sq.const_mul _) ?_
    filter_upwards [hae] with z hz
    rw [hz, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact sq_le_sq.mpr (by
      simpa [abs_of_nonneg F.bound_nonneg] using
        fx_basis_abs_le F (z.1 : ℝ) (X₁ z.1 z.2) a)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg F.bound_nonneg (norm_nonneg _)) hsq

private lemma integral_Ioc_abs_le_prod (T : ℝ≥0) {t : ℝ≥0} (htT : t ≤ T)
    {g : ℝ≥0 → Ω → ℝ}
    (hg_int : Integrable (Function.uncurry g) ((timeMeasureT T).prod μ)) :
    ∫ ω, |∫ s in Set.Ioc (0 : ℝ≥0) t, g s ω ∂timeMeasure| ∂μ ≤
      ∫ z, |g z.1 z.2| ∂((timeMeasureT T).prod μ) := by
  have hg_slice : ∀ᵐ ω ∂μ, Integrable (fun s ↦ g s ω) (timeMeasure.restrict (Set.Ioc 0 T)) :=
    hg_int.prod_left_ae
  have h_pt : ∀ᵐ ω ∂μ, |∫ s in Set.Ioc (0 : ℝ≥0) t, g s ω ∂timeMeasure| ≤
      ∫ s in Set.Ioc (0 : ℝ≥0) T, |g s ω| ∂timeMeasure := by
    filter_upwards [hg_slice] with ω hω
    calc |∫ s in Set.Ioc (0 : ℝ≥0) t, g s ω ∂timeMeasure|
        ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, |g s ω| ∂timeMeasure := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t))
              (fun s ↦ g s ω)
      _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) T, |g s ω| ∂timeMeasure :=
          setIntegral_mono_set hω.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right htT h)
  have hint_rhs : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) T, |g s ω| ∂timeMeasure) μ :=
    (hg_int.norm.integral_prod_right :
      Integrable (fun ω ↦ ∫ s, ‖Function.uncurry g (s, ω)‖ ∂(timeMeasureT T)) μ).congr
      (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs]; rfl)
  have hint_lhs : Integrable (fun ω ↦ |∫ s in Set.Ioc (0 : ℝ≥0) t, g s ω ∂timeMeasure|) μ := by
    have h_int_t : Integrable (Function.uncurry g)
        ((timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).prod μ) :=
      hg_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have h_meas := h_int_t.integral_prod_right.aestronglyMeasurable.norm
    exact hint_rhs.mono' h_meas (by
      filter_upwards [h_pt] with ω hω; simpa [Real.norm_eq_abs] using hω)
  calc ∫ ω, |∫ s in Set.Ioc (0 : ℝ≥0) t, g s ω ∂timeMeasure| ∂μ
      ≤ ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T, |g s ω| ∂timeMeasure) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs h_pt
    _ = ∫ z, |g z.1 z.2| ∂((timeMeasureT T).prod μ) := by
        change ∫ ω, ∫ s, |g s ω| ∂(timeMeasureT T) ∂μ =
          ∫ z, |Function.uncurry g z| ∂((timeMeasureT T).prod μ)
        simpa [Real.norm_eq_abs] using
          (integral_prod_symm (fun z ↦ ‖Function.uncurry g z‖) hg_int.norm).symm

/-- `L¹(μ)` convergence of the `∂_t f` integral along approximating simple processes. -/
lemma ft_integral_l1_tendsto
    (T : ℝ≥0) (F : MultiItoSmoothData d) {Xₙ : ℕ → ℝ≥0 → Ω → MultiState d}
    {X : ℝ≥0 → Ω → MultiState d}
    (hXₙ_pred : ∀ n, IsStronglyPredictable ℱ (Xₙ n)) (hX_pred : IsStronglyPredictable ℱ X)
    (hX_ae : ∀ᵐ z ∂((timeMeasureT T).prod μ),
      Tendsto (fun n ↦ Xₙ n z.1 z.2) atTop (𝓝 (X z.1 z.2)))
    {t : ℝ≥0} (htT : t ≤ T) :
    Tendsto (fun n ↦ ∫ ω,
      |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| ∂μ)
      atTop (𝓝 0) := by
  have h_prod_int : ∀ (Y : ℝ≥0 → Ω → MultiState d), IsStronglyPredictable ℱ Y →
      Integrable (fun z : ℝ≥0 × Ω ↦ F.ft (z.1 : ℝ) (Y z.1 z.2)) ((timeMeasureT T).prod μ) :=
    fun Y hY ↦ (integrable_const F.bound).mono'
      (F.continuous_ft.comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hY.mono ℱ.predictable_le_prod))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using F.ft_bound _ _)
  have h_ae_sub : ∀ n, (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)|) =ᵐ[μ]
      fun ω ↦ |∫ s in Set.Ioc (0 : ℝ≥0) t,
        (F.ft (s : ℝ) (Xₙ n s ω) - F.ft (s : ℝ) (X s ω)) ∂timeMeasure| := by
    intro n
    have h1 := ((h_prod_int (Xₙ n) (hXₙ_pred n)).mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).prod_left_ae
    have h2 := ((h_prod_int X hX_pred).mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).prod_left_ae
    filter_upwards [h1, h2] with ω hi1 hi2
    rw [← integral_sub hi1 hi2]
  have h_le : ∀ n, ∫ ω,
      |(∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Xₙ n s ω) ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure)| ∂μ ≤
      ∫ z, |F.ft (z.1 : ℝ) (Xₙ n z.1 z.2) - F.ft (z.1 : ℝ) (X z.1 z.2)|
        ∂((timeMeasureT T).prod μ) := by
    intro n
    rw [integral_congr_ae (h_ae_sub n)]
    exact integral_Ioc_abs_le_prod T htT
      ((h_prod_int (Xₙ n) (hXₙ_pred n)).sub (h_prod_int X hX_pred))
  have h_dom : Tendsto (fun n ↦ ∫ z, |F.ft (z.1 : ℝ) (Xₙ n z.1 z.2) -
      F.ft (z.1 : ℝ) (X z.1 z.2)| ∂((timeMeasureT T).prod μ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ ∫ z, |F.ft (z.1 : ℝ) (Xₙ n z.1 z.2) -
        F.ft (z.1 : ℝ) (X z.1 z.2)| ∂((timeMeasureT T).prod μ))
        atTop (𝓝 (∫ _z : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasureT T).prod μ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ 2 * F.bound)
        (fun n ↦ ((h_prod_int (Xₙ n) (hXₙ_pred n)).sub
          (h_prod_int X hX_pred)).aestronglyMeasurable.norm)
        (integrable_const (2 * F.bound))
        (fun n ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by
            linarith [F.ft_bound (z.1 : ℝ) (Xₙ n z.1 z.2), F.ft_bound (z.1 : ℝ) (X z.1 z.2)]))
        ?_
      filter_upwards [hX_ae] with z hz
      have hcont : Continuous (fun y : MultiState d ↦ F.ft (z.1 : ℝ) y) :=
        F.continuous_ft.comp (continuous_const.prodMk continuous_id)
      have htend := ((hcont.tendsto (X z.1 z.2)).comp hz).sub_const (F.ft (z.1 : ℝ) (X z.1 z.2))
      simpa [sub_self, abs_zero] using htend.abs
    simpa only [integral_zero] using hlim
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le h_dom

/-- `L¹(μ)` convergence of each drift integral coordinate along approximating simple processes. -/
lemma fx_drift_l1_tendsto
    (T : ℝ≥0) (F : MultiItoSmoothData d) {Xₙ : ℕ → ℝ≥0 → Ω → MultiState d}
    {X : ℝ≥0 → Ω → MultiState d}
    (hXₙ_pred : ∀ n, IsStronglyPredictable ℱ (Xₙ n)) (hX_pred : IsStronglyPredictable ℱ X)
    (U : ℕ → Fin d → TBoundedSP T ℱ) (b : Fin d → PredictableL2 μ ℱ T)
    (hU : ∀ n a, ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖ ≤ (2⁻¹ : ℝ) ^ n)
    (hX_ae : ∀ᵐ z ∂((timeMeasureT T).prod μ),
      Tendsto (fun n ↦ Xₙ n z.1 z.2) atTop (𝓝 (X z.1 z.2)))
    {t : ℝ≥0} (htT : t ≤ T) (a : Fin d) :
    Tendsto (fun n ↦ ∫ ω,
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(U n a).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)| ∂μ)
      atTop (𝓝 0) := by
  let ν := (timeMeasureT T).prod μ
  have hb_prod : MemLp (⇑(b a)) 2 ν := memLp_prod_of_lp T ℱ (b a)
  have hU_prod : ∀ n, MemLp (Function.uncurry ⇑(U n a).val) 2 ν := fun n ↦ by
    obtain ⟨C, hC⟩ := (U n a).val.coe_bounded
    exact MemLp.of_bound
      ((U n a).val.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      C (ae_of_all _ fun z ↦ hC z.1 z.2)
  have hU_ae : ∀ n, (fun z : ℝ≥0 × Ω ↦ ⇑(U n a).val z.1 z.2) =ᵐ[ν]
      ⇑(simpleAssemblyT (μ := μ) T ℱ (U n a)) := fun n ↦
    (ae_eq_of_ae_eq_trim (coeFn_simpleAssemblyOfMeasure T ℱ _ (U n a))).symm
  have h_prod_fxU : ∀ n, Integrable (fun z : ℝ≥0 × Ω ↦
      F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) * ⇑(U n a).val z.1 z.2) ν := by
    intro n
    have hsm_fx : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a)) :=
      (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
        continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          ((hXₙ_pred n).mono ℱ.predictable_le_prod))
    exact ((hU_prod n).integrable one_le_two).bdd_mul hsm_fx.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using fx_basis_abs_le F _ _ a)
  have h_prod_fxb : Integrable (fun z : ℝ≥0 × Ω ↦
      F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * ⇑(b a) z) ν := by
    have hsm_fx : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) :=
      (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
        continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hX_pred.mono ℱ.predictable_le_prod))
    exact (hb_prod.integrable one_le_two).bdd_mul hsm_fx.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using fx_basis_abs_le F _ _ a)
  have h_ae_sub : ∀ n, (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(U n a).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)|) =ᵐ[μ]
      fun ω ↦ |∫ s in Set.Ioc (0 : ℝ≥0) t,
        (F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(U n a).val s ω -
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω)) ∂timeMeasure| := by
    intro n
    have h1 := ((h_prod_fxU n).mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).prod_left_ae
    have h2 := (h_prod_fxb.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).prod_left_ae
    filter_upwards [h1, h2] with ω hi1 hi2
    rw [← integral_sub hi1 hi2]
  have h_err1 : Tendsto (fun n ↦ F.bound * √(ν.real Set.univ) *
      ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hnn : 0 ≤ F.bound * √(ν.real Set.univ) :=
      mul_nonneg F.bound_nonneg (Real.sqrt_nonneg _)
    refine squeeze_zero (fun _ ↦ mul_nonneg hnn (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hU n a) hnn) ?_
    simpa using (tendsto_const_nhds.mul h0)
  have h_err2 : Tendsto (fun n ↦ ∫ z,
      |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
        F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z| ∂ν) atTop (𝓝 0) := by
    have hsm_fn : ∀ n, AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z|) ν := by
      intro n
      have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a)) :=
        (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
          continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            ((hXₙ_pred n).mono ℱ.predictable_le_prod))
      have h2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) :=
        (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
          continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            (hX_pred.mono ℱ.predictable_le_prod))
      exact (continuous_abs.comp_stronglyMeasurable (h1.sub h2)).aestronglyMeasurable.mul
        hb_prod.aestronglyMeasurable.norm
    have h_dom_int : Integrable (fun z : ℝ≥0 × Ω ↦ (2 * F.bound) * |⇑(b a) z|) ν :=
      (hb_prod.integrable one_le_two).norm.const_mul (2 * F.bound)
    have hlim : Tendsto (fun n ↦ ∫ z,
        |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z| ∂ν)
        atTop (𝓝 (∫ _z : ℝ≥0 × Ω, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z ↦ (2 * F.bound) * |⇑(b a) z|) hsm_fn h_dom_int
        (fun n ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
            linarith [fx_basis_abs_le F (z.1 : ℝ) (Xₙ n z.1 z.2) a,
              fx_basis_abs_le F (z.1 : ℝ) (X z.1 z.2) a])) (abs_nonneg _))
        ?_
      filter_upwards [hX_ae] with z hz
      have hcont : Continuous (fun y : MultiState d ↦ F.fx (z.1 : ℝ) y (basisVec d a)) :=
        Continuous.clm_apply (F.continuous_fx.comp (continuous_const.prodMk continuous_id))
          continuous_const
      have htend := (((hcont.tendsto (X z.1 z.2)).comp hz).sub_const
        (F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a))).abs.mul_const |⇑(b a) z|
      simpa [sub_self, abs_zero, zero_mul] using htend
    simpa only [integral_zero] using hlim
  have h_le : ∀ n, ∫ ω,
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (Xₙ n s ω) (basisVec d a) * ⇑(U n a).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure)| ∂μ ≤
      F.bound * √(ν.real Set.univ) * ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖ +
        ∫ z, |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z| ∂ν := by
    intro n
    rw [integral_congr_ae (h_ae_sub n)]
    refine (integral_Ioc_abs_le_prod T htT ((h_prod_fxU n).sub h_prod_fxb)).trans ?_
    have h_ae_pw : (fun z : ℝ≥0 × Ω ↦ |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) *
          ⇑(U n a).val z.1 z.2 - F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * ⇑(b a) z|) ≤ᵐ[ν]
        fun z ↦ F.bound * |(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z| +
          |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
            F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z| := by
      filter_upwards [hU_ae n,
        ae_eq_of_ae_eq_trim (Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ (U n a)) (b a))]
        with z hUz hsubz
      have hdiff : F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) * ⇑(U n a).val z.1 z.2 -
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * ⇑(b a) z =
          F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) * (⇑(U n a).val z.1 z.2 - ⇑(b a) z) +
          (F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
            F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) * ⇑(b a) z := by ring
      rw [hdiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, hUz, ← Pi.sub_apply, ← hsubz]
      exact add_le_add (mul_le_mul_of_nonneg_right (fx_basis_abs_le F _ _ a) (abs_nonneg _)) le_rfl
    have hint_diff : Integrable (fun z : ℝ≥0 × Ω ↦
        |(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z|) ν :=
      ((memLp_prod_of_lp T ℱ _).integrable one_le_two).norm
    have h_cs : ∫ z, |(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z| ∂ν ≤
        √(ν.real Set.univ) * ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖ := by
      have hmem : MemLp (⇑(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a)) 2 ν :=
        memLp_prod_of_lp T ℱ _
      have hm := MathFin.integral_abs_mul_le_sqrt_mul_sqrt hmem (memLp_const (1 : ℝ))
      simp only [mul_one, one_pow, integral_const, smul_eq_mul] at hm
      have hnorm : √(∫ z, (⇑(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z) ^ 2 ∂ν) =
          ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖ := by
        have heq_trim : ∫ z, (⇑(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z) ^ 2 ∂ν =
            ∫ z, (⇑(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) := by
          have hg_ae := (Lp.aestronglyMeasurable
            (simpleAssemblyT (μ := μ) T ℱ (U n a) - b a)).ae_eq_mk
          have hg_sm := (Lp.aestronglyMeasurable
            (simpleAssemblyT (μ := μ) T ℱ (U n a) - b a)).stronglyMeasurable_mk
          have hc1 : ∫ z, (⇑(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z) ^ 2 ∂ν =
              ∫ z, ((Lp.aestronglyMeasurable
                (simpleAssemblyT (μ := μ) T ℱ (U n a) - b a)).mk _ z) ^ 2 ∂ν :=
            integral_congr_ae ((ae_eq_of_ae_eq_trim hg_ae).mono fun z hz ↦ congrArg (· ^ 2) hz)
          have hc2 : ∫ z, (⇑(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z) ^ 2
                ∂(trimMeasureT (μ := μ) T ℱ) =
              ∫ z, ((Lp.aestronglyMeasurable
                (simpleAssemblyT (μ := μ) T ℱ (U n a) - b a)).mk _ z) ^ 2
                ∂(trimMeasureT (μ := μ) T ℱ) :=
            integral_congr_ae (hg_ae.mono fun z hz ↦ congrArg (· ^ 2) hz)
          rw [hc1, hc2]
          change ∫ z, _ ∂ν = ∫ z, _ ∂(ν.trim ℱ.predictable_le_prod)
          simpa only [Pi.pow_apply] using
            integral_trim (μ := ν) ℱ.predictable_le_prod (hg_sm.pow 2)
        rw [heq_trim, ← MathFin.lp_two_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm, mul_comm] at hm
      exact hm
    have hsm_err2 : Integrable (fun z : ℝ≥0 × Ω ↦
        |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z|) ν := by
      have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a)) :=
        (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
          continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            ((hXₙ_pred n).mono ℱ.predictable_le_prod))
      have h2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) :=
        (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
          continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            (hX_pred.mono ℱ.predictable_le_prod))
      exact ((hb_prod.integrable one_le_two).norm.const_mul (2 * F.bound)).mono'
        ((continuous_abs.comp_stronglyMeasurable (h1.sub h2)).aestronglyMeasurable.mul
          hb_prod.aestronglyMeasurable.norm)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
            linarith [fx_basis_abs_le F (z.1 : ℝ) (Xₙ n z.1 z.2) a,
              fx_basis_abs_le F (z.1 : ℝ) (X z.1 z.2) a])) (abs_nonneg _))
    have hsum_int : Integrable (fun z : ℝ≥0 × Ω ↦
        F.bound * |(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z| +
          |F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
            F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| * |⇑(b a) z|) ν :=
      ((hint_diff.const_mul F.bound).add hsm_err2).congr (ae_of_all _ fun _ ↦ rfl)
    refine (integral_mono_ae ((h_prod_fxU n).sub h_prod_fxb).norm
      hsum_int h_ae_pw).trans ?_
    rw [integral_add (hint_diff.const_mul F.bound) hsm_err2, integral_const_mul]
    exact add_le_add (by
      calc F.bound * ∫ z, |(simpleAssemblyT (μ := μ) T ℱ (U n a) - b a) z| ∂ν
          ≤ F.bound * (√(ν.real Set.univ) * ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖) :=
            mul_le_mul_of_nonneg_left h_cs F.bound_nonneg
        _ = F.bound * √(ν.real Set.univ) * ‖simpleAssemblyT (μ := μ) T ℱ (U n a) - b a‖ := by
            ring) le_rfl
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le
    (by simpa only [add_zero] using h_err1.add h_err2)

/-- `L¹(μ)` convergence of each Itô integral coordinate along approximating simple processes. -/
lemma ito_diff_l1_tendsto
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {Xₙ : ℕ → ℝ≥0 → Ω → MultiState d} {X : ℝ≥0 → Ω → MultiState d}
    (hXₙ_pred : ∀ n, IsStronglyPredictable ℱ (Xₙ n)) (hX_pred : IsStronglyPredictable ℱ X)
    (V : ℕ → Fin d → Fin m → TBoundedSP T ℱ) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    (hV : ∀ n a j, ‖simpleAssemblyT (μ := μ) T ℱ (V n a j) - H a j‖ ≤ (2⁻¹ : ℝ) ^ n)
    (hX_ae : ∀ᵐ z ∂((timeMeasureT T).prod μ),
      Tendsto (fun n ↦ Xₙ n z.1 z.2) atTop (𝓝 (X z.1 z.2)))
    {t : ℝ≥0} (htT : t ≤ T) (j : Fin m) :
    Tendsto (fun n ↦ ∫ ω,
      |itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F (hXₙ_pred n)
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V n a i)) j) t ω -
        itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred H j) t ω| ∂μ) atTop (𝓝 0) := by
  let φₙ : ℕ → PredictableL2 μ ℱ T := fun n ↦
    multiItoDiffCoeff T ℱ F (hXₙ_pred n) (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V n a i)) j
  let φ : PredictableL2 μ ℱ T := multiItoDiffCoeff T ℱ F hX_pred H j
  have h_le_norm : ∀ n, ∫ ω, |itoContinuousMod T (hW.measurable j) (φₙ n) t ω -
      itoContinuousMod T (hW.measurable j) φ t ω| ∂μ ≤ ‖φₙ n - φ‖ := by
    intro n
    have hae := (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (φₙ n) htT).sub
      (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) φ htT)
    have hae_sub : (fun ω ↦ itoContinuousMod T (hW.measurable j) (φₙ n) t ω -
        itoContinuousMod T (hW.measurable j) φ t ω) =ᵐ[μ]
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n - φ) : Ω → ℝ) := by
      filter_upwards [hae, Lp.coeFn_sub
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n))
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j) φ)] with ω h1 h2
      simpa only [Pi.sub_apply, map_sub] using h1.trans h2.symm
    have h_l1 : ∫ ω, |itoContinuousMod T (hW.measurable j) (φₙ n) t ω -
        itoContinuousMod T (hW.measurable j) φ t ω| ∂μ =
        ∫ ω, |(itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n - φ) : Ω → ℝ) ω| ∂μ :=
      integral_congr_ae (hae_sub.mono fun ω hω ↦ congrArg abs hω)
    rw [h_l1]
    have hcs := MathFin.integral_abs_le_sqrt_integral_sq
      (Lp.memLp (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n - φ)))
    have hsq : ∫ ω, ((itoProcessCLM (hW.brownian j) T t (hW.measurable j)
        (φₙ n - φ) : Ω → ℝ) ω) ^ 2 ∂μ =
        ‖itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n - φ)‖ ^ 2 := by
      rw [MathFin.lp_two_norm_sq]
    have h_iso : ‖itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n - φ)‖ ^ 2 ≤
        ‖φₙ n - φ‖ ^ 2 := by
      rw [itoProcessCLM_norm_sq (hW.brownian j) htT (hW.measurable j) (φₙ n - φ),
        MathFin.lp_two_norm_sq (φₙ n - φ)]
      exact setIntegral_le_integral (Lp.memLp (φₙ n - φ)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc ∫ ω, |(itoProcessCLM (hW.brownian j) T t (hW.measurable j) (φₙ n - φ) : Ω → ℝ) ω| ∂μ
        ≤ √(∫ ω, ((itoProcessCLM (hW.brownian j) T t (hW.measurable j)
            (φₙ n - φ) : Ω → ℝ) ω) ^ 2 ∂μ) := hcs
      _ ≤ √(‖φₙ n - φ‖ ^ 2) := Real.sqrt_le_sqrt (hsq ▸ h_iso)
      _ = ‖φₙ n - φ‖ := Real.sqrt_sq (norm_nonneg _)
  have h_diff_tend : Tendsto (fun n ↦ ‖φₙ n - φ‖) atTop (𝓝 0) := by
    have h_ub : ∀ n, ‖φₙ n - φ‖ ≤ ∑ a : Fin d, (F.bound * (2⁻¹ : ℝ) ^ n +
        ‖multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j) -
          multiItoDiffTerm T ℱ F hX_pred a (H a j)‖) := fun n ↦
      (multiItoDiffCoeff_sub_norm_le T ℱ F (hXₙ_pred n) hX_pred _ H j).trans
        (Finset.sum_le_sum fun a _ ↦ add_le_add
          (mul_le_mul_of_nonneg_left (hV n a j) F.bound_nonneg) le_rfl)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h_ub ?_
    have h_sum : Tendsto (fun n ↦ ∑ a : Fin d, (F.bound * (2⁻¹ : ℝ) ^ n +
        ‖multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j) -
          multiItoDiffTerm T ℱ F hX_pred a (H a j)‖))
        atTop (𝓝 (∑ _a : Fin d, (0 : ℝ))) :=
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ ↦ ?_
    · simpa only [Finset.sum_const_zero] using h_sum
    · have h1 : Tendsto (fun n : ℕ ↦ F.bound * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)))
      have h2 : Tendsto (fun n ↦ ‖multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j) -
          multiItoDiffTerm T ℱ F hX_pred a (H a j)‖) atTop (𝓝 0) := by
        have hsq_tend : Tendsto (fun n ↦ ‖multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j) -
            multiItoDiffTerm T ℱ F hX_pred a (H a j)‖ ^ 2) atTop (𝓝 0) := by
          have h_eq : ∀ n, ‖multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j) -
              multiItoDiffTerm T ℱ F hX_pred a (H a j)‖ ^ 2 =
              ∫ z, (F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
                F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) ^ 2 * (⇑(H a j) z) ^ 2
                ∂((timeMeasureT T).prod μ) := by
            intro n
            let ψ := multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j) -
              multiItoDiffTerm T ℱ F hX_pred a (H a j)
            change ‖ψ‖ ^ 2 = _
            have hg_ae := (Lp.aestronglyMeasurable ψ).ae_eq_mk
            have hg_sm := (Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk
            have h_trim_eq : ∫ z, (⇑ψ z) ^ 2 ∂((timeMeasureT T).prod μ) =
                ∫ z, (⇑ψ z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
              have hc1 : ∫ z, (⇑ψ z) ^ 2 ∂((timeMeasureT T).prod μ) =
                  ∫ z, ((Lp.aestronglyMeasurable ψ).mk (⇑ψ) z) ^ 2 ∂((timeMeasureT T).prod μ) :=
                integral_congr_ae ((ae_eq_of_ae_eq_trim hg_ae).mono fun z hz ↦ congrArg (· ^ 2) hz)
              have hc2 : ∫ z, (⇑ψ z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
                  ∫ z, ((Lp.aestronglyMeasurable ψ).mk (⇑ψ) z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
                integral_congr_ae (hg_ae.mono fun z hz ↦ congrArg (· ^ 2) hz)
              rw [hc1, hc2]
              change ∫ z, _ ∂((timeMeasureT T).prod μ) =
                ∫ z, _ ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
              simpa only [Pi.pow_apply] using
                integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod (hg_sm.pow 2)
            rw [MathFin.lp_two_norm_sq, ← h_trim_eq]
            have hae : (fun z ↦ (⇑ψ z) ^ 2) =ᵐ[trimMeasureT (μ := μ) T ℱ]
                fun z ↦ (F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
                  F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) ^ 2 * (⇑(H a j) z) ^ 2 := by
              filter_upwards [Lp.coeFn_sub (multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j))
                  (multiItoDiffTerm T ℱ F hX_pred a (H a j)),
                (multiItoDiffTerm_memLp T ℱ F (hXₙ_pred n) a (H a j)).coeFn_toLp,
                (multiItoDiffTerm_memLp T ℱ F hX_pred a (H a j)).coeFn_toLp] with z hz h1 h2
              change (multiItoDiffTerm T ℱ F (hXₙ_pred n) a (H a j)) z = _ at h1
              change (multiItoDiffTerm T ℱ F hX_pred a (H a j)) z = _ at h2
              change ⇑ψ z = _ at hz
              rw [hz, Pi.sub_apply, h1, h2]
              ring
            exact integral_congr_ae (ae_eq_of_ae_eq_trim hae)
          simp_rw [h_eq]
          have hH_prod : MemLp (⇑(H a j)) 2 ((timeMeasureT T).prod μ) :=
            memLp_prod_of_lp T ℱ (H a j)
          have hlim : Tendsto (fun n ↦ ∫ z,
              (F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
                F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) ^ 2 * (⇑(H a j) z) ^ 2
                ∂((timeMeasureT T).prod μ))
              atTop (𝓝 (∫ _z : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasureT T).prod μ))) := by
            refine tendsto_integral_of_dominated_convergence
              (fun z ↦ (2 * F.bound) ^ 2 * (⇑(H a j) z) ^ 2)
              (fun n ↦ by
                have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                    F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a)) :=
                  (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
                    continuous_const).comp_stronglyMeasurable
                    ((NNReal.continuous_coe.measurable.comp
                      measurable_fst).stronglyMeasurable.prodMk
                      ((hXₙ_pred n).mono ℱ.predictable_le_prod))
                have h2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                    F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) :=
                  (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
                    continuous_const).comp_stronglyMeasurable
                    ((NNReal.continuous_coe.measurable.comp
                      measurable_fst).stronglyMeasurable.prodMk
                      (hX_pred.mono ℱ.predictable_le_prod))
                exact ((h1.sub h2).pow 2).aestronglyMeasurable.mul
                  (hH_prod.aestronglyMeasurable.pow 2))
              (hH_prod.integrable_sq.const_mul ((2 * F.bound) ^ 2))
              (fun n ↦ ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_sq]
                refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
                rw [abs_of_nonneg (mul_nonneg (by norm_num) F.bound_nonneg)]
                exact (abs_sub _ _).trans (by
                  linarith [fx_basis_abs_le F (z.1 : ℝ) (Xₙ n z.1 z.2) a,
                    fx_basis_abs_le F (z.1 : ℝ) (X z.1 z.2) a]))
              ?_
            filter_upwards [hX_ae] with z hz
            have hcont : Continuous (fun y : MultiState d ↦ F.fx (z.1 : ℝ) y (basisVec d a)) :=
              Continuous.clm_apply (F.continuous_fx.comp (continuous_const.prodMk continuous_id))
                continuous_const
            have htend := (((hcont.tendsto (X z.1 z.2)).comp hz).sub_const
              (F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a))).pow 2
            simpa [sub_self, zero_pow two_ne_zero] using htend.mul_const ((⇑(H a j) z) ^ 2)
          have hlim0 : Tendsto (fun n ↦ ∫ z,
              (F.fx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) -
                F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) ^ 2 * (⇑(H a j) z) ^ 2
                ∂((timeMeasureT T).prod μ)) atTop (𝓝 0) := by
            simpa only [integral_zero] using hlim
          exact hlim0
        have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
        simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h_sqrt
      simpa only [add_zero] using h1.add h2
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le_norm h_diff_tend

/-- `L¹(μ)` convergence of each second-order trace integral along approximating simple processes. -/
lemma fxx_trace_l1_tendsto
    (T : ℝ≥0) (F : MultiItoSmoothData d) {Xₙ : ℕ → ℝ≥0 → Ω → MultiState d}
    {X : ℝ≥0 → Ω → MultiState d}
    (hXₙ_pred : ∀ n, IsStronglyPredictable ℱ (Xₙ n)) (hX_pred : IsStronglyPredictable ℱ X)
    (V : ℕ → Fin d → Fin m → TBoundedSP T ℱ) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    (hV : ∀ n a j, ‖simpleAssemblyT (μ := μ) T ℱ (V n a j) - H a j‖ ≤ (2⁻¹ : ℝ) ^ n)
    (hX_ae : ∀ᵐ z ∂((timeMeasureT T).prod μ),
      Tendsto (fun n ↦ Xₙ n z.1 z.2) atTop (𝓝 (X z.1 z.2)))
    {t : ℝ≥0} (htT : t ≤ T) (j : Fin m) (a b' : Fin d) :
    Tendsto (fun n ↦ ∫ ω,
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
            ⇑(V n a j).val s ω * ⇑(V n b' j).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)| ∂μ) atTop (𝓝 0) := by
  let ν := (timeMeasureT T).prod μ
  have ha_mem : MemLp (⇑(H a j)) 2 ν := memLp_prod_of_lp T ℱ (H a j)
  have hb_mem : MemLp (⇑(H b' j)) 2 ν := memLp_prod_of_lp T ℱ (H b' j)
  have hV_mem : ∀ n c, MemLp (Function.uncurry ⇑(V n c j).val) 2 ν := fun n c ↦ by
    obtain ⟨C, hC⟩ := (V n c j).val.coe_bounded
    exact MemLp.of_bound
      ((V n c j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      C (ae_of_all _ fun z ↦ hC z.1 z.2)
  have hV_ae : ∀ n c, (fun z : ℝ≥0 × Ω ↦ ⇑(V n c j).val z.1 z.2) =ᵐ[ν]
      ⇑(simpleAssemblyT (μ := μ) T ℱ (V n c j)) := fun n c ↦
    (ae_eq_of_ae_eq_trim (coeFn_simpleAssemblyOfMeasure T ℱ _ (V n c j))).symm
  have h_prod_V : ∀ n, Integrable (fun z : ℝ≥0 × Ω ↦
      F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
        ⇑(V n a j).val z.1 z.2 * ⇑(V n b' j).val z.1 z.2) ν := by
    intro n
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b')) :=
      (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
        continuous_const) continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          ((hXₙ_pred n).mono ℱ.predictable_le_prod))
    have h_mul_int : Integrable (fun z : ℝ≥0 × Ω ↦
        ⇑(V n a j).val z.1 z.2 * ⇑(V n b' j).val z.1 z.2) ν :=
      (hV_mem n a).integrable_mul (hV_mem n b')
    exact ((h_mul_int.bdd_mul hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b')).congr
      (ae_of_all _ fun z ↦ by ring))
  have h_prod_H : Integrable (fun z : ℝ≥0 × Ω ↦
      F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') *
        ⇑(H a j) z * ⇑(H b' j) z) ν := by
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')) :=
      (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
        continuous_const) continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hX_pred.mono ℱ.predictable_le_prod))
    have h_mul_int : Integrable (fun z : ℝ≥0 × Ω ↦ ⇑(H a j) z * ⇑(H b' j) z) ν :=
      ha_mem.integrable_mul hb_mem
    exact ((h_mul_int.bdd_mul hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b')).congr
      (ae_of_all _ fun z ↦ by ring))
  have h_ae_sub : ∀ n, (fun ω ↦
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
            ⇑(V n a j).val s ω * ⇑(V n b' j).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)|) =ᵐ[μ]
      fun ω ↦ |∫ s in Set.Ioc (0 : ℝ≥0) t,
        (F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
            ⇑(V n a j).val s ω * ⇑(V n b' j).val s ω -
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω)) ∂timeMeasure| := by
    intro n
    have h1 := ((h_prod_V n).mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).prod_left_ae
    have h2 := (h_prod_H.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).prod_left_ae
    filter_upwards [h1, h2] with ω hi1 hi2
    rw [← integral_sub hi1 hi2]
  have h_l2_eq : ∀ (φ : PredictableL2 μ ℱ T), √(∫ z, (⇑φ z) ^ 2 ∂ν) = ‖φ‖ := by
    intro φ
    have heq : ∫ z, (⇑φ z) ^ 2 ∂ν = ∫ z, (⇑φ z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
      have hg_ae := (Lp.aestronglyMeasurable φ).ae_eq_mk
      have hg_sm := (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk
      have hc1 : ∫ z, (⇑φ z) ^ 2 ∂ν =
          ∫ z, ((Lp.aestronglyMeasurable φ).mk (⇑φ) z) ^ 2 ∂ν :=
        integral_congr_ae ((ae_eq_of_ae_eq_trim hg_ae).mono fun z hz ↦ congrArg (· ^ 2) hz)
      have hc2 : ∫ z, (⇑φ z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
          ∫ z, ((Lp.aestronglyMeasurable φ).mk (⇑φ) z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        integral_congr_ae (hg_ae.mono fun z hz ↦ congrArg (· ^ 2) hz)
      rw [hc1, hc2]
      change ∫ z, _ ∂ν = ∫ z, _ ∂(ν.trim ℱ.predictable_le_prod)
      simpa only [Pi.pow_apply] using
        integral_trim (μ := ν) ℱ.predictable_le_prod (hg_sm.pow 2)
    rw [heq, ← MathFin.lp_two_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h_err1 : Tendsto (fun n ↦ F.bound * (‖H a j‖ + 1) *
      ‖simpleAssemblyT (μ := μ) T ℱ (V n b' j) - H b' j‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hnn : 0 ≤ F.bound * (‖H a j‖ + 1) :=
      mul_nonneg F.bound_nonneg (add_nonneg (norm_nonneg _) zero_le_one)
    refine squeeze_zero (fun _ ↦ mul_nonneg hnn (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hV n b' j) hnn) ?_
    simpa using (tendsto_const_nhds.mul h0)
  have h_err2 : Tendsto (fun n ↦ F.bound * ‖H b' j‖ *
      ‖simpleAssemblyT (μ := μ) T ℱ (V n a j) - H a j‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hnn : 0 ≤ F.bound * ‖H b' j‖ := mul_nonneg F.bound_nonneg (norm_nonneg _)
    refine squeeze_zero (fun _ ↦ mul_nonneg hnn (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hV n a j) hnn) ?_
    simpa using (tendsto_const_nhds.mul h0)
  have h_err3 : Tendsto (fun n ↦ ∫ z,
      |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
        F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
        |⇑(H a j) z * ⇑(H b' j) z| ∂ν) atTop (𝓝 0) := by
    have hsm_fn : ∀ n, AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
          |⇑(H a j) z * ⇑(H b' j) z|) ν := by
      intro n
      have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b')) :=
        (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
          continuous_const) continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            ((hXₙ_pred n).mono ℱ.predictable_le_prod))
      have h2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')) :=
        (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
          continuous_const) continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            (hX_pred.mono ℱ.predictable_le_prod))
      exact (continuous_abs.comp_stronglyMeasurable (h1.sub h2)).aestronglyMeasurable.mul
        (ha_mem.integrable_mul hb_mem).aestronglyMeasurable.norm
    have hlim : Tendsto (fun n ↦ ∫ z,
        |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
          |⇑(H a j) z * ⇑(H b' j) z| ∂ν)
        atTop (𝓝 (∫ _z : ℝ≥0 × Ω, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z ↦ (2 * F.bound) * |⇑(H a j) z * ⇑(H b' j) z|) hsm_fn
        ((ha_mem.integrable_mul hb_mem).norm.const_mul (2 * F.bound))
        (fun n ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
            linarith [fxx_basis_abs_le F (z.1 : ℝ) (Xₙ n z.1 z.2) a b',
              fxx_basis_abs_le F (z.1 : ℝ) (X z.1 z.2) a b'])) (abs_nonneg _))
        ?_
      filter_upwards [hX_ae] with z hz
      have hcont : Continuous (fun y : MultiState d ↦
          F.fxx (z.1 : ℝ) y (basisVec d a) (basisVec d b')) :=
        Continuous.clm_apply (Continuous.clm_apply
          (F.continuous_fxx.comp (continuous_const.prodMk continuous_id)) continuous_const)
          continuous_const
      have htend := (((hcont.tendsto (X z.1 z.2)).comp hz).sub_const
        (F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b'))).abs.mul_const
        |⇑(H a j) z * ⇑(H b' j) z|
      simpa [sub_self, abs_zero, zero_mul] using htend
    simpa only [integral_zero] using hlim
  have h_le : ∀ n, ∫ ω,
      |(∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (Xₙ n s ω) (basisVec d a) (basisVec d b') *
            ⇑(V n a j).val s ω * ⇑(V n b' j).val s ω ∂timeMeasure) -
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
            ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure)| ∂μ ≤
      F.bound * (‖H a j‖ + 1) * ‖simpleAssemblyT (μ := μ) T ℱ (V n b' j) - H b' j‖ +
        F.bound * ‖H b' j‖ * ‖simpleAssemblyT (μ := μ) T ℱ (V n a j) - H a j‖ +
        ∫ z, |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
          |⇑(H a j) z * ⇑(H b' j) z| ∂ν := by
    intro n
    rw [integral_congr_ae (h_ae_sub n)]
    refine (integral_Ioc_abs_le_prod T htT ((h_prod_V n).sub h_prod_H)).trans ?_
    let Va := simpleAssemblyT (μ := μ) T ℱ (V n a j)
    let Vb := simpleAssemblyT (μ := μ) T ℱ (V n b' j)
    have h_ae_pw : (fun z : ℝ≥0 × Ω ↦
          |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
            ⇑(V n a j).val z.1 z.2 * ⇑(V n b' j).val z.1 z.2 -
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') * ⇑(H a j) z * ⇑(H b' j) z|)
        ≤ᵐ[ν] fun z ↦ F.bound * |Va z * (Vb - H b' j) z| +
          F.bound * |(Va - H a j) z * ⇑(H b' j) z| +
          |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
            F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
            |⇑(H a j) z * ⇑(H b' j) z| := by
      filter_upwards [hV_ae n a, hV_ae n b',
        ae_eq_of_ae_eq_trim (Lp.coeFn_sub Va (H a j)),
        ae_eq_of_ae_eq_trim (Lp.coeFn_sub Vb (H b' j))]
        with z hza hzb hsubA hsubB
      have hdiff : F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
            ⇑(V n a j).val z.1 z.2 * ⇑(V n b' j).val z.1 z.2 -
            F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') * ⇑(H a j) z * ⇑(H b' j) z =
          F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
            (Va z * (Vb - H b' j) z) +
          F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
            ((Va - H a j) z * ⇑(H b' j) z) +
          (F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
            F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')) *
            (⇑(H a j) z * ⇑(H b' j) z) := by
        rw [hza, hzb, hsubA, hsubB, Pi.sub_apply, Pi.sub_apply]
        ring
      rw [hdiff]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      have ht1 : |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
            (Va z * (Vb - H b' j) z)| ≤ F.bound * |Va z * (Vb - H b' j) z| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (fxx_basis_abs_le F _ _ a b') (abs_nonneg _)
      have ht2 : |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') *
            ((Va - H a j) z * ⇑(H b' j) z)| ≤ F.bound * |(Va - H a j) z * ⇑(H b' j) z| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (fxx_basis_abs_le F _ _ a b') (abs_nonneg _)
      exact add_le_add (add_le_add ht1 ht2) (abs_mul _ _).le
    have hi1 : Integrable (fun z ↦ |Va z * (Vb - H b' j) z|) ν :=
      ((memLp_prod_of_lp T ℱ Va).integrable_mul (memLp_prod_of_lp T ℱ (Vb - H b' j))).norm
    have hi2 : Integrable (fun z ↦ |(Va - H a j) z * ⇑(H b' j) z|) ν :=
      ((memLp_prod_of_lp T ℱ (Va - H a j)).integrable_mul hb_mem).norm
    have hi3 : Integrable (fun z : ℝ≥0 × Ω ↦
        |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
          |⇑(H a j) z * ⇑(H b' j) z|) ν := by
      have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b')) :=
        (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
          continuous_const) continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            ((hXₙ_pred n).mono ℱ.predictable_le_prod))
      have h2 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')) :=
        (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
          continuous_const) continuous_const).comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            (hX_pred.mono ℱ.predictable_le_prod))
      exact ((ha_mem.integrable_mul hb_mem).norm.const_mul (2 * F.bound)).mono'
        ((continuous_abs.comp_stronglyMeasurable (h1.sub h2)).aestronglyMeasurable.mul
          (ha_mem.integrable_mul hb_mem).aestronglyMeasurable.norm)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
            linarith [fxx_basis_abs_le F (z.1 : ℝ) (Xₙ n z.1 z.2) a b',
              fxx_basis_abs_le F (z.1 : ℝ) (X z.1 z.2) a b'])) (abs_nonneg _))
    have h_cs1 : ∫ z, |Va z * (Vb - H b' j) z| ∂ν ≤ (‖H a j‖ + 1) * ‖Vb - H b' j‖ := by
      have hm := MathFin.integral_abs_mul_le_sqrt_mul_sqrt (memLp_prod_of_lp T ℱ Va)
        (memLp_prod_of_lp T ℱ (Vb - H b' j))
      rw [h_l2_eq Va, h_l2_eq (Vb - H b' j)] at hm
      refine hm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      calc ‖Va‖ = ‖(Va - H a j) + H a j‖ := by congr 1; abel
        _ ≤ ‖Va - H a j‖ + ‖H a j‖ := norm_add_le _ _
        _ ≤ (2⁻¹ : ℝ) ^ n + ‖H a j‖ := add_le_add (hV n a j) le_rfl
        _ ≤ 1 + ‖H a j‖ := add_le_add (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl
        _ = ‖H a j‖ + 1 := add_comm _ _
    have h_cs2 : ∫ z, |(Va - H a j) z * ⇑(H b' j) z| ∂ν ≤ ‖H b' j‖ * ‖Va - H a j‖ := by
      have hm := MathFin.integral_abs_mul_le_sqrt_mul_sqrt (memLp_prod_of_lp T ℱ (Va - H a j))
        hb_mem
      rw [h_l2_eq (Va - H a j), h_l2_eq (H b' j), mul_comm] at hm
      exact hm
    have hsum_int : Integrable (fun z : ℝ≥0 × Ω ↦
        F.bound * |Va z * (Vb - H b' j) z| + F.bound * |(Va - H a j) z * ⇑(H b' j) z| +
          |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
            F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
            |⇑(H a j) z * ⇑(H b' j) z|) ν :=
      (((hi1.const_mul F.bound).add (hi2.const_mul F.bound)).add hi3).congr
        (ae_of_all _ fun _ ↦ rfl)
    refine (integral_mono_ae ((h_prod_V n).sub h_prod_H).norm
      hsum_int h_ae_pw).trans ?_
    have h_eq1 : ∫ z : ℝ≥0 × Ω,
        (F.bound * |Va z * (Vb - H b' j) z| + F.bound * |(Va - H a j) z * ⇑(H b' j) z| +
          |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
            F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
            |⇑(H a j) z * ⇑(H b' j) z|) ∂ν =
        (∫ z : ℝ≥0 × Ω,
          (F.bound * |Va z * (Vb - H b' j) z| + F.bound * |(Va - H a j) z * ⇑(H b' j) z|) ∂ν) +
        ∫ z : ℝ≥0 × Ω,
          |F.fxx (z.1 : ℝ) (Xₙ n z.1 z.2) (basisVec d a) (basisVec d b') -
            F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
            |⇑(H a j) z * ⇑(H b' j) z| ∂ν :=
      integral_add ((hi1.const_mul F.bound).add (hi2.const_mul F.bound)) hi3
    have h_eq2 : ∫ z : ℝ≥0 × Ω,
        (F.bound * |Va z * (Vb - H b' j) z| + F.bound * |(Va - H a j) z * ⇑(H b' j) z|) ∂ν =
        (∫ z : ℝ≥0 × Ω, F.bound * |Va z * (Vb - H b' j) z| ∂ν) +
        ∫ z : ℝ≥0 × Ω, F.bound * |(Va - H a j) z * ⇑(H b' j) z| ∂ν :=
      integral_add (hi1.const_mul F.bound) (hi2.const_mul F.bound)
    rw [h_eq1, h_eq2, integral_const_mul, integral_const_mul]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · calc F.bound * ∫ z, |Va z * (Vb - H b' j) z| ∂ν
          ≤ F.bound * ((‖H a j‖ + 1) * ‖Vb - H b' j‖) :=
            mul_le_mul_of_nonneg_left h_cs1 F.bound_nonneg
        _ = F.bound * (‖H a j‖ + 1) * ‖Vb - H b' j‖ := by ring
    · calc F.bound * ∫ z, |(Va - H a j) z * ⇑(H b' j) z| ∂ν
          ≤ F.bound * (‖H b' j‖ * ‖Va - H a j‖) := mul_le_mul_of_nonneg_left h_cs2 F.bound_nonneg
        _ = F.bound * ‖H b' j‖ * ‖Va - H a j‖ := by ring
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le
    (by simpa only [add_zero] using (h_err1.add h_err2).add h_err3)

/-- Integrability of each term appearing in the multidimensional Itô formula at fixed `t ≤ T`. -/
lemma multi_ito_terms_integrable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {t : ℝ≥0} (htT : t ≤ T) :
    let X := multiItoProcess hW T X₀ b H
    have hX_pred : IsStronglyPredictable ℱ X :=
      multiItoProcess_isStronglyPredictable hW T hX₀ b H
    Integrable (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) μ ∧
    Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) μ ∧
    (∀ a : Fin d, Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) μ) ∧
    (∀ j : Fin m, Integrable (fun ω ↦ itoContinuousMod T (hW.measurable j)
      (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) μ) ∧
    (∀ j a b', Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
        ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) μ) := by
  intro X hX_pred
  let νt := (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).prod μ
  have hle_meas : νt ≤ (timeMeasureT T).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl
  have hf_diff : Integrable (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) μ := by
    have hsm : StronglyMeasurable (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) :=
      ((F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
        ((multiItoProcess_stronglyAdapted hW T hX₀ b H t).mono (ℱ.le t))).sub
        ((F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
          (hX₀.mono (ℱ.le 0)))
    have h_inc_mem : MemLp (fun ω ↦ X t ω - X₀ ω) 2 μ := by
      have heq : (fun ω ↦ X t ω - X₀ ω) =
          fun ω ↦ multiDriftProcess T ℱ b t ω + multiItoIntegralAt hW T H t ω := by
        ext ω; simp only [X, multiItoProcess]; abel
      have hd : MemLp (multiDriftProcess T ℱ b t) 2 μ := by
        simpa [multiDriftProcess_zero] using
          multiDriftProcess_memLp_sub T ℱ b (zero_le (a := t)) htT
      rw [heq]; exact hd.add (multiItoIntegralAt_memLp hW T H htT)
    have h_dom : Integrable (fun ω ↦ F.bound * ‖X t ω - X₀ ω‖ + F.bound * (t : ℝ)) μ :=
      ((h_inc_mem.integrable one_le_two).norm.const_mul F.bound).add (integrable_const _)
    refine h_dom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := F.abs_sub_le (t : ℝ) (X t ω) (X₀ ω)
    have h2 := F.abs_sub_time_le (t : ℝ) 0 (X₀ ω)
    have ht_abs : |(t : ℝ) - 0| = (t : ℝ) := by simp
    rw [ht_abs] at h2
    calc |F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)|
        = |(F.f (t : ℝ) (X t ω) - F.f (t : ℝ) (X₀ ω)) +
            (F.f (t : ℝ) (X₀ ω) - F.f 0 (X₀ ω))| := by congr 1; ring
      _ ≤ |F.f (t : ℝ) (X t ω) - F.f (t : ℝ) (X₀ ω)| +
            |F.f (t : ℝ) (X₀ ω) - F.f 0 (X₀ ω)| := abs_add_le _ _
      _ ≤ F.bound * ‖X t ω - X₀ ω‖ + F.bound * (t : ℝ) := add_le_add h1 h2
  have hft : Integrable
      (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) μ := by
    have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦ F.ft (z.1 : ℝ) (X z.1 z.2)) νt :=
      ((integrable_const F.bound).mono'
        (F.continuous_ft.comp_stronglyMeasurable
          ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
            (hX_pred.mono ℱ.predictable_le_prod))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using F.ft_bound _ _)).mono_measure
        hle_meas
    exact h_prod.integral_prod_right
  have hfx : ∀ a : Fin d, Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(b a) (s, ω) ∂timeMeasure) μ := by
    intro a
    have hb_prod : MemLp (⇑(b a)) 2 ((timeMeasureT T).prod μ) := memLp_prod_of_lp T ℱ (b a)
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) :=
      (Continuous.clm_apply (F.continuous_fx.comp continuous_id)
        continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hX_pred.mono ℱ.predictable_le_prod))
    have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * ⇑(b a) z) νt :=
      ((hb_prod.integrable one_le_two).bdd_mul hsm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using fx_basis_abs_le F _ _ a)).mono_measure hle_meas
    exact h_prod.integral_prod_right
  have hito : ∀ j : Fin m, Integrable (fun ω ↦ itoContinuousMod T (hW.measurable j)
      (multiItoDiffCoeff T ℱ F hX_pred H j) t ω) μ := by
    intro j
    have hmod := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (multiItoDiffCoeff T ℱ F hX_pred H j) htT
    exact ((Lp.memLp _).integrable one_le_two).congr hmod.symm
  have hfxx : ∀ j a b', Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
        ⇑(H a j) (s, ω) * ⇑(H b' j) (s, ω) ∂timeMeasure) μ := by
    intro j a b'
    have ha_mem : MemLp (⇑(H a j)) 2 ((timeMeasureT T).prod μ) := memLp_prod_of_lp T ℱ (H a j)
    have hb_mem : MemLp (⇑(H b' j)) 2 ((timeMeasureT T).prod μ) := memLp_prod_of_lp T ℱ (H b' j)
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')) :=
      (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp continuous_id)
        continuous_const) continuous_const).comp_stronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.prodMk
          (hX_pred.mono ℱ.predictable_le_prod))
    have h_mul_int : Integrable (fun z : ℝ≥0 × Ω ↦ ⇑(H a j) z * ⇑(H b' j) z)
        ((timeMeasureT T).prod μ) := ha_mem.integrable_mul hb_mem
    have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') *
          ⇑(H a j) z * ⇑(H b' j) z) νt :=
      ((h_mul_int.bdd_mul hsm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b')).congr
        (ae_of_all _ fun z ↦ by ring)).mono_measure hle_meas
    exact h_prod.integral_prod_right
  exact ⟨hf_diff, hft, hfx, hito, hfxx⟩

end ItoFormulaLiftHelpers

end OptimizationDynamics.Probability.Multidim
