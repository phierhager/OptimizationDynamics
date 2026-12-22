/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerMoments
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonStopping
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Probability.WienerForwardEquation

/-! # Original Wiener interval energies and solution time-increment moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The native predictable restriction of an original coefficient to a deterministic time band. -/
noncomputable def wienerBandIntegrand (T a b : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  MathFin.FilteredIto.CommonStopping.band T a b ContinuousMap.measurable_eval φ

/-- The native band restriction is the original time-band indicator times the coefficient. -/
theorem wienerBandIntegrand_ae (T a b : ℝ≥0) (hab : a ≤ b)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ⇑(wienerBandIntegrand T a b φ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      (Set.Ioc a b ×ˢ Set.univ).indicator (fun z ↦ φ z) := by
  filter_upwards [MathFin.FilteredIto.CommonStopping.coeFn_band
    T a b ContinuousMap.measurable_eval φ] with z hz
  rw [show wienerBandIntegrand T a b φ z =
    (if a < z.1 then φ z else 0) - (if b < z.1 then φ z else 0) from hz]
  by_cases ha : a < z.1
  · by_cases hb : z.1 ≤ b
    · simp [Set.mem_Ioc, ha, hb, not_lt.mpr hb]
    · simp [Set.mem_Ioc, ha, hb, lt_of_not_ge hb]
  · have hb : ¬ b < z.1 := not_lt.mpr ((le_of_not_gt ha).trans hab)
    simp [Set.mem_Ioc, ha, hb]

/-- The exact original band energy is its original time integral of slice second moments. -/
theorem wienerBandIntegrand_norm_sq (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖wienerBandIntegrand T a b φ‖ ^ 2 =
      ∫ s in Set.Ioc a b, ∫ ω, φ (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure := by
  let S := Set.Ioc a b ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
  have hS : MeasurableSet[wienerFiltration.predictable] S :=
    MeasureTheory.measurableSet_predictable_Ioc_prod a b MeasurableSet.univ
  have hμ : ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure).restrict S =
      (brownianTimeMeasure.restrict (Set.Ioc a b)).prod wienerMeasure := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    dsimp [MathFin.FilteredIto.CommonPredictable.timeMeasureT]
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ a from zero_le) hbT)]
  have hint := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp φ)).integrable_sq
  have hInt : Integrable (fun z ↦ φ z ^ 2)
      ((brownianTimeMeasure.restrict (Set.Ioc a b)).prod wienerMeasure) := by
    rw [← hμ]
    exact hint.restrict
  calc
    _ = ∫ z, S.indicator (fun z ↦ φ z ^ 2) z
        ∂MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration := by
      rw [MathFin.lp_two_norm_sq]
      apply integral_congr_ae
      filter_upwards [wienerBandIntegrand_ae T a b hab φ] with z hz
      rw [hz]
      change (S.indicator (fun z ↦ φ z) z) ^ 2 = S.indicator (fun z ↦ φ z ^ 2) z
      by_cases hmem : z ∈ S
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        norm_num
    _ = ∫ z in S, φ z ^ 2
        ∂((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) := by
      have hm : StronglyMeasurable[wienerFiltration.predictable]
          (S.indicator (fun z ↦ φ z ^ 2)) := ((Lp.stronglyMeasurable φ).pow 2).indicator hS
      exact (integral_trim wienerFiltration.predictable_le_prod hm).symm.trans
        (integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ))
    _ = ∫ z, φ z ^ 2 ∂((brownianTimeMeasure.restrict (Set.Ioc a b)).prod wienerMeasure) :=
      congrArg (fun μ ↦ ∫ z, φ z ^ 2 ∂μ) hμ
    _ = _ := (integral_integral (f := fun s ω ↦ φ (s, ω) ^ 2) hInt).symm

/-- Any original representative of the coefficient gives the same exact band energy. -/
theorem wienerBandIntegrand_norm_sq_of_ae (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (φ : PredictableL2 wienerMeasure wienerFiltration T)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hφ : ⇑φ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] Function.uncurry f) :
    ‖wienerBandIntegrand T a b φ‖ ^ 2 =
      ∫ s in Set.Ioc a b, ∫ ω, f s ω ^ 2 ∂wienerMeasure ∂brownianTimeMeasure := by
  rw [wienerBandIntegrand_norm_sq T a b hab hbT]
  have hsub : brownianTimeMeasure.restrict (Set.Ioc a b) ≤
      MathFin.FilteredIto.CommonPredictable.timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ a from zero_le) hbT) le_rfl
  apply integral_congr_ae
  filter_upwards [(Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod hφ)).filter_mono (ae_mono hsub)] with s hs
  apply integral_congr_ae
  filter_upwards [hs] with ω hω
  exact congrArg (fun x : ℝ ↦ x ^ 2) hω

/-- A bound on the actual original slice moments bounds energy by band length.
The required mean integrability is derived from the original predictable L2 class. -/
theorem wienerBandIntegrand_norm_sq_le (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (φ : PredictableL2 wienerMeasure wienerFiltration T)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hφ : ⇑φ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] Function.uncurry f)
    (C : ℝ) (hC : ∀ s ∈ Set.Ioc a b, (∫ ω, f s ω ^ 2 ∂wienerMeasure) ≤ C) :
    ‖wienerBandIntegrand T a b φ‖ ^ 2 ≤ C * ((b : ℝ) - a) := by
  have hsub : brownianTimeMeasure.restrict (Set.Ioc a b) ≤
      MathFin.FilteredIto.CommonPredictable.timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ a from zero_le) hbT) le_rfl
  have hint := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp φ)).integrable_sq
  have hmean : (fun s ↦ ∫ ω, φ (s, ω) ^ 2 ∂wienerMeasure)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.timeMeasureT T]
        fun s ↦ ∫ ω, f s ω ^ 2 ∂wienerMeasure := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (ae_of_ae_trim wienerFiltration.predictable_le_prod hφ)] with s hs
    apply integral_congr_ae
    filter_upwards [hs] with ω hω
    exact congrArg (fun x : ℝ ↦ x ^ 2) hω
  have hm : Integrable (fun s ↦ ∫ ω, f s ω ^ 2 ∂wienerMeasure)
      (brownianTimeMeasure.restrict (Set.Ioc a b)) :=
    (hint.integral_prod_left.congr hmean).mono_measure hsub
  let : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  rw [wienerBandIntegrand_norm_sq_of_ae T a b hab hbT φ f hφ]
  calc
    _ ≤ ∫ _s in Set.Ioc a b, C ∂brownianTimeMeasure :=
      integral_mono_ae hm (integrable_const C)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s hs)
    _ = _ := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
        MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal
          (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)), smul_eq_mul, mul_comm]

/-- The actual original band integral is the difference of the actual continuous prefix values. -/
theorem wienerBandIntegrand_integral (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerItoIntegral T (wienerBandIntegrand T a b φ) ω) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω := by
  have hLP : wienerItoIntegral T (wienerBandIntegrand T a b φ) =
      wienerItoIntegralAt T b φ - wienerItoIntegralAt T a φ :=
    MathFin.FilteredIto.CommonStopping.itoIntegralCLMT_band
      isFilteredPreBrownian_wienerMeasure T a b (hab.trans hbT) hbT
      ContinuousMap.measurable_eval φ
  filter_upwards [Lp.coeFn_sub (wienerItoIntegralAt T b φ) (wienerItoIntegralAt T a φ),
    wienerItoIntegralProcess_modification T φ hbT,
    wienerItoIntegralProcess_modification T φ (hab.trans hbT)] with ω hs hb ha
  rw [hLP, hs, Pi.sub_apply, ← hb, ← ha]

/-- The actual original continuous stochastic-integral increment has exact band energy. -/
theorem wienerItoIntegralProcess_increment_second_moment (T a b : ℝ≥0)
    (hab : a ≤ b) (hbT : b ≤ T) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    (∫ ω, (wienerItoIntegralProcess T φ b ω - wienerItoIntegralProcess T φ a ω) ^ 2
      ∂wienerMeasure) = ‖wienerBandIntegrand T a b φ‖ ^ 2 := by
  rw [← wienerItoIntegral_norm, MathFin.lp_two_norm_sq]
  apply integral_congr_ae
  filter_upwards [wienerBandIntegrand_integral T a b hab hbT φ] with ω hω
  exact congrArg (fun x : ℝ ↦ x ^ 2) hω.symm

/-- The actual original drift of a band is the difference of its original prefix drift values. -/
theorem wienerBandIntegrand_drift (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerDriftProcess T (wienerBandIntegrand T a b φ) T =ᵐ[wienerMeasure]
      fun ω ↦ wienerDriftProcess T φ b ω - wienerDriftProcess T φ a ω := by
  have hrep : ⇑(wienerBandIntegrand T a b φ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      Function.uncurry (fun s ω ↦ (Set.Ioc a b).indicator (fun u ↦ φ (u, ω)) s) := by
    filter_upwards [wienerBandIntegrand_ae T a b hab φ] with z hz
    rw [hz]
    simp only [Set.indicator_apply, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval hrep
  have hφd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval
    (G := φ) (f := fun s ω ↦ φ (s, ω)) (Filter.EventuallyEq.refl _ _)
  have hprod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp φ)
  have hslices : ∀ᵐ ω ∂wienerMeasure,
      MemLp (fun s ↦ φ (s, ω)) 2 (MathFin.FilteredIto.CommonPredictable.timeMeasureT T) := by
    filter_upwards [hprod.aestronglyMeasurable.prodMk_right,
      hprod.integrable_sq.prod_left_ae] with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).2 hi
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 T :=
    Set.Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ a from zero_le) hbT
  filter_upwards [hd, hφd, hslices] with ω hd hφd hsl
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval (wienerBandIntegrand T a b φ) T ω = _
  rw [hd T le_rfl]
  change (∫ s in Set.Ioc 0 T, (Set.Ioc a b).indicator (fun u ↦ φ (u, ω)) s
    ∂brownianTimeMeasure) = _
  have hdiff : Set.Ioc (0 : ℝ≥0) b \ Set.Ioc 0 a = Set.Ioc a b := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hs0, hsb⟩, hsa⟩
      exact ⟨lt_of_not_ge (fun h ↦ hsa ⟨hs0, h⟩), hsb⟩
    · rintro ⟨has, hsb⟩
      exact ⟨⟨lt_of_le_of_lt zero_le has, hsb⟩, fun h ↦ not_lt_of_ge h.2 has⟩
  calc
    _ = ∫ s in Set.Ioc a b, φ (s, ω) ∂brownianTimeMeasure := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub]
    _ = (∫ s in Set.Ioc 0 b, φ (s, ω) ∂brownianTimeMeasure) -
        ∫ s in Set.Ioc 0 a, φ (s, ω) ∂brownianTimeMeasure := by
      rw [← hdiff]
      exact setIntegral_sdiff measurableSet_Ioc
        ((hsl.integrable (by norm_num)).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hbT) le_rfl))
        (Set.Ioc_subset_Ioc_right hab)
    _ = _ := congrArg₂ (fun x y : ℝ ↦ x - y) (hφd b hbT).symm
      (hφd a (hab.trans hbT)).symm

/-- Original band energy bounds the actual original drift increment second moment. -/
theorem wienerDriftProcess_increment_second_moment_le (T a b : ℝ≥0)
    (hab : a ≤ b) (hbT : b ≤ T) (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    (∫ ω, (wienerDriftProcess T φ b ω - wienerDriftProcess T φ a ω) ^ 2
      ∂wienerMeasure) ≤ (T : ℝ) * ‖wienerBandIntegrand T a b φ‖ ^ 2 := by
  have heq : (∫ ω, (wienerDriftProcess T φ b ω - wienerDriftProcess T φ a ω) ^ 2
      ∂wienerMeasure) =
      ∫ ω, wienerDriftProcess T (wienerBandIntegrand T a b φ) T ω ^ 2 ∂wienerMeasure := by
    apply integral_congr_ae
    filter_upwards [wienerBandIntegrand_drift T a b hab hbT φ] with ω hω
    exact congrArg (fun x : ℝ ↦ x ^ 2) hω.symm
  rw [heq]
  exact wienerDriftProcess_second_moment_le T _ le_rfl

/-- The actual original Ito-process increment is controlled by its two original band energies. -/
theorem wienerItoProcess_increment_second_moment_le (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    (∫ ω, (wienerItoProcess T x₀ β γ b ω - wienerItoProcess T x₀ β γ a ω) ^ 2
      ∂wienerMeasure) ≤
        2 * (T : ℝ) * ‖wienerBandIntegrand T a b β‖ ^ 2 +
          2 * ‖wienerBandIntegrand T a b γ‖ ^ 2 := by
  let D := fun ω ↦ wienerDriftProcess T β b ω - wienerDriftProcess T β a ω
  let M := fun ω ↦ wienerItoIntegralProcess T γ b ω - wienerItoIntegralProcess T γ a ω
  have hD : MemLp D 2 wienerMeasure :=
    (wienerDriftProcess_memLp T β hbT).sub (wienerDriftProcess_memLp T β (hab.trans hbT))
  have hM : MemLp M 2 wienerMeasure :=
    (wienerItoIntegralProcess_memLp T γ hbT).sub
      (wienerItoIntegralProcess_memLp T γ (hab.trans hbT))
  have hI := (wienerItoProcess_memLp T x₀ β γ hbT).sub
    (wienerItoProcess_memLp T x₀ β γ (hab.trans hbT))
  have hR : Integrable (fun ω ↦ 2 * D ω ^ 2 + 2 * M ω ^ 2) wienerMeasure :=
    (hD.integrable_sq.const_mul 2).add (hM.integrable_sq.const_mul 2)
  have hpt : ∀ᵐ ω ∂wienerMeasure,
      (wienerItoProcess T x₀ β γ b ω - wienerItoProcess T x₀ β γ a ω) ^ 2 ≤
        2 * D ω ^ 2 + 2 * M ω ^ 2 := by
    apply ae_of_all
    intro ω
    change ((x₀ + wienerDriftProcess T β b ω + wienerItoIntegralProcess T γ b ω) -
      (x₀ + wienerDriftProcess T β a ω + wienerItoIntegralProcess T γ a ω)) ^ 2 ≤ _
    dsimp [D, M]
    nlinarith [sq_nonneg ((wienerDriftProcess T β b ω - wienerDriftProcess T β a ω) -
      (wienerItoIntegralProcess T γ b ω - wienerItoIntegralProcess T γ a ω))]
  calc
    _ ≤ ∫ ω, 2 * D ω ^ 2 + 2 * M ω ^ 2 ∂wienerMeasure :=
      integral_mono_ae hI.integrable_sq hR hpt
    _ = 2 * (∫ ω, D ω ^ 2 ∂wienerMeasure) + 2 * ∫ ω, M ω ^ 2 ∂wienerMeasure := by
      rw [integral_add (hD.integrable_sq.const_mul 2) (hM.integrable_sq.const_mul 2)]
      simp only [integral_const_mul]
    _ ≤ _ := by
      have hd := wienerDriftProcess_increment_second_moment_le T a b hab hbT β
      have hm := wienerItoIntegralProcess_increment_second_moment T a b hab hbT γ
      change (∫ ω, M ω ^ 2 ∂wienerMeasure) = _ at hm
      change (∫ ω, D ω ^ 2 ∂wienerMeasure) ≤ _ at hd
      rw [hm]
      linarith

/-- Raw global Lipschitz bounds derive a uniform mean-square time-increment
bound for every actual solution on the fixed original Wiener horizon. -/
theorem IsWienerSDESolution.exists_increment_second_moment_bound {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      MemLp (fun ω ↦ X b ω - X a ω) 2 wienerMeasure ∧
        (∫ ω, (X b ω - X a ω) ^ 2 ∂wienerMeasure) ≤ C * ((b : ℝ) - a) := by
  obtain ⟨β, hβ, hpath⟩ := hX.exists_ito_representation hb
  obtain ⟨K, hK, hbound⟩ := hX.exists_uniform_second_moment hb
  let Cb := 2 * b 0 ^ 2 + 2 * (Lb : ℝ) ^ 2 * K
  let Cσ := 2 * σ 0 ^ 2 + 2 * (Lσ : ℝ) ^ 2 * K
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  have hCσ : 0 ≤ Cσ := by dsimp [Cσ]; positivity
  have hXm (s : ℝ≥0) : StronglyMeasurable (X s) :=
    (hX.predictable.stronglyAdapted s).mono (wienerFiltration.le s)
  have hbnd (s : ℝ≥0) (hsT : s ≤ T) :
      (∫ ω, b (X s ω) ^ 2 ∂wienerMeasure) ≤ Cb :=
    (wiener_lipschitz_comp_moments hb (hXm s) (hbound s hsT).1).2.trans
      (add_le_add (le_refl (2 * b 0 ^ 2)) (mul_le_mul_of_nonneg_left (hbound s hsT).2
        (show 0 ≤ (2 : ℝ) * (Lb : ℝ) ^ 2 by positivity)))
  have hσnd (s : ℝ≥0) (hsT : s ≤ T) :
      (∫ ω, σ (X s ω) ^ 2 ∂wienerMeasure) ≤ Cσ :=
    (wiener_lipschitz_comp_moments hσ (hXm s) (hbound s hsT).1).2.trans
      (add_le_add (le_refl (2 * σ 0 ^ 2)) (mul_le_mul_of_nonneg_left (hbound s hsT).2
        (show 0 ≤ (2 : ℝ) * (Lσ : ℝ) ^ 2 by positivity)))
  refine ⟨2 * (T : ℝ) * Cb + 2 * Cσ, by positivity, ?_⟩
  intro a d had hdT
  have hdiff : (fun ω ↦ X d ω - X a ω) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoProcess T x₀ β H d ω - wienerItoProcess T x₀ β H a ω :=
    hpath.mono fun ω hω ↦ congrArg₂ (fun x y : ℝ ↦ x - y)
      (hω d hdT) (hω a (had.trans hdT))
  refine ⟨((hbound d hdT).1.sub (hbound a (had.trans hdT)).1), ?_⟩
  have hsq := integral_congr_ae (hdiff.mono fun ω hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω)
  rw [hsq]
  have hB := wienerBandIntegrand_norm_sq_le T a d had hdT β
    (fun s ω ↦ b (X s ω)) hβ Cb (fun s hs ↦ hbnd s (hs.2.trans hdT))
  have hS := wienerBandIntegrand_norm_sq_le T a d had hdT H
    (fun s ω ↦ σ (X s ω)) hX.diffusion Cσ (fun s hs ↦ hσnd s (hs.2.trans hdT))
  calc
    _ ≤ 2 * (T : ℝ) * ‖wienerBandIntegrand T a d β‖ ^ 2 +
        2 * ‖wienerBandIntegrand T a d H‖ ^ 2 :=
      wienerItoProcess_increment_second_moment_le T a d had hdT x₀ β H
    _ ≤ 2 * (T : ℝ) * (Cb * ((d : ℝ) - a)) + 2 * (Cσ * ((d : ℝ) - a)) :=
      add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
        (mul_le_mul_of_nonneg_left hS (by positivity))
    _ = _ := by ring

/-- **Constructed original scalar Lipschitz solutions with uniform and increment second moments.**
This differs from [mathfin2026calculus] by deriving genuine slice square
integrability, uniform second moments and time-increment bounds for its actual
original Wiener solution, from the raw coefficients and deterministic initial
value. Neither a moment certificate nor a solution is supplied.
-/
@[main_result, cite mathfin2026calculus "Filtered.SDEGlobal: original solution and drift energy"
  (relation := adapted)]
theorem exists_wiener_lipschitz_second_moment_bounds (T : ℝ≥0)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T b σ x₀ X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
        (∀ s ≤ T, MemLp (X s) 2 wienerMeasure ∧
          (∫ ω, X s ω ^ 2 ∂wienerMeasure) ≤ K) ∧
        ∀ a d : ℝ≥0, a ≤ d → d ≤ T →
          MemLp (fun ω ↦ X d ω - X a ω) 2 wienerMeasure ∧
          (∫ ω, (X d ω - X a ω) ^ 2 ∂wienerMeasure) ≤ C * ((d : ℝ) - a) := by
  obtain ⟨X, H, hX, hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde T hb hσ x₀
  obtain ⟨K, hK, hbound⟩ := hX.exists_uniform_second_moment hb
  obtain ⟨C, hC, hinc⟩ := hX.exists_increment_second_moment_bound hb hσ
  exact ⟨X, H, hX, hcont, K, C, hK, hC, hbound, hinc⟩

end OptimizationDynamics
