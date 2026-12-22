/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.WienerItoProcess
import OptimizationDynamics.Probability.WienerStopping

/-! # Original predictable steps with unbounded square-integrable past coefficients -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- An original past-measurable square-integrable coefficient constructs its
actual predictable time-band class and original Wiener increment integral. -/
theorem exists_wiener_predictable_step (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    ∃ ψ : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
          (Set.Ioc a b ×ˢ Set.univ).indicator (fun z ↦ Z z.2)) ∧
      ((fun ω ↦ wienerItoIntegral T ψ ω) =ᵐ[wienerMeasure]
        fun ω ↦ Z ω * (ω b - ω a)) ∧
      ‖ψ‖ ^ 2 = (∫ ω, Z ω ^ 2 ∂wienerMeasure) * ((b : ℝ) - a) := by
  let φ := predictableIndicator wienerMeasure wienerFiltration T a b hab hbT
    Set.univ MeasurableSet.univ
  have hφ := predictableIndicator_ae (μ := wienerMeasure) (ℱ := wienerFiltration) T a b hab hbT
    Set.univ MeasurableSet.univ
  have hsupport : ∀ᵐ z ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration), z.1 ≤ a → φ z = 0 := by
    filter_upwards [hφ] with z hz ha
    rw [hz]
    simp [Set.mem_Ioc, not_lt.mpr ha]
  have hI : (fun ω ↦ wienerItoIntegral T φ ω) =ᵐ[wienerMeasure]
      fun ω ↦ ω b - ω a := by
    simpa only [Set.indicator_univ] using
      wienerItoIntegral_predictableIndicator T a b hab hbT Set.univ MeasurableSet.univ
  have hprod := MathFin.ItoIsometryAdapted.memLp_adapted_mul_increment
    isFilteredPreBrownian_wienerMeasure hab hZm hZ
  have hZI : MemLp (fun ω ↦ Z ω * wienerItoIntegral T φ ω) 2 wienerMeasure := by
    apply hprod.ae_eq
    filter_upwards [hI] with ω hω
    exact congrArg (fun r : ℝ ↦ Z ω * r) hω.symm
  obtain ⟨ψ, hψ, hInt⟩ := MathFin.FilteredIto.CommonLocality.itoIntegralCLMT_smul_of_memLp
    isFilteredPreBrownian_wienerMeasure T a ContinuousMap.measurable_eval
    Z hZm φ hsupport hZI
  have hresult : (fun ω ↦ wienerItoIntegral T ψ ω) =ᵐ[wienerMeasure]
      fun ω ↦ Z ω * (ω b - ω a) := by
    filter_upwards [hInt, hI] with ω hω hi
    exact hω.trans (congrArg (fun r : ℝ ↦ Z ω * r) hi)
  refine ⟨ψ, ?_, hresult, ?_⟩
  · filter_upwards [hψ, hφ] with z hz hφz
    rw [hz, hφz]
    by_cases hmem : z ∈ Set.Ioc a b ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
    · simp only [Set.indicator_of_mem hmem, mul_one]
    · simp only [Set.indicator_of_notMem hmem, mul_zero]
  · rw [← wienerItoIntegral_norm T ψ, MathFin.lp_two_norm_sq]
    calc
      _ = ∫ ω, Z ω ^ 2 * (ω b - ω a) ^ 2 ∂wienerMeasure := by
        apply integral_congr_ae
        filter_upwards [hresult] with ω hω
        rw [hω, mul_pow]
      _ = _ := MathFin.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq
        isFilteredPreBrownian_wienerMeasure hab hZm

private theorem stopped_step_ae (T a b u : ℝ≥0) (Z : C(ℝ≥0, ℝ) → ℝ)
    (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (hψ : ⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
        (Set.Ioc a b ×ˢ Set.univ).indicator (fun z ↦ Z z.2)) :
    ⇑(wienerStoppedIntegrand T (fun _ ↦ u) (isStoppingTime_const wienerFiltration u) ψ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
          (Set.Ioc a (min b u) ×ˢ Set.univ).indicator (fun z ↦ Z z.2) := by
  classical
  filter_upwards [wienerStoppedIntegrand_ae T (fun _ ↦ u)
    (isStoppingTime_const wienerFiltration u) ψ, hψ] with z hz hψz
  rw [hz, hψz]
  simp only [Set.indicator_apply, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
    le_min_iff]
  by_cases hu : z.1 ≤ u <;> by_cases ha : a < z.1 <;> by_cases hb : z.1 ≤ b <;>
    simp [hu, ha, hb]

/-- The original unbounded predictable step has its actual clipped Brownian
increment process, simultaneously throughout its original horizon. -/
theorem wiener_predictable_step_process (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (hψ : ⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
        (Set.Ioc a b ×ˢ Set.univ).indicator (fun z ↦ Z z.2)) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T ψ t ω = Z ω * (ω (min b t) - ω (min a t)) := by
  have hslice (u : ℝ≥0) (huT : u ≤ T) :
      wienerItoIntegralProcess T ψ u =ᵐ[wienerMeasure]
        fun ω ↦ Z ω * (ω (min b u) - ω (min a u)) := by
    let hτ := isStoppingTime_const wienerFiltration u
    let ψs := wienerStoppedIntegrand T (fun _ ↦ u) hτ ψ
    have hM : wienerItoIntegralProcess T ψ u =ᵐ[wienerMeasure]
        fun ω ↦ wienerItoIntegral T ψs ω := by
      filter_upwards [wienerItoIntegralProcess_stopped T (fun _ ↦ u) hτ ψ,
        wienerItoIntegralProcess_terminal T ψs] with ω hs ht
      have hs' : wienerItoIntegralProcess T ψs T ω = wienerItoIntegralProcess T ψ u ω := by
        simpa only [min_eq_right huT] using hs T le_rfl
      exact hs'.symm.trans ht
    have hst := stopped_step_ae T a b u Z ψ hψ
    by_cases hau : a ≤ u
    · obtain ⟨ψu, hψu, hIu, _hnorm⟩ := exists_wiener_predictable_step T a (min b u)
        (le_min hab hau) ((min_le_left b u).trans hbT) Z hZm hZ
      have heq : ψs = ψu := Lp.ext (hst.trans hψu.symm)
      rw [heq] at hM
      simpa only [min_eq_left hau] using hM.trans hIu
    · have hua : u ≤ a := (lt_of_not_ge hau).le
      have hEmpty : Set.Ioc a (min b u) = ∅ :=
        Set.Ioc_eq_empty_of_le ((min_le_right b u).trans hua)
      have hst0 : ⇑ψs =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hst] with z hz
        simpa only [hEmpty, Set.empty_prod, Set.indicator_empty, Pi.zero_apply] using hz
      have heq : ψs = 0 := by
        apply Lp.ext
        filter_upwards [hst0, Lp.coeFn_zero ℝ 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration)] with z hz h0
        exact hz.trans (by simpa only [Pi.zero_apply] using h0.symm)
      rw [heq, map_zero] at hM
      have hzero := hM.trans (Lp.coeFn_zero ℝ 2 wienerMeasure)
      filter_upwards [hzero] with ω hω
      simpa only [Pi.zero_apply, min_eq_right hua, min_eq_right (hua.trans hab),
        sub_self, mul_zero] using hω
  apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (wienerItoIntegralProcess_continuousOn T ψ) _ hslice
  exact ae_of_all _ fun ω ↦
    (continuous_const.mul ((ω.continuous.comp (continuous_const.min continuous_id)).sub
      (ω.continuous.comp (continuous_const.min continuous_id)))).continuousOn

/-- The actual predictable L2 class of a square-integrable past time-band coefficient. -/
noncomputable def wienerStepIntegrand (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) : PredictableL2 wienerMeasure wienerFiltration T :=
  (exists_wiener_predictable_step T a b hab hbT Z hZm hZ).choose

/-- The constructed class is the original raw time-band coefficient. -/
theorem wienerStepIntegrand_ae (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    ⇑(wienerStepIntegrand T a b hab hbT Z hZm hZ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
          (Set.Ioc a b ×ˢ Set.univ).indicator (fun z ↦ Z z.2) :=
  (exists_wiener_predictable_step T a b hab hbT Z hZm hZ).choose_spec.1

/-- The actual original terminal step integral is the past coefficient times the increment. -/
theorem wienerStepIntegrand_integral (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    (fun ω ↦ wienerItoIntegral T (wienerStepIntegrand T a b hab hbT Z hZm hZ) ω)
      =ᵐ[wienerMeasure] fun ω ↦ Z ω * (ω b - ω a) :=
  (exists_wiener_predictable_step T a b hab hbT Z hZm hZ).choose_spec.2.1

/-- Its original L2 energy is the original coefficient second moment times the band length. -/
theorem wienerStepIntegrand_norm_sq (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    ‖wienerStepIntegrand T a b hab hbT Z hZm hZ‖ ^ 2 =
      (∫ ω, Z ω ^ 2 ∂wienerMeasure) * ((b : ℝ) - a) :=
  (exists_wiener_predictable_step T a b hab hbT Z hZm hZ).choose_spec.2.2

/-- Centering and the exact original energy give the actual random-coefficient
step variance, with integrability derived from the constructed L2 integral. -/
theorem wienerStepIntegrand_variance (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    variance (fun ω ↦ wienerItoIntegral T (wienerStepIntegrand T a b hab hbT Z hZm hZ) ω)
      wienerMeasure = (∫ ω, Z ω ^ 2 ∂wienerMeasure) * ((b : ℝ) - a) := by
  rw [variance_of_integral_eq_zero (Lp.memLp _).aemeasurable
    (wienerItoIntegral_integral_eq_zero T _), ← MathFin.lp_two_norm_sq,
    wienerItoIntegral_norm, wienerStepIntegrand_norm_sq]

/-- The actual original continuous step integral has the clipped coordinate formula. -/
theorem wienerStepIntegrand_process (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T (wienerStepIntegrand T a b hab hbT Z hZm hZ) t ω =
        Z ω * (ω (min b t) - ω (min a t)) :=
  wiener_predictable_step_process T a b hab hbT Z hZm hZ _
    (wienerStepIntegrand_ae T a b hab hbT Z hZm hZ)

/-- **Original continuous Wiener steps with unbounded square-integrable past coefficients.**
This differs from [mathfin2026calculus] by deriving the needed product
integrability from original filtered Brownian independence, constructing the
unique original predictable time-band class, and giving its simultaneous
continuous coordinate formula and exact energy without a boundedness certificate.
-/
@[main_result, cite mathfin2026calculus "CommonLocality: unbounded past factors"
  (relation := adapted)]
theorem existsUnique_wiener_predictable_step (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    ∃! ψ : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑ψ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
          (Set.Ioc a b ×ˢ Set.univ).indicator (fun z ↦ Z z.2)) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        wienerItoIntegralProcess T ψ t ω = Z ω * (ω (min b t) - ω (min a t))) ∧
      ‖ψ‖ ^ 2 = (∫ ω, Z ω ^ 2 ∂wienerMeasure) * ((b : ℝ) - a) := by
  refine ⟨wienerStepIntegrand T a b hab hbT Z hZm hZ,
    ⟨wienerStepIntegrand_ae T a b hab hbT Z hZm hZ,
      wienerStepIntegrand_process T a b hab hbT Z hZm hZ,
      wienerStepIntegrand_norm_sq T a b hab hbT Z hZm hZ⟩, ?_⟩
  intro ψ hψ
  exact Lp.ext (hψ.1.trans (wienerStepIntegrand_ae T a b hab hbT Z hZm hZ).symm)

end OptimizationDynamics
