/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerExpectations
public import OptimizationDynamics.Probability.WienerItoProcess
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonStopping
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.SDEGlobal

/-! # Stopping the original Wiener integrands and processes

Native finite-valued stopping times construct truncated predictable L2
integrands. Their original integral and drift processes stop at the same time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

private theorem integral_time_cutoff (ν : Measure ℝ≥0) (g : ℝ≥0 → ℝ) (T u : ℝ≥0) :
    (∫ s in Set.Ioc 0 T, (if s ≤ u then g s else 0) ∂ν) =
      ∫ s in Set.Ioc 0 (min T u), g s ∂ν := by
  change (∫ s in Set.Ioc 0 T, (Set.Iic u).indicator g s ∂ν) = _
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]

/-- Native finite-valued stopping times satisfy the selected integral engine's predicate. -/
theorem wienerStoppingTime_isStop {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    MathFin.FilteredIto.CommonStopping.IsStop wienerFiltration τ := by
  intro r
  simpa only [WithTop.coe_le_coe] using hτ r

/-- The actual predictable L2 truncation at an original native stopping time. -/
noncomputable def wienerStoppedIntegrand (T : ℝ≥0) (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
  MathFin.FilteredIto.CommonStopping.stopKernel T (wienerStoppingTime_isStop hτ)

/-- The constructed stopped class is the original time-event truncation. -/
theorem wienerStoppedIntegrand_ae (T : ℝ≥0) (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ⇑(wienerStoppedIntegrand T τ hτ φ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ if z.1 ≤ τ z.2 then φ z else 0 := by
  have h := MathFin.FilteredIto.CommonStopping.coeFn_stopKernel T
    (wienerStoppingTime_isStop hτ) φ
  filter_upwards [h] with z hz
  simpa [wienerStoppedIntegrand, MathFin.FilteredIto.CommonStopping.stopFactor_apply] using hz

/-- Stopping the integrand stops the actual continuous original integral, simultaneously
at every time within the horizon. -/
theorem wienerItoIntegralProcess_stopped (T : ℝ≥0) (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T (wienerStoppedIntegrand T τ hτ φ) t ω =
        wienerItoIntegralProcess T φ (min t (τ ω)) ω :=
  MathFin.FilteredIto.CommonStopping.itoContinuousMod_stopKernel
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) (wienerStoppingTime_isStop hτ) φ

/-- The actual integral at a stopping time clipped to the horizon is integrable
and centered, with integrability derived from its stopped L2 integrand. -/
theorem wienerItoIntegralProcess_stopped_integral_eq_zero (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    Integrable (fun ω ↦ wienerItoIntegralProcess T φ (min T (τ ω)) ω) wienerMeasure ∧
      (∫ ω, wienerItoIntegralProcess T φ (min T (τ ω)) ω ∂wienerMeasure) = 0 := by
  have hterminal : (fun ω ↦
      wienerItoIntegral T (wienerStoppedIntegrand T τ hτ φ) ω) =ᵐ[wienerMeasure]
        fun ω ↦ wienerItoIntegralProcess T φ (min T (τ ω)) ω :=
    MathFin.FilteredIto.CommonStopping.itoIntegralCLMT_stopKernel
      isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval
      (fun ω ↦ ω.continuous) (wienerStoppingTime_isStop hτ) φ
  have hI : Integrable (fun ω ↦
      wienerItoIntegral T (wienerStoppedIntegrand T τ hτ φ) ω) wienerMeasure :=
    (Lp.memLp _).integrable one_le_two
  exact ⟨hI.congr hterminal,
    (integral_congr_ae hterminal).symm.trans (wienerItoIntegral_integral_eq_zero T _)⟩

/-- Stopping both original coefficients stops the actual original Ito process. -/
theorem wienerItoProcess_stopped (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoProcess T x₀ (wienerStoppedIntegrand T τ hτ β)
        (wienerStoppedIntegrand T τ hτ γ) t ω =
          wienerItoProcess T x₀ β γ (min t (τ ω)) ω := by
  have hdStop := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval
    (G := wienerStoppedIntegrand T τ hτ β)
    (f := fun s ω ↦ if s ≤ τ ω then β (s, ω) else 0)
    (wienerStoppedIntegrand_ae T τ hτ β)
  have hd := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval β
  filter_upwards [hdStop, hd, wienerItoIntegralProcess_stopped T τ hτ γ]
    with ω hdStop hd hM t ht
  have hi : (∫ s in Set.Ioc 0 t,
      (if s ≤ τ ω then β (s, ω) else 0) ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 (min t (τ ω)), β (s, ω) ∂brownianTimeMeasure :=
    integral_time_cutoff brownianTimeMeasure (fun r ↦ β (r, ω)) t (τ ω)
  change x₀ + MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval (wienerStoppedIntegrand T τ hτ β) t ω +
        wienerItoIntegralProcess T (wienerStoppedIntegrand T τ hτ γ) t ω =
      x₀ + MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
        T ContinuousMap.measurable_eval β (min t (τ ω)) ω +
          wienerItoIntegralProcess T γ (min t (τ ω)) ω
  rw [hdStop t ht, hM t ht, hd (min t (τ ω)) ((min_le_left _ _).trans ht), hi]
  rfl

/-- The actual drift correction of a deterministic stopped process integrates over
the original prefix, including the diffusion-square correction. -/
theorem wienerItoDriftIntegrand_stopped_integral (T u : ℝ≥0) (huT : u ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) (f' f'' : ℝ → ℝ) :
    (fun ω ↦ ∫ s in Set.Ioc 0 T,
      wienerItoDriftIntegrand T x₀
        (wienerStoppedIntegrand T (fun _ ↦ u) (isStoppingTime_const wienerFiltration u) β)
        (wienerStoppedIntegrand T (fun _ ↦ u) (isStoppingTime_const wienerFiltration u) γ)
        f' f'' s ω ∂brownianTimeMeasure) =ᵐ[wienerMeasure]
      fun ω ↦ ∫ s in Set.Ioc 0 u,
        wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure := by
  let hτ := isStoppingTime_const wienerFiltration u
  let βu := wienerStoppedIntegrand T (fun _ ↦ u) hτ β
  let γu := wienerStoppedIntegrand T (fun _ ↦ u) hτ γ
  have hβs : ∀ᵐ ω ∂wienerMeasure,
      ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        βu (s, ω) = if s ≤ u then β (s, ω) else 0 := by
    have hp := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (wienerStoppedIntegrand_ae T (fun _ ↦ u) hτ β)
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have hγs : ∀ᵐ ω ∂wienerMeasure,
      ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        γu (s, ω) = if s ≤ u then γ (s, ω) else 0 := by
    have hp := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (wienerStoppedIntegrand_ae T (fun _ ↦ u) hτ γ)
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have hpath : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoProcess T x₀ βu γu t ω = wienerItoProcess T x₀ β γ (min t u) ω :=
    wienerItoProcess_stopped T x₀ β γ (fun _ ↦ u) hτ
  filter_upwards [hβs, hγs, hpath] with ω hβ hγ hpath
  calc
    _ = ∫ s in Set.Ioc 0 T,
        (if s ≤ u then wienerItoDriftIntegrand T x₀ β γ f' f'' s ω else 0)
          ∂brownianTimeMeasure := by
      apply integral_congr_ae
      filter_upwards [hβ, hγ, MathFin.FilteredIto.ae_le_T_timeMeasureT T]
        with s hβ hγ hsT
      change wienerItoDriftIntegrand T x₀ βu γu f' f'' s ω = _
      dsimp [wienerItoDriftIntegrand]
      rw [hpath s hsT]
      by_cases hs : s ≤ u
      · simp only [hβ, hγ, ite_eq_left hs, min_eq_left hs]
      · simp [hβ, hγ, hs]
    _ = _ := by
      simpa only [min_eq_right huT] using integral_time_cutoff brownianTimeMeasure
        (fun s ↦ wienerItoDriftIntegrand T x₀ β γ f' f'' s ω) T u

/-- The original finite-horizon Ito process satisfies Dynkin's identity at every
prefix time of that same process. -/
theorem wiener_ito_dynkin_at (T u : ℝ≥0) (huT : u ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ u ω)) wienerMeasure ∧
      (∫ ω, f (wienerItoProcess T x₀ β γ u ω) ∂wienerMeasure) = f x₀ +
        ∫ s in Set.Ioc 0 u, (∫ ω,
          wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂wienerMeasure) ∂brownianTimeMeasure := by
  let hτ := isStoppingTime_const wienerFiltration u
  let βu : PredictableL2 wienerMeasure wienerFiltration T :=
    wienerStoppedIntegrand T (fun _ ↦ u) hτ β
  let γu : PredictableL2 wienerMeasure wienerFiltration T :=
    wienerStoppedIntegrand T (fun _ ↦ u) hτ γ
  have hpath := wienerItoProcess_stopped T x₀ β γ (fun _ ↦ u) hτ
  have hterminal : (fun ω ↦ f (wienerItoProcess T x₀ β γ u ω)) =ᵐ[wienerMeasure]
      fun ω ↦ f (wienerItoProcess T x₀ βu γu T ω) := by
    filter_upwards [hpath] with ω hp
    simpa only [min_eq_right huT] using (congrArg f (hp T le_rfl)).symm
  have hD := wienerItoDriftIntegrand_stopped_integral T u huT x₀ β γ f' f''
  have hNat := wiener_ito_dynkin T x₀ βu γu hf hf' hf'' hf1 hf2
  have hA := predictableL2_drift_correction_integrable T (wienerItoProcess T x₀ β γ)
    (wienerItoProcess_predictable T x₀ β γ) β γ
    (Differentiable.continuous fun x ↦ (hf' x).differentiableAt) hf'' hf1 hf2
  have hsub : (brownianTimeMeasure.restrict (Set.Ioc 0 u)).prod wienerMeasure ≤
      (brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right huT) le_rfl) le_rfl
  have hAu := hA.mono_measure hsub
  refine ⟨hNat.1.congr hterminal.symm, ?_⟩
  calc
    _ = ∫ ω, f (wienerItoProcess T x₀ βu γu T ω) ∂wienerMeasure :=
      integral_congr_ae hterminal
    _ = f x₀ + ∫ ω, (∫ s in Set.Ioc 0 T,
        wienerItoDriftIntegrand T x₀ βu γu f' f'' s ω ∂brownianTimeMeasure) ∂wienerMeasure :=
      hNat.2
    _ = f x₀ + ∫ ω, (∫ s in Set.Ioc 0 u,
        wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) ∂wienerMeasure :=
      congrArg (fun r : ℝ ↦ f x₀ + r) (integral_congr_ae hD)
    _ = _ := congrArg (fun r : ℝ ↦ f x₀ + r)
      (integral_integral_swap (f := wienerItoDriftIntegrand T x₀ β γ f' f'') hAu).symm

end OptimizationDynamics
