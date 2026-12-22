/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerForwardEquation
public import OptimizationDynamics.Probability.WienerStopping
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Martingale.ContinuousVille

/-! # Lyapunov estimates for the original Wiener diffusion

Stopping the actual predictable integrands gives Dynkin's identity at native
stopping times. A nonpositive original generator then bounds the expected
Lyapunov function of the actual stopped solution.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

private theorem integral_random_prefix_congr {T : ℝ≥0}
    {g h : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hgh : Function.uncurry g =ᵐ[(brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure]
        Function.uncurry h) (τ : C(ℝ≥0, ℝ) → ℝ≥0) :
    (fun ω ↦ ∫ s in Set.Ioc 0 (min T (τ ω)), g s ω ∂brownianTimeMeasure)
      =ᵐ[wienerMeasure]
        fun ω ↦ ∫ s in Set.Ioc 0 (min T (τ ω)), h s ω ∂brownianTimeMeasure := by
  have hp := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgh)
  filter_upwards [hp] with ω hω
  apply integral_congr_ae
  exact ae_mono (Measure.restrict_mono
    (Set.Ioc_subset_Ioc_right (min_le_left _ _)) le_rfl) hω

/-- The stopped correction integrates over the original random prefix, including
the diffusion-square term and stopping times exceeding the horizon. -/
theorem wienerItoDriftIntegrand_random_stopped_integral (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (f' f'' : ℝ → ℝ) :
    (fun ω ↦ ∫ s in Set.Ioc 0 T,
      wienerItoDriftIntegrand T x₀ (wienerStoppedIntegrand T τ hτ β)
        (wienerStoppedIntegrand T τ hτ γ) f' f'' s ω ∂brownianTimeMeasure)
      =ᵐ[wienerMeasure] fun ω ↦ ∫ s in Set.Ioc 0 (min T (τ ω)),
        wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure := by
  let βτ := wienerStoppedIntegrand T τ hτ β
  let γτ := wienerStoppedIntegrand T τ hτ γ
  have hβs : ∀ᵐ ω ∂wienerMeasure,
      ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        βτ (s, ω) = if s ≤ τ ω then β (s, ω) else 0 := by
    have hp := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (wienerStoppedIntegrand_ae T τ hτ β)
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have hγs : ∀ᵐ ω ∂wienerMeasure,
      ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        γτ (s, ω) = if s ≤ τ ω then γ (s, ω) else 0 := by
    have hp := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (wienerStoppedIntegrand_ae T τ hτ γ)
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  filter_upwards [hβs, hγs, wienerItoProcess_stopped T x₀ β γ τ hτ]
    with ω hβ hγ hpath
  calc
    _ = ∫ s in Set.Ioc 0 T,
        (if s ≤ τ ω then wienerItoDriftIntegrand T x₀ β γ f' f'' s ω else 0)
          ∂brownianTimeMeasure := by
      apply integral_congr_ae
      filter_upwards [hβ, hγ, MathFin.FilteredIto.ae_le_T_timeMeasureT T]
        with s hβ hγ hsT
      change wienerItoDriftIntegrand T x₀ βτ γτ f' f'' s ω = _
      dsimp [wienerItoDriftIntegrand]
      rw [hpath s hsT]
      by_cases hs : s ≤ τ ω
      · simp only [hβ, hγ, ite_eq_left hs, min_eq_left hs]
      · simp [hβ, hγ, hs]
    _ = _ := by
      change (∫ s in Set.Ioc 0 T, (Set.Iic (τ ω)).indicator
        (fun s ↦ wienerItoDriftIntegrand T x₀ β γ f' f'' s ω) s
          ∂brownianTimeMeasure) = _
      rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]

/-- Dynkin's identity for the actual original Ito process at any finite-valued
native stopping time, clipped to its original horizon. -/
theorem wiener_ito_dynkin_stopped (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ (min T (τ ω)) ω)) wienerMeasure ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (min T (τ ω)),
        wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) wienerMeasure ∧
      (∫ ω, f (wienerItoProcess T x₀ β γ (min T (τ ω)) ω) ∂wienerMeasure) = f x₀ +
        ∫ ω, (∫ s in Set.Ioc 0 (min T (τ ω)),
          wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) ∂wienerMeasure := by
  let βτ := wienerStoppedIntegrand T τ hτ β
  let γτ := wienerStoppedIntegrand T τ hτ γ
  have hterminal : (fun ω ↦ f (wienerItoProcess T x₀ βτ γτ T ω)) =ᵐ[wienerMeasure]
      fun ω ↦ f (wienerItoProcess T x₀ β γ (min T (τ ω)) ω) := by
    filter_upwards [wienerItoProcess_stopped T x₀ β γ τ hτ] with ω hp
    exact congrArg f (hp T le_rfl)
  have hA := wienerItoDriftIntegrand_random_stopped_integral T x₀ β γ τ hτ f' f''
  have hD := wiener_ito_dynkin T x₀ βτ γτ hf hf' hf'' hf1 hf2
  refine ⟨hD.1.congr hterminal,
    (wienerItoDriftIntegrand_integrable T x₀ βτ γτ hf hf' hf'' hf1 hf2).congr hA, ?_⟩
  rw [← integral_congr_ae hterminal, hD.2, integral_congr_ae hA]

/-- The original drift and diffusion, rather than a supplied expectation
certificate, determine the stopped Dynkin identity of the actual SDE solution. -/
theorem IsWienerSDESolution.dynkin_stopped {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (X (min T (τ ω)) ω)) wienerMeasure ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (min T (τ ω)),
        scalarDiffusionGenerator b σ f' f'' (X s ω) ∂brownianTimeMeasure) wienerMeasure ∧
      (∫ ω, f (X (min T (τ ω)) ω) ∂wienerMeasure) = f x₀ +
        ∫ ω, (∫ s in Set.Ioc 0 (min T (τ ω)),
          scalarDiffusionGenerator b σ f' f'' (X s ω) ∂brownianTimeMeasure) ∂wienerMeasure := by
  obtain ⟨β, hβ, hpath⟩ := hX.exists_ito_representation hb
  have hXY := MathFin.FilteredIto.ae_eq_trim_of_pathwise T ContinuousMap.measurable_eval
    hX.predictable (wienerItoProcess_predictable T x₀ β H) hpath
  have hXYprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hXY
  have hβprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hβ
  have hHprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hX.diffusion
  have hAG : Function.uncurry (wienerItoDriftIntegrand T x₀ β H f' f'')
      =ᵐ[(brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure]
        Function.uncurry (fun s ω ↦ scalarDiffusionGenerator b σ f' f'' (X s ω)) := by
    filter_upwards [hXYprod, hβprod, hHprod] with z hxy hbz hHz
    dsimp [Function.uncurry] at hxy
    dsimp [Function.uncurry, wienerItoDriftIntegrand, scalarDiffusionGenerator]
    simp only [Prod.eta]
    rw [← hxy, hbz]
    exact congrArg (fun v : ℝ ↦
      f' (X z.1 z.2) * b (X z.1 z.2) + 1 / 2 * (f'' (X z.1 z.2) * v ^ 2)) hHz
  have hA := integral_random_prefix_congr hAG τ
  have hterminal : (fun ω ↦ f (X (min T (τ ω)) ω)) =ᵐ[wienerMeasure]
      fun ω ↦ f (wienerItoProcess T x₀ β H (min T (τ ω)) ω) := by
    filter_upwards [hpath] with ω hp
    exact congrArg f (hp (min T (τ ω)) (min_le_left _ _))
  have hD := wiener_ito_dynkin_stopped T x₀ β H τ hτ hf hf' hf'' hf1 hf2
  refine ⟨hD.1.congr hterminal.symm, hD.2.1.congr hA, ?_⟩
  rw [integral_congr_ae hterminal, hD.2.2, integral_congr_ae hA]

/-- A nonpositive original scalar generator bounds the stopped expected Lyapunov
function. Integrability follows from the constructed original stochastic calculus. -/
theorem IsWienerSDESolution.lyapunov_stopped_expectation_le
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0) :
    Integrable (fun ω ↦ V (X (min T (τ ω)) ω)) wienerMeasure ∧
      (∫ ω, V (X (min T (τ ω)) ω) ∂wienerMeasure) ≤ V x₀ := by
  have hD := hX.dynkin_stopped hb τ hτ hV hV' hV'' hV1 hV2
  refine ⟨hD.1, ?_⟩
  rw [hD.2.2]
  exact add_le_of_nonpos_right (integral_nonpos fun ω ↦ integral_nonpos fun s ↦ hG (X s ω))

/-- A nonpositive generator makes the actual Lyapunov process a native
supermartingale on the entire original finite horizon. -/
theorem IsWienerSDESolution.lyapunov_supermartingale
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0) :
    Supermartingale (fun (t : Set.Iic T) ω ↦ V (X t ω))
      (wienerHorizonFiltration T) wienerMeasure := by
  classical
  have hVC : Continuous V := Differentiable.continuous fun x ↦ (hV x).differentiableAt
  have hint (t : Set.Iic T) : Integrable (fun ω ↦ V (X t ω)) wienerMeasure :=
    (hX.dynkin_at t t.property hb hV hV' hV'' hV1 hV2).1
  have hSet (i j : Set.Iic T) (hij : i ≤ j) (F : Set C(ℝ≥0, ℝ))
      (hF : MeasurableSet[wienerHorizonFiltration T i] F) :
      (∫ ω in F, V (X j ω) ∂wienerMeasure) ≤ ∫ ω in F, V (X i ω) ∂wienerMeasure := by
    have hFm : MeasurableSet F := wienerFiltration.le i _ hF
    let τ : C(ℝ≥0, ℝ) → ℝ≥0 := fun ω ↦ if ω ∈ F then j else i
    have hτ : IsStoppingTime wienerFiltration (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
      have h := isStoppingTime_piecewise_const (𝒢 := wienerFiltration)
        (i := (i : ℝ≥0)) (j := (j : ℝ≥0)) hij hF.compl
      convert h using 1
      funext ω
      by_cases hω : ω ∈ F <;> simp [τ, Set.piecewise, hω] <;> rfl
    have hτT (ω) : τ ω ≤ T := by
      dsimp [τ]
      split
      · exact j.property
      · exact i.property
    have hsi (ω) : (i : ℝ≥0) ≤ τ ω := by
      dsimp [τ]
      split
      · exact hij
      · exact le_rfl
    have hD := hX.dynkin_stopped hb τ hτ hV hV' hV'' hV1 hV2
    have hDi := hX.dynkin_stopped hb (fun _ ↦ (i : ℝ≥0))
      (isStoppingTime_const wienerFiltration i) hV hV' hV'' hV1 hV2
    have hGint := (hX.dynkin_at T le_rfl hb hV hV' hV'' hV1 hV2).2.1
    have hA : (fun ω ↦ ∫ s in Set.Ioc 0 (min T (τ ω)),
        scalarDiffusionGenerator b σ V' V'' (X s ω) ∂brownianTimeMeasure)
        ≤ᵐ[wienerMeasure] fun ω ↦ ∫ s in Set.Ioc 0 (min T i),
          scalarDiffusionGenerator b σ V' V'' (X s ω) ∂brownianTimeMeasure := by
      filter_upwards [hGint.prod_left_ae] with ω hω
      have hnegInt : IntegrableOn (fun s ↦ -scalarDiffusionGenerator b σ V' V'' (X s ω))
          (Set.Ioc 0 T) brownianTimeMeasure := hω.neg
      have hmono := setIntegral_mono_set
        (hnegInt.mono_set (Set.Ioc_subset_Ioc_right (min_le_left T (τ ω))))
        (ae_of_all _ fun s ↦ neg_nonneg.mpr (hG (X s ω)))
        (ae_of_all _ fun s hs ↦ Set.Ioc_subset_Ioc_right
          (min_le_min_left T (hsi ω)) hs)
      simpa only [integral_neg, neg_le_neg_iff] using hmono
    have hexpect : (∫ ω, V (X (min T (τ ω)) ω) ∂wienerMeasure) ≤
        ∫ ω, V (X i ω) ∂wienerMeasure := by
      calc
        _ ≤ V x₀ + ∫ ω, (∫ s in Set.Ioc 0 (min T i),
            scalarDiffusionGenerator b σ V' V'' (X s ω) ∂brownianTimeMeasure)
              ∂wienerMeasure := by
          rw [hD.2.2]
          exact add_le_add_right (integral_mono_ae hD.2.1 hDi.2.1 hA) _
        _ = _ := by
          have hi : min T (i : ℝ≥0) = i := min_eq_right i.property
          simpa only [hi] using hDi.2.2.symm
    have heq : (fun ω ↦ V (X (min T (τ ω)) ω)) =
        F.piecewise (fun ω ↦ V (X j ω)) (fun ω ↦ V (X i ω)) := by
      funext ω
      rw [min_eq_right (hτT ω)]
      by_cases hω : ω ∈ F <;> simp [τ, Set.piecewise, hω]
    rw [heq, integral_piecewise hFm (hint j).integrableOn (hint i).integrableOn,
      ← integral_add_compl hFm (hint i)] at hexpect
    exact (add_le_add_iff_right _).mp hexpect
  have hneg : Submartingale (fun (t : Set.Iic T) ω ↦ -V (X t ω))
      (wienerHorizonFiltration T) wienerMeasure := by
    apply submartingale_of_setIntegral_le (ℱ := wienerHorizonFiltration T)
      (fun (t : Set.Iic T) ↦
        (hVC.comp_stronglyMeasurable (hX.predictable.stronglyAdapted t)).neg)
      (fun t ↦ (hint t).neg)
    intro i j hij F hF
    change (∫ ω in F, -V (X i ω) ∂wienerMeasure) ≤
      ∫ ω in F, -V (X j ω) ∂wienerMeasure
    simpa only [integral_neg, neg_le_neg_iff] using hSet i j hij F hF
  convert hneg.neg using 1
  ext t ω
  exact (neg_neg _).symm

/-- Any actual solution with Lipschitz drift has almost surely continuous paths
on its whole horizon, by its simultaneous representation as an original Ito process. -/
theorem IsWienerSDESolution.continuousOn {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b) :
    ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
  obtain ⟨β, _hβ, hpath⟩ := hX.exists_ito_representation hb
  filter_upwards [hpath, wienerItoProcess_continuousOn T x₀ β H] with ω hp hc
  exact hc.congr fun t ht ↦ hp t ht.2

/-- **Generator Lyapunov bound for the entire original diffusion path.**
This differs from [mathfin2026calculus] by deriving a maximal probability bound
from the original scalar generator and the constructed Wiener calculus. The
nonnegative Lyapunov function has bounded first two derivatives. The conclusion
concerns all times in the finite horizon, without a supplied supermartingale or
stopped-expectation certificate.
-/
@[main_result, cite mathfin2026calculus "ItoFormulaL2 and CommonStopping: Lyapunov application"
  (relation := adapted)]
theorem IsWienerSDESolution.lyapunov_maximal_le
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hV0 : ∀ x, 0 ≤ V x) (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0)
    {a : ℝ} (ha : 0 < a) :
    wienerMeasure.real {ω | ∃ t ≤ T, a ≤ V (X t ω)} ≤ V x₀ / a := by
  have hsuper := hX.lyapunov_supermartingale hb hV hV' hV'' hV1 hV2 hG
  have hcont : ∀ᵐ ω ∂wienerMeasure,
      Continuous (fun (t : Set.Iic T) ↦ V (X t ω)) := by
    filter_upwards [hX.continuousOn hb] with ω hω
    exact (Differentiable.continuous fun x ↦ (hV x).differentiableAt).comp
      (hω.comp_continuous continuous_subtype_val
      (fun t ↦ ⟨zero_le, t.property⟩))
  have hmax := hsuper.ville_continuous_le (fun t ω ↦ hV0 (X t ω)) hcont ha
  have hE : {ω | ∃ (t : Set.Iic T), a ≤ V (X t ω)} =
      {ω | ∃ t ≤ T, a ≤ V (X t ω)} := by
    ext ω
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht⟩, fun ⟨t, ht, hω⟩ ↦ ⟨⟨t, ht⟩, hω⟩⟩
  have hinit : (fun ω ↦ V (X (↑(⊥ : Set.Iic T)) ω)) =ᵐ[wienerMeasure]
      fun _ ↦ V x₀ := by
    filter_upwards [hX.initial] with ω hω
    exact congrArg V hω
  rw [hE, integral_congr_ae hinit, integral_const, probReal_univ, one_smul] at hmax
  exact hmax

/-- A positive lower level outside a state ball converts the generator estimate
into a bound for the actual continuous-path exit event. -/
theorem IsWienerSDESolution.lyapunov_exit_probability_le
    {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hV0 : ∀ x, 0 ≤ V x) (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0)
    {ε a : ℝ} (ha : 0 < a) (hlevel : ∀ x, ε ≤ |x| → a ≤ V x) :
    wienerMeasure.real {ω | ∃ t ≤ T, ε ≤ |X t ω|} ≤ V x₀ / a := by
  refine (measureReal_mono ?_).trans
    (hX.lyapunov_maximal_le hb hV hV' hV'' hV1 hV2 hV0 hG ha)
  rintro ω ⟨t, ht, hω⟩
  exact ⟨t, ht, hlevel (X t ω) hω⟩

/-- **Uniform finite-horizon stability in probability from the original generator.**
This differs from [mathfin2026calculus] by constructing the original Wiener
solutions and deriving the stability estimate from a nonnegative C2 Lyapunov
function with bounded derivatives, zero value at the origin and positive lower
levels outside every ball. A single initial-state radius works for every finite
horizon. This statement does not assemble a single infinite-horizon process.
-/
@[main_result, cite mathfin2026calculus "ItoFormulaL2 and SDEGlobal: stability application"
  (relation := adapted)]
theorem exists_wiener_lyapunov_stable
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hV0 : ∀ x, 0 ≤ V x) (hVz : V 0 = 0)
    (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0)
    (hlevel : ∀ ε > 0, ∃ a > 0, ∀ x, ε ≤ |x| → a ≤ V x)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| < δ → ∀ T : ℝ≥0,
      ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
        IsWienerSDESolution T b σ x₀ X H ∧
          wienerMeasure.real {ω | ∃ t ≤ T, ε ≤ |X t ω|} ≤ η := by
  obtain ⟨a, ha, hlevela⟩ := hlevel ε hε
  have hVC : Continuous V := Differentiable.continuous fun x ↦ (hV x).differentiableAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hVC.continuousAt (x := 0)) (η * a) (mul_pos hη ha)
  refine ⟨δ, hδ, fun x₀ hx₀ T ↦ ?_⟩
  obtain ⟨X, H, hX, _hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde T hb hσ x₀
  refine ⟨X, H, hX, (hX.lyapunov_exit_probability_le hb hV hV' hV'' hV1 hV2
    hV0 hG ha hlevela).trans ?_⟩
  have hvabs : |V x₀| < η * a := by
    simpa only [Real.dist_eq, hVz, sub_zero] using
      hball (by simpa only [Real.dist_eq, sub_zero] using hx₀)
  exact (div_le_iff₀ ha).mpr ((le_abs_self _).trans hvabs.le)

end OptimizationDynamics
