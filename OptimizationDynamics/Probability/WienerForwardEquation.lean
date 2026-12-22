/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.LipschitzSDE
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.LipschitzSDE
import OptimizationDynamics.Probability.WienerStopping

/-! # Original Wiener solution laws and their weak forward equation

The actual scalar Lipschitz solution is an Ito process with its original drift
and diffusion coefficients. Its original pushforward probability laws satisfy
the integral forward equation for C2 tests with bounded first two derivatives.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The scalar diffusion generator applied to the supplied derivative values. -/
noncomputable def scalarDiffusionGenerator (b σ f' f'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  f' x * b x + 1 / 2 * (f'' x * σ x ^ 2)

/-- Every original continuous integral starts at zero, for arbitrary integrands. -/
theorem wienerItoIntegralProcess_zero_time (T : ℝ≥0)
    (H : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerItoIntegralProcess T H 0 =ᵐ[wienerMeasure] 0 := by
  have h := wienerItoIntegralProcess_modification T H (t := 0) zero_le
  have h₀ : wienerItoIntegralAt T 0 H = 0 :=
    MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM_zero_time
      isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval H
  rw [h₀] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 wienerMeasure)

/-- The actual simultaneous equation gives the original initial value almost surely. -/
theorem IsWienerSDESolution.initial {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) : X 0 =ᵐ[wienerMeasure] fun _ ↦ x₀ := by
  filter_upwards [hX.integral_equation, wienerItoIntegralProcess_zero_time T H]
    with ω he h₀
  simpa [h₀] using he 0 zero_le

/-- A Lipschitz drift and the solution's original square-integrability construct its
actual drift integrand and its simultaneous representation by the original Ito process. -/
theorem IsWienerSDESolution.exists_ito_representation {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b) :
    ∃ β : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑β =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) T
        wienerFiltration] fun z ↦ b (X z.1 z.2)) ∧
      ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X t ω = wienerItoProcess T x₀ β H t ω := by
  let Z : PredictableL2 wienerMeasure wienerFiltration T :=
    hX.memLp.toLp (Function.uncurry X)
  let β : PredictableL2 wienerMeasure wienerFiltration T :=
    MathFin.SDEExistence.lipComp T ContinuousMap.measurable_eval b Lb hb Z
  have hZ : ⇑Z =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] Function.uncurry X := hX.memLp.coeFn_toLp
  have hβ : ⇑β =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun z ↦ b (X z.1 z.2) := by
    filter_upwards [MathFin.FilteredIto.lipComp_coeFn T ContinuousMap.measurable_eval hb Z,
      hZ] with z hbz hZ
    exact hbz.trans (congrArg b hZ)
  refine ⟨β, hβ, ?_⟩
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := β) (f := fun t ω ↦ b (X t ω)) hβ
  filter_upwards [hX.integral_equation, hd] with ω he hd t ht
  change X t ω = x₀ +
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval β t ω + wienerItoIntegralProcess T H t ω
  rw [hd t ht]
  exact he t ht

/-- The original one-time pushforward law of a Wiener-adapted real process. -/
noncomputable def wienerProcessLaw (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (t : ℝ≥0) : Measure ℝ :=
  Measure.map (X t) wienerMeasure

/-- Predictability gives the actual measurable pushforward probability at every time. -/
theorem wienerProcessLaw_isProbabilityMeasure (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hX : IsStronglyPredictable wienerFiltration X) (t : ℝ≥0) :
    IsProbabilityMeasure (wienerProcessLaw X t) :=
  (Measure.isProbabilityMeasure_map_iff
    ((hX.stronglyAdapted t).mono (wienerFiltration.le t)).measurable.aemeasurable).2
      inferInstance

/-- The initial marginal of an original strong solution is the actual Dirac probability. -/
theorem IsWienerSDESolution.law_zero {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) :
    wienerProcessLaw X 0 = Measure.dirac x₀ := by
  change Measure.map (X 0) wienerMeasure = _
  rw [Measure.map_congr hX.initial, Measure.map_const, measure_univ, one_smul]

/-- Pathwise uniqueness makes the original solution marginals independent of the
selected representative solution, throughout the common finite horizon. -/
theorem IsWienerSDESolution.law_eq {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H K : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) (hY : IsWienerSDESolution T b σ x₀ Y K)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∀ u ≤ T, wienerProcessLaw X u = wienerProcessLaw Y u := by
  have h := MathFin.FilteredIto.IsLipschitzSDESolution.indistinguishable
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) hb hσ hX hY
  intro u huT
  exact Measure.map_congr (h.mono fun ω hω ↦ hω u huT)

/-- The actual solution satisfies Dynkin's identity at every prefix time, with an
integrable original generator on the whole horizon. -/
theorem IsWienerSDESolution.dynkin_at {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) (u : ℝ≥0) (huT : u ≤ T)
    {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (X u ω)) wienerMeasure ∧
      Integrable (fun z ↦ scalarDiffusionGenerator b σ f' f'' (X z.1 z.2))
        ((brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure) ∧
      (∫ ω, f (X u ω) ∂wienerMeasure) = f x₀ +
        ∫ s in Set.Ioc 0 u, (∫ ω,
          scalarDiffusionGenerator b σ f' f'' (X s ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
  obtain ⟨β, hβ, hpath⟩ := hX.exists_ito_representation hb
  have hXY := MathFin.FilteredIto.ae_eq_trim_of_pathwise T ContinuousMap.measurable_eval
    hX.predictable (wienerItoProcess_predictable T x₀ β H) hpath
  have hXYprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hXY
  have hβprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hβ
  have hHprod := ae_of_ae_trim wienerFiltration.predictable_le_prod hX.diffusion
  have hA := predictableL2_drift_correction_integrable T (wienerItoProcess T x₀ β H)
    (wienerItoProcess_predictable T x₀ β H) β H
    (Differentiable.continuous fun x ↦ (hf' x).differentiableAt) hf'' hf1 hf2
  have hAG : Function.uncurry (wienerItoDriftIntegrand T x₀ β H f' f'')
      =ᵐ[(brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure]
        fun z ↦ scalarDiffusionGenerator b σ f' f'' (X z.1 z.2) := by
    filter_upwards [hXYprod, hβprod, hHprod] with z hxy hbz hHz
    dsimp [Function.uncurry] at hxy
    dsimp [Function.uncurry, wienerItoDriftIntegrand, scalarDiffusionGenerator]
    simp only [Prod.eta]
    rw [← hxy, hbz]
    exact congrArg (fun v : ℝ ↦
      f' (X z.1 z.2) * b (X z.1 z.2) + 1 / 2 * (f'' (X z.1 z.2) * v ^ 2)) hHz
  have hG := hA.congr hAG
  have hterminal : (fun ω ↦ f (X u ω)) =ᵐ[wienerMeasure]
      fun ω ↦ f (wienerItoProcess T x₀ β H u ω) :=
    hpath.mono fun ω hω ↦ congrArg f (hω u huT)
  have hF := ((wiener_ito_dynkin_at T u huT x₀ β H
    hf hf' hf'' hf1 hf2).1).congr hterminal.symm
  have hsub : (brownianTimeMeasure.restrict (Set.Ioc 0 u)).prod wienerMeasure ≤
      (brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right huT) le_rfl) le_rfl
  have hAu := hA.mono_measure hsub
  have hGu := hG.mono_measure hsub
  have hAGu := hAG.filter_mono (ae_mono hsub)
  refine ⟨hF, hG, ?_⟩
  calc
    _ = ∫ ω, f (wienerItoProcess T x₀ β H u ω) ∂wienerMeasure := integral_congr_ae hterminal
    _ = f x₀ + ∫ s in Set.Ioc 0 u, (∫ ω,
        wienerItoDriftIntegrand T x₀ β H f' f'' s ω ∂wienerMeasure) ∂brownianTimeMeasure :=
      (wiener_ito_dynkin_at T u huT x₀ β H hf hf' hf'' hf1 hf2).2
    _ = _ := by
      congr 1
      exact (integral_integral (f := wienerItoDriftIntegrand T x₀ β H f' f'') hAu).trans
        ((integral_congr_ae hAGu).trans (integral_integral
          (f := fun s ω ↦ scalarDiffusionGenerator b σ f' f'' (X s ω)) hGu).symm)

/-- Normalized scalar diffusion laws satisfying the integral weak forward equation.
Generator integrability holds for almost every time, its absolute mean is integrable
in time, and each tested marginal moment is integrable at every prefix time.
-/
structure IsScalarDiffusionForwardLaw (T : ℝ≥0) (b σ : ℝ → ℝ) (x₀ : ℝ)
    (μ : ℝ≥0 → Measure ℝ) : Prop where
  /-- Each original marginal has mass one on the whole finite horizon. -/
  probability : ∀ t ≤ T, IsProbabilityMeasure (μ t)
  /-- The original initial law is the deterministic initial value. -/
  initial : μ 0 = Measure.dirac x₀
  /-- The actual generator gives the weak equation and the required integrability. -/
  test_function : ∀ (f f' f'' : ℝ → ℝ),
    (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (f'' x) x) → Continuous f'' →
    ∀ {C₁ C₂ : ℝ}, (∀ x, |f' x| ≤ C₁) → (∀ x, |f'' x| ≤ C₂) →
      (∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc 0 T)),
        Integrable (scalarDiffusionGenerator b σ f' f'') (μ s)) ∧
      Integrable (fun s ↦ ∫ x, |scalarDiffusionGenerator b σ f' f'' x| ∂μ s)
        (brownianTimeMeasure.restrict (Set.Ioc 0 T)) ∧
      ∀ u ≤ T, Integrable f (μ u) ∧
        (∫ x, f x ∂μ u) = f x₀ + ∫ s in Set.Ioc 0 u,
          (∫ x, scalarDiffusionGenerator b σ f' f'' x ∂μ s) ∂brownianTimeMeasure

/-- The solution's original pushforward laws satisfy the normalized weak forward equation. -/
theorem IsWienerSDESolution.forward_law {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    IsScalarDiffusionForwardLaw T b σ x₀ (wienerProcessLaw X) := by
  refine ⟨fun t _ht ↦ wienerProcessLaw_isProbabilityMeasure X hX.predictable t,
    hX.law_zero, ?_⟩
  intro f f' f'' hf hf' hf'' C₁ C₂ hf1 hf2
  let : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 T)) :=
    inferInstanceAs (IsFiniteMeasure (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
  have hXm (s : ℝ≥0) : Measurable (X s) :=
    ((hX.predictable.stronglyAdapted s).mono (wienerFiltration.le s)).measurable
  have hfc : Continuous f := Differentiable.continuous fun x ↦ (hf x).differentiableAt
  have hfc' : Continuous f' := Differentiable.continuous fun x ↦ (hf' x).differentiableAt
  have hGc : Continuous (scalarDiffusionGenerator b σ f' f'') :=
    (hfc'.mul hb.continuous).add
      (continuous_const.mul (hf''.mul (hσ.continuous.pow 2)))
  have hG := (hX.dynkin_at T le_rfl hb hf hf' hf'' hf1 hf2).2.1
  have hGaem : ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc 0 T)),
      Integrable (scalarDiffusionGenerator b σ f' f'') (wienerProcessLaw X s) := by
    filter_upwards [hG.prod_right_ae] with s hs
    exact (integrable_map_measure hGc.aestronglyMeasurable (hXm s).aemeasurable).2 hs
  have hnorm : Integrable (fun s ↦
      ∫ x, |scalarDiffusionGenerator b σ f' f'' x| ∂wienerProcessLaw X s)
      (brownianTimeMeasure.restrict (Set.Ioc 0 T)) := by
    refine hG.integral_norm_prod_left.congr (ae_of_all _ fun s ↦ ?_)
    simpa only [Real.norm_eq_abs, wienerProcessLaw] using
      (integral_map (hXm s).aemeasurable hGc.norm.aestronglyMeasurable).symm
  refine ⟨hGaem, hnorm, ?_⟩
  intro u huT
  have hd := hX.dynkin_at u huT hb hf hf' hf'' hf1 hf2
  refine ⟨(integrable_map_measure hfc.aestronglyMeasurable (hXm u).aemeasurable).2 hd.1, ?_⟩
  calc
    _ = ∫ ω, f (X u ω) ∂wienerMeasure :=
      integral_map (hXm u).aemeasurable hfc.aestronglyMeasurable
    _ = f x₀ + ∫ s in Set.Ioc 0 u, (∫ ω,
        scalarDiffusionGenerator b σ f' f'' (X s ω) ∂wienerMeasure) ∂brownianTimeMeasure :=
      hd.2.2
    _ = _ := by
      congr 1
      exact integral_congr_ae (ae_of_all _ fun s ↦
        (integral_map (hXm s).aemeasurable hGc.aestronglyMeasurable).symm)

/-- **Constructed scalar Lipschitz diffusion laws with their weak forward equation.**
This differs from [mathfin2026calculus] by deriving normalized original pushforward
laws and the weak equation at every time in a fixed finite horizon from its constructed
strong solution, stopped integral and Ito proofs. Test and generator integrability are
derived from the original coefficients, without a supplied law, solution or moment bound.
-/
@[main_result, cite mathfin2026calculus "ItoFormulaL2, CommonStopping and SDEGlobal: forward laws"
  (relation := adapted)]
theorem exists_wiener_lipschitz_forward_law (T : ℝ≥0)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T b σ x₀ X H ∧
        (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
          IsScalarDiffusionForwardLaw T b σ x₀ (wienerProcessLaw X) := by
  obtain ⟨X, H, hX, hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde T hb hσ x₀
  exact ⟨X, H, hX, hcont, hX.forward_law hb hσ⟩

end OptimizationDynamics
