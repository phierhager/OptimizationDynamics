/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ItoFormula
import OptimizationDynamics.Meta.Provenance

/-! # Expectations for the constructed Wiener calculus

The original stochastic integral is centered. Taking expectations in the proved
Ito formula gives the expected change of an actual predictable L2 Ito process.
Integrability of the drift correction is derived from that identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The original predictable square-integrable Wiener integral has mean zero. -/
theorem wienerItoIntegral_integral_eq_zero (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ ω, wienerItoIntegral T φ ω ∂wienerMeasure = 0 :=
  MathFin.FilteredIto.CommonProcessGeneral.integral_itoIntegralCLMT
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval φ

/-- The actual drift coefficient in the nonlinear Ito formula. -/
noncomputable def wienerItoDriftIntegrand (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (f' f'' : ℝ → ℝ) (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  f' (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
    1 / 2 * (f'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2)

/-- A bounded first derivative makes the actual terminal change integrable. -/
theorem wienerItoProcess_integrable_terminal_change (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {C₁ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) :
    Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ T ω) - f x₀) wienerMeasure :=
  MathFin.FilteredIto.integrable_comp_terminal
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) x₀ β γ hf hf1

/-- Integrability of the original nonlinear drift correction follows from the actual
chain rule and the square-integrable stochastic integral. -/
theorem wienerItoDriftIntegrand_integrable (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T,
      wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) wienerMeasure := by
  obtain ⟨Γ, _hΓ, h⟩ := wiener_ito_formula T x₀ β γ hf hf' hf'' hf1 hf2
  have hL := wienerItoProcess_integrable_terminal_change T x₀ β γ hf hf1
  have hI : Integrable (fun ω ↦ wienerItoIntegral T Γ ω) wienerMeasure :=
    (Lp.memLp _).integrable one_le_two
  have hA := (hL.congr h).sub hI
  convert hA using 1
  ext ω
  dsimp [wienerItoDriftIntegrand]
  ring

/-- The centered expected change equals the expectation of the actual drift correction. -/
theorem wiener_ito_expected_change (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    (∫ ω, f (wienerItoProcess T x₀ β γ T ω) - f x₀ ∂wienerMeasure) =
      ∫ ω, (∫ s in Set.Ioc 0 T,
        wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) ∂wienerMeasure := by
  obtain ⟨Γ, _hΓ, h⟩ := wiener_ito_formula T x₀ β γ hf hf' hf'' hf1 hf2
  have hI : Integrable (fun ω ↦ wienerItoIntegral T Γ ω) wienerMeasure :=
    (Lp.memLp _).integrable one_le_two
  have hA := wienerItoDriftIntegrand_integrable T x₀ β γ hf hf' hf'' hf1 hf2
  calc
    _ = ∫ ω, wienerItoIntegral T Γ ω +
        (∫ s in Set.Ioc 0 T,
          wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) ∂wienerMeasure :=
      integral_congr_ae h
    _ = _ := by rw [integral_add hI hA, wienerItoIntegral_integral_eq_zero, zero_add]

/-- **Dynkin's expectation identity for the constructed predictable L2 Wiener process.**
This differs from [mathfin2026calculus] by combining its actual chain rule and
centered integral with derived terminal and drift integrability on the original
constructed Wiener probability. The inputs are the original integrands and
bounded first and second derivatives, without an expectation or drift certificate.
-/
@[main_result, cite mathfin2026calculus "ItoFormulaL2 and CommonProcessGeneral: expectations"
  (relation := adapted)]
theorem wiener_ito_dynkin (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ T ω)) wienerMeasure ∧
      (∫ ω, f (wienerItoProcess T x₀ β γ T ω) ∂wienerMeasure) = f x₀ +
        ∫ ω, (∫ s in Set.Ioc 0 T,
          wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂brownianTimeMeasure) ∂wienerMeasure := by
  have hL := wienerItoProcess_integrable_terminal_change T x₀ β γ hf hf1
  have hF : Integrable (fun ω ↦ f (wienerItoProcess T x₀ β γ T ω)) wienerMeasure := by
    have hsum : Integrable (fun ω ↦
        (f (wienerItoProcess T x₀ β γ T ω) - f x₀) + f x₀) wienerMeasure :=
      hL.add (integrable_const (f x₀))
    simpa only [sub_add_cancel] using hsum
  refine ⟨hF, ?_⟩
  have h := wiener_ito_expected_change T x₀ β γ hf hf' hf'' hf1 hf2
  rw [integral_sub hF (integrable_const (f x₀))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

/-- Bounded continuous functions of a predictable process multiply L2 drift and squared
diffusion into an integrable function of original time and probability. -/
theorem predictableL2_drift_correction_integrable (T : ℝ≥0)
    (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (hX : IsStronglyPredictable wienerFiltration X)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {C₁ C₂ : ℝ} (hgC : ∀ x, |g x| ≤ C₁) (hhC : ∀ x, |h x| ≤ C₂) :
    Integrable (fun z ↦ g (X z.1 z.2) * β z + 1 / 2 * (h (X z.1 z.2) * γ z ^ 2))
      ((brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure) := by
  have hXm : StronglyMeasurable (Function.uncurry X) :=
    hX.mono wienerFiltration.predictable_le_prod
  have hβ := (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp
    T wienerFiltration β).integrable one_le_two
  have hγ := (MathFin.FilteredIto.CommonPredictable.memLp_prod_of_lp
    T wienerFiltration γ).integrable_sq
  have h₁ := hβ.bdd_mul (hg.comp_stronglyMeasurable hXm).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      simpa only [Real.norm_eq_abs, Function.uncurry] using hgC (X z.1 z.2))
  have h₂ := hγ.bdd_mul (hh.comp_stronglyMeasurable hXm).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      simpa only [Real.norm_eq_abs, Function.uncurry] using hhC (X z.1 z.2))
  exact h₁.add (h₂.const_mul (1 / 2))

/-- The classical time-integral form follows by a proved Fubini interchange. -/
theorem wiener_ito_dynkin_time_integral (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    (∫ ω, f (wienerItoProcess T x₀ β γ T ω) ∂wienerMeasure) = f x₀ +
      ∫ s in Set.Ioc 0 T, (∫ ω,
        wienerItoDriftIntegrand T x₀ β γ f' f'' s ω ∂wienerMeasure) ∂brownianTimeMeasure := by
  have hA := predictableL2_drift_correction_integrable T (wienerItoProcess T x₀ β γ)
    (wienerItoProcess_predictable T x₀ β γ) β γ
    (Differentiable.continuous fun x ↦ (hf' x).differentiableAt) hf'' hf1 hf2
  rw [(wiener_ito_dynkin T x₀ β γ hf hf' hf'' hf1 hf2).2]
  congr 1
  exact (integral_integral_swap hA).symm

end OptimizationDynamics
