/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.ItoFormulaL2
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.ItoIntegral
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Ito's formula on the constructed original Wiener probability

The actual predictable L2 drift and diffusion integrands determine a continuous
Ito process. The nonlinear chain rule constructs its new stochastic integrand;
no approximation, solution or integral certificate is supplied.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- Original Lebesgue time measure on the nonnegative real half-line. -/
noncomputable abbrev brownianTimeMeasure := MathFin.ItoIntegralL2.timeMeasure

/-- The actual Ito process formed from the original predictable L2 integrands. -/
noncomputable def wienerItoProcess (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
  MathFin.FilteredIto.l2ItoProcess T ContinuousMap.measurable_eval x₀ β γ

/-- The actual process is predictable in the original coordinate filtration. -/
theorem wienerItoProcess_predictable (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    IsStronglyPredictable wienerFiltration (wienerItoProcess T x₀ β γ) :=
  MathFin.FilteredIto.l2ItoProcess_isStronglyPredictable
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) x₀ β γ

/-- Almost every original Ito path is continuous on the whole finite horizon. -/
theorem wienerItoProcess_continuousOn (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ wienerItoProcess T x₀ β γ t ω) (Set.Icc 0 T) :=
  MathFin.FilteredIto.ae_continuousOn_l2ItoProcess
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) x₀ β γ

/-- **Ito's chain rule for actual predictable L2 Wiener integrands.**
Continuous second derivatives and bounds on the first two derivatives give the chain rule
for the constructed original process. This differs from [mathfin2026calculus] by exposing
its proved approximation argument on the actual continuous-path Wiener probability, with
the original unique terminal operator and a constructed nonlinear stochastic integrand.
-/
@[main_result, cite mathfin2026calculus "Filtered.ItoFormulaL2: ito_formula_L2"
  (relation := adapted)]
theorem wiener_ito_formula (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂) :
    ∃ Γ : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) T
        wienerFiltration] fun z ↦ f' (wienerItoProcess T x₀ β γ z.1 z.2) * γ z) ∧
      (fun ω ↦ f (wienerItoProcess T x₀ β γ T ω) - f x₀) =ᵐ[wienerMeasure] fun ω ↦
        wienerItoIntegral T Γ ω + ∫ s in Set.Ioc 0 T,
          (f' (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
            1 / 2 * (f'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2)) ∂brownianTimeMeasure :=
  MathFin.FilteredIto.ito_formula_L2 isBrownianReal_wienerMeasure.toIsPreBrownianReal T
    ContinuousMap.measurable_eval (fun ω ↦ ω.continuous) x₀ β γ hf hf' hf'' hf1 hf2

end OptimizationDynamics
