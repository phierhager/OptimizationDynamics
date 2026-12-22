/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ItoFormula
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.SDEGlobal
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.WienerItoProcess
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Constructed scalar Lipschitz stochastic differential equations

The original globally Lipschitz coefficients and deterministic initial value
construct a predictable continuous strong solution on every finite horizon.
Uniqueness is indistinguishability of actual paths on that horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- A predictable square-integrable solution driven by the original Wiener coordinates.
The diffusion class represents `σ(X)` and the original drift-plus-Ito equation holds
simultaneously at every time within the horizon on a single full-measure set.
-/
abbrev IsWienerSDESolution (T : ℝ≥0) (b σ : ℝ → ℝ) (x₀ : ℝ)
    (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T) :=
  MathFin.FilteredIto.IsLipschitzSDESolution T ContinuousMap.measurable_eval b σ x₀ X H

/-- The defining equation uses the original time integral and the actual continuous Wiener
integral. -/
theorem IsWienerSDESolution.integral_equation {T : ℝ≥0} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      X t ω = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂brownianTimeMeasure)
        + wienerItoIntegralProcess T H t ω :=
  hX.equation

/-- **Constructed pathwise-unique scalar Lipschitz SDEs on every finite Wiener horizon.**
Original coefficient Lipschitz bounds construct the actual strong solution and its
diffusion integrand. This differs from [mathfin2026calculus] by specializing its proved
arbitrary-horizon Picard construction to the original continuous-path Wiener probability
and the original constructed integral, without a supplied noise law or solution.
-/
@[main_result, cite mathfin2026calculus "Filtered.SDEGlobal: exists_continuous_lipschitz_sde"
  (relation := adapted)]
theorem exists_unique_wiener_lipschitz_sde (T : ℝ≥0)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T b σ x₀ X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
        ∀ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (K : PredictableL2 wienerMeasure wienerFiltration T),
          IsWienerSDESolution T b σ x₀ Y K →
            ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y t ω = X t ω :=
  MathFin.FilteredIto.exists_continuous_lipschitz_sde
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) hb hσ x₀

end OptimizationDynamics
