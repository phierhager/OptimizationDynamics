/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete

/-! # Tests for Hilbert–Schmidt Multiplicative Stochastic Convolution

Instantiates `hsItoIntegral_finite_isometry`, `hsItoIntegral_isometry`, and `hsItoTerm_norm_sq`
on any countable orthogonal Brownian family `IsCountableOrthoBrownian W ℱ μ` and any separable
real Hilbert space `H` with Hilbert basis `e : HilbertBasis ℕ ℝ H`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open OptimizationDynamics
open OptimizationDynamics.Dynamics.StochasticConvolution
open OptimizationDynamics.OptimalControl.Stochastic.DaPratoZabczykComplete
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.DaPratoZabczykComplete

/-- Exact 2-mode orthogonal Itô isometry across distinct noise coordinates `(0, 0)` and `(1, 0)`. -/
theorem two_noise_mode_isometry {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H)
    (T t : ℝ≥0) (Φ : ℕ → ℕ → PredictableL2 μ ℱ T) :
    ‖hsItoTerm hW e T t Φ (0, 0) + hsItoTerm hW e T t Φ (1, 0)‖ ^ 2 =
      ‖itoProcessCLM (hW.brownian 0) T t (hW.measurable 0) (Φ 0 0)‖ ^ 2 +
      ‖itoProcessCLM (hW.brownian 1) T t (hW.measurable 1) (Φ 1 0)‖ ^ 2 := by
  have h := hsItoIntegral_finite_isometry hW e T t Φ {(0, 0), (1, 0)}
  simpa [Finset.sum_pair (by decide : ((0 : ℕ), (0 : ℕ)) ≠ (1, 0))] using h

/-- Exact zero-integrand Hilbert–Schmidt Itô integral norm is zero. -/
theorem zero_hs_ito_norm_sq {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H) (T t : ℝ≥0) :
    ‖hsItoIntegral hW e T t (fun _ _ ↦ 0)‖ ^ 2 = 0 := by
  have h := (hsItoIntegral_isometry hW e T t (fun _ _ ↦ 0) (by simp)).2
  simpa using h

end OptimizationDynamicsTest.OptimalControl.DaPratoZabczykComplete
