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

/-- Unconditional end-to-end instantiation of `dpz_mult_spde_existsUnique` (zero drift,
zero noise) on any separable real Hilbert space `H` and countable orthogonal Brownian family. -/
theorem dpz_zero_spde_existsUnique {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M a : ℝ} (S : OptimizationDynamics.C0Semigroup ℝ H) (hG : S.HasGrowthBound M a)
    (hW : IsCountableOrthoBrownian W ℱ μ) (e : HilbertBasis ℕ ℝ H) (T : ℝ≥0)
    {x₀ : Lp H 2 μ} (hx₀ : AEStronglyMeasurable[ℱ 0] (x₀ : Ω → H) μ) :
    ∃! X : C(Set.Icc (0 : ℝ) (T : ℝ), Lp H 2 μ),
      ∃ hX : IsAdaptedL2Cont ℱ T X,
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          X t = (S.op t.1).compLpL 2 μ x₀ +
            (∫ s in (0 : ℝ)..t.1,
              if _hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) then
                (S.op (t.1 - s)).compLpL 2 μ (0 : Lp H 2 μ)
              else 0) +
            stochConvMult (L_B := 0) S hG hW e (fun _ _ ↦ 0) (by simp) (by simp) (by simp) T
              (Real.toNNReal t.1) (Real.toNNReal_le_iff_le_coe.mpr t.2.2) (predVersion T hX) :=
  (dpz_mult_spde_existsUnique (L_F := 0) (L_B := 0) S hG hW e T (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (by simp) (by simp) (by simp) (fun _ ↦ by simpa using continuousOn_const)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ aestronglyMeasurable_zero.congr
      (Lp.coeFn_zero H 2 μ).symm) hx₀).1

end OptimizationDynamicsTest.OptimalControl.DaPratoZabczykComplete
