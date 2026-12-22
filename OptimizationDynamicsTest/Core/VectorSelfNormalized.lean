/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Martingale.SelfNormalizedSubGaussian
import OptimizationDynamics.Foundations.Probability.Martingale.MatrixHilbertSelfNormalized

/-! # Regressions for Laplace mixture, vector, matrix, and Hilbert Abbasi-Yadkori bounds -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix OptimizationDynamics
open scoped NNReal ENNReal BigOperators Matrix RealInnerProductSpace

namespace OptimizationDynamicsTest.VectorSelfNormalized

-- Exact 1D Gaussian Laplace mixture evaluation at s = 0 gives √(λ₀ / (w + λ₀)).
example {w lam0 : ℝ} (hw : 0 ≤ w) (hlam0 : 0 < lam0) :
    ∫⁻ θ : ℝ, ENNReal.ofReal (Real.exp (θ * 0 - θ ^ 2 * w / 2))
        ∂(gaussianReal 0 ⟨lam0⁻¹, inv_nonneg.mpr hlam0.le⟩) =
      ENNReal.ofReal (Real.sqrt (lam0 / (w + lam0))) := by
  simpa using lintegral_gaussian_laplace_mixture_1d 0 hw hlam0

-- Determinant–trace inequality on the 2×2 identity matrix is sharp.
example : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≤
    (((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace / (2 : ℝ)) ^ 2 :=
  posDef_det_le_trace_div_pow (by norm_num) Matrix.PosDef.one

-- Zero-noise vector Abbasi-Yadkori sanity check in arbitrary dimension d.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (d : ℕ) (X : ℕ → Ω → Fin d → ℝ)
    (hX : ∀ k, Measurable[ℱ k] (X k)) {R lam0 δ : ℝ} (hR : 0 < R) (hlam0 : 0 < lam0)
    (hδ : 0 < δ) :
    let S := fun n ω ↦ ∑ k ∈ range n, (0 : ℝ) • X k ω
    let V := ridgeGram lam0 X
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ≤ δ :=
  abbasi_yadkori_vector_self_normalized hX (fun _ ↦ measurable_const) hR
    (fun k η _ ↦ ⟨by simp, by
      have hc := condExp_const (μ := μ) (ℱ.le k) (1 : ℝ)
      filter_upwards with ω
      simp only [mul_zero, Real.exp_zero, hc]
      exact Real.one_le_exp (by positivity)⟩)
    hlam0 hδ

-- Matrix Frobenius Abbasi-Yadkori bound applies for any (d, m) without a log m loss.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (d m : ℕ) (X : ℕ → Ω → Fin d → ℝ) (Y : ℕ → Ω → Fin m → ℝ)
    (hX : ∀ k, Measurable[ℱ k] (X k)) (hY : ∀ k, Measurable[ℱ (k + 1)] (Y k))
    {R lam0 δ : ℝ} (hR : 0 < R) (hlam0 : 0 < lam0) (hδ : 0 < δ)
    (hsubG : ∀ k (u : Ω → Fin m → ℝ), Measurable[ℱ k] u →
      Integrable (fun ω ↦ Real.exp (u ω ⬝ᵥ Y k ω)) μ ∧
      μ[fun ω ↦ Real.exp (u ω ⬝ᵥ Y k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp (R ^ 2 * (u ω ⬝ᵥ u ω) / 2)) :
    let S : Fin m → ℕ → Ω → Fin d → ℝ := fun j n ω ↦ ∑ k ∈ range n, Y k ω j • X k ω
    let V := ridgeGram lam0 X
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log ((Real.sqrt ((V N ω).det / lam0 ^ d)) ^ m / δ) ≤
        ∑ j : Fin m, S j N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S j N ω)} ≤ δ :=
  abbasi_yadkori_matrix_frobenius_bound hX hY hR hsubG hlam0 hδ

-- Hilbert-space subspace Abbasi-Yadkori bound instantiates for any real inner product space H.
example {Ω H : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (ℱ : Filtration ℕ mΩ) (d : ℕ) (e : Fin d → H) (X : ℕ → Ω → H)
    (hX : ∀ k, Measurable[ℱ k] (X k)) {R lam0 δ : ℝ} (hR : 0 < R) (hlam0 : 0 < lam0)
    (hδ : 0 < δ) :
    let x : ℕ → Ω → Fin d → ℝ := fun k ω i ↦ ⟪e i, X k ω⟫
    let S := fun n ω ↦ ∑ k ∈ range n, (0 : ℝ) • x k ω
    let V := ridgeGram lam0 x
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ≤ δ :=
  abbasi_yadkori_hilbert_subspace_bound e hX (fun _ ↦ measurable_const) hR
    (fun k η _ ↦ ⟨by simp, by
      have hc := condExp_const (μ := μ) (ℱ.le k) (1 : ℝ)
      filter_upwards with ω
      simp only [mul_zero, Real.exp_zero, hc]
      exact Real.one_le_exp (by positivity)⟩)
    hlam0 hδ

end OptimizationDynamicsTest.VectorSelfNormalized
