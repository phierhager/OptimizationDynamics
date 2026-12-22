/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Distributions.Gaussian.Real
import OptimizationDynamics.Foundations.Probability.Martingale.ENNRealVille
import OptimizationDynamics.Meta.Provenance

/-! # Unbounded conditional sub-Gaussian self-normalized concentration (method of mixtures)

On an arbitrary filtered probability space, we prove the exact 1D de la Peña–Klass–Lai
[delapena2004] / Abbasi-Yadkori self-normalized martingale concentration inequality using the
**continuous Gaussian (Laplace) method of mixtures** and
`MeasureTheory.ennreal_supermartingale_ville_real`.

Given conditionally centered, **unbounded** conditionally sub-Gaussian martingale differences
`d_n` with predictable variance proxies `W_n ≥ 0` (`ℱ_n`-measurable) such that for all `θ ∈ ℝ`,
`exp(θ d_n) ∈ L¹(μ)` and `μ[exp(θ d_n) | ℱ_n] ≤ exp(θ² W_n / 2)` a.s., the mixture process

`M_n = ∫_ℝ exp(θ S_n - θ² V_n / 2) d(N(0, λ₀⁻¹))(θ)`
`    = √(λ₀ / (V_n + λ₀)) · exp(S_n² / (2 (V_n + λ₀)))`

is a nonnegative `ℝ≥0∞` supermartingale with `M_0 = 1` (by Tonelli's theorem, with no global
integrability assumption on `exp(θ S_n)`). Ville's inequality gives, for every `λ₀ > 0` and
`0 < δ ≤ 1`,

`P(∃ N, |S_N| ≥ √(2 (V_N + λ₀) log(√((V_N + λ₀) / λ₀) / δ))) ≤ δ`,

simultaneously for all horizons `N` with zero peeling loss.

## References

* de la Peña, Klass & Lai, *Self-normalized processes: exponential inequalities, moment bounds
  and iterated logarithm laws*, Ann. Probab. 32(3), 2004.
* Abbasi-Yadkori, Pál & Szepesvári, *Improved Algorithms for Linear Stochastic Bandits*,
  NeurIPS 2011.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace OptimizationDynamics

/-- Exact 1D Gaussian Laplace mixture identity: for `s ∈ ℝ`, `w ≥ 0`, and `λ₀ > 0`,
`∫_θ exp(θ s - θ² w / 2) d(gaussianReal 0 λ₀⁻¹)(θ) = √(λ₀ / (w + λ₀)) · exp(s² / (2 (w + λ₀)))`. -/
theorem lintegral_gaussian_laplace_mixture_1d (s : ℝ) {w lam0 : ℝ}
    (hw : 0 ≤ w) (hlam0 : 0 < lam0) :
    ∫⁻ θ : ℝ, ENNReal.ofReal (Real.exp (θ * s - θ ^ 2 * w / 2))
        ∂(gaussianReal 0 ⟨lam0⁻¹, inv_nonneg.mpr hlam0.le⟩) =
      ENNReal.ofReal (Real.sqrt (lam0 / (w + lam0)) * Real.exp (s ^ 2 / (2 * (w + lam0)))) := by
  let v0 : ℝ≥0 := ⟨lam0⁻¹, inv_nonneg.mpr hlam0.le⟩
  have hvar_ne : v0 ≠ 0 := by
    intro h
    have : lam0⁻¹ = 0 := congrArg NNReal.toReal h
    exact (inv_pos.mpr hlam0).ne' this
  change ∫⁻ θ : ℝ, ENNReal.ofReal (Real.exp (θ * s - θ ^ 2 * w / 2)) ∂(gaussianReal 0 v0) = _
  rw [gaussianReal_of_var_ne_zero 0 hvar_ne]
  rw [lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF 0 v0) (by fun_prop)]
  have hcomb : ∀ θ : ℝ,
      gaussianPDF 0 v0 θ *
          ENNReal.ofReal (Real.exp (θ * s - θ ^ 2 * w / 2)) =
        ENNReal.ofReal (Real.sqrt (lam0 / (2 * Real.pi)) *
          Real.exp (s ^ 2 / (2 * (w + lam0))) *
          Real.exp (-((w + lam0) / 2) * (θ - s / (w + lam0)) ^ 2)) := by
    intro θ
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [gaussianPDFReal]
    have hcoeff : (Real.sqrt (2 * Real.pi * (v0 : ℝ)))⁻¹ = Real.sqrt (lam0 / (2 * Real.pi)) := by
      rw [← Real.sqrt_inv]
      congr 1
      change (2 * Real.pi * lam0⁻¹)⁻¹ = lam0 / (2 * Real.pi)
      field_simp [hlam0.ne', Real.pi_ne_zero]
    simp only [sub_zero]
    rw [hcoeff, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    have hsum_pos : 0 < w + lam0 := by linarith
    change -(θ ^ 2) / (2 * lam0⁻¹) + (θ * s - θ ^ 2 * w / 2) =
      s ^ 2 / (2 * (w + lam0)) + -((w + lam0) / 2) * (θ - s / (w + lam0)) ^ 2
    field_simp [hsum_pos.ne', hlam0.ne']
    ring
  have hconst_pos : 0 ≤ Real.sqrt (lam0 / (2 * Real.pi)) *
      Real.exp (s ^ 2 / (2 * (w + lam0))) := by positivity
  have hcomb' : (gaussianPDF 0 v0 * fun θ : ℝ ↦
        ENNReal.ofReal (Real.exp (θ * s - θ ^ 2 * w / 2))) =
      fun θ : ℝ ↦ ENNReal.ofReal (Real.sqrt (lam0 / (2 * Real.pi)) *
        Real.exp (s ^ 2 / (2 * (w + lam0)))) *
        ENNReal.ofReal (Real.exp (-((w + lam0) / 2) * (θ - s / (w + lam0)) ^ 2)) := by
    ext θ; rw [Pi.mul_apply, hcomb θ, ENNReal.ofReal_mul hconst_pos]
  rw [hcomb', lintegral_const_mul _ (by fun_prop)]
  have hgauss_int :
      ∫⁻ θ : ℝ, ENNReal.ofReal (Real.exp (-((w + lam0) / 2) * (θ - s / (w + lam0)) ^ 2)) ∂volume =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi / (w + lam0))) := by
    have hshift := lintegral_sub_right_eq_self (μ := volume)
      (f := fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-((w + lam0) / 2) * u ^ 2)))
      (s / (w + lam0))
    rw [hshift]
    have hb_pos : 0 < (w + lam0) / 2 := by linarith
    have hint := integrable_exp_neg_mul_sq hb_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    rw [integral_gaussian ((w + lam0) / 2)]
    congr 1
    field_simp [show w + lam0 ≠ 0 by linarith]
  rw [hgauss_int, ← ENNReal.ofReal_mul hconst_pos]
  congr 1
  have hsqrt : Real.sqrt (lam0 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / (w + lam0)) =
      Real.sqrt (lam0 / (w + lam0)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero, show w + lam0 ≠ 0 by linarith]
  calc Real.sqrt (lam0 / (2 * Real.pi)) * Real.exp (s ^ 2 / (2 * (w + lam0))) *
        Real.sqrt (2 * Real.pi / (w + lam0))
      = (Real.sqrt (lam0 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / (w + lam0))) *
          Real.exp (s ^ 2 / (2 * (w + lam0))) := by ring
    _ = Real.sqrt (lam0 / (w + lam0)) * Real.exp (s ^ 2 / (2 * (w + lam0))) := by rw [hsqrt]

/-- **Exact 1D Laplace mixture supermartingale for unbounded conditionally sub-Gaussian
martingale differences.** No boundedness of `d_n` or `W_n` and no global MGF integrability of
`∑ d_k` is assumed. -/
@[main_result, folklore]
theorem self_normalized_subgaussian_laplace_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d W : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hW_m : ∀ n, Measurable[ℱ n] (W n))
    (hW_nn : ∀ n ω, 0 ≤ W n ω)
    (hsubG : ∀ n θ,
      Integrable (fun ω ↦ Real.exp (θ * d n ω)) μ ∧
      μ[fun ω ↦ Real.exp (θ * d n ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Real.exp (θ ^ 2 * W n ω / 2))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ} (hδ : 0 < δ) :
    let S := fun n ω ↦ ∑ k ∈ range n, d k ω
    let V := fun n ω ↦ ∑ k ∈ range n, W k ω
    μ.real {ω | ∃ N,
      Real.sqrt (lam0 / (V N ω + lam0)) * Real.exp (S N ω ^ 2 / (2 * (V N ω + lam0))) ≥ δ⁻¹} ≤
      δ := by
  intro S V
  let v0 : ℝ≥0 := ⟨lam0⁻¹, inv_nonneg.mpr hlam0.le⟩
  let γ : Measure ℝ := gaussianReal 0 v0
  have hγ_sfin : SFinite γ := by
    have : IsProbabilityMeasure γ := by dsimp [γ]; infer_instance
    infer_instance
  let Z : ℝ → ℕ → Ω → ℝ≥0∞ := fun θ n ω ↦
    ENNReal.ofReal (Real.exp (θ * S n ω - θ ^ 2 * V n ω / 2))
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ θ : ℝ, Z θ n ω ∂γ
  have hS_m (n : ℕ) : Measurable[ℱ n] (S n) :=
    Finset.measurable_sum (range n) fun k hk ↦
      (hd k).measurable.mono (ℱ.mono (mem_range.mp hk)) le_rfl
  have hV_m (n : ℕ) : Measurable[ℱ n] (V n) :=
    Finset.measurable_sum (range n) fun k hk ↦
      (hW_m k).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl
  have hZ_joint_m (n : ℕ) :
      Measurable[Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := ℱ n)]
        (fun p : ℝ × Ω ↦ Z p.1 n p.2) := by
    let _ : MeasurableSpace Ω := ℱ n
    have h1 : Measurable (fun p : ℝ × Ω ↦ p.1 * S n p.2) :=
      measurable_fst.mul ((hS_m n).comp measurable_snd)
    have h2 : Measurable (fun p : ℝ × Ω ↦ p.1 ^ 2 * V n p.2 / 2) :=
      ((measurable_fst.pow_const 2).mul ((hV_m n).comp measurable_snd)).div_const 2
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (h1.sub h2))
  have hZ_joint_mΩ (n : ℕ) : Measurable (fun p : ℝ × Ω ↦ Z p.1 n p.2) := by
    have h1 : Measurable (fun p : ℝ × Ω ↦ p.1 * S n p.2) :=
      measurable_fst.mul (((hS_m n).mono (ℱ.le n) le_rfl).comp measurable_snd)
    have h2 : Measurable (fun p : ℝ × Ω ↦ p.1 ^ 2 * V n p.2 / 2) :=
      ((measurable_fst.pow_const 2).mul
        (((hV_m n).mono (ℱ.le n) le_rfl).comp measurable_snd)).div_const 2
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (h1.sub h2))
  have hM_m (n : ℕ) : Measurable[ℱ n] (M n) := by
    let _ : MeasurableSpace Ω := ℱ n
    have : SFinite γ := hγ_sfin
    exact (hZ_joint_m n).lintegral_prod_left'
  have hZ_super (θ : ℝ) (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, Z θ (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z θ n ω ∂μ := by
    obtain ⟨hint, hce⟩ := hsubG n θ
    refine lintegral_set_exp_step_le (w := fun k ω ↦ θ ^ 2 * W k ω / 2)
      (by
        let _ : MeasurableSpace Ω := ℱ n
        exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (hS_m n)).sub ((measurable_const.mul (hV_m n)).div_const 2))))
      (fun ω ↦ by
        dsimp only [Z, S, V]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            sum_range_succ, sum_range_succ]
        congr 2; ring)
      (((measurable_const.mul (hW_m n)).div_const 2))
      hint hce hA
  have hM_super (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ := by
    have : SFinite γ := hγ_sfin
    have hswap1 : ∫⁻ ω in A, M (n + 1) ω ∂μ = ∫⁻ θ : ℝ, ∫⁻ ω in A, Z θ (n + 1) ω ∂μ ∂γ :=
      lintegral_lintegral_swap ((hZ_joint_mΩ (n + 1)).comp measurable_swap).aemeasurable
    have hswap2 : ∫⁻ ω in A, M n ω ∂μ = ∫⁻ θ : ℝ, ∫⁻ ω in A, Z θ n ω ∂μ ∂γ :=
      lintegral_lintegral_swap ((hZ_joint_mΩ n).comp measurable_swap).aemeasurable
    rw [hswap1, hswap2]
    exact lintegral_mono fun θ ↦ hZ_super θ n A hA
  have hM_eq (n : ℕ) (ω : Ω) :
      M n ω = ENNReal.ofReal
        (Real.sqrt (lam0 / (V n ω + lam0)) * Real.exp (S n ω ^ 2 / (2 * (V n ω + lam0)))) :=
    lintegral_gaussian_laplace_mixture_1d (S n ω)
      (Finset.sum_nonneg fun k _ ↦ hW_nn k ω) hlam0
  have hinit : ∫⁻ ω, M 0 ω ∂μ ≤ 1 := by
    have h0 : ∀ ω, M 0 ω = 1 := fun ω ↦ by
      rw [hM_eq 0 ω]
      simp [S, V, div_self hlam0.ne']
    simp [h0]
  have hville := ennreal_supermartingale_ville_real hM_m hM_super hinit (inv_pos.mpr hδ)
  rw [inv_inv] at hville
  have hsub : {ω | ∃ N,
      Real.sqrt (lam0 / (V N ω + lam0)) * Real.exp (S N ω ^ 2 / (2 * (V N ω + lam0))) ≥ δ⁻¹} ⊆
      {ω | ∃ N, ENNReal.ofReal δ⁻¹ ≤ M N ω} := by
    intro ω ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [hM_eq N ω]
    exact ENNReal.ofReal_le_ofReal hN
  exact (measureReal_mono hsub).trans hville

/-- **Exact 1D self-normalized confidence inequality for unbounded conditionally sub-Gaussian
martingale differences (time-uniform, zero peeling).**
For every `λ₀ > 0` and `0 < δ ≤ 1`,
`P(∃ N, |S_N| ≥ √(2 (V_N + λ₀) log(√((V_N + λ₀) / λ₀) / δ))) ≤ δ`. -/
@[main_result, folklore]
theorem self_normalized_subgaussian_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d W : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hW_m : ∀ n, Measurable[ℱ n] (W n))
    (hW_nn : ∀ n ω, 0 ≤ W n ω)
    (hsubG : ∀ n θ,
      Integrable (fun ω ↦ Real.exp (θ * d n ω)) μ ∧
      μ[fun ω ↦ Real.exp (θ * d n ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Real.exp (θ ^ 2 * W n ω / 2))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ} (hδ : 0 < δ) :
    let S := fun n ω ↦ ∑ k ∈ range n, d k ω
    let V := fun n ω ↦ ∑ k ∈ range n, W k ω
    μ.real {ω | ∃ N,
      Real.sqrt (2 * (V N ω + lam0) *
        Real.log (Real.sqrt ((V N ω + lam0) / lam0) / δ)) ≤ |S N ω|} ≤ δ := by
  intro S V
  by_cases hδ1 : δ ≤ 1
  swap
  · exact (measureReal_le_one (μ := μ)).trans (le_of_not_ge hδ1)
  have hsub : {ω | ∃ N,
      Real.sqrt (2 * (V N ω + lam0) *
        Real.log (Real.sqrt ((V N ω + lam0) / lam0) / δ)) ≤ |S N ω|} ⊆
      {ω | ∃ N,
        Real.sqrt (lam0 / (V N ω + lam0)) * Real.exp (S N ω ^ 2 / (2 * (V N ω + lam0))) ≥ δ⁻¹} := by
    intro ω ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hVn : 0 ≤ V N ω := Finset.sum_nonneg fun k _ ↦ hW_nn k ω
    have hsum_pos : 0 < V N ω + lam0 := by linarith
    have hsq_pos : 0 < Real.sqrt ((V N ω + lam0) / lam0) := Real.sqrt_pos.mpr (by positivity)
    have hsq_arg_nn : 0 ≤ 2 * (V N ω + lam0) *
        Real.log (Real.sqrt ((V N ω + lam0) / lam0) / δ) := by
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      have hge1 : 1 ≤ (V N ω + lam0) / lam0 := (one_le_div hlam0).mpr (by linarith)
      have hsqrt1 : 1 ≤ Real.sqrt ((V N ω + lam0) / lam0) := by
        simpa using Real.sqrt_le_sqrt hge1
      exact (one_le_div hδ).mpr (hδ1.trans hsqrt1)
    have hsq : 2 * (V N ω + lam0) *
        Real.log (Real.sqrt ((V N ω + lam0) / lam0) / δ) ≤ S N ω ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
      rwa [Real.sq_sqrt hsq_arg_nn, sq_abs] at h
    have hlog : Real.log (Real.sqrt ((V N ω + lam0) / lam0) / δ) ≤
        S N ω ^ 2 / (2 * (V N ω + lam0)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp : Real.sqrt ((V N ω + lam0) / lam0) / δ ≤
        Real.exp (S N ω ^ 2 / (2 * (V N ω + lam0))) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at this
    have hinv_sqrt : Real.sqrt (lam0 / (V N ω + lam0)) =
        (Real.sqrt ((V N ω + lam0) / lam0))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hinv_sqrt]
    calc δ⁻¹ = (Real.sqrt ((V N ω + lam0) / lam0))⁻¹ *
            (Real.sqrt ((V N ω + lam0) / lam0) / δ) := by
            field_simp [hsq_pos.ne', hδ.ne']
      _ ≤ (Real.sqrt ((V N ω + lam0) / lam0))⁻¹ *
            Real.exp (S N ω ^ 2 / (2 * (V N ω + lam0))) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hsq_pos.le)
  exact (measureReal_mono hsub).trans
    (self_normalized_subgaussian_laplace_bound hd hW_m hW_nn hsubG hlam0 hδ)

end OptimizationDynamics
