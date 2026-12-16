/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Probability.MartingaleCharacteristic

/-! # A bounded martingale central limit theorem

Original adaptedness, conditional centering, boundedness and a common
conditional second moment derive the Gaussian limit. A proved cubic
characteristic error vanishes after square-root normalization. Native complex
exponential limits and native Lévy convergence finish the distributional limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology
open scoped NNReal Real

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Central limit theorem for original bounded martingale differences.**
Future adaptedness, original conditional mean zero and a common original
conditional second moment give convergence of the normalized sums to the
canonical centered Gaussian law. Independence and identical distributions are
unnecessary, and zero variance is included. -/
@[main_result, folklore]
theorem bounded_martingale_difference_central_limit
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C v : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C)
    (hv : ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ (v : ℝ)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ range n, d k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) := by
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ range n, d k ω
  let r (n : ℕ) : ℝ := (√(n : ℝ))⁻¹
  have hSm (n : ℕ) : StronglyMeasurable (S n) :=
    (range n).stronglyMeasurable_fun_sum fun k _ ↦ (hd k).mono (ℱ.le (k + 1))
  have hXm (n : ℕ) : AEMeasurable (fun ω ↦ r n * S n ω) μ :=
    ((hSm n).measurable.const_mul _).aemeasurable
  apply TendstoInDistribution.of_tendsto_charFun hXm (by fun_prop)
  intro t
  let u (n : ℕ) : ℝ := r n * t
  let A (n : ℕ) : ℂ := 1 - (v : ℂ) * (u n : ℂ) ^ 2 / 2
  let F (n : ℕ) : ℂ := ∫ ω,
    Complex.exp (((u n * S n ω : ℝ) : ℂ) * Complex.I) ∂μ
  let T : ℂ := -((v : ℂ) * (t : ℂ) ^ 2 / 2)
  have hquad (n : ℕ) : A n = 1 + T / (n : ℂ) := by
    have hsqrt := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hu2 : (u n) ^ 2 = (n : ℝ)⁻¹ * t ^ 2 := by
      simp only [u, r, mul_pow, inv_pow, hsqrt]
    have huc : (u n : ℂ) ^ 2 = (n : ℂ)⁻¹ * (t : ℂ) ^ 2 := by
      simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast] using congrArg Complex.ofReal hu2
    dsimp only [A, T]
    rw [huc]
    ring
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu0 : Tendsto u atTop (𝓝 0) := by simpa using hr0.mul_const t
  have hC0 : Tendsto (fun n ↦ |u n| * (C : ℝ)) atTop (𝓝 0) := by
    simpa using hu0.abs.mul_const (C : ℝ)
  have hv0 : Tendsto (fun n ↦ (v : ℝ) * (u n) ^ 2 / 2) atTop (𝓝 0) := by
    simpa using ((hu0.pow 2).const_mul (v : ℝ)).div_const (2 : ℝ)
  have hsmall : ∀ᶠ n in atTop, |u n| * (C : ℝ) ≤ 1 ∧ (v : ℝ) * (u n) ^ 2 / 2 ≤ 1 := by
    filter_upwards [hC0.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      hv0.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hC hv
    exact ⟨hC.le, hv.le⟩
  have hscale (n : ℕ) : (n : ℝ) * (|u n| * (C : ℝ)) ^ 3 =
      (|t| * (C : ℝ)) ^ 3 * r n := by
    let R : ℝ := √(n : ℝ)
    have hR : R ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      _ = R ^ 2 * (R⁻¹ * (|t| * (C : ℝ))) ^ 3 := by
        rw [hR]
        dsimp [u, r, R]
        rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ = (|t| * (C : ℝ)) ^ 3 * R⁻¹ := by
        by_cases h0 : R = 0
        · simp [h0]
        · field_simp
      _ = _ := rfl
  have hbound0 : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * (|u n| * (C : ℝ)) ^ 3)
      atTop (𝓝 0) := by
    simpa only [hscale, mul_zero] using hr0.const_mul ((|t| * (C : ℝ)) ^ 3)
  have herror : Tendsto (fun n ↦ ‖F n - A n ^ n‖) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hbound0
    filter_upwards [hsmall] with n hn
    exact bounded_martingale_difference_characteristic_error hd hc C v hC hv hn.1 hn.2 n
  have hdiff : Tendsto (fun n ↦ F n - A n ^ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herror
  have hpower : Tendsto (fun n ↦ A n ^ n) atTop (𝓝 (Complex.exp T)) := by
    simpa only [hquad] using Complex.tendsto_one_add_div_pow_exp T
  have hlimit : Tendsto F atTop (𝓝 (Complex.exp T)) := by
    simpa only [zero_add, sub_add_cancel] using hdiff.add hpower
  have hchar (n : ℕ) : charFun (μ.map (fun ω ↦ r n * S n ω)) t = F n := by
    rw [charFun_map_mul_comp (hSm n).measurable.aemeasurable, charFun_apply_real,
      integral_map (hSm n).measurable.aemeasurable (by fun_prop)]
    simp only [F, u, Complex.ofReal_mul]
  simpa only [hchar, Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub, T]
    using hlimit

end OptimizationDynamics
