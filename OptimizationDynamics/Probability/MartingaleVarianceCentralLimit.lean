/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import OptimizationDynamics.Probability.MartingaleVarianceCharacteristic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import OptimizationDynamics.Meta.Provenance

/-! # Martingale Gaussian limits with varying predictable variance

The original bounded martingale differences need not have equal conditional
variances. Convergence in probability of their actual averaged predictable
variance suffices. Native subsequence extraction and dominated convergence
replace the random compensation, and native Lévy convergence identifies the
Gaussian law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Native subsequence extraction and dominated convergence permit uniformly
bounded oscillating weights in integrals of a continuous function of variables
converging in probability. -/
theorem tendsto_integral_bounded_weight_of_tendstoInMeasure
    {V : ℕ → Ω → ℝ} {g : ℕ → Ω → ℂ} {v : ℝ} {φ : ℝ → ℂ}
    (hV : ∀ n, StronglyMeasurable (V n)) (hg : ∀ n, StronglyMeasurable (g n))
    (hφ : Continuous φ) (B : ℝ≥0)
    (hB : ∀ n, ∀ᵐ ω ∂μ, ‖φ (V n ω)‖ ≤ B)
    (hgB : ∀ n, ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ 1)
    (hv : TendstoInMeasure μ V atTop (fun _ ↦ v)) :
    Tendsto (fun n ↦ ∫ ω, g n ω * (φ (V n ω) - φ v) ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _hms, hae⟩ := (hv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (fun j ↦ g (ns (ms j)) ω * (φ (V (ns (ms j)) ω) - φ v)) atTop (𝓝 0) := by
    filter_upwards [hae, ae_all_iff.mpr hgB] with ω hω hgw
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hzero : Tendsto (fun j ↦ ‖φ (V (ns (ms j)) ω) - φ v‖) atTop (𝓝 0) := by
      simpa using ((hφ.continuousAt.tendsto.comp hω).sub_const (φ v)).norm
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hzero
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hgw _) (norm_nonneg _)).trans_eq (one_mul _)
  have hdom := tendsto_integral_of_dominated_convergence
    (fun _ : Ω ↦ (B : ℝ) + ‖φ v‖)
    (fun j ↦ ((hg _).mul ((hφ.comp_stronglyMeasurable (hV _)).sub
      stronglyMeasurable_const)).aestronglyMeasurable)
    (integrable_const _) (fun j ↦ ?_) hlim
  · simpa using hdom
  · filter_upwards [hB (ns (ms j)), hgB (ns (ms j))] with ω hω hgw
    change ‖g (ns (ms j)) ω * (φ (V (ns (ms j)) ω) - φ v)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ 1 * (‖φ (V (ns (ms j)) ω)‖ + ‖φ v‖) :=
        mul_le_mul hgw (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by simpa using add_le_add_right hω ‖φ v‖

/-- Square-root normalization makes the derived original compensated
characteristic error vanish, without a variance convergence hypothesis. -/
theorem bounded_martingale_difference_compensator_tendsto
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (t : ℝ) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω,
      characteristicCompensator μ ℱ d ((Real.sqrt (n : ℝ))⁻¹ * t) n ω ∂μ)
      atTop (𝓝 1) := by
  let r (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let u (n : ℕ) : ℝ := r n * t
  let η (n : ℕ) : ℝ := |u n| * (C : ℝ)
  let F (n : ℕ) : ℂ := ∫ ω, characteristicCompensator μ ℱ d (u n) n ω ∂μ
  let B : ℝ := Real.exp (t ^ 2 * (C : ℝ) ^ 2 / 2) * (Real.exp 1 + 2)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hη0 : Tendsto η atTop (𝓝 0) := by
    simpa only [η, u, zero_mul, abs_zero] using ((hr0.mul_const t).abs).mul_const (C : ℝ)
  have hsmall : ∀ᶠ n in atTop, η n ≤ 1 := by
    filter_upwards [hη0.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
    exact hn.le
  have hscale (n : ℕ) : (n : ℝ) * (η n) ^ 3 = (|t| * (C : ℝ)) ^ 3 * r n := by
    let R : ℝ := Real.sqrt (n : ℝ)
    have hR : R ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      _ = R ^ 2 * (R⁻¹ * (|t| * (C : ℝ))) ^ 3 := by
        rw [hR]
        dsimp [η, u, r, R]
        rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ = (|t| * (C : ℝ)) ^ 3 * R⁻¹ := by
        by_cases h0 : R = 0
        · simp [h0]
        · field_simp
      _ = _ := rfl
  have hquad (n : ℕ) : (u n) ^ 2 * (n : ℝ) ≤ t ^ 2 := by
    have hu2 : (u n) ^ 2 = (n : ℝ)⁻¹ * t ^ 2 := by
      simp only [u, r, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hu2]
    by_cases h0 : n = 0
    · simp [h0, sq_nonneg t]
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h0
      calc
        _ = t ^ 2 * ((n : ℝ)⁻¹ * n) := by ring
        _ ≤ t ^ 2 := by simp only [inv_mul_cancel₀ hn, mul_one, le_refl]
  have hbound0 : Tendsto (fun (n : ℕ) ↦ B * ((n : ℝ) * (η n) ^ 3)) atTop (𝓝 0) := by
    simpa only [hscale, mul_zero] using
      (hr0.const_mul ((|t| * (C : ℝ)) ^ 3)).const_mul B
  have herror : Tendsto (fun n ↦ ‖F n - 1‖) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hbound0
    filter_upwards [hsmall] with n hn
    have hηnonneg : 0 ≤ η n := by dsimp [η]; positivity
    have hquartic : (η n) ^ 4 ≤ (η n) ^ 3 := by
      calc
        _ = (η n) ^ 3 * η n := by ring
        _ ≤ (η n) ^ 3 * 1 := mul_le_mul_of_nonneg_left hn (pow_nonneg hηnonneg _)
        _ = _ := mul_one _
    have hexp : Real.exp ((u n) ^ 2 * (n : ℝ) * (C : ℝ) ^ 2 / 2) ≤
        Real.exp (t ^ 2 * (C : ℝ) ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      gcongr
      exact hquad n
    calc
      _ ≤ (n : ℝ) * Real.exp ((u n) ^ 2 * (n : ℝ) * (C : ℝ) ^ 2 / 2) *
          (Real.exp 1 * (η n) ^ 3 + 2 * (η n) ^ 4) :=
        bounded_martingale_difference_compensator_error hd hc C hC hn n
      _ ≤ (n : ℝ) * Real.exp (t ^ 2 * (C : ℝ) ^ 2 / 2) *
          (Real.exp 1 * (η n) ^ 3 + 2 * (η n) ^ 3) := by gcongr
      _ = B * ((n : ℝ) * (η n) ^ 3) := by dsimp [B]; ring
  have hzero : Tendsto (fun n ↦ F n - 1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herror
  simpa only [zero_add, sub_add_cancel] using hzero.add_const 1

/-- **Gaussian limit from the actual averaged predictable variance.**
Original future adaptedness, conditional centering and uniform boundedness,
together with convergence in probability of the actual native predictable
variance divided by the horizon, derive the Gaussian limit of the normalized
original martingale sums. Conditional variances may vary with time and path;
zero limiting variance is included. -/
@[main_result, folklore]
theorem bounded_martingale_difference_central_limit_of_variance_average
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C v : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C)
    (hv : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ predictableVariance μ ℱ d n ω / (n : ℝ)) atTop
        (fun _ ↦ (v : ℝ))) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, d k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) := by
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ range n, d k ω
  let r (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let A (n : ℕ) (ω : Ω) : ℝ := predictableVariance μ ℱ d n ω / (n : ℝ)
  have hSm (n : ℕ) : StronglyMeasurable (S n) :=
    (range n).stronglyMeasurable_fun_sum fun k _ ↦ (hd k).mono (ℱ.le (k + 1))
  have hAm (n : ℕ) : StronglyMeasurable (A n) :=
    ((stronglyMeasurable_predictableVariance μ ℱ d n).mono (ℱ.le n)).div
      stronglyMeasurable_const
  have hAbound (n : ℕ) : ∀ᵐ ω ∂μ, A n ω ≤ (C : ℝ) ^ 2 := by
    filter_upwards [predictableVariance_bounds μ ℱ d C hC] with ω hω
    by_cases hn : n = 0
    · simp [A, hn, sq_nonneg (C : ℝ)]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (div_le_iff₀ hnpos).mpr
      simpa only [mul_comm] using (hω n).2
  have hXm (n : ℕ) : AEMeasurable (fun ω ↦ r n * S n ω) μ :=
    ((hSm n).measurable.const_mul _).aemeasurable
  apply TendstoInDistribution.of_tendsto_charFun hXm (by fun_prop)
  intro t
  let u (n : ℕ) : ℝ := r n * t
  let g (n : ℕ) (ω : Ω) : ℂ := Complex.exp (((u n * S n ω : ℝ) : ℂ) * Complex.I)
  let φ (x : ℝ) : ℂ := Complex.exp ((t ^ 2 * x / 2 : ℝ) : ℂ)
  let F (n : ℕ) : ℂ := ∫ ω, g n ω ∂μ
  have hgm (n : ℕ) : StronglyMeasurable (g n) := by
    dsimp [g]
    fun_prop
  have hgnorm (n : ℕ) (ω : Ω) : ‖g n ω‖ = 1 := by simp [g, Complex.norm_exp]
  have hgI (n : ℕ) : Integrable (g n) μ :=
    .of_bound (hgm n).aestronglyMeasurable 1 (.of_forall fun ω ↦ (hgnorm n ω).le)
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  let B : ℝ≥0 := ⟨Real.exp (t ^ 2 * (C : ℝ) ^ 2 / 2), (Real.exp_pos _).le⟩
  have hB (n : ℕ) : ∀ᵐ ω ∂μ, ‖φ (A n ω)‖ ≤ B := by
    filter_upwards [hAbound n] with ω hω
    change ‖Complex.exp ((t ^ 2 * A n ω / 2 : ℝ) : ℂ)‖ ≤
      Real.exp (t ^ 2 * (C : ℝ) ^ 2 / 2)
    rw [Complex.norm_exp, Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    gcongr
  have hreplace : Tendsto
      (fun n ↦ ∫ ω, g n ω * (φ (A n ω) - φ (v : ℝ)) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_bounded_weight_of_tendstoInMeasure hAm hgm hφ B hB
      (fun n ↦ .of_forall fun ω ↦ (hgnorm n ω).le) hv
  have hq (n : ℕ) (ω : Ω) :
      (u n) ^ 2 * predictableVariance μ ℱ d n ω / 2 = t ^ 2 * A n ω / 2 := by
    dsimp [u, r, A]
    simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_mul_inv]
    ring
  have hZ (n : ℕ) (ω : Ω) : characteristicCompensator μ ℱ d (u n) n ω =
      g n ω * φ (A n ω) := by
    unfold characteristicCompensator
    rw [Complex.exp_add, hq]
  have heq (n : ℕ) : (∫ ω, g n ω * (φ (A n ω) - φ (v : ℝ)) ∂μ) =
      (∫ ω, characteristicCompensator μ ℱ d (u n) n ω ∂μ) - φ (v : ℝ) * F n := by
    calc
      _ = ∫ ω, characteristicCompensator μ ℱ d (u n) n ω - φ (v : ℝ) * g n ω ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun ω ↦ by
          change g n ω * (φ (A n ω) - φ (v : ℝ)) =
            characteristicCompensator μ ℱ d (u n) n ω - φ (v : ℝ) * g n ω
          rw [hZ]
          ring
      _ = _ := by
        rw [integral_sub (characteristicCompensator_integrable μ ℱ d hd C hC (u n) n)
          ((hgI n).const_mul _), integral_const_mul]
  have hcomp := bounded_martingale_difference_compensator_tendsto hd hc C hC t
  change Tendsto (fun n ↦ ∫ ω, characteristicCompensator μ ℱ d (u n) n ω ∂μ)
    atTop (𝓝 1) at hcomp
  have hweighted : Tendsto (fun n ↦ φ (v : ℝ) * F n) atTop (𝓝 1) := by
    simpa only [heq, sub_sub_cancel, sub_zero] using hcomp.sub hreplace
  have hφne : φ (v : ℝ) ≠ 0 := Complex.exp_ne_zero _
  have hlimit : Tendsto F atTop (𝓝 (φ (v : ℝ))⁻¹) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hφne, one_mul, mul_one] using
      hweighted.const_mul (φ (v : ℝ))⁻¹
  have htarget : (φ (v : ℝ))⁻¹ = Complex.exp (-((v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    dsimp [φ]
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hchar (n : ℕ) : charFun (μ.map (fun ω ↦ r n * S n ω)) t = F n := by
    rw [charFun_map_mul_comp (hSm n).measurable.aemeasurable, charFun_apply_real,
      integral_map (hSm n).measurable.aemeasurable (by fun_prop)]
    simp only [F, g, u, Complex.ofReal_mul]
  simpa only [hchar, Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub, htarget] using hlimit

end OptimizationDynamics
