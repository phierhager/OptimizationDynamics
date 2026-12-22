/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.MartingaleFreedman
import OptimizationDynamics.Foundations.Analysis.SpecialFunctions.Complex.CharacteristicTaylor
import OptimizationDynamics.Probability.MartingaleCharacteristic

/-! # Characteristic compensation by the actual predictable variance

The existing original predictable variance compensates the imaginary
exponential. Native conditional moment bounds and Taylor remainders control
the resulting drift, without a supplied variance process or characteristic
approximation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The original characteristic phase compensated by its actual native
predictable variance. -/
noncomputable def characteristicCompensator (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  Complex.exp ((((t * ∑ k ∈ range n, d k ω : ℝ) : ℂ) * Complex.I) +
    ((t ^ 2 * predictableVariance μ ℱ d n ω / 2 : ℝ) : ℂ))

/-- Native original adaptedness and conditional expectation measurability make
the compensated characteristic process adapted. -/
theorem characteristicCompensator_stronglyMeasurable (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (t : ℝ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (characteristicCompensator μ ℱ d t n) := by
  have hS : StronglyMeasurable[ℱ n] (fun ω ↦ ∑ k ∈ range n, d k ω) :=
    (range n).stronglyMeasurable_fun_sum fun k hk ↦ (hd k).mono (ℱ.mono (mem_range.mp hk))
  have hV := stronglyMeasurable_predictableVariance μ ℱ d n
  unfold characteristicCompensator
  exact Complex.continuous_exp.comp_stronglyMeasurable
    (((Complex.continuous_ofReal.comp_stronglyMeasurable (hS.const_mul t)).mul_const
      Complex.I).add
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          ((hV.const_mul (t ^ 2)).div stronglyMeasurable_const)))

/-- The imaginary original phase has norm one; only the actual variance
compensation contributes to the norm. -/
theorem characteristicCompensator_norm (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    ‖characteristicCompensator μ ℱ d t n ω‖ =
      Real.exp (t ^ 2 * predictableVariance μ ℱ d n ω / 2) := by
  simp only [characteristicCompensator, Complex.norm_exp, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, zero_add]

/-- Native exponential addition and the original predictable-variance sum
give the exact compensated successor identity. -/
theorem characteristicCompensator_succ (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    characteristicCompensator μ ℱ d t (n + 1) ω =
      (characteristicCompensator μ ℱ d t n ω *
        Complex.exp ((t ^ 2 * μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω / 2 : ℝ) : ℂ)) *
          Complex.exp (((t * d n ω : ℝ) : ℂ) * Complex.I) := by
  unfold characteristicCompensator
  rw [sum_range_succ, predictableVariance_succ, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Original boundedness controls the compensated phase through the existing
native predictable-variance bound. -/
theorem characteristicCompensator_norm_le (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (C : ℝ≥0) (hC : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ C) (t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖characteristicCompensator μ ℱ d t n ω‖ ≤
      Real.exp (t ^ 2 * (n : ℝ) * (C : ℝ) ^ 2 / 2) := by
  filter_upwards [predictableVariance_bounds μ ℱ d C hC] with ω hω
  rw [characteristicCompensator_norm]
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hω n).2 (sq_nonneg t)

/-- Native adaptedness and the derived original bound make every compensated
phase integrable on a finite original measure. -/
theorem characteristicCompensator_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ)
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (C : ℝ≥0)
    (hC : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ C) (t : ℝ) (n : ℕ) :
    Integrable (characteristicCompensator μ ℱ d t n) μ :=
  .of_bound ((characteristicCompensator_stronglyMeasurable μ ℱ d hd t n).mono
    (ℱ.le n)).aestronglyMeasurable (Real.exp (t ^ 2 * (n : ℝ) * (C : ℝ) ^ 2 / 2))
      (characteristicCompensator_norm_le μ ℱ d C hC t n)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} {X : Ω → ℝ}

/-- The actual native conditional second moment compensates the original
conditional characteristic factor with a cubic-plus-quartic error. -/
theorem condExp_compensated_characteristic_error (hm : m ≤ mΩ)
    (hX : StronglyMeasurable[mΩ] X) (C : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C)
    (hc : μ[X | m] =ᵐ[μ] 0) {u : ℝ} (hu : |u| * (C : ℝ) ≤ 1) :
    ∀ᵐ ω ∂μ,
      ‖Complex.exp ((u ^ 2 * μ[fun ω ↦ (X ω) ^ 2 | m] ω / 2 : ℝ) : ℂ) *
        μ[fun ω ↦ Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) | m] ω - 1‖ ≤
          Real.exp 1 * (|u| * (C : ℝ)) ^ 3 + 2 * (|u| * (C : ℝ)) ^ 4 := by
  filter_upwards [condExp_characteristic_quadratic_error_actual hm hX C hC hc hu,
    bounded_condExp_sq_bounds μ m X C hC] with ω hω hV
  let w : ℝ := μ[fun ω ↦ (X ω) ^ 2 | m] ω
  let q : ℝ := u ^ 2 * w / 2
  let η : ℝ := |u| * (C : ℝ)
  let z : ℂ := μ[fun ω ↦ Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) | m] ω
  have hw0 : 0 ≤ w := hV.1
  have hwC : w ≤ (C : ℝ) ^ 2 := hV.2
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := hu
  have hη2 : η ^ 2 = u ^ 2 * (C : ℝ) ^ 2 := by simp [η, mul_pow, sq_abs]
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqη : q ≤ η ^ 2 := by
    calc
      q ≤ (u ^ 2 * (C : ℝ) ^ 2) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwC (sq_nonneg _)) (by norm_num)
      _ ≤ u ^ 2 * (C : ℝ) ^ 2 := div_le_self (by positivity) (by norm_num)
      _ = _ := hη2.symm
  have hηle : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1
  have hq1 : q ≤ 1 := hqη.trans hηle
  have hq4 : q ^ 2 ≤ η ^ 4 := by
    calc
      q ^ 2 ≤ (η ^ 2) ^ 2 := pow_le_pow_left₀ hq0 hqη 2
      _ = _ := by ring
  have hqC : (q : ℂ) = (w : ℂ) * (u : ℂ) ^ 2 / 2 := by
    dsimp [q]
    push_cast
    ring
  have hlocal : ‖z - (1 - (q : ℂ))‖ ≤ η ^ 3 := by
    rw [hqC]
    exact hω
  have hreal : ‖Complex.exp (q : ℂ) * (1 - (q : ℂ)) - 1‖ ≤ 2 * q ^ 2 := by
    have heq : Complex.exp (q : ℂ) * (1 - (q : ℂ)) - 1 =
        ((Real.exp q * (1 - q) - 1 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_exp]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_exp_mul_one_sub_sub_one_le hq0 hq1
  calc
    ‖Complex.exp (q : ℂ) * z - 1‖ =
        ‖Complex.exp (q : ℂ) * (z - (1 - (q : ℂ))) +
          (Complex.exp (q : ℂ) * (1 - (q : ℂ)) - 1)‖ := by congr 1; ring
    _ ≤ ‖Complex.exp (q : ℂ) * (z - (1 - (q : ℂ)))‖ +
        ‖Complex.exp (q : ℂ) * (1 - (q : ℂ)) - 1‖ := norm_add_le _ _
    _ ≤ Real.exp q * η ^ 3 + 2 * q ^ 2 := add_le_add
      (by
        rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_left hlocal (Real.exp_pos _).le) hreal
    _ ≤ Real.exp 1 * η ^ 3 + 2 * η ^ 4 := add_le_add
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq1) (pow_nonneg hη0 _))
      (mul_le_mul_of_nonneg_left hq4 (by norm_num))

/-- Original bounded martingale differences make the expectation of the
actual variance-compensated characteristic phase approach one, with an explicit
cubic-plus-quartic accumulated error. -/
theorem bounded_martingale_difference_compensator_error
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) {t : ℝ}
    (ht : |t| * (C : ℝ) ≤ 1) (N : ℕ) :
    ‖(∫ ω, characteristicCompensator μ ℱ d t N ω ∂μ) - 1‖ ≤
      (N : ℝ) * Real.exp (t ^ 2 * (N : ℝ) * (C : ℝ) ^ 2 / 2) *
        (Real.exp 1 * (|t| * (C : ℝ)) ^ 3 + 2 * (|t| * (C : ℝ)) ^ 4) := by
  let Z := characteristicCompensator μ ℱ d t
  let ψ (n : ℕ) (ω : Ω) : ℂ := Complex.exp (((t * d n ω : ℝ) : ℂ) * Complex.I)
  let q (n : ℕ) (ω : Ω) : ℝ := t ^ 2 * μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω / 2
  let H (n : ℕ) (ω : Ω) : ℂ := Z n ω * Complex.exp (q n ω : ℂ)
  let F (n : ℕ) : ℂ := ∫ ω, Z n ω ∂μ
  let β (n : ℕ) : ℝ := Real.exp (t ^ 2 * (n : ℝ) * (C : ℝ) ^ 2 / 2)
  let D : ℝ := Real.exp 1 * (|t| * (C : ℝ)) ^ 3 + 2 * (|t| * (C : ℝ)) ^ 4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hZm (n : ℕ) : StronglyMeasurable[ℱ n] (Z n) :=
    characteristicCompensator_stronglyMeasurable μ ℱ d hd t n
  have hZI (n : ℕ) : Integrable (Z n) μ :=
    characteristicCompensator_integrable μ ℱ d hd C hC t n
  have hH (n : ℕ) : StronglyMeasurable[ℱ n] (H n) := by
    have hw : StronglyMeasurable[ℱ n] (μ[fun ω ↦ (d n ω) ^ 2 | ℱ n]) :=
      stronglyMeasurable_condExp
    exact (hZm n).mul (Complex.continuous_exp.comp_stronglyMeasurable
      (Complex.continuous_ofReal.comp_stronglyMeasurable
        ((hw.const_mul (t ^ 2)).div stronglyMeasurable_const)))
  have hψm (n : ℕ) : StronglyMeasurable[mΩ] (ψ n) := by
    have hn := (hd n).mono (ℱ.le (n + 1))
    dsimp [ψ]
    fun_prop
  have hψnorm (n : ℕ) (ω : Ω) : ‖ψ n ω‖ = 1 := by simp [ψ, Complex.norm_exp]
  have hψI (n : ℕ) : Integrable (ψ n) μ :=
    .of_bound (hψm n).aestronglyMeasurable 1 (.of_forall fun ω ↦ (hψnorm n ω).le)
  have he (n : ℕ) (ω : Ω) : Z (n + 1) ω = H n ω * ψ n ω :=
    characteristicCompensator_succ μ ℱ d t n ω
  have hcond (n : ℕ) : ∀ᵐ ω ∂μ,
      ‖Complex.exp (q n ω : ℂ) * μ[ψ n | ℱ n] ω - 1‖ ≤ D :=
    condExp_compensated_characteristic_error (ℱ.le n)
      ((hd n).mono (ℱ.le (n + 1))) C (hC n) (hc n) ht
  have hstep (n : ℕ) : ‖F (n + 1) - F n‖ ≤ β n * D := by
    have hIP : Integrable (fun ω ↦ H n ω * ψ n ω) μ :=
      (hZI (n + 1)).congr (.of_forall (he n))
    have hpull := condExp_bilin_of_aestronglyMeasurable_left
      (ContinuousLinearMap.mul ℝ ℂ) (hH n).aestronglyMeasurable hIP (hψI n)
    have hIc : Integrable (fun ω ↦ H n ω * μ[ψ n | ℱ n] ω) μ :=
      integrable_condExp.congr hpull
    have hnext : F (n + 1) = ∫ ω, H n ω * μ[ψ n | ℱ n] ω ∂μ := by
      calc
        _ = ∫ ω, H n ω * ψ n ω ∂μ := integral_congr_ae (.of_forall (he n))
        _ = ∫ ω, μ[fun ω ↦ H n ω * ψ n ω | ℱ n] ω ∂μ :=
          (integral_condExp (ℱ.le n)).symm
        _ = _ := integral_congr_ae hpull
    have herr : F (n + 1) - F n =
        ∫ ω, Z n ω * (Complex.exp (q n ω : ℂ) * μ[ψ n | ℱ n] ω - 1) ∂μ := by
      rw [hnext]
      change (∫ ω, H n ω * μ[ψ n | ℱ n] ω ∂μ) - (∫ ω, Z n ω ∂μ) = _
      rw [← integral_sub hIc (hZI n)]
      congr 1
      funext ω
      dsimp [H]
      ring
    rw [herr]
    have hbound : ∀ᵐ ω ∂μ,
        ‖Z n ω * (Complex.exp (q n ω : ℂ) * μ[ψ n | ℱ n] ω - 1)‖ ≤ β n * D := by
      filter_upwards [characteristicCompensator_norm_le μ ℱ d C hC t n, hcond n] with ω hZ hω
      rw [norm_mul]
      exact mul_le_mul hZ hω (norm_nonneg _) (Real.exp_pos _).le
    simpa using norm_integral_le_of_norm_le_const hbound
  have hβ (n : ℕ) : β n ≤ β (n + 1) := by
    apply Real.exp_le_exp.mpr
    gcongr
    exact Nat.le_succ n
  have hfinal (n : ℕ) : ‖F n - 1‖ ≤ (n : ℝ) * β n * D := by
    induction n with
    | zero => simp [F, Z, characteristicCompensator, predictableVariance]
    | succ n ih =>
      calc
        _ = ‖(F (n + 1) - F n) + (F n - 1)‖ := by congr 1; ring
        _ ≤ ‖F (n + 1) - F n‖ + ‖F n - 1‖ := norm_add_le _ _
        _ ≤ β n * D + (n : ℝ) * β n * D := add_le_add (hstep n) ih
        _ = ((n + 1 : ℕ) : ℝ) * β n * D := by push_cast; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * β (n + 1) * D := by gcongr; exact hβ n
  exact hfinal N

end OptimizationDynamics
