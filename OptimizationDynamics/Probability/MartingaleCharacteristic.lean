/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Foundations.Analysis.SpecialFunctions.Complex.CharacteristicTaylor

/-! # Conditional characteristic estimates from original martingale differences

Native complex exponential remainders and conditional expectation linearity
derive the characteristic approximation from original bounds, conditional
centering and conditional second moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology
open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m : MeasurableSpace Ω}

/-- The native real-to-complex continuous linear map commutes with conditional
expectation. -/
theorem condExp_ofReal {X : Ω → ℝ} (hX : Integrable X μ) :
    μ[fun ω ↦ (X ω : ℂ) | m] =ᵐ[μ] fun ω ↦ (μ[X | m] ω : ℂ) := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    (Complex.ofRealCLM.comp_condExp_comm hX).symm

end MeasureTheory

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {X : Ω → ℝ}

/-- Original conditional centering and boundedness control the characteristic
error around the actual native conditional second moment. -/
theorem condExp_characteristic_quadratic_error_actual (hm : m ≤ mΩ)
    (hX : StronglyMeasurable[mΩ] X)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C) (hc : μ[X | m] =ᵐ[μ] 0)
    {u : ℝ} (hu : |u| * (C : ℝ) ≤ 1) :
    ∀ᵐ ω ∂μ,
      ‖μ[fun ω ↦ Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) | m] ω -
        (1 - (μ[fun ω ↦ (X ω) ^ 2 | m] ω : ℂ) * (u : ℂ) ^ 2 / 2)‖ ≤
          (|u| * (C : ℝ)) ^ 3 := by
  have hXmem : MemLp X 2 μ := .of_bound hX.aestronglyMeasurable C hC
  have hXi := hXmem.integrable (by norm_num)
  have hX2i := hXmem.integrable_sq
  let Z : Ω → ℂ := fun ω ↦ (X ω : ℂ)
  let W : Ω → ℂ := fun ω ↦ ((X ω) ^ 2 : ℝ)
  let c : ℂ := (u : ℂ) * Complex.I
  let a : ℂ := (u : ℂ) ^ 2 / 2
  let A (ω : Ω) : ℂ :=
    1 - (μ[fun ω ↦ (X ω) ^ 2 | m] ω : ℂ) * (u : ℂ) ^ 2 / 2
  let P : Ω → ℂ := (fun _ ↦ 1) + c • Z - a • W
  let E : Ω → ℂ := fun ω ↦ Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I)
  have hZi : Integrable Z μ := Complex.ofRealCLM.integrable_comp hXi
  have hWi : Integrable W μ := Complex.ofRealCLM.integrable_comp hX2i
  have hPi : Integrable P μ := ((integrable_const (1 : ℂ)).add (hZi.smul c)).sub (hWi.smul a)
  have hEm : StronglyMeasurable[mΩ] E := by
    dsimp [E]
    fun_prop
  have hEnorm (ω : Ω) : ‖E ω‖ = 1 := by simp [E, Complex.norm_exp]
  have hEi : Integrable E μ := (memLp_one_iff_integrable).mp
    (.of_bound hEm.aestronglyMeasurable 1 (.of_forall fun ω ↦ (hEnorm ω).le))
  have hrem : ∀ᵐ ω ∂μ, ‖E ω - P ω‖ ≤ (|u| * (C : ℝ)) ^ 3 := by
    filter_upwards [hC] with ω hω
    have hux : |u * X ω| ≤ |u| * (C : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    calc
      ‖E ω - P ω‖ = ‖Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) -
          (1 + ((u * X ω : ℝ) : ℂ) * Complex.I - ((u * X ω : ℝ) : ℂ) ^ 2 / 2)‖ := by
        congr 1
        dsimp [E, P, c, a, Z, W]
        push_cast
        ring
      _ ≤ |u * X ω| ^ 3 := Complex.norm_exp_mul_I_sub_quadratic_le (hux.trans hu)
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hux 3
  have hcondP : μ[P | m] =ᵐ[μ] A := by
    have hsub := condExp_sub ((integrable_const (1 : ℂ)).add (hZi.smul c)) (hWi.smul a) m
    have hadd := condExp_add (integrable_const (1 : ℂ)) (hZi.smul c) m
    have hsz := condExp_smul c Z m (μ := μ)
    have hsw := condExp_smul a W m (μ := μ)
    have hz := condExp_ofReal hXi (m := m)
    have hw := condExp_ofReal hX2i (m := m)
    filter_upwards [hsub, hadd, hsz, hsw, hz, hw, hc] with ω hs ha hz' hw' hz hw h0
    change μ[P | m] ω = μ[(fun _ ↦ (1 : ℂ)) + c • Z | m] ω - μ[a • W | m] ω at hs
    rw [hs, ha, Pi.add_apply, condExp_const hm, hz', hw', Pi.smul_apply,
      Pi.smul_apply, hz, hw, h0]
    dsimp [A, c, a]
    ring
  have hn := ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) hrem
  have hs := condExp_sub hEi hPi m
  filter_upwards [hn, hs, hcondP] with ω hω hs hp
  change ‖μ[E - P | m] ω‖ ≤ (|u| * (C : ℝ)) ^ 3 at hω
  rw [hs, Pi.sub_apply, hp] at hω
  exact hω

/-- Conditional centering, an original conditional second moment and an
original absolute bound derive a cubic conditional characteristic error. -/
theorem condExp_characteristic_quadratic_error (hm : m ≤ mΩ)
    (hX : StronglyMeasurable[mΩ] X)
    (C v : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C)
    (hc : μ[X | m] =ᵐ[μ] 0) (hv : μ[fun ω ↦ (X ω) ^ 2 | m] =ᵐ[μ] fun _ ↦ (v : ℝ))
    {u : ℝ} (hu : |u| * (C : ℝ) ≤ 1) :
    ∀ᵐ ω ∂μ,
      ‖μ[fun ω ↦ Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) | m] ω -
        (1 - (v : ℂ) * (u : ℂ) ^ 2 / 2)‖ ≤ (|u| * (C : ℝ)) ^ 3 := by
  filter_upwards [condExp_characteristic_quadratic_error_actual hm hX C hC hc hu, hv]
    with ω hω hvω
  simpa only [hvω] using hω

/-- Original bounded, centered martingale differences with a common conditional
second moment have a finite-horizon quadratic characteristic approximation.
The error is derived from conditional moments, without independence or a
supplied characteristic-function approximation. -/
theorem bounded_martingale_difference_characteristic_error
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C v : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C)
    (hv : ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ (v : ℝ))
    {u : ℝ} (hu : |u| * (C : ℝ) ≤ 1) (huv : (v : ℝ) * u ^ 2 / 2 ≤ 1) (N : ℕ) :
    ‖(∫ ω, Complex.exp (((u * ∑ k ∈ range N, d k ω : ℝ) : ℂ) * Complex.I) ∂μ) -
      (1 - (v : ℂ) * (u : ℂ) ^ 2 / 2) ^ N‖ ≤ (N : ℝ) * (|u| * (C : ℝ)) ^ 3 := by
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ range n, d k ω
  let φ (n : ℕ) (ω : Ω) := Complex.exp (((u * S n ω : ℝ) : ℂ) * Complex.I)
  let ψ (n : ℕ) (ω : Ω) := Complex.exp (((u * d n ω : ℝ) : ℂ) * Complex.I)
  let F (n : ℕ) : ℂ := ∫ ω, φ n ω ∂μ
  let a : ℂ := 1 - (v : ℂ) * (u : ℂ) ^ 2 / 2
  let D : ℝ := (|u| * (C : ℝ)) ^ 3
  have ha : ‖a‖ ≤ 1 := by
    have h0 : 0 ≤ 1 - (v : ℝ) * u ^ 2 / 2 := sub_nonneg.mpr huv
    have heq : a = ((1 - (v : ℝ) * u ^ 2 / 2 : ℝ) : ℂ) := by simp [a]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact sub_le_self _ (by positivity)
  have hSm (n : ℕ) : StronglyMeasurable[ℱ n] (S n) :=
    (range n).stronglyMeasurable_fun_sum fun k hk ↦ (hd k).mono (ℱ.mono (mem_range.mp hk))
  have hφm (n : ℕ) : StronglyMeasurable[ℱ n] (φ n) := by
    have hSn := hSm n
    dsimp [φ]
    fun_prop
  have hψm (n : ℕ) : StronglyMeasurable[mΩ] (ψ n) := by
    have hn := (hd n).mono (ℱ.le (n + 1))
    dsimp [ψ]
    fun_prop
  have hφnorm (n : ℕ) (ω : Ω) : ‖φ n ω‖ = 1 := by simp [φ, Complex.norm_exp]
  have hψnorm (n : ℕ) (ω : Ω) : ‖ψ n ω‖ = 1 := by simp [ψ, Complex.norm_exp]
  have hφI (n : ℕ) : Integrable (φ n) μ := (memLp_one_iff_integrable).mp
    (.of_bound ((hφm n).mono (ℱ.le n)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (hφnorm n ω).le))
  have hψI (n : ℕ) : Integrable (ψ n) μ := (memLp_one_iff_integrable).mp
    (.of_bound (hψm n).aestronglyMeasurable 1 (.of_forall fun ω ↦ (hψnorm n ω).le))
  have he (n : ℕ) (ω : Ω) : φ (n + 1) ω = φ n ω * ψ n ω := by
    simp [φ, ψ, S, sum_range_succ, mul_add, add_mul, Complex.exp_add]
  have hcond (n : ℕ) : ∀ᵐ ω ∂μ, ‖μ[ψ n | ℱ n] ω - a‖ ≤ D :=
    condExp_characteristic_quadratic_error (ℱ.le n) ((hd n).mono (ℱ.le (n + 1)))
      C v (hC n) (hc n) (hv n) hu
  have hstep (n : ℕ) : ‖F (n + 1) - a * F n‖ ≤ D := by
    have hIP : Integrable (fun ω ↦ φ n ω * ψ n ω) μ :=
      (hφI (n + 1)).congr (.of_forall (he n))
    have hpull := condExp_bilin_of_aestronglyMeasurable_left
      (ContinuousLinearMap.mul ℝ ℂ) (hφm n).aestronglyMeasurable hIP (hψI n)
    have hIc : Integrable (fun ω ↦ φ n ω * μ[ψ n | ℱ n] ω) μ :=
      integrable_condExp.congr hpull
    have hnext : F (n + 1) = ∫ ω, φ n ω * μ[ψ n | ℱ n] ω ∂μ := by
      calc
        _ = ∫ ω, φ n ω * ψ n ω ∂μ := integral_congr_ae (.of_forall (he n))
        _ = ∫ ω, μ[fun ω ↦ φ n ω * ψ n ω | ℱ n] ω ∂μ :=
          (integral_condExp (ℱ.le n)).symm
        _ = _ := integral_congr_ae hpull
    have herr : F (n + 1) - a * F n =
        ∫ ω, φ n ω * (μ[ψ n | ℱ n] ω - a) ∂μ := by
      rw [hnext]
      change (∫ ω, φ n ω * μ[ψ n | ℱ n] ω ∂μ) - a * (∫ ω, φ n ω ∂μ) = _
      rw [← integral_const_mul, ← integral_sub hIc ((hφI n).const_mul a)]
      congr 1
      funext ω
      ring
    rw [herr]
    have hbound : ∀ᵐ ω ∂μ, ‖φ n ω * (μ[ψ n | ℱ n] ω - a)‖ ≤ D := by
      filter_upwards [hcond n] with ω hω
      rw [norm_mul, hφnorm n ω, one_mul]
      exact hω
    simpa using norm_integral_le_of_norm_le_const hbound
  have hfinal (n : ℕ) : ‖F n - a ^ n‖ ≤ (n : ℝ) * D := by
    induction n with
    | zero => simp [F, φ, S]
    | succ n ih =>
      calc
        _ = ‖(F (n + 1) - a * F n) + a * (F n - a ^ n)‖ := by
          congr 1
          rw [pow_succ']
          ring
        _ ≤ ‖F (n + 1) - a * F n‖ + ‖a * (F n - a ^ n)‖ := norm_add_le _ _
        _ ≤ D + 1 * ((n : ℝ) * D) := add_le_add (hstep n)
          (by rw [norm_mul]; exact mul_le_mul ha ih (norm_nonneg _) zero_le_one)
        _ = _ := by push_cast; ring
  exact hfinal N

end OptimizationDynamics
