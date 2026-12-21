/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Operator Exponential Calculus and Linear Time-Invariant State Trajectories

Shared foundation for controllability, observability, stabilizability, and LQR / Riccati control
on real Hilbert spaces `H`, `U`:

* `norm_exp_sub_one_sub_le`, `norm_exp_le`, `exp_smul_add`, `commute_exp_smul`
* `hasDerivAt_exp_smul`, `hasDerivAt_exp_smul_left`, `hasDerivAt_exp_neg_smul`, `exp_smul_adjoint`
* `hasDerivAt_exp_smul_apply`, `hasDerivAt_exp_neg_smul_apply`
* `ltiTrajectory`, `ltiTrajectory_eq_exp_mul`, `ltiTrajectory_hasDerivAt`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology ContinuousLinearMap InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section OperatorExponential

/-- Quadratic Taylor remainder bound for the exponential map in a complete normed `ℝ`-algebra:
`‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖`. -/
theorem norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hx_ball : x ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.expSeries_hasSum_exp_of_mem_ball' x hx_ball
  have htail : HasSum (fun n : ℕ ↦ ((Nat.factorial (n + 2) : ℝ)⁻¹) • x ^ (n + 2))
      (NormedSpace.exp x - ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • x ^ i) :=
    (hasSum_nat_add_iff' 2).mpr hsum
  have hinit : (∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • x ^ i) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hinit, ← sub_sub] at htail
  have hnorm_sum : Summable fun n : ℕ ↦ ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • x ^ (n + 2)‖ :=
    (summable_nat_add_iff 2).mpr (NormedSpace.norm_expSeries_summable_of_mem_ball' x hx_ball)
  have hle : ‖NormedSpace.exp x - 1 - x‖ ≤
      ∑' n : ℕ, ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • x ^ (n + 2)‖ := by
    rw [← htail.tsum_eq]
    exact norm_tsum_le_tsum_norm hnorm_sum
  have hreal_exp : HasSum (fun n : ℕ ↦ ‖x‖ ^ 2 * (‖x‖ ^ n / (Nat.factorial n : ℝ)))
      (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    have hball : ‖x‖ ∈ Metric.eball (0 : ℝ) (NormedSpace.expSeries ℝ ℝ).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
    have h := (Real.exp_eq_exp_ℝ ▸
      NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) ‖x‖ hball).mul_left (‖x‖ ^ 2)
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  refine hle.trans ((Summable.tsum_le_tsum ?_ hnorm_sum hreal_exp.summable).trans_eq
    hreal_exp.tsum_eq)
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ (n + 2) := norm_pow_le' x (Nat.succ_pos (n + 1))
  have hfac : (Nat.factorial (n + 2) : ℝ)⁻¹ ≤ (Nat.factorial n : ℝ)⁻¹ := by
    gcongr
    omega
  calc (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖x ^ (n + 2)‖
    _ ≤ (Nat.factorial n : ℝ)⁻¹ * ‖x‖ ^ (n + 2) :=
        mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
        rw [pow_add, div_eq_mul_inv]; ring

/-- Operator norm bound for `NormedSpace.exp` when `‖(1 : 𝔸)‖ ≤ 1`. -/
theorem norm_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hx_ball : x ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.expSeries_hasSum_exp_of_mem_ball' x hx_ball
  have hnorm_sum : Summable fun n : ℕ ↦ ‖((Nat.factorial n : ℝ)⁻¹) • x ^ n‖ :=
    NormedSpace.norm_expSeries_summable_of_mem_ball' x hx_ball
  have hreal : HasSum (fun n : ℕ ↦ ‖x‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖x‖) := by
    have hball : ‖x‖ ∈ Metric.eball (0 : ℝ) (NormedSpace.expSeries ℝ ℝ).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
    have h := Real.exp_eq_exp_ℝ ▸
      NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) ‖x‖ hball
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  refine (norm_tsum_le_tsum_norm hnorm_sum |>.trans_eq' (congrArg norm hsum.tsum_eq)).trans ?_
  refine (Summable.tsum_le_tsum ?_ hnorm_sum hreal.summable).trans_eq hreal.tsum_eq
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
  have hpow : ‖x ^ n‖ ≤ ‖x‖ ^ n := by
    cases n with
    | zero => simpa using h1
    | succ k => exact norm_pow_le' x (Nat.succ_pos k)
  exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Semigroup property for `t ↦ NormedSpace.exp (t • A)`. -/
theorem exp_smul_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (s t : ℝ) (A : 𝔸) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

/-- `NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1`. -/
theorem exp_smul_mul_exp_neg_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (t : ℝ) (A : 𝔸) :
    NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- `NormedSpace.exp (-t • A) * NormedSpace.exp (t • A) = 1`. -/
theorem exp_neg_smul_mul_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (t : ℝ) (A : 𝔸) :
    NormedSpace.exp (-t • A) * NormedSpace.exp (t • A) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- `A` commutes with `NormedSpace.exp (t • A)`. -/
theorem commute_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) (t : ℝ) : Commute A (NormedSpace.exp (t • A)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact ((Commute.refl A).smul_right t).exp_right

/-- Right-multiplicative derivative `(d/dt) exp (t • A) = exp (t • A) * A`. -/
theorem hasDerivAt_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun s : ℝ ↦
      ‖NormedSpace.exp (t • A)‖ * (‖A‖ ^ 2 * ‖s - t‖ * Real.exp (‖s - t‖ * ‖A‖)))
      (𝓝 t) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ ↦
        ‖NormedSpace.exp (t • A)‖ * (‖A‖ ^ 2 * ‖s - t‖ * Real.exp (‖s - t‖ * ‖A‖))) := by
      fun_prop
    simpa using hcont.tendsto t
  refine squeeze_zero (fun _ ↦ by positivity) (fun s ↦ ?_) hlim
  by_cases hst : s = t
  · subst hst; simp
  · have hpos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst)
    have hsplit : NormedSpace.exp (s • A) =
        NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A) := by
      rw [← exp_smul_add, add_sub_cancel]
    have hrem : NormedSpace.exp (s • A) - NormedSpace.exp (t • A) -
        (s - t) • (NormedSpace.exp (t • A) * A) =
        NormedSpace.exp (t • A) * (NormedSpace.exp ((s - t) • A) - 1 - (s - t) • A) := by
      rw [hsplit, mul_sub, mul_sub, mul_one, Algebra.mul_smul_comm]
    rw [hrem]
    calc ‖s - t‖⁻¹ *
          ‖NormedSpace.exp (t • A) * (NormedSpace.exp ((s - t) • A) - 1 - (s - t) • A)‖
      _ ≤ ‖s - t‖⁻¹ * (‖NormedSpace.exp (t • A)‖ *
            ‖NormedSpace.exp ((s - t) • A) - 1 - (s - t) • A‖) := by
          gcongr; exact norm_mul_le _ _
      _ ≤ ‖s - t‖⁻¹ * (‖NormedSpace.exp (t • A)‖ *
            (‖(s - t) • A‖ ^ 2 * Real.exp ‖(s - t) • A‖)) := by
          gcongr; exact norm_exp_sub_one_sub_le _
      _ = ‖NormedSpace.exp (t • A)‖ * (‖A‖ ^ 2 * ‖s - t‖ * Real.exp (‖s - t‖ * ‖A‖)) := by
          rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs (s - t)]
          field_simp [hpos.ne']

/-- Left-multiplicative derivative `(d/dt) exp (t • A) = A * exp (t • A)`. -/
theorem hasDerivAt_exp_smul_left {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  simpa only [(commute_exp_smul A t).eq] using hasDerivAt_exp_smul A t

/-- Derivative of `t ↦ NormedSpace.exp (-t • A)`. -/
theorem hasDerivAt_exp_neg_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A)) (-(NormedSpace.exp (-t • A) * A)) t := by
  have h := (hasDerivAt_exp_smul A (-t)).scomp t (hasDerivAt_id t).neg
  simpa [Function.comp_def, neg_smul] using h

/-- Continuity of `t ↦ NormedSpace.exp (t • A)`. -/
@[continuity, fun_prop]
theorem continuous_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Adjoint of the exponential semigroup:
`(NormedSpace.exp (t • A)).adjoint = NormedSpace.exp (t • A.adjoint)`. -/
theorem exp_smul_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (t : ℝ) :
    (NormedSpace.exp (t • A)).adjoint = NormedSpace.exp (t • A.adjoint) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  change star (NormedSpace.exp (t • A)) = NormedSpace.exp (t • star A)
  rw [NormedSpace.star_exp, star_smul, star_trivial]

/-- Derivative of `t ↦ NormedSpace.exp (t • A) x₀`. -/
theorem hasDerivAt_exp_smul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (x₀ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) x₀)
      (A (NormedSpace.exp (t • A) x₀)) t := by
  have h := (hasDerivAt_exp_smul_left A t).clm_apply (hasDerivAt_const t x₀)
  simpa [ContinuousLinearMap.toLinearMap_mul] using h

/-- Derivative of `t ↦ NormedSpace.exp (-t • A) x₀`. -/
theorem hasDerivAt_exp_neg_smul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (x₀ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A) x₀)
      (-(A (NormedSpace.exp (-t • A) x₀))) t := by
  have h := (hasDerivAt_exp_smul_apply A x₀ (-t)).scomp t (hasDerivAt_id t).neg
  simpa [Function.comp_def, neg_smul] using h

end OperatorExponential

section LTISystem

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Variation-of-constants state trajectory for the LTI system `x'(t) = A x(t) + B u(t)` with
`x(0) = x₀`:
`x(t) = exp (t • A) x₀ + ∫ s in 0..t, exp ((t - s) • A) (B (u s))`. -/
def ltiTrajectory (A : H →L[ℝ] H) (B : U →L[ℝ] H) (x₀ : H) (u : ℝ → U) (t : ℝ) : H :=
  NormedSpace.exp (t • A) x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (B (u s))

omit [CompleteSpace H] [CompleteSpace U] in
@[simp]
theorem ltiTrajectory_zero (A : H →L[ℝ] H) (B : U →L[ℝ] H) (x₀ : H) (u : ℝ → U) :
    ltiTrajectory A B x₀ u 0 = x₀ := by
  simp [ltiTrajectory]

omit [CompleteSpace U] in
/-- Factorization of `ltiTrajectory` via `exp (t • A)` for continuous controls `u`. -/
theorem ltiTrajectory_eq_exp_mul (A : H →L[ℝ] H) (B : U →L[ℝ] H) (x₀ : H)
    {u : ℝ → U} (hu : Continuous u) (t : ℝ) :
    ltiTrajectory A B x₀ u t =
      NormedSpace.exp (t • A) (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) (B (u s))) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (-s • A) (B (u s))) volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    exact ((continuous_exp_smul A).comp continuous_neg).clm_apply (B.continuous.comp hu)
  have hcomm := (NormedSpace.exp (t • A)).intervalIntegral_comp_comm hint
  have hsimp : (fun s : ℝ ↦ NormedSpace.exp (t • A) (NormedSpace.exp (-s • A) (B (u s)))) =
      (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) (B (u s))) := by
    funext s
    have hm : NormedSpace.exp (t • A) (NormedSpace.exp (-s • A) (B (u s))) =
        (NormedSpace.exp (t • A) * NormedSpace.exp (-s • A)) (B (u s)) := rfl
    rw [hm, ← exp_smul_add, ← sub_eq_add_neg]
  rw [map_add, ← hcomm, hsimp, ltiTrajectory]

omit [CompleteSpace U] in
/-- Every continuous control `u` produces an everywhere differentiable `ltiTrajectory` solving
`x'(t) = A x(t) + B u(t)`. -/
theorem ltiTrajectory_hasDerivAt (A : H →L[ℝ] H) (B : U →L[ℝ] H) (x₀ : H)
    {u : ℝ → U} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (ltiTrajectory A B x₀ u) (A (ltiTrajectory A B x₀ u t) + B (u t)) t := by
  have heq : ltiTrajectory A B x₀ u = fun r ↦
      NormedSpace.exp (r • A) (x₀ + ∫ s in (0 : ℝ)..r, NormedSpace.exp (-s • A) (B (u s))) :=
    funext (ltiTrajectory_eq_exp_mul A B x₀ hu)
  rw [heq]
  have hcont_all : Continuous (fun s : ℝ ↦ NormedSpace.exp (-s • A) (B (u s))) :=
    ((continuous_exp_smul A).comp continuous_neg).clm_apply (B.continuous.comp hu)
  have hint : ∀ a b, IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (-s • A) (B (u s))) volume a b :=
    fun a b ↦ hcont_all.intervalIntegrable a b
  have hI : HasDerivAt (fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, NormedSpace.exp (-s • A) (B (u s)))
      (NormedSpace.exp (-t • A) (B (u t))) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (hint 0 t)
      hcont_all.stronglyMeasurable.stronglyMeasurableAtFilter hcont_all.continuousAt
    simpa using hftc.const_add x₀
  have hprod := (hasDerivAt_exp_smul_left A t).clm_apply hI
  have hderiv_simp :
      (A * NormedSpace.exp (t • A))
          (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) (B (u s))) +
        NormedSpace.exp (t • A) (NormedSpace.exp (-t • A) (B (u t))) =
      A (NormedSpace.exp (t • A)
          (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) (B (u s)))) +
        B (u t) := by
    have h1 : (A * NormedSpace.exp (t • A))
        (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) (B (u s))) =
        A (NormedSpace.exp (t • A)
          (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) (B (u s)))) := rfl
    have h2 : NormedSpace.exp (t • A) (NormedSpace.exp (-t • A) (B (u t))) =
        (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) (B (u t)) := rfl
    rw [h1, h2, exp_smul_mul_exp_neg_smul]
    rfl
  simpa only [hderiv_simp] using hprod

end LTISystem

end OptimizationDynamics.OptimalControl
