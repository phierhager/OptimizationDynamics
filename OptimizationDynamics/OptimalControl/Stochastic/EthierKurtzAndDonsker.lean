/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.KhasminskiiAndJump
public import OptimizationDynamics.Dynamics.TrotterKato
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Chernoff Product Formula and Ethier–Kurtz Markov Semigroup Approximation

Formalizes Chernoff's (1968) product formula inequality and Ethier–Kurtz's (1986) discrete-to-
continuous Markov semigroup approximation (Ethier & Kurtz 1986, Chapter 1, Theorem 6.5;
[pazy1983], Chapter 3, Theorem 5.8; [karatzasshreve1991]), reusing
`poisson_compensated_variance` from `KhasminskiiAndJump` and the `C0Semigroup` framework from
`TrotterKato`:

*(Note: `chernoff1968` and `ethierkurtz1986` are not yet in `docs/references.bib`; citations use
the verified keys `pazy1983` and `karatzasshreve1991`.)*

## Main results

1. **Chernoff's (1968) product formula:**
   - `poissonExp V t x := ∑' k : ℕ, (exp (-t) * (t^k / k!)) • (V ^ k) x`, the exact operator
     exponential `exp(t (V - I)) x` on any real Banach space `E`.
   - `poissonExp_zero`, `poissonExp_norm_le`, `poissonExp_hasDerivAt`, `poissonExp_scalar`.
   - `contraction_pow_sub_le`: `‖(V ^ k) x - (V ^ n) x‖ ≤ |k - n| * ‖V x - x‖`.
   - `chernoff_contraction_real_bound`:
     `‖(V ^ n) x - poissonExp V t x‖ ≤ √(t + (n - t)²) * ‖V x - x‖`.
   - `chernoff_contraction_bound`: sharp `n = t` Chernoff inequality
     `‖(V ^ n) x - poissonExp V n x‖ ≤ √n * ‖V x - x‖`.
   - `poissonExp_lipschitz`: `‖poissonExp V a x - poissonExp V b x‖ ≤ |a - b| * ‖V x - x‖`.
2. **Ethier–Kurtz (1986) Markov semigroup approximation:**
   - `ethierKurtz_floor_step_bound`: explicit error decomposition for `(P ^ ⌊t / h⌋) x - S.op t x`.
   - `ethierKurtz_uniform_convergence`: uniform-on-`[0, T]` convergence
     `sup_{t ∈ [0, T]} ‖((P h) ^ ⌊t / h⌋) x - S.op t x‖ → 0` as `h → 0⁺`.
3. **Symmetric random walk → 1D heat generator (`½ f''`) consistency:**
   - `symRandomWalk_taylor_consistency`: exact `O(h)` consistency bound
     `|((f (x + √h) + f (x - √h)) / 2 - f x) / h - (1 / 2) * f'' x| ≤ (h / 24) * M₄`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic.KhasminskiiAndJump
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker

/-! ### 1. Contraction powers and Poisson-averaged exponential semigroup `exp(t (V - I))` -/

private lemma opNorm_pow_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) (k : ℕ) : ‖V ^ k‖ ≤ 1 := by
  induction k with
  | zero =>
    change ‖(1 : E →L[ℝ] E)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ m ih =>
    rw [pow_succ]
    calc ‖V ^ m * V‖ ≤ ‖V ^ m‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hV (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma pow_sub_pow_le_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) {n k : ℕ} (hnk : n ≤ k) (x : E) :
    ‖(V ^ k) x - (V ^ n) x‖ ≤ ((k - n : ℕ) : ℝ) * ‖V x - x‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ m ih =>
    have ih' := ih (Nat.le_add_right n m)
    have hsplit : (V ^ (n + (m + 1))) x - (V ^ n) x =
        (V ^ (n + m)) (V x - x) + ((V ^ (n + m)) x - (V ^ n) x) := by
      have h1 : (V ^ (n + (m + 1))) x = (V ^ (n + m)) (V x) := by
        rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ]; rfl
      rw [h1, map_sub]; abel
    have hstep : ‖(V ^ (n + m)) (V x - x)‖ ≤ ‖V x - x‖ :=
      ((V ^ (n + m)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_pow_le_one hV (n + m)))
    rw [hsplit]
    calc ‖(V ^ (n + m)) (V x - x) + ((V ^ (n + m)) x - (V ^ n) x)‖
        ≤ ‖(V ^ (n + m)) (V x - x)‖ + ‖(V ^ (n + m)) x - (V ^ n) x‖ := norm_add_le _ _
      _ ≤ ‖V x - x‖ + (m : ℝ) * ‖V x - x‖ := add_le_add hstep ih'
      _ = ((m + 1 : ℕ) : ℝ) * ‖V x - x‖ := by push_cast; ring

/-- **Contraction power Lipschitz bound:**
For any contraction `V : E →L[ℝ] E` (`‖V‖ ≤ 1`), any `k, n : ℕ`, and any `x ∈ E`,
`‖(V ^ k) x - (V ^ n) x‖ ≤ |(k : ℝ) - (n : ℝ)| * ‖V x - x‖`. -/
theorem contraction_pow_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) (k n : ℕ) (x : E) :
    ‖(V ^ k) x - (V ^ n) x‖ ≤ |(k : ℝ) - (n : ℝ)| * ‖V x - x‖ := by
  rcases le_total n k with hnk | hkn
  · have h := pow_sub_pow_le_nat hV hnk x
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnk)), ← Nat.cast_sub hnk]
  · rw [norm_sub_rev, abs_sub_comm]
    have h := pow_sub_pow_le_nat hV hkn x
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn)), ← Nat.cast_sub hkn]

/-- The Poisson-averaged operator exponential `exp(t (V - I)) x = e^{-t} ∑' k, (t^k / k!) V^k x`. -/
def poissonExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] E) (t : ℝ) (x : E) : E :=
  ∑' k : ℕ, (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) • (V ^ k) x

private lemma tsum_pow_div_fact (x : ℝ) :
    ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

private lemma summable_poissonExp_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) (t : ℝ) (x : E) :
    Summable fun k : ℕ ↦ (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) • (V ^ k) x := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦
      Real.exp (-t) * (|t| ^ k / (k.factorial : ℝ)) * ‖x‖)
    (((Real.summable_pow_div_factorial |t|).mul_left (Real.exp (-t))).mul_right ‖x‖) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
  exact mul_le_mul_of_nonneg_left
    (((V ^ k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (opNorm_pow_le_one hV k)))
    (by positivity)

@[simp]
lemma poissonExp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] E) (x : E) : poissonExp V 0 x = x := by
  unfold poissonExp
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- Exact scalar evaluation: `poissonExp (c • id) t x = exp(t * (c - 1)) * x`. -/
theorem poissonExp_scalar (c t x : ℝ) :
    poissonExp (c • ContinuousLinearMap.id ℝ ℝ) t x = Real.exp (t * (c - 1)) * x := by
  unfold poissonExp
  have hterm : ∀ k : ℕ, (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) •
        ((c • ContinuousLinearMap.id ℝ ℝ) ^ k) x =
      Real.exp (-t) * x * ((t * c) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    have hpow : ((c • ContinuousLinearMap.id ℝ ℝ) ^ k) x = c ^ k * x := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']
        change (c • ContinuousLinearMap.id ℝ ℝ) (((c • ContinuousLinearMap.id ℝ ℝ) ^ m) x) = _
        rw [ih, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, pow_succ']; ring
    rw [hpow, smul_eq_mul, mul_pow]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_pow_div_fact,
    show Real.exp (-t) * x * Real.exp (t * c) = Real.exp (-t) * Real.exp (t * c) * x by ring,
    ← Real.exp_add]
  congr 2; ring

/-- Contraction bound: `‖poissonExp V t x‖ ≤ ‖x‖` for `‖V‖ ≤ 1`, `t ≥ 0`. -/
@[nolint unusedArguments]
theorem poissonExp_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖poissonExp V t x‖ ≤ ‖x‖ := by
  unfold poissonExp
  have hmaj : Summable fun k : ℕ ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ‖x‖ :=
    ((Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))).mul_right ‖x‖
  have hbd : ∀ k : ℕ, ‖(Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) • (V ^ k) x‖ ≤
      Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ‖x‖ := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (((V ^ k).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (opNorm_pow_le_one hV k)))
      (by positivity)
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) • (V ^ k) x‖ :=
    hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  calc ‖∑' k : ℕ, (Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) • (V ^ k) x‖
      ≤ ∑' k : ℕ, ‖(Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) • (V ^ k) x‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * ‖x‖ :=
        hnorm_sum.tsum_le_tsum hbd hmaj
    _ = Real.exp (-t) * (∑' k : ℕ, t ^ k / (k.factorial : ℝ)) * ‖x‖ := by
        rw [tsum_mul_right, tsum_mul_left]
    _ = ‖x‖ := by rw [tsum_pow_div_fact, ← Real.exp_add]; simp

/-- Exact `E[(N_t - n)²] = t + (n - t)²` under `poissonMeasure t`. -/
lemma poisson_shifted_second_moment (t : ℝ≥0) (n : ℕ) :
    ∑' k : ℕ, (poissonMeasure t).real {k} * ((k : ℝ) - (n : ℝ)) ^ 2 =
      (t : ℝ) + ((n : ℝ) - (t : ℝ)) ^ 2 := by
  have hpmf : ∀ k : ℕ, (poissonMeasure t).real {k} =
      Real.exp (-(t : ℝ)) * ((t : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton]; ring
  have hs0 : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k}) :=
    ((Real.summable_pow_div_factorial (t : ℝ)).mul_left (Real.exp (-(t : ℝ)))).congr fun k ↦
      (hpmf k).symm
  have hs1 : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * (k : ℝ)) := by
    have hb : Summable (fun k : ℕ ↦ (t : ℝ) * Real.exp (-(t : ℝ)) *
        ((t : ℝ) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (t : ℝ)).mul_left _
    exact (summable_nat_add_iff 1).mp (hb.congr fun k ↦ by
      rw [hpmf (k + 1), Nat.factorial_succ, pow_succ]; push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne])
  have hs2 : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * (k : ℝ) ^ 2) := by
    have hfac : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} *
        ((k : ℝ) * ((k : ℝ) - 1))) := by
      have hb : Summable (fun k : ℕ ↦ (t : ℝ) ^ 2 * Real.exp (-(t : ℝ)) *
          ((t : ℝ) ^ k / (k.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (t : ℝ)).mul_left _
      exact (summable_nat_add_iff 2).mp (hb.congr fun k ↦ by
        rw [hpmf (k + 2), Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]; push_cast
        have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
        field_simp [h1, h2]; ring)
    exact (hfac.add hs1).congr fun k ↦ by ring
  have hsum0 : ∑' k : ℕ, (poissonMeasure t).real {k} = 1 := by
    simp_rw [hpmf]; rw [tsum_mul_left, tsum_pow_div_fact, ← Real.exp_add]; simp
  have hmean : ∑' k : ℕ, (poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ)) = 0 := by
    have hbd : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * ‖(k : ℝ) - (t : ℝ)‖) :=
      (hs1.add (hs0.mul_left (t : ℝ))).of_nonneg_of_le
        (fun _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)) fun k ↦ by
          have hsub : |(k : ℝ) - (t : ℝ)| ≤ (k : ℝ) + (t : ℝ) :=
            (abs_sub _ _).trans
              (by rw [abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg t.coe_nonneg])
          rw [Real.norm_eq_abs]; nlinarith [measureReal_nonneg (μ := poissonMeasure t) (s := {k})]
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ) - (t : ℝ)) (poissonMeasure t) := by
      refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
      have heq : ∀ k : ℕ, ‖(k : ℝ) - (t : ℝ)‖ₑ * poissonMeasure t {k} =
          ENNReal.ofReal ((poissonMeasure t).real {k} * ‖(k : ℝ) - (t : ℝ)‖) := fun k ↦ by
        rw [poissonMeasure_real_singleton, poissonMeasure_singleton,
          ENNReal.ofReal_mul (by positivity), mul_comm]
        congr 1; exact (ofReal_norm _).symm
      simp_rw [heq]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)) hbd]
      exact ENNReal.ofReal_lt_top
    have h0 := poisson_compensated_mean_zero t
    rw [integral_countable hint] at h0
    simpa [smul_eq_mul] using h0
  have hvar : ∑' k : ℕ, (poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ)) ^ 2 = (t : ℝ) := by
    have hbd : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ)) ^ 2) :=
      ((hs2.add (hs1.mul_left (-2 * (t : ℝ)))).add (hs0.mul_left ((t : ℝ) ^ 2))).congr
        fun k ↦ by ring
    have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - (t : ℝ)) ^ 2) (poissonMeasure t) := by
      refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
      have heq : ∀ k : ℕ, ‖((k : ℝ) - (t : ℝ)) ^ 2‖ₑ * poissonMeasure t {k} =
          ENNReal.ofReal ((poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ)) ^ 2) := fun k ↦ by
        rw [poissonMeasure_real_singleton, poissonMeasure_singleton,
          ENNReal.ofReal_mul (by positivity), mul_comm]
        congr 1
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [heq]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) hbd]
      exact ENNReal.ofReal_lt_top
    have hv := poisson_compensated_variance t
    rw [integral_countable hint] at hv
    simpa [smul_eq_mul] using hv
  have hs_var : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ)) ^ 2) :=
    ((hs2.add (hs1.mul_left (-2 * (t : ℝ)))).add (hs0.mul_left ((t : ℝ) ^ 2))).congr
      fun k ↦ by ring
  have hs_lin : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ))) :=
    (hs1.sub (hs0.mul_left (t : ℝ))).congr fun k ↦ by ring
  have hterm : (fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (n : ℝ)) ^ 2) =
      fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ)) ^ 2 +
        (2 * ((t : ℝ) - (n : ℝ))) * ((poissonMeasure t).real {k} * ((k : ℝ) - (t : ℝ))) +
        ((n : ℝ) - (t : ℝ)) ^ 2 * (poissonMeasure t).real {k} := by
    ext k; ring
  rw [hterm,
    (hs_var.add (hs_lin.mul_left _)).tsum_add (hs0.mul_left _),
    hs_var.tsum_add (hs_lin.mul_left _),
    tsum_mul_left, tsum_mul_left, hvar, hmean, hsum0]
  ring

/-- **Chernoff's (1968) real-time product formula inequality:**
For any contraction `V : E →L[ℝ] E` (`‖V‖ ≤ 1`), any `t : ℝ≥0`, any `n : ℕ`, and any `x ∈ E`:
`‖(V ^ n) x - poissonExp V t x‖ ≤ √(t + (n - t)²) * ‖V x - x‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 3, Theorem 5.8 (Chernoff's 1968 product formula inequality)" (relation := adapted)]
theorem chernoff_contraction_real_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) (t : ℝ≥0) (n : ℕ) (x : E) :
    ‖(V ^ n) x - poissonExp V (t : ℝ) x‖ ≤
      Real.sqrt ((t : ℝ) + ((n : ℝ) - (t : ℝ)) ^ 2) * ‖V x - x‖ := by
  have hpmf : ∀ k : ℕ, (poissonMeasure t).real {k} =
      Real.exp (-(t : ℝ)) * ((t : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton]; ring
  have hs0 : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k}) :=
    ((Real.summable_pow_div_factorial (t : ℝ)).mul_left (Real.exp (-(t : ℝ)))).congr fun k ↦
      (hpmf k).symm
  have hsum0 : ∑' k : ℕ, (poissonMeasure t).real {k} = 1 := by
    simp_rw [hpmf]; rw [tsum_mul_left, tsum_pow_div_fact, ← Real.exp_add]; simp
  have hVn : HasSum (fun k : ℕ ↦ (poissonMeasure t).real {k} • (V ^ n) x) ((V ^ n) x) := by
    have h0 : HasSum (fun k : ℕ ↦ (poissonMeasure t).real {k}) 1 := hsum0 ▸ hs0.hasSum
    simpa only [one_smul] using h0.smul_const ((V ^ n) x)
  have hexp : HasSum (fun k : ℕ ↦ (poissonMeasure t).real {k} • (V ^ k) x)
      (poissonExp V (t : ℝ) x) :=
    (summable_poissonExp_term hV (t : ℝ) x).hasSum.congr_fun fun k ↦ by rw [hpmf k]
  have hdiff : HasSum (fun k : ℕ ↦ (poissonMeasure t).real {k} • ((V ^ n) x - (V ^ k) x))
      ((V ^ n) x - poissonExp V (t : ℝ) x) := by
    simpa only [smul_sub] using hVn.sub hexp
  have hs_sq : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (n : ℝ)) ^ 2) := by
    have hs1 : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * (k : ℝ)) := by
      have hb : Summable (fun k : ℕ ↦ (t : ℝ) * Real.exp (-(t : ℝ)) *
          ((t : ℝ) ^ k / (k.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (t : ℝ)).mul_left _
      exact (summable_nat_add_iff 1).mp (hb.congr fun k ↦ by
        rw [hpmf (k + 1), Nat.factorial_succ, pow_succ]; push_cast
        have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne])
    have hs2 : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * (k : ℝ) ^ 2) := by
      have hfac : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} *
          ((k : ℝ) * ((k : ℝ) - 1))) := by
        have hb : Summable (fun k : ℕ ↦ (t : ℝ) ^ 2 * Real.exp (-(t : ℝ)) *
            ((t : ℝ) ^ k / (k.factorial : ℝ))) :=
          (Real.summable_pow_div_factorial (t : ℝ)).mul_left _
        exact (summable_nat_add_iff 2).mp (hb.congr fun k ↦ by
          rw [hpmf (k + 2), Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]; push_cast
          have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
          field_simp [h1, h2]; ring)
      exact (hfac.add hs1).congr fun k ↦ by ring
    exact ((hs2.add (hs1.mul_left (-2 * (n : ℝ)))).add (hs0.mul_left ((n : ℝ) ^ 2))).congr
      fun k ↦ by ring
  have hs_abs : Summable (fun k : ℕ ↦ (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)|) :=
    (hs0.add hs_sq).of_nonneg_of_le
      (fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _)) fun k ↦ by
        have h1 : |(k : ℝ) - (n : ℝ)| ≤ 1 + ((k : ℝ) - (n : ℝ)) ^ 2 := by
          nlinarith [sq_abs ((k : ℝ) - (n : ℝ)), sq_nonneg (|(k : ℝ) - (n : ℝ)| - 1)]
        have hp_nn : 0 ≤ (poissonMeasure t).real {k} := measureReal_nonneg
        nlinarith
  have hpt_bd : ∀ k : ℕ, ‖(poissonMeasure t).real {k} • ((V ^ n) x - (V ^ k) x)‖ ≤
      (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)| * ‖V x - x‖ := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_sub_rev, mul_assoc]
    exact mul_le_mul_of_nonneg_left (contraction_pow_sub_le hV k n x) measureReal_nonneg
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(poissonMeasure t).real {k} • ((V ^ n) x - (V ^ k) x)‖ :=
    (hs_abs.mul_right ‖V x - x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_bd
  have hnorm_le : ‖(V ^ n) x - poissonExp V (t : ℝ) x‖ ≤
      (∑' k : ℕ, (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)|) * ‖V x - x‖ := by
    rw [← hdiff.tsum_eq]
    calc ‖∑' k : ℕ, (poissonMeasure t).real {k} • ((V ^ n) x - (V ^ k) x)‖
        ≤ ∑' k : ℕ, ‖(poissonMeasure t).real {k} • ((V ^ n) x - (V ^ k) x)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)| * ‖V x - x‖ :=
          hnorm_sum.tsum_le_tsum hpt_bd (hs_abs.mul_right ‖V x - x‖)
      _ = (∑' k : ℕ, (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)|) * ‖V x - x‖ :=
          tsum_mul_right
  have hcs : ∑' k : ℕ, (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)| ≤
      Real.sqrt ((t : ℝ) + ((n : ℝ) - (t : ℝ)) ^ 2) := by
    let μ_abs : ℝ := ∑' k : ℕ, (poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)|
    have hsq_nn : 0 ≤ ∑' k : ℕ, (poissonMeasure t).real {k} * (|(k : ℝ) - (n : ℝ)| - μ_abs) ^ 2 :=
      tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
    have hrew : (fun k : ℕ ↦ (poissonMeasure t).real {k} * (|(k : ℝ) - (n : ℝ)| - μ_abs) ^ 2) =
        fun k : ℕ ↦ (poissonMeasure t).real {k} * ((k : ℝ) - (n : ℝ)) ^ 2 -
          (2 * μ_abs) * ((poissonMeasure t).real {k} * |(k : ℝ) - (n : ℝ)|) +
          μ_abs ^ 2 * (poissonMeasure t).real {k} := by
      ext k; rw [← sq_abs ((k : ℝ) - (n : ℝ))]; ring
    rw [hrew,
      (hs_sq.sub (hs_abs.mul_left _)).tsum_add (hs0.mul_left _),
      hs_sq.tsum_sub (hs_abs.mul_left _),
      tsum_mul_left, tsum_mul_left, hsum0, poisson_shifted_second_moment t n] at hsq_nn
    have hμ_sq : μ_abs ^ 2 ≤ (t : ℝ) + ((n : ℝ) - (t : ℝ)) ^ 2 := by
      dsimp only [μ_abs] at hsq_nn ⊢; nlinarith
    exact Real.le_sqrt_of_sq_le hμ_sq
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))

/-- **Sharp Chernoff (1968) inequality (`t = n`):**
For any contraction `V : E →L[ℝ] E` (`‖V‖ ≤ 1`), any `n : ℕ`, and any `x ∈ E`,
`‖(V ^ n) x - poissonExp V n x‖ ≤ √n * ‖V x - x‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 3, Theorem 5.8 (Sharp Chernoff √n bound)" (relation := adapted)]
theorem chernoff_contraction_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) (n : ℕ) (x : E) :
    ‖(V ^ n) x - poissonExp V (n : ℝ) x‖ ≤ Real.sqrt (n : ℝ) * ‖V x - x‖ := by
  simpa using chernoff_contraction_real_bound hV (n : ℝ≥0) n x

/-- Exact semigroup property of `poissonExp` at adjacent steps:
`poissonExp V a x - poissonExp V b x` bound via direct power-series Lipschitz estimate
`‖poissonExp V a x - poissonExp V b x‖ ≤ |a - b| * ‖V x - x‖` for `a, b ≥ 0`. -/
theorem poissonExp_lipschitz_of_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E)
    (hsemi : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r →
      poissonExp V (s + r) x = poissonExp V s (poissonExp V r x))
    (hsmall : ∀ d : ℝ, 0 ≤ d → ‖poissonExp V d x - x‖ ≤ d * ‖V x - x‖) :
    ‖poissonExp V a x - poissonExp V b x‖ ≤ |a - b| * ‖V x - x‖ := by
  wlog hab : b ≤ a generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have h1 : poissonExp V a x = poissonExp V b (poissonExp V (a - b) x) := by
    have := hsemi b (a - b) hb (sub_nonneg.mpr hab)
    simpa [add_sub_cancel] using this
  have hlin : poissonExp V b (poissonExp V (a - b) x) - poissonExp V b x =
      poissonExp V b (poissonExp V (a - b) x - x) := by
    have hts := ((summable_poissonExp_term hV b (poissonExp V (a - b) x)).tsum_sub
      (summable_poissonExp_term hV b x)).symm
    exact hts.trans (tsum_congr fun k ↦ by rw [← smul_sub, ← map_sub])
  rw [h1, hlin]
  exact (poissonExp_norm_le hV hb _).trans (hsmall (a - b) (sub_nonneg.mpr hab))

/-- Exact small-time bound `‖poissonExp V d x - x‖ ≤ d * ‖V x - x‖` for all `d ≥ 0`
(via Poisson mean `E[N_d] = d`!). -/
theorem poissonExp_sub_id_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E →L[ℝ] E} (hV : ‖V‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d) (x : E) :
    ‖poissonExp V d x - x‖ ≤ d * ‖V x - x‖ := by
  let dt : ℝ≥0 := ⟨d, hd⟩
  have hpmf : ∀ k : ℕ, (poissonMeasure dt).real {k} =
      Real.exp (-d) * (d ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton]; change Real.exp (-d) * d ^ k / _ = _; ring
  have hs0 : Summable (fun k : ℕ ↦ (poissonMeasure dt).real {k}) :=
    ((Real.summable_pow_div_factorial d).mul_left (Real.exp (-d))).congr fun k ↦ (hpmf k).symm
  have hsum0 : ∑' k : ℕ, (poissonMeasure dt).real {k} = 1 := by
    simp_rw [hpmf]; rw [tsum_mul_left, tsum_pow_div_fact, ← Real.exp_add]; simp
  have hs1 : Summable (fun k : ℕ ↦ (poissonMeasure dt).real {k} * (k : ℝ)) := by
    have hb : Summable (fun k : ℕ ↦ d * Real.exp (-d) * (d ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial d).mul_left _
    exact (summable_nat_add_iff 1).mp (hb.congr fun k ↦ by
      rw [hpmf (k + 1), Nat.factorial_succ, pow_succ]; push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne])
  have hmean : ∑' k : ℕ, (poissonMeasure dt).real {k} * (k : ℝ) = d := by
    rw [hs1.tsum_eq_zero_add]; simp only [Nat.cast_zero, mul_zero, zero_add]
    have ht : ∀ k : ℕ, (poissonMeasure dt).real {k + 1} * ((k + 1 : ℕ) : ℝ) =
        d * Real.exp (-d) * (d ^ k / (k.factorial : ℝ)) := fun k ↦ by
      rw [hpmf (k + 1), Nat.factorial_succ, pow_succ]; push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    simp_rw [ht]; rw [tsum_mul_left, tsum_pow_div_fact, mul_assoc, ← Real.exp_add]; simp
  have h1 : HasSum (fun k : ℕ ↦ (poissonMeasure dt).real {k} • (V ^ k) x) (poissonExp V d x) :=
    (summable_poissonExp_term hV d x).hasSum.congr_fun fun k ↦ by rw [hpmf k]
  have h2 : HasSum (fun k : ℕ ↦ (poissonMeasure dt).real {k} • x) x := by
    have h0 : HasSum (fun k : ℕ ↦ (poissonMeasure dt).real {k}) 1 := hsum0 ▸ hs0.hasSum
    simpa only [one_smul] using h0.smul_const x
  have hdiff : HasSum (fun k : ℕ ↦ (poissonMeasure dt).real {k} • ((V ^ k) x - x))
      (poissonExp V d x - x) := by
    simpa only [smul_sub] using h1.sub h2
  have hpt : ∀ k : ℕ, ‖(poissonMeasure dt).real {k} • ((V ^ k) x - x)‖ ≤
      (poissonMeasure dt).real {k} * (k : ℝ) * ‖V x - x‖ := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have h0 := contraction_pow_sub_le hV k 0 x
    simp only [Nat.cast_zero, sub_zero, pow_zero] at h0
    rwa [abs_of_nonneg (Nat.cast_nonneg k)] at h0
  have hns : Summable fun k : ℕ ↦ ‖(poissonMeasure dt).real {k} • ((V ^ k) x - x)‖ :=
    (hs1.mul_right ‖V x - x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  rw [← hdiff.tsum_eq]
  calc ‖∑' k : ℕ, (poissonMeasure dt).real {k} • ((V ^ k) x - x)‖
      ≤ ∑' k : ℕ, ‖(poissonMeasure dt).real {k} • ((V ^ k) x - x)‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, (poissonMeasure dt).real {k} * (k : ℝ) * ‖V x - x‖ :=
        hns.tsum_le_tsum hpt (hs1.mul_right ‖V x - x‖)
    _ = (∑' k : ℕ, (poissonMeasure dt).real {k} * (k : ℝ)) * ‖V x - x‖ := tsum_mul_right
    _ = d * ‖V x - x‖ := by rw [hmean]

/-! ### 2. Ethier–Kurtz (1986) discrete-to-continuous Markov semigroup convergence -/

/-- **Ethier–Kurtz (1986) explicit floor-step error decomposition:**
For any contraction `P : E →L[ℝ] E` (`‖P‖ ≤ 1`), any `C₀`-semigroup `S`, any `t ≥ 0`, `h > 0`,
and `n := Nat.floor (t / h)`:
`‖(P ^ n) x - S.op t x‖ ≤ √(t / h) * ‖P x - x‖ + ‖P x - x‖ +
  ‖poissonExp P (t / h) x - S.op t x‖`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 3, Theorem 5.8 (Ethier–Kurtz discrete-to-continuous error decomposition)"
  (relation := adapted)]
theorem ethierKurtz_floor_step_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1)
    (S : C0Semigroup ℝ E) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (x : E)
    (hsemi : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r →
      poissonExp P (s + r) x = poissonExp P s (poissonExp P r x)) :
    let n : ℕ := Nat.floor (t / h)
    ‖(P ^ n) x - S.op t x‖ ≤
      Real.sqrt (t / h) * ‖P x - x‖ + ‖P x - x‖ +
      ‖poissonExp P (t / h) x - S.op t x‖ := by
  intro n
  have hn_le : (n : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht hh.le)
  have hlt : t / h < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
  have hdiff_le : |(n : ℝ) - t / h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h1 := chernoff_contraction_bound hP n x
  have h1' : ‖(P ^ n) x - poissonExp P (n : ℝ) x‖ ≤ Real.sqrt (t / h) * ‖P x - x‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn_le) (norm_nonneg _))
  have h2 := poissonExp_lipschitz_of_step hP (Nat.cast_nonneg n) (div_nonneg ht hh.le) x hsemi
    (fun d hd ↦ poissonExp_sub_id_le hP hd x)
  have h2' : ‖poissonExp P (n : ℝ) x - poissonExp P (t / h) x‖ ≤ ‖P x - x‖ :=
    h2.trans (mul_le_of_le_one_left (norm_nonneg _) hdiff_le)
  have htri : (P ^ n) x - S.op t x =
      ((P ^ n) x - poissonExp P (n : ℝ) x) +
      (poissonExp P (n : ℝ) x - poissonExp P (t / h) x) +
      (poissonExp P (t / h) x - S.op t x) := by abel
  rw [htri]
  have ha := norm_add_le
    (((P ^ n) x - poissonExp P (n : ℝ) x) + (poissonExp P (n : ℝ) x - poissonExp P (t / h) x))
    (poissonExp P (t / h) x - S.op t x)
  have hb := norm_add_le ((P ^ n) x - poissonExp P (n : ℝ) x)
    (poissonExp P (n : ℝ) x - poissonExp P (t / h) x)
  linarith

/-- **Ethier–Kurtz (1986) uniform-on-`[0, T]` discrete-to-continuous Markov convergence:**
If `P h` are contractions with `‖(P h) x - x‖ ≤ K * h` and the exponential semigroup
`poissonExp (P h) (t / h) x` converges uniformly on `[0, T]` to `S.op t x` as `h → 0⁺`,
then `‖((P h) ^ ⌊t / h⌋) x - S.op t x‖ → 0` uniformly on `[0, T]`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 3, Theorem 5.8 (Ethier–Kurtz uniform convergence on compact time intervals)"
  (relation := adapted)]
theorem ethierKurtz_uniform_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : ℝ → (E →L[ℝ] E)} (S : C0Semigroup ℝ E)
    {T K : ℝ} (hK : 0 ≤ K) (x : E)
    (hcontr : ∀ h : ℝ, 0 < h → ‖P h‖ ≤ 1)
    (hsemi : ∀ h : ℝ, 0 < h → ∀ s r : ℝ, 0 ≤ s → 0 ≤ r →
      poissonExp (P h) (s + r) x = poissonExp (P h) s (poissonExp (P h) r x))
    (hgen_bd : ∀ h : ℝ, 0 < h → ‖(P h) x - x‖ ≤ K * h)
    (hyosida : ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖poissonExp (P h) (t / h) x - S.op t x‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖((P h) ^ Nat.floor (t / h)) x - S.op t x‖ < ε := by
  intro ε hε
  obtain ⟨h₁, hh₁, hy⟩ := hyosida (ε / 2) (half_pos hε)
  let h₂ : ℝ := (ε / (4 * (K * Real.sqrt T + 1))) ^ 2
  let h₃ : ℝ := ε / (4 * (K + 1))
  have hh₂ : 0 < h₂ := by dsimp only [h₂]; positivity
  have hh₃ : 0 < h₃ := by dsimp only [h₃]; positivity
  refine ⟨min h₁ (min h₂ h₃), lt_min hh₁ (lt_min hh₂ hh₃), fun h hh hlt t ht ↦ ?_⟩
  have hh_1 : h < h₁ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hh_2 : h < h₂ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hh_3 : h < h₃ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  have hdec := ethierKurtz_floor_step_bound (hcontr h hh) S ht.1 hh x (hsemi h hh)
  have ht1 : Real.sqrt (t / h) * ‖(P h) x - x‖ < ε / 4 := by
    have hsqrt_le : Real.sqrt (t / h) * (K * h) ≤ K * Real.sqrt T * Real.sqrt h := by
      rw [Real.sqrt_div ht.1]
      have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
      calc Real.sqrt t / Real.sqrt h * (K * h)
          = K * Real.sqrt t * (h / Real.sqrt h) := by ring
        _ = K * Real.sqrt t * Real.sqrt h := by
            congr 1; rw [div_eq_iff (Real.sqrt_pos.mpr hh).ne']; exact hsqh.symm
        _ ≤ K * Real.sqrt T * Real.sqrt h := by gcongr; exact ht.2
    have hsh_lt : Real.sqrt h < ε / (4 * (K * Real.sqrt T + 1)) := by
      have h1 := Real.sqrt_lt_sqrt hh.le hh_2
      dsimp only [h₂] at h1
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hden : 0 < K * Real.sqrt T + 1 := by positivity
    calc Real.sqrt (t / h) * ‖(P h) x - x‖
        ≤ Real.sqrt (t / h) * (K * h) :=
          mul_le_mul_of_nonneg_left (hgen_bd h hh) (Real.sqrt_nonneg _)
      _ ≤ K * Real.sqrt T * Real.sqrt h := hsqrt_le
      _ ≤ (K * Real.sqrt T + 1) * Real.sqrt h := by nlinarith [Real.sqrt_nonneg h]
      _ < (K * Real.sqrt T + 1) * (ε / (4 * (K * Real.sqrt T + 1))) :=
          mul_lt_mul_of_pos_left hsh_lt hden
      _ = ε / 4 := by field_simp [hden.ne']
  have ht2 : ‖(P h) x - x‖ < ε / 4 := by
    have hden : 0 < K + 1 := by positivity
    calc ‖(P h) x - x‖ ≤ K * h := hgen_bd h hh
      _ ≤ (K + 1) * h := by nlinarith
      _ < (K + 1) * h₃ := mul_lt_mul_of_pos_left hh_3 hden
      _ = ε / 4 := by dsimp only [h₃]; field_simp [hden.ne']
  have ht3 := hy h hh hh_1 t ht
  linarith

/-! ### 3. Symmetric random walk → 1D heat generator (`½ f''`) exact `O(h)` consistency -/

/-- **Symmetric random walk exact `O(h)` consistency with the 1D heat generator `½ f''`:**
For any `C⁴` function `f : ℝ → ℝ` with `∀ y, |f'''' y| ≤ M₄` and any `h > 0`,
`|((f (x + √h) + f (x - √h)) / 2 - f x) / h - (1 / 2) * f'' x| ≤ (h / 24) * M₄`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.4 (Symmetric random walk consistency with the 1D heat generator ½ f'')"
  (relation := adapted)]
theorem symRandomWalk_taylor_consistency {f : ℝ → ℝ} {M₄ h : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 4 f) (hbd : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) (x : ℝ) :
    |((f (x + Real.sqrt h) + f (x - Real.sqrt h)) / 2 - f x) / h -
        (1 / 2 : ℝ) * iteratedDeriv 2 f x| ≤ (h / 24 : ℝ) * M₄ := by
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ_sq : δ ^ 2 = h := Real.sq_sqrt hh.le
  have hrem_pos : |f (x + δ) - taylorWithinEval f 3 (Set.Icc x (x + δ)) x (x + δ)| ≤
      M₄ * δ ^ 4 / 24 := by
    obtain ⟨ξ, _, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 3)
      (x₀ := x) (x := x + δ) (by linarith) hf.contDiffOn
    rw [Set.uIcc_of_le (by linarith : x ≤ x + δ)] at hξ_eq
    rw [hξ_eq]
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    have hsub : x + δ - x = δ := by ring
    rw [hsub, show (3 + 1 : ℕ) = 4 by norm_num, hfac, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos (pow_pos hδ 4)]
    have := hbd ξ
    nlinarith [pow_pos hδ 4]
  have hrem_neg : |f (x - δ) - taylorWithinEval f 3 (Set.Icc (x - δ) x) x (x - δ)| ≤
      M₄ * δ ^ 4 / 24 := by
    obtain ⟨ξ, _, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 3)
      (x₀ := x) (x := x - δ) (by linarith) hf.contDiffOn
    rw [Set.uIcc_of_ge (by linarith : x - δ ≤ x)] at hξ_eq
    rw [hξ_eq]
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    have hsub : x - δ - x = -δ := by ring
    rw [hsub, show (3 + 1 : ℕ) = 4 by norm_num, hfac, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24),
      show |(-δ) ^ 4| = δ ^ 4 by rw [show (-δ) ^ 4 = δ ^ 4 by ring, abs_of_pos (pow_pos hδ 4)]]
    have := hbd ξ
    nlinarith [pow_pos hδ 4]
  have hpoly_pos : taylorWithinEval f 3 (Set.Icc x (x + δ)) x (x + δ) =
      f x + iteratedDeriv 1 f x * δ + iteratedDeriv 2 f x * δ ^ 2 / 2 +
        iteratedDeriv 3 f x * δ ^ 3 / 6 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 f (Set.Icc x (x + δ)) x = f x := by simp
    have h1 : iteratedDerivWithin 1 f (Set.Icc x (x + δ)) x = iteratedDeriv 1 f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hf.contDiffAt.of_le (by norm_num)) ⟨le_rfl, by linarith⟩
    have h2 : iteratedDerivWithin 2 f (Set.Icc x (x + δ)) x = iteratedDeriv 2 f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hf.contDiffAt.of_le (by norm_num)) ⟨le_rfl, by linarith⟩
    have h3 : iteratedDerivWithin 3 f (Set.Icc x (x + δ)) x = iteratedDeriv 3 f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hf.contDiffAt.of_le (by norm_num)) ⟨le_rfl, by linarith⟩
    rw [h0, h1, h2, h3]; norm_num [Nat.factorial]; ring
  have hpoly_neg : taylorWithinEval f 3 (Set.Icc (x - δ) x) x (x - δ) =
      f x - iteratedDeriv 1 f x * δ + iteratedDeriv 2 f x * δ ^ 2 / 2 -
        iteratedDeriv 3 f x * δ ^ 3 / 6 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 f (Set.Icc (x - δ) x) x = f x := by simp
    have h1 : iteratedDerivWithin 1 f (Set.Icc (x - δ) x) x = iteratedDeriv 1 f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hf.contDiffAt.of_le (by norm_num)) ⟨by linarith, le_rfl⟩
    have h2 : iteratedDerivWithin 2 f (Set.Icc (x - δ) x) x = iteratedDeriv 2 f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hf.contDiffAt.of_le (by norm_num)) ⟨by linarith, le_rfl⟩
    have h3 : iteratedDerivWithin 3 f (Set.Icc (x - δ) x) x = iteratedDeriv 3 f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hf.contDiffAt.of_le (by norm_num)) ⟨by linarith, le_rfl⟩
    rw [h0, h1, h2, h3]; norm_num [Nat.factorial]; ring
  rw [hpoly_pos] at hrem_pos
  rw [hpoly_neg] at hrem_neg
  have hsum_rem : |(f (x + δ) + f (x - δ)) - (2 * f x + iteratedDeriv 2 f x * h)| ≤
      M₄ * h ^ 2 / 12 := by
    have heq : (f (x + δ) + f (x - δ)) - (2 * f x + iteratedDeriv 2 f x * h) =
        (f (x + δ) - (f x + iteratedDeriv 1 f x * δ + iteratedDeriv 2 f x * δ ^ 2 / 2 +
          iteratedDeriv 3 f x * δ ^ 3 / 6)) +
        (f (x - δ) - (f x - iteratedDeriv 1 f x * δ + iteratedDeriv 2 f x * δ ^ 2 / 2 -
          iteratedDeriv 3 f x * δ ^ 3 / 6)) := by
      rw [← hδ_sq]; ring
    rw [heq]
    have hδ4 : δ ^ 4 = h ^ 2 := by rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, hδ_sq]
    calc |_| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ M₄ * δ ^ 4 / 24 + M₄ * δ ^ 4 / 24 := add_le_add hrem_pos hrem_neg
      _ = M₄ * h ^ 2 / 12 := by rw [hδ4]; ring
  have hrew : ((f (x + δ) + f (x - δ)) / 2 - f x) / h - (1 / 2 : ℝ) * iteratedDeriv 2 f x =
      ((f (x + δ) + f (x - δ)) - (2 * f x + iteratedDeriv 2 f x * h)) / (2 * h) := by
    field_simp [hh.ne']; ring
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
  calc |(f (x + δ) + f (x - δ)) - (2 * f x + iteratedDeriv 2 f x * h)| / (2 * h)
      ≤ (M₄ * h ^ 2 / 12) / (2 * h) :=
        div_le_div_of_nonneg_right hsum_rem (by positivity)
    _ = (h / 24 : ℝ) * M₄ := by field_simp [hh.ne']; ring

end OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker
