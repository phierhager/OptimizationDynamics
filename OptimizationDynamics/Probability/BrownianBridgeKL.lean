/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Karhunen–Loève Expansions of Brownian Motion and Brownian Bridge

Formalizes the Mercer eigenstructure, exact `L²` energy traces, uniform `O(1/N)` truncation
bounds, and Ky Fan / Karhunen–Loève optimality for standard Brownian motion and the Brownian
bridge on `[0, 1]` ([karatzasshreve1991], Section 5.6; [kallenberg2021], Chapter 13;
Mercer 1909 — *note: `mercer1909` and `loeve1978` are not yet in `docs/references.bib`*):

1. **Brownian bridge Karhunen–Loève basis (`K_B(s, t) = min s t - s * t`):**
   - `bridgeEig k t := √2 * sin((k + 1) π t)`, `bridgeEigVal k := 1 / ((k + 1) π)²`.
   - `bridgeEig_orthonormal`: exact `∫₀¹ e_j(t) e_k(t) dt = δ_{jk}`.
   - `bridgeCov_eigenfunction`: exact Mercer eigenfunction identity
     `∫₀¹ K_B(s, t) e_k(t) dt = λ_k e_k(s)` for all `k : ℕ`, `s ∈ [0, 1]`.
   - `bridgeCov_trace_exact`: exact `∑' k, λ_k = 1 / 6 = ∫₀¹ K_B(t, t) dt`.
   - `bridgeKL_trace_tail_le` & `bridgeKL_pointwise_tail_le`: uniform `O(1/N)` truncation
     errors `≤ 1 / (π² N)` and `≤ 2 / (π² N)`.
2. **Standard Brownian motion Karhunen–Loève basis (`K_W(s, t) = min s t`):**
   - `bmEig k t := √2 * sin((k + ½) π t)`, `bmEigVal k := 1 / ((k + ½) π)²`.
   - `bmEig_orthonormal`: exact `∫₀¹ e_j(t) e_k(t) dt = δ_{jk}`.
   - `bmCov_eigenfunction`: exact Mercer eigenfunction identity
     `∫₀¹ K_W(s, t) e_k(t) dt = μ_k e_k(s)` for all `k : ℕ`, `s ∈ [0, 1]`.
   - `bmCov_trace_exact`: exact `∑' k, μ_k = 1 / 2 = ∫₀¹ K_W(t, t) dt`.
3. **Exact Karhunen–Loève / Ky Fan truncation optimality:**
   - `kl_topN_trace_optimal`: for any nonincreasing `λ ≥ 0` and any weights `c : ℕ → [0, 1]`
     with `∑ c_k = N`, `∑ λ_k c_k ≤ ∑_{k < N} λ_k`.
4. **Sharp contrast — Brownian bridge vs. Brownian motion vs. white noise:**
   - `bridge_vs_bm_variance_gap` (`Var(B_t) ≤ 1/4 < 1 = Var(W_1)` and `1/6 < 1/2`).
   - `white_noise_trace_diverges` (`¬ Summable (fun _ : ℕ ↦ (1 : ℝ))`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.BrownianBridgeKL

/-! ### Helper exact trigonometric integrals -/

private lemma integral_cos_mul_pi (m : ℤ) (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = 0 := by
  have hne : (m : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).const_mul ((m : ℝ) * Real.pi)).sin.div_const
      ((m : ℝ) * Real.pi)
    exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos ((m : ℝ) * Real.pi * t)).intervalIntegrable 0 1)]
  simp [Real.sin_int_mul_pi]

private lemma integral_sin_sin_nat {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : Real.sin ((a - b) * Real.pi) = 0) (h2 : Real.sin ((a + b) * Real.pi) = 0)
    (hne : a ≠ b) :
    ∫ t in (0 : ℝ)..1, 2 * (Real.sin (a * Real.pi * t) * Real.sin (b * Real.pi * t)) = 0 := by
  have hrew : (fun t : ℝ ↦ 2 * (Real.sin (a * Real.pi * t) * Real.sin (b * Real.pi * t))) =
      fun t : ℝ ↦ Real.cos ((a - b) * Real.pi * t) - Real.cos ((a + b) * Real.pi * t) := by
    ext t
    have hs1 : (a - b) * Real.pi * t = a * Real.pi * t - b * Real.pi * t := by ring
    have hs2 : (a + b) * Real.pi * t = a * Real.pi * t + b * Real.pi * t := by ring
    rw [hs1, hs2, Real.cos_sub, Real.cos_add]; ring
  rw [hrew, intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hsub_ne : (a - b) * Real.pi ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne) Real.pi_ne_zero
  have hadd_ne : (a + b) * Real.pi ≠ 0 :=
    mul_ne_zero (by linarith) Real.pi_ne_zero
  have hc : ∀ w : ℝ, w ≠ 0 →
      ∫ t in (0 : ℝ)..1, Real.cos (w * t) = Real.sin w / w := fun w hw ↦ by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ Real.sin (w * x) / w) (Real.cos (w * t)) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul w).sin.div_const w).congr_deriv
        (by dsimp only [id_eq]; field_simp [hw])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp
  rw [hc _ hsub_ne, hc _ hadd_ne, h1, h2]; simp

private lemma integral_two_sin_sq {a : ℝ} (ha : 0 < a) (h2 : Real.sin (2 * a * Real.pi) = 0) :
    ∫ t in (0 : ℝ)..1, 2 * (Real.sin (a * Real.pi * t) * Real.sin (a * Real.pi * t)) = 1 := by
  have hrew : (fun t : ℝ ↦ 2 * (Real.sin (a * Real.pi * t) * Real.sin (a * Real.pi * t))) =
      fun t : ℝ ↦ 1 - Real.cos (2 * a * Real.pi * t) := by
    ext t
    rw [show 2 * a * Real.pi * t = 2 * (a * Real.pi * t) by ring, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (a * Real.pi * t)]
  rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous _).intervalIntegrable 0 1), intervalIntegral.integral_const]
  have hw : 2 * a * Real.pi ≠ 0 := mul_ne_zero (by linarith) Real.pi_ne_zero
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.sin (2 * a * Real.pi * x) / (2 * a * Real.pi))
        (Real.cos (2 * a * Real.pi * t)) t := fun t _ ↦
    (((hasDerivAt_id t).const_mul (2 * a * Real.pi)).sin.div_const _).congr_deriv
      (by dsimp only [id_eq]; field_simp [hw])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  simp [h2]

/-- Exact antiderivative for `∫ t * sin(w * t) dt = -t * cos(w * t) / w + sin(w * t) / w²`. -/
private lemma hasDerivAt_mul_sin_antideriv {w : ℝ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun x ↦ -x * Real.cos (w * x) / w + Real.sin (w * x) / w ^ 2)
      (t * Real.sin (w * t)) t := by
  have h1 := ((hasDerivAt_id t).neg.mul ((hasDerivAt_id t).const_mul w).cos).div_const w
  have h2 := ((hasDerivAt_id t).const_mul w).sin.div_const (w ^ 2)
  exact (h1.add h2).congr_deriv (by dsimp only [id_eq, Pi.neg_apply]; field_simp [hw]; ring)

/-- Exact antiderivative identity for `∫ (1 - t) * sin(w * t) dt`. -/
private lemma hasDerivAt_one_sub_mul_sin_antideriv {w : ℝ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun x ↦ -(1 - x) * Real.cos (w * x) / w - Real.sin (w * x) / w ^ 2)
      ((1 - t) * Real.sin (w * t)) t := by
  have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).neg.mul
    ((hasDerivAt_id t).const_mul w).cos).div_const w
  have h2 := ((hasDerivAt_id t).const_mul w).sin.div_const (w ^ 2)
  exact (h1.sub h2).congr_deriv
    (by dsimp only [id_eq, Pi.neg_apply, Pi.sub_apply]; field_simp [hw]; ring)

/-! ### 1. Brownian bridge Karhunen–Loève basis & Mercer theorem -/

/-- Brownian bridge covariance kernel `K_B(s, t) = min s t - s * t`. -/
def bridgeCov (s t : ℝ) : ℝ := min s t - s * t

/-- Orthonormal Karhunen–Loève eigenfunctions of the Brownian bridge on `[0, 1]`. -/
def bridgeEig (k : ℕ) (t : ℝ) : ℝ := Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)

/-- Karhunen–Loève eigenvalues of the Brownian bridge: `λ_k = 1 / ((k + 1) π)²`. -/
def bridgeEigVal (k : ℕ) : ℝ := 1 / ((((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2)

/-- **Exact orthonormality** of the Brownian bridge eigenfunctions on `[0, 1]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Orthonormality of the Brownian bridge Karhunen–Loève basis)"
  (relation := adapted)]
theorem bridgeEig_orthonormal (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, bridgeEig j t * bridgeEig k t = if j = k then 1 else 0 := by
  have hrew : (fun t : ℝ ↦ bridgeEig j t * bridgeEig k t) =
      fun t : ℝ ↦ 2 * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)) := by
    ext t; unfold bridgeEig
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
          (Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
            Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)) := by ring
      _ = 2 * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
            Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t)) := by rw [h2]
  rw [hrew]
  by_cases h : j = k
  · subst h; rw [ite_eq_left rfl]
    refine integral_two_sin_sq (by positivity) ?_
    rw [show 2 * ((j + 1 : ℕ) : ℝ) * Real.pi = ((2 * (j + 1) : ℕ) : ℝ) * Real.pi by
      push_cast; ring]
    exact Real.sin_nat_mul_pi _
  · rw [ite_eq_right h]
    refine integral_sin_sin_nat (by positivity) (by positivity) ?_ ?_
      (fun heq ↦ h (by push_cast at heq; exact_mod_cast (by linarith : (j : ℝ) = (k : ℝ))))
    · rw [show (((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * Real.pi =
        ((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    · rw [show (((j + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) * Real.pi =
        ((j + k + 2 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _

/-- **Exact Mercer eigenfunction identity for the Brownian bridge:**
`∫₀¹ (min s t - s * t) * bridgeEig k t dt = bridgeEigVal k * bridgeEig k s`
for all `k : ℕ` and `s ∈ [0, 1]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Mercer eigenfunction identity for the Brownian bridge)" (relation := adapted)]
theorem bridgeCov_eigenfunction (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ t in (0 : ℝ)..1, bridgeCov s t * bridgeEig k t = bridgeEigVal k * bridgeEig k s := by
  set w : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) Real.pi_ne_zero
  have hsin_w : Real.sin w = 0 := by
    dsimp only [w]; exact Real.sin_nat_mul_pi (k + 1)
  have hsplit : ∫ t in (0 : ℝ)..1, bridgeCov s t * bridgeEig k t =
      (∫ t in (0 : ℝ)..s, bridgeCov s t * bridgeEig k t) +
      (∫ t in s..1, bridgeCov s t * bridgeEig k t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by unfold bridgeCov bridgeEig; fun_prop : Continuous _).intervalIntegrable 0 s)
      ((by unfold bridgeCov bridgeEig; fun_prop : Continuous _).intervalIntegrable s 1)).symm
  have hleft : ∫ t in (0 : ℝ)..s, bridgeCov s t * bridgeEig k t =
      Real.sqrt 2 * (1 - s) * (-s * Real.cos (w * s) / w + Real.sin (w * s) / w ^ 2) := by
    have hcongr : Set.EqOn (fun t ↦ bridgeCov s t * bridgeEig k t)
        (fun t ↦ Real.sqrt 2 * (1 - s) * (t * Real.sin (w * t))) (Set.uIcc 0 s) := fun t ht ↦ by
      rw [Set.uIcc_of_le hs0] at ht
      dsimp only; unfold bridgeCov bridgeEig
      rw [min_eq_right ht.2]; dsimp only [w]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_mul_sin_antideriv hw t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 s)]
    simp
  have hright : ∫ t in s..1, bridgeCov s t * bridgeEig k t =
      Real.sqrt 2 * s *
        ((-(1 - 1) * Real.cos (w * 1) / w - Real.sin (w * 1) / w ^ 2) -
         (-(1 - s) * Real.cos (w * s) / w - Real.sin (w * s) / w ^ 2)) := by
    have hcongr : Set.EqOn (fun t ↦ bridgeCov s t * bridgeEig k t)
        (fun t ↦ Real.sqrt 2 * s * ((1 - t) * Real.sin (w * t))) (Set.uIcc s 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le hs1] at ht
      dsimp only; unfold bridgeCov bridgeEig
      rw [min_eq_left ht.1]; dsimp only [w]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_one_sub_mul_sin_antideriv hw t)
        ((by fun_prop : Continuous _).intervalIntegrable s 1)]
  rw [hsplit, hleft, hright, mul_one, hsin_w]
  unfold bridgeEigVal bridgeEig
  change _ = (1 / w ^ 2) * (Real.sqrt 2 * Real.sin (w * s))
  field_simp [hw]; ring

/-- **Exact `L²` energy trace of the Brownian bridge:**
`∑' k, bridgeEigVal k = 1 / 6 = ∫₀¹ bridgeCov t t dt`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Exact 1/6 Karhunen–Loève trace of the Brownian bridge)" (relation := adapted)]
theorem bridgeCov_trace_exact :
    (∑' k : ℕ, bridgeEigVal k = 1 / 6) ∧
    (∫ t in (0 : ℝ)..1, bridgeCov t t = 1 / 6) := by
  have h1 : ∑' k : ℕ, bridgeEigVal k = 1 / 6 := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at hshift
    have hmul := hshift.mul_left (1 / Real.pi ^ 2)
    have heq : (fun k : ℕ ↦ 1 / Real.pi ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) = bridgeEigVal := by
      ext k; unfold bridgeEigVal; rw [mul_pow]; ring
    rw [heq] at hmul
    rw [hmul.tsum_eq]; field_simp [Real.pi_ne_zero]
  have h2 : ∫ t in (0 : ℝ)..1, bridgeCov t t = 1 / 6 := by
    have hrew : (fun t : ℝ ↦ bridgeCov t t) = fun t : ℝ ↦ t - t ^ 2 := by
      ext t; unfold bridgeCov; simp [sq]
    rw [hrew, intervalIntegral.integral_sub
      (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t ^ 2)
      (continuous_id.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
      integral_id, integral_pow]
    norm_num
  exact ⟨h1, h2⟩

/-- **Exact uniform `O(1/N)` Karhunen–Loève truncation bounds for the Brownian bridge:**
for every `N ≥ 1` and every `t ∈ [0, 1]`:
- `L²` trace tail: `∑' k, bridgeEigVal (k + N) ≤ 1 / (π² * N)`,
- pointwise variance tail: `∑' k, bridgeEigVal (k + N) * (bridgeEig (k + N) t)² ≤ 2 / (π² * N)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Uniform O(1/N) Karhunen–Loève truncation of the Brownian bridge)"
  (relation := adapted)]
theorem bridgeKL_uniform_tail_bound {N : ℕ} (hN : 0 < N) :
    (∑' k : ℕ, bridgeEigVal (k + N) ≤ 1 / (Real.pi ^ 2 * (N : ℝ))) ∧
    (∀ t : ℝ, ∑' k : ℕ, bridgeEigVal (k + N) * (bridgeEig (k + N) t) ^ 2 ≤
      2 / (Real.pi ^ 2 * (N : ℝ))) := by
  have hs_all : Summable bridgeEigVal := by
    have hshift := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable.mul_left (1 / Real.pi ^ 2)
    exact hshift.congr fun k ↦ by unfold bridgeEigVal; rw [mul_pow]; ring
  have hs_tail : Summable (fun k : ℕ ↦ bridgeEigVal (k + N)) :=
    (summable_nat_add_iff N).mpr hs_all
  have htrace : ∑' k : ℕ, bridgeEigVal (k + N) ≤ 1 / (Real.pi ^ 2 * (N : ℝ)) := by
    refine hs_tail.tsum_le_of_sum_range_le fun M ↦ ?_
    have htele : ∀ k : ℕ, 1 / ((k + N + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ) := fun k ↦ by
      have hp1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
      have hp2 : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ hp1.ne' hp2.ne', one_mul, mul_one,
        show ((k + N + 1 : ℕ) : ℝ) - ((k + N : ℕ) : ℝ) = 1 by push_cast; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by have : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith)
    have htsum_eq : ∑ k ∈ Finset.range M,
        (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
        1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc ∑ k ∈ Finset.range M, bridgeEigVal (k + N)
        = (1 / Real.pi ^ 2) * ∑ k ∈ Finset.range M, 1 / ((k + N + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          unfold bridgeEigVal; rw [mul_pow]; ring
      _ ≤ (1 / Real.pi ^ 2) * ∑ k ∈ Finset.range M,
            (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ htele k) (by positivity)
      _ = (1 / Real.pi ^ 2) * (1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ)) := by rw [htsum_eq]
      _ ≤ (1 / Real.pi ^ 2) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ 1 / ((M + N : ℕ) : ℝ) by positivity])
            (by positivity)
      _ = 1 / (Real.pi ^ 2 * (N : ℝ)) := by ring
  refine ⟨htrace, fun t ↦ ?_⟩
  have hpt : ∀ k : ℕ, bridgeEigVal (k + N) * (bridgeEig (k + N) t) ^ 2 ≤
      2 * bridgeEigVal (k + N) := fun k ↦ by
    have hsq : (bridgeEig (k + N) t) ^ 2 ≤ 2 := by
      unfold bridgeEig; rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h := Real.abs_sin_le_one (((k + N + 1 : ℕ) : ℝ) * Real.pi * t)
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hs; linarith
    have hnn : 0 ≤ bridgeEigVal (k + N) := by unfold bridgeEigVal; positivity
    nlinarith
  have hs_pt : Summable (fun k : ℕ ↦ bridgeEigVal (k + N) * (bridgeEig (k + N) t) ^ 2) :=
    (hs_tail.mul_left 2).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by unfold bridgeEigVal; positivity) (sq_nonneg _)) hpt
  calc ∑' k : ℕ, bridgeEigVal (k + N) * (bridgeEig (k + N) t) ^ 2
      ≤ ∑' k : ℕ, 2 * bridgeEigVal (k + N) := hs_pt.tsum_le_tsum hpt (hs_tail.mul_left 2)
    _ = 2 * ∑' k : ℕ, bridgeEigVal (k + N) := tsum_mul_left
    _ ≤ 2 * (1 / (Real.pi ^ 2 * (N : ℝ))) := mul_le_mul_of_nonneg_left htrace (by norm_num)
    _ = 2 / (Real.pi ^ 2 * (N : ℝ)) := by ring

/-! ### 2. Standard Brownian motion Karhunen–Loève basis & exact `1/2` trace -/

/-- Standard Brownian motion covariance kernel `K_W(s, t) = min s t`. -/
def bmCov (s t : ℝ) : ℝ := min s t

/-- Orthonormal Karhunen–Loève eigenfunctions of standard Brownian motion on `[0, 1]`. -/
def bmEig (k : ℕ) (t : ℝ) : ℝ := Real.sqrt 2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t)

/-- Karhunen–Loève eigenvalues of standard Brownian motion: `μ_k = 1 / ((k + ½) π)²`. -/
def bmEigVal (k : ℕ) : ℝ := 1 / ((((k : ℝ) + 1 / 2) * Real.pi) ^ 2)

/-- **Exact orthonormality** of standard Brownian motion eigenfunctions on `[0, 1]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Orthonormality of the Brownian motion Karhunen–Loève basis)"
  (relation := adapted)]
theorem bmEig_orthonormal (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, bmEig j t * bmEig k t = if j = k then 1 else 0 := by
  have hrew : (fun t : ℝ ↦ bmEig j t * bmEig k t) =
      fun t : ℝ ↦ 2 * (Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
        Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t)) := by
    ext t; unfold bmEig
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
            Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t)) := by ring
      _ = 2 * (Real.sin (((j : ℝ) + 1 / 2) * Real.pi * t) *
            Real.sin (((k : ℝ) + 1 / 2) * Real.pi * t)) := by rw [h2]
  rw [hrew]
  by_cases h : j = k
  · subst h; rw [ite_eq_left rfl]
    refine integral_two_sin_sq (by positivity) ?_
    rw [show 2 * ((j : ℝ) + 1 / 2) * Real.pi = ((2 * j + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring]
    exact Real.sin_nat_mul_pi _
  · rw [ite_eq_right h]
    refine integral_sin_sin_nat (by positivity) (by positivity) ?_ ?_
      (fun heq ↦ h (by exact_mod_cast (by linarith : (j : ℝ) = (k : ℝ))))
    · rw [show (((j : ℝ) + 1 / 2) - ((k : ℝ) + 1 / 2)) * Real.pi =
        ((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    · rw [show (((j : ℝ) + 1 / 2) + ((k : ℝ) + 1 / 2)) * Real.pi =
        ((j + k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _

/-- **Exact Mercer eigenfunction identity for standard Brownian motion:**
`∫₀¹ min(s, t) * bmEig k t dt = bmEigVal k * bmEig k s` for all `k : ℕ`, `s ∈ [0, 1]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Mercer eigenfunction identity for standard Brownian motion)"
  (relation := adapted)]
theorem bmCov_eigenfunction (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ t in (0 : ℝ)..1, bmCov s t * bmEig k t = bmEigVal k * bmEig k s := by
  set w : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have hw : w ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
  have hcos_w : Real.cos w = 0 := by
    dsimp only [w]
    rw [show ((k : ℝ) + 1 / 2) * Real.pi = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hsplit : ∫ t in (0 : ℝ)..1, bmCov s t * bmEig k t =
      (∫ t in (0 : ℝ)..s, bmCov s t * bmEig k t) +
      (∫ t in s..1, bmCov s t * bmEig k t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by unfold bmCov bmEig; fun_prop : Continuous _).intervalIntegrable 0 s)
      ((by unfold bmCov bmEig; fun_prop : Continuous _).intervalIntegrable s 1)).symm
  have hleft : ∫ t in (0 : ℝ)..s, bmCov s t * bmEig k t =
      Real.sqrt 2 * (-s * Real.cos (w * s) / w + Real.sin (w * s) / w ^ 2) := by
    have hcongr : Set.EqOn (fun t ↦ bmCov s t * bmEig k t)
        (fun t ↦ Real.sqrt 2 * (t * Real.sin (w * t))) (Set.uIcc 0 s) := fun t ht ↦ by
      rw [Set.uIcc_of_le hs0] at ht
      dsimp only; unfold bmCov bmEig; rw [min_eq_right ht.2]; dsimp only [w]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_mul_sin_antideriv hw t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 s)]
    simp
  have hright : ∫ t in s..1, bmCov s t * bmEig k t =
      Real.sqrt 2 * s * Real.cos (w * s) / w := by
    have hcongr : Set.EqOn (fun t ↦ bmCov s t * bmEig k t)
        (fun t ↦ Real.sqrt 2 * s * Real.sin (w * t)) (Set.uIcc s 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le hs1] at ht
      dsimp only; unfold bmCov bmEig; rw [min_eq_left ht.1]; dsimp only [w]; ring
    have hd : ∀ t ∈ Set.uIcc s 1,
        HasDerivAt (fun x ↦ -Real.cos (w * x) / w) (Real.sin (w * t)) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul w).cos.neg.div_const w).congr_deriv
        (by dsimp only [id_eq]; field_simp [hw])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable s 1)]
    rw [mul_one, hcos_w]; ring
  rw [hsplit, hleft, hright]
  unfold bmEigVal bmEig
  change _ = (1 / w ^ 2) * (Real.sqrt 2 * Real.sin (w * s))
  field_simp [hw]; ring

/-- **Exact `L²` energy trace of standard Brownian motion:**
`∑' k, bmEigVal k = 1 / 2 = ∫₀¹ bmCov t t dt`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Exact 1/2 Karhunen–Loève trace of standard Brownian motion)"
  (relation := adapted)]
theorem bmCov_trace_exact :
    (∑' k : ℕ, bmEigVal k = 1 / 2) ∧
    (∫ t in (0 : ℝ)..1, bmCov t t = 1 / 2) := by
  have h1 : ∑' k : ℕ, bmEigVal k = 1 / 2 := by
    have hz : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
    have heven : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
      have hm := hz.mul_left (1 / 4 : ℝ)
      convert hm using 1
      · ext k; push_cast; ring
      · ring
    have hodd : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
      have hsplit : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 +
          (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
        refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr ?_
        have hsum_pair : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, ((1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 +
              (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
            ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2 := fun N ↦ by
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ]; ring
        simp_rw [hsum_pair]
        have ht := (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mp hz
        exact ht.comp (tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n; omega) tendsto_id)
      have hsub := hsplit.sub heven
      convert hsub using 1
      · ext k; ring
      · ring
    have hbm := hodd.mul_left (4 / Real.pi ^ 2)
    have heq : (fun k : ℕ ↦ 4 / Real.pi ^ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)) = bmEigVal := by
      ext k; unfold bmEigVal
      rw [show ((k : ℝ) + 1 / 2) * Real.pi = ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2 by
        push_cast; ring]
      rw [div_pow, mul_pow]; field_simp [Real.pi_ne_zero]; norm_num
    rw [heq] at hbm
    rw [hbm.tsum_eq]; field_simp [Real.pi_ne_zero]; norm_num
  have h2 : ∫ t in (0 : ℝ)..1, bmCov t t = 1 / 2 := by
    have hrew : (fun t : ℝ ↦ bmCov t t) = fun t : ℝ ↦ t := by ext t; unfold bmCov; simp
    rw [hrew, integral_id]; norm_num
  exact ⟨h1, h2⟩

/-! ### 3. Exact Karhunen–Loève / Ky Fan truncation optimality -/

/-- **Karhunen–Loève / Ky Fan optimality theorem:**
For any nonincreasing nonnegative eigenvalue sequence `lam` and any weight sequence
`c : ℕ → [0, 1]` capturing total dimension `∑' k, c k = N`:
`∑' k, lam k * c k ≤ ∑ k ∈ Finset.range N, lam k`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 13 (Karhunen–Loève / Ky Fan optimality of top-N eigenmodes)" (relation := adapted)]
theorem kl_topN_trace_optimal {lam c : ℕ → ℝ} (N : ℕ)
    (hanti : Antitone lam) (hlam_nn : ∀ k, 0 ≤ lam k)
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (hs_c : Summable c) (hsum_c : ∑' k : ℕ, c k = (N : ℝ))
    (hs_lc : Summable (fun k ↦ lam k * c k)) :
    ∑' k : ℕ, lam k * c k ≤ ∑ k ∈ Finset.range N, lam k := by
  have hs_ctail : Summable (fun k ↦ c (k + N)) := (summable_nat_add_iff N).mpr hs_c
  have hs_lctail : Summable (fun k ↦ lam (k + N) * c (k + N)) :=
    (summable_nat_add_iff N).mpr hs_lc
  have htail_eq : ∑' k : ℕ, c (k + N) = ∑ k ∈ Finset.range N, (1 - c k) := by
    have h1 := hs_c.sum_add_tsum_nat_add N
    rw [hsum_c] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  have htail_bd : ∑' k : ℕ, lam (k + N) * c (k + N) ≤ lam N * ∑' k : ℕ, c (k + N) := by
    calc ∑' k : ℕ, lam (k + N) * c (k + N)
        ≤ ∑' k : ℕ, lam N * c (k + N) :=
          hs_lctail.tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_right (hanti (by omega)) (hc0 _))
            (hs_ctail.mul_left (lam N))
      _ = lam N * ∑' k : ℕ, c (k + N) := tsum_mul_left
  have hhead_bd : lam N * ∑ k ∈ Finset.range N, (1 - c k) ≤
      ∑ k ∈ Finset.range N, lam k * (1 - c k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_right (hanti (Finset.mem_range.mp hk).le) (by linarith [hc1 k])
  have hhead_eq : ∑ k ∈ Finset.range N, lam k * (1 - c k) =
      (∑ k ∈ Finset.range N, lam k) - ∑ k ∈ Finset.range N, lam k * c k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hs_lc.sum_add_tsum_nat_add N]
  rw [htail_eq] at htail_bd
  have := hlam_nn N
  linarith

/-! ### 4. Sharp contrast: Brownian bridge vs. Brownian motion vs. white noise -/

/-- Exact variance & trace contrast between Brownian bridge and standard Brownian motion. -/
theorem bridge_vs_bm_variance_gap :
    (∀ t : ℝ, bridgeCov t t ≤ 1 / 4) ∧
    (bridgeCov 0 0 = 0 ∧ bridgeCov 1 1 = 0) ∧
    (1 / 4 : ℝ) < bmCov 1 1 ∧
    (∑' k : ℕ, bridgeEigVal k < ∑' k : ℕ, bmEigVal k) := by
  refine ⟨fun t ↦ by unfold bridgeCov; simp; nlinarith [sq_nonneg (t - 1 / 2)],
    ⟨by unfold bridgeCov; simp, by unfold bridgeCov; simp⟩,
    by unfold bmCov; norm_num, ?_⟩
  rw [bridgeCov_trace_exact.1, bmCov_trace_exact.1]; norm_num

/-- White-noise trace diverges (`∑ 1 = +∞`), contrasting with finite KL traces `1/6` and `1/2`. -/
theorem white_noise_trace_diverges : ¬ Summable fun _ : ℕ ↦ (1 : ℝ) := fun h ↦ by
  have := h.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end OptimizationDynamics.Probability.BrownianBridgeKL
