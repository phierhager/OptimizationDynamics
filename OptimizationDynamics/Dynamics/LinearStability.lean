/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import OptimizationDynamics.Meta.Provenance

/-! # Spectral-radius stability of actual linear iterations

Native Gelfand convergence gives a uniform geometric power bound at every positive
rate strictly above the spectral radius. In a complex Banach algebra, spectral
radius below one is equivalent to norm convergence of powers and to contraction of
some positive power. Applying this to continuous linear maps controls their actual
iterates uniformly over all initial states, including in infinite dimension.
-/

public section

open Filter Finset Topology
open scoped ENNReal

namespace OptimizationDynamics

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Uniform power bounds above the spectral radius.** Native Gelfand convergence
controls the tail, and a finite prefix supplies the multiplicative constant. The
operator norm itself need not be smaller than the requested rate. -/
@[main_result, folklore]
theorem spectral_power_bound (a : A) {q : NNReal} (hq : 0 < q)
    (hρ : spectralRadius ℂ a < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * (q : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
      (gt_mem_nhds hρ))
  let M := max N 1
  let C := 1 + ∑ i ∈ range M, ‖a ^ i‖ / (q : ℝ) ^ i
  have hsum : 0 ≤ ∑ i ∈ range M, ‖a ^ i‖ / (q : ℝ) ^ i :=
    sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (by positivity)
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, fun n ↦ ?_⟩
  have hqn : 0 < (q : ℝ) ^ n := pow_pos (by exact_mod_cast hq) n
  by_cases hn : n < M
  · have hsingle := single_le_sum
      (fun i (_ : i ∈ range M) ↦ div_nonneg (norm_nonneg (a ^ i))
        (show 0 ≤ (q : ℝ) ^ i by positivity)) (mem_range.mpr hn)
    have hratio : ‖a ^ n‖ / (q : ℝ) ^ n ≤ C := by
      dsimp only [C]
      linarith
    exact (div_le_iff₀ hqn).mp hratio
  · have hnM : M ≤ n := le_of_not_gt hn
    have hnN : N ≤ n := (le_max_left _ _).trans hnM
    have hnNat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hnM)
    have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnNat
    have hpow := (ENNReal.rpow_lt_rpow_iff hnReal).mpr (hN n hnN)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hnReal.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast, ← ENNReal.coe_pow, ENNReal.coe_lt_coe] at hpow
    have hnorm : ‖a ^ n‖ < (q : ℝ) ^ n := by exact_mod_cast hpow
    exact hnorm.le.trans (le_mul_of_one_le_left hqn.le hC)

/-- A positive power with norm below one forces the spectral radius below one. -/
@[folklore]
theorem spectral_radius_lt_one_of_power {a : A} {n : ℕ} (hn : 0 < n)
    (hpow : ‖a ^ n‖ < 1) : spectralRadius ℂ a < 1 := by
  have hnorm : (‖a ^ n‖₊ : ℝ≥0∞) < 1 := by exact_mod_cast hpow
  have hb : (spectralRadius ℂ a) ^ n < 1 :=
    ((spectrum.spectralRadius_pow_le (𝕜 := ℂ) a n hn.ne').trans
      (spectralRadius_le_nnnorm (a ^ n))).trans_lt hnorm
  by_contra hρ
  have hge : 1 ≤ spectralRadius ℂ a := le_of_not_gt hρ
  exact (not_lt_of_ge (one_le_pow₀ hge)) hb

/-- **Spectral-radius stability in a complex Banach algebra.** Spectral radius
below one is equivalent to norm convergence of the actual powers to zero. No
finite-dimensionality, diagonalization or bound below one on the original norm is assumed. -/
@[main_result, folklore]
theorem spectral_radius_stability (a : A) :
    spectralRadius ℂ a < 1 ↔ Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := by
  constructor
  · intro hρ
    obtain ⟨q, hρq, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
    have hq0 : 0 < q := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hρq)
    have hq1 : (q : ℝ) < 1 := by exact_mod_cast hq
    obtain ⟨C, hC, hb⟩ := spectral_power_bound a hq0 hρq
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n ↦ norm_nonneg _) hb
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq1).const_mul C)
  · intro htend
    have hsmall := htend.norm.eventually (gt_mem_nhds (show ‖(0 : A)‖ < 1 by simp))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
    exact spectral_radius_lt_one_of_power (n := max N 1) (by omega) (hN _ (le_max_left _ _))

/-- **Power contraction criterion for spectral stability.** A strict contraction
of one positive power is equivalent to spectral radius below one, even when the
original element has large norm. -/
@[main_result, folklore]
theorem spectral_radius_power_criterion (a : A) :
    spectralRadius ℂ a < 1 ↔ ∃ n : ℕ, 0 < n ∧ ‖a ^ n‖ < 1 := by
  constructor
  · intro hρ
    have htend := (spectral_radius_stability a).mp hρ
    have hsmall := htend.norm.eventually (gt_mem_nhds (show ‖(0 : A)‖ < 1 by simp))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
    exact ⟨max N 1, by omega, hN _ (le_max_left _ _)⟩
  · rintro ⟨n, hn, hpow⟩
    exact spectral_radius_lt_one_of_power hn hpow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Uniform geometric bounds on actual continuous-linear-map iterates at every
positive rate strictly above the original map's spectral radius. -/
@[folklore]
theorem linear_spectral_bound (T : E →L[ℂ] E) {q : NNReal} (hq : 0 < q)
    (hρ : spectralRadius ℂ T < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : E), ‖(T^[n]) x‖ ≤ C * (q : ℝ) ^ n * ‖x‖ := by
  obtain ⟨C, hC, hb⟩ := spectral_power_bound T hq hρ
  refine ⟨C, hC, fun n x ↦ ?_⟩
  rw [← FunLike.coe_pow_eq_iterate]
  exact ((T ^ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))

/-- **Uniform spectral stability of linear dynamics.** Spectral radius below one
is equivalent to one geometric estimate holding for every iterate and every initial
state of the actual linear iteration on a complex Banach space. -/
@[main_result, folklore]
theorem linear_spectral_stability (T : E →L[ℂ] E) :
    spectralRadius ℂ T < 1 ↔ ∃ (C : ℝ) (q : NNReal), 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ (n : ℕ) (x : E), ‖(T^[n]) x‖ ≤ C * (q : ℝ) ^ n * ‖x‖ := by
  constructor
  · intro hρ
    obtain ⟨q, hρq, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
    have hq0 : 0 < q := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hρq)
    obtain ⟨C, hC, hb⟩ := linear_spectral_bound T hq0 hρq
    exact ⟨C, q, hC, hq0, by exact_mod_cast hq, hb⟩
  · rintro ⟨C, q, hC, _, hq1, hb⟩
    apply (spectral_radius_stability T).mpr
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm (n : ℕ) : ‖T ^ n‖ ≤ C * (q : ℝ) ^ n := by
      apply (T ^ n).opNorm_le_bound (by positivity)
      intro x
      simpa only [FunLike.coe_pow_eq_iterate] using hb n x
    exact squeeze_zero (fun n ↦ norm_nonneg _) hnorm
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg (by exact_mod_cast hq1)).const_mul C)

/-- Spectrally stable linear iterations converge from every initial state. -/
theorem linear_iteration_tendsto_zero (T : E →L[ℂ] E) (hρ : spectralRadius ℂ T < 1) (x : E) :
    Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 0) := by
  have htend := (spectral_radius_stability T).mp hρ
  have heval := ((ContinuousLinearMap.apply ℂ E x).continuous.tendsto 0).comp htend
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    FunLike.coe_pow_eq_iterate, zero_apply] using heval

end OptimizationDynamics
