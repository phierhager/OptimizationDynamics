/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The inverse-square-root estimates and negative geometric witness are adapted from
PaperLib/Optimization/FirstOrder/DiscreteKLRate.lean, formal-papers commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026p]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: actual quartic objective and dual gradients, standard new-iterate relative error,
constructed critical limits, explicit scalar envelopes, and pinned Lean/mathlib.
-/

import OptimizationDynamics.Convergence.Descent.KLRate
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKLNorm
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# KL finite termination, nonlinear polynomial decay, and a negative rate witness

The absolute-value trajectory has a nonzero initial iterate and terminates. The quartic
trajectory has positive gaps at every iterate and actual limiting subgradients with the
standard preceding-step relative-error bound. Its inverse-square-root distance has the
predicted polynomial envelope and admits no geometric envelope.
-/

noncomputable section

open Filter Set Topology
open OptimizationDynamics OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.KLRate

private lemma norm_power_kl :
    SatisfiesSubdiffKLOn (fun r : ℝ ↦ (‖r‖ : EReal)) univ 0 3 (lojasiewiczProfile 1 0) := by
  refine ⟨isDesingularizingOn_lojasiewiczProfile (by norm_num) one_pos (by norm_num),
    fun r _ _ _ hr ξ hξ ↦ ?_⟩
  have hrpos : 0 < ‖r‖ := by simpa only [EReal.toReal_coe] using hr.1
  have hrne : r ≠ 0 := norm_pos_iff.mp hrpos
  simp only [EReal.toReal_coe, sub_zero]
  rw [deriv_lojasiewiczProfile (by norm_num) hrpos]
  simpa only [neg_zero, Real.rpow_zero, mul_one, one_mul] using
    one_le_norm_of_mem_limitingSubdiff_norm hrne hξ

private def abrupt (n : ℕ) : ℝ := if n = 0 then 2 else if n = 1 then 1 else 0
private def abruptGrad (n : ℕ) : StrongDual ℝ ℝ :=
  if n ≤ 1 then ContinuousLinearMap.id ℝ ℝ else 0

private lemma id_mem_norm {r : ℝ} (hr : 0 ≤ r) :
    ContinuousLinearMap.id ℝ ℝ ∈ limitingSubdiff (fun t : ℝ ↦ (‖t‖ : EReal)) r := by
  apply frechetSubdiff_subset_limitingSubdiff
  apply mem_frechetSubdiff_of_subgradient (f := fun t : ℝ ↦ (‖t‖ : EReal))
    (by exact EReal.coe_ne_bot _) (by exact EReal.coe_ne_top _)
  intro t
  simp only [EReal.toReal_coe, Real.norm_of_nonneg hr, ContinuousLinearMap.id_apply,
    EReal.coe_le_coe_iff]
  linarith [Real.le_norm_self t]

private lemma abrupt_mem (n : ℕ) :
    abruptGrad n ∈ limitingSubdiff (fun r : ℝ ↦ (‖r‖ : EReal)) (abrupt n) := by
  rcases n with _ | (_ | n)
  · simpa only [abruptGrad, abrupt, Nat.zero_le, ite_true] using
      id_mem_norm (by norm_num : (0 : ℝ) ≤ 2)
  · simpa [abruptGrad, abrupt] using id_mem_norm (by norm_num : (0 : ℝ) ≤ 1)
  · change abruptGrad (n + 2) ∈ limitingSubdiff (fun r : ℝ ↦ (‖r‖ : EReal)) (abrupt (n + 2))
    rw [show abruptGrad (n + 2) = 0 by simp [abruptGrad],
      show abrupt (n + 2) = 0 by simp [abrupt], limitingSubdiff_norm_zero]
    simp

private lemma abrupt_lim : Tendsto abrupt atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
    simp [abrupt, show n ≠ 0 by omega, show n ≠ 1 by omega])

example : abrupt 0 ≠ 0 ∧ 0 < abrupt 1 ∧ ∃ N, ∀ n, abrupt (N + n) = 0 := by
  refine ⟨by norm_num [abrupt], by norm_num [abrupt], ?_⟩
  obtain ⟨_, z, hz, _, _, hfinite, _, _⟩ :=
    subdiffKL_critical_rate_trichotomy_of_local_compact
      (φ := fun r : ℝ ↦ (‖r‖ : EReal)) (C := {0}) (c := 0) (θ := 0)
      (a := 1) (b := 1) (x := abrupt) (ξ := abruptGrad)
      isCompact_singleton (singleton_nonempty 0)
      (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; simp) (by norm_num)
      (fun _ _ ↦ ⟨univ, univ_mem, 3, 1, one_pos, norm_power_kl⟩)
      one_pos one_pos abrupt_mem
      (fun n ↦ by rcases n with _ | (_ | n) <;> norm_num [abrupt, Real.dist_eq])
      (fun n ↦ by rcases n with _ | (_ | n) <;> norm_num [abruptGrad, abrupt,
        ContinuousLinearMap.norm_id, Real.dist_eq])
      (by simpa only [Metric.infDist_singleton, dist_zero_right, norm_zero] using abrupt_lim.norm)
      (by simpa only [EReal.toReal_coe, norm_zero] using abrupt_lim.norm)
  simpa only [mem_singleton_iff.mp hz] using hfinite rfl

private def quartic (r : ℝ) : EReal := (r ^ 4 : ℝ)
private def quarticGrad (r : ℝ) : StrongDual ℝ ℝ := (4 * r ^ 3) • ContinuousLinearMap.id ℝ ℝ

private lemma quartic_strict_derivative (r : ℝ) :
    HasStrictFDerivAt (fun t : ℝ ↦ t ^ 4) (quarticGrad r) r := by
  convert! ((hasStrictDerivAt_id r).pow 4).hasStrictFDerivAt using 1
  ext
  simp [quarticGrad]

private lemma quartic_mem (r : ℝ) : quarticGrad r ∈ limitingSubdiff quartic r := by
  apply frechetSubdiff_subset_limitingSubdiff
  apply mem_frechetSubdiff_of_subgradient (f := quartic)
    (by exact EReal.coe_ne_bot _) (by exact EReal.coe_ne_top _)
  intro t
  simp only [quartic, EReal.toReal_coe, quarticGrad, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, EReal.coe_le_coe_iff]
  have h := mul_nonneg (sq_nonneg (t - r))
    (add_nonneg (sq_nonneg (t + r)) (mul_nonneg zero_le_two (sq_nonneg r)))
  nlinarith only [h]

private lemma quartic_power_kl :
    SatisfiesSubdiffKLOn quartic univ 0 1 (lojasiewiczProfile 1 (3 / 4)) := by
  refine ⟨isDesingularizingOn_lojasiewiczProfile one_pos one_pos (by norm_num),
    fun r _ _ _ hr ξ hξ ↦ ?_⟩
  have hξcl := limitingSubdiff_coe_subset_clarkeSubdiff (fun t : ℝ ↦ t ^ 4) r hξ
  rw [(quartic_strict_derivative r).clarkeSubdiff_eq_singleton, mem_singleton_iff] at hξcl
  subst ξ
  have hrpos : 0 < r ^ 4 := by simpa only [quartic, EReal.toReal_coe] using hr.1
  have hrne : r ≠ 0 := by rintro rfl; norm_num at hrpos
  have habs : |r| ^ 4 = r ^ 4 := by
    calc |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
      _ = (r ^ 2) ^ 2 := by rw [sq_abs]
      _ = r ^ 4 := by ring
  have hp : (r ^ 4 : ℝ) ^ (3 / 4 : ℝ) = |r| ^ 3 := by
    rw [← habs, ← Real.rpow_natCast_mul (abs_nonneg r) 4 (3 / 4)]
    norm_num
  simp only [quartic, EReal.toReal_coe, sub_zero]
  rw [deriv_lojasiewiczProfile (by norm_num) hrpos, one_mul,
    Real.rpow_neg hrpos.le, hp]
  simp only [quarticGrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), ContinuousLinearMap.norm_id, mul_one]
  field_simp [abs_ne_zero.mpr hrne]
  norm_num

private def s (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)
private def polyIter (n : ℕ) : ℝ := (s n)⁻¹

private lemma s_pos (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (by positivity)
private lemma poly_pos (n : ℕ) : 0 < polyIter n := inv_pos.mpr (s_pos n)

private lemma s_step (n : ℕ) : s n ≤ s (n + 1) := by
  apply Real.sqrt_le_sqrt
  push_cast
  linarith

private lemma poly_step (n : ℕ) : polyIter (n + 1) ≤ polyIter n :=
  inv_anti₀ (s_pos n) (s_step n)

private lemma poly_lim : Tendsto polyIter atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma step_formula (n : ℕ) : dist (polyIter n) (polyIter (n + 1)) =
    (s n * s (n + 1) * (s (n + 1) + s n))⁻¹ := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (poly_step n))]
  change (s n)⁻¹ - (s (n + 1))⁻¹ = _
  have hsq : s (n + 1) ^ 2 - s n ^ 2 = 1 := by
    dsimp [s]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hdiff : s (n + 1) - s n = (s (n + 1) + s n)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by nlinarith only [hsq])
  field_simp [(s_pos n).ne', (s_pos (n + 1)).ne']
  rw [hdiff]
  field_simp [(add_pos (s_pos (n + 1)) (s_pos n)).ne']

private lemma step_upper (n : ℕ) :
    dist (polyIter n) (polyIter (n + 1)) ≤ polyIter n ^ 3 := by
  rw [step_formula]
  have hden : s n ^ 3 ≤ s n * s (n + 1) * (s (n + 1) + s n) := by
    have h := mul_le_mul_of_nonneg_left (s_step n) (sq_nonneg (s n))
    have hpos := mul_nonneg (s_pos n).le (sq_nonneg (s (n + 1)))
    nlinarith only [h, hpos]
  simpa only [polyIter, inv_pow] using inv_anti₀ (pow_pos (s_pos n) 3) hden

private lemma step_lower (n : ℕ) : polyIter n ^ 3 / 6 ≤
    dist (polyIter n) (polyIter (n + 1)) := by
  have hdouble : s (n + 1) ≤ 2 * s n := by
    calc s (n + 1) ≤ Real.sqrt (4 * ((n : ℝ) + 1)) := by
          apply Real.sqrt_le_sqrt
          push_cast
          linarith
      _ = 2 * s n := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]
        rfl
  have hden : s n * s (n + 1) * (s (n + 1) + s n) ≤ 6 * s n ^ 3 := by
    have hsq := pow_le_pow_left₀ (s_pos (n + 1)).le hdouble 2
    have hmul := mul_le_mul_of_nonneg_left hdouble (s_pos n).le
    have h := mul_le_mul_of_nonneg_left
      (show s (n + 1) ^ 2 + s n * s (n + 1) ≤ 6 * s n ^ 2 by nlinarith only [hsq, hmul])
      (s_pos n).le
    nlinarith only [h]
  rw [step_formula]
  calc polyIter n ^ 3 / 6 = (6 * s n ^ 3)⁻¹ := by
        dsimp [polyIter]
        field_simp
    _ ≤ _ := inv_anti₀ (mul_pos (mul_pos (s_pos n) (s_pos (n + 1)))
      (add_pos (s_pos (n + 1)) (s_pos n))) hden

private lemma quartic_decrease (n : ℕ) :
    (1 : ℝ) * dist (polyIter n) (polyIter (n + 1)) ^ 2 ≤
      (quartic (polyIter n)).toReal - (quartic (polyIter (n + 1))).toReal := by
  have hdiff := sub_nonneg.mpr (poly_step n)
  have hd := step_upper n
  simp only [Real.dist_eq, abs_of_nonneg hdiff] at hd
  have h := mul_le_mul_of_nonneg_left hd hdiff
  have hrem := mul_nonneg (mul_nonneg (poly_pos (n + 1)).le hdiff)
    (add_nonneg (add_nonneg (sq_nonneg (polyIter n))
      (mul_nonneg (poly_pos n).le (poly_pos (n + 1)).le)) (sq_nonneg (polyIter (n + 1))))
  simp only [quartic, EReal.toReal_coe, one_mul, Real.dist_eq, abs_of_nonneg hdiff]
  nlinarith only [h, hrem]

private lemma quartic_relative_error (n : ℕ) :
    ‖quarticGrad (polyIter (n + 1))‖ ≤ 24 * dist (polyIter n) (polyIter (n + 1)) := by
  have hpow := pow_le_pow_left₀ (poly_pos (n + 1)).le (poly_step n) 3
  simp only [quarticGrad, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
  rw [abs_of_pos (mul_pos (by norm_num) (pow_pos (poly_pos (n + 1)) 3))]
  nlinarith [step_lower n]

-- A quartic with genuine nonterminating positive-gap descent and actual subgradients.
example : (∀ n, polyIter n ≠ 0) ∧ (0 : StrongDual ℝ ℝ) ∈ limitingSubdiff quartic 0 ∧
    ∃ K > (0 : ℝ), ∃ N, ∀ n,
      dist (polyIter (N + n)) 0 ≤ K * ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  refine ⟨fun n ↦ (poly_pos n).ne', ?_⟩
  obtain ⟨_, z, hz, _, hcrit, _, _, hpoly⟩ :=
    subdiffKL_critical_rate_trichotomy_of_local_compact (φ := quartic) (C := {0}) (c := 0)
      (a := 1) (b := 24) (θ := 3 / 4) (ξ := fun n ↦ quarticGrad (polyIter n))
      isCompact_singleton (singleton_nonempty 0)
      (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; norm_num [quartic]) (by norm_num)
      (fun _ _ ↦ ⟨univ, univ_mem, 1, 1, one_pos, quartic_power_kl⟩)
      one_pos (by norm_num) (fun n ↦ quartic_mem (polyIter n))
      quartic_decrease quartic_relative_error
      (by simpa only [Metric.infDist_singleton, dist_zero_right, norm_zero] using poly_lim.norm)
      (by simpa only [quartic, EReal.toReal_coe, zero_pow (by norm_num : (4 : ℕ) ≠ 0)]
        using poly_lim.pow 4)
  refine ⟨by simpa only [mem_singleton_iff.mp hz] using hcrit, ?_⟩
  simpa only [mem_singleton_iff.mp hz,
    show -((1 - (3 / 4 : ℝ)) / (2 * (3 / 4) - 1)) = (-1 / 2 : ℝ) by norm_num]
    using hpoly (by norm_num)

private lemma polyIter_eq_rpow (n : ℕ) :
    polyIter n = ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  dsimp [polyIter, s]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

private lemma no_absolute_geometric_bound :
    ¬ ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ N,
      ∀ k ≥ N, dist (polyIter k) 0 ≤ C * μ ^ k := by
  simp only [polyIter_eq_rpow]
  rintro ⟨μ, hμ, C, hC, k₀, hk₀⟩
  let δ : ℝ := μ⁻¹ - 1
  have hδ_pos : 0 < δ := sub_pos.2 (one_lt_inv₀ hμ.1 |>.2 hμ.2)
  have hμ_inv : 1 + δ = μ⁻¹ := by dsimp [δ]; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C ^ 2 / δ ^ 2 + 2)
  let k : ℕ := max (max k₀ M) 1
  have hk0 : k₀ ≤ k := (le_max_left k₀ M).trans (le_max_left _ 1)
  have hkM : M ≤ k := (le_max_right k₀ M).trans (le_max_left _ 1)
  have hk1 : 1 ≤ k := le_max_right _ 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hbern : (k : ℝ) * δ ≤ (μ ^ k)⁻¹ := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
    rw [hμ_inv, inv_pow] at h1
    linarith
  have hμk_le : μ ^ k ≤ ((k : ℝ) * δ)⁻¹ :=
    (le_inv_comm₀ (mul_pos hk_pos hδ_pos) (pow_pos hμ.1 k)).1 hbern
  have hbound := hk₀ k hk0
  have hk_cast : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrpow_pos : 0 < ((k : ℝ) + 1) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hk_cast _
  rw [Real.dist_eq, sub_zero, abs_of_pos hrpow_pos,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hk_cast.le,
    ← Real.sqrt_eq_rpow] at hbound
  have hsqrt_inv : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ C * ((k : ℝ) * δ)⁻¹ :=
    hbound.trans (mul_le_mul_of_nonneg_left hμk_le hC.le)
  have hcross : (k : ℝ) * δ ≤ C * Real.sqrt ((k : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_inv (mul_pos hk_pos hδ_pos).le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.2 hk_cast).le
    have hne1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hk_cast).ne'
    have hne2 : (k : ℝ) * δ ≠ 0 := (mul_pos hk_pos hδ_pos).ne'
    field_simp [hne1, hne2] at h2
    linarith
  have hsq' : (k : ℝ) ^ 2 * δ ^ 2 ≤ C ^ 2 * ((k : ℝ) + 1) := by
    have hsqrt_sq : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk_cast.le
    calc (k : ℝ) ^ 2 * δ ^ 2 ≤ (C * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (mul_pos hk_pos hδ_pos).le hcross 2
      _ = C ^ 2 * ((k : ℝ) + 1) := by rw [mul_pow, hsqrt_sq]
  have hk_gt : 2 * C ^ 2 / δ ^ 2 + 2 < (k : ℝ) :=
    hM.trans_le (Nat.cast_le.2 hkM)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : (0 : ℝ) ≤ 2 * C ^ 2 / δ ^ 2 := by positivity
    linarith
  have hk_div : 2 * C ^ 2 / δ ^ 2 < (k : ℝ) := by linarith
  have hk_mul : 2 * C ^ 2 < (k : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).1 hk_div
  have hbig : C ^ 2 * ((k : ℝ) + 1) < (k : ℝ) ^ 2 * δ ^ 2 := by
    have h1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    calc C ^ 2 * ((k : ℝ) + 1) ≤ C ^ 2 * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
      _ = (2 * C ^ 2) * (k : ℝ) := by ring
      _ < ((k : ℝ) * δ ^ 2) * (k : ℝ) := mul_lt_mul_of_pos_right hk_mul hk_pos
      _ = (k : ℝ) ^ 2 * δ ^ 2 := by ring
  linarith

-- The exact geometric-envelope shape returned by the library cannot hold for this path.
example : ¬ ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ N,
    ∀ n, dist (polyIter (N + n)) 0 ≤ C * μ ^ n := by
  rintro ⟨μ, hμ, C, hC, N, hN⟩
  apply no_absolute_geometric_bound
  refine ⟨μ, hμ, C / μ ^ N, div_pos hC (pow_pos hμ.1 N), N, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc dist (polyIter (N + n)) 0 ≤ C * μ ^ n := hN n
    _ = C / μ ^ N * μ ^ (N + n) := by
      rw [pow_add]
      field_simp [(pow_pos hμ.1 N).ne']

end OptimizationDynamicsTest.KLRate
