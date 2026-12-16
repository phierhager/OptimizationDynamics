/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The inverse-power mean-value argument is adapted from
PaperLib/Optimization/FirstOrder/DiscreteKLRate.lean in formal-papers, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026p]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: implicit next-value power recurrence, a two-case inverse-power increment,
explicit scalar envelopes, existing affine recurrence API, and pinned Lean/mathlib.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.Recurrence

/-!
# Rates for implicit power descent

The recurrence bounds a power of the new value by the preceding decrease. This is the
index convention produced by standard KL sufficient-decrease and relative-error conditions.
The polynomial proof distinguishes large decreases from consecutive comparable values.
-/

public section

open Filter Set Topology

namespace OptimizationDynamics

private lemma inverse_power_gap {x y p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hy : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hstep : y ^ p ≤ C * (x - y)) :
    min ((p - 1) / (C * (2 : ℝ) ^ p)) ((2 : ℝ) ^ (p - 1) - 1) ≤
      y ^ (1 - p) - x ^ (1 - p) := by
  have hx : 0 < x := hy.trans_le hyx
  have hp0 : 0 < p := one_pos.trans hp
  have hxy : y < x := by
    rcases hyx.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero] at hstep
      exact False.elim ((Real.rpow_pos_of_pos hx p).not_ge hstep)
    · exact h
  by_cases hhalf : x / 2 ≤ y
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - p)) (Icc y x) := fun t ht ↦
      (Real.continuousAt_rpow_const t (1 - p) (Or.inl (hy.trans_le ht.1).ne')).continuousWithinAt
    have hder : ∀ t ∈ Ioo y x,
        HasDerivAt (fun s : ℝ ↦ s ^ (1 - p)) ((1 - p) * t ^ (-p)) t := by
      intro t ht
      simpa only [show 1 - p - 1 = -p by ring] using
        Real.hasDerivAt_rpow_const (x := t) (p := 1 - p) (Or.inl (hy.trans ht.1).ne')
    obtain ⟨t, ht, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (1 - p))
      (fun s ↦ (1 - p) * s ^ (-p)) hxy hcont hder
    have hgap : y ^ (1 - p) - x ^ (1 - p) = (p - 1) * t ^ (-p) * (x - y) := by
      rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hmvt
      linarith
    have hpow : (x / 2) ^ p ≤ C * (x - y) :=
      (Real.rpow_le_rpow (by positivity) hhalf hp0.le).trans hstep
    rw [Real.div_rpow hx.le (by norm_num)] at hpow
    have htwo : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
    have hdiff : x ^ p / (C * (2 : ℝ) ^ p) ≤ x - y := by
      rw [div_le_iff₀ (mul_pos hC htwo)]
      have h := (div_le_iff₀ htwo).mp hpow
      nlinarith only [h]
    have htpos : 0 < t := hy.trans ht.1
    have hmono : x ^ (-p) ≤ t ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos htpos ht.2.le (neg_nonpos.mpr hp0.le)
    calc
      _ ≤ (p - 1) / (C * (2 : ℝ) ^ p) := min_le_left _ _
      _ = (p - 1) * x ^ (-p) * (x ^ p / (C * (2 : ℝ) ^ p)) := by
        rw [Real.rpow_neg hx.le]
        field_simp
      _ ≤ (p - 1) * x ^ (-p) * (x - y) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ (p - 1) * t ^ (-p) * (x - y) := by gcongr
      _ = y ^ (1 - p) - x ^ (1 - p) := hgap.symm
  · have hpow : (x / 2) ^ (1 - p) ≤ y ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hy (le_of_lt (lt_of_not_ge hhalf)) (by linarith)
    have htwo : (2 : ℝ) ^ (1 - p) = ((2 : ℝ) ^ (p - 1))⁻¹ := by
      rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg zero_le_two]
    rw [Real.div_rpow hx.le zero_le_two, htwo, div_inv_eq_mul] at hpow
    have hlarge : 1 < (2 : ℝ) ^ (p - 1) :=
      Real.one_lt_rpow one_lt_two (sub_pos.mpr hp)
    have hbase : 1 ≤ x ^ (1 - p) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
    calc
      _ ≤ (2 : ℝ) ^ (p - 1) - 1 := min_le_right _ _
      _ ≤ ((2 : ℝ) ^ (p - 1) - 1) * x ^ (1 - p) :=
        le_mul_of_one_le_right (by linarith) hbase
      _ ≤ y ^ (1 - p) - x ^ (1 - p) := by nlinarith only [hpow]

private lemma polynomial_bound_of_bounded_implicit_power_descent
    {u : ℕ → ℝ} {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hnn : ∀ n, 0 ≤ u n) (hone : ∀ n, u n ≤ 1)
    (hstep : ∀ n, 0 < u (n + 1) → u (n + 1) ^ p ≤ C * (u n - u (n + 1))) :
    ∃ K > (0 : ℝ), ∀ n, u n ≤ K * ((n : ℝ) + 1) ^ (-(1 / (p - 1))) := by
  let ε := min ((p - 1) / (C * (2 : ℝ) ^ p)) ((2 : ℝ) ^ (p - 1) - 1)
  have hε : 0 < ε := lt_min (by positivity)
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hp)))
  let δ : ℝ := min 1 ε
  have hδ : 0 < δ := lt_min one_pos hε
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  have hanti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    rcases (hnn (n + 1)).eq_or_lt with hz | hz
    · simpa only [← hz] using hnn n
    · have hs := hstep n hz
      have hpow := (Real.rpow_pos_of_pos hz p).le
      nlinarith
  have hlin : ∀ n, 0 < u n → δ * ((n : ℝ) + 1) ≤ u n ^ (1 - p) := by
    intro n
    induction n with
    | zero =>
      intro hu
      simpa only [Nat.cast_zero, zero_add, mul_one] using
        hδ1.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu (hone 0) (by linarith))
    | succ n ih =>
      intro hu
      have hprev : 0 < u n := hu.trans_le (hanti (Nat.le_succ n))
      have hgap := inverse_power_gap hp hC hu (hanti (Nat.le_succ n)) (hone n) (hstep n hu)
      have hrec := ih hprev
      push_cast
      dsimp only [ε] at hδε
      linarith
  refine ⟨δ ^ (-(1 / (p - 1))), Real.rpow_pos_of_pos hδ _, fun n ↦ ?_⟩
  rcases (hnn n).eq_or_lt with hz | hu
  · rw [← hz]
    positivity
  · have hlower := hlin n hu
    have hs : -(1 / (p - 1)) < 0 := neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr hp))
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < δ * ((n : ℝ) + 1))
      hlower hs.le
    rw [← Real.rpow_mul hu.le,
      show (1 - p) * -(1 / (p - 1)) = 1 by
        field_simp [(sub_pos.mpr hp).ne']; ring,
      Real.rpow_one, Real.mul_rpow hδ.le (by positivity)] at hpow
    exact hpow

/-- **Finite termination for implicit constant descent.** A nonnegative sequence tending
to zero, whose positive new values require a fixed positive preceding decrease, eventually
vanishes. -/
@[main_result, folklore]
theorem implicitPowerDescent_finite_termination {u : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hnn : ∀ n, 0 ≤ u n) (hlim : Tendsto u atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, 0 < u (n + 1) → 1 ≤ C * (u n - u (n + 1))) :
    ∃ N, ∀ n, u (N + n) = 0 := by
  have hsmall : ∀ᶠ n in atTop, u n < 1 / C :=
    hlim.eventually (eventually_lt_nhds (one_div_pos.mpr hC))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hstep)
  refine ⟨N + 1, fun n ↦ ?_⟩
  have hn := hN (N + n) (Nat.le_add_right N n)
  have hz : u (N + n + 1) = 0 := by
    apply le_antisymm ?_ (hnn _)
    by_contra! hp
    have h := hn.2 hp
    have hsmall := (lt_div_iff₀ hC).mp hn.1
    nlinarith [hnn (N + n + 1)]
  simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hz

/-- **Geometric implicit power descent.** If powers of the positive new values, with
exponent in `(0, 1]`, are bounded by the preceding decrease, a nonnegative sequence
tending to zero has an actual geometric tail envelope. -/
@[main_result, folklore]
theorem implicitPowerDescent_geometric_bound {u : ℕ → ℝ} {p C : ℝ} (hp : p ∈ Ioc 0 1)
    (hC : 0 < C) (hnn : ∀ n, 0 ≤ u n) (hlim : Tendsto u atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop,
      0 < u (n + 1) → u (n + 1) ^ p ≤ C * (u n - u (n + 1))) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N, ∀ n, u (N + n) ≤ K * q ^ n := by
  have hsmall : ∀ᶠ n in atTop, u (n + 1) ≤ 1 :=
    (hlim.comp (tendsto_add_atTop_nat 1)).eventually (eventually_le_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hstep)
  let q := C / (1 + C)
  have hq0 : 0 < q := div_pos hC (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith : 0 < 1 + C)).mpr (by linarith)
  have hrec : ∀ n, u (N + (n + 1)) ≤ q * u (N + n) := by
    intro n
    have hn := hN (N + n) (Nat.le_add_right N n)
    rw [← Nat.add_assoc]
    rcases (hnn (N + n + 1)).eq_or_lt with hz | hu
    · rw [← hz]
      exact mul_nonneg hq0.le (hnn _)
    · have hpow : u (N + n + 1) ≤ u (N + n + 1) ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu hn.1 hp.2
      have h := hpow.trans (hn.2 hu)
      dsimp only [q]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + C)]
      nlinarith
  refine ⟨q, ⟨hq0, hq1⟩, u N + 1, by linarith [hnn N], N, fun n ↦ ?_⟩
  have h := le_pow_mul_of_le_mul (u := fun n ↦ u (N + n)) hq0.le hrec n
  change u (N + n) ≤ q ^ n * u (N + 0) at h
  simp only [Nat.add_zero] at h
  nlinarith [pow_nonneg hq0.le n]

/-- **Polynomial implicit power descent.** A power of the new value with exponent `p > 1`
bounded by the preceding decrease gives an actual tail envelope of order `n^(-1/(p-1))`.
This differs from [paperlib2026p] by using the implicit new-value recurrence required by
standard relative error, and a two-case inverse-power increment in place of its explicit
current-value recurrence. Foreign rate predicates and optimization dependencies are omitted. -/
@[main_result, cite paperlib2026p (relation := adapted)]
theorem implicitPowerDescent_polynomial_bound {u : ℕ → ℝ} {p C : ℝ} (hp : 1 < p)
    (hC : 0 < C) (hnn : ∀ n, 0 ≤ u n) (hlim : Tendsto u atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop,
      0 < u (n + 1) → u (n + 1) ^ p ≤ C * (u n - u (n + 1))) :
    ∃ K > (0 : ℝ), ∃ N, ∀ n,
      u (N + n) ≤ K * ((n : ℝ) + 1) ^ (-(1 / (p - 1))) := by
  have hsmall : ∀ᶠ n in atTop, u n ≤ 1 := hlim.eventually (eventually_le_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hstep)
  obtain ⟨K, hK, hbound⟩ := polynomial_bound_of_bounded_implicit_power_descent hp hC
    (u := fun n ↦ u (N + n)) (fun n ↦ hnn _)
    (fun n ↦ (hN (N + n) (Nat.le_add_right N n)).1) (fun n hu ↦ by
      simpa only [Nat.add_assoc] using (hN (N + n) (Nat.le_add_right N n)).2 hu)
  exact ⟨K, hK, N, hbound⟩

end OptimizationDynamics
