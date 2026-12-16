/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/RestartedDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026y]).
Changes: construct the actual universal schedule from the existing natural valuation,
derive its counts with mathlib's multiples formula, and use ordinary finite work sums.
-/

module

public import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Factorization.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Ring.RingNF

/-! # Constructed universal coordinate restart periods and their actual work -/

@[expose] public section

namespace OptimizationDynamics

/-- The universal ruler schedule `K₀,2K₀,K₀,4K₀,...`, independent of any curvature
or PL modulus. This differs from [paperlib2026y] by constructing its actual values
instead of supplying a schedule with assumed multiplicities. -/
@[cite paperlib2026y (relation := adapted)]
def coordinateRestartPeriod (K₀ r : ℕ) : ℕ :=
  2 ^ padicValNat 2 (r + 1) * K₀

/-- Positive starting lengths give positive periods at every epoch. -/
theorem coordinateRestartPeriod_pos {K₀ : ℕ} (hK₀ : 0 < K₀) (r : ℕ) :
    0 < coordinateRestartPeriod K₀ r := by
  exact Nat.mul_pos (Nat.two_pow_pos _) hK₀

/-- The last epoch in a power-of-two prefix has its largest prescribed period. -/
theorem coordinateRestartPeriod_last (K₀ p : ℕ) :
    coordinateRestartPeriod K₀ (2 ^ p - 1) = 2 ^ p * K₀ := by
  rw [coordinateRestartPeriod, Nat.sub_add_cancel Nat.one_le_two_pow,
    padicValNat_base_pow (by decide : 1 < (2 : ℕ))]

private lemma valuation_count {j p : ℕ} (hj : j < p) :
    ((Finset.range (2 ^ p)).filter (fun r ↦ padicValNat 2 (r + 1) = j)).card =
      2 ^ (p - 1 - j) := by
  let B (i : ℕ) := (Finset.range (2 ^ p)).filter (fun r ↦ 2 ^ i ∣ r + 1)
  have heq : (Finset.range (2 ^ p)).filter (fun r ↦ padicValNat 2 (r + 1) = j) =
      B j \ B (j + 1) := by
    ext r
    simp only [B, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
      Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero r)]
    simp only [Nat.succ_eq_add_one]
    omega
  have hsub : B (j + 1) ⊆ B j := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr, hd⟩
    exact Finset.mem_filter.mpr ⟨hr, (pow_dvd_pow 2 (Nat.le_succ j)).trans hd⟩
  have hcard (i : ℕ) (hi : i ≤ p) : (B i).card = 2 ^ (p - i) := by
    change ((Finset.range (2 ^ p)).filter (fun r ↦ 2 ^ i ∣ r + 1)).card = _
    rw [Nat.card_multiples, Nat.pow_div hi Nat.two_pos]
  rw [heq, Finset.card_sdiff_of_subset hsub, hcard j hj.le, hcard (j + 1) hj]
  have he : p - j = (p - (j + 1)) + 1 := by omega
  have he' : p - 1 - j = p - (j + 1) := by omega
  rw [he, he', pow_succ]
  omega

/-- Every prescribed finite bucket count is derived for the constructed schedule.
This differs from [paperlib2026y] by proving the multiplicities from natural divisibility,
instead of assuming them as part of an input schedule. -/
@[main_result, cite paperlib2026y (relation := adapted)]
theorem coordinateRestartPeriod_count {K₀ : ℕ} (hK₀ : 0 < K₀) {j p : ℕ} (hj : j < p) :
    ((Finset.range (2 ^ p - 1)).filter
      (fun r ↦ coordinateRestartPeriod K₀ r = 2 ^ j * K₀)).card = 2 ^ (p - 1 - j) := by
  have hinj (r : ℕ) : coordinateRestartPeriod K₀ r = 2 ^ j * K₀ ↔
      padicValNat 2 (r + 1) = j := by
    constructor
    · intro hh
      exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
        (Nat.eq_of_mul_eq_mul_right hK₀ hh)
    · intro hh
      simp only [coordinateRestartPeriod, hh]
  have hlast : padicValNat 2 ((2 ^ p - 1) + 1) = p := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, padicValNat_base_pow (by decide : 1 < (2 : ℕ))]
  have hh := valuation_count hj
  rw [show 2 ^ p = (2 ^ p - 1) + 1 by have := Nat.one_le_two_pow (n := p); omega,
    Finset.range_add_one, Finset.filter_insert] at hh
  rw [hlast, ite_eq_right (by omega : ¬p = j)] at hh
  simpa only [hinj] using hh

/-- A power-of-two prefix has at least `2^(p-i)` epochs of length at least `2^i K₀`.
This differs from [paperlib2026y] by deriving the count directly from mathlib's
multiples formula for the constructed schedule, without supplied bucket counts. -/
@[main_result, cite paperlib2026y (relation := adapted)]
theorem coordinateRestartPeriod_long_count (K₀ : ℕ) {i p : ℕ} (hip : i ≤ p) :
    2 ^ (p - i) ≤ ((Finset.range (2 ^ p)).filter
      (fun r ↦ 2 ^ i * K₀ ≤ coordinateRestartPeriod K₀ r)).card := by
  have hsub : (Finset.range (2 ^ p)).filter (fun r ↦ 2 ^ i ∣ r + 1) ⊆
      (Finset.range (2 ^ p)).filter (fun r ↦ 2 ^ i * K₀ ≤ coordinateRestartPeriod K₀ r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr, hd⟩
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    exact Nat.mul_le_mul_right K₀ (Nat.pow_le_pow_right Nat.two_pos
      ((Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero r)).mp hd))
  have hc := Finset.card_le_card hsub
  rwa [Nat.card_multiples, Nat.pow_div hip Nat.two_pos] at hc

private lemma sum_pow_two_sub_eq (p : ℕ) :
    ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) = 2 ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ']
    have hid : ∑ j ∈ Finset.range p, 2 ^ (p + 1 - 1 - (j + 1)) =
        ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; omega
    have h0 : p + 1 - 1 - 0 = p := by omega
    rw [h0, hid, ih]
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- The constructed universal schedule has an exact cumulative work formula.
This differs from [paperlib2026y] by deriving its schedule and bucket counts instead
of supplying them, and by using a raw finite sum of actual epoch lengths. -/
@[main_result, cite paperlib2026y (relation := adapted)]
theorem coordinateRestartPeriod_work {K₀ : ℕ} (hK₀ : 0 < K₀) (p : ℕ) :
    (∑ r ∈ Finset.range (2 ^ p), coordinateRestartPeriod K₀ r) =
      (p + 2) * 2 ^ p * K₀ / 2 := by
  let K := coordinateRestartPeriod K₀
  have hK_last : K (2 ^ p - 1) = 2 ^ p * K₀ := coordinateRestartPeriod_last K₀ p
  have hK_count (j : ℕ) (hj : j < p) :
      ((Finset.range (2 ^ p - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)).card =
        2 ^ (p - 1 - j) := coordinateRestartPeriod_count hK₀ hj
  change (∑ r ∈ Finset.range (2 ^ p), K r) = _
  have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using hK_last
  · conv_lhs => rw [show 2 ^ p = (2 ^ p - 1) + 1 by omega, Finset.sum_range_succ,
      hK_last]
    let S : ℕ → Finset ℕ := fun j ↦ (Finset.range (2 ^ p - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)
    have hdisj : (Finset.range p : Set ℕ).PairwiseDisjoint S := by
      intro j₁ _ j₂ _ hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have heq : 2 ^ j₁ * K₀ = 2 ^ j₂ * K₀ := h1.symm.trans h2
      have hpow : 2 ^ j₁ = 2 ^ j₂ := Nat.eq_of_mul_eq_mul_right hK₀ heq
      exact hj (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow)
    have hbi_sub : (Finset.range p).biUnion S ⊆ Finset.range (2 ^ p - 1) := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨j, _, hj⟩
      exact (Finset.mem_filter.mp hj).1
    have hbi_card : ((Finset.range p).biUnion S).card = (Finset.range (2 ^ p - 1)).card := by
      rw [Finset.card_biUnion hdisj, Finset.card_range]
      calc ∑ j ∈ Finset.range p, (S j).card
          = ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) :=
            Finset.sum_congr rfl fun j hj ↦ hK_count j (Finset.mem_range.mp hj)
        _ = 2 ^ p - 1 := sum_pow_two_sub_eq p
    have hbi_eq : (Finset.range p).biUnion S = Finset.range (2 ^ p - 1) :=
      Finset.eq_of_subset_of_card_le hbi_sub hbi_card.ge
    have hsum_pre : ∑ r ∈ Finset.range (2 ^ p - 1), K r =
        ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) * (2 ^ j * K₀) := by
      rw [← hbi_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hval : ∑ r ∈ S j, K r = ∑ _r ∈ S j, 2 ^ j * K₀ :=
        Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
      rw [hval, Finset.sum_const, smul_eq_mul, hK_count j (Finset.mem_range.mp hj)]
    have hsum_eval :
        ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) * (2 ^ j * K₀) = p * (2 ^ (p - 1) * K₀) := by
      have hconst : ∀ j ∈ Finset.range p, 2 ^ (p - 1 - j) * (2 ^ j * K₀) = 2 ^ (p - 1) * K₀ := by
        intro j hj
        have hjp : j ≤ p - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
        calc 2 ^ (p - 1 - j) * (2 ^ j * K₀)
            = (2 ^ (p - 1 - j) * 2 ^ j) * K₀ := by ring
          _ = 2 ^ ((p - 1 - j) + j) * K₀ := by rw [← pow_add]
          _ = 2 ^ (p - 1) * K₀ := by rw [Nat.sub_add_cancel hjp]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum_pre, hsum_eval]
    have h2p_eq : 2 ^ p = 2 * 2 ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ q => simp [pow_succ']
    have htot : p * (2 ^ (p - 1) * K₀) + 2 ^ p * K₀ = (p + 2) * 2 ^ (p - 1) * K₀ := by
      rw [h2p_eq]; ring
    rw [htot]
    have hnum : (p + 2) * 2 ^ p * K₀ = 2 * ((p + 2) * 2 ^ (p - 1) * K₀) := by
      rw [h2p_eq]; ring
    rw [hnum, Nat.mul_div_right _ (by decide : 0 < (2 : ℕ))]

end OptimizationDynamics
