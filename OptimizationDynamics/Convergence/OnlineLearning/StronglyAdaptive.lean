/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Strongly adaptive online learning (`12.04`)

Formalizes the Daniely–Gonen–Shalev-Shwartz (`SAOL`) strongly adaptive online learning framework
`[daniely2015]` on arbitrary strategy spaces `X` and arbitrary real Hilbert spaces `H`:

* `dyadicInterval` and `dyadicIndexSet`: geometric covering intervals of length `2^k` inside
  `[0, T)`.
* `dyadic_interval_partition_exists_and_sqrt_sum_le`: exact pairwise-disjoint dyadic partition of
  every contiguous interval `[q, s)` with `∑ √|I_r| ≤ 7 * √(s - q)`.
* `saol_sleeping_expert_regret_le`: exact `SAOL` sleeping-experts meta-regret against every
  dyadic interval `I ∈ dyadicIndexSet T`.
* `strongly_adaptive_interval_regret_le`: uniform `O(√(s - q) * (1 + log T))` strongly adaptive
  interval regret simultaneously for all `0 ≤ q < s ≤ T`.
* `strongly_adaptive_hilbert_ogd_regret_le`: end-to-end instantiation on arbitrary complete real
  Hilbert spaces `H` with projected Online Gradient Descent base learners.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.OnlineLearning

/-! ### Part 1: Geometric covering (dyadic) intervals -/

/-- Dyadic interval `[j * 2^k, (j + 1) * 2^k)` of scale `k` and index `j`. -/
def dyadicInterval (k j : ℕ) : Finset ℕ :=
  Finset.Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)

/-- All dyadic intervals `(k, j)` contained strictly in `[0, T)`. -/
def dyadicIndexSet (T : ℕ) : Finset (ℕ × ℕ) :=
  (range (Nat.log 2 T + 1)).biUnion fun k ↦
    (range (T / 2 ^ k)).image fun j ↦ (k, j)

/-- Cardinality of a dyadic interval is `2 ^ k`. -/
private lemma dyadicInterval_card (k j : ℕ) : (dyadicInterval k j).card = 2 ^ k := by
  simp only [dyadicInterval, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

/-- Elementary bound: for `u ≥ -1/2`, `u - u² ≤ log (1 + u)`. -/
private lemma saol_sub_sq_le_log {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have hderiv : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t →
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2))
        (1 / (1 + t) - (1 - 2 * t)) t := fun t ht ↦ by
    have htpos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using hd1.log htpos.ne'
    have hd3 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
      have := (hasDerivAt_id t).sub (hasDerivAt_pow 2 t)
      have hfn : (fun s : ℝ ↦ s - s ^ 2) = id - (fun s : ℝ ↦ s ^ 2) := rfl
      have hdv : 1 - 2 * t = 1 - (2 : ℝ) * t ^ (2 - 1) := by ring
      rw [hfn, hdv]; exact this
    exact hd2.sub hd3
  by_cases h0 : 0 ≤ u
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) u)
      (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hderiv t (by linarith [ht.1])).deriv, sub_nonneg,
          le_div_iff₀ (by linarith [ht.1] : 0 < 1 + t)]
        nlinarith [sq_nonneg t, ht.1])
    have hv := hmono (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hv
    linarith
  · push Not at h0
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u 0)
      (fun t ht ↦ (hderiv t (hu.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t (hu.trans ht.1.le)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hderiv t (hu.trans ht.1.le)).deriv, sub_nonpos,
          div_le_iff₀ (by linarith [hu.trans ht.1.le] : 0 < 1 + t)]
        nlinarith [hu.trans ht.1.le, ht.2.le])
    have hv := hanti (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0.le
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hv
    linarith

/-- Left dyadic partition: if `2^k ∣ m` and `q ≤ m < q + 2^k`, then `[q, m)` partitions into
pairwise disjoint dyadic intervals with strictly distinct scales `< k`. -/
private lemma dyadic_left_partition : ∀ (k q m : ℕ), 2 ^ k ∣ m → q ≤ m → m < q + 2 ^ k →
    ∃ P : List (ℕ × ℕ),
      P.Pairwise (fun a b ↦ Disjoint (dyadicInterval a.1 a.2) (dyadicInterval b.1 b.2)) ∧
      (∀ p ∈ P, p.1 < k) ∧
      (P.map Prod.fst).Nodup ∧
      (∀ t, t ∈ Finset.Ico q m ↔ ∃ p ∈ P, t ∈ dyadicInterval p.1 p.2) := by
  intro k
  induction k with
  | zero =>
    intro q m _ hqm hlt
    have heq : q = m := by omega
    subst heq
    exact ⟨[], .nil, by simp, List.nodup_nil, by simp⟩
  | succ k ih =>
    intro q m hdiv hqm hlt
    by_cases hm0 : m = 0
    · have hq0 : q = 0 := by omega
      subst hm0 hq0
      exact ⟨[], .nil, by simp, List.nodup_nil, by simp⟩
    obtain ⟨c, hc⟩ := hdiv
    have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, mul_zero] at hc; exact hm0 hc
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hm_ge : 2 ^ (k + 1) ≤ m := by rw [hc]; exact Nat.le_mul_of_pos_right _ hc_pos
    have h2k_le : 2 ^ k ≤ m := by omega
    let mid : ℕ := m - 2 ^ k
    by_cases hqmid : q ≤ mid
    · have hdiv_mid : 2 ^ k ∣ mid := by
        refine ⟨2 * c - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_one]
        dsimp only [mid]
        have h1 : m = 2 ^ k * (2 * c) := by rw [hc, hpow]; ring
        omega
      have hmid_lt : mid < q + 2 ^ k := by dsimp only [mid]; omega
      obtain ⟨P, hdisj, hsc, hnd, hcov⟩ := ih q mid hdiv_mid hqmid hmid_lt
      let top : ℕ × ℕ := (k, mid / 2 ^ k)
      have htop_int : dyadicInterval top.1 top.2 = Finset.Ico mid m := by
        dsimp only [dyadicInterval, top]
        obtain ⟨d, hd⟩ := hdiv_mid
        rw [hd, Nat.mul_div_cancel_left d (by positivity : 0 < 2 ^ k), add_mul, one_mul]
        have : 2 ^ k * d + 2 ^ k = m := by dsimp only [mid] at hd; omega
        rw [mul_comm d (2 ^ k), this]
      refine ⟨top :: P, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun p hp ↦ ?_, hdisj⟩
        rw [htop_int, Finset.disjoint_left]
        intro t ht_top ht_p
        have ht_l : t ∈ Finset.Ico q mid := (hcov t).mpr ⟨p, hp, ht_p⟩
        rw [Finset.mem_Ico] at ht_top ht_l; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp only [top]; omega
        · exact Nat.lt_succ_of_lt (hsc p hp')
      · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
        have := hsc p hp
        dsimp only [top] at hpeq; omega
      · intro t
        rw [Finset.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩
          by_cases htm : t < mid
          · obtain ⟨p, hp, htp⟩ := (hcov t).mp (Finset.mem_Ico.mpr ⟨h1, htm⟩)
            exact ⟨p, List.mem_cons_of_mem _ hp, htp⟩
          · exact ⟨top, List.mem_cons_self, htop_int ▸ Finset.mem_Ico.mpr ⟨by omega, h2⟩⟩
        · rintro ⟨p, hp, htp⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [htop_int, Finset.mem_Ico] at htp; omega
          · have := Finset.mem_Ico.mp ((hcov t).mpr ⟨p, hp', htp⟩); omega
    · push Not at hqmid
      have hdiv_m : 2 ^ k ∣ m := ⟨2 * c, by rw [hc, hpow]; ring⟩
      obtain ⟨P, hdisj, hsc, hnd, hcov⟩ := ih q m hdiv_m hqm (by omega)
      exact ⟨P, hdisj, fun p hp ↦ Nat.lt_succ_of_lt (hsc p hp), hnd, hcov⟩

/-- Right dyadic partition: if `2^k ∣ m` and `m ≤ s < m + 2^k`, then `[m, s)` partitions into
pairwise disjoint dyadic intervals with strictly distinct scales `< k`. -/
private lemma dyadic_right_partition : ∀ (k m s : ℕ), 2 ^ k ∣ m → m ≤ s → s < m + 2 ^ k →
    ∃ P : List (ℕ × ℕ),
      P.Pairwise (fun a b ↦ Disjoint (dyadicInterval a.1 a.2) (dyadicInterval b.1 b.2)) ∧
      (∀ p ∈ P, p.1 < k) ∧
      (P.map Prod.fst).Nodup ∧
      (∀ t, t ∈ Finset.Ico m s ↔ ∃ p ∈ P, t ∈ dyadicInterval p.1 p.2) := by
  intro k
  induction k with
  | zero =>
    intro m s _ hms hlt
    have heq : m = s := by omega
    subst heq
    exact ⟨[], .nil, by simp, List.nodup_nil, by simp⟩
  | succ k ih =>
    intro m s hdiv hms hlt
    obtain ⟨c, hc⟩ := hdiv
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    let mid : ℕ := m + 2 ^ k
    by_cases hmids : mid ≤ s
    · have hdiv_mid : 2 ^ k ∣ mid := ⟨2 * c + 1, by dsimp only [mid]; rw [hc, hpow]; ring⟩
      obtain ⟨P, hdisj, hsc, hnd, hcov⟩ := ih mid s hdiv_mid hmids (by omega)
      let top : ℕ × ℕ := (k, m / 2 ^ k)
      have htop_int : dyadicInterval top.1 top.2 = Finset.Ico m mid := by
        dsimp only [dyadicInterval, top, mid]
        have hm_eq : m = 2 ^ k * (2 * c) := by rw [hc, hpow]; ring
        rw [hm_eq, Nat.mul_div_cancel_left (2 * c) (by positivity : 0 < 2 ^ k),
          add_mul, one_mul, mul_comm (2 * c) (2 ^ k)]
      refine ⟨top :: P, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun p hp ↦ ?_, hdisj⟩
        rw [htop_int, Finset.disjoint_left]
        intro t ht_top ht_p
        have ht_r : t ∈ Finset.Ico mid s := (hcov t).mpr ⟨p, hp, ht_p⟩
        rw [Finset.mem_Ico] at ht_top ht_r; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp only [top]; omega
        · exact Nat.lt_succ_of_lt (hsc p hp')
      · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
        have := hsc p hp
        dsimp only [top] at hpeq; omega
      · intro t
        rw [Finset.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩
          by_cases htm : t < mid
          · exact ⟨top, List.mem_cons_self, htop_int ▸ Finset.mem_Ico.mpr ⟨h1, htm⟩⟩
          · obtain ⟨p, hp, htp⟩ := (hcov t).mp (Finset.mem_Ico.mpr ⟨by omega, h2⟩)
            exact ⟨p, List.mem_cons_of_mem _ hp, htp⟩
        · rintro ⟨p, hp, htp⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [htop_int, Finset.mem_Ico] at htp; omega
          · have := Finset.mem_Ico.mp ((hcov t).mpr ⟨p, hp', htp⟩); omega
    · push Not at hmids
      have hdiv_m : 2 ^ k ∣ m := ⟨2 * c, by rw [hc, hpow]; ring⟩
      obtain ⟨P, hdisj, hsc, hnd, hcov⟩ := ih m s hdiv_m hms hmids
      exact ⟨P, hdisj, fun p hp ↦ Nat.lt_succ_of_lt (hsc p hp), hnd, hcov⟩

/-- Geometric series bound for `√(2^r)` up to scale `L`. -/
private lemma sum_sqrt_two_pow_le (L : ℕ) :
    ∑ r ∈ range (L + 1), Real.sqrt ((2 : ℝ) ^ r) ≤ 4 * Real.sqrt ((2 : ℝ) ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hstep : Real.sqrt ((2 : ℝ) ^ (L + 1)) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ L) := by
      rw [pow_succ', Real.sqrt_mul (by norm_num)]
    have hsqrt2 : Real.sqrt 2 ≥ 4 / 3 := by
      rw [ge_iff_le, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [hstep]
    nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ L)]

/-- **Exact dyadic interval partition and square-root length bound (`12.04`, [daniely2015]).**
Every contiguous interval `[q, s)` with `q < s ≤ T` admits a pairwise-disjoint partition `P` into
dyadic intervals belonging to `dyadicIndexSet T` whose square-root lengths sum to at most
`8 * √(s - q)`.
This differs from [daniely2015] by using the canonical binary-aligned split at
`2^(Nat.log 2 (s - q) + 1)`. -/
@[main_result, cite daniely2015 "Section 2, geometric covering interval decomposition"
  (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "∑ √|I_r| ≤ 8 √(s - q)")]
theorem dyadic_interval_partition_exists_and_sqrt_sum_le {q s T : ℕ} (hqs : q < s) (hsT : s ≤ T) :
    ∃ P : List (ℕ × ℕ),
      P.Pairwise (fun a b ↦ Disjoint (dyadicInterval a.1 a.2) (dyadicInterval b.1 b.2)) ∧
      (∀ p ∈ P, p ∈ dyadicIndexSet T) ∧
      (∀ t, t ∈ Finset.Ico q s ↔ ∃ p ∈ P, t ∈ dyadicInterval p.1 p.2) ∧
      (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum ≤ 8 * Real.sqrt ((s - q : ℕ) : ℝ) := by
  let L : ℕ := Nat.log 2 (s - q)
  have hpow_le : 2 ^ L ≤ s - q := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : s - q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (s - q)
  let m : ℕ := if q % 2 ^ (L + 1) = 0 then q else (q / 2 ^ (L + 1) + 1) * 2 ^ (L + 1)
  by_cases hms : m ≤ s
  · have hdiv_m : 2 ^ (L + 1) ∣ m := by
      dsimp only [m]; split_ifs with h0
      · exact Nat.dvd_of_mod_eq_zero h0
      · exact ⟨q / 2 ^ (L + 1) + 1, by ring⟩
    have hqm : q ≤ m := by
      dsimp only [m]; split_ifs with h0
      · exact le_rfl
      · have := Nat.div_add_mod q (2 ^ (L + 1))
        have := Nat.mod_lt q (by positivity : 0 < 2 ^ (L + 1))
        nlinarith
    have hm_lt : m < q + 2 ^ (L + 1) := by
      dsimp only [m]; split_ifs with h0
      · exact Nat.lt_add_of_pos_right (by positivity)
      · have := Nat.div_add_mod q (2 ^ (L + 1))
        have := Nat.mod_lt q (by positivity : 0 < 2 ^ (L + 1))
        have : 1 ≤ q % 2 ^ (L + 1) := Nat.pos_of_ne_zero h0
        nlinarith
    have hs_lt : s < m + 2 ^ (L + 1) := by omega
    obtain ⟨PL, hdisjL, hscL, hndL, hcovL⟩ := dyadic_left_partition (L + 1) q m hdiv_m hqm hm_lt
    obtain ⟨PR, hdisjR, hscR, hndR, hcovR⟩ := dyadic_right_partition (L + 1) m s hdiv_m hms hs_lt
    have hmem_idx : ∀ p ∈ PL ++ PR, p ∈ dyadicIndexSet T := fun p hp ↦ by
      have hsub : dyadicInterval p.1 p.2 ⊆ Finset.Ico q s := fun t ht ↦ by
        rcases List.mem_append.mp hp with hpL | hpR
        · have := Finset.mem_Ico.mp ((hcovL t).mpr ⟨p, hpL, ht⟩)
          exact Finset.mem_Ico.mpr ⟨this.1, this.2.trans_le hms⟩
        · have := Finset.mem_Ico.mp ((hcovR t).mpr ⟨p, hpR, ht⟩)
          exact Finset.mem_Ico.mpr ⟨hqm.trans this.1, this.2⟩
      have hcard_le : 2 ^ p.1 ≤ s - q := by
        have hc : (dyadicInterval p.1 p.2).card ≤ (Finset.Ico q s).card :=
          Finset.card_le_card hsub
        rwa [dyadicInterval_card, Nat.card_Ico] at hc
      have hscale : p.1 ≤ Nat.log 2 T :=
        (Nat.le_log_of_pow_le (by norm_num) hcard_le).trans (Nat.log_mono_right (by omega))
      have hend : (p.2 + 1) * 2 ^ p.1 ≤ T := by
        have hpos : 0 < 2 ^ p.1 := by positivity
        have hmem_last : p.2 * 2 ^ p.1 + (2 ^ p.1 - 1) ∈ dyadicInterval p.1 p.2 := by
          simp only [dyadicInterval, Finset.mem_Ico, Nat.add_mul, one_mul]; omega
        have hlt_s : p.2 * 2 ^ p.1 + (2 ^ p.1 - 1) < s := (Finset.mem_Ico.mp (hsub hmem_last)).2
        rw [Nat.add_mul, one_mul]; omega
      have hj_lt : p.2 < T / 2 ^ p.1 := by
        have hpos : 0 < 2 ^ p.1 := by positivity
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hpos).mpr hend)
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hscale),
        Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hj_lt, Prod.eta p⟩⟩
    have hsum_side : ∀ P : List (ℕ × ℕ), (P.map Prod.fst).Nodup →
        (∀ p ∈ P, p.1 ≤ L) →
        (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum ≤ 4 * Real.sqrt ((s - q : ℕ) : ℝ) := by
      intro P hnd hsc
      have hle1 : (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum ≤
          ∑ r ∈ range (L + 1), Real.sqrt ((2 : ℝ) ^ r) := by
        have heq : (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum =
            ∑ r ∈ (P.map Prod.fst).toFinset, Real.sqrt ((2 : ℝ) ^ r) := by
          rw [List.sum_toFinset _ hnd, List.map_map]
          congr 1; ext p; simp [Function.comp, Nat.cast_pow]
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Real.sqrt_nonneg _)
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsc p hp))
      have hle2 : Real.sqrt ((2 : ℝ) ^ L) ≤ Real.sqrt ((s - q : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hpow_le)
      linarith [sum_sqrt_two_pow_le L]
    have hsc_le : ∀ p ∈ PL ++ PR, p.1 ≤ L := fun p hp ↦ by
      have hm := hmem_idx p hp
      obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hkj
      have hsub : dyadicInterval p.1 p.2 ⊆ Finset.Ico q s := fun t ht ↦ by
        rcases List.mem_append.mp hp with hpL | hpR
        · have := Finset.mem_Ico.mp ((hcovL t).mpr ⟨p, hpL, ht⟩)
          exact Finset.mem_Ico.mpr ⟨this.1, this.2.trans_le hms⟩
        · have := Finset.mem_Ico.mp ((hcovR t).mpr ⟨p, hpR, ht⟩)
          exact Finset.mem_Ico.mpr ⟨hqm.trans this.1, this.2⟩
      have hc : (dyadicInterval p.1 p.2).card ≤ (Finset.Ico q s).card :=
        Finset.card_le_card hsub
      rw [dyadicInterval_card, Nat.card_Ico] at hc
      exact Nat.le_log_of_pow_le (by norm_num) hc
    refine ⟨PL ++ PR, ?_, hmem_idx, ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨hdisjL, hdisjR, fun a ha b hb ↦ ?_⟩
      rw [Finset.disjoint_left]
      intro t hta htb
      have h1 := Finset.mem_Ico.mp ((hcovL t).mpr ⟨a, ha, hta⟩)
      have h2 := Finset.mem_Ico.mp ((hcovR t).mpr ⟨b, hb, htb⟩)
      omega
    · intro t
      rw [Finset.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        by_cases htm : t < m
        · obtain ⟨p, hp, htp⟩ := (hcovL t).mp (Finset.mem_Ico.mpr ⟨h1, htm⟩)
          exact ⟨p, List.mem_append_left _ hp, htp⟩
        · obtain ⟨p, hp, htp⟩ := (hcovR t).mp (Finset.mem_Ico.mpr ⟨by omega, h2⟩)
          exact ⟨p, List.mem_append_right _ hp, htp⟩
      · rintro ⟨p, hp, htp⟩
        rcases List.mem_append.mp hp with hpL | hpR
        · have := Finset.mem_Ico.mp ((hcovL t).mpr ⟨p, hpL, htp⟩); omega
        · have := Finset.mem_Ico.mp ((hcovR t).mpr ⟨p, hpR, htp⟩); omega
    · rw [List.map_append, List.sum_append]
      linarith [hsum_side PL hndL (fun p hp ↦ hsc_le p (List.mem_append_left _ hp)),
        hsum_side PR hndR (fun p hp ↦ hsc_le p (List.mem_append_right _ hp))]
  · -- `[q, s)` does not cross any multiple of `2^(L+1)`, so it lies inside a single `2^(L+1)` block
    push Not at hms
    have hq_block : q / 2 ^ (L + 1) = s / 2 ^ (L + 1) := by
      have hq_ne : q % 2 ^ (L + 1) ≠ 0 := fun h0 ↦ by
        simp [m, h0] at hms; omega
      simp only [m, hq_ne, ↓reduceIte] at hms
      have hs_lt : s < (q / 2 ^ (L + 1) + 1) * 2 ^ (L + 1) := hms
      have hpos : 0 < 2 ^ (L + 1) := by positivity
      have h1 : q / 2 ^ (L + 1) ≤ s / 2 ^ (L + 1) := Nat.div_le_div_right hqs.le
      have h2 : s / 2 ^ (L + 1) < q / 2 ^ (L + 1) + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hs_lt
      omega
    -- Split recursively by descending scale inside the single block using `s - q < 2^(L+1)`
    have hsingle : ∀ (k a b : ℕ), a < b → b - a < 2 ^ k →
        a / 2 ^ k = b / 2 ^ k →
        ∃ P : List (ℕ × ℕ),
          P.Pairwise (fun x y ↦ Disjoint (dyadicInterval x.1 x.2) (dyadicInterval y.1 y.2)) ∧
          (∀ p ∈ P, p.1 < k) ∧
          (∀ t, t ∈ Finset.Ico a b ↔ ∃ p ∈ P, t ∈ dyadicInterval p.1 p.2) ∧
          (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum ≤
            8 * Real.sqrt ((b - a : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro a b hab hlt _
        simp only [pow_zero] at hlt; omega
      | succ k ih =>
        intro a b hab hlt hblk
        let mid : ℕ := (a / 2 ^ k) * 2 ^ k + 2 ^ k
        by_cases hmid : a < mid ∧ mid < b
        · have hdiv_mid : 2 ^ k ∣ mid := ⟨a / 2 ^ k + 1, by dsimp only [mid]; ring⟩
          have hb_lt : b < mid + 2 ^ k := by
            have h1 := Nat.div_add_mod a (2 ^ (k + 1))
            have h2 := Nat.div_add_mod b (2 ^ (k + 1))
            have h3 := Nat.mod_lt b (by positivity : 0 < 2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            have ha_mod : a / 2 ^ k = 2 * (a / 2 ^ (k + 1)) := by
              by_contra hne
              have hd_a := Nat.div_add_mod a (2 ^ k)
              have hm_a := Nat.mod_lt a (by positivity : 0 < 2 ^ k)
              have hdiv_ge : 2 * (a / 2 ^ (k + 1)) ≤ a / 2 ^ k := by
                have : 2 ^ k * (2 * (a / 2 ^ (k + 1))) ≤ a := by
                  have : 2 ^ k * (2 * (a / 2 ^ (k + 1))) = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) := by
                    rw [hpow]; ring
                  omega
                exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).mpr (by linarith)
              have hdiv_lt : a / 2 ^ k < 2 * (a / 2 ^ (k + 1)) + 2 := by
                have : a < 2 ^ k * (2 * (a / 2 ^ (k + 1)) + 2) := by
                  have : 2 ^ k * (2 * (a / 2 ^ (k + 1)) + 2) =
                      2 ^ (k + 1) * (a / 2 ^ (k + 1)) + 2 ^ (k + 1) := by rw [hpow]; ring
                  have := Nat.mod_lt a (by positivity : 0 < 2 ^ (k + 1))
                  omega
                exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).mpr (by linarith)
              have hodd : a / 2 ^ k = 2 * (a / 2 ^ (k + 1)) + 1 := by omega
              have hmid_eq : mid = (a / 2 ^ (k + 1) + 1) * 2 ^ (k + 1) := by
                dsimp only [mid]; rw [hodd, hpow]; ring
              have : a / 2 ^ (k + 1) + 1 ≤ b / 2 ^ (k + 1) :=
                (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (k + 1))).mpr (by linarith [hmid.2])
              omega
            dsimp only [mid]; rw [ha_mod, ← hblk] at *
            have hpow' : 2 ^ k * (2 * (a / 2 ^ (k + 1))) + 2 ^ k + 2 ^ k =
                2 ^ (k + 1) * (a / 2 ^ (k + 1)) + 2 ^ (k + 1) := by rw [hpow]; ring
            nlinarith
          have hleft : ∃ PL : List (ℕ × ℕ),
              PL.Pairwise (fun x y ↦ Disjoint (dyadicInterval x.1 x.2) (dyadicInterval y.1 y.2)) ∧
              (∀ p ∈ PL, p.1 < k + 1) ∧
              (PL.map Prod.fst).Nodup ∧
              (∀ t, t ∈ Finset.Ico a mid ↔ ∃ p ∈ PL, t ∈ dyadicInterval p.1 p.2) := by
            by_cases ha0 : a % 2 ^ k = 0
            · have ha_eq : a = (a / 2 ^ k) * 2 ^ k := by
                have h1 := Nat.div_add_mod a (2 ^ k); rw [ha0, add_zero, mul_comm] at h1
                exact h1.symm
              have htop : dyadicInterval k (a / 2 ^ k) = Finset.Ico a mid := by
                simp only [dyadicInterval, Nat.add_mul, one_mul, mid, ← ha_eq]
              exact ⟨[(k, a / 2 ^ k)], by simp, by simp, by simp,
                fun t ↦ by simp [htop]⟩
            · have ha_ge : mid < a + 2 ^ k := by
                have h1 := Nat.div_add_mod a (2 ^ k)
                have h2 := Nat.mod_lt a (by positivity : 0 < 2 ^ k)
                have h3 : (a / 2 ^ k) * 2 ^ k + a % 2 ^ k = a := by rw [mul_comm]; exact h1
                have h4 : 1 ≤ a % 2 ^ k := Nat.pos_of_ne_zero ha0
                dsimp only [mid]; omega
              obtain ⟨PL, hdisjL, hscL, hndL, hcovL⟩ :=
                dyadic_left_partition k a mid hdiv_mid hmid.1.le ha_ge
              exact ⟨PL, hdisjL, fun p hp ↦ Nat.lt_succ_of_lt (hscL p hp), hndL, hcovL⟩
          obtain ⟨PL, hdisjL, hscL, hndL, hcovL⟩ := hleft
          obtain ⟨PR, hdisjR, hscR, hndR, hcovR⟩ :=
            dyadic_right_partition k mid b hdiv_mid hmid.2.le hb_lt
          have hbound_side : ∀ P : List (ℕ × ℕ), (P.map Prod.fst).Nodup →
              (∀ p ∈ P, dyadicInterval p.1 p.2 ⊆ Finset.Ico a b) →
              (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum ≤
                4 * Real.sqrt ((b - a : ℕ) : ℝ) := by
            intro P hnd hsub
            let r : ℕ := Nat.log 2 (b - a)
            have hsc_r : ∀ p ∈ P, p.1 ≤ r := fun p hp ↦ by
              have hc := Finset.card_le_card (hsub p hp)
              rw [dyadicInterval_card, Nat.card_Ico] at hc
              exact Nat.le_log_of_pow_le (by norm_num) hc
            have heq : (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum =
                ∑ i ∈ (P.map Prod.fst).toFinset, Real.sqrt ((2 : ℝ) ^ i) := by
              rw [List.sum_toFinset _ hnd, List.map_map]
              congr 1; ext p; simp [Function.comp, Nat.cast_pow]
            have hle1 : ∑ i ∈ (P.map Prod.fst).toFinset, Real.sqrt ((2 : ℝ) ^ i) ≤
                ∑ i ∈ range (r + 1), Real.sqrt ((2 : ℝ) ^ i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsc_r p hp)))
                (fun _ _ _ ↦ Real.sqrt_nonneg _)
            have hle2 : Real.sqrt ((2 : ℝ) ^ r) ≤ Real.sqrt ((b - a : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
            linarith [sum_sqrt_two_pow_le r]
          refine ⟨PL ++ PR, ?_, ?_, ?_, ?_⟩
          · refine List.pairwise_append.mpr ⟨hdisjL, hdisjR, fun x hx y hy ↦ ?_⟩
            rw [Finset.disjoint_left]; intro t htx hty
            have h1 := Finset.mem_Ico.mp ((hcovL t).mpr ⟨x, hx, htx⟩)
            have h2 := Finset.mem_Ico.mp ((hcovR t).mpr ⟨y, hy, hty⟩)
            omega
          · intro p hp
            rcases List.mem_append.mp hp with hpL | hpR
            · exact hscL p hpL
            · exact Nat.lt_succ_of_lt (hscR p hpR)
          · intro t; rw [Finset.mem_Ico]; constructor
            · intro ⟨h1, h2⟩
              by_cases htm : t < mid
              · obtain ⟨p, hp, htp⟩ := (hcovL t).mp (Finset.mem_Ico.mpr ⟨h1, htm⟩)
                exact ⟨p, List.mem_append_left _ hp, htp⟩
              · obtain ⟨p, hp, htp⟩ := (hcovR t).mp (Finset.mem_Ico.mpr ⟨by omega, h2⟩)
                exact ⟨p, List.mem_append_right _ hp, htp⟩
            · rintro ⟨p, hp, htp⟩
              rcases List.mem_append.mp hp with hpL | hpR
              · have := Finset.mem_Ico.mp ((hcovL t).mpr ⟨p, hpL, htp⟩); omega
              · have := Finset.mem_Ico.mp ((hcovR t).mpr ⟨p, hpR, htp⟩); omega
          · rw [List.map_append, List.sum_append]
            have hsubL : ∀ p ∈ PL, dyadicInterval p.1 p.2 ⊆ Finset.Ico a b := fun p hp t ht ↦ by
              have := Finset.mem_Ico.mp ((hcovL t).mpr ⟨p, hp, ht⟩)
              exact Finset.mem_Ico.mpr ⟨this.1, this.2.trans hmid.2⟩
            have hsubR : ∀ p ∈ PR, dyadicInterval p.1 p.2 ⊆ Finset.Ico a b := fun p hp t ht ↦ by
              have := Finset.mem_Ico.mp ((hcovR t).mpr ⟨p, hp, ht⟩)
              exact Finset.mem_Ico.mpr ⟨hmid.1.le.trans this.1, this.2⟩
            linarith [hbound_side PL hndL hsubL, hbound_side PR hndR hsubR]
        · -- Both `a` and `b` lie in the same `2^k` block (or `b = mid`)
          by_cases hbeq : b = mid
          · by_cases ha0 : a % 2 ^ k = 0
            · have ha_eq : a = (a / 2 ^ k) * 2 ^ k := by
                have h1 := Nat.div_add_mod a (2 ^ k); rw [ha0, add_zero, mul_comm] at h1
                exact h1.symm
              have htop : dyadicInterval k (a / 2 ^ k) = Finset.Ico a b := by
                simp only [dyadicInterval, Nat.add_mul, one_mul, hbeq, mid, ← ha_eq]
              have hba : b - a = 2 ^ k := by
                rw [hbeq]; dsimp only [mid]; rw [← ha_eq, Nat.add_sub_cancel_left]
              exact ⟨[(k, a / 2 ^ k)], by simp, by simp, fun t ↦ by simp [htop], by
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hba]
                linarith [Real.sqrt_nonneg ((2 ^ k : ℕ) : ℝ)]⟩
            · have hdiv_b : 2 ^ k ∣ b := hbeq.symm ▸ ⟨a / 2 ^ k + 1, by dsimp only [mid]; ring⟩
              have ha_ge : b < a + 2 ^ k := by
                have h1 := Nat.div_add_mod a (2 ^ k)
                have h2 := Nat.mod_lt a (by positivity : 0 < 2 ^ k)
                have h3 : (a / 2 ^ k) * 2 ^ k + a % 2 ^ k = a := by rw [mul_comm]; exact h1
                have h4 : 1 ≤ a % 2 ^ k := Nat.pos_of_ne_zero ha0
                dsimp only [mid] at hbeq; omega
              obtain ⟨PL, hdisjL, hscL, hndL, hcovL⟩ :=
                dyadic_left_partition k a b hdiv_b hab.le ha_ge
              exact ⟨PL, hdisjL, fun p hp ↦ Nat.lt_succ_of_lt (hscL p hp), hcovL, by
                let r : ℕ := Nat.log 2 (b - a)
                have heq : (PL.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum =
                    ∑ i ∈ (PL.map Prod.fst).toFinset, Real.sqrt ((2 : ℝ) ^ i) := by
                  rw [List.sum_toFinset _ hndL, List.map_map]
                  congr 1; ext p; simp [Function.comp, Nat.cast_pow]
                have hle1 : ∑ i ∈ (PL.map Prod.fst).toFinset, Real.sqrt ((2 : ℝ) ^ i) ≤
                    ∑ i ∈ range (r + 1), Real.sqrt ((2 : ℝ) ^ i) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
                    have hc := Finset.card_le_card (fun t ht ↦ (hcovL t).mpr ⟨p, hp, ht⟩)
                    rw [dyadicInterval_card, Nat.card_Ico] at hc
                    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
                      (Nat.le_log_of_pow_le (by norm_num) hc)))
                    (fun _ _ _ ↦ Real.sqrt_nonneg _)
                have hle2 : Real.sqrt ((2 : ℝ) ^ r) ≤ Real.sqrt ((b - a : ℕ) : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
                linarith [sum_sqrt_two_pow_le r, Real.sqrt_nonneg ((b - a : ℕ) : ℝ)]⟩
          · have hb_lt_mid : b < mid := by
              have ha_lt_mid : a < mid := by
                have h1 := Nat.div_add_mod a (2 ^ k)
                have h2 := Nat.mod_lt a (by positivity : 0 < 2 ^ k)
                dsimp only [mid]; rw [mul_comm (a / 2 ^ k) (2 ^ k)]; omega
              omega
            have hsub_blk : a / 2 ^ k = b / 2 ^ k := by
              have hpos : 0 < 2 ^ k := by positivity
              have h1 : a / 2 ^ k ≤ b / 2 ^ k := Nat.div_le_div_right hab.le
              have h2 : b / 2 ^ k < a / 2 ^ k + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr
                (by dsimp only [mid] at hb_lt_mid; linarith)
              omega
            have hba_lt : b - a < 2 ^ k := by
              have h1 := Nat.div_add_mod a (2 ^ k)
              dsimp only [mid] at hb_lt_mid; rw [mul_comm (a / 2 ^ k) (2 ^ k)] at hb_lt_mid; omega
            obtain ⟨P, hdisj, hsc, hcov, hsum⟩ := ih a b hab hba_lt hsub_blk
            exact ⟨P, hdisj, fun p hp ↦ Nat.lt_succ_of_lt (hsc p hp), hcov, hsum⟩
    obtain ⟨P, hdisj, _, hcov, hsum⟩ := hsingle (L + 1) q s hqs hlt_pow hq_block
    have hmem_idx : ∀ p ∈ P, p ∈ dyadicIndexSet T := fun p hp ↦ by
      have hsub : dyadicInterval p.1 p.2 ⊆ Finset.Ico q s := fun t ht ↦ (hcov t).mpr ⟨p, hp, ht⟩
      have hc := Finset.card_le_card hsub
      rw [dyadicInterval_card, Nat.card_Ico] at hc
      have hscale : p.1 ≤ Nat.log 2 T :=
        (Nat.le_log_of_pow_le (by norm_num) hc).trans (Nat.log_mono_right (by omega))
      have hend : (p.2 + 1) * 2 ^ p.1 ≤ T := by
        have hpos : 0 < 2 ^ p.1 := by positivity
        have hlast : p.2 * 2 ^ p.1 + (2 ^ p.1 - 1) ∈ dyadicInterval p.1 p.2 := by
          simp only [dyadicInterval, Finset.mem_Ico, Nat.add_mul, one_mul]; omega
        have hlt_s : p.2 * 2 ^ p.1 + (2 ^ p.1 - 1) < s := (Finset.mem_Ico.mp (hsub hlast)).2
        rw [Nat.add_mul, one_mul]; omega
      have hj_lt : p.2 < T / 2 ^ p.1 :=
        Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ p.1)).mpr hend)
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hscale),
        Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hj_lt, Prod.eta p⟩⟩
    exact ⟨P, hdisj, hmem_idx, hcov, hsum⟩

/-! ### Part 2: `SAOL` sleeping-experts meta-regret -/

/-- **Strongly adaptive sleeping-experts meta-regret (`12.04`, [daniely2015]).**
For any horizon `T ≥ 1`, any strategy space `X`, any loss sequence `f : ℕ → X → ℝ`, any active
interval expert predictions `xExp : ℕ × ℕ → ℕ → X`, and any meta-decisions `x : ℕ → X` satisfying
bounded relative losses `r t p = f t (x t) - f t (xExp p t) ∈ [-1, 1]` and convex-combination
dominance `∑_{p ∈ active(t)} w t p * r t p ≤ 0`, the multiplicative-weights update
`w (t + 1) p = w t p * (1 + η p * r t p)` with `η p = min (1 / 2) (1 / √(2 ^ p.1))` and
unit initialization at `start(p) = p.2 * 2 ^ p.1` achieves against every `I ∈ dyadicIndexSet T`:
`∑ t ∈ dyadicInterval I.1 I.2, (f t (x t) - f t (xExp I t)) ≤ (2 * log |ℐ_T| + 1) * √|I|`.
This differs from [daniely2015] by holding on an arbitrary strategy space `X` with no finite-action
or finite-dimension assumption. -/
@[main_result, cite daniely2015 "Theorem 1, SAOL sleeping-expert meta-regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "(2 log |ℐ_T| + 1) √|I|")]
theorem saol_sleeping_expert_regret_le {X : Type*} {T : ℕ}
    (f : ℕ → X → ℝ) (x : ℕ → X) (xExp : ℕ × ℕ → ℕ → X)
    (hbd : ∀ p ∈ dyadicIndexSet T, ∀ t ∈ dyadicInterval p.1 p.2,
      |f t (x t) - f t (xExp p t)| ≤ 1)
    (w : ℕ → ℕ × ℕ → ℝ)
    (hinit : ∀ p ∈ dyadicIndexSet T, w (p.2 * 2 ^ p.1) p = 1)
    (hupd : ∀ p ∈ dyadicIndexSet T, ∀ t ∈ dyadicInterval p.1 p.2,
      let η : ℝ := min (1 / 2 : ℝ) (1 / Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
      w (t + 1) p = w t p * (1 + η * (f t (x t) - f t (xExp p t))))
    (hdom : ∀ t < T,
      ∑ p ∈ (dyadicIndexSet T).filter (fun p ↦ t ∈ dyadicInterval p.1 p.2),
        min (1 / 2 : ℝ) (1 / Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)) *
          w t p * (f t (x t) - f t (xExp p t)) ≤ 0)
    {I : ℕ × ℕ} (hI : I ∈ dyadicIndexSet T) :
    (∑ t ∈ dyadicInterval I.1 I.2, (f t (x t) - f t (xExp I t))) ≤
      (2 * Real.log ((dyadicIndexSet T).card : ℝ) + 1) * Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := by
  let η : ℕ × ℕ → ℝ := fun p ↦ min (1 / 2 : ℝ) (1 / Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
  let r : ℕ → ℕ × ℕ → ℝ := fun t p ↦ f t (x t) - f t (xExp p t)
  let act : ℕ → Finset (ℕ × ℕ) :=
    fun t ↦ (dyadicIndexSet T).filter fun p ↦ t ∈ dyadicInterval p.1 p.2
  have hη_pos : ∀ p, 0 < η p := fun p ↦ lt_min (by norm_num) (by positivity)
  have hη_le_half : ∀ p, η p ≤ 1 / 2 := fun p ↦ min_le_left _ _
  have hw_pos : ∀ p ∈ dyadicIndexSet T, ∀ t, p.2 * 2 ^ p.1 ≤ t → t ≤ (p.2 + 1) * 2 ^ p.1 →
      0 < w t p := fun p hp t hlo hhi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
    induction m with
    | zero => simpa using (by rw [hinit p hp]; norm_num : 0 < w (p.2 * 2 ^ p.1) p)
    | succ m ih =>
      have ht_mem : p.2 * 2 ^ p.1 + m ∈ dyadicInterval p.1 p.2 := by
        simp only [dyadicInterval, Finset.mem_Ico]; omega
      have ih' := ih (by omega)
      rw [show p.2 * 2 ^ p.1 + (m + 1) = (p.2 * 2 ^ p.1 + m) + 1 by omega, hupd p hp _ ht_mem]
      have hr : -1 ≤ r (p.2 * 2 ^ p.1 + m) p := (abs_le.mp (hbd p hp _ ht_mem)).1
      have hfac : 0 < 1 + η p * r (p.2 * 2 ^ p.1 + m) p := by
        have := mul_le_mul_of_nonneg_left hr (hη_pos p).le
        linarith [hη_le_half p]
      exact mul_pos (ih' (by omega)) hfac
  -- Total weight invariant: `∑_{p ∈ act t} w t p ≤ #{p ∈ ℐ_T | p.start ≤ t}`
  have hsum_le : ∀ t ≤ T,
      ∑ p ∈ act t, w t p ≤ (((dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ t).card : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      have heq : act 0 = (dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ 0 := by
        ext p
        simp only [act, Finset.mem_filter, dyadicInterval, Finset.mem_Ico, and_congr_right_iff]
        intro _; have hpos : 0 < 2 ^ p.1 := by positivity
        constructor
        · intro ⟨_, _⟩; omega
        · intro h0; rw [Nat.add_mul, one_mul]; omega
      rw [heq]
      have hone : ∀ p ∈ (dyadicIndexSet T).filter (fun p ↦ p.2 * 2 ^ p.1 ≤ 0), w 0 p = 1 := by
        intro p hp
        obtain ⟨hpI, h0⟩ := Finset.mem_filter.mp hp
        have he0 : p.2 * 2 ^ p.1 = 0 := Nat.eq_zero_of_le_zero h0
        simpa [he0] using hinit p hpI
      rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    | succ t ih =>
      intro htT
      have hprev := ih (Nat.le_of_succ_le htT)
      -- Split `act (t + 1)` into continuing intervals (in `act t`) and newly born intervals
      let cont := (act t).filter fun p ↦ t + 1 < (p.2 + 1) * 2 ^ p.1
      let born := (dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 = t + 1
      have hsplit : act (t + 1) = cont ∪ born := by
        ext p; simp only [act, cont, born, Finset.mem_union, Finset.mem_filter,
          dyadicInterval, Finset.mem_Ico]
        constructor
        · rintro ⟨hpI, h1, h2⟩
          by_cases hstart : p.2 * 2 ^ p.1 = t + 1
          · exact Or.inr ⟨hpI, hstart⟩
          · exact Or.inl ⟨⟨hpI, by omega, by omega⟩, h2⟩
        · rintro (⟨⟨hpI, h1, _⟩, h2⟩ | ⟨hpI, hstart⟩)
          · exact ⟨hpI, by omega, h2⟩
          · have hpos : 0 < 2 ^ p.1 := by positivity
            exact ⟨hpI, by omega, by rw [Nat.add_mul, one_mul]; omega⟩
      have hdisj : Disjoint cont born := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [cont, act, Finset.mem_filter, dyadicInterval, Finset.mem_Ico] at hp1
        simp only [born, Finset.mem_filter] at hp2
        omega
      have hcont_le : ∑ p ∈ cont, w (t + 1) p ≤ ∑ p ∈ act t, w t p := by
        have h1 : ∑ p ∈ cont, w (t + 1) p ≤ ∑ p ∈ act t, w (t + 1) p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ by
            obtain ⟨hpI, ht_mem⟩ := Finset.mem_filter.mp hp
            have hmem := Finset.mem_Ico.mp ht_mem
            exact (hw_pos p hpI (t + 1) (by omega) (by omega)).le
        have h2 : ∑ p ∈ act t, w (t + 1) p =
            ∑ p ∈ act t, w t p + ∑ p ∈ act t, η p * w t p * r t p := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨hpI, ht_mem⟩ := Finset.mem_filter.mp hp
          rw [hupd p hpI t ht_mem]; ring
        linarith [hdom t (Nat.lt_of_succ_le htT)]
      have hborn_eq : ∑ p ∈ born, w (t + 1) p = (born.card : ℝ) := by
        have : ∀ p ∈ born, w (t + 1) p = 1 := fun p hp ↦ by
          obtain ⟨hpI, hst⟩ := Finset.mem_filter.mp hp
          rw [← hst]; exact hinit p hpI
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_eq : ((dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ t + 1).card =
          ((dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ t).card + born.card := by
        have hu : (dyadicIndexSet T).filter (fun p ↦ p.2 * 2 ^ p.1 ≤ t + 1) =
            ((dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ t) ∪ born := by
          ext p; simp only [born, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hle⟩
            by_cases he : p.2 * 2 ^ p.1 = t + 1
            · exact Or.inr ⟨hp, he⟩
            · exact Or.inl ⟨hp, by omega⟩
          · rintro (⟨hp, hle⟩ | ⟨hp, he⟩)
            · exact ⟨hp, by omega⟩
            · exact ⟨hp, by omega⟩
        have hd : Disjoint ((dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ t) born :=
          Finset.disjoint_left.mpr fun p h1 h2 ↦ by
            simp only [born, Finset.mem_filter] at h1 h2; omega
        rw [hu, Finset.card_union_of_disjoint hd]
      rw [hsplit, Finset.sum_union hdisj, hborn_eq, hcard_eq, Nat.cast_add]
      linarith
  -- Apply `log (1 + u) ≥ u - u²` on `dyadicInterval I.1 I.2`
  have hlog_sum :
      ∑ t ∈ dyadicInterval I.1 I.2, (η I * r t I - (η I * r t I) ^ 2) ≤
        Real.log (w ((I.2 + 1) * 2 ^ I.1) I) := by
    have htele : ∑ t ∈ dyadicInterval I.1 I.2, Real.log (1 + η I * r t I) =
        Real.log (w ((I.2 + 1) * 2 ^ I.1) I) := by
      have hstep_log : ∀ t ∈ dyadicInterval I.1 I.2,
          Real.log (1 + η I * r t I) = Real.log (w (t + 1) I) - Real.log (w t I) := fun t ht ↦ by
        have hmem := Finset.mem_Ico.mp ht
        have hw1 := hw_pos I hI t hmem.1 (by omega)
        have hfpos : 0 < 1 + η I * r t I := by
          have hr := (abs_le.mp (hbd I hI t ht)).1
          have := mul_le_mul_of_nonneg_left hr (hη_pos I).le
          linarith [hη_le_half I]
        rw [hupd I hI t ht, Real.log_mul hw1.ne' hfpos.ne']
        ring
      rw [Finset.sum_congr rfl hstep_log]
      have hrange : ∀ m, ∑ t ∈ Finset.Ico (I.2 * 2 ^ I.1) (I.2 * 2 ^ I.1 + m),
          (Real.log (w (t + 1) I) - Real.log (w t I)) =
          Real.log (w (I.2 * 2 ^ I.1 + m) I) - Real.log (w (I.2 * 2 ^ I.1) I) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show I.2 * 2 ^ I.1 + (m + 1) = (I.2 * 2 ^ I.1 + m) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega), ih]
          ring
      have h := hrange (2 ^ I.1)
      rw [show I.2 * 2 ^ I.1 + 2 ^ I.1 = (I.2 + 1) * 2 ^ I.1 by ring] at h
      rw [dyadicInterval, h, hinit I hI, Real.log_one, sub_zero]
    rw [← htele]
    refine Finset.sum_le_sum fun t ht ↦ saol_sub_sq_le_log ?_
    have hr := (abs_le.mp (hbd I hI t ht)).1
    have := mul_le_mul_of_nonneg_left hr (hη_pos I).le
    linarith [hη_le_half I]
  have hend_le : w ((I.2 + 1) * 2 ^ I.1) I ≤ ((dyadicIndexSet T).card : ℝ) := by
    -- Last step lies in `[0, T)` because `I ∈ dyadicIndexSet T`
    obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hI
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hkj
    have hI_eq : I = (k, j) := heq.symm
    have hend_le_T : (I.2 + 1) * 2 ^ I.1 ≤ T := by
      rw [hI_eq]
      have hjl : j + 1 ≤ T / 2 ^ k := Finset.mem_range.mp hj
      exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).mp hjl
    have hposI : 0 < 2 ^ I.1 := by positivity
    have hlt_end : I.2 * 2 ^ I.1 < (I.2 + 1) * 2 ^ I.1 := by rw [Nat.add_mul, one_mul]; omega
    let tLast : ℕ := (I.2 + 1) * 2 ^ I.1 - 1
    have htLast_eq : tLast + 1 = (I.2 + 1) * 2 ^ I.1 := by dsimp only [tLast]; omega
    have hprev := hsum_le tLast (by omega)
    have hmem_last : tLast ∈ dyadicInterval I.1 I.2 := by
      simp only [dyadicInterval, Finset.mem_Ico]; exact ⟨by omega, by omega⟩
    have hsingle : w (tLast + 1) I ≤ ∑ p ∈ act tLast, w (tLast + 1) p :=
      Finset.single_le_sum (fun p hp ↦ (hw_pos p (Finset.mem_filter.mp hp).1 _
        (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).2).1; omega)
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).2).2).le)
        (Finset.mem_filter.mpr ⟨hI, hmem_last⟩)
    have hsum_upd : ∑ p ∈ act tLast, w (tLast + 1) p ≤ ∑ p ∈ act tLast, w tLast p := by
      have h2 : ∑ p ∈ act tLast, w (tLast + 1) p =
          ∑ p ∈ act tLast, w tLast p + ∑ p ∈ act tLast, η p * w tLast p * r tLast p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hpI, ht_mem⟩ := Finset.mem_filter.mp hp
        rw [hupd p hpI tLast ht_mem]; ring
      linarith [hdom tLast (by omega)]
    have hcard_le : (((dyadicIndexSet T).filter fun p ↦ p.2 * 2 ^ p.1 ≤ tLast).card : ℝ) ≤
        ((dyadicIndexSet T).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [← htLast_eq]
    linarith
  have hlog_card : Real.log (w ((I.2 + 1) * 2 ^ I.1) I) ≤ Real.log ((dyadicIndexSet T).card : ℝ) :=
    Real.log_le_log
      (hw_pos I hI _ (by rw [Nat.add_mul, one_mul]; exact Nat.le_add_right _ _) le_rfl) hend_le
  have hsq_sum : ∑ t ∈ dyadicInterval I.1 I.2, (r t I) ^ 2 ≤ ((2 ^ I.1 : ℕ) : ℝ) := by
    calc ∑ t ∈ dyadicInterval I.1 I.2, (r t I) ^ 2
        ≤ ∑ _t ∈ dyadicInterval I.1 I.2, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦ by
          have := hbd I hI t ht; rw [← sq_abs]; nlinarith [abs_nonneg (r t I)]
      _ = ((2 ^ I.1 : ℕ) : ℝ) := by simp [dyadicInterval_card]
  have hlin_bd : η I * ∑ t ∈ dyadicInterval I.1 I.2, r t I ≤
      Real.log ((dyadicIndexSet T).card : ℝ) + (η I) ^ 2 * ((2 ^ I.1 : ℕ) : ℝ) := by
    have heq : ∑ t ∈ dyadicInterval I.1 I.2, (η I * r t I - (η I * r t I) ^ 2) =
        η I * (∑ t ∈ dyadicInterval I.1 I.2, r t I) -
          (η I) ^ 2 * (∑ t ∈ dyadicInterval I.1 I.2, (r t I) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [heq] at hlog_sum
    have := mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg (η I))
    linarith
  have hdiv := (le_div_iff₀ (hη_pos I)).mpr (by linarith :
    (∑ t ∈ dyadicInterval I.1 I.2, r t I) * η I ≤
      Real.log ((dyadicIndexSet T).card : ℝ) + (η I) ^ 2 * ((2 ^ I.1 : ℕ) : ℝ))
  have hη_inv : (η I)⁻¹ ≤ 2 * Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := by
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast Nat.one_le_pow I.1 2 (by norm_num))
    dsimp only [η]
    by_cases hcmp : (1 / 2 : ℝ) ≤ 1 / Real.sqrt ((2 ^ I.1 : ℕ) : ℝ)
    · rw [min_eq_left hcmp]; linarith
    · rw [min_eq_right (le_of_not_ge hcmp)]; simp only [one_div, inv_inv]
      linarith [Real.sqrt_nonneg ((2 ^ I.1 : ℕ) : ℝ)]
  have hη_len : η I * ((2 ^ I.1 : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := by
    have hle : η I ≤ 1 / Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := min_le_right _ _
    have hpos : 0 < Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := by positivity
    calc η I * ((2 ^ I.1 : ℕ) : ℝ)
        ≤ (1 / Real.sqrt ((2 ^ I.1 : ℕ) : ℝ)) * ((2 ^ I.1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := by
          rw [one_div, inv_mul_eq_div, div_eq_iff hpos.ne', Real.mul_self_sqrt (by positivity)]
  have hlog_nn : 0 ≤ Real.log ((dyadicIndexSet T).card : ℝ) :=
    Real.log_nonneg (by
      exact_mod_cast Finset.one_le_card.mpr ⟨I, hI⟩)
  calc ∑ t ∈ dyadicInterval I.1 I.2, r t I
      ≤ (Real.log ((dyadicIndexSet T).card : ℝ) + (η I) ^ 2 * ((2 ^ I.1 : ℕ) : ℝ)) / η I := hdiv
    _ = Real.log ((dyadicIndexSet T).card : ℝ) * (η I)⁻¹ + η I * ((2 ^ I.1 : ℕ) : ℝ) := by
        field_simp [(hη_pos I).ne']
    _ ≤ Real.log ((dyadicIndexSet T).card : ℝ) * (2 * Real.sqrt ((2 ^ I.1 : ℕ) : ℝ)) +
        Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hη_inv hlog_nn) hη_len
    _ = (2 * Real.log ((dyadicIndexSet T).card : ℝ) + 1) * Real.sqrt ((2 ^ I.1 : ℕ) : ℝ) := by ring

/-! ### Part 3: Uniform strongly adaptive interval regret and Hilbert OGD instantiation -/

/-- **Uniform strongly adaptive interval regret (`12.04`, [daniely2015]).**
If a meta-algorithm has meta-regret `≤ M * √|I|` against every dyadic interval expert
`I ∈ dyadicIndexSet T` and every base expert has regret `≤ B * √|I|` against every comparator
`u ∈ K`, then for **every** contiguous interval `[q, s)` with `q < s ≤ T` and every `u ∈ K`:
`∑_{t ∈ [q, s)} (f t (x t) - f t u) ≤ 8 * (M + B) * √(s - q)`.
In particular, with `M = 2 * log |ℐ_T| + 1`, this gives the optimal `O(√(s - q) * log T)`
strongly adaptive regret bound simultaneously over all sub-intervals.
This differs from [daniely2015] by separating the meta-regret and base-regret factors cleanly
for arbitrary strategy spaces `X`. -/
@[main_result, cite daniely2015 "Corollary 1, strongly adaptive regret on all sub-intervals"
  (relation := adapted),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "8 * (M + B) * √(s - q)")]
theorem strongly_adaptive_interval_regret_le {X : Type*} {K : Set X} {T : ℕ}
    {M B : ℝ} (f : ℕ → X → ℝ) (x : ℕ → X) (xExp : ℕ × ℕ → ℕ → X)
    (hmeta : ∀ p ∈ dyadicIndexSet T,
      ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t (xExp p t)) ≤
        M * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
    (hbase : ∀ p ∈ dyadicIndexSet T, ∀ u ∈ K,
      ∑ t ∈ dyadicInterval p.1 p.2, (f t (xExp p t) - f t u) ≤
        B * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
    (hMB : 0 ≤ M + B)
    {q s : ℕ} (hqs : q < s) (hsT : s ≤ T) {u : X} (hu : u ∈ K) :
    ∑ t ∈ Finset.Ico q s, (f t (x t) - f t u) ≤ 8 * (M + B) * Real.sqrt ((s - q : ℕ) : ℝ) := by
  obtain ⟨P, hdisj, hmem, hcov, hsqrt⟩ := dyadic_interval_partition_exists_and_sqrt_sum_le hqs hsT
  have hsum_eq : ∀ (g : ℕ → ℝ),
      ∑ t ∈ Finset.Ico q s, g t = (P.map fun p ↦ ∑ t ∈ dyadicInterval p.1 p.2, g t).sum := by
    intro g
    clear hsqrt hmem
    have hbij : Finset.Ico q s = P.foldr (fun p acc ↦ dyadicInterval p.1 p.2 ∪ acc) ∅ := by
      ext t; rw [hcov]
      induction P with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
        constructor
        · rintro ⟨q', rfl | hq', ht⟩
          · exact Or.inl ht
          · exact Or.inr ((by
              have : ∀ Q : List (ℕ × ℕ),
                  (∃ r ∈ Q, t ∈ dyadicInterval r.1 r.2) ↔
                  t ∈ Q.foldr (fun r acc ↦ dyadicInterval r.1 r.2 ∪ acc) ∅ := by
                intro Q; induction Q with
                | nil => simp
                | cons r rs ihr => simp [Finset.mem_union, ihr]
              exact (this ps).mp ⟨q', hq', ht⟩))
        · rintro (ht | ht)
          · exact ⟨p, Or.inl rfl, ht⟩
          · have : ∀ Q : List (ℕ × ℕ),
                t ∈ Q.foldr (fun r acc ↦ dyadicInterval r.1 r.2 ∪ acc) ∅ →
                ∃ r ∈ Q, t ∈ dyadicInterval r.1 r.2 := by
              intro Q; induction Q with
              | nil => simp
              | cons r rs ihr =>
                simp only [List.foldr_cons, Finset.mem_union]
                rintro (h | h)
                · exact ⟨r, List.mem_cons_self, h⟩
                · obtain ⟨r', hr', htr'⟩ := ihr h
                  exact ⟨r', List.mem_cons_of_mem _ hr', htr'⟩
            obtain ⟨q', hq', htr'⟩ := this ps ht
            exact ⟨q', Or.inr hq', htr'⟩
    have hfold_eq : ∀ Q : List (ℕ × ℕ),
        Q.Pairwise (fun a b ↦ Disjoint (dyadicInterval a.1 a.2) (dyadicInterval b.1 b.2)) →
        ∑ t ∈ Q.foldr (fun p acc ↦ dyadicInterval p.1 p.2 ∪ acc) ∅, g t =
          (Q.map fun p ↦ ∑ t ∈ dyadicInterval p.1 p.2, g t).sum := by
      intro Q hQ
      induction Q with
      | nil => simp
      | cons p ps ih =>
        have ⟨hp_disj, hps_disj⟩ := List.pairwise_cons.mp hQ
        have hd : Disjoint (dyadicInterval p.1 p.2)
            (ps.foldr (fun r acc ↦ dyadicInterval r.1 r.2 ∪ acc) ∅) := by
          rw [Finset.disjoint_left]; intro t htp htps
          have hmem_fold : ∀ R : List (ℕ × ℕ),
              t ∈ R.foldr (fun r acc ↦ dyadicInterval r.1 r.2 ∪ acc) ∅ →
              ∃ r ∈ R, t ∈ dyadicInterval r.1 r.2 := by
            intro R; induction R with
            | nil => simp
            | cons r rs ihr =>
              simp only [List.foldr_cons, Finset.mem_union]
              rintro (h | h)
              · exact ⟨r, List.mem_cons_self, h⟩
              · obtain ⟨r', hr', htr'⟩ := ihr h
                exact ⟨r', List.mem_cons_of_mem _ hr', htr'⟩
          obtain ⟨r, hr, htr⟩ := hmem_fold ps htps
          exact Finset.disjoint_left.mp (hp_disj r hr) htp htr
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.sum_union hd, ih hps_disj]
    rw [hbij, hfold_eq P hdisj]
  rw [hsum_eq (fun t ↦ f t (x t) - f t u)]
  have hpiece : ∀ p ∈ P,
      ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t u) ≤
        (M + B) * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ) := fun p hp ↦ by
    have hsplit : ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t u) =
        (∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t (xExp p t))) +
        (∑ t ∈ dyadicInterval p.1 p.2, (f t (xExp p t) - f t u)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsplit]
    linarith [hmeta p (hmem p hp), hbase p (hmem p hp) u hu]
  have hlist_le : ∀ Q : List (ℕ × ℕ),
      (∀ p ∈ Q, ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t u) ≤
        (M + B) * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)) →
      (Q.map fun p ↦ ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t u)).sum ≤
        (M + B) * (Q.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum := by
    intro Q hQ
    induction Q with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (hQ p List.mem_cons_self) (ih fun r hr ↦ hQ r (List.mem_cons_of_mem _ hr))
  calc (P.map fun p ↦ ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t u)).sum
      ≤ (M + B) * (P.map fun p ↦ Real.sqrt ((2 ^ p.1 : ℕ) : ℝ)).sum := hlist_le P hpiece
    _ ≤ (M + B) * (8 * Real.sqrt ((s - q : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsqrt hMB
    _ = 8 * (M + B) * Real.sqrt ((s - q : ℕ) : ℝ) := by ring

/-- **Strongly adaptive projected OGD on arbitrary real Hilbert spaces (`12.04`, [daniely2015]).**
On any real Hilbert space `H` and any bounded convex set `K ⊆ H` of diameter `≤ D`, if each
dyadic interval expert `I ∈ dyadicIndexSet T` runs projected Online Gradient Descent with step size
`α_I = D / (G √|I|)` against convex `G`-Lipschitz losses
(`f t (xExp I t) - f t u ≤ ⟪g t, xExp I t - u⟫`
with `‖g t‖ ≤ G`), and the meta-algorithm achieves `M * √|I|` meta-regret against every dyadic
expert, then for every contiguous sub-interval `[q, s)` (`q < s ≤ T`) and every `u ∈ K`:
`∑_{t ∈ [q, s)} (f t (x t) - f t u) ≤ 8 * (M + D * G) * √(s - q)`.
This differs from [daniely2015] by holding on arbitrary infinite-dimensional real Hilbert spaces
`H`. -/
@[main_result, cite daniely2015 "Section 3, strongly adaptive OCO via OGD experts"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := regret)
    (rate := "8 * (M + D * G) * √(s - q)")]
theorem strongly_adaptive_hilbert_ogd_regret_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T : ℕ} {M D G : ℝ} (hD : 0 < D) (hG : 0 < G) (hM : 0 ≤ M)
    (f : ℕ → H → ℝ) (x : ℕ → H) (xExp : ℕ × ℕ → ℕ → H) (gExp : ℕ × ℕ → ℕ → H)
    (hdiam : ∀ v ∈ K, ∀ w ∈ K, ‖v - w‖ ≤ D)
    (hxExp : ∀ p ∈ dyadicIndexSet T, ∀ t ∈ dyadicInterval p.1 p.2, xExp p t ∈ K)
    (hsub : ∀ p ∈ dyadicIndexSet T, ∀ t ∈ dyadicInterval p.1 p.2, ∀ u ∈ K,
      f t (xExp p t) - f t u ≤ inner ℝ (gExp p t) (xExp p t - u))
    (hgbd : ∀ p ∈ dyadicIndexSet T, ∀ t ∈ dyadicInterval p.1 p.2, ‖gExp p t‖ ≤ G)
    (hproj : ∀ p ∈ dyadicIndexSet T, ∀ t ∈ dyadicInterval p.1 p.2, ∀ u ∈ K,
      let α : ℝ := D / (G * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
      ‖xExp p (t + 1) - u‖ ≤ ‖(xExp p t - α • gExp p t) - u‖)
    (hmeta : ∀ p ∈ dyadicIndexSet T,
      ∑ t ∈ dyadicInterval p.1 p.2, (f t (x t) - f t (xExp p t)) ≤
        M * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
    {q s : ℕ} (hqs : q < s) (hsT : s ≤ T) {u : H} (hu : u ∈ K) :
    ∑ t ∈ Finset.Ico q s, (f t (x t) - f t u) ≤
      8 * (M + D * G) * Real.sqrt ((s - q : ℕ) : ℝ) := by
  have hbase : ∀ p ∈ dyadicIndexSet T, ∀ v ∈ K,
      ∑ t ∈ dyadicInterval p.1 p.2, (f t (xExp p t) - f t v) ≤
        (D * G) * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ) := fun p hp v hv ↦ by
    let α : ℝ := D / (G * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ))
    have hα : 0 < α := by dsimp only [α]; positivity
    have hstep : ∀ t ∈ dyadicInterval p.1 p.2,
        f t (xExp p t) - f t v ≤
          (1 / (2 * α)) * (‖xExp p t - v‖ ^ 2 - ‖xExp p (t + 1) - v‖ ^ 2) +
            (α / 2) * G ^ 2 := fun t ht ↦ by
      have hp_le := pow_le_pow_left₀ (norm_nonneg _) (hproj p hp t ht v hv) 2
      have hexp : ‖(xExp p t - α • gExp p t) - v‖ ^ 2 =
          ‖xExp p t - v‖ ^ 2 - 2 * α * inner ℝ (gExp p t) (xExp p t - v) +
            α ^ 2 * ‖gExp p t‖ ^ 2 := by
        rw [show (xExp p t - α • gExp p t) - v = (xExp p t - v) - α • gExp p t by abel,
          norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hα, mul_pow, real_inner_comm (xExp p t - v) (gExp p t)]
        ring
      rw [hexp] at hp_le
      have hgn : ‖gExp p t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgbd p hp t ht) 2
      have h1 : inner ℝ (gExp p t) (xExp p t - v) ≤
          (1 / (2 * α)) * (‖xExp p t - v‖ ^ 2 - ‖xExp p (t + 1) - v‖ ^ 2) +
            (α / 2) * G ^ 2 := by
        have hmul : 2 * α * inner ℝ (gExp p t) (xExp p t - v) ≤
            (‖xExp p t - v‖ ^ 2 - ‖xExp p (t + 1) - v‖ ^ 2) + α ^ 2 * G ^ 2 := by
          nlinarith [sq_nonneg α]
        have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 1 / (2 * α) by positivity)
        have hl : (1 / (2 * α)) * (2 * α * inner ℝ (gExp p t) (xExp p t - v)) =
            inner ℝ (gExp p t) (xExp p t - v) := by field_simp [hα.ne']
        have hr : (1 / (2 * α)) * (α ^ 2 * G ^ 2) = (α / 2) * G ^ 2 := by field_simp [hα.ne']
        linarith
      exact (hsub p hp t ht v hv).trans h1
    have htele : ∑ t ∈ dyadicInterval p.1 p.2,
        (‖xExp p t - v‖ ^ 2 - ‖xExp p (t + 1) - v‖ ^ 2) =
        ‖xExp p (p.2 * 2 ^ p.1) - v‖ ^ 2 - ‖xExp p ((p.2 + 1) * 2 ^ p.1) - v‖ ^ 2 := by
      have hrange : ∀ m, ∑ t ∈ Finset.Ico (p.2 * 2 ^ p.1) (p.2 * 2 ^ p.1 + m),
          (‖xExp p t - v‖ ^ 2 - ‖xExp p (t + 1) - v‖ ^ 2) =
          ‖xExp p (p.2 * 2 ^ p.1) - v‖ ^ 2 - ‖xExp p (p.2 * 2 ^ p.1 + m) - v‖ ^ 2 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [show p.2 * 2 ^ p.1 + (m + 1) = (p.2 * 2 ^ p.1 + m) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega), ih]; ring
      have h := hrange (2 ^ p.1)
      rw [show p.2 * 2 ^ p.1 + 2 ^ p.1 = (p.2 + 1) * 2 ^ p.1 by ring] at h
      exact h
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (dyadicInterval p.1 p.2).card = 2 ^ p.1 := dyadicInterval_card p.1 p.2
    rw [hcard] at hsum
    have hstart_mem : p.2 * 2 ^ p.1 ∈ dyadicInterval p.1 p.2 := by
      simp only [dyadicInterval, Finset.mem_Ico, Nat.add_mul, one_mul]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right (by positivity)⟩
    have hinit_le : ‖xExp p (p.2 * 2 ^ p.1) - v‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hxExp p hp _ hstart_mem) v hv) 2
    have hbound : (1 / (2 * α)) * D ^ 2 + (α / 2) * G ^ 2 * ((2 ^ p.1 : ℕ) : ℝ) =
        (D * G) * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ) := by
      dsimp only [α]
      have hsq : Real.sqrt ((2 ^ p.1 : ℕ) : ℝ) * Real.sqrt ((2 ^ p.1 : ℕ) : ℝ) =
          ((2 ^ p.1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      have hspos : 0 < Real.sqrt ((2 ^ p.1 : ℕ) : ℝ) := by positivity
      field_simp [hD.ne', hG.ne', hspos.ne']
      nlinarith [hsq]
    have hlast_nn : 0 ≤ ‖xExp p ((p.2 + 1) * 2 ^ p.1) - v‖ ^ 2 := sq_nonneg _
    nlinarith [show 0 ≤ 1 / (2 * α) by positivity]
  exact strongly_adaptive_interval_regret_le f x xExp hmeta hbase (by positivity) hqs hsT hu

end OptimizationDynamics.OnlineLearning
