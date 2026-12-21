/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoIntegral

/-! # Refined Simple-Process Time Grids (`4.20`)

Provides finite time-grid decompositions `refinedGrid` of `[0, t]` (`0 < t`) for finite families
of `TBoundedSP` simple processes, together with single-interval constructors `singleIocT` and
telescoping grid identities `itoSimpleProcess_at_grid` / `scalarDriftSimple_at_grid`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.Multidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- A single-interval `(a, b] × Ω` step process as an element of `TBoundedSP T ℱ`. -/
noncomputable def singleIocT (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : Measurable[ℱ a] c) (hc_b : ∃ C : ℝ, ∀ ω, |c ω| ≤ C) :
    TBoundedSP T ℱ :=
  ⟨{ valueBot := 0
     value := Finsupp.single (a, b) c
     le_of_mem_support_value := fun p hp ↦ by
       have := Finsupp.support_single_subset hp
       simp only [Finset.mem_singleton] at this
       rw [this]; exact hab
     bounded_valueBot := ⟨0, fun _ ↦ by simp⟩
     bounded_value := by
       obtain ⟨C, hC⟩ := hc_b
       refine ⟨C, fun p hp ω ↦ ?_⟩
       have := Finsupp.support_single_subset hp
       simp only [Finset.mem_singleton] at this
       subst this
       simpa [Finsupp.single_eq_same, Real.norm_eq_abs] using hC ω
     measurable_value' := fun p hp ↦ by
       have := Finsupp.support_single_subset hp
       simp only [Finset.mem_singleton] at this
       subst this
       simpa [Finsupp.single_eq_same] using hc_m },
    fun p hp ↦ by
      have := Finsupp.support_single_subset hp
      simp only [Finset.mem_singleton] at this
      rw [this]; exact hbT⟩

lemma coeFn_singleIocT (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : Measurable[ℱ a] c) (hc_b : ∃ C : ℝ, ∀ ω, |c ω| ≤ C) (s : ℝ≥0) (ω : Ω) :
    ⇑(singleIocT T ℱ hab hbT c hc_m hc_b).val s ω =
      (Set.Ioc a b).indicator (fun _ ↦ c ω) s := by
  by_cases hs : s = 0
  · subst hs
    simp [SimpleProcess.apply_eq, singleIocT, bot_eq_zero']
  · have hns : s ∉ ({⊥} : Set ℝ≥0) := by
      simp only [Set.mem_singleton_iff, bot_eq_zero']
      exact hs
    rw [SimpleProcess.apply_eq, Set.indicator_of_notMem hns, zero_add]
    change (Finsupp.single (a, b) c).sum
      (fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) s) = _
    rw [Finsupp.sum_single_index (by simp)]

lemma itoSimpleProcess_singleIocT {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ u, Measurable (B u))
    (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : Measurable[ℱ a] c) (hc_b : ∃ C : ℝ, ∀ ω, |c ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    itoSimpleProcess hBmeas (singleIocT T ℱ hab hbT c hc_m hc_b).val t ω =
      c ω * (B (min b t) ω - B (min a t) ω) := by
  rw [itoSimpleProcess_apply]
  change (Finsupp.single (a, b) c).sum (fun p v ↦ v ω * (B (min p.2 t) ω - B (min p.1 t) ω)) = _
  rw [Finsupp.sum_single_index (by simp)]

lemma nat_succ_div_mod {k n : ℕ} (hn : 0 < n) :
    (k % n + 1 = n → (k + 1) / n = k / n + 1 ∧ (k + 1) % n = 0) ∧
    (k % n + 1 ≠ n → (k + 1) / n = k / n ∧ (k + 1) % n = k % n + 1) := by
  have hk := Nat.div_add_mod k n
  constructor
  · intro h
    have hmul : k + 1 = n * (k / n + 1) := by linarith
    rw [hmul, Nat.mul_div_right _ hn, Nat.mul_mod_right]
    exact ⟨rfl, rfl⟩
  · intro h
    have hlt : k % n + 1 < n := lt_of_le_of_ne (Nat.mod_lt k hn) h
    have hadd : k + 1 = (k % n + 1) + n * (k / n) := by linarith
    rw [hadd, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, rfl⟩

/-- Refined time grid subdividing all endpoints of `(U, V)` on `[0, t]` into subintervals of
length `≤ t / n` (`0 < n`, `0 < t`). -/
def refinedGrid {m d : ℕ} (U : Fin d → SimpleProcess ℝ ℱ)
    (V : Fin d → Fin m → SimpleProcess ℝ ℱ) {t : ℝ≥0} (ht : 0 < t) (n : ℕ) (hn : 0 < n) :
    Σ K : ℕ, {u : Fin (K + 1) → ℝ≥0 //
      0 < K ∧ StrictMono u ∧ u 0 = 0 ∧ u (Fin.last K) = t ∧
        (∀ k : Fin K, (u k.succ : ℝ) - u k.castSucc ≤ (t : ℝ) / n) ∧
        (∀ a, ∀ p ∈ (U a).value.support,
          (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t)) ∧
        (∀ a j, ∀ p ∈ (V a j).value.support,
          (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))} := by
  let suppU : Finset (ℝ≥0 × ℝ≥0) := Finset.univ.biUnion fun a ↦ (U a).value.support
  let suppV : Finset (ℝ≥0 × ℝ≥0) :=
    Finset.univ.biUnion fun p : Fin d × Fin m ↦ (V p.1 p.2).value.support
  let supp := suppU ∪ suppV
  let S : Finset ℝ≥0 :=
    insert 0 (insert t (supp.image (fun p ↦ min p.1 t) ∪ supp.image (fun p ↦ min p.2 t)))
  have hS_pos : 2 ≤ S.card := by
    have h0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
    have ht_mem : t ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsub : ({0, t} : Finset ℝ≥0) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({0, t} : Finset ℝ≥0).card = 2 := Finset.card_pair ht.ne
    exact h2 ▸ Finset.card_le_card hsub
  let M := S.card - 1
  have hM_pos : 0 < M := by omega
  have hcard : S.card = M + 1 := (Nat.sub_add_cancel (by omega : 0 < S.card)).symm
  let tau : Fin (M + 1) ↪o ℝ≥0 :=
    (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans (S.orderEmbOfFin rfl)
  have htau0 : tau 0 = 0 := by
    have hk0 : (0 : ℝ≥0) ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]; exact Finset.mem_insert_self _ _
    obtain ⟨k, hk⟩ := hk0
    have hle : tau 0 ≤ tau ⟨k.1, hcard ▸ k.2⟩ := tau.monotone (Fin.zero_le _)
    have hval : tau ⟨k.1, hcard ▸ k.2⟩ = 0 := by simpa [tau] using hk
    exact le_antisymm (hval ▸ hle) bot_le
  have htau_last : tau (Fin.last M) = t := by
    have ht_mem : t ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have het : tau (Fin.last M) ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have h_le_t : ∀ x ∈ S, x ≤ t := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
      · exact bot_le
      · exact le_rfl
      · exact min_le_right _ _
      · exact min_le_right _ _
    have h1 : tau (Fin.last M) ≤ t := h_le_t _ het
    have hkt : t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]; exact ht_mem
    obtain ⟨k, hk⟩ := hkt
    have hval : tau ⟨k.1, hcard ▸ k.2⟩ = t := by simpa [tau] using hk
    have h2 : t ≤ tau (Fin.last M) := hval ▸ tau.monotone (Fin.le_last _)
    exact le_antisymm h1 h2
  let tauN : ℕ → ℝ≥0 := fun r ↦ if hr : r ≤ M then tau ⟨r, Nat.lt_succ_of_le hr⟩ else t
  have htauN_le : ∀ {a b}, a ≤ b → b ≤ M → tauN a ≤ tauN b := by
    intro a b hab hbM
    have haM : a ≤ M := hab.trans hbM
    dsimp [tauN]
    rw [dite_eq_left haM, dite_eq_left hbM]
    exact tau.monotone (by simp [Fin.le_def, hab])
  have htauN_lt : ∀ {r}, r < M → tauN r < tauN (r + 1) := by
    intro r hr
    dsimp [tauN]
    rw [dite_eq_left hr.le, dite_eq_left (Nat.succ_le_of_lt hr)]
    exact tau.strictMono (by simp [Fin.lt_def])
  have htauN_M : tauN M = t := by
    dsimp [tauN]
    rw [dite_eq_left (le_refl M)]
    exact htau_last
  let K := M * n
  have hK_pos : 0 < K := Nat.mul_pos hM_pos hn
  let uVal : ℕ → ℝ≥0 := fun k ↦
    if k < K then
      tauN (k / n) + ((k % n : ℕ) : ℝ≥0) / n * (tauN (k / n + 1) - tauN (k / n))
    else t
  let u : Fin (K + 1) → ℝ≥0 := fun k ↦ uVal k.1
  have hu_step_lt : ∀ k : ℕ, k < K → uVal k < uVal (k + 1) := by
    intro k hk
    dsimp [uVal]
    have hn_pos : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn
    have hr : k / n < M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
    have h_diff_pos : 0 < tauN (k / n + 1) - tauN (k / n) :=
      tsub_pos_of_lt (htauN_lt hr)
    by_cases hk1 : k + 1 < K
    · rw [ite_eq_left hk, ite_eq_left hk1]
      by_cases hmod : k % n + 1 = n
      · obtain ⟨hdiv1, hmod1⟩ := (nat_succ_div_mod hn).1 hmod
        rw [hdiv1, hmod1]
        have hq_lt : ((k % n : ℕ) : ℝ≥0) / n < 1 := by
          rw [div_lt_one hn_pos]; exact Nat.cast_lt.mpr (Nat.mod_lt k hn)
        have hlt := mul_lt_mul_of_pos_right hq_lt h_diff_pos
        rw [one_mul] at hlt
        have h_add : tauN (k / n) + (tauN (k / n + 1) - tauN (k / n)) = tauN (k / n + 1) :=
          add_tsub_cancel_of_le (htauN_le (Nat.le_succ _) hr)
        simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
        exact (add_lt_add_right hlt (tauN (k / n))).trans_eq h_add
      · obtain ⟨hdiv1, hmod1⟩ := (nat_succ_div_mod hn).2 hmod
        rw [hdiv1, hmod1]
        have hql : ((k % n : ℕ) : ℝ≥0) / n < ((k % n + 1 : ℕ) : ℝ≥0) / n :=
          div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hn_pos
        exact add_lt_add_right (mul_lt_mul_of_pos_right hql h_diff_pos) _
    · rw [ite_eq_left hk, ite_eq_right hk1]
      have hq_lt : ((k % n : ℕ) : ℝ≥0) / n < 1 := by
        rw [div_lt_one hn_pos]; exact Nat.cast_lt.mpr (Nat.mod_lt k hn)
      have hlt := mul_lt_mul_of_pos_right hq_lt h_diff_pos
      rw [one_mul] at hlt
      have h_add : tauN (k / n) + (tauN (k / n + 1) - tauN (k / n)) = tauN (k / n + 1) :=
        add_tsub_cancel_of_le (htauN_le (Nat.le_succ _) hr)
      have hle_t : tauN (k / n + 1) ≤ t := by
        rw [← htauN_M]; exact htauN_le hr (le_refl M)
      exact ((add_lt_add_right hlt (tauN (k / n))).trans_eq h_add).trans_le hle_t
  have hu_strict : StrictMono u :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ hu_step_lt k.1 k.isLt
  have hr_mul_lt : ∀ r : Fin (M + 1), r.1 * n < K + 1 := by
    intro r
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp r.2) with h | h
    · exact Nat.lt_succ_of_lt (Nat.mul_lt_mul_of_pos_right h hn)
    · rw [h]; exact Nat.lt_succ_self _
  have hu_tau : ∀ r : Fin (M + 1), u ⟨r.1 * n, hr_mul_lt r⟩ = tau r := by
    intro r
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp r.2) with h | h
    · dsimp [u, uVal]
      have hmul : r.1 * n < K := Nat.mul_lt_mul_of_pos_right h hn
      rw [ite_eq_left hmul, Nat.mul_div_left _ hn, Nat.mul_mod_left]
      simp [tauN, h.le]
    · dsimp [u, uVal]
      have hmul : ¬ (r.1 * n < K) := by rw [h]; exact lt_irrefl _
      rw [ite_eq_right hmul, ← htau_last]
      congr 1; ext; simp [h]
  refine ⟨K, u, hK_pos, hu_strict, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [htau0] using hu_tau 0
  · dsimp [u, uVal]
    rw [ite_eq_right (lt_irrefl K)]
  · intro k
    have hk : k.1 < K := k.isLt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr : k.1 / n < M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
    have hle : (tauN (k.1 / n) : ℝ) ≤ tauN (k.1 / n + 1) :=
      by exact_mod_cast htauN_le (Nat.le_succ _) hr
    have hτ1 : (tauN (k.1 / n + 1) : ℝ) ≤ t := by
      rw [← htauN_M]; exact_mod_cast htauN_le hr (le_refl M)
    have hτ0 : (0 : ℝ) ≤ tauN (k.1 / n) := (tauN _).coe_nonneg
    dsimp [u, uVal]
    by_cases hk1 : k.1 + 1 < K
    · rw [ite_eq_left hk, ite_eq_left hk1]
      by_cases hmod : k.1 % n + 1 = n
      · obtain ⟨hdiv1, hmod1⟩ := (nat_succ_div_mod hn).1 hmod
        rw [hdiv1, hmod1]
        simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, NNReal.coe_add, NNReal.coe_mul,
          NNReal.coe_div, NNReal.coe_natCast]
        have hsub : ((tauN (k.1 / n + 1) : ℝ) -
            ((tauN (k.1 / n) : ℝ) + ((k.1 % n : ℕ) : ℝ) / n *
              ↑(tauN (k.1 / n + 1) - tauN (k.1 / n)))) =
            (1 - ((k.1 % n : ℕ) : ℝ) / n) *
              ((tauN (k.1 / n + 1) : ℝ) - tauN (k.1 / n)) := by
          rw [NNReal.coe_sub (htauN_le (Nat.le_succ _) hr)]; ring
        rw [hsub, show (1 - ((k.1 % n : ℕ) : ℝ) / n) = 1 / n by
          have hcast : ((k.1 % n : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hmod
          rw [← hcast]; field_simp; ring]
        calc 1 / (n : ℝ) * ((tauN (k.1 / n + 1) : ℝ) - tauN (k.1 / n))
            ≤ 1 / (n : ℝ) * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (t : ℝ) / n := by ring
      · obtain ⟨hdiv1, hmod1⟩ := (nat_succ_div_mod hn).2 hmod
        rw [hdiv1, hmod1]
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
          NNReal.coe_sub (htauN_le (Nat.le_succ _) hr)]
        have hsub : ((tauN (k.1 / n) : ℝ) + ((k.1 % n + 1 : ℕ) : ℝ) / n *
              ((tauN (k.1 / n + 1) : ℝ) - tauN (k.1 / n))) -
            ((tauN (k.1 / n) : ℝ) + ((k.1 % n : ℕ) : ℝ) / n *
              ((tauN (k.1 / n + 1) : ℝ) - tauN (k.1 / n))) =
            (1 / n) * ((tauN (k.1 / n + 1) : ℝ) - tauN (k.1 / n)) := by
          push_cast; ring
        rw [hsub]
        calc (1 / (n : ℝ)) * ((tauN (k.1 / n + 1) : ℝ) - tauN (k.1 / n))
            ≤ 1 / (n : ℝ) * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (t : ℝ) / n := by ring
    · have hk_eq : k.1 + 1 = K := by omega
      rw [ite_eq_left hk, ite_eq_right hk1]
      have hdiv : k.1 / n = M - 1 := by
        have h1 : (M - 1) * n ≤ k.1 := by
          have : M * n = (M - 1) * n + n := by
            conv_lhs => rw [show M = (M - 1) + 1 by omega, add_mul, one_mul]
          omega
        exact Nat.le_antisymm (Nat.le_pred_of_lt hr) (Nat.le_div_iff_mul_le hn |>.mpr h1)
      have hmod : k.1 % n = n - 1 := by
        have hdm := Nat.div_add_mod k.1 n
        rw [hdiv, mul_comm] at hdm
        have hK : M * n = (M - 1) * n + n := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, add_mul, one_mul]
        omega
      have htau_next : tauN (k.1 / n + 1) = t := by
        rw [show k.1 / n + 1 = M by omega]; exact htauN_M
      have htau_le_t : tauN (k.1 / n) ≤ t := htau_next ▸ htauN_le (Nat.le_succ _) hr
      rw [htau_next]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_sub htau_le_t]
      have h_coeff : (1 - ((k.1 % n : ℕ) : ℝ) / n) = 1 / n := by
        rw [hmod]
        have : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (Nat.sub_add_cancel hn)
        field_simp; linarith
      calc (t : ℝ) - ((tauN (k.1 / n) : ℝ) + ((k.1 % n : ℕ) : ℝ) / n *
            ((t : ℝ) - tauN (k.1 / n)))
          = (1 - ((k.1 % n : ℕ) : ℝ) / n) * ((t : ℝ) - tauN (k.1 / n)) := by ring
        _ = (1 / n) * ((t : ℝ) - tauN (k.1 / n)) := by rw [h_coeff]
        _ ≤ (1 / n) * t := mul_le_mul_of_nonneg_left (sub_le_self _ hτ0) (by positivity)
        _ = (t : ℝ) / n := by ring
  · intro a p hp
    have hmem : p ∈ supp :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hp⟩)
    have h1 : min p.1 t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem)))
    have h2 : min p.2 t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)))
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    let r₁ : Fin (M + 1) := ⟨k₁.1, hcard ▸ k₁.2⟩
    let r₂ : Fin (M + 1) := ⟨k₂.1, hcard ▸ k₂.2⟩
    refine ⟨⟨⟨r₁.1 * n, hr_mul_lt r₁⟩, ?_⟩, ⟨⟨r₂.1 * n, hr_mul_lt r₂⟩, ?_⟩⟩
    · exact (hu_tau r₁).trans
        (by dsimp [tau]; exact (congrArg (S.orderEmbOfFin rfl) (Fin.ext rfl)).trans hk₁)
    · exact (hu_tau r₂).trans
        (by dsimp [tau]; exact (congrArg (S.orderEmbOfFin rfl) (Fin.ext rfl)).trans hk₂)
  · intro a j p hp
    have hmem : p ∈ supp := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(a, j), Finset.mem_univ _, hp⟩)
    have h1 : min p.1 t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem)))
    have h2 : min p.2 t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)))
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    let r₁ : Fin (M + 1) := ⟨k₁.1, hcard ▸ k₁.2⟩
    let r₂ : Fin (M + 1) := ⟨k₂.1, hcard ▸ k₂.2⟩
    refine ⟨⟨⟨r₁.1 * n, hr_mul_lt r₁⟩, ?_⟩, ⟨⟨r₂.1 * n, hr_mul_lt r₂⟩, ?_⟩⟩
    · exact (hu_tau r₁).trans
        (by dsimp [tau]; exact (congrArg (S.orderEmbOfFin rfl) (Fin.ext rfl)).trans hk₁)
    · exact (hu_tau r₂).trans
        (by dsimp [tau]; exact (congrArg (S.orderEmbOfFin rfl) (Fin.ext rfl)).trans hk₂)

lemma itoSimpleProcess_at_grid {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ s, Measurable (B s))
    (W : SimpleProcess ℝ ℱ) {t : ℝ≥0} {K : ℕ} {u : Fin (K + 1) → ℝ≥0}
    (hu : StrictMono u) (hut : u (Fin.last K) = t)
    (h_grid : ∀ p ∈ W.value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (i : Fin (K + 1)) (ω : Ω) :
    itoSimpleProcess hBmeas W (u i) ω =
      ∑ k : Fin K, if k.1 < i.1 then
        stepCoeff W u t k ω * (B (u k.succ) ω - B (u k.castSucc) ω) else 0 := by
  have hi_le : u i ≤ t := hut ▸ hu.monotone (Fin.le_last i)
  have hsub : ∀ p ∈ W.value.support,
      (∃ k, u k = min p.1 (u i)) ∧ (∃ k, u k = min p.2 (u i)) := by
    intro p hp
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := h_grid p hp
    refine ⟨⟨min k₁ i, ?_⟩, ⟨min k₂ i, ?_⟩⟩
    · rw [hu.monotone.map_min, hk₁, min_assoc, min_eq_right hi_le]
    · rw [hu.monotone.map_min, hk₂, min_assoc, min_eq_right hi_le]
  rw [itoSimpleProcess_eq_gridSum hBmeas W hu hsub ω]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k.1 < i.1
  · rw [ite_eq_left hki]
    congr 1
    unfold stepCoeff
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hk_succ_le : u k.succ ≤ u i := hu.monotone (Fin.le_def.mpr hki)
    have h_l : min p.1 (u i) ≤ u k.castSucc ↔ min p.1 t ≤ u k.castSucc := by
      have h_eq : min p.1 (u i) = min (min p.1 t) (u i) := by rw [min_assoc, min_eq_right hi_le]
      rw [h_eq, min_le_iff]
      have hk_lt : u k.castSucc < u i := hu (Fin.lt_def.mpr hki)
      exact ⟨fun h ↦ h.elim id (fun h ↦ absurd h (not_le_of_gt hk_lt)), Or.inl⟩
    have h_r : u k.succ ≤ min p.2 (u i) ↔ u k.succ ≤ min p.2 t := by
      have h_eq : min p.2 (u i) = min (min p.2 t) (u i) := by rw [min_assoc, min_eq_right hi_le]
      rw [h_eq, le_min_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hk_succ_le⟩⟩
    by_cases h1 : min p.1 t ≤ u k.castSucc <;> by_cases h2 : u k.succ ≤ min p.2 t
    · simp [(h_l.mpr h1), (h_r.mpr h2), h1, h2]
    · have h2' : ¬ u k.succ ≤ min p.2 (u i) := mt h_r.mp h2
      simp [h2, h2']
    · have h1' : ¬ min p.1 (u i) ≤ u k.castSucc := mt h_l.mp h1
      simp [h1, h1']
    · have h1' : ¬ min p.1 (u i) ≤ u k.castSucc := mt h_l.mp h1
      simp [h1, h1']
  · rw [ite_eq_right hki]
    have hik : u i ≤ u k.castSucc := hu.monotone (Fin.le_def.mpr (Nat.le_of_not_lt hki))
    have h_zero : stepCoeff W u (u i) k ω = 0 := by
      unfold stepCoeff
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : ¬ (min p.1 (u i) ≤ u k.castSucc ∧ u k.succ ≤ min p.2 (u i)) := by
        rintro ⟨_, h2⟩
        have hlt : u k.castSucc < u k.succ := hu k.castSucc_lt_succ
        have : u i < min p.2 (u i) := hik.trans_lt (hlt.trans_le h2)
        exact absurd this (not_lt_of_ge (min_le_right _ _))
      exact ite_eq_right fun h ↦ absurd h hnot
    rw [h_zero, zero_mul]

lemma scalarDriftSimple_at_grid (W : SimpleProcess ℝ ℱ) {t : ℝ≥0} {K : ℕ}
    {u : Fin (K + 1) → ℝ≥0} (hu : StrictMono u) (hut : u (Fin.last K) = t)
    (h_grid : ∀ p ∈ W.value.support, (∃ k, u k = min p.1 t) ∧ (∃ k, u k = min p.2 t))
    (i : Fin (K + 1)) (ω : Ω) :
    scalarDriftSimple W (u i) ω =
      ∑ k : Fin K, if k.1 < i.1 then
        stepCoeff W u t k ω * ((u k.succ : ℝ) - u k.castSucc) else 0 := by
  have heq : ∀ s, scalarDriftSimple W s ω =
      itoSimpleProcess (B := fun (r : ℝ≥0) (_ : Ω) ↦ (r : ℝ)) (fun _ ↦ measurable_const) W s ω :=
    fun s ↦ by rw [itoSimpleProcess_apply]; rfl
  rw [heq]
  exact itoSimpleProcess_at_grid (B := fun (r : ℝ≥0) (_ : Ω) ↦ (r : ℝ))
    (fun _ ↦ measurable_const) W hu hut h_grid i ω

end OptimizationDynamics.Probability.Multidim
