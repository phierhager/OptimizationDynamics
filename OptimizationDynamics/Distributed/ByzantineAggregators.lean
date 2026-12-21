/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Meta.Provenance

/-!
# Byzantine-Robust Aggregators (`21.19`)

This module defines coordinate-wise `f`-trimmed mean aggregation (`trimmedMean1D`, `trimmedMean`,
`[yin2018]`) on `EuclideanSpace ℝ (Fin d)` and proves the deterministic deviation bound
`trimmedMean_byzantine_deviation_le`.
-/

@[expose] public section

namespace OptimizationDynamics.Distributed

noncomputable section

open OptimizationDynamics
open scoped InnerProductSpace

section TrimmedMean

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-dimensional coordinate-wise `f`-trimmed mean (`[yin2018]`): sorts the `|V|` values in
ascending order, drops the `f` smallest and `f` largest entries, and averages the middle
`|V| - 2 f` entries. -/
def trimmedMean1D (f : ℕ) (v : V → ℝ) : ℝ :=
  let L := (Finset.univ.val.map v).sort (· ≤ ·)
  let mid := (L.drop f).take (Fintype.card V - 2 * f)
  ((Fintype.card V - 2 * f : ℕ) : ℝ)⁻¹ * mid.sum

/-- Coordinate-wise `f`-trimmed mean (`[yin2018]`) on `EuclideanSpace ℝ (Fin d)`. -/
def trimmedMean {d : ℕ} (f : ℕ) (g : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ trimmedMean1D f (fun i ↦ g i j)

private lemma trimmedMean1D_eq_sorted_sub {f : ℕ} (hf : 2 * f < Fintype.card V)
    (v : V → ℝ) :
    ∃ (ord : List V),
      ord.Perm Finset.univ.toList ∧
      ord.Nodup ∧
      ord.length = Fintype.card V ∧
      ord.Pairwise (fun i j ↦ v i ≤ v j) ∧
      let T : Finset V := ((ord.drop f).take (Fintype.card V - 2 * f)).toFinset
      T.card = Fintype.card V - 2 * f ∧
      trimmedMean1D f v = (T.card : ℝ)⁻¹ * ∑ i ∈ T, v i := by
  classical
  let r : V → V → Bool := fun i j ↦ decide (v i ≤ v j)
  let ord := Finset.univ.toList.mergeSort r
  have hperm : ord.Perm Finset.univ.toList := Finset.univ.toList.mergeSort_perm r
  have hnodup : ord.Nodup := hperm.symm.nodup (Finset.nodup_toList Finset.univ)
  have hlen : ord.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have htotal : ∀ a b : V, r a b = true ∨ r b a = true := fun a b ↦ by
    simp only [r, decide_eq_true_eq]; exact le_total (v a) (v b)
  have htrans : ∀ a b c : V, r a b = true → r b c = true → r a c = true := fun a b c hab hbc ↦ by
    simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc
  have hsort : ord.Pairwise (fun i j ↦ v i ≤ v j) := by
    let _ : Std.Total (fun i j : V ↦ v i ≤ v j) := ⟨fun a b ↦ le_total (v a) (v b)⟩
    let _ : IsTrans V (fun i j ↦ v i ≤ v j) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
    exact List.pairwise_mergeSort' (fun i j : V ↦ v i ≤ v j) Finset.univ.toList
  let midV : List V := (ord.drop f).take (Fintype.card V - 2 * f)
  let T : Finset V := midV.toFinset
  have hmidV_nodup : midV.Nodup := ((hnodup.sublist (List.drop_sublist _ _)).sublist
    (List.take_sublist _ _))
  have hT_card : T.card = Fintype.card V - 2 * f := by
    rw [List.toFinset_card_of_nodup hmidV_nodup, List.length_take, List.length_drop, hlen]
    omega
  have hperm_map : (ord.map v).Perm ((Finset.univ.val.map v).sort (· ≤ ·)) := by
    have h1 : (ord.map v).Perm (Finset.univ.toList.map v) := hperm.map v
    have h2 : (Finset.univ.toList.map v).Perm ((Finset.univ.val.map v).sort (· ≤ ·)) := by
      have hm1 : (Finset.univ.toList.map v : Multiset ℝ) = Finset.univ.val.map v := by
        rw [← Multiset.map_coe, Finset.coe_toList]
      rw [← Multiset.coe_eq_coe]
      simpa only [Multiset.sort_eq] using hm1
    exact h1.trans h2
  have hmap_eq : ord.map v = (Finset.univ.val.map v).sort (· ≤ ·) := by
    have hs1 : (ord.map v).Pairwise (· ≤ ·) := List.pairwise_map.mpr hsort
    have hs2 : ((Finset.univ.val.map v).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      Multiset.pairwise_sort (Finset.univ.val.map v) (· ≤ ·)
    exact hperm_map.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hs1 hs2
  have htrim_eq : trimmedMean1D f v = (T.card : ℝ)⁻¹ * ∑ i ∈ T, v i := by
    dsimp only [trimmedMean1D]
    rw [← hmap_eq, ← List.map_drop, ← List.map_take]
    have hsum : (midV.map v).sum = ∑ i ∈ T, v i := by
      rw [← List.sum_toFinset _ hmidV_nodup]
    rw [hT_card, hsum]
  exact ⟨ord, hperm, hnodup, hlen, hsort, hT_card, htrim_eq⟩

private lemma list_count_filter_le_of_sub {α : Type*} (L : List α) {p : α → Bool}
    {S : Finset α} (hnd : L.Nodup) (hsub : ∀ x ∈ L, p x = true → x ∈ S) :
    (L.filter p).length ≤ S.card := by
  classical
  have hnd_f : (L.filter p).Nodup := hnd.filter p
  have hsub_fin : (L.filter p).toFinset ⊆ S := fun x hx ↦ by
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact hsub x hx.1 hx.2
  calc
    (L.filter p).length = (L.filter p).toFinset.card := (List.toFinset_card_of_nodup hnd_f).symm
    _ ≤ S.card := Finset.card_le_card hsub_fin

/-- One-dimensional `f`-trimmed mean deviation bound (`[yin2018]`): if at most `f` workers are
Byzantine (`|Hᶜ| ≤ f` with `2 f < |V|`) and every honest worker `i ∈ H` satisfies
`|v i - a| ≤ R` around the honest mean `a`, then
`|trimmedMean1D f v - a| ≤ (3 f / (|V| - 2 f)) * R`.
-/
lemma trimmedMean1D_byzantine_deviation_le {f : ℕ} (hf : 2 * f < Fintype.card V)
    (H_set : Finset V) (hH_byz : (H_setᶜ).card ≤ f) (v : V → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hv_bd : ∀ i ∈ H_set, |v i - (H_set.card : ℝ)⁻¹ * ∑ j ∈ H_set, v j| ≤ R) :
    |trimmedMean1D f v - (H_set.card : ℝ)⁻¹ * ∑ j ∈ H_set, v j| ≤
      (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R := by
  classical
  have hH_pos : 0 < H_set.card := by
    have h1 : Fintype.card V = H_set.card + (H_setᶜ).card :=
      (Finset.card_add_card_compl H_set).symm
    omega
  have hH_pos_r : (0 : ℝ) < H_set.card := Nat.cast_pos.mpr hH_pos
  let a : ℝ := (H_set.card : ℝ)⁻¹ * ∑ j ∈ H_set, v j
  have ha_sum : ∑ j ∈ H_set, (v j - a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : (H_set.card : ℝ) * a = ∑ j ∈ H_set, v j := by
      dsimp only [a]; field_simp [hH_pos_r.ne']
    linarith
  obtain ⟨ord, hperm, hnodup, hlen, hsort, hT_card, htrim⟩ := trimmedMean1D_eq_sorted_sub hf v
  let midV : List V := (ord.drop f).take (Fintype.card V - 2 * f)
  let T : Finset V := midV.toFinset
  have hT_pos : (0 : ℝ) < T.card := by
    rw [hT_card]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hf)
  have hmid_bd : ∀ i ∈ T, |v i - a| ≤ R := fun i hi ↦ by
    rw [List.mem_toFinset] at hi
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hi
    have hk_mid : k < Fintype.card V - 2 * f :=
      lt_of_lt_of_le hk_lt (List.length_take_le _ _)
    have hfk_lt : f + k < ord.length := by rw [hlen]; omega
    have hi_get : ord[f + k] = i := by
      simpa [midV, List.getElem_take, List.getElem_drop] using hk_eq
    have hlow : a - R ≤ v i := by
      let pref := ord.take (f + 1)
      have hpref_len : pref.length = f + 1 := by
        rw [List.length_take, hlen]; exact Nat.min_eq_left (by omega)
      have hpref_nd : pref.Nodup := hnodup.sublist (List.take_sublist _ _)
      have hbyz_cnt : (pref.filter (fun x ↦ decide (x ∉ H_set))).length ≤ f := by
        refine (list_count_filter_le_of_sub pref hpref_nd fun x _ hx ↦ ?_).trans hH_byz
        simpa only [decide_eq_true_eq, Finset.mem_compl] using hx
      have hnot_all : ¬∀ x ∈ pref, x ∉ H_set := fun hall ↦ by
        have hfeq : pref.filter (fun x ↦ decide (x ∉ H_set)) = pref :=
          List.filter_eq_self.mpr fun x hx ↦ by simpa only [decide_eq_true_eq] using hall x hx
        rw [hfeq, hpref_len] at hbyz_cnt
        omega
      push Not at hnot_all
      obtain ⟨h₀, hh₀_mem, hh₀_H⟩ := hnot_all
      obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hh₀_mem
      have hm_le_f : m ≤ f := by
        have := List.length_take_le (f + 1) ord
        omega
      have hm_ord : ord[m]'(by omega) = h₀ := by
        simpa [pref, List.getElem_take] using hm_eq
      have hvh₀ : v h₀ ≤ v i := by
        rw [← hm_ord, ← hi_get]
        by_cases hmeq : m = f + k
        · simp [hmeq]
        · exact List.pairwise_iff_getElem.mp hsort m (f + k) (by omega) (by omega) (by omega)
      have hbd₀ := (abs_sub_le_iff.mp (hv_bd h₀ hh₀_H)).2
      linarith
    have hhigh : v i ≤ a + R := by
      let suf := ord.drop (Fintype.card V - f - 1)
      have hsuf_len : suf.length = f + 1 := by
        rw [List.length_drop, hlen]; omega
      have hsuf_nd : suf.Nodup := hnodup.sublist (List.drop_sublist _ _)
      have hbyz_cnt : (suf.filter (fun x ↦ decide (x ∉ H_set))).length ≤ f := by
        refine (list_count_filter_le_of_sub suf hsuf_nd fun x _ hx ↦ ?_).trans hH_byz
        simpa only [decide_eq_true_eq, Finset.mem_compl] using hx
      have hnot_all : ¬∀ x ∈ suf, x ∉ H_set := fun hall ↦ by
        have hfeq : suf.filter (fun x ↦ decide (x ∉ H_set)) = suf :=
          List.filter_eq_self.mpr fun x hx ↦ by simpa only [decide_eq_true_eq] using hall x hx
        rw [hfeq, hsuf_len] at hbyz_cnt
        omega
      push Not at hnot_all
      obtain ⟨h₁, hh₁_mem, hh₁_H⟩ := hnot_all
      obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hh₁_mem
      have hm_ord : ord[(Fintype.card V - f - 1) + m]'(by omega) = h₁ := by
        simpa [suf, List.getElem_drop] using hm_eq
      have hvh₁ : v i ≤ v h₁ := by
        rw [← hi_get, ← hm_ord]
        by_cases hmeq : f + k = (Fintype.card V - f - 1) + m
        · simp [hmeq]
        · exact List.pairwise_iff_getElem.mp hsort (f + k)
            ((Fintype.card V - f - 1) + m) (by omega) (by omega) (by omega)
      have hbd₁ := (abs_sub_le_iff.mp (hv_bd h₁ hh₁_H)).1
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum_id : ∑ i ∈ T, (v i - a) =
      ∑ i ∈ T \ H_set, (v i - a) - ∑ i ∈ H_set \ T, (v i - a) := by
    have h1 : ∑ i ∈ T \ H_set, (v i - a) + ∑ i ∈ T ∩ H_set, (v i - a) = ∑ i ∈ T, (v i - a) := by
      have := Finset.sum_sdiff (s₁ := T ∩ H_set) (s₂ := T) Finset.inter_subset_left
        (f := fun i ↦ v i - a)
      simpa only [Finset.sdiff_inter_self_left] using this
    have h2 : ∑ i ∈ H_set \ T, (v i - a) + ∑ i ∈ H_set ∩ T, (v i - a) =
        ∑ i ∈ H_set, (v i - a) := by
      have := Finset.sum_sdiff (s₁ := H_set ∩ T) (s₂ := H_set) Finset.inter_subset_left
        (f := fun i ↦ v i - a)
      simpa only [Finset.sdiff_inter_self_left] using this
    rw [Finset.inter_comm] at h2
    linarith
  have hcard1 : (T \ H_set).card ≤ f :=
    (Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx; simpa only [Finset.mem_compl] using hx.2).trans hH_byz
  have hcard2 : (H_set \ T).card ≤ 2 * f := by
    have hsub : H_set \ T ⊆ Tᶜ := fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx; simpa only [Finset.mem_compl] using hx.2
    have hc : (Tᶜ).card = 2 * f := by
      have := Finset.card_add_card_compl T
      rw [hT_card] at this
      omega
    exact (Finset.card_le_card hsub).trans hc.le
  have hs1 : |∑ i ∈ T \ H_set, (v i - a)| ≤ (f : ℝ) * R := by
    calc
      |∑ i ∈ T \ H_set, (v i - a)| ≤ ∑ i ∈ T \ H_set, |v i - a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T \ H_set, R :=
          Finset.sum_le_sum fun i hi ↦ hmid_bd i (Finset.sdiff_subset hi)
      _ = ((T \ H_set).card : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (f : ℝ) * R := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard1) hR
  have hs2 : |∑ i ∈ H_set \ T, (v i - a)| ≤ (2 * (f : ℝ)) * R := by
    calc
      |∑ i ∈ H_set \ T, (v i - a)| ≤ ∑ i ∈ H_set \ T, |v i - a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ H_set \ T, R :=
          Finset.sum_le_sum fun i hi ↦ hv_bd i (Finset.sdiff_subset hi)
      _ = ((H_set \ T).card : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (f : ℝ)) * R := by
          have hc : ((H_set \ T).card : ℝ) ≤ 2 * (f : ℝ) := by exact_mod_cast hcard2
          exact mul_le_mul_of_nonneg_right hc hR
  have hsum_abs : |∑ i ∈ T, (v i - a)| ≤ (3 * (f : ℝ)) * R := by
    rw [hsum_id]
    calc
      |∑ i ∈ T \ H_set, (v i - a) - ∑ i ∈ H_set \ T, (v i - a)|
        ≤ |∑ i ∈ T \ H_set, (v i - a)| + |∑ i ∈ H_set \ T, (v i - a)| := abs_sub _ _
      _ ≤ (f : ℝ) * R + (2 * (f : ℝ)) * R := add_le_add hs1 hs2
      _ = (3 * (f : ℝ)) * R := by ring
  have hdiff_eq : trimmedMean1D f v - a = (T.card : ℝ)⁻¹ * ∑ i ∈ T, (v i - a) := by
    rw [htrim, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    have hmul : (T.card : ℝ)⁻¹ * ((T.card : ℝ) * a) = a := by field_simp [hT_pos.ne']
    rw [hmul]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
  calc
    (T.card : ℝ)⁻¹ * |∑ i ∈ T, (v i - a)| ≤ (T.card : ℝ)⁻¹ * ((3 * (f : ℝ)) * R) :=
        mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hT_pos.le)
    _ = (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R := by
        rw [hT_card]; ring

/-- Multivariate Byzantine-robust deviation bound for `trimmedMean` (`[yin2018]`): under at most
`f` Byzantine workers (`2 f < |V|`, `|Hᶜ| ≤ f`), if honest worker vectors `g i` (`i ∈ H`) are
within distance `R` of their mean `honestAvg`, then
`‖trimmedMean f g - honestAvg‖ ≤ √d * (3 f / (|V| - 2 f)) * R`.
This theorem differs from `[yin2018]` Lemma 2 by stating a deterministic worst-case Euclidean norm
bound directly for arbitrary `ℓ₂`-bounded honest dispersion `R`. -/
@[main_result, cite yin2018 "Lemma 2, Coordinate-wise trimmed mean Byzantine robustness"
    (relation := adapted)]
theorem trimmedMean_byzantine_deviation_le {d f : ℕ} (hf : 2 * f < Fintype.card V)
    (H_set : Finset V) (hH_byz : (H_setᶜ).card ≤ f)
    (g : V → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R)
    (hg_bd : ∀ i ∈ H_set, ‖g i - (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, g j‖ ≤ R) :
    let honestAvg := (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, g j
    ‖trimmedMean f g - honestAvg‖ ≤
      Real.sqrt d * (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R := by
  intro honestAvg
  have hcoord : ∀ j : Fin d,
      |trimmedMean f g j - honestAvg j| ≤
        (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R := fun j ↦ by
    have hmean : honestAvg j = (H_set.card : ℝ)⁻¹ * ∑ i ∈ H_set, g i j := by
      simp only [honestAvg, PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hsum_app : ∀ S : Finset V, (∑ i ∈ S, g i) j = ∑ i ∈ S, g i j := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
      rw [hsum_app H_set]
    have hv_bd : ∀ i ∈ H_set,
        |g i j - (H_set.card : ℝ)⁻¹ * ∑ l ∈ H_set, g l j| ≤ R := fun i hi ↦ by
      rw [← hmean]
      have h1 : |g i j - honestAvg j| ≤ ‖g i - honestAvg‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (g i - honestAvg) j
      exact h1.trans (hg_bd i hi)
    have ht := trimmedMean1D_byzantine_deviation_le hf H_set hH_byz (fun i ↦ g i j) hR hv_bd
    have htm : trimmedMean f g j = trimmedMean1D f (fun i ↦ g i j) := rfl
    rw [htm, hmean]
    exact ht
  let c : ℝ := (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ j : Fin d, (trimmedMean f g j - honestAvg j) ^ 2 ≤ (d : ℝ) * c ^ 2 := by
    calc
      ∑ j : Fin d, (trimmedMean f g j - honestAvg j) ^ 2
        ≤ ∑ _j : Fin d, c ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have := sq_le_sq' (abs_le.mp (hcoord j)).1 (abs_le.mp (hcoord j)).2
            simpa only [abs_of_nonneg hc_nn] using this
      _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ j : Fin d, (trimmedMean f g j - honestAvg j) ^ 2 ≤ (d : ℝ) * c ^ 2 := hsum
    _ = (Real.sqrt d * (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R) ^ 2 := by
        dsimp only [c]
        have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
        rw [show (Real.sqrt d * (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) * R) ^ 2 =
            Real.sqrt d ^ 2 * ((3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ)) ^ 2 * R ^ 2)
            by ring, hsq]
        ring

end TrimmedMean

end

end OptimizationDynamics.Distributed
