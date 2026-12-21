/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Combinatorial Semi-Bandits: `CombUCB1` Peeling Analysis

Defines pull counts, empirical sums/means, confidence radii, super-arm/arm gaps, and proves the
deterministic Kveton–Wen–Ashkan–Szepesvári (`[kveton2015]`) geometric peeling regret bound
`combUCB1_peeling_regret_le` via exact rational sequences `β k = (1/3)^k`, `α k = 25 (1/4)^k`
and discrete Abel summation by parts.
-/

@[expose] public section

open Finset Filter Real
open scoped NNReal Topology

namespace OptimizationDynamics.OnlineLearning

section CombinatorialBandits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pull count of base arm `i` before round `t`: `∑ s < t, 1_{i ∈ A s ω}`. -/
def combPullCount {Ω : Type*} (A : ℕ → Ω → Finset ι) (i : ι) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ s ∈ range t, if i ∈ A s ω then 1 else 0

/-- Cumulative observed semi-bandit reward sum for base arm `i` before round `t`. -/
def combEmpSum {Ω : Type*} (A : ℕ → Ω → Finset ι) (X : ℕ → ι → Ω → ℝ)
    (i : ι) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range t, if i ∈ A s ω then X s i ω else 0

/-- Empirical mean reward of base arm `i` before round `t` (`0` when unpulled). -/
noncomputable def combEmpMean {Ω : Type*} (A : ℕ → Ω → Finset ι) (X : ℕ → ι → Ω → ℝ)
    (i : ι) (t : ℕ) (ω : Ω) : ℝ :=
  combEmpSum A X i t ω / (combPullCount A i t ω : ℝ)

/-- `CombUCB1` confidence radius `c_{t, s} = √(3 log t / (2 s))`. -/
noncomputable def combConfRadius (t s : ℕ) : ℝ :=
  Real.sqrt (3 * Real.log (t : ℝ) / (2 * (s : ℝ)))

/-- Super-arm reward gap `Δ_S = ∑_{j ∈ S*} μ j - ∑_{j ∈ S} μ j`. -/
def superArmGap (μ : ι → ℝ) (SStar S : Finset ι) : ℝ :=
  (∑ j ∈ SStar, μ j) - ∑ j ∈ S, μ j

/-- Minimum positive gap of any feasible super-arm containing base arm `i`
(`0` if `i` appears in no suboptimal super-arm). -/
noncomputable def combArmGap (μ : ι → ℝ) (𝒜 : Finset (Finset ι))
    (SStar : Finset ι) (i : ι) : ℝ :=
  let sub := 𝒜.filter (fun S ↦ i ∈ S ∧ 0 < superArmGap μ SStar S)
  if h : sub.Nonempty then sub.inf' h (fun S ↦ superArmGap μ SStar S) else 0

omit [Fintype ι] in
lemma combArmGap_nonneg {μ : ι → ℝ} {𝒜 : Finset (Finset ι)} {SStar : Finset ι} (i : ι) :
    0 ≤ combArmGap μ 𝒜 SStar i := by
  unfold combArmGap
  dsimp only
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun S hS ↦ (mem_filter.mp hS).2.2.le
  · exact le_rfl

omit [Fintype ι] in
lemma combArmGap_le_superArmGap {μ : ι → ℝ} {𝒜 : Finset (Finset ι)} {SStar S : Finset ι}
    {i : ι} (hS : S ∈ 𝒜) (hi : i ∈ S) (hgap : 0 < superArmGap μ SStar S) :
    0 < combArmGap μ 𝒜 SStar i ∧ combArmGap μ 𝒜 SStar i ≤ superArmGap μ SStar S := by
  unfold combArmGap
  dsimp only
  have hmem : S ∈ 𝒜.filter (fun T ↦ i ∈ T ∧ 0 < superArmGap μ SStar T) :=
    mem_filter.mpr ⟨hS, hi, hgap⟩
  have hne : (𝒜.filter (fun T ↦ i ∈ T ∧ 0 < superArmGap μ SStar T)).Nonempty := ⟨S, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact ⟨(Finset.lt_inf'_iff hne).mpr fun T hT ↦ (mem_filter.mp hT).2.2,
    Finset.inf'_le _ hmem⟩

omit [Fintype ι] in
lemma combPullCount_succ {Ω : Type*} (A : ℕ → Ω → Finset ι) (i : ι) (t : ℕ) (ω : Ω) :
    combPullCount A i (t + 1) ω = combPullCount A i t ω + if i ∈ A t ω then 1 else 0 := by
  unfold combPullCount; exact sum_range_succ _ _

omit [Fintype ι] in
lemma combPullCount_mono {Ω : Type*} (A : ℕ → Ω → Finset ι) (i : ι) (ω : Ω) :
    Monotone (fun t ↦ combPullCount A i t ω) := by
  intro a b hab
  unfold combPullCount
  exact sum_le_sum_of_subset (range_mono hab)

/-- Discrete Abel summation bound: if `g : ℕ → ℝ` is antitone and nonnegative, `c : ℕ → ℕ`
satisfies cumulative bounds `∑ u ≤ j, c u ≤ M j` with `M : ℕ → ℝ` monotone and `M j = C / g j ^ 2`,
then `∑ j < r, g j * c j ≤ 2 * C / g (r - 1)`. -/
private lemma weighted_sum_le_of_inv_sq_cumul {r : ℕ} {g : ℕ → ℝ} {c : ℕ → ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hg_pos : ∀ j < r, 0 < g j)
    (hg_anti : ∀ j, j + 1 < r → g (j + 1) ≤ g j)
    (hcum : ∀ j < r, (∑ u ∈ range (j + 1), (c u : ℝ)) ≤ C / g j ^ 2) :
    ∑ j ∈ range r, g j * (c j : ℝ) ≤ 2 * C / g (r - 1) := by
  have hid : ∀ k, ∑ j ∈ range (k + 1), g j * (c j : ℝ) =
      g k * (∑ u ∈ range (k + 1), (c u : ℝ)) +
        ∑ j ∈ range k, (g j - g (j + 1)) * (∑ u ∈ range (j + 1), (c u : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ q ihq =>
      rw [sum_range_succ (fun j ↦ g j * (c j : ℝ)), ihq,
        sum_range_succ (fun j ↦ (g j - g (j + 1)) * (∑ u ∈ range (j + 1), (c u : ℝ))),
        sum_range_succ (fun u ↦ (c u : ℝ)) (q + 1)]
      ring
  have hmain : ∑ j ∈ range r, g j * (c j : ℝ) ≤
      g (r - 1) * (C / g (r - 1) ^ 2) +
        ∑ j ∈ range (r - 1), (g j - g (j + 1)) * (C / g j ^ 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    change ∑ j ∈ range (m + 1), g j * (c j : ℝ) ≤
      g m * (C / g m ^ 2) + ∑ j ∈ range m, (g j - g (j + 1)) * (C / g j ^ 2)
    rw [hid m]
    gcongr with j hj
    · exact (hg_pos m (Nat.lt_succ_self m)).le
    · exact hcum m (Nat.lt_succ_self m)
    · exact sub_nonneg.mpr (hg_anti j (by have := mem_range.mp hj; omega))
    · exact hcum j (by have := mem_range.mp hj; omega)
  have hterm (j : ℕ) (hj : j ∈ range (r - 1)) :
      (g j - g (j + 1)) * (C / g j ^ 2) ≤ C * (1 / g (j + 1) - 1 / g j) := by
    have hjr : j + 1 < r := by have := mem_range.mp hj; omega
    have hgp : 0 < g j := hg_pos j (by omega)
    have hgp1 : 0 < g (j + 1) := hg_pos (j + 1) hjr
    have hle : g (j + 1) ≤ g j := hg_anti j hjr
    have hdiff_nn : 0 ≤ g j - g (j + 1) := sub_nonneg.mpr hle
    have : 1 / g (j + 1) - 1 / g j = (g j - g (j + 1)) / (g (j + 1) * g j) := by
      field_simp [hgp.ne', hgp1.ne']
    rw [this]
    have hmul : g (j + 1) * g j ≤ g j ^ 2 := by nlinarith
    have hdiv : (g j - g (j + 1)) / g j ^ 2 ≤ (g j - g (j + 1)) / (g (j + 1) * g j) :=
      div_le_div_of_nonneg_left hdiff_nn (mul_pos hgp1 hgp) hmul
    calc (g j - g (j + 1)) * (C / g j ^ 2) = C * ((g j - g (j + 1)) / g j ^ 2) := by ring
      _ ≤ C * ((g j - g (j + 1)) / (g (j + 1) * g j)) := mul_le_mul_of_nonneg_left hdiv hC
  have htel : ∑ j ∈ range (r - 1), (1 / g (j + 1) - 1 / g j) = 1 / g (r - 1) - 1 / g 0 := by
    have h := Finset.sum_range_sub (fun j ↦ 1 / g j) (r - 1)
    have hidx : r - 1 = r - 1 := rfl
    exact h
  have hfirst : g (r - 1) * (C / g (r - 1) ^ 2) = C / g (r - 1) := by
    have hne : g (r - 1) ≠ 0 := (hg_pos (r - 1) (by omega)).ne'
    field_simp [hne]
  have hsum_bd : ∑ j ∈ range (r - 1), (g j - g (j + 1)) * (C / g j ^ 2) ≤
      C / g (r - 1) - C / g 0 := by
    calc ∑ j ∈ range (r - 1), (g j - g (j + 1)) * (C / g j ^ 2)
        ≤ ∑ j ∈ range (r - 1), C * (1 / g (j + 1) - 1 / g j) := sum_le_sum hterm
      _ = C * ∑ j ∈ range (r - 1), (1 / g (j + 1) - 1 / g j) := (mul_sum _ _ _).symm
      _ = C * (1 / g (r - 1) - 1 / g 0) := by rw [htel]
      _ = C / g (r - 1) - C / g 0 := by ring
  have h0_nn : 0 ≤ C / g 0 := div_nonneg hC (hg_pos 0 hr).le
  have h2eq : C / g (r - 1) + C / g (r - 1) = 2 * C / g (r - 1) := by ring
  linarith

omit [Fintype ι] in
/-- Core charging lemma for a single peeling level `k` and a single base arm `i`:
if every charged round `t ∈ R` has `i ∈ A t`, `1 ≤ N_t(i)`, `N_t(i) ≤ C / Δ_{A_t} ^ 2`, and
`Δ_{A_t} ≥ Δ₀ > 0`, then `∑ t ∈ R, Δ_{A_t} ≤ 2 * C / Δ₀`. -/
private lemma charge_arm_sum_le {R : Finset ℕ} (A : ℕ → Finset ι) (i : ι)
    (gap : Finset ι → ℝ) {C Δ₀ : ℝ} (hC : 0 ≤ C) (hΔ₀ : 0 < Δ₀)
    (hmem : ∀ t ∈ R, i ∈ A t)
    (hpos : ∀ t ∈ R, 1 ≤ ∑ s ∈ range t, if i ∈ A s then 1 else 0)
    (hgap_ge : ∀ t ∈ R, Δ₀ ≤ gap (A t))
    (hcount : ∀ t ∈ R, ((∑ s ∈ range t, if i ∈ A s then 1 else 0 : ℕ) : ℝ) ≤
      C / gap (A t) ^ 2) :
    ∑ t ∈ R, gap (A t) ≤ 2 * C / Δ₀ := by
  classical
  by_cases hne : R.Nonempty
  · let vals : Finset ℝ := R.image (fun t ↦ gap (A t))
    have hvals_ne : vals.Nonempty := hne.image _
    -- Sort distinct gap values in decreasing order.
    let L : List ℝ := vals.sort (· ≥ ·)
    have hL_len : 0 < L.length := by
      have : L.length = vals.card := Finset.length_sort _
      rw [this]; exact hvals_ne.card_pos
    let g : ℕ → ℝ := fun j ↦ if h : j < L.length then L[j] else Δ₀
    let c : ℕ → ℕ := fun j ↦ (R.filter (fun t ↦ gap (A t) = g j)).card
    have hmem_vals (j : ℕ) (hj : j < L.length) : g j ∈ vals := by
      simp only [g, hj, ↓reduceDIte]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj)
    have hg_pos : ∀ j < L.length, 0 < g j := fun j hj ↦ by
      obtain ⟨t, ht, hgt⟩ := mem_image.mp (hmem_vals j hj)
      rw [← hgt]; exact lt_of_lt_of_le hΔ₀ (hgap_ge t ht)
    have hg_anti : ∀ j, j + 1 < L.length → g (j + 1) ≤ g j := fun j hj ↦ by
      have hj' : j < L.length := Nat.lt_of_succ_lt hj
      simp only [g, hj, hj', ↓reduceDIte]
      have hsort := Finset.pairwise_sort vals (· ≥ ·)
      exact (List.pairwise_iff_getElem.mp hsort) j (j + 1) hj' hj (Nat.lt_succ_self j)
    have hg_last : Δ₀ ≤ g (L.length - 1) := by
      obtain ⟨t, ht, hgt⟩ := mem_image.mp (hmem_vals (L.length - 1) (by omega))
      rw [← hgt]; exact hgap_ge t ht
    have hcum : ∀ j < L.length, (∑ u ∈ range (j + 1), (c u : ℝ)) ≤ C / g j ^ 2 := by
      intro j hj
      let subR : Finset ℕ := R.filter (fun t ↦ ∃ u ∈ range (j + 1), gap (A t) = g u)
      have hcard_eq : ∑ u ∈ range (j + 1), c u = subR.card := by
        have hdisj : Set.PairwiseDisjoint (↑(range (j + 1)) : Set ℕ)
            (fun u ↦ R.filter (fun t ↦ gap (A t) = g u)) := by
          intro u hu v hv huv
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro t _ htu htv
          have hnu : u < L.length := by
            have : u < j + 1 := mem_range.mp (Finset.mem_coe.mp hu); omega
          have hnv : v < L.length := by
            have : v < j + 1 := mem_range.mp (Finset.mem_coe.mp hv); omega
          have heq : L[u] = L[v] := by
            have h := htu.symm.trans htv
            simp only [g, hnu, hnv, ↓reduceDIte] at h; exact h
          exact huv ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp heq)
        have hbiU : (range (j + 1)).biUnion
            (fun u ↦ R.filter (fun t ↦ gap (A t) = g u)) = subR := by
          ext t; simp only [mem_biUnion, mem_filter, subR, mem_range]
          exact ⟨fun ⟨u, hu, htR, hgt⟩ ↦ ⟨htR, u, hu, hgt⟩,
            fun ⟨htR, u, hu, hgt⟩ ↦ ⟨u, hu, htR, hgt⟩⟩
        rw [← hbiU, Finset.card_biUnion hdisj]
      rw [← Nat.cast_sum, hcard_eq]
      by_cases hsne : subR.Nonempty
      · have htMax_mem : subR.max' hsne ∈ subR := Finset.max'_mem subR hsne
        have hsubR_iff (t : ℕ) : t ∈ subR ↔ t ∈ R ∧ ∃ u ∈ range (j + 1), gap (A t) = g u := by
          simp [subR]
        have htMax_R : subR.max' hsne ∈ R := (hsubR_iff _).mp htMax_mem |>.1
        have hg_le_anti : ∀ u v, u ≤ v → v < L.length → g v ≤ g u := by
          intro u v huv hv
          induction v with
          | zero =>
            have : u = 0 := by omega
            rw [this]
          | succ q ih =>
            by_cases huq : u ≤ q
            · exact (hg_anti q hv).trans (ih huq (by omega))
            · have : u = q + 1 := by omega
              rw [this]
        have hle_gj : ∀ t ∈ subR, g j ≤ gap (A t) := by
          intro t ht
          obtain ⟨u, hu, hgu⟩ := ((hsubR_iff t).mp ht).2
          rw [hgu]
          exact hg_le_anti u j (Nat.lt_succ_iff.mp (mem_range.mp hu)) hj
        have hN_le_max : ∀ t ∈ subR,
            (∑ s ∈ range t, if i ∈ A s then 1 else 0) ≤
              ∑ s ∈ range (subR.max' hsne), if i ∈ A s then 1 else 0 := fun t ht ↦
          sum_le_sum_of_subset (range_mono (Finset.le_max' subR t ht))
        let N : ℕ → ℕ := fun t ↦ ∑ s ∈ range t, if i ∈ A s then 1 else 0
        have hN_inj : Set.InjOn N (↑subR : Set ℕ) := by
          intro t1 ht1 t2 ht2 hEq
          have ht1R : t1 ∈ R := ((hsubR_iff t1).mp (Finset.mem_coe.mp ht1)).1
          have ht2R : t2 ∈ R := ((hsubR_iff t2).mp (Finset.mem_coe.mp ht2)).1
          by_contra hne12
          rcases lt_or_gt_of_ne hne12 with hlt | hgt
          · have hstep : N t1 + 1 ≤ N t2 := by
              calc N t1 + 1 = ∑ s ∈ range (t1 + 1), (if i ∈ A s then 1 else 0) := by
                    rw [sum_range_succ, ite_eq_left (hmem t1 ht1R)]
                _ ≤ N t2 := sum_le_sum_of_subset (range_mono hlt)
            omega
          · have hstep : N t2 + 1 ≤ N t1 := by
              calc N t2 + 1 = ∑ s ∈ range (t2 + 1), (if i ∈ A s then 1 else 0) := by
                    rw [sum_range_succ, ite_eq_left (hmem t2 ht2R)]
                _ ≤ N t1 := sum_le_sum_of_subset (range_mono hgt)
            omega
        have hsub_img : subR.image N ⊆ Finset.Icc 1 (N (subR.max' hsne)) := by
          intro n hn
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
          exact Finset.mem_Icc.mpr ⟨hpos t ((hsubR_iff t).mp ht).1, hN_le_max t ht⟩
        have hcard_le : subR.card ≤ N (subR.max' hsne) := by
          calc subR.card = (subR.image N).card := (Finset.card_image_of_injOn hN_inj).symm
            _ ≤ (Finset.Icc 1 (N (subR.max' hsne))).card := Finset.card_le_card hsub_img
            _ = N (subR.max' hsne) := by simp
        calc (subR.card : ℝ) ≤ (N (subR.max' hsne) : ℝ) := Nat.cast_le.mpr hcard_le
          _ ≤ C / gap (A (subR.max' hsne)) ^ 2 := hcount (subR.max' hsne) htMax_R
          _ ≤ C / g j ^ 2 :=
              div_le_div_of_nonneg_left hC (sq_pos_of_pos (hg_pos j hj))
                (pow_le_pow_left₀ (hg_pos j hj).le (hle_gj (subR.max' hsne) htMax_mem) 2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hsne, card_empty, Nat.cast_zero]
        exact div_nonneg hC (sq_nonneg _)
    have hsum_eq : ∑ t ∈ R, gap (A t) = ∑ j ∈ range L.length, g j * (c j : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (↑(range L.length) : Set ℕ)
          (fun j ↦ R.filter (fun t ↦ gap (A t) = g j)) := by
        intro u hu v hv huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro t _ htu htv
        have hu' : u < L.length := mem_range.mp (Finset.mem_coe.mp hu)
        have hv' : v < L.length := mem_range.mp (Finset.mem_coe.mp hv)
        have heq : L[u]'hu' = L[v]'hv' := by
          have h := htu.symm.trans htv
          simp only [g, hu', hv', ↓reduceDIte] at h
          exact h
        exact huv ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp heq)
      have hbiU : (range L.length).biUnion (fun j ↦ R.filter (fun t ↦ gap (A t) = g j)) = R := by
        ext t
        constructor
        · intro ht; obtain ⟨_, _, ht'⟩ := mem_biUnion.mp ht; exact (mem_filter.mp ht').1
        · intro ht
          have hmv : gap (A t) ∈ L := (Finset.mem_sort (· ≥ ·)).mpr (mem_image_of_mem _ ht)
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmv
          exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨ht, by simp [g, hj, hget]⟩⟩
      conv_lhs => rw [← hbiU, Finset.sum_biUnion hdisj]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_congr rfl fun t ht ↦ (mem_filter.mp ht).2, sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    calc ∑ j ∈ range L.length, g j * (c j : ℝ)
        ≤ 2 * C / g (L.length - 1) :=
          weighted_sum_le_of_inv_sq_cumul hC hL_len hg_pos hg_anti hcum
      _ ≤ 2 * C / Δ₀ :=
          div_le_div_of_nonneg_left (by positivity) hΔ₀ hg_last
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity

omit [Fintype ι] in
/-- Deterministic **Kveton–Wen–Ashkan–Szepesvári geometric peeling** lemma for `CombUCB1`:
if `G ⊆ range T` is a set of suboptimal rounds satisfying `|A t| ≤ m`, `1 ≤ N_t(i)` for all
`i ∈ A t`, `Δ_{A t} ≥ Δ₀ i` for all `i ∈ A t`, and
`Δ_{A t} ≤ 2 ∑_{i ∈ A t} √(3 log T / (2 N_t(i)))`, then
`∑ t ∈ G, Δ_{A t} ≤ 900 * m * (log T) * ∑ i ∈ sub, (1 / Δ₀ i)`. -/
lemma combUCB1_peeling_regret_le {T m : ℕ} (hm : 1 ≤ m) (hT : 2 ≤ T)
    (A : ℕ → Finset ι) (gap : Finset ι → ℝ) (G : Finset ℕ)
    (sub : Finset ι) (Δ₀ : ι → ℝ)
    (hcard : ∀ t ∈ G, (A t).card ≤ m)
    (hsub : ∀ t ∈ G, A t ⊆ sub)
    (hgap_pos : ∀ t ∈ G, 0 < gap (A t))
    (hpos : ∀ t ∈ G, ∀ i ∈ A t, 1 ≤ ∑ s ∈ range t, if i ∈ A s then 1 else 0)
    (hΔ₀_pos : ∀ i ∈ sub, 0 < Δ₀ i)
    (hgap_ge : ∀ t ∈ G, ∀ i ∈ A t, Δ₀ i ≤ gap (A t))
    (hucb : ∀ t ∈ G, gap (A t) ≤
      2 * ∑ i ∈ A t, Real.sqrt (3 * Real.log (T : ℝ) /
        (2 * ((∑ s ∈ range t, if i ∈ A s then 1 else 0 : ℕ) : ℝ)))) :
    ∑ t ∈ G, gap (A t) ≤
      900 * (m : ℝ) * Real.log (T : ℝ) * ∑ i ∈ sub, 1 / Δ₀ i := by
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hm_pos : (0 : ℝ) < m := by positivity
  -- Geometric sequences: β k = (1/3)^k, α k = 25 * (1/4)^k.
  let β : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) ^ k
  let α : ℕ → ℝ := fun k ↦ 25 * (1 / 4 : ℝ) ^ k
  let N : ι → ℕ → ℕ := fun i t ↦ ∑ s ∈ range t, if i ∈ A s then 1 else 0
  let mk : ℕ → ℝ → ℝ := fun k Δ ↦
    α k * (m : ℝ) ^ 2 * (6 * Real.log (T : ℝ)) / Δ ^ 2
  -- Choose Kmax so that β Kmax * m < 1.
  obtain ⟨Kmax, hKmax⟩ : ∃ Kmax : ℕ, β Kmax * (m : ℝ) < 1 := by
    have ht : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k * (m : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/3:ℝ) < 1))
        |>.mul_const (m : ℝ)
    exact (ht.eventually (Iio_mem_nhds zero_lt_one)).exists
  -- For each round t ∈ G, at least one k ∈ {1, ..., Kmax} has ≥ β k * m arms in A t
  -- with N i t ≤ mk k (gap (A t)).
  have hexists_level : ∀ t ∈ G, ∃ k ∈ Finset.Icc 1 Kmax,
      β k * (m : ℝ) ≤ ((A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k (gap (A t)))).card := by
    intro t ht
    by_contra hnone
    push Not at hnone
    let Δ := gap (A t)
    have hΔ_pos : 0 < Δ := hgap_pos t ht
    let S (k : ℕ) : Finset ι :=
      if k = 0 then A t else (A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k Δ)
    have hS_Kmax : S Kmax = ∅ := by
      by_contra hne
      have hcard1 : (1 : ℝ) ≤ (S Kmax).card := by
        exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hne).card_pos
      cases Kmax with
      | zero =>
        simp [β] at hKmax; linarith
      | succ k' =>
        have hlt := hnone (k' + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        change ((A t).filter (fun i ↦ (N i t : ℝ) ≤ mk (k' + 1) Δ)).card ≥ (1 : ℝ) at hcard1
        linarith
    have hS_sub : ∀ k ∈ Finset.Icc 1 Kmax, S k ⊆ S (k - 1) := by
      intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => simp [S]
        | succ k'' =>
          intro i hi
          have h1 : k'' + 2 ≠ 0 := by omega
          have h2 : k'' + 1 ≠ 0 := by omega
          change i ∈ (if k'' + 2 = 0 then A t else (A t).filter _) at hi
          change i ∈ (if k'' + 1 = 0 then A t else (A t).filter _)
          rw [ite_eq_right h1] at hi
          rw [ite_eq_right h2]
          refine mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans ?_⟩
          have hα_le : α (k'' + 2) ≤ α (k'' + 1) := by
            dsimp [α]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (k'' + 1)]
          dsimp [mk]; gcongr
    have hterm_bd : ∀ k ∈ Finset.Icc 1 Kmax,
        ∑ i ∈ S (k - 1) \ S k, (1 / Real.sqrt (N i t : ℝ)) ≤
          ((S (k - 1)).card - (S k).card : ℝ) * (Δ / (Real.sqrt (α k) * (m : ℝ) *
            Real.sqrt (6 * Real.log (T : ℝ)))) := by
      intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      have hcard_sdiff : ((S (k - 1) \ S k).card : ℝ) = (S (k - 1)).card - (S k).card := by
        have h := Finset.card_sdiff_add_card_eq_card (hS_sub k hk)
        have h' : ((S (k - 1) \ S k).card : ℝ) + ((S k).card : ℝ) = ((S (k - 1)).card : ℝ) := by
          exact_mod_cast h
        linarith
      rw [← hcard_sdiff]
      calc ∑ i ∈ S (k - 1) \ S k, 1 / Real.sqrt (N i t : ℝ)
          ≤ ∑ _i ∈ S (k - 1) \ S k,
              Δ / (Real.sqrt (α k) * (m : ℝ) * Real.sqrt (6 * Real.log (T : ℝ))) := by
            refine sum_le_sum fun i hi ↦ ?_
            have hnot : i ∉ S k := (mem_sdiff.mp hi).2
            have hiA : i ∈ A t := by
              have hmem1 := (mem_sdiff.mp hi).1
              dsimp [S] at hmem1; split_ifs at hmem1
              · exact hmem1
              · exact (mem_filter.mp hmem1).1
            have hgt : mk k Δ < (N i t : ℝ) := by
              dsimp [S] at hnot; rw [ite_eq_right (by omega)] at hnot
              exact not_le.mp fun hle ↦ hnot (mem_filter.mpr ⟨hiA, hle⟩)
            have hmk_pos : 0 < mk k Δ := by dsimp [mk, α]; positivity
            calc 1 / Real.sqrt (N i t : ℝ)
                ≤ 1 / Real.sqrt (mk k Δ) :=
                  div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hmk_pos)
                    (Real.sqrt_le_sqrt hgt.le)
              _ = Δ / (Real.sqrt (α k) * (m : ℝ) * Real.sqrt (6 * Real.log (T : ℝ))) := by
                  dsimp [mk]
                  rw [Real.sqrt_div (by dsimp [α]; positivity),
                    Real.sqrt_sq hΔ_pos.le,
                    Real.sqrt_mul (by dsimp [α]; positivity),
                    Real.sqrt_mul (by dsimp [α]; positivity),
                    Real.sqrt_sq hm_pos.le]
                  have hne1 : Real.sqrt (α k) ≠ 0 :=
                    (Real.sqrt_pos.mpr (by dsimp [α]; positivity)).ne'
                  have hne2 : Real.sqrt (6 * Real.log (T : ℝ)) ≠ 0 :=
                    (Real.sqrt_pos.mpr (by positivity)).ne'
                  field_simp [hne1, hm_pos.ne', hne2]
        _ = ((S (k - 1) \ S k).card : ℝ) *
              (Δ / (Real.sqrt (α k) * (m : ℝ) * Real.sqrt (6 * Real.log (T : ℝ)))) := by simp
    -- Abel summation on (S (k-1).card - S k.card) / √(α k) using S k.card < β k * m.
    have hcoeff_bd :
        ∑ k ∈ Finset.Icc 1 Kmax, ((S (k - 1)).card - (S k).card : ℝ) / Real.sqrt (α k) ≤
          (4 / 5 : ℝ) * (m : ℝ) := by
      have hα_sqrt (k : ℕ) : 1 / Real.sqrt (α k) = (1 / 5 : ℝ) * (2 : ℝ) ^ k := by
        have hsq : Real.sqrt (α k) = 5 * (1 / 2 : ℝ) ^ k := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 * (1 / 2 : ℝ) ^ k)]
          congr 1; dsimp [α]; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [hsq, one_div_mul_eq_div, div_eq_iff (by positivity)]
        calc (1 : ℝ) = (1 : ℝ) ^ k := (one_pow k).symm
          _ = ((1 / 2 : ℝ) * 2) ^ k := by norm_num
          _ = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k := mul_pow _ _ _
          _ = (2 : ℝ) ^ k / 5 * (5 * (1 / 2 : ℝ) ^ k) := by ring
      have habel_card :
          ∑ k ∈ Finset.Icc 1 Kmax, ((S (k - 1)).card - (S k).card : ℝ) / Real.sqrt (α k) =
            (1 / 5 : ℝ) * (2 * (S 0).card +
              ∑ k ∈ Finset.Ico 1 Kmax, (S k).card * (2 : ℝ) ^ k) := by
        have hrew : ∑ k ∈ Finset.Icc 1 Kmax, ((S (k - 1)).card - (S k).card : ℝ) / Real.sqrt (α k) =
            (1 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 Kmax,
              (((S (k - 1)).card : ℝ) - ((S k).card : ℝ)) * (2 : ℝ) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_mul_one_div, hα_sqrt k]; ring
        rw [hrew]; congr 1
        cases Kmax with
        | zero =>
          simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
            Finset.Ico_eq_empty_of_le (by omega : 0 ≤ 1), sum_empty, add_zero]
          have h0 : S 0 = ∅ := hS_Kmax
          simp [h0]
        | succ M =>
          have htel : ∀ m : ℕ,
              ∑ k ∈ Finset.Icc 1 (m + 1),
                  (((S (k - 1)).card : ℝ) - ((S k).card : ℝ)) * (2 : ℝ) ^ k =
                2 * ((S 0).card : ℝ) - ((S (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) +
                  ∑ k ∈ Finset.Ico 1 (m + 1), ((S k).card : ℝ) * (2 : ℝ) ^ k := by
            intro m
            induction m with
            | zero => simp; ring
            | succ q ihq =>
              have h1 : Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) := by
                ext x; simp; omega
              have h2 : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
                ext x; simp; omega
              rw [h1, sum_insert (by simp), ihq, h2, sum_insert (by simp)]
              have hsub1 : q + 2 - 1 = q + 1 := rfl
              rw [hsub1, pow_succ, pow_succ]
              ring
          rw [htel M, hS_Kmax]; simp
      rw [habel_card]
      have h0_le : ((S 0).card : ℝ) ≤ m := by exact_mod_cast (by simpa [S] using hcard t ht)
      have hsum_le : ∑ k ∈ Finset.Ico 1 Kmax, ((S k).card : ℝ) * (2 : ℝ) ^ k ≤
          (m : ℝ) * ∑ k ∈ Finset.Ico 1 Kmax, (2 / 3 : ℝ) ^ k := by
        rw [mul_sum]
        refine sum_le_sum fun k hk ↦ ?_
        have hk1 : k ∈ Finset.Icc 1 Kmax :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
        have hlt := hnone k hk1
        have hSk : ((S k).card : ℝ) ≤ β k * (m : ℝ) := by
          dsimp [S]; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hk1).1; omega)]; exact hlt.le
        calc ((S k).card : ℝ) * (2 : ℝ) ^ k ≤ β k * (m : ℝ) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hSk (by positivity)
          _ = (m : ℝ) * (2 / 3 : ℝ) ^ k := by
              dsimp [β]; rw [mul_right_comm, ← mul_pow]; norm_num; ring
      have hgeom : ∑ k ∈ Finset.Ico 1 Kmax, (2 / 3 : ℝ) ^ k ≤ 2 := by
        cases Kmax with
        | zero => simp
        | succ n =>
          have htel : ∑ k ∈ range (n + 1), (2 / 3 : ℝ) ^ k =
              (1 - (2 / 3 : ℝ) ^ (n + 1)) / (1 - 2 / 3) := by
            rw [geom_sum_eq (by norm_num)]; ring
          have hsub_eq : ∑ k ∈ Finset.Ico 1 (n + 1), (2 / 3 : ℝ) ^ k =
              ∑ k ∈ range (n + 1), (2 / 3 : ℝ) ^ k - 1 := by
            have heq : Finset.Ico 1 (n + 1) = (range (n + 1)).erase 0 := by ext x; simp; omega
            have h := add_sum_erase (range (n + 1)) (fun k ↦ (2 / 3 : ℝ) ^ k)
              (mem_range.mpr (Nat.succ_pos n))
            rw [heq]; simp only [pow_zero] at h; linarith
          rw [hsub_eq, htel]
          have hq : (1 - (2 / 3 : ℝ) ^ (n + 1)) / (1 - 2 / 3) - 1 =
              2 - 3 * (2 / 3 : ℝ) ^ (n + 1) := by ring
          rw [hq]; linarith [show 0 ≤ (2 / 3 : ℝ) ^ (n + 1) by positivity]
      nlinarith
    have hS_anti : ∀ a b, a ≤ b → b ≤ Kmax → S b ⊆ S a := by
      intro a b hab hb
      induction b with
      | zero =>
        have : a = 0 := by omega
        rw [this]
      | succ q ih =>
        by_cases haq : a ≤ q
        · exact (hS_sub (q + 1) (Finset.mem_Icc.mpr ⟨by omega, hb⟩)).trans (ih haq (by omega))
        · have : a = q + 1 := by omega
          rw [this]
    have hpart_sum : ∑ i ∈ A t, 1 / Real.sqrt (N i t : ℝ) =
        ∑ k ∈ Finset.Icc 1 Kmax, ∑ i ∈ S (k - 1) \ S k, 1 / Real.sqrt (N i t : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 Kmax) : Set ℕ)
          (fun k ↦ S (k - 1) \ S k) := by
        intro j hj k hk hjk
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hij hik
        have hjK : j ≤ Kmax := (Finset.mem_Icc.mp (Finset.mem_coe.mp hj)).2
        have hkK : k ≤ Kmax := (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).2
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact (mem_sdiff.mp hij).2 (hS_anti j (k - 1) (by omega) (by omega) (mem_sdiff.mp hik).1)
        · exact (mem_sdiff.mp hik).2 (hS_anti k (j - 1) (by omega) (by omega) (mem_sdiff.mp hij).1)
      have hbiU : (Finset.Icc 1 Kmax).biUnion (fun k ↦ S (k - 1) \ S k) = A t := by
        ext i
        constructor
        · intro hi
          obtain ⟨k, hk, hmem⟩ := mem_biUnion.mp hi
          have := (mem_sdiff.mp hmem).1
          dsimp [S] at this; split_ifs at this
          · exact this
          · exact (mem_filter.mp this).1
        · intro hi
          let bad : Finset ℕ := (range (Kmax + 1)).filter (fun k ↦ i ∉ S k)
          have hne_bad : bad.Nonempty := ⟨Kmax, mem_filter.mpr ⟨by simp, by simp [hS_Kmax]⟩⟩
          let k := bad.min' hne_bad
          have hk_mem : k ∈ bad := Finset.min'_mem bad hne_bad
          have hk_pos : 1 ≤ k := by
            by_contra h0
            have : k = 0 := by omega
            rw [this] at hk_mem
            exact (mem_filter.mp hk_mem).2 (by simpa [S] using hi)
          have hk_le : k ≤ Kmax := by
            have := (mem_filter.mp hk_mem).1; rw [mem_range] at this; omega
          have hprev : i ∈ S (k - 1) := by
            by_contra hnot
            have : k - 1 ∈ bad := mem_filter.mpr ⟨mem_range.mpr (by omega), hnot⟩
            have := Finset.min'_le bad (k - 1) this
            omega
          exact mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
            mem_sdiff.mpr ⟨hprev, (mem_filter.mp hk_mem).2⟩⟩
      rw [← hbiU, Finset.sum_biUnion hdisj]
    have hsum_ub : 2 * ∑ i ∈ A t, Real.sqrt (3 * Real.log (T : ℝ) / (2 * (N i t : ℝ))) < Δ := by
      have heq_sum : 2 * ∑ i ∈ A t, Real.sqrt (3 * Real.log (T : ℝ) / (2 * (N i t : ℝ))) =
          Real.sqrt (6 * Real.log (T : ℝ)) * ∑ i ∈ A t, 1 / Real.sqrt (N i t : ℝ) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hN_nn : (0 : ℝ) ≤ (N i t : ℝ) := Nat.cast_nonneg _
        have h2 : (2 : ℝ) * Real.sqrt (3 * Real.log (T : ℝ) / (2 * (N i t : ℝ))) =
            Real.sqrt (4 * (3 * Real.log (T : ℝ) / (2 * (N i t : ℝ)))) := by
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
        rw [h2, show 4 * (3 * Real.log (T : ℝ) / (2 * (N i t : ℝ))) =
            (6 * Real.log (T : ℝ)) / (N i t : ℝ) by ring,
          Real.sqrt_div (by positivity)]
        ring
      rw [heq_sum, hpart_sum]
      calc Real.sqrt (6 * Real.log (T : ℝ)) *
            ∑ k ∈ Finset.Icc 1 Kmax, ∑ i ∈ S (k - 1) \ S k, 1 / Real.sqrt (N i t : ℝ)
          ≤ Real.sqrt (6 * Real.log (T : ℝ)) *
              ∑ k ∈ Finset.Icc 1 Kmax, ((S (k - 1)).card - (S k).card : ℝ) *
                (Δ / (Real.sqrt (α k) * (m : ℝ) * Real.sqrt (6 * Real.log (T : ℝ)))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm_bd) (Real.sqrt_nonneg _)
        _ = (Δ / (m : ℝ)) *
              ∑ k ∈ Finset.Icc 1 Kmax, ((S (k - 1)).card - (S k).card : ℝ) / Real.sqrt (α k) := by
            have hsr : Real.sqrt (6 * Real.log (T : ℝ)) ≠ 0 :=
              (Real.sqrt_pos.mpr (by positivity)).ne'
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun k _ ↦ ?_
            field_simp [hsr, hm_pos.ne']
        _ ≤ (Δ / (m : ℝ)) * ((4 / 5 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoeff_bd (div_nonneg hΔ_pos.le hm_pos.le)
        _ = (4 / 5 : ℝ) * Δ := by field_simp [hm_pos.ne']
        _ < Δ := by linarith
    linarith [hucb t ht]
  -- Charge each round t ∈ G to its lowest qualifying level k ∈ [1, Kmax].
  let Gk (k : ℕ) : Finset ℕ := G.filter (fun t ↦
    β k * (m : ℝ) ≤ ((A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k (gap (A t)))).card)
  have hcover : ∑ t ∈ G, gap (A t) ≤ ∑ k ∈ Finset.Icc 1 Kmax, ∑ t ∈ Gk k, gap (A t) := by
    have hgap_nn (t : ℕ) (ht : t ∈ G) : 0 ≤ gap (A t) := (hgap_pos t ht).le
    calc ∑ t ∈ G, gap (A t)
        ≤ ∑ t ∈ (Finset.Icc 1 Kmax).biUnion Gk, gap (A t) :=
          sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
            obtain ⟨k, hk, hcond⟩ := hexists_level t ht
            exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨ht, hcond⟩⟩)
            (fun t ht _ ↦ by
              obtain ⟨k, _, htk⟩ := mem_biUnion.mp ht
              exact hgap_nn t (mem_filter.mp htk).1)
      _ ≤ ∑ k ∈ Finset.Icc 1 Kmax, ∑ t ∈ Gk k, gap (A t) := by
          have hind (s : Finset ℕ) : ∑ t ∈ s.biUnion Gk, gap (A t) ≤
              ∑ k ∈ s, ∑ t ∈ Gk k, gap (A t) := by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert k s hks ih =>
              rw [Finset.biUnion_insert, sum_insert hks]
              have hnn : ∀ t ∈ Gk k ∩ s.biUnion Gk, 0 ≤ gap (A t) := fun t ht ↦
                hgap_nn t (mem_filter.mp (mem_inter.mp ht).1).1
              have hu := Finset.sum_union_inter (s₁ := Gk k) (s₂ := s.biUnion Gk)
                (f := fun t ↦ gap (A t))
              have hle_inter : 0 ≤ ∑ t ∈ Gk k ∩ s.biUnion Gk, gap (A t) := sum_nonneg hnn
              linarith
          exact hind _
  have hlevel_bd (k : ℕ) (hk : k ∈ Finset.Icc 1 Kmax) :
      ∑ t ∈ Gk k, gap (A t) ≤
        12 * (α k / β k) * (m : ℝ) * Real.log (T : ℝ) * ∑ i ∈ sub, 1 / Δ₀ i := by
    let Rki (i : ι) : Finset ℕ :=
      (Gk k).filter (fun t ↦ i ∈ A t ∧ (N i t : ℝ) ≤ mk k (gap (A t)))
    have hβ_pos : 0 < β k := by dsimp [β]; positivity
    have hcharge : ∑ t ∈ Gk k, gap (A t) ≤
        (1 / (β k * (m : ℝ))) * ∑ i ∈ sub, ∑ t ∈ Rki i, gap (A t) := by
      rw [mul_sum]
      calc ∑ t ∈ Gk k, gap (A t)
          ≤ ∑ t ∈ Gk k, (1 / (β k * (m : ℝ))) *
              ∑ i ∈ sub, (if i ∈ A t ∧ (N i t : ℝ) ≤ mk k (gap (A t)) then gap (A t) else 0) := by
            refine sum_le_sum fun t ht ↦ ?_
            have htG : t ∈ G := (mem_filter.mp ht).1
            have hcnt : β k * (m : ℝ) ≤
                ((A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k (gap (A t)))).card :=
              (mem_filter.mp ht).2
            have hgap_nn : 0 ≤ gap (A t) := (hgap_pos t htG).le
            have hsum_eq :
                ∑ i ∈ sub, (if i ∈ A t ∧ (N i t : ℝ) ≤ mk k (gap (A t)) then gap (A t) else 0) =
                  (((A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k (gap (A t)))).card : ℝ) *
                    gap (A t) := by
              rw [← sum_filter, sum_const, nsmul_eq_mul]
              have hf : sub.filter (fun i ↦ i ∈ A t ∧ (N i t : ℝ) ≤ mk k (gap (A t))) =
                  (A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k (gap (A t))) := by
                ext i; simp only [mem_filter]
                exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hsub t htG h.1, h.1, h.2⟩⟩
              rw [hf]
            rw [hsum_eq]
            have h1 : 1 ≤ (1 / (β k * (m : ℝ))) *
                (((A t).filter (fun i ↦ (N i t : ℝ) ≤ mk k (gap (A t)))).card : ℝ) := by
              rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hβ_pos hm_pos)]
              linarith
            nlinarith
      _ = ∑ i ∈ sub, (1 / (β k * (m : ℝ))) * ∑ t ∈ Rki i, gap (A t) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          simp [Rki, sum_filter]
    have harm_bd (i : ι) (hi : i ∈ sub) :
        ∑ t ∈ Rki i, gap (A t) ≤
          2 * (α k * (m : ℝ) ^ 2 * (6 * Real.log (T : ℝ))) / Δ₀ i := by
      refine charge_arm_sum_le A i gap (by dsimp [α]; positivity) (hΔ₀_pos i hi)
        (fun t ht ↦ (mem_filter.mp ht).2.1)
        (fun t ht ↦ hpos t (mem_filter.mp (mem_filter.mp ht).1).1 i (mem_filter.mp ht).2.1)
        (fun t ht ↦ hgap_ge t (mem_filter.mp (mem_filter.mp ht).1).1 i (mem_filter.mp ht).2.1)
        (fun t ht ↦ (mem_filter.mp ht).2.2)
    calc ∑ t ∈ Gk k, gap (A t)
        ≤ (1 / (β k * (m : ℝ))) * ∑ i ∈ sub, ∑ t ∈ Rki i, gap (A t) := hcharge
      _ ≤ (1 / (β k * (m : ℝ))) * ∑ i ∈ sub,
            2 * (α k * (m : ℝ) ^ 2 * (6 * Real.log (T : ℝ))) / Δ₀ i :=
          mul_le_mul_of_nonneg_left (sum_le_sum harm_bd) (by positivity)
      _ = 12 * (α k / β k) * (m : ℝ) * Real.log (T : ℝ) * ∑ i ∈ sub, 1 / Δ₀ i := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          field_simp [hβ_pos.ne', hm_pos.ne', (hΔ₀_pos i hi).ne']
          ring
  have hgeom_ratio : ∑ k ∈ Finset.Icc 1 Kmax, α k / β k ≤ 75 := by
    have hpt (k : ℕ) : α k / β k = 25 * (3 / 4 : ℝ) ^ k := by
      dsimp [α, β]
      rw [mul_div_assoc, ← div_pow]; norm_num
    simp_rw [hpt, ← mul_sum]
    have hsum_le : ∑ k ∈ Finset.Icc 1 Kmax, (3 / 4 : ℝ) ^ k ≤ 3 := by
      have hsub_eq : ∑ k ∈ Finset.Icc 1 Kmax, (3 / 4 : ℝ) ^ k =
          ∑ k ∈ range (Kmax + 1), (3 / 4 : ℝ) ^ k - 1 := by
        have heq : Finset.Icc 1 Kmax = (range (Kmax + 1)).erase 0 := by ext x; simp; omega
        have h := add_sum_erase (range (Kmax + 1)) (fun k ↦ (3 / 4 : ℝ) ^ k)
          (mem_range.mpr (Nat.succ_pos Kmax))
        rw [heq]; simp only [pow_zero] at h; linarith
      have htel : ∑ k ∈ range (Kmax + 1), (3 / 4 : ℝ) ^ k =
          (1 - (3 / 4 : ℝ) ^ (Kmax + 1)) / (1 - 3 / 4) := by
        rw [geom_sum_eq (by norm_num)]; ring
      rw [hsub_eq, htel]
      have hq : (1 - (3 / 4 : ℝ) ^ (Kmax + 1)) / (1 - 3 / 4) - 1 =
          3 - 4 * (3 / 4 : ℝ) ^ (Kmax + 1) := by ring
      rw [hq]; linarith [show 0 ≤ (3 / 4 : ℝ) ^ (Kmax + 1) by positivity]
    linarith
  have hsub_sum_nn : 0 ≤ ∑ i ∈ sub, 1 / Δ₀ i :=
    sum_nonneg fun i hi ↦ div_nonneg zero_le_one (hΔ₀_pos i hi).le
  calc ∑ t ∈ G, gap (A t)
      ≤ ∑ k ∈ Finset.Icc 1 Kmax, ∑ t ∈ Gk k, gap (A t) := hcover
    _ ≤ ∑ k ∈ Finset.Icc 1 Kmax,
          12 * (α k / β k) * (m : ℝ) * Real.log (T : ℝ) * ∑ i ∈ sub, 1 / Δ₀ i :=
        sum_le_sum hlevel_bd
    _ = 12 * (m : ℝ) * Real.log (T : ℝ) * (∑ i ∈ sub, 1 / Δ₀ i) *
          ∑ k ∈ Finset.Icc 1 Kmax, α k / β k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    _ ≤ 12 * (m : ℝ) * Real.log (T : ℝ) * (∑ i ∈ sub, 1 / Δ₀ i) * 75 :=
        mul_le_mul_of_nonneg_left hgeom_ratio (by positivity)
    _ = 900 * (m : ℝ) * Real.log (T : ℝ) * ∑ i ∈ sub, 1 / Δ₀ i := by ring


end CombinatorialBandits

attribute [nolint provenance taxonomy]
  combArmGap_nonneg combArmGap_le_superArmGap
  combPullCount_succ combPullCount_mono combUCB1_peeling_regret_le

end OptimizationDynamics.OnlineLearning
