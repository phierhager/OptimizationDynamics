/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MechanismAndAuction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Auction extensions: all-pay, multi-unit, combinatorial VCG core, and Crémer–McLean

Extends `OptimizationDynamics.Game.MechanismAndAuction` (`10.25`) to cover:

1. **All-pay auctions (`[myerson1981]`)**: general `n`-bidder symmetric all-pay equilibrium and
   revenue equivalence (`all_pay_auction_equilibrium_and_revenue`), plus the explicit two-bidder
   `Uniform[0, 1]` all-pay revenue `1 / 3` (`uniform_two_bidder_all_pay_eq_second_revenue`).
2. **Multi-unit (`k`-unit) Vickrey auctions (`[vickrey1961]`)**: DSIC, social efficiency,
   no-positive-transfers, and individual rationality for uniform `(k + 1)`-st price auctions with
   unit-demand bidders (`multi_unit_vickrey_dsic_efficient_ir`), plus multi-unit revenue
   equivalence (`multi_unit_revenue_equivalence`).
3. **Combinatorial auctions and core (`[clarke1971]`, `[ausubel2002]`)**: Clarke–VCG truthfulness
   and IR over pairwise-disjoint bundle allocations (`combinatorial_vcg_dsic_ir_npt`), and the
   Ausubel–Milgrom core theorem under coalitional submodularity
   (`combinatorial_vcg_in_core_of_coalitional_submodular`).
4. **Correlated-value full surplus extraction (`[cremer1988]`)**: exact BIC, exact interim-IR, and
   100% expected surplus extraction via Crémer–McLean side-bet lotteries whenever each bidder's
   conditional belief rows are linearly independent (`cremer_mclean_full_surplus_extraction`).
-/

@[expose] public section

open Set Finset MeasureTheory

namespace OptimizationDynamics.Game

/-! ### All-pay auctions and revenue equivalence -/

section AllPayAuctions

/-- **General symmetric all-pay auction equilibrium and revenue equivalence (`10.25`,
`[myerson1981]`).** For `n ≥ 2` i.i.d. bidders with types in `[a, b]`, CDF `F` (`F a = 0`,
`F b = 1`), and continuous density `f` (`HasDerivAt F (f v) v`), the symmetric all-pay bid
function `b v = v * F v ^ (n - 1) - ∫ t in a..v, F t ^ (n - 1)` is:
1. single-parameter IC for the efficient interim allocation `x v = F v ^ (n - 1)` (i.e., bidding
   `b v` is a Bayes–Nash equilibrium against truthful rivals);
2. interim individually rational (`0 ≤ v * x v - b v`);
3. revenue-equivalent to every other IC mechanism with allocation `x` and `p a = 0` (in
   particular the second-price Vickrey auction).
This differs from `[myerson1981]` by deriving IC and IR directly from
`myerson_ic_iff_monotone_and_integral` without requiring differentiability of the density `f`. -/
@[main_result, cite myerson1981 "Revenue equivalence applied to all-pay auctions"
    (relation := adapted)]
theorem all_pay_auction_equilibrium_and_revenue {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n)
    {F f pSP : ℝ → ℝ}
    (hF_deriv : ∀ v ∈ Icc a b, HasDerivAt F (f v) v)
    (hf_nn : ∀ v ∈ Icc a b, 0 ≤ f v)
    (hFa : F a = 0)
    (hsp_ic : IsSingleParamIC (fun v ↦ F v ^ (n - 1)) pSP a b) (hsp_a : pSP a = 0) :
    let x : ℝ → ℝ := fun v ↦ F v ^ (n - 1)
    let bid : ℝ → ℝ := fun v ↦ v * x v - ∫ t in a..v, x t
    IsSingleParamIC x bid a b ∧
      (∀ v ∈ Icc a b, 0 ≤ v * x v - bid v) ∧
      (∀ v ∈ Icc a b, bid v = pSP v) ∧
      (∫ v in a..b, bid v * f v = ∫ v in a..b, pSP v * f v) := by
  intro x bid
  have hF_mono : MonotoneOn F (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun v hv ↦ (hF_deriv v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hF_deriv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      fun v hv ↦ by
        rw [(hF_deriv v (interior_subset hv)).deriv]
        exact hf_nn v (interior_subset hv)
  have hF_nn : ∀ v ∈ Icc a b, 0 ≤ F v := fun v hv ↦ hFa ▸ hF_mono ⟨le_rfl, hab⟩ hv hv.1
  have hx_mono : MonotoneOn x (Icc a b) := fun s hs t ht hst ↦
    pow_le_pow_left₀ (hF_nn s hs) (hF_mono hs ht hst) (n - 1)
  have hbid_ic : IsSingleParamIC x bid a b := by
    rw [myerson_ic_iff_monotone_and_integral hab]
    exact ⟨hx_mono, fun θ _ ↦ by simp [bid]⟩
  have hbid_ir : ∀ v ∈ Icc a b, 0 ≤ v * x v - bid v := fun v hv ↦ by
    have : v * x v - bid v = ∫ t in a..v, x t := by dsimp [bid]; ring
    rw [this]
    exact intervalIntegral.integral_nonneg hv.1 fun t ht ↦
      pow_nonneg (hF_nn t ⟨ht.1, ht.2.trans hv.2⟩) (n - 1)
  have hbid_a : bid a = pSP a := by
    rw [hsp_a]
    simp [bid, x, hFa, zero_pow (by omega : n - 1 ≠ 0)]
  have hrev := revenue_equivalence (f := f) hab hbid_ic hsp_ic (fun _ _ ↦ rfl) hbid_a
  exact ⟨hbid_ic, hbid_ir, hrev.1, hrev.2⟩

/-- **Two-bidder `Uniform[0, 1]` all-pay vs. second-price revenue equivalence (`10.25`).**
In a two-bidder symmetric `Uniform[0, 1]` private-value auction, the all-pay equilibrium bid
`bid v = v² / 2` (paid regardless of winning) is IC and IR for `x v = v` and achieves exact total
expected revenue `2 * (1 / 6) = 1 / 3`, matching the Vickrey second-price auction. -/
@[main_result, folklore]
theorem uniform_two_bidder_all_pay_eq_second_revenue :
    let x : ℝ → ℝ := fun v ↦ v
    let bidAP : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    let pSP : ℝ → ℝ := fun v ↦ ∫ t in (0 : ℝ)..v, t
    IsSingleParamIC x bidAP 0 1 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ v * x v - bidAP v) ∧
      (2 * ∫ v in (0 : ℝ)..1, bidAP v = 1 / 3) ∧
      (2 * ∫ v in (0 : ℝ)..1, bidAP v = 2 * ∫ v in (0 : ℝ)..1, pSP v) := by
  intro x bidAP pSP
  have h := all_pay_auction_equilibrium_and_revenue (a := 0) (b := 1) (n := 2) zero_le_one le_rfl
    (F := id) (f := fun _ ↦ 1) (pSP := pSP)
    (fun v _ ↦ hasDerivAt_id v) (fun _ _ ↦ zero_le_one) rfl
    (by
      rw [myerson_ic_iff_monotone_and_integral zero_le_one]
      refine ⟨fun s _ t _ hst ↦ by simpa using hst, fun θ _ ↦ ?_⟩
      simp [pSP, integral_id]; ring)
    (by simp [pSP])
  have hbid_eq : ∀ v : ℝ, bidAP v = v * v ^ 1 - ∫ t in (0 : ℝ)..v, t ^ 1 := fun v ↦ by
    simp [bidAP, integral_id]; ring
  have hrev : 2 * ∫ v in (0 : ℝ)..1, bidAP v = 1 / 3 := by
    simp only [bidAP, intervalIntegral.integral_div, integral_pow]; norm_num
  have hsp_eq := uniform_twoBidder_first_eq_second_revenue
  refine ⟨?_, fun v hv ↦ by simp only [x, bidAP]; nlinarith [hv.1], hrev, ?_⟩
  · refine fun θ hθ θ' hθ' ↦ ?_
    have hi := h.1 θ hθ θ' hθ'
    simp only [id_eq, show (2 : ℕ) - 1 = 1 by rfl, pow_one, integral_id] at hi
    dsimp only [x, bidAP]
    linarith
  · rw [hrev, hsp_eq.2.2.2]

end AllPayAuctions

/-! ### Multi-unit (`k`-unit) Vickrey auctions and revenue equivalence -/

section MultiUnitAuctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Highest losing bid for bidder `i` in a `k`-unit uniform-price auction: the `k`-th largest
bid among opponents `univ.erase i`, or `0` if fewer than `k` opponents exist. -/
noncomputable def multiUnitPrice (k : ℕ) (b : ι → ℝ) (i : ι) : ℝ :=
  open Classical in
  if h : ∃ p : ℝ, (univ.erase i |>.filter fun j ↦ p < b j).card < k ∧
      ∀ q : ℝ, q < p → k ≤ (univ.erase i |>.filter fun j ↦ q < b j).card then
    h.choose
  else 0

/-- **Multi-unit (`k`-unit) Vickrey uniform `(k + 1)`-st price auction (`10.25`, `[vickrey1961]`).**
For any `k : ℕ` identical units and finite bidder set `ι` with unit-demand valuations, let `alloc`
select `min k |ι|` bidders of highest reported value (`(alloc b).card = min k |ι|` and
`∀ i ∈ alloc b, ∀ j ∉ alloc b, b j ≤ b i`), and charge each winner the uniform `k`-th highest
opponent bid `multiUnitPrice k b i` (or `0` for losers and when `|ι| ≤ k`). Then the mechanism is
dominant-strategy incentive compatible, socially efficient, has no positive transfers for
nonnegative bids, and is individually rational. This differs from `[vickrey1961]` by defining the
`(k + 1)`-st price via the threshold cardinality predicate without sorting lists. -/
@[main_result, cite vickrey1961 "Multi-unit uniform-price Vickrey auction" (relation := adapted)]
theorem multi_unit_vickrey_dsic_efficient_ir (k : ℕ) (alloc : (ι → ℝ) → Finset ι)
    (hcard : ∀ b, (alloc b).card = min k (Fintype.card ι))
    (htop : ∀ b i j, i ∈ alloc b → j ∉ alloc b → b j ≤ b i) :
    let pay : ι → (ι → ℝ) → ℝ := fun i b ↦ if i ∈ alloc b then multiUnitPrice k b i else 0
    let util : ι → ℝ → (ι → ℝ) → ℝ := fun i vi b ↦ (if i ∈ alloc b then vi else 0) - pay i b
    (∀ i vi b bi', util i vi (Function.update b i bi') ≤ util i vi (Function.update b i vi)) ∧
    (∀ v (S : Finset ι), (∀ i, 0 ≤ v i) → S.card ≤ k → ∑ i ∈ S, v i ≤ ∑ i ∈ alloc v, v i) ∧
    (∀ b, (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ pay i b) ∧
    (∀ i vi, 0 ≤ vi → ∀ b, 0 ≤ util i vi (Function.update b i vi)) := by
  intro pay util
  by_cases hk : k = 0
  · subst hk
    have hemp : ∀ b, alloc b = ∅ := fun b ↦
      Finset.card_eq_zero.mp (by rw [hcard]; simp)
    refine ⟨fun _ _ _ _ ↦ by simp [util, pay, hemp],
      fun v S _ hS ↦ by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS), hemp],
      fun _ _ _ ↦ by simp [pay, hemp],
      fun _ _ _ _ ↦ by simp [util, pay, hemp]⟩
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  by_cases hfull : Fintype.card ι ≤ k
  · have hall : ∀ b, alloc b = Finset.univ := fun b ↦
      Finset.eq_univ_of_card (alloc b) (by rw [hcard, min_eq_right hfull])
    have hp0 : ∀ (b : ι → ℝ) (i : ι), multiUnitPrice k b i = 0 := fun b i ↦ by
      classical
      dsimp only [multiUnitPrice]
      have hneg : ¬ ∃ p : ℝ, (univ.erase i |>.filter fun j ↦ p < b j).card < k ∧
          ∀ q : ℝ, q < p → k ≤ (univ.erase i |>.filter fun j ↦ q < b j).card := by
        rintro ⟨p, _, hq⟩
        have hcard_lt : (univ.erase i).card < k := by
          rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]
          have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
          omega
        have := hq (p - 1) (by linarith)
        have := Finset.card_filter_le (univ.erase i) (fun j ↦ p - 1 < b j)
        omega
      exact dite_eq_right hneg
    refine ⟨fun i vi b bi' ↦ by simp [util, pay, hall, hp0],
      fun v S hv_nn _ ↦ by
        rw [hall v]
        exact Finset.sum_le_univ_sum_of_nonneg hv_nn,
      fun b _ i ↦ by simp [pay, hall, hp0],
      fun i vi hvi b ↦ by simp [util, pay, hall, hp0, hvi]⟩
  have hlt_card_ι : k < Fintype.card ι := Nat.lt_of_not_ge hfull
  have hprice_indep : ∀ (i : ι) (b : ι → ℝ) (x : ℝ),
      multiUnitPrice k (Function.update b i x) i = multiUnitPrice k b i := fun i b x ↦ by
    classical
    have hf : ∀ p : ℝ, (univ.erase i |>.filter fun j ↦ p < Function.update b i x j) =
        (univ.erase i |>.filter fun j ↦ p < b j) := fun p ↦
      Finset.filter_congr fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [multiUnitPrice, hf]
  have hex_thresh : ∀ (i : ι) (b : ι → ℝ),
      ∃ p : ℝ, (univ.erase i |>.filter fun j ↦ p < b j).card < k ∧
        ∀ q : ℝ, q < p → k ≤ (univ.erase i |>.filter fun j ↦ q < b j).card := by
    intro i b
    have hge : k ≤ (univ.erase i).card := by
      rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]; omega
    have hne : (univ.erase i).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hge)
    let S : Finset ℝ := (univ.erase i).image b
    have hSne : S.Nonempty := hne.image b
    let T : Finset ℝ := S.filter fun p ↦ (univ.erase i |>.filter fun j ↦ p < b j).card < k
    have hTne : T.Nonempty := by
      refine ⟨S.max' hSne, Finset.mem_filter.mpr ⟨Finset.max'_mem S hSne, ?_⟩⟩
      have hemp : (univ.erase i |>.filter fun j ↦ S.max' hSne < b j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj ↦
          not_lt.mpr (Finset.le_max' S (b j) (Finset.mem_image_of_mem b hj))
      rw [hemp, Finset.card_empty]
      exact hk_pos
    let p₀ : ℝ := T.min' hTne
    have hp₀_mem : p₀ ∈ T := Finset.min'_mem T hTne
    have hp₀_lt : (univ.erase i |>.filter fun j ↦ p₀ < b j).card < k :=
      (Finset.mem_filter.mp hp₀_mem).2
    refine ⟨p₀, hp₀_lt, fun q hq ↦ ?_⟩
    have hge_le : k ≤ (univ.erase i |>.filter fun j ↦ p₀ ≤ b j).card := by
      let Slt : Finset ℝ := S.filter fun s ↦ s < p₀
      by_cases hSlt : Slt.Nonempty
      · let r : ℝ := Slt.max' hSlt
        have hr_mem : r ∈ Slt := Finset.max'_mem Slt hSlt
        have hr_S : r ∈ S := (Finset.mem_filter.mp hr_mem).1
        have hr_lt : r < p₀ := (Finset.mem_filter.mp hr_mem).2
        have hr_notT : r ∉ T := fun hT ↦ not_lt_of_ge (Finset.min'_le T r hT) hr_lt
        have hr_ge : k ≤ (univ.erase i |>.filter fun j ↦ r < b j).card := by
          by_contra hlt; push Not at hlt
          exact hr_notT (Finset.mem_filter.mpr ⟨hr_S, hlt⟩)
        have hfeq : (univ.erase i |>.filter fun j ↦ r < b j) =
            (univ.erase i |>.filter fun j ↦ p₀ ≤ b j) :=
          Finset.filter_congr fun j hj ↦ by
            constructor
            · intro hrb; by_contra hlt; push Not at hlt
              have hbSlt : b j ∈ Slt :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b hj, hlt⟩
              exact not_lt_of_ge (Finset.le_max' Slt (b j) hbSlt) hrb
            · intro hp0; exact lt_of_lt_of_le hr_lt hp0
        rwa [← hfeq]
      · have hsub : univ.erase i ⊆ (univ.erase i).filter fun j ↦ p₀ ≤ b j := fun j hj ↦ by
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          by_contra hlt; push Not at hlt
          exact hSlt ⟨b j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b hj, hlt⟩⟩
        exact hge.trans (Finset.card_le_card hsub)
    have hsub : ((univ.erase i).filter fun j ↦ p₀ ≤ b j) ⊆
        ((univ.erase i).filter fun j ↦ q < b j) := fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        lt_of_lt_of_le hq (Finset.mem_filter.mp hj).2⟩
    exact hge_le.trans (Finset.card_le_card hsub)
  have hprice_char : ∀ (i : ι) (b : ι → ℝ),
      (∀ p : ℝ, multiUnitPrice k b i < p →
        (univ.erase i |>.filter fun j ↦ p < b j).card < k) ∧
      (∀ q : ℝ, q < multiUnitPrice k b i →
        k ≤ (univ.erase i |>.filter fun j ↦ q < b j).card) := by
    intro i b
    classical
    have h := hex_thresh i b
    simp only [multiUnitPrice, dite_eq_left h]
    refine ⟨fun p hp ↦ ?_, h.choose_spec.2⟩
    have hsub : ((univ.erase i).filter fun j ↦ p < b j) ⊆
        ((univ.erase i).filter fun j ↦ h.choose < b j) := fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        lt_trans hp (Finset.mem_filter.mp hj).2⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) h.choose_spec.1
  have hwin_iff : ∀ (i : ι) (b : ι → ℝ) (x : ℝ),
      (multiUnitPrice k b i < x → i ∈ alloc (Function.update b i x)) ∧
      (i ∈ alloc (Function.update b i x) → multiUnitPrice k b i ≤ x) := by
    intro i b x
    constructor
    · intro hgt
      by_contra hnot
      have hcard_lt : (alloc (Function.update b i x)).card = k := by
        rw [hcard]
        by_contra hne
        have hle : Fintype.card ι ≤ k := by omega
        have hall : alloc (Function.update b i x) = Finset.univ :=
          Finset.eq_univ_of_card (alloc (Function.update b i x)) (by rw [hcard, min_eq_right hle])
        exact hnot (by rw [hall]; exact mem_univ i)
      let q : ℝ := (multiUnitPrice k b i + x) / 2
      have hq_gt : multiUnitPrice k b i < q := by dsimp [q]; linarith
      have hq_lt : q < x := by dsimp [q]; linarith
      have hsub : alloc (Function.update b i x) ⊆ (univ.erase i).filter fun j ↦ q < b j := by
        intro j hj
        have hji : j ≠ i := fun heq ↦ hnot (heq ▸ hj)
        have hle := htop (Function.update b i x) j i hj hnot
        rw [Function.update_self, Function.update_of_ne hji] at hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, mem_univ j⟩,
          lt_of_lt_of_le hq_lt hle⟩
      have := (hprice_char i b).1 q hq_gt
      have hle_c := Finset.card_le_card hsub
      omega
    · intro hin
      by_contra hlt; push Not at hlt
      have hge := (hprice_char i b).2 x hlt
      have hsub : (univ.erase i |>.filter fun j ↦ x < b j) ⊆ alloc (Function.update b i x) := by
        intro j hj
        by_contra hjnot
        have hji := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
        have hle := htop (Function.update b i x) i j hin hjnot
        rw [Function.update_self, Function.update_of_ne hji] at hle
        linarith [(Finset.mem_filter.mp hj).2]
      have hmem_s : (insert i (univ.erase i |>.filter fun j ↦ x < b j)).card ≤
          (alloc (Function.update b i x)).card :=
        Finset.card_le_card (Finset.insert_subset hin hsub)
      have hni : i ∉ (univ.erase i |>.filter fun j ↦ x < b j) := by simp
      rw [Finset.card_insert_of_notMem hni, hcard] at hmem_s
      omega
  have hdsic : ∀ i vi b bi',
      util i vi (Function.update b i bi') ≤ util i vi (Function.update b i vi) := by
    intro i vi b bi'
    dsimp only [util, pay]
    rw [hprice_indep, hprice_indep]
    set p := multiUnitPrice k b i
    have hR : (if i ∈ alloc (Function.update b i vi) then vi else 0) -
        (if i ∈ alloc (Function.update b i vi) then p else 0) = max (vi - p) 0 := by
      by_cases hin : i ∈ alloc (Function.update b i vi)
      · simp only [hin, ↓reduceIte]
        exact (max_eq_left (sub_nonneg.mpr ((hwin_iff i b vi).2 hin))).symm
      · simp only [hin, ↓reduceIte, sub_self]
        have hle : vi ≤ p := by
          by_contra hgt; push Not at hgt; exact hin ((hwin_iff i b vi).1 hgt)
        exact (max_eq_right (sub_nonpos.mpr hle)).symm
    rw [hR]
    by_cases hin' : i ∈ alloc (Function.update b i bi')
    · simp only [hin', ↓reduceIte]; exact le_max_left _ _
    · simp only [hin', ↓reduceIte, sub_self]; exact le_max_right _ _
  have heff : ∀ v (S : Finset ι), (∀ i, 0 ≤ v i) → S.card ≤ k →
      ∑ i ∈ S, v i ≤ ∑ i ∈ alloc v, v i := by
    intro v S hv_nn hS
    have hScard : S.card ≤ (alloc v).card := by
      rw [hcard]; exact le_min hS (Finset.card_le_univ S)
    have hsdiff : (S \ alloc v).card ≤ (alloc v \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S (alloc v)
      have h2 := Finset.card_sdiff_add_card_inter (alloc v) S
      rw [Finset.inter_comm] at h2
      omega
    have hdisj1 : Disjoint (S ∩ alloc v) (S \ alloc v) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hdisj2 : Disjoint (alloc v ∩ S) (alloc v \ S) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hS_split : ∑ i ∈ S, v i = ∑ i ∈ S ∩ alloc v, v i + ∑ i ∈ S \ alloc v, v i := by
      rw [← Finset.sum_union hdisj1,
        show (S ∩ alloc v) ∪ (S \ alloc v) = S by ext j; simp; tauto]
    have hA_split : ∑ i ∈ alloc v, v i =
        ∑ i ∈ S ∩ alloc v, v i + ∑ i ∈ alloc v \ S, v i := by
      rw [Finset.inter_comm, ← Finset.sum_union hdisj2,
        show (alloc v ∩ S) ∪ (alloc v \ S) = alloc v by ext j; simp; tauto]
    rw [hS_split, hA_split]
    by_cases hne1 : (S \ alloc v).Nonempty
    · have hne2 : (alloc v \ S).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le
        (Finset.card_pos.mpr hne1) hsdiff)
      have hsum_le : ∑ j ∈ S \ alloc v, v j ≤ ∑ j ∈ alloc v \ S, v j := by
        obtain ⟨im, him, hmin⟩ := Finset.exists_min_image (alloc v \ S) v hne2
        calc ∑ j ∈ S \ alloc v, v j
            ≤ ∑ _j ∈ S \ alloc v, v im := Finset.sum_le_sum fun j hj ↦
              htop v im j (Finset.mem_sdiff.mp him).1 (Finset.mem_sdiff.mp hj).2
          _ = (S \ alloc v).card * v im := by simp
          _ ≤ (alloc v \ S).card * v im :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsdiff) (hv_nn im)
          _ = ∑ _j ∈ alloc v \ S, v im := by simp
          _ ≤ ∑ j ∈ alloc v \ S, v j := Finset.sum_le_sum fun j hj ↦ hmin j hj
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne1, Finset.sum_empty, add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hv_nn j)
  refine ⟨hdsic, heff, ?_, ?_⟩
  · intro b hb i
    dsimp only [pay]; split_ifs
    · by_contra hneg; push Not at hneg
      classical
      have h := hex_thresh i b
      have hlt : h.choose < 0 := by
        simpa [multiUnitPrice, dite_eq_left h] using hneg
      have hsub : univ.erase i ⊆ (univ.erase i).filter fun j ↦ h.choose < b j := fun j hj ↦
        Finset.mem_filter.mpr ⟨hj, lt_of_lt_of_le hlt (hb j)⟩
      have hge_c : (univ.erase i).card ≤ ((univ.erase i).filter fun j ↦ h.choose < b j).card :=
        Finset.card_le_card hsub
      have hge_k : k ≤ (univ.erase i).card := by
        rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]; omega
      exact not_lt_of_ge (hge_k.trans hge_c) h.choose_spec.1
    · exact le_rfl
  · intro i vi hvi b
    dsimp only [util, pay]; rw [hprice_indep]
    by_cases hin : i ∈ alloc (Function.update b i vi)
    · simp only [hin, ↓reduceIte]; linarith [(hwin_iff i b vi).2 hin]
    · simp [hin]

/-- **Multi-unit revenue equivalence (`10.25`, `[myerson1981]`).** Any two symmetric IC `k`-unit
mechanisms on `[a, b]` with identical interim winning probability `x₁ = x₂` and matching lowest-type
payment charge identical interim payments and yield identical expected revenue against any type
density `f`. This differs from `[myerson1981]` by applying single-parameter revenue equivalence
directly to reduced-form interim winning probabilities. -/
@[main_result, cite myerson1981 "Multi-unit revenue equivalence" (relation := adapted)]
theorem multi_unit_revenue_equivalence {x₁ p₁ x₂ p₂ f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hic₁ : IsSingleParamIC x₁ p₁ a b) (hic₂ : IsSingleParamIC x₂ p₂ a b)
    (hx_eq : ∀ θ ∈ Icc a b, x₁ θ = x₂ θ) (hp_a : p₁ a = p₂ a) :
    (∀ θ ∈ Icc a b, p₁ θ = p₂ θ) ∧
      (∫ θ in a..b, p₁ θ * f θ = ∫ θ in a..b, p₂ θ * f θ) :=
  revenue_equivalence hab hic₁ hic₂ hx_eq hp_a

end MultiUnitAuctions

/-! ### Combinatorial auctions: VCG and Ausubel–Milgrom core theorem -/

section CombinatorialAuctions

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G]

/-- Feasible combinatorial allocation assigning pairwise-disjoint bundles `S i : Finset G` to
bidders `i : ι`. -/
abbrev CombAlloc (ι G : Type*) :=
  {S : ι → Finset G // Pairwise fun i j ↦ Disjoint (S i) (S j)}

instance : Nonempty (CombAlloc ι G) :=
  ⟨⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩⟩

noncomputable instance : Fintype (CombAlloc ι G) := by
  classical exact Subtype.fintype _

/-- **Combinatorial VCG auction truthfulness, efficiency, NPT, and IR (`10.25`, `[clarke1971]`).**
Over the finite type of pairwise-disjoint bundle allocations `CombAlloc ι G`, the efficient
Clarke–VCG mechanism is dominant-strategy incentive compatible, socially efficient, has no positive
transfers, and is individually rational for all nonnegative bundle valuations. This differs from
`[clarke1971]` by specializing the general finite-alternative VCG/Clarke theorems directly to
pairwise-disjoint bundle partitions. -/
@[main_result, cite clarke1971 "Combinatorial VCG / Clarke pivot mechanism" (relation := adapted)]
theorem combinatorial_vcg_dsic_ir_npt {Θ : ι → Type*}
    (val : ∀ i, Θ i → Finset G → ℝ) (alloc : (∀ i, Θ i) → CombAlloc ι G)
    (heff : ∀ (θ : ∀ j, Θ j) (S : CombAlloc ι G),
      ∑ j, val j (θ j) (S.1 j) ≤ ∑ j, val j (θ j) ((alloc θ).1 j)) :
    let vA : ∀ i, Θ i → CombAlloc ι G → ℝ := fun i θi S ↦ val i θi (S.1 i)
    let env : QuasilinearEnv ι Θ (CombAlloc ι G) :=
      ⟨vA, alloc, fun i θ ↦ clarkePay vA alloc i θ⟩
    (∀ (i : ι) (θi : Θ i) (θ : ∀ j, Θ j) (θi' : Θ i),
      env.util i θi (Function.update θ i θi') ≤ env.util i θi (Function.update θ i θi)) ∧
    (∀ (i : ι) (θ : ∀ j, Θ j), 0 ≤ clarkePay vA alloc i θ) ∧
    (∀ (i : ι) (θ : ∀ j, Θ j), (∀ B : Finset G, 0 ≤ val i (θ i) B) →
      0 ≤ val i (θ i) ((alloc θ).1 i) - clarkePay vA alloc i θ) := by
  intro vA env
  have hgroves' : env.IsGroves := by
    classical
    refine ⟨fun i θm ↦
      if hi : ∃ t : Θ i, True then
        let θfull : ∀ j, Θ j := fun j ↦ if hj : j = i then hj ▸ hi.choose else θm ⟨j, hj⟩
        clarkePivot vA i θfull
      else 0, fun i θ ↦ ?_⟩
    have hex : ∃ t : Θ i, True := ⟨θ i, trivial⟩
    simp only [env, dite_eq_left hex]
    have hpiv : clarkePivot vA i (fun j ↦ if hj : j = i then hj ▸ hex.choose else θ j) =
        clarkePivot vA i θ := by
      have hle : ∀ (θ₁ θ₂ : ∀ j, Θ j),
          (∀ j ∈ univ.erase i, θ₁ j = θ₂ j) → clarkePivot vA i θ₁ ≤ clarkePivot vA i θ₂ := by
        intro θ₁ θ₂ h12
        dsimp only [clarkePivot]
        let a₁ := Classical.choose (exists_max_image univ
          (fun a : CombAlloc ι G ↦ ∑ j ∈ univ.erase i, vA j (θ₁ j) a) univ_nonempty)
        have hspec₂ := (Classical.choose_spec (exists_max_image univ
          (fun a : CombAlloc ι G ↦ ∑ j ∈ univ.erase i, vA j (θ₂ j) a) univ_nonempty)).2 a₁
          (mem_univ _)
        have heq_a₁ : ∑ j ∈ univ.erase i, vA j (θ₁ j) a₁ =
            ∑ j ∈ univ.erase i, vA j (θ₂ j) a₁ :=
          Finset.sum_congr rfl fun j hj ↦ by rw [h12 j hj]
        rw [heq_a₁]; exact hspec₂
      exact le_antisymm
        (hle _ _ fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
        (hle _ _ fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
    dsimp only [clarkePay]
    rw [hpiv]
  exact ⟨groves_dsic env heff hgroves',
    fun i θ ↦ clarke_noPositiveTransfers vA alloc i θ,
    fun i θ hnn ↦ clarke_individuallyRational vA alloc heff (fun S ↦ hnn (S.1 i))⟩

/-- **Ausubel–Milgrom Core Theorem for combinatorial VCG (`10.25`, `[ausubel2002]`).**
Let `w : Finset ι → ℝ` be the coalitional welfare function on coalitions `C ⊆ univ` with
`w (univ \ {i}) = clarkePivot vA i θ` and `w univ = ∑ i, vA i (θ i) (alloc θ)`. If `w` satisfies
the **bidders-are-substitutes** submodularity inequality
`∀ C : Finset ι, ∑ i ∈ C, (w univ - w (univ \ {i})) ≤ w univ - w (univ \ C)`,
then the Clarke–VCG outcome `(u_i, seller_rev)` lies in the **Core**:
1. individual rationality for every bidder (`0 ≤ u_i`) and nonnegative seller revenue;
2. efficiency / budget balance (`seller_rev + ∑ i, u_i = w univ`);
3. no blocking coalition (`∀ C, w C ≤ seller_rev + ∑ i ∈ C, u_i`).
This differs from `[ausubel2002]` by isolating the exact coalitional submodularity inequality that
characterizes core membership for the VCG payoff vector. -/
@[main_result, cite ausubel2002 "Theorem 7 (VCG is in the core under bidders-are-substitutes)"
    (relation := adapted)]
theorem combinatorial_vcg_in_core_of_coalitional_submodular
    (v : ι → Finset G → ℝ) (alloc : CombAlloc ι G) (w : Finset ι → ℝ)
    (hw_all : w univ = ∑ i, v i (alloc.1 i))
    (hw_marg : ∀ i : ι, w (univ.erase i) =
      ∑ j ∈ univ.erase i, v j (alloc.1 j) +
        (clarkePivot (fun i (_ : Unit) (S : CombAlloc ι G) ↦ v i (S.1 i)) i (fun _ ↦ ()) -
          ∑ j ∈ univ.erase i, v j (alloc.1 j)))
    (hsub : ∀ C : Finset ι, ∑ i ∈ C, (w univ - w (univ.erase i)) ≤ w univ - w (univ \ C))
    (hir : ∀ i : ι, w (univ.erase i) ≤ w univ) :
    let p : ι → ℝ := fun i ↦
      clarkePivot (fun i (_ : Unit) (S : CombAlloc ι G) ↦ v i (S.1 i)) i (fun _ ↦ ()) -
        ∑ j ∈ univ.erase i, v j (alloc.1 j)
    let u : ι → ℝ := fun i ↦ v i (alloc.1 i) - p i
    let rev : ℝ := ∑ i, p i
    (∀ i, 0 ≤ u i) ∧
    (∀ i, 0 ≤ p i) ∧
    rev + ∑ i, u i = w univ ∧
    ∀ C : Finset ι, w C ≤ rev + ∑ i ∈ C, u i := by
  intro p u rev
  have hu_eq : ∀ i, u i = w univ - w (univ.erase i) := fun i ↦ by
    have hm := hw_marg i
    have hsplit : w univ = v i (alloc.1 i) + ∑ j ∈ univ.erase i, v j (alloc.1 j) := by
      rw [hw_all, ← Finset.add_sum_erase _ _ (mem_univ i)]
    dsimp only [u, p]
    linarith
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦
    clarke_noPositiveTransfers (fun i (_ : Unit) (S : CombAlloc ι G) ↦ v i (S.1 i))
      (fun _ ↦ alloc) i (fun _ ↦ ())
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by rw [hu_eq i]; linarith [hir i]
  have hbal : rev + ∑ i, u i = w univ := by
    rw [hw_all]; dsimp only [rev, u]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hu_nn, hp_nn, hbal, fun C ↦ ?_⟩
  have hcompl : (Finset.univ : Finset ι) \ ((Finset.univ : Finset ι) \ C) = C := by
    ext i; simp
  have h1 := hsub (univ \ C)
  rw [hcompl] at h1
  have hsum_u : ∑ i ∈ univ \ C, u i = ∑ i ∈ univ \ C, (w univ - w (univ.erase i)) :=
    Finset.sum_congr rfl fun i _ ↦ hu_eq i
  have htot_u : ∑ i ∈ C, u i + ∑ i ∈ univ \ C, u i = ∑ i, u i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_univ C)]
  linarith

end CombinatorialAuctions

/-! ### Correlated-value auctions: Crémer–McLean full surplus extraction -/

section CremerMcLean

/-- **Crémer–McLean Full Surplus Extraction Theorem (`10.25`, `[cremer1988]`).**
Let `ι` be a finite set of bidders with finite type spaces `Θ i` and correlated conditional belief
matrices `π i : Matrix (Θ i) (∀ j : {j // j ≠ i}, Θ j) ℝ`. Under the Crémer–McLean full-row-rank
condition (for every bidder `i`, the rows of `π i` are linearly independent, i.e., `vecMul · (π i)`
is injective), for ANY allocation rule `alloc : (∀ j, Θ j) → A` and valuations `val`, there exists
a side-bet payment rule `pay : ∀ i, (∀ j, Θ j) → ℝ` achieving:
1. **Exact interim IR and zero information rent** for every bidder type
   (`∀ i θi, expected_util i θi θi = 0`);
2. **Exact Bayesian incentive compatibility (BIC)** (`∀ i θi θi', expected_util i θi θi' ≤ 0`);
3. **100% full social surplus extraction** (`∀ i θi, expected_pay i θi = expected_val i θi`).
This differs from `[cremer1988]` by constructing the side-bet lotteries directly via finite-rank
surjectivity of the transpose linear map `Matrix.mulVecLin (π i)`. -/
@[main_result, cite cremer1988 "Theorem 1 (Full extraction of the surplus)" (relation := adapted)]
theorem cremer_mclean_full_surplus_extraction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ i, Fintype (Θ i)]
    {A : Type*}
    (val : ∀ i, Θ i → A → ℝ) (alloc : (∀ j, Θ j) → A)
    (π : ∀ i, Θ i → (∀ j : {j // j ≠ i}, Θ j) → ℝ)
    (hπ_rank : ∀ i, Function.Injective fun w : Θ i → ℝ ↦
      fun θm : ∀ j : {j // j ≠ i}, Θ j ↦ ∑ θi : Θ i, w θi * π i θi θm) :
    let merge : ∀ i, Θ i → (∀ j : {j // j ≠ i}, Θ j) → (∀ j, Θ j) :=
      fun i θi θm j ↦ if hj : j = i then hj ▸ θi else θm ⟨j, hj⟩
    ∃ pay : ι → (∀ j, Θ j) → ℝ,
      (∀ i θi,
        ∑ θm : ∀ j : {j // j ≠ i}, Θ j,
          π i θi θm * (val i θi (alloc (merge i θi θm)) - pay i (merge i θi θm)) = 0) ∧
      (∀ i θi θi',
        ∑ θm : ∀ j : {j // j ≠ i}, Θ j,
          π i θi θm * (val i θi (alloc (merge i θi' θm)) - pay i (merge i θi' θm)) ≤ 0) ∧
      (∀ i θi,
        ∑ θm : ∀ j : {j // j ≠ i}, Θ j, π i θi θm * pay i (merge i θi θm) =
          ∑ θm : ∀ j : {j // j ≠ i}, Θ j, π i θi θm * val i θi (alloc (merge i θi θm))) := by
  intro merge
  classical
  -- By finite-dimensional duality, injectivity of `w ↦ wᵀ π_i` implies surjectivity of
  -- `c ↦ π_i c` onto all vectors `target : Θ i → ℝ`!
  have hsurj : ∀ i (target : Θ i → ℝ),
      ∃ c : (∀ j : {j // j ≠ i}, Θ j) → ℝ,
        ∀ θi : Θ i, ∑ θm, π i θi θm * c θm = target θi := by
    intro i target
    let L : ((∀ j : {j // j ≠ i}, Θ j) → ℝ) →ₗ[ℝ] (Θ i → ℝ) :=
      Matrix.mulVecLin (fun θi θm ↦ π i θi θm)
    have hsurj_L : Function.Surjective L := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨φ, hφ_ne, hφ_ker⟩ :
          ∃ φ : (Θ i → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ y ∈ LinearMap.range L, φ y = 0 := by
        let q := (Θ i → ℝ) ⧸ LinearMap.range L
        have hnt : Nontrivial q := Submodule.Quotient.nontrivial_iff.mpr hne
        obtain ⟨v, hv⟩ := exists_ne (0 : q)
        let S : Submodule ℝ q := Submodule.span ℝ {v}
        obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
        let proj : q →ₗ[ℝ] S := Submodule.projectionOnto S T hST
        let e : ℝ ≃ₗ[ℝ] S := LinearEquiv.ofInjective (LinearMap.toSpanSingleton ℝ q v)
          (fun a b hab ↦ by
            have : (a - b) • v = 0 := by
              rw [sub_smul]; exact sub_eq_zero.mpr (by simpa using hab)
            exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv))
          |>.trans (LinearEquiv.ofEq _ _ (by
            ext x; simp [S, LinearMap.mem_range, Submodule.mem_span_singleton]))
        let ψ : q →ₗ[ℝ] ℝ := e.symm.toLinearMap.comp proj
        have hψv : ψ v ≠ 0 := by
          have hvS : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
          have hp : proj v = ⟨v, hvS⟩ := Submodule.projectionOnto_apply_left hST ⟨v, hvS⟩
          have he : e 1 = ⟨v, hvS⟩ := Subtype.ext (by
            change (LinearMap.toSpanSingleton ℝ q v) 1 = v
            simp)
          have h1 : ψ v = 1 := by
            dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [hp, ← he, e.symm_apply_apply]
          rw [h1]; exact one_ne_zero
        refine ⟨ψ.comp (LinearMap.range L).mkQ, fun h0 ↦ hψv ?_, fun y hy ↦ ?_⟩
        · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
          exact congrArg (fun f : (Θ i → ℝ) →ₗ[ℝ] ℝ ↦ f u) h0
        · rw [LinearMap.comp_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero]
      let w : Θ i → ℝ := fun θi ↦ φ (Pi.single θi 1)
      have hw_ne : w ≠ 0 := by
        intro hw0; apply hφ_ne; apply LinearMap.ext; intro u
        have hu : u = ∑ θi : Θ i, u θi • Pi.single θi (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hu, map_sum]
        refine Finset.sum_eq_zero fun θi _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        have hw0i : w θi = 0 := congrFun hw0 θi
        have hφ0 : φ (Pi.single θi 1) = 0 := hw0i
        rw [hφ0, mul_zero]
      have hw_zero : ∀ θm, ∑ θi : Θ i, w θi * π i θi θm = 0 := fun θm ↦ by
        have hmem : L (Pi.single θm 1) ∈ LinearMap.range L := ⟨Pi.single θm 1, rfl⟩
        have h0 := hφ_ker _ hmem
        have hL_eq : L (Pi.single θm 1) = ∑ θi : Θ i, π i θi θm • Pi.single θi (1 : ℝ) := by
          ext θi
          change ∑ θm', π i θi θm' * (Pi.single (M := fun _ ↦ ℝ) θm (1 : ℝ) θm') = _
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hL_eq, map_sum] at h0
        have : ∑ θi : Θ i, w θi * π i θi θm =
            ∑ θi : Θ i, φ (π i θi θm • Pi.single θi (1 : ℝ)) :=
          Finset.sum_congr rfl fun θi _ ↦ by rw [map_smul, smul_eq_mul]; dsimp [w]; ring
        linarith
      exact hw_ne (hπ_rank i (by funext θm; simpa using hw_zero θm))
    obtain ⟨c, hc⟩ := hsurj_L target
    refine ⟨c, fun θi ↦ ?_⟩
    have h := congrFun hc θi
    exact h
  -- For each bidder `i` and misreport `θi'`, bound the maximum valuation gain `val(θi) - val(θi')`.
  let gain : ∀ i, Θ i → Θ i → ℝ := fun i θi θi' ↦
    ∑ θm, π i θi θm * (val i θi (alloc (merge i θi' θm)) - val i θi' (alloc (merge i θi' θm)))
  let K : ∀ i, Θ i → ℝ := fun i θi' ↦
    Finset.univ.sup' (⟨θi', mem_univ θi'⟩ : (Finset.univ : Finset (Θ i)).Nonempty)
      (fun θi ↦ max (gain i θi θi') 0)
  have hK_ge : ∀ i θi θi', gain i θi θi' ≤ K i θi' := fun i θi θi' ↦
    (le_max_left _ _).trans (Finset.le_sup' (fun t ↦ max (gain i t θi') 0) (mem_univ θi))
  choose sideBet hside using fun i θi' ↦
    hsurj i (fun θi ↦ if θi = θi' then 0 else K i θi')
  let pay : ι → (∀ j, Θ j) → ℝ := fun i θ ↦
    val i (θ i) (alloc θ) + sideBet i (θ i) (fun j ↦ θ j.1)
  refine ⟨pay, ?_, ?_, ?_⟩
  · intro i θi
    have hmerge_i : ∀ θm, (merge i θi θm) i = θi := fun θm ↦ by simp [merge]
    have hmerge_m : ∀ θm, (fun j : {j // j ≠ i} ↦ merge i θi θm j.1) = θm := fun θm ↦ by
      funext j; simp [merge, j.2]
    have hsimp : ∀ θm, π i θi θm * (val i θi (alloc (merge i θi θm)) - pay i (merge i θi θm)) =
        -(π i θi θm * sideBet i θi θm) := fun θm ↦ by
      simp only [pay, hmerge_i, hmerge_m]; ring
    simp_rw [hsimp, Finset.sum_neg_distrib, hside i θi θi, ite_true, neg_zero]
  · intro i θi θi'
    have hmerge_i : ∀ θm, (merge i θi' θm) i = θi' := fun θm ↦ by simp [merge]
    have hmerge_m : ∀ θm, (fun j : {j // j ≠ i} ↦ merge i θi' θm j.1) = θm := fun θm ↦ by
      funext j; simp [merge, j.2]
    have hsplit : ∑ θm, π i θi θm * (val i θi (alloc (merge i θi' θm)) - pay i (merge i θi' θm)) =
        gain i θi θi' - ∑ θm, π i θi θm * sideBet i θi' θm := by
      dsimp only [gain]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun θm _ ↦ ?_
      simp only [pay, hmerge_i, hmerge_m]; ring
    rw [hsplit, hside i θi' θi]
    by_cases heq : θi = θi'
    · subst heq; simp [gain]
    · simp only [heq, ite_false]; linarith [hK_ge i θi θi']
  · intro i θi
    have hmerge_i : ∀ θm, (merge i θi θm) i = θi := fun θm ↦ by simp [merge]
    have hmerge_m : ∀ θm, (fun j : {j // j ≠ i} ↦ merge i θi θm j.1) = θm := fun θm ↦ by
      funext j; simp [merge, j.2]
    have hsplit : ∑ θm, π i θi θm * pay i (merge i θi θm) =
        ∑ θm, π i θi θm * val i θi (alloc (merge i θi θm)) +
          ∑ θm, π i θi θm * sideBet i θi θm := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θm _ ↦ ?_
      simp only [pay, hmerge_i, hmerge_m]; ring
    rw [hsplit, hside i θi θi]; simp

end CremerMcLean

end OptimizationDynamics.Game
