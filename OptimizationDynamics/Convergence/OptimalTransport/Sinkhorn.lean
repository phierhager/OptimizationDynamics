/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.Sinkhorn
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Geometric convergence of actual finite Sinkhorn plans

A shared positive column weight of the constructed scaling contracts the spread of
actual factor ratios. Their lower bound stays positive. Derived entrywise estimates
control both alternating plan sequences and identify their common limit with the
existing original entropic optimum. No contraction, optimal plan or scaling witness
is an input to the original Gibbs-kernel theorems.
-/

@[expose] public section

noncomputable section

open Finset Set Filter Topology
open OptimizationDynamics

namespace OptimizationDynamics.Transport.Scaling

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

private theorem weighted_common_bounds {ι : Type*} [Fintype ι]
    {w r : ι → ℝ} (hw : w ∈ simplex ι) (j₀ : ι) {δ m M : ℝ}
    (hδ : δ ≤ w j₀) (hr : ∀ j, m ≤ r j ∧ r j ≤ M) :
    δ * r j₀ + (1 - δ) * m ≤ ∑ j, w j * r j ∧
      (∑ j, w j * r j) ≤ δ * r j₀ + (1 - δ) * M := by
  have hlo := single_le_sum (fun j _ ↦ mul_nonneg (hw.1 j) (sub_nonneg.mpr (hr j).1))
    (mem_univ j₀)
  have hhi := single_le_sum (fun j _ ↦ mul_nonneg (hw.1 j) (sub_nonneg.mpr (hr j).2))
    (mem_univ j₀)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul] at hlo
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul] at hhi
  constructor
  · nlinarith only [hlo, mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr (hr j₀).1)]
  · nlinarith only [hhi, mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr (hr j₀).2)]

private theorem weighted_reciprocal_bounds {ι : Type*} [Fintype ι]
    {w s : ι → ℝ} (hw : w ∈ simplex ι) {L H : ℝ} (hL : 0 < L)
    (hs : ∀ i, L ≤ s i ∧ s i ≤ H) :
    L ≤ (∑ i, w i / s i)⁻¹ ∧ (∑ i, w i / s i)⁻¹ ≤ H := by
  have := nonempty_of_mem_simplex hw
  have hH : 0 < H := hL.trans_le ((hs (Classical.arbitrary ι)).1.trans (hs _).2)
  have hu : (∑ i, w i / s i) ≤ 1 / L := by
    calc
      _ ≤ ∑ i, w i / L := sum_le_sum fun i _ ↦
        div_le_div_of_nonneg_left (hw.1 i) hL (hs i).1
      _ = _ := by rw [← sum_div, hw.2]
  have hl : 1 / H ≤ ∑ i, w i / s i := by
    calc
      _ = ∑ i, w i / H := by rw [← sum_div, hw.2]
      _ ≤ _ := sum_le_sum fun i _ ↦
        div_le_div_of_nonneg_left (hw.1 i) (hL.trans_le (hs i).1) (hs i).2
  have hp : 0 < ∑ i, w i / s i := (one_div_pos.mpr hH).trans_le hl
  exact ⟨by simpa only [one_div_one_div, one_div, inv_inv] using one_div_le_one_div_of_le hp hu,
    by simpa only [one_div_one_div, one_div, inv_inv] using
      one_div_le_one_div_of_le (one_div_pos.mpr hH) hl⟩

private theorem step_ratio_bounds (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b) (j₀ : β) {δ m M : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i, δ ≤ rowWeight K b i j₀)
    (hm : 0 < m) (r : β → ℝ) (hr : ∀ j, m ≤ r j ∧ r j ≤ M) (j : β) :
    δ * r j₀ + (1 - δ) * m ≤ step K p q (fun k ↦ b k * r k) j / b j ∧
      step K p q (fun k ↦ b k * r k) j / b j ≤ δ * r j₀ + (1 - δ) * M := by
  have hL : 0 < δ * r j₀ + (1 - δ) * m := by
    nlinarith only [hm, mul_nonneg hδ (sub_nonneg.mpr (hr j₀).1)]
  have hs (i : α) := weighted_common_bounds
    (positiveSimplex_subset_simplex (rowWeight_mem K hK hb i)) j₀ (hw i) hr
  have hh := weighted_reciprocal_bounds
    (positiveSimplex_subset_simplex (colWeight_mem K hK p hp hb j)) hL hs
  have he : step K p q (fun k ↦ b k * r k) j / b j =
      (∑ i, colWeight K p b j i / (∑ k, rowWeight K b i k * r k))⁻¹ := by
    rw [step_relative K hK p hp q hb hfix r (fun k ↦ hm.trans_le (hr k).1) j]
    field_simp [(hb j).ne']
  simpa only [he] using hh

omit [Fintype α] in
private theorem exists_common_weight [Finite α] (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    {b : β → ℝ} (hb : ∀ j, 0 < b j) (j₀ : β) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ i, δ ≤ rowWeight K b i j₀ := by
  classical
  let := Fintype.ofFinite α
  let w := univ.inf' univ_nonempty (fun i ↦ rowWeight K b i j₀)
  have hw : 0 < w := (lt_inf'_iff _).mpr fun i _ ↦ (rowWeight_mem K hK hb i).1 j₀
  have hle (i : α) : w ≤ rowWeight K b i j₀ := inf'_le _ (mem_univ i)
  have hu : w ≤ 1 := (hle (Classical.arbitrary α)).trans
    (le_one_of_mem_simplex (positiveSimplex_subset_simplex
      (rowWeight_mem K hK hb (Classical.arbitrary α))) j₀)
  exact ⟨w / 2, by positivity, by linarith, fun i ↦ by linarith [hle i]⟩

private def lower {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) : ℝ :=
  univ.inf' univ_nonempty r

private def upper {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty r

private theorem lower_le {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (j : ι) :
    lower r ≤ r j := inf'_le _ (mem_univ j)

private theorem le_upper {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (j : ι) :
    r j ≤ upper r := le_sup' _ (mem_univ j)

private theorem lower_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ j, 0 < r j) : 0 < lower r :=
  (lt_inf'_iff _).mpr fun j _ ↦ hr j

private theorem range_step (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b) (j₀ : β) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i, δ ≤ rowWeight K b i j₀)
    {a : β → ℝ} (ha : ∀ j, 0 < a j) :
    lower (fun j ↦ a j / b j) ≤ lower (fun j ↦ step K p q a j / b j) ∧
    upper (fun j ↦ step K p q a j / b j) ≤ upper (fun j ↦ a j / b j) ∧
    upper (fun j ↦ step K p q a j / b j) - lower (fun j ↦ step K p q a j / b j) ≤
      (1 - δ) * (upper (fun j ↦ a j / b j) - lower (fun j ↦ a j / b j)) := by
  let r := fun j ↦ a j / b j
  let m := lower r
  let M := upper r
  have hr (j : β) : 0 < r j := div_pos (ha j) (hb j)
  have hm : 0 < m := lower_pos hr
  have he : (fun j ↦ b j * r j) = a := by
    funext j
    dsimp only [r]
    field_simp [(hb j).ne']
  have hs (j : β) := step_ratio_bounds K hK p hp q hb hfix j₀ hδ hw hm r
    (fun j ↦ ⟨lower_le r j, le_upper r j⟩) j
  rw [he] at hs
  have hl : δ * r j₀ + (1 - δ) * m ≤ lower (fun j ↦ step K p q a j / b j) :=
    (le_inf'_iff _ _).mpr fun j _ ↦ (hs j).1
  have hu : upper (fun j ↦ step K p q a j / b j) ≤ δ * r j₀ + (1 - δ) * M :=
    (sup'_le_iff _ _).mpr fun j _ ↦ (hs j).2
  have hml : m ≤ δ * r j₀ + (1 - δ) * m := by
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr (lower_le r j₀))]
  have hMu : δ * r j₀ + (1 - δ) * M ≤ M := by
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr (le_upper r j₀))]
  exact ⟨hml.trans hl, hu.trans hMu, by nlinarith only [hl, hu]⟩

private theorem iterate_range_geometric (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b) (j₀ : β) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : ∀ i, δ ≤ rowWeight K b i j₀)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) (n : ℕ) :
    lower (fun j ↦ b₀ j / b j) ≤ lower (fun j ↦ iterate K p q b₀ n j / b j) ∧
    upper (fun j ↦ iterate K p q b₀ n j / b j) - lower (fun j ↦ iterate K p q b₀ n j / b j) ≤
      (1 - δ) ^ n * (upper (fun j ↦ b₀ j / b j) - lower (fun j ↦ b₀ j / b j)) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    have hs := range_step K hK p hp q hb hfix j₀ hδ hw (iterate_pos K hK p hp q hq hb₀ n)
    have he : iterate K p q b₀ (n + 1) = step K p q (iterate K p q b₀ n) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    refine ⟨ih.1.trans hs.1, hs.2.2.trans ?_⟩
    calc
      _ ≤ (1 - δ) * ((1 - δ) ^ n *
          (upper (fun j ↦ b₀ j / b j) - lower (fun j ↦ b₀ j / b j))) :=
        mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hδ1)
      _ = _ := by rw [pow_succ]; ring

omit [Fintype α] [Nonempty α] in
private theorem mixedPlan_relative (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) {b : β → ℝ} (hb : ∀ j, 0 < b j) (r t : β → ℝ) (i : α) (j : β) :
    mixedPlan K p (fun k ↦ b k * r k) (fun k ↦ b k * t k) i j =
      plan K p b i j * (t j / (∑ k, rowWeight K b i k * r k)) := by
  dsimp only [mixedPlan]
  rw [rowScale_relative K hK p hb r i]
  dsimp only [plan]
  ring

omit [Fintype α] [Nonempty α] in
private theorem mixedPlan_error (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) {b : β → ℝ} (hb : ∀ j, 0 < b j)
    (r t : β → ℝ) {m M : ℝ} (hm : 0 < m)
    (hr : ∀ j, m ≤ r j ∧ r j ≤ M) (ht : ∀ j, m ≤ t j ∧ t j ≤ M) (i : α) (j : β) :
    |mixedPlan K p (fun k ↦ b k * r k) (fun k ↦ b k * t k) i j - plan K p b i j| ≤
      plan K p b i j * (M - m) / m := by
  let s := ∑ k, rowWeight K b i k * r k
  have hw := rowWeight_mem K hK hb i
  have hs : m ≤ s ∧ s ≤ M := by
    have h := weighted_common_bounds (positiveSimplex_subset_simplex hw) j (hw.1 j).le hr
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using h
  have hsp : 0 < s := hm.trans_le hs.1
  have hdiff : |t j - s| ≤ M - m := abs_le.mpr ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
  have hM : 0 ≤ M - m := sub_nonneg.mpr ((hr j).1.trans (hr j).2)
  have hratio : |t j / s - 1| ≤ (M - m) / m := by
    have he : t j / s - 1 = (t j - s) / s := by field_simp
    rw [he, abs_div, abs_of_pos hsp]
    exact (div_le_div_of_nonneg_right hdiff hsp.le).trans
      (div_le_div_of_nonneg_left hM hm hs.1)
  have hplan : 0 < plan K p b i j :=
    mul_pos (mul_pos (rowScale_pos K hK p hp (fun j ↦ (hb j).le)
      (sum_pos (fun j _ ↦ hb j) univ_nonempty) i) (hK i j)) (hb j)
  rw [mixedPlan_relative K hK p hb r t i j]
  change |plan K p b i j * (t j / s) - plan K p b i j| ≤ _
  calc
    _ = plan K p b i j * |t j / s - 1| := by
      rw [← mul_sub_one, abs_mul, abs_of_pos hplan]
    _ ≤ plan K p b i j * ((M - m) / m) := mul_le_mul_of_nonneg_left hratio hplan.le
    _ = _ := by ring

private theorem mixedPlan_iterate_error (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b) (j₀ : β) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : ∀ i, δ ≤ rowWeight K b i j₀)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) (n : ℕ) (v : β → ℝ)
    (hv : ∀ j, lower (fun k ↦ iterate K p q b₀ n k / b k) ≤ v j / b j ∧
      v j / b j ≤ upper (fun k ↦ iterate K p q b₀ n k / b k)) (i : α) (j : β) :
    |mixedPlan K p (iterate K p q b₀ n) v i j - plan K p b i j| ≤
      (plan K p b i j / lower (fun k ↦ b₀ k / b k) *
        (upper (fun k ↦ b₀ k / b k) - lower (fun k ↦ b₀ k / b k))) * (1 - δ) ^ n := by
  let r := fun k ↦ iterate K p q b₀ n k / b k
  let t := fun k ↦ v k / b k
  have hr (k : β) : 0 < r k := div_pos (iterate_pos K hK p hp q hq hb₀ n k) (hb k)
  have hm := lower_pos hr
  have hm₀ : 0 < lower (fun k ↦ b₀ k / b k) := lower_pos fun k ↦ div_pos (hb₀ k) (hb k)
  have he (x : β → ℝ) : (fun k ↦ b k * (x k / b k)) = x := by
    funext k
    field_simp [(hb k).ne']
  have herr := mixedPlan_error K hK p hp hb r t hm
    (fun k ↦ ⟨lower_le r k, le_upper r k⟩) hv i j
  change |mixedPlan K p (fun k ↦ b k * (iterate K p q b₀ n k / b k))
    (fun k ↦ b k * (v k / b k)) i j - plan K p b i j| ≤ _ at herr
  rw [he, he] at herr
  have hg := iterate_range_geometric K hK p hp q hq hb hfix j₀ hδ hδ1 hw hb₀ n
  have hD : 0 ≤ upper r - lower r := sub_nonneg.mpr ((lower_le r j).trans (le_upper r j))
  have hπ : 0 ≤ plan K p b i j :=
    (mul_pos (mul_pos (rowScale_pos K hK p hp (fun k ↦ (hb k).le)
      (sum_pos (fun k _ ↦ hb k) univ_nonempty) i) (hK i j)) (hb j)).le
  refine herr.trans ?_
  calc
    plan K p b i j * (upper r - lower r) / lower r ≤
        plan K p b i j * (upper r - lower r) / lower (fun k ↦ b₀ k / b k) :=
      div_le_div_of_nonneg_left (mul_nonneg hπ hD) hm₀ hg.1
    _ ≤ plan K p b i j * ((1 - δ) ^ n *
        (upper (fun k ↦ b₀ k / b k) - lower (fun k ↦ b₀ k / b k))) /
          lower (fun k ↦ b₀ k / b k) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 hπ) hm₀.le
    _ = _ := by ring

/-- The smallest original component ratio to the given positive comparison factors. -/
def relativeFloor (b a : β → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun j ↦ a j / b j)

/-- The difference between the largest and smallest original component ratios. -/
def relativeSpread (b a : β → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j ↦ a j / b j) - relativeFloor b a

/-- A proved common positive weight controls both actual alternating plan errors through the
original initial ratio spread and floor. -/
@[folklore,
  convergence (problem := entropicTransport) (algorithm := sinkhorn) (mode := lastIterate)
    (rate := "common-weight entrywise bound, geometric for positive weight")]
theorem actual_row_column_error (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b) (j₀ : β) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : ∀ i, δ ≤ rowWeight K b i j₀)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) (n : ℕ) (i : α) (j : β) :
    |plan K p (iterate K p q b₀ n) i j - plan K p b i j| ≤
      (plan K p b i j / relativeFloor b b₀ *
        relativeSpread b b₀) * (1 - δ) ^ n ∧
    |mixedPlan K p (iterate K p q b₀ n) (iterate K p q b₀ (n + 1)) i j - plan K p b i j| ≤
      (plan K p b i j / relativeFloor b b₀ *
        relativeSpread b b₀) * (1 - δ) ^ n := by
  constructor
  · exact mixedPlan_iterate_error K hK p hp q hq hb hfix j₀ hδ hδ1 hw hb₀ n
      (iterate K p q b₀ n) (fun k ↦ ⟨lower_le (fun k ↦ iterate K p q b₀ n k / b k) k,
        le_upper (fun k ↦ iterate K p q b₀ n k / b k) k⟩) i j
  · have hs := range_step K hK p hp q hb hfix j₀ hδ hw (iterate_pos K hK p hp q hq hb₀ n)
    apply mixedPlan_iterate_error K hK p hp q hq hb hfix j₀ hδ hδ1 hw hb₀ n
      (iterate K p q b₀ (n + 1)) _ i j
    intro k
    have he : iterate K p q b₀ (n + 1) = step K p q (iterate K p q b₀ n) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    exact ⟨hs.1.trans (lower_le _ k), (le_upper _ k).trans hs.2.1⟩

private theorem actual_row_column_tendsto (K : α → β → ℝ) (hK : ∀ i j, 0 < K i j)
    (p : α → ℝ) (hp : ∀ i, 0 < p i) (q : β → ℝ) (hq : ∀ j, 0 < q j) {b : β → ℝ}
    (hb : ∀ j, 0 < b j) (hfix : step K p q b = b)
    {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) :
    Tendsto (fun n ↦ plan K p (iterate K p q b₀ n)) atTop (𝓝 (plan K p b)) ∧
    Tendsto (fun n ↦ mixedPlan K p (iterate K p q b₀ n) (iterate K p q b₀ (n + 1)))
      atTop (𝓝 (plan K p b)) := by
  let j₀ := Classical.arbitrary β
  obtain ⟨δ, hδ, hδ1, hw⟩ := exists_common_weight K hK hb j₀
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1.le)
    (show 1 - δ < 1 by linarith)
  have hbound := actual_row_column_error K hK p hp q hq hb hfix j₀ hδ.le hδ1.le hw hb₀
  let C := fun i j ↦ plan K p b i j / lower (fun k ↦ b₀ k / b k) *
    (upper (fun k ↦ b₀ k / b k) - lower (fun k ↦ b₀ k / b k))
  have hz (i : α) (j : β) : Tendsto (fun n ↦ C i j * (1 - δ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hlim.const_mul (C i j))
  constructor
  · apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hbound n i j).1) (hz i j)
  · apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hbound n i j).2) (hz i j)

/-- For original positive equal-mass marginals, positive regularization and every positive start,
both actual alternating Sinkhorn plan sequences converge to the existing original entropic
optimum. No scaling, optimum or contraction is assumed. -/
@[main_result, folklore,
  convergence (problem := entropicTransport) (algorithm := sinkhorn) (mode := lastIterate)
    (rate := "both alternating plans converge to the original entropic optimum")]
theorem gibbs_sinkhorn_convergence (p : α → ℝ) (hp : ∀ i, 0 < p i)
    (q : β → ℝ) (hq : ∀ j, 0 < q j) (hm : (∑ i, p i) = ∑ j, q j)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) {b₀ : β → ℝ} (hb₀ : ∀ j, 0 < b₀ j) :
    let hfeas := Transport.exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hq j).le, hm⟩
    Tendsto (fun n ↦ plan (gibbsKernel c ε) p (iterate (gibbsKernel c ε) p q b₀ n))
      atTop (𝓝 (Transport.entropicCoupling hfeas c hε)) ∧
    Tendsto (fun n ↦ mixedPlan (gibbsKernel c ε) p (iterate (gibbsKernel c ε) p q b₀ n)
      (iterate (gibbsKernel c ε) p q b₀ (n + 1))) atTop
      (𝓝 (Transport.entropicCoupling hfeas c hε)) := by
  dsimp only
  obtain ⟨b, hb, hfix, hπ⟩ := exists_scaling (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp q hq hm
  have hmin := gibbs_scaling_isMinOn p hp q c hε hb.1 hπ
  have he : Transport.entropicCoupling
      (Transport.exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hq j).le, hm⟩) c hε =
      plan (gibbsKernel c ε) p b :=
    (Transport.strictConvexOn_entropicTransportCost p q c hε).eq_of_isMinOn
      (Transport.entropicCoupling_isMinOn _ c hε) hmin
      (Transport.entropicCoupling_isCoupling _ c hε) hπ
  rw [he]
  exact actual_row_column_tendsto (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp q hq hb.1 hfix hb₀

/-- Original Gibbs data construct positive exact factors and one geometric rate valid for every
positive start, with derived entrywise bounds on both actual alternating plan sequences relative
to the existing entropic optimum. -/
@[main_result, folklore,
  convergence (problem := entropicTransport) (algorithm := sinkhorn) (mode := lastIterate)
    (rate := "geometric entrywise error for both actual alternating plans")]
theorem gibbs_sinkhorn_geometric (p : α → ℝ) (hp : ∀ i, 0 < p i)
    (q : β → ℝ) (hq : ∀ j, 0 < q j) (hm : (∑ i, p i) = ∑ j, q j)
    (c : α → β → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let hfeas := Transport.exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hq j).le, hm⟩
    let π := Transport.entropicCoupling hfeas c hε
    ∃ b ∈ positiveSimplex β, ∃ θ ∈ Ico (0 : ℝ) 1,
      step (gibbsKernel c ε) p q b = b ∧ π = plan (gibbsKernel c ε) p b ∧
      ∀ (b₀ : β → ℝ), (∀ j, 0 < b₀ j) → ∀ n i j,
      |plan (gibbsKernel c ε) p (iterate (gibbsKernel c ε) p q b₀ n) i j - π i j| ≤
        (π i j / relativeFloor b b₀ * relativeSpread b b₀) * θ ^ n ∧
      |mixedPlan (gibbsKernel c ε) p (iterate (gibbsKernel c ε) p q b₀ n)
        (iterate (gibbsKernel c ε) p q b₀ (n + 1)) i j - π i j| ≤
          (π i j / relativeFloor b b₀ * relativeSpread b b₀) * θ ^ n := by
  dsimp only
  obtain ⟨b, hb, hfix, hπ⟩ := exists_scaling (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp q hq hm
  let j₀ := Classical.arbitrary β
  obtain ⟨δ, hδ, hδ1, hw⟩ := exists_common_weight (gibbsKernel c ε) (gibbsKernel_pos c ε) hb.1 j₀
  have he : Transport.entropicCoupling
      (Transport.exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hq j).le, hm⟩) c hε =
      plan (gibbsKernel c ε) p b :=
    (Transport.strictConvexOn_entropicTransportCost p q c hε).eq_of_isMinOn
      (Transport.entropicCoupling_isMinOn _ c hε)
      (gibbs_scaling_isMinOn p hp q c hε hb.1 hπ)
      (Transport.entropicCoupling_isCoupling _ c hε) hπ
  refine ⟨b, hb, 1 - δ, ⟨sub_nonneg.mpr hδ1.le, by linarith⟩, hfix, he, ?_⟩
  intro b₀ hb₀ n i j
  rw [he]
  exact actual_row_column_error (gibbsKernel c ε) (gibbsKernel_pos c ε) p hp q hq hb.1 hfix
    j₀ hδ.le hδ1.le hw hb₀ n i j

end OptimizationDynamics.Transport.Scaling
