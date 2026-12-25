/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

/-!
# Implicit interval sampling and adaptive sigmoid CDF precision

This module formalizes the mathematical core of variable-depth prefix sampling
for an implicit `2^B`-atom scalar-FPL law (roadmap items L-07, L-08, L-11):

1. **Prefix purity and equal-law sampling (L-07).** For midpoints
   `v_j = (j + 1/2) / 2^B` and any CDF perturbation `c_j` with
   `|c_j - v_j| ≤ 1 / (256 * 2^B)`, every completion of a dyadic prefix
   `[j / 2^m, (j + 1) / 2^m]` lies strictly inside that interval. Therefore
   an accepted prefix whose width-`h/64` boundary enclosures certify a single
   action region forces every completion to choose that exact action, and any
   sound prefix-stopping rule preserves the eager action distribution exactly.
2. **Adaptive sigmoid CDF rounding precision (L-08).** Rounding a crossing `r`
   to precision `p = m + 6` and widening the exponential enclosure by `|r - r̃|/4`
   preserves containment via the `1/4` Lipschitz bound for `Real.sigmoid`, adds
   at most `2^{-m} / 256` width, and leaves strictly positive room inside the
   `2^{-m} / 64` budget. A concrete witness shows precision `m + 5` leaves zero
   series-remainder budget at `m = 1`.
3. **Expected stopping-depth bounds (L-07, L-11).** With `s - 1` probability
   boundaries, each boundary affects at most three depth-`m` cells, yielding
   `Pr(N > m) ≤ min(1, 3(s-1) 2^{-m})` and
   `E N ≤ min(B, ⌈log₂(3(s-1))⌉ + 2)`. When the boundaries are covered by `r`
   intervals of total length `D`, `Pr(N > m) ≤ min(1, D + 3r 2^{-m})`. For a
   single covering interval `[a, b]` of crossings, `D ≤ min(1, (b - a)/4)` and
   `E N ≤ min(B, B*D + 4, ⌈log₂(3(s-1))⌉ + 2)`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.IntervalSampling

/-- Midpoint probability coordinate `v_j = (j + 1/2) / 2^B`. -/
noncomputable def midpointProb (B : ℕ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ B

/-- Uniform dyadic cell width `2^{-m}`. -/
noncomputable def cellWidth (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ m

theorem cellWidth_pos (m : ℕ) : 0 < cellWidth m := by
  unfold cellWidth; positivity

theorem cellWidth_eq_inv_pow (m : ℕ) : cellWidth m = 1 / (2 : ℝ) ^ m := by
  simp [cellWidth, inv_pow]

/-- Left endpoint `j / 2^m` of the `j`-th depth-`m` dyadic cell. -/
noncomputable def cellLeft (m j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ m

/-- Right endpoint `(j + 1) / 2^m` of the `j`-th depth-`m` dyadic cell. -/
noncomputable def cellRight (m j : ℕ) : ℝ := ((j : ℝ) + 1) / (2 : ℝ) ^ m

/-- Midpoint `(j + 1/2) / 2^m` of the `j`-th depth-`m` dyadic cell. -/
noncomputable def cellMid (m j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m

theorem cellRight_sub_cellLeft (m j : ℕ) : cellRight m j - cellLeft m j = cellWidth m := by
  rw [cellRight, cellLeft, cellWidth_eq_inv_pow]
  ring

/-- A depth-`B` completion `k` of prefix `(m, j)` satisfies `j * 2^{B-m} ≤ k < (j+1) * 2^{B-m}`. -/
abbrev IsCompletion (B m j k : ℕ) : Prop :=
  j * 2 ^ (B - m) ≤ k ∧ k < (j + 1) * 2 ^ (B - m)

/-- Every completion midpoint lies at distance at least `1 / (2 * 2^B)` from both endpoints. -/
theorem completion_midpoint_margin {B m j k : ℕ} (hm : m ≤ B) (hk : IsCompletion B m j k) :
    cellLeft m j + 1 / (2 * (2 : ℝ) ^ B) ≤ midpointProb B k ∧
    midpointProb B k ≤ cellRight m j - 1 / (2 * (2 : ℝ) ^ B) := by
  have hpow : (2 : ℝ) ^ B = (2 : ℝ) ^ m * (2 : ℝ) ^ (B - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  have hBM : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hmpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hklo : (j : ℝ) * (2 : ℝ) ^ (B - m) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hkhi : (k : ℝ) + 1 ≤ ((j : ℝ) + 1) * (2 : ℝ) ^ (B - m) := by
    exact_mod_cast Nat.succ_le_of_lt hk.2
  have hjl : cellLeft m j = (j : ℝ) * (2 : ℝ) ^ (B - m) / (2 : ℝ) ^ B := by
    rw [cellLeft, hpow]
    field_simp
  have hjr : cellRight m j = ((j : ℝ) + 1) * (2 : ℝ) ^ (B - m) / (2 : ℝ) ^ B := by
    rw [cellRight, hpow]
    field_simp
  unfold midpointProb
  constructor
  · rw [hjl]
    have : 1 / (2 * (2 : ℝ) ^ B) = (1 / 2 : ℝ) / (2 : ℝ) ^ B := by ring
    rw [this, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hBM.le
  · rw [hjr]
    have : 1 / (2 * (2 : ℝ) ^ B) = (1 / 2 : ℝ) / (2 : ℝ) ^ B := by ring
    rw [this, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hBM.le

/-- Any midpoint-local quantile CDF with error `≤ 1 / (256 * 2^B)` stays strictly inside every
prefix interval covering its completion index. -/
theorem completion_cdf_strict_mem_cell {B m j k : ℕ} (hm : m ≤ B) (hk : IsCompletion B m j k)
    {c : ℝ} (hc : |c - midpointProb B k| ≤ 1 / (256 * (2 : ℝ) ^ B)) :
    cellLeft m j < c ∧ c < cellRight m j := by
  have hM : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hmargin := completion_midpoint_margin hm hk
  have habs := abs_le.mp hc
  have hstrict : 1 / (256 * (2 : ℝ) ^ B) < 1 / (2 * (2 : ℝ) ^ B) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    linarith
  constructor <;> linarith

/-- **Prefix purity theorem (L-07).** If the cell `[j/2^m, (j+1)/2^m]` is certified inside
a region `(l, u]` using upper enclosure `lHi ≥ l` and lower enclosure `uLo ≤ u`, then every
completion `k` of `(m, j)` has its perturbed CDF strictly inside `(l, u]`. -/
theorem prefix_purity {B m j k : ℕ} (hm : m ≤ B) (hk : IsCompletion B m j k)
    {c l u lHi uLo : ℝ}
    (hc : |c - midpointProb B k| ≤ 1 / (256 * (2 : ℝ) ^ B))
    (hl : l ≤ lHi) (hu : uLo ≤ u)
    (hacceptL : lHi ≤ cellLeft m j) (hacceptU : cellRight m j ≤ uLo) :
    l < c ∧ c ≤ u := by
  have ⟨h1, h2⟩ := completion_cdf_strict_mem_cell hm hk hc
  exact ⟨lt_of_le_of_lt (hl.trans hacceptL) h1, le_of_lt (lt_of_lt_of_le h2 (hacceptU.trans hu))⟩

/-- A prefix stopping rule assigns to each atom `k : Fin (2^B)` its stopping depth `≤ B` and
returned action. It is *pure* if every atom stopping at depth `m` lies in the same action class
as every other completion of its depth-`m` prefix. -/
structure PrefixRule (B : ℕ) (α : Type*) where
  /-- Eager action evaluated on atom `k`. -/
  eager : Fin (2 ^ B) → α
  /-- Stopping depth in `{0, ..., B}` when reading atom `k` MSB-first. -/
  depth : Fin (2 ^ B) → ℕ
  /-- Depth never exceeds the cap `B`. -/
  depth_le : ∀ k, depth k ≤ B
  /-- Depth depends only on the consumed prefix: completions of the same stopped prefix stop
  at the same depth. -/
  depth_prefix : ∀ k₁ k₂,
    k₁.val / 2 ^ (B - depth k₁) = k₂.val / 2 ^ (B - depth k₁) → depth k₂ = depth k₁
  /-- Action returned by the lazy rule on atom `k`. -/
  lazy : Fin (2 ^ B) → α
  /-- Purity: on every stopped prefix, all completions share the same eager action, matching
  the returned action. -/
  pure : ∀ k₁ k₂,
    k₁.val / 2 ^ (B - depth k₁) = k₂.val / 2 ^ (B - depth k₁) → lazy k₁ = eager k₂

/-- **Equal-law theorem (L-07).** A pure prefix rule outputs the exact same action distribution
as eager evaluation over `Fin (2^B)`. -/
theorem prefixRule_lazy_eq_eager {B : ℕ} {α : Type*} (R : PrefixRule B α) (k : Fin (2 ^ B)) :
    R.lazy k = R.eager k :=
  R.pure k k rfl

/-- **Action-probability equality (L-07).** For every target action `a`, the exact uniform
probability (and count) of outputting `a` agrees between the lazy prefix rule and eager
evaluation. -/
theorem prefixRule_action_prob_eq {B : ℕ} {α : Type*} [DecidableEq α]
    (R : PrefixRule B α) (a : α) :
    ((univ.filter fun k : Fin (2 ^ B) ↦ R.lazy k = a).card : ℝ) / (2 : ℝ) ^ B =
    ((univ.filter fun k : Fin (2 ^ B) ↦ R.eager k = a).card : ℝ) / (2 : ℝ) ^ B := by
  have heq : (univ.filter fun k : Fin (2 ^ B) ↦ R.lazy k = a) =
      (univ.filter fun k : Fin (2 ^ B) ↦ R.eager k = a) := by
    ext k
    simp [prefixRule_lazy_eq_eager R k]
  rw [heq]

/-- For a prefix stopped at depth `m ≤ B`, the number of completions in `Fin (2^B)` is `2^{B-m}`,
so its uniform probability mass is exactly `2^{-m}`. -/
theorem completion_card_and_mass {B m j : ℕ} (hm : m ≤ B) (hj : j < 2 ^ m) :
    (univ.filter fun k : Fin (2 ^ B) ↦ IsCompletion B m j k.val).card = 2 ^ (B - m) ∧
    ((univ.filter fun k : Fin (2 ^ B) ↦ IsCompletion B m j k.val).card : ℝ) / (2 : ℝ) ^ B =
      cellWidth m := by
  have hpow : 2 ^ m * 2 ^ (B - m) = 2 ^ B := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  have hcard : (univ.filter fun k : Fin (2 ^ B) ↦ IsCompletion B m j k.val).card = 2 ^ (B - m) := by
    let f : Fin (2 ^ (B - m)) → Fin (2 ^ B) := fun t ↦
      ⟨j * 2 ^ (B - m) + t.val, by
        have ht : t.val < 2 ^ (B - m) := t.isLt
        have hle : (j + 1) * 2 ^ (B - m) ≤ 2 ^ m * 2 ^ (B - m) :=
          Nat.mul_le_mul_right _ hj
        calc j * 2 ^ (B - m) + t.val < j * 2 ^ (B - m) + 2 ^ (B - m) := Nat.add_lt_add_left ht _
          _ = (j + 1) * 2 ^ (B - m) := by ring
          _ ≤ 2 ^ B := hle.trans_eq hpow⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ h
      ext
      have := congrArg Fin.val h
      dsimp [f] at this
      omega
    have hbij : (univ.filter fun k : Fin (2 ^ B) ↦ IsCompletion B m j k.val) = univ.image f := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_image, IsCompletion]
      constructor
      · intro ⟨hlo, hhi⟩
        refine ⟨⟨k.val - j * 2 ^ (B - m), by
          have : (j + 1) * 2 ^ (B - m) = j * 2 ^ (B - m) + 2 ^ (B - m) := by ring
          omega⟩, ?_⟩
        ext
        dsimp [f]
        omega
      · rintro ⟨t, rfl⟩
        dsimp [f]
        constructor
        · omega
        · have := t.isLt
          have : (j + 1) * 2 ^ (B - m) = j * 2 ^ (B - m) + 2 ^ (B - m) := by ring
          omega
    rw [hbij, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  rw [hcard, cellWidth_eq_inv_pow]
  have hpowR : (2 : ℝ) ^ B = (2 : ℝ) ^ m * (2 : ℝ) ^ (B - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [hpowR]
  push_cast
  field_simp

/-- Disjointness of stopped prefixes: if two stopped prefixes share a completion, they have the
same depth and the same prefix index. -/
theorem stopped_prefix_disjoint {B : ℕ} {α : Type*} (R : PrefixRule B α)
    {k₁ k₂ k : Fin (2 ^ B)}
    (h1 : k₁.val / 2 ^ (B - R.depth k₁) = k.val / 2 ^ (B - R.depth k₁))
    (h2 : k₂.val / 2 ^ (B - R.depth k₂) = k.val / 2 ^ (B - R.depth k₂)) :
    R.depth k₁ = R.depth k₂ ∧
    k₁.val / 2 ^ (B - R.depth k₁) = k₂.val / 2 ^ (B - R.depth k₁) := by
  have hd1 : R.depth k = R.depth k₁ := R.depth_prefix k₁ k h1
  have hd2 : R.depth k = R.depth k₂ := R.depth_prefix k₂ k h2
  have hd : R.depth k₁ = R.depth k₂ := hd1.symm.trans hd2
  refine ⟨hd, ?_⟩
  rw [h1, hd, ← h2]

/-! ### L-08: Adaptive sigmoid CDF rounding precision `m + 6` -/

/-- Sigmoid input rounding at precision `p`: if `|r - r̃| ≤ 2^{-(p+1)}` and `[a, b]` encloses
`Real.sigmoid r̃`, then widening `[a, b]` by `|r - r̃| / 4` (and clamping to `[0, 1]`) encloses
`Real.sigmoid r`. -/
theorem sigmoid_rounded_enclosure {r rTilde a b : ℝ}
    (ha : a ≤ Real.sigmoid rTilde) (hb : Real.sigmoid rTilde ≤ b) :
    max 0 (a - |r - rTilde| / 4) ≤ Real.sigmoid r ∧
    Real.sigmoid r ≤ min 1 (b + |r - rTilde| / 4) := by
  have hlip : |Real.sigmoid r - Real.sigmoid rTilde| ≤ (1 / 4 : ℝ) * |r - rTilde| := by
    have h := OptimizationDynamics.OrderedSimplex.lipschitzWith_sigmoid_quarter.dist_le_mul r rTilde
    simpa [Real.dist_eq] using h
  have ⟨hlo, hhi⟩ := abs_le.mp hlip
  constructor
  · exact max_le (Real.sigmoid_nonneg r) (by linarith)
  · exact le_min (Real.sigmoid_le_one r) (by linarith)

/-- At depth `m`, rounding `r` to precision `p = m + 6` adds at most `2^{-m} / 256` width to the
enclosure, leaving `3 * 2^{-m} / 256 > 0` room inside the `2^{-m} / 64` acceptance budget. -/
theorem precision_m_plus_6_budget (m : ℕ) {r rTilde a b : ℝ}
    (hround : |r - rTilde| ≤ (2 : ℝ)⁻¹ ^ (m + 6 + 1))
    (hseries : b - a ≤ 3 * cellWidth m / 256) :
    (b + |r - rTilde| / 4) - (a - |r - rTilde| / 4) ≤ cellWidth m / 64 ∧
    2 * (|r - rTilde| / 4) ≤ cellWidth m / 256 := by
  have hadded : 2 * (|r - rTilde| / 4) ≤ cellWidth m / 256 := by
    have hpow : (2 : ℝ)⁻¹ ^ (m + 6 + 1) = cellWidth m / 128 := by
      unfold cellWidth
      rw [pow_add]
      norm_num
      ring
    linarith
  exact ⟨by linarith, hadded⟩

/-- Four guard bits (`p = m + 4`) are insufficient at `m = 1`: rounding `r = 3/64` to
`r̃ = 1/16` at precision `5` spends the entire `h / 64` budget on input rounding alone,
so any positive series remainder exceeds `h / 64`. -/
theorem four_guard_bits_insufficient {ε : ℝ} (hε : 0 < ε) :
    let m : ℕ := 1
    let r : ℝ := 3 / 64
    let rTilde : ℝ := 1 / 16
    |r - rTilde| ≤ (2 : ℝ)⁻¹ ^ (m + 4) ∧
    cellWidth m / 64 < 2 * (|r - rTilde| / 4) + ε := by
  intro m r rTilde
  constructor
  · norm_num [m, r, rTilde]
  · norm_num [m, r, rTilde, cellWidth]
    linarith

/-! ### L-07 & L-11: Expected stopping-depth bounds -/

/-- Exact tail-sum formula for any bounded natural random variable on `Fin (2^B)`. -/
theorem expected_depth_eq_sum_tail {B : ℕ} (N : Fin (2 ^ B) → ℕ) (hN : ∀ k, N k ≤ B) :
    (∑ k : Fin (2 ^ B), (N k : ℝ)) / (2 : ℝ) ^ B =
    ∑ m ∈ range B, ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B := by
  rw [← sum_div]
  congr 1
  have hind (k : Fin (2 ^ B)) :
      (N k : ℝ) = ∑ m ∈ range B, if m < N k then (1 : ℝ) else 0 := by
    have : (range B).filter (fun m ↦ m < N k) = range (N k) := by
      ext m
      simp only [mem_filter, mem_range]
      constructor
      · exact And.right
      · intro h; exact ⟨lt_of_lt_of_le h (hN k), h⟩
    rw [← sum_filter, this, sum_const, card_range, nsmul_eq_mul, mul_one]
  simp_rw [hind]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Number of depth-`m` cells `[j/2^m, (j+1)/2^m]` intersecting the expanded interval
`[a - δ, b + δ]`, for `0 ≤ a ≤ b` and `δ < 2^{-m} / 2`, is at most `(b - a) * 2^m + 3`. -/
theorem card_cells_intersecting_interval (m : ℕ) {a b δ : ℝ}
    (_hab : a ≤ b) (_hδ0 : 0 ≤ δ) (hδ : δ < cellWidth m / 2) :
    ((range (2 ^ m)).filter fun j ↦
      a - δ ≤ cellRight m j ∧ cellLeft m j ≤ b + δ).card ≤
    ⌊(b - a) * (2 : ℝ) ^ m⌋₊ + 3 := by
  let S := (range (2 ^ m)).filter fun j ↦ a - δ ≤ cellRight m j ∧ cellLeft m j ≤ b + δ
  by_cases hne : S.Nonempty
  · let jmin := S.min' hne
    let jmax := S.max' hne
    have hmin_mem : jmin ∈ S := min'_mem S hne
    have hmax_mem : jmax ∈ S := max'_mem S hne
    have hsub : S ⊆ Icc jmin jmax := fun j hj ↦ mem_Icc.mpr ⟨min'_le S j hj, le_max' S j hj⟩
    have hcard_le : S.card ≤ jmax - jmin + 1 := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have hle : jmin ≤ jmax := min'_le S jmax hmax_mem
      omega
    have h1 : a - δ ≤ cellRight m jmin := (mem_filter.mp hmin_mem).2.1
    have h2 : cellLeft m jmax ≤ b + δ := (mem_filter.mp hmax_mem).2.2
    have hMpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1' : (a - δ) * (2 : ℝ) ^ m ≤ (jmin : ℝ) + 1 := by
      rw [cellRight] at h1
      exact (le_div_iff₀ hMpos).mp h1
    have h2' : (jmax : ℝ) ≤ (b + δ) * (2 : ℝ) ^ m := by
      rw [cellLeft] at h2
      exact (div_le_iff₀ hMpos).mp h2
    have hδM : δ * (2 : ℝ) ^ m < 1 / 2 := by
      rw [cellWidth_eq_inv_pow] at hδ
      have h' : δ * (2 : ℝ) ^ m < (1 / (2 : ℝ) ^ m / 2) * (2 : ℝ) ^ m :=
        mul_lt_mul_of_pos_right hδ hMpos
      have hsimp : (1 / (2 : ℝ) ^ m / 2) * (2 : ℝ) ^ m = 1 / 2 := by field_simp
      linarith
    have hdiff : (jmax : ℝ) - (jmin : ℝ) < (b - a) * (2 : ℝ) ^ m + 2 := by linarith
    have hnat_diff : jmax - jmin ≤ ⌊(b - a) * (2 : ℝ) ^ m⌋₊ + 2 := by
      have hfloor : (b - a) * (2 : ℝ) ^ m < (⌊(b - a) * (2 : ℝ) ^ m⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hlt : (jmax : ℝ) - (jmin : ℝ) < (⌊(b - a) * (2 : ℝ) ^ m⌋₊ : ℝ) + 3 := by linarith
      have hlt' : jmax < jmin + (⌊(b - a) * (2 : ℝ) ^ m⌋₊ + 3) := by
        have : (jmax : ℝ) < (jmin : ℝ) + ((⌊(b - a) * (2 : ℝ) ^ m⌋₊ + 3 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    change S.card ≤ ⌊(b - a) * (2 : ℝ) ^ m⌋₊ + 3
    omega
  · change S.card ≤ ⌊(b - a) * (2 : ℝ) ^ m⌋₊ + 3
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    omega

/-- Real-valued version of `card_cells_intersecting_interval`: the fraction of depth-`m` cells
affected by `[a - δ, b + δ]` is at most `(b - a) + 3 * 2^{-m}`. -/
theorem frac_cells_intersecting_interval_le (m : ℕ) {a b δ : ℝ}
    (hab : a ≤ b) (hδ0 : 0 ≤ δ) (hδ : δ < cellWidth m / 2) :
    (((range (2 ^ m)).filter fun j ↦
      a - δ ≤ cellRight m j ∧ cellLeft m j ≤ b + δ).card : ℝ) / (2 : ℝ) ^ m ≤
    (b - a) + 3 * cellWidth m := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcard : (((range (2 ^ m)).filter fun j ↦
      a - δ ≤ cellRight m j ∧ cellLeft m j ≤ b + δ).card : ℝ) ≤
      (b - a) * (2 : ℝ) ^ m + 3 := by
    have hc := card_cells_intersecting_interval m hab hδ0 hδ
    have hcR : (((range (2 ^ m)).filter fun j ↦
        a - δ ≤ cellRight m j ∧ cellLeft m j ≤ b + δ).card : ℝ) ≤
        (⌊(b - a) * (2 : ℝ) ^ m⌋₊ : ℝ) + 3 := by exact_mod_cast hc
    have hfl : (⌊(b - a) * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ (b - a) * (2 : ℝ) ^ m :=
      Nat.floor_le (mul_nonneg (sub_nonneg.mpr hab) hMpos.le)
    linarith
  rw [cellWidth_eq_inv_pow]
  calc _ ≤ ((b - a) * (2 : ℝ) ^ m + 3) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hcard hMpos.le
    _ = (b - a) + 3 * (1 / (2 : ℝ) ^ m) := by field_simp

/-- Each single boundary point (`a = b`) affects at most `3` depth-`m` cells when
`δ = 5 * 2^{-m} / 256 < 2^{-m} / 2`. -/
theorem card_cells_near_point (m : ℕ) (q : ℝ) :
    ((range (2 ^ m)).filter fun j ↦
      q - 5 * cellWidth m / 256 ≤ cellRight m j ∧
      cellLeft m j ≤ q + 5 * cellWidth m / 256).card ≤ 3 := by
  have h := card_cells_intersecting_interval (m := m) (a := q) (b := q)
    (δ := 5 * cellWidth m / 256) (le_refl q)
    (by have := cellWidth_pos m; linarith)
    (by have := cellWidth_pos m; linarith)
  simpa using h

/-- **Boundary-cluster failure probability (L-11).** If a finite set of probability boundaries
`qs` is covered by `r` intervals `[a_i, b_i]` with total length `D = ∑ (b_i - a_i)`, then the
fraction of depth-`m` cells within margin `δ < 2^{-m} / 2` of any boundary is at most
`min 1 (D + 3 * r * 2^{-m})`. -/
theorem frac_cells_near_cover_le (m r : ℕ) (a b : Fin r → ℝ) (hab : ∀ i, a i ≤ b i)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < cellWidth m / 2) :
    (((range (2 ^ m)).filter fun j ↦
      ∃ i : Fin r, a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ).card : ℝ) / (2 : ℝ) ^ m ≤
    min 1 ((∑ i : Fin r, (b i - a i)) + 3 * (r : ℝ) * cellWidth m) := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine le_min ?_ ?_
  · have hle : ((range (2 ^ m)).filter fun j ↦
        ∃ i : Fin r, a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ).card ≤ 2 ^ m :=
      (card_filter_le _ _).trans_eq (card_range _)
    exact (div_le_one hMpos).mpr (by exact_mod_cast hle)
  · have hsub : ((range (2 ^ m)).filter fun j ↦
        ∃ i : Fin r, a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ) ⊆
        univ.biUnion fun i : Fin r ↦
          (range (2 ^ m)).filter fun j ↦ a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ := by
      intro j hj
      obtain ⟨hjrange, i, hi⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hjrange, hi⟩⟩
    have hcard : (((range (2 ^ m)).filter fun j ↦
        ∃ i : Fin r, a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ).card : ℝ) ≤
        ∑ i : Fin r, (((range (2 ^ m)).filter fun j ↦
          a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    calc _ ≤ (∑ i : Fin r, (((range (2 ^ m)).filter fun j ↦
            a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ).card : ℝ)) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right hcard hMpos.le
      _ = ∑ i : Fin r, (((range (2 ^ m)).filter fun j ↦
            a i - δ ≤ cellRight m j ∧ cellLeft m j ≤ b i + δ).card : ℝ) / (2 : ℝ) ^ m :=
          sum_div _ _ _
      _ ≤ ∑ i : Fin r, ((b i - a i) + 3 * cellWidth m) :=
          sum_le_sum fun i _ ↦ frac_cells_intersecting_interval_le m (hab i) hδ0 hδ
      _ = (∑ i : Fin r, (b i - a i)) + 3 * (r : ℝ) * cellWidth m := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Sigmoid span bound for a single interval covering crossings `a ≤ b`:
`σ(b) - σ(a) ≤ min 1 ((b - a) / 4)`. -/
theorem sigmoid_span_le {a b : ℝ} (hab : a ≤ b) :
    Real.sigmoid b - Real.sigmoid a ≤ min 1 ((b - a) / 4) := by
  refine le_min ?_ ?_
  · linarith [Real.sigmoid_nonneg a, Real.sigmoid_le_one b]
  · have h := OptimizationDynamics.OrderedSimplex.lipschitzWith_sigmoid_quarter.dist_le_mul b a
    rw [Real.dist_eq, Real.dist_eq] at h
    have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hab
    rw [abs_of_nonneg hnonneg] at h
    push_cast at h
    linarith [le_abs_self (Real.sigmoid b - Real.sigmoid a)]

/-- Elementary geometric tail sum bound: `∑_{m=0}^{B-1} 2^{-m} ≤ 2`. -/
theorem sum_cellWidth_le_two (B : ℕ) : ∑ m ∈ range B, cellWidth m ≤ 2 := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hform : ∀ n : ℕ, ∑ m ∈ range n, cellWidth m = 2 - 2 * cellWidth n := by
      intro n
      induction n with
      | zero => simp [cellWidth]
      | succ n ihn =>
        rw [sum_range_succ, ihn, cellWidth, cellWidth, pow_succ]
        ring
    rw [hform (B + 1)]
    linarith [cellWidth_pos (B + 1)]

/-- Tail sum after cutoff `c`: `∑_{m ∈ Ico c B} min 1 (3(s-1) 2^{-m}) ≤ ⌈log₂(3(s-1))⌉ + 2`. -/
theorem sum_min_one_mul_cellWidth_le (B K : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ range B, min (1 : ℝ) ((K : ℝ) * cellWidth m) ≤ (Nat.clog 2 K : ℝ) + 2 := by
  let c := Nat.clog 2 K
  have hKc : (K : ℝ) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast (Nat.le_pow_clog (by norm_num : 1 < 2) K)
  have hshift (j : ℕ) : (K : ℝ) * cellWidth (c + j) ≤ cellWidth j := by
    unfold cellWidth
    rw [pow_add]
    calc (K : ℝ) * ((2 : ℝ)⁻¹ ^ c * (2 : ℝ)⁻¹ ^ j)
        ≤ (2 : ℝ) ^ c * ((2 : ℝ)⁻¹ ^ c * (2 : ℝ)⁻¹ ^ j) := by
          apply mul_le_mul_of_nonneg_right hKc
          positivity
      _ = ((2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ c) * (2 : ℝ)⁻¹ ^ j := by ring
      _ = (2 : ℝ)⁻¹ ^ j := by rw [← mul_pow]; norm_num
  have hsplit : ∑ m ∈ range B, min (1 : ℝ) ((K : ℝ) * cellWidth m) ≤
      ∑ m ∈ range (c + B), min (1 : ℝ) ((K : ℝ) * cellWidth m) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left B c))
      (fun m _ _ ↦ le_min zero_le_one (by have := cellWidth_pos m; positivity))
  have hadd : ∑ m ∈ range (c + B), min (1 : ℝ) ((K : ℝ) * cellWidth m) =
      (∑ m ∈ range c, min (1 : ℝ) ((K : ℝ) * cellWidth m)) +
      (∑ j ∈ range B, min (1 : ℝ) ((K : ℝ) * cellWidth (c + j))) :=
    sum_range_add _ c B
  have hhead : ∑ m ∈ range c, min (1 : ℝ) ((K : ℝ) * cellWidth m) ≤ (c : ℝ) := by
    calc _ ≤ ∑ _m ∈ range c, (1 : ℝ) := sum_le_sum fun m _ ↦ min_le_left _ _
      _ = (c : ℝ) := by simp
  have htail : ∑ j ∈ range B, min (1 : ℝ) ((K : ℝ) * cellWidth (c + j)) ≤ 2 := by
    calc _ ≤ ∑ j ∈ range B, (K : ℝ) * cellWidth (c + j) := sum_le_sum fun j _ ↦ min_le_right _ _
      _ ≤ ∑ j ∈ range B, cellWidth j := sum_le_sum fun j _ ↦ hshift j
      _ ≤ 2 := sum_cellWidth_le_two B
  linarith

/-- Sharpened span tail sum: `∑_{m=0}^{B-1} min 1 (D + 3 * 2^{-m}) ≤ B * D + 4` (in fact
`B * D + 7/2` for `B ≥ 2` and `B` for `B ≤ 2`). -/
theorem sum_min_one_span_le (B : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∑ m ∈ range B, min (1 : ℝ) (D + 3 * cellWidth m) ≤ (B : ℝ) * D + 4 := by
  by_cases hB : B ≤ 2
  · calc _ ≤ ∑ _m ∈ range B, (1 : ℝ) := sum_le_sum fun m _ ↦ min_le_left _ _
      _ = (B : ℝ) := by simp
      _ ≤ (B : ℝ) * D + 4 := by
          have : (B : ℝ) ≤ 2 := by exact_mod_cast hB
          nlinarith
  · have hB2 : 2 ≤ B := by omega
    have hsplit : ∑ m ∈ range B, min (1 : ℝ) (D + 3 * cellWidth m) =
        (∑ m ∈ range 2, min (1 : ℝ) (D + 3 * cellWidth m)) +
        (∑ j ∈ range (B - 2), min (1 : ℝ) (D + 3 * cellWidth (2 + j))) := by
      have := sum_range_add (fun m ↦ min (1 : ℝ) (D + 3 * cellWidth m)) 2 (B - 2)
      rwa [Nat.add_sub_cancel' hB2] at this
    have hhead : ∑ m ∈ range 2, min (1 : ℝ) (D + 3 * cellWidth m) ≤ 2 := by
      calc _ ≤ ∑ _m ∈ range 2, (1 : ℝ) := sum_le_sum fun m _ ↦ min_le_left _ _
        _ = 2 := by norm_num
    have hshift (j : ℕ) : 3 * cellWidth (2 + j) = (3 / 4 : ℝ) * cellWidth j := by
      unfold cellWidth; rw [pow_add]; norm_num; ring
    have htail : ∑ j ∈ range (B - 2), min (1 : ℝ) (D + 3 * cellWidth (2 + j)) ≤
        ((B - 2 : ℕ) : ℝ) * D + 3 / 2 := by
      calc _ ≤ ∑ j ∈ range (B - 2), (D + 3 * cellWidth (2 + j)) :=
            sum_le_sum fun j _ ↦ min_le_right _ _
        _ = ((B - 2 : ℕ) : ℝ) * D + (3 / 4 : ℝ) * ∑ j ∈ range (B - 2), cellWidth j := by
            simp_rw [hshift]
            rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
        _ ≤ ((B - 2 : ℕ) : ℝ) * D + (3 / 4 : ℝ) * 2 := by
            linarith [sum_cellWidth_le_two (B - 2)]
        _ = ((B - 2 : ℕ) : ℝ) * D + 3 / 2 := by ring
    have hBsub : ((B - 2 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 2
    rw [hsplit]
    nlinarith

/-- **Expected stopping-depth bound (L-07).** If `N ≤ B` satisfies
`Pr(N > m) ≤ min(1, 3(s-1) 2^{-m})` for every `m < B`, then
`E N ≤ min(B, ⌈log₂(3(s-1))⌉ + 2)`. -/
theorem expected_depth_le_support {B s : ℕ} (hs : 2 ≤ s)
    (N : Fin (2 ^ B) → ℕ) (hN : ∀ k, N k ≤ B)
    (htail : ∀ m < B,
      ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B ≤
        min 1 ((3 * (s - 1) : ℕ) * cellWidth m)) :
    (∑ k : Fin (2 ^ B), (N k : ℝ)) / (2 : ℝ) ^ B ≤
    min (B : ℝ) ((Nat.clog 2 (3 * (s - 1)) : ℝ) + 2) := by
  rw [expected_depth_eq_sum_tail N hN]
  refine le_min ?_ ?_
  · calc _ ≤ ∑ _m ∈ range B, (1 : ℝ) :=
          sum_le_sum fun m hm ↦ (htail m (mem_range.mp hm)).trans (min_le_left _ _)
      _ = (B : ℝ) := by simp
  · calc _ ≤ ∑ m ∈ range B, min (1 : ℝ) (((3 * (s - 1) : ℕ) : ℝ) * cellWidth m) :=
          sum_le_sum fun m hm ↦ htail m (mem_range.mp hm)
      _ ≤ (Nat.clog 2 (3 * (s - 1)) : ℝ) + 2 :=
          sum_min_one_mul_cellWidth_le B (3 * (s - 1)) (by omega)

/-- **Combined expected stopping-depth bound with boundary span (L-11).**
`E N ≤ min(B, B * D + 4, ⌈log₂(3(s-1))⌉ + 2)`. -/
theorem expected_depth_le_span {B s : ℕ} (hs : 2 ≤ s) {D : ℝ} (hD : 0 ≤ D)
    (N : Fin (2 ^ B) → ℕ) (hN : ∀ k, N k ≤ B)
    (htail : ∀ m < B,
      ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B ≤
        min 1 (min ((3 * (s - 1) : ℕ) * cellWidth m) (D + 3 * cellWidth m))) :
    (∑ k : Fin (2 ^ B), (N k : ℝ)) / (2 : ℝ) ^ B ≤
    min (B : ℝ) (min ((B : ℝ) * D + 4) ((Nat.clog 2 (3 * (s - 1)) : ℝ) + 2)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · exact (expected_depth_le_support hs N hN fun m hm ↦
      (htail m hm).trans (min_le_min_left 1 (min_le_left _ _))).trans (min_le_left _ _)
  · rw [expected_depth_eq_sum_tail N hN]
    calc _ ≤ ∑ m ∈ range B, min (1 : ℝ) (D + 3 * cellWidth m) :=
          sum_le_sum fun m hm ↦
            (htail m (mem_range.mp hm)).trans (min_le_min_left 1 (min_le_right _ _))
      _ ≤ (B : ℝ) * D + 4 := sum_min_one_span_le B hD
  · exact (expected_depth_le_support hs N hN fun m hm ↦
      (htail m hm).trans (min_le_min_left 1 (min_le_left _ _))).trans (min_le_right _ _)

/-- **Hybrid cutoff expected-bit bound (L-11).** Stopping the prefix search at cutoff `c ≤ B`
and reading the remaining `B - c` bits on failure gives expected requested bits at most
`(∑_{m=0}^{c-1} p_m) + (B - c) * p_c`. -/
theorem expected_hybrid_depth_le {B c : ℕ} (hc : c ≤ B)
    (N : Fin (2 ^ B) → ℕ) (hN : ∀ k, N k ≤ B)
    (_hhybrid : ∀ k, N k ≤ c ∨ N k = B)
    (p : ℕ → ℝ)
    (htail : ∀ m ≤ c,
      ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B ≤ p m) :
    (∑ k : Fin (2 ^ B), (N k : ℝ)) / (2 : ℝ) ^ B ≤
    (∑ m ∈ range c, p m) + ((B - c : ℕ) : ℝ) * p c := by
  rw [expected_depth_eq_sum_tail N hN]
  have hsplit :
      ∑ m ∈ range B, ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B =
      (∑ m ∈ range c, ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B) +
      (∑ m ∈ Ico c B, ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B) :=
    (sum_range_add_sum_Ico _ hc).symm
  rw [hsplit]
  have hhead :
      ∑ m ∈ range c, ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B ≤
      ∑ m ∈ range c, p m :=
    sum_le_sum fun m hm ↦ htail m (le_of_lt (mem_range.mp hm))
  have htail_eq (m : ℕ) (hm : m ∈ Ico c B) :
      ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B ≤ p c := by
    have ⟨hcm, hmB⟩ := mem_Ico.mp hm
    refine le_trans ?_ (htail c le_rfl)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card fun k hk ↦ by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact lt_of_le_of_lt hcm hk
  have htail_sum :
      ∑ m ∈ Ico c B, ((univ.filter fun k : Fin (2 ^ B) ↦ m < N k).card : ℝ) / (2 : ℝ) ^ B ≤
      ((B - c : ℕ) : ℝ) * p c := by
    calc _ ≤ ∑ _m ∈ Ico c B, p c := sum_le_sum htail_eq
      _ = ((B - c : ℕ) : ℝ) * p c := by simp [Nat.card_Ico]
  linarith

end OptimizationDynamics.IntervalSampling
