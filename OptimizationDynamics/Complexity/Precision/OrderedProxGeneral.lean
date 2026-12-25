/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.OrderedSimplex.L1Conditioning
public import OptimizationDynamics.Complexity.Precision.OrderedProx
import Mathlib.Analysis.Convex.Jensen

/-!
# General ordered-simplex PAVA, FTRL regret, and repaired-logit precision

This module formalizes:

1. **Weighted Pool-Adjacent-Violators Algorithm (`pavaFun`)** on arbitrary
   finite sizes `m` with arbitrary positive weights `w : Fin m → ℝ`, proving:
   * exact KKT conditions (monotonicity, nonnegative prefix residuals, zero
     total residual, and exact weighted mean on every level set);
   * general convex contraction on level sets, giving both weighted Euclidean
     contraction (`pava_sq_contraction`, for **O-02/O-05**) and weighted
     Bernoulli KL divergence contraction (`pava_divergence_contraction`, for
     **Q-02**);
   * preservation of `[a, b]` bounds and rationality.
2. **Exact ordered-simplex variational bridge (O-01)**:
   * `orderedPotential_variational_gap` and `orderedPotential_eq_max` identify
     the cumulative-entropy Fenchel conjugate with the exact PAVA log-partition
     sum;
   * `orderedProx_logit_error_le_pava` discharges the repair hypothesis of
     `orderedProx_logit_error_le` unconditionally.
3. **Cumulative-entropy / PAVA FTRL specialization (O-05)**:
   * `ordered_ftrl_regret_le`: `Regret_T ≤ S log 2 / η + η ∑ E(gₜ) / 8` for
     arbitrary `m`, `T`, `η > 0`, and losses `gₜ`;
   * `ordered_ftrl_lipschitz_optimal_rate`: `L S √(T log 2 / 2)` for spatially
     `L`-Lipschitz losses;
   * `repaired_logit_excess_loss_le` and `ordered_ftrl_repaired_uniform_regret_le`:
     repaired uniform `b`-bit logits add at most `L S T 2⁻ᵇ / 8`, preserving
     the `√T` rate independently of grid size when `T ≤ 4ᵇ`.

See `docs/research/ordered_prox.md` and `docs/research/rational_codec.md`.
-/

@[expose] public section

open Finset Set
open scoped BigOperators
open OptimizationDynamics.OrderedSimplex

namespace OptimizationDynamics.Precision

/-! ## Weighted Pool-Adjacent-Violators Algorithm (PAVA) -/

/-- Total weight of a PAVA block stored as `(weight, value)` pairs. -/
def blockWeight (b : List (ℝ × ℝ)) : ℝ := (b.map Prod.fst).sum
/-- Total weighted sum of a PAVA block. -/
def blockWsum (b : List (ℝ × ℝ)) : ℝ := (b.map fun p ↦ p.1 * p.2).sum
/-- Weighted mean of a PAVA block. -/
noncomputable def blockMean (b : List (ℝ × ℝ)) : ℝ := blockWsum b / blockWeight b
/-- A block satisfies the prefix residual invariant if every prefix has
nonnegative weighted residual relative to the block mean. -/
def blockPrefixOK (b : List (ℝ × ℝ)) : Prop :=
  ∀ k : ℕ, 0 ≤ ((b.take k).map fun p ↦ p.1 * (p.2 - blockMean b)).sum

/-- Total residual of a block relative to its weighted mean is zero. -/
theorem block_residual_sum_zero {b : List (ℝ × ℝ)} (hw : blockWeight b ≠ 0) :
    (b.map fun p ↦ p.1 * (p.2 - blockMean b)).sum = 0 := by
  have h : ∀ (l : List (ℝ × ℝ)) (M : ℝ),
      (l.map fun p ↦ p.1 * (p.2 - M)).sum = blockWsum l - blockWeight l * M := by
    intro l M
    induction l with
    | nil => simp [blockWsum, blockWeight]
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, blockWsum, blockWeight] at ih ⊢
      linarith
  rw [h b (blockMean b), blockMean]
  field_simp [hw]
  ring

/-- A nonempty block with strictly positive weights has strictly positive total weight. -/
theorem blockWeight_pos {b : List (ℝ × ℝ)} (hne : b ≠ [])
    (hpos : ∀ p ∈ b, 0 < p.1) : 0 < blockWeight b := by
  cases b with
  | nil => contradiction
  | cons p ps =>
    have hrest : 0 ≤ blockWeight ps := by
      unfold blockWeight
      exact List.sum_nonneg fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact (hpos q (List.mem_cons_of_mem p hq)).le
    have hp : 0 < p.1 := hpos p (List.mem_cons_self ..)
    simp only [blockWeight, List.map_cons, List.sum_cons] at hrest ⊢
    linarith

/-- Nonnegativity of `blockWeight` when all weights are nonnegative. -/
theorem blockWeight_nonneg {b : List (ℝ × ℝ)} (hnn : ∀ p ∈ b, 0 ≤ p.1) :
    0 ≤ blockWeight b := by
  unfold blockWeight
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact hnn q hq

/-- A singleton block satisfies `blockPrefixOK`. -/
theorem blockPrefixOK_singleton {w y : ℝ} (hw : 0 < w) :
    blockPrefixOK [(w, y)] := by
  intro k
  have hm : blockMean [(w, y)] = y := by
    simp [blockMean, blockWsum, blockWeight, hw.ne']
  cases k with
  | zero => simp
  | succ k => simp [hm]

/-- The mean of a merged block lies between the two component means when `b.mean ≤ a.mean`. -/
theorem blockMean_append_between {a b : List (ℝ × ℝ)}
    (ha : 0 < blockWeight a) (hb : 0 < blockWeight b)
    (hord : blockMean b ≤ blockMean a) :
    blockMean b ≤ blockMean (a ++ b) ∧ blockMean (a ++ b) ≤ blockMean a := by
  have hw : blockWeight (a ++ b) = blockWeight a + blockWeight b := by
    simp [blockWeight, List.map_append, List.sum_append]
  have hs : blockWsum (a ++ b) = blockWsum a + blockWsum b := by
    simp [blockWsum, List.map_append, List.sum_append]
  have hsa : blockWsum a = blockWeight a * blockMean a := by
    unfold blockMean; field_simp [ha.ne']
  have hsb : blockWsum b = blockWeight b * blockMean b := by
    unfold blockMean; field_simp [hb.ne']
  have hab : 0 < blockWeight a + blockWeight b := add_pos ha hb
  constructor
  · change blockMean b ≤ blockWsum (a ++ b) / blockWeight (a ++ b)
    rw [hw, hs, hsa, hsb, le_div_iff₀ hab]
    nlinarith
  · change blockWsum (a ++ b) / blockWeight (a ++ b) ≤ blockMean a
    rw [hw, hs, hsa, hsb, div_le_iff₀ hab]
    nlinarith

/-- Merging two valid blocks with `b.mean ≤ a.mean` preserves `blockPrefixOK`. -/
theorem blockPrefixOK_append {a b : List (ℝ × ℝ)}
    (ha_pos : ∀ p ∈ a, 0 < p.1) (hb_pos : ∀ p ∈ b, 0 < p.1)
    (ha_ne : a ≠ []) (hb_ne : b ≠ [])
    (ha_ok : blockPrefixOK a) (hb_ok : blockPrefixOK b)
    (hord : blockMean b ≤ blockMean a) :
    blockPrefixOK (a ++ b) := by
  have hwa : 0 < blockWeight a := blockWeight_pos ha_ne ha_pos
  have hwb : 0 < blockWeight b := blockWeight_pos hb_ne hb_pos
  have hwab : 0 < blockWeight (a ++ b) := by
    have heq : blockWeight (a ++ b) = blockWeight a + blockWeight b := by
      simp [blockWeight, List.map_append, List.sum_append]
    linarith
  have ⟨hlo, hhi⟩ := blockMean_append_between hwa hwb hord
  let M := blockMean (a ++ b)
  intro k
  by_cases hk : k ≤ a.length
  · rw [List.take_append_of_le_length hk]
    have hshift : ((a.take k).map fun p ↦ p.1 * (p.2 - M)).sum =
        ((a.take k).map fun p ↦ p.1 * (p.2 - blockMean a)).sum +
          blockWeight (a.take k) * (blockMean a - M) := by
      have : ∀ l : List (ℝ × ℝ), (l.map fun p ↦ p.1 * (p.2 - M)).sum =
          (l.map fun p ↦ p.1 * (p.2 - blockMean a)).sum +
            blockWeight l * (blockMean a - M) := by
        intro l
        induction l with
        | nil => simp [blockWeight]
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, blockWeight] at ih ⊢
          nlinarith
      exact this (a.take k)
    have hwk : 0 ≤ blockWeight (a.take k) :=
      blockWeight_nonneg fun p hp ↦ (ha_pos p (List.mem_of_mem_take hp)).le
    have h1 := ha_ok k
    have h2 : 0 ≤ blockWeight (a.take k) * (blockMean a - M) :=
      mul_nonneg hwk (sub_nonneg.mpr hhi)
    linarith
  · push Not at hk
    have hk_eq : (a ++ b).take k = a ++ b.take (k - a.length) := by
      simp [List.take_append, hk.le]
    have hsplit : (a ++ b).take k ++ b.drop (k - a.length) = a ++ b := by
      rw [hk_eq, List.append_assoc, List.take_append_drop]
    have htot := block_residual_sum_zero hwab.ne'
    have hsum_split : (((a ++ b).take k).map fun p ↦ p.1 * (p.2 - M)).sum +
        ((b.drop (k - a.length)).map fun p ↦ p.1 * (p.2 - M)).sum = 0 := by
      rw [← List.sum_append, ← List.map_append, hsplit]
      exact htot
    have hsuf : ((b.drop (k - a.length)).map fun p ↦ p.1 * (p.2 - M)).sum ≤ 0 := by
      have hshift : ((b.drop (k - a.length)).map fun p ↦ p.1 * (p.2 - M)).sum =
          ((b.drop (k - a.length)).map fun p ↦ p.1 * (p.2 - blockMean b)).sum +
            blockWeight (b.drop (k - a.length)) * (blockMean b - M) := by
        have : ∀ l : List (ℝ × ℝ), (l.map fun p ↦ p.1 * (p.2 - M)).sum =
            (l.map fun p ↦ p.1 * (p.2 - blockMean b)).sum +
              blockWeight l * (blockMean b - M) := by
          intro l
          induction l with
          | nil => simp [blockWeight]
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, blockWeight] at ih ⊢
            nlinarith
        exact this (b.drop (k - a.length))
      have hbtot := block_residual_sum_zero hwb.ne'
      have hbsplit : ((b.take (k - a.length)).map fun p ↦ p.1 * (p.2 - blockMean b)).sum +
          ((b.drop (k - a.length)).map fun p ↦ p.1 * (p.2 - blockMean b)).sum = 0 := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
        exact hbtot
      have hpref := hb_ok (k - a.length)
      have hws : 0 ≤ blockWeight (b.drop (k - a.length)) :=
        blockWeight_nonneg fun p hp ↦ (hb_pos p (List.mem_of_mem_drop hp)).le
      have hneg : blockWeight (b.drop (k - a.length)) * (blockMean b - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hws (sub_nonpos.mpr hlo)
      linarith
    linarith

/-- Predicate asserting a single block is valid (nonempty, positive weights,
nonnegative prefix residuals). -/
def ValidBlock (b : List (ℝ × ℝ)) : Prop :=
  b ≠ [] ∧ (∀ p ∈ b, 0 < p.1) ∧ blockPrefixOK b

/-- Predicate asserting a reverse-order PAVA stack is valid: every block is valid
and adjacent block means are strictly increasing from bottom to top. -/
def ValidStack : List (List (ℝ × ℝ)) → Prop
  | [] => True
  | [b] => ValidBlock b
  | top :: prev :: rest =>
      ValidBlock top ∧ blockMean prev ≤ blockMean top ∧ ValidStack (prev :: rest)

/-- Push a new valid block onto the top of a PAVA stack, merging adjacent violators. -/
noncomputable def pavaPush : List (ℝ × ℝ) → List (List (ℝ × ℝ)) → List (List (ℝ × ℝ))
  | c, [] => [c]
  | c, top :: rest =>
      if blockMean top ≤ blockMean c then c :: top :: rest
      else pavaPush (top ++ c) rest
termination_by _ st => st.length

/-- Run PAVA over a list of `(weight, value)` pairs, returning blocks in forward order. -/
noncomputable def pavaBlocks (xs : List (ℝ × ℝ)) : List (List (ℝ × ℝ)) :=
  (xs.foldl (fun st p ↦ pavaPush [p] st) []).reverse

/-- `pavaPush` preserves the flattened element sequence (in reverse stack order). -/
theorem pavaPush_flatten (c : List (ℝ × ℝ)) (st : List (List (ℝ × ℝ))) :
    (pavaPush c st).reverse.flatten = st.reverse.flatten ++ c := by
  induction st generalizing c with
  | nil => simp [pavaPush]
  | cons top rest ih =>
    unfold pavaPush
    split_ifs with h
    · simp [List.reverse_cons, List.flatten_append, List.append_assoc]
    · rw [ih (top ++ c)]
      simp [List.reverse_cons, List.flatten_append, List.append_assoc]

/-- `pavaPush` preserves `ValidStack`. -/
theorem pavaPush_valid {c : List (ℝ × ℝ)} {st : List (List (ℝ × ℝ))}
    (hc : ValidBlock c) (hst : ValidStack st) :
    ValidStack (pavaPush c st) := by
  induction st generalizing c with
  | nil => simpa [pavaPush, ValidStack] using hc
  | cons top rest ih =>
    unfold pavaPush
    split_ifs with h
    · exact ⟨hc, h, hst⟩
    · have htop : ValidBlock top := by
        cases rest with
        | nil => exact hst
        | cons _ _ => exact hst.1
      have hrest : ValidStack rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hst.2.2
      have hlt : blockMean c ≤ blockMean top := le_of_not_ge h
      have hmerged : ValidBlock (top ++ c) := by
        refine ⟨by simp [htop.1], ?_,
          blockPrefixOK_append htop.2.1 hc.2.1 htop.1 hc.1 htop.2.2 hc.2.2 hlt⟩
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact htop.2.1 p hp
        · exact hc.2.1 p hp
      exact ih hmerged hrest

/-- Every pair in a valid stack yields valid forward-order blocks. -/
theorem pavaBlocks_spec {xs : List (ℝ × ℝ)} (hpos : ∀ p ∈ xs, 0 < p.1) :
    (pavaBlocks xs).flatten = xs ∧
    (∀ b ∈ pavaBlocks xs, ValidBlock b) ∧
    (pavaBlocks xs).Pairwise (fun a b ↦ blockMean a ≤ blockMean b) := by
  have hfold : ∀ (ys : List (ℝ × ℝ)) (st : List (List (ℝ × ℝ))),
      (∀ p ∈ ys, 0 < p.1) → ValidStack st →
      (ys.foldl (fun s p ↦ pavaPush [p] s) st).reverse.flatten = st.reverse.flatten ++ ys ∧
      ValidStack (ys.foldl (fun s p ↦ pavaPush [p] s) st) := by
    intro ys
    induction ys with
    | nil => intro st _ hst; simp [hst]
    | cons p ps ih =>
      intro st hys hst
      have hp : 0 < p.1 := hys p (List.mem_cons_self ..)
      have hc : ValidBlock [p] := ⟨by simp, by simpa using hp, blockPrefixOK_singleton hp⟩
      have hstep := ih (pavaPush [p] st) (fun q hq ↦ hys q (List.mem_cons_of_mem p hq))
        (pavaPush_valid hc hst)
      refine ⟨?_, hstep.2⟩
      rw [List.foldl_cons, hstep.1, pavaPush_flatten, List.append_assoc]
      simp
  have h := hfold xs [] hpos trivial
  refine ⟨by simpa [pavaBlocks] using h.1, ?_, ?_⟩
  · have hmem : ∀ s : List (List (ℝ × ℝ)), ValidStack s → ∀ b ∈ s, ValidBlock b := by
      intro s
      induction s with
      | nil => simp
      | cons a rest ih =>
        cases rest with
        | nil => intro hs b hb; rcases List.mem_singleton.mp hb with rfl; exact hs
        | cons b' rs =>
          intro hs b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hs.1
          · exact ih hs.2.2 b hb
    intro b hb
    exact hmem _ h.2 b (List.mem_reverse.mp hb)
  · have hchain : ∀ s : List (List (ℝ × ℝ)), ValidStack s →
        s.reverse.Pairwise (fun a b ↦ blockMean a ≤ blockMean b) := by
      intro s
      induction s with
      | nil => simp
      | cons a rest ih =>
        intro hs
        cases rest with
        | nil => simp
        | cons b' rs =>
          have hih := ih hs.2.2
          rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hih, by simp, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have hxb : blockMean x ≤ blockMean b' := by
              rw [List.reverse_cons, List.pairwise_append] at hih
              exact hih.2.2 x hx b' (List.mem_singleton_self _)
            exact hxb.trans hs.2.1
          · exact hs.2.1
    exact hchain _ h.2

/-- Expand a list of blocks into the piecewise-constant vector of block means. -/
noncomputable def expandBlocks (bs : List (List (ℝ × ℝ))) : List ℝ :=
  bs.flatMap fun b ↦ List.replicate b.length (blockMean b)

/-- Expanding blocks preserves the total length. -/
theorem expandBlocks_length (bs : List (List (ℝ × ℝ))) :
    (expandBlocks bs).length = bs.flatten.length := by
  induction bs with
  | nil => simp [expandBlocks]
  | cons b bs ih =>
    change (List.replicate b.length (blockMean b) ++ expandBlocks bs).length =
      (b ++ bs.flatten).length
    simp [ih]

/-- Run weighted PAVA on `w, y : Fin m → ℝ`. -/
noncomputable def pavaFun {m : ℕ} (w y : Fin m → ℝ) (i : Fin m) : ℝ :=
  let bs := pavaBlocks (List.ofFn fun j : Fin m ↦ (w j, y j))
  let out := expandBlocks bs
  out.getD i.val 0

/-- Helper: `getD` agrees with `getElem` within bounds. -/
private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Helper: flattening blocks gives pairs `(p, mean b)` matching `expandBlocks`. -/
private noncomputable def zipBlocks (bs : List (List (ℝ × ℝ))) : List ((ℝ × ℝ) × ℝ) :=
  bs.flatMap fun b ↦ b.map fun p ↦ (p, blockMean b)

private theorem zipBlocks_map_fst (bs : List (List (ℝ × ℝ))) :
    (zipBlocks bs).map Prod.fst = bs.flatten := by
  induction bs with
  | nil => simp [zipBlocks]
  | cons b bs ih =>
    change ((b.map fun p ↦ (p, blockMean b)) ++ zipBlocks bs).map Prod.fst = b ++ bs.flatten
    simp [List.map_append, ih, List.map_map, Function.comp_def]

private theorem zipBlocks_map_snd (bs : List (List (ℝ × ℝ))) :
    (zipBlocks bs).map Prod.snd = expandBlocks bs := by
  induction bs with
  | nil => simp [zipBlocks, expandBlocks]
  | cons b bs ih =>
    change ((b.map fun p ↦ (p, blockMean b)) ++ zipBlocks bs).map Prod.snd =
      List.replicate b.length (blockMean b) ++ expandBlocks bs
    simp [List.map_append, ih, List.map_map, Function.comp_def, List.map_const']

private theorem zipBlocks_length (bs : List (List (ℝ × ℝ))) :
    (zipBlocks bs).length = bs.flatten.length := by
  rw [← zipBlocks_map_fst bs, List.length_map]

private theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (d : α) (f : α → ℝ)
    {m : ℕ} (hlen : l.length = m) :
    (l.map f).sum = ∑ i : Fin m, f (l.getD i.val d) := by
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ ?_
  have hjl : j < l.length := by simpa using hj1
  rw [List.getElem_map, List.getElem_ofFn, getD_of_lt l d hjl]

private theorem pavaBlocks_get_eq {m : ℕ} {w y : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (i : Fin m) :
    let bs := pavaBlocks (List.ofFn fun j : Fin m ↦ (w j, y j))
    (zipBlocks bs).getD i.val ((0, 0), 0) = ((w i, y i), pavaFun w y i) := by
  let xs := List.ofFn fun j : Fin m ↦ (w j, y j)
  let bs := pavaBlocks xs
  have hspec := pavaBlocks_spec (xs := xs) fun p hp ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hw j
  have hlen : i.val < (zipBlocks bs).length := by
    rw [zipBlocks_length, hspec.1, List.length_ofFn]; exact i.isLt
  have hlen1 : i.val < ((zipBlocks bs).map Prod.fst).length := by simpa using hlen
  have hlen2 : i.val < ((zipBlocks bs).map Prod.snd).length := by simpa using hlen
  have h1 : ((zipBlocks bs).getD i.val ((0, 0), 0)).1 = (w i, y i) := by
    have ha := getD_of_lt (zipBlocks bs) ((0, 0), 0) hlen
    have hb := getD_of_lt ((zipBlocks bs).map Prod.fst) (0, 0) hlen1
    rw [ha, ← List.getElem_map Prod.fst (h := hlen1), ← hb,
      zipBlocks_map_fst, hspec.1, getD_of_lt xs (0, 0) (by simp [xs, i.isLt])]
    simp [xs]
  have h2 : ((zipBlocks bs).getD i.val ((0, 0), 0)).2 = pavaFun w y i := by
    have ha := getD_of_lt (zipBlocks bs) ((0, 0), 0) hlen
    have hb := getD_of_lt ((zipBlocks bs).map Prod.snd) 0 hlen2
    rw [ha, ← List.getElem_map Prod.snd (h := hlen2), ← hb, zipBlocks_map_snd]
    rfl
  exact Prod.ext h1 h2

private theorem expandBlocks_pairwise_le {bs : List (List (ℝ × ℝ))}
    (hp : bs.Pairwise fun a b ↦ blockMean a ≤ blockMean b) :
    (expandBlocks bs).Pairwise (· ≤ ·) := by
  induction bs with
  | nil => simp [expandBlocks]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hp
    simp only [expandBlocks, List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hp.2, ?_⟩
    intro x hx y hy
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    simp only [List.mem_flatMap, List.mem_replicate] at hy
    obtain ⟨b', hb', _, rfl⟩ := hy
    exact hp.1 b' hb'

/-- The output of `pavaFun` is monotone nondecreasing. -/
theorem pavaFun_monotone {m : ℕ} {w y : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    Monotone (pavaFun w y) := by
  intro i j hij
  let xs := List.ofFn fun k : Fin m ↦ (w k, y k)
  let bs := pavaBlocks xs
  have hspec := pavaBlocks_spec (xs := xs) fun p hp ↦ by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp; exact hw k
  have hpair := expandBlocks_pairwise_le hspec.2.2
  have hlen : (expandBlocks bs).length = m := by
    rw [expandBlocks_length, hspec.1, List.length_ofFn]
  have hi : i.val < (expandBlocks bs).length := by rw [hlen]; exact i.isLt
  have hj : j.val < (expandBlocks bs).length := by rw [hlen]; exact j.isLt
  change (expandBlocks bs).getD i.val 0 ≤ (expandBlocks bs).getD j.val 0
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [getD_of_lt (expandBlocks bs) 0 hi, getD_of_lt (expandBlocks bs) 0 hj]
    exact List.pairwise_iff_getElem.mp hpair i.val j.val hi hj hlt

/-- Every prefix of `pavaFun` residuals is nonnegative. -/
theorem pavaFun_prefix_nonneg {m : ℕ} {w y : Fin m → ℝ} (hw : ∀ i, 0 < w i) (k : Fin m) :
    0 ≤ ∑ i : Fin m, if i.val ≤ k.val then w i * (y i - pavaFun w y i) else 0 := by
  let xs := List.ofFn fun j : Fin m ↦ (w j, y j)
  let bs := pavaBlocks xs
  have hspec := pavaBlocks_spec (xs := xs) fun p hp ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hw j
  have hpref_zip : ∀ (cs : List (List (ℝ × ℝ))),
      (∀ b ∈ cs, ValidBlock b) → ∀ n : ℕ,
      0 ≤ (((zipBlocks cs).take n).map fun q ↦ q.1.1 * (q.1.2 - q.2)).sum := by
    intro cs
    induction cs with
    | nil => intro _ n; simp [zipBlocks]
    | cons b cs ih =>
      intro hcs n
      have hb : ValidBlock b := hcs b (List.mem_cons_self ..)
      have hwb : 0 < blockWeight b := blockWeight_pos hb.1 hb.2.1
      by_cases hn : n ≤ b.length
      · have : (zipBlocks (b :: cs)).take n = (b.take n).map fun p ↦ (p, blockMean b) := by
          simp only [zipBlocks, List.flatMap_cons]
          rw [List.take_append_of_le_length (by simpa using hn), List.map_take]
        rw [this, List.map_map]
        exact hb.2.2 n
      · push Not at hn
        have hlen : (b.map fun p ↦ (p, blockMean b)).length = b.length := List.length_map ..
        have htake : (zipBlocks (b :: cs)).take n =
            (b.map fun p ↦ (p, blockMean b)) ++ (zipBlocks cs).take (n - b.length) := by
          change ((b.map fun p ↦ (p, blockMean b)) ++ zipBlocks cs).take n = _
          rw [List.take_append, hlen, List.take_of_length_le (by rw [hlen]; exact hn.le)]
        rw [htake, List.map_append, List.sum_append, List.map_map]
        have h0 : (b.map fun p ↦ p.1 * (p.2 - blockMean b)).sum = 0 :=
          block_residual_sum_zero hwb.ne'
        rw [show (b.map ((fun q ↦ q.1.1 * (q.1.2 - q.2)) ∘ fun p ↦ (p, blockMean b))) =
          b.map fun p ↦ p.1 * (p.2 - blockMean b) from rfl, h0, zero_add]
        exact ih (fun c hc ↦ hcs c (List.mem_cons_of_mem b hc)) (n - b.length)
  have hsum_eq : (∑ i : Fin m, if i.val ≤ k.val then w i * (y i - pavaFun w y i) else 0) =
      (((zipBlocks bs).take (k.val + 1)).map fun q ↦ q.1.1 * (q.1.2 - q.2)).sum := by
    let f : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1 * (q.1.2 - q.2)
    have hlen : (zipBlocks bs).length = m := by
      rw [zipBlocks_length, hspec.1, List.length_ofFn]
    have htakelen : ((zipBlocks bs).take (k.val + 1)).length = k.val + 1 := by
      rw [List.length_take, hlen, min_eq_left (by omega)]
    rw [list_sum_map_eq_fin_sum ((zipBlocks bs).take (k.val + 1)) ((0, 0), 0) f htakelen]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun i : Fin m ↦ (⟨min i.val k.val, by omega⟩ : Fin (k.val + 1)))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : min i₁.val k.val = min i₂.val k.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by simp [min_eq_left (show j.val ≤ k.val by omega)])⟩
    · intro i hi
      have hik : i.val ≤ k.val := (Finset.mem_filter.mp hi).2
      have h1 : ((zipBlocks bs).take (k.val + 1)).getD (min i.val k.val) ((0, 0), 0) =
          (zipBlocks bs).getD i.val ((0, 0), 0) := by
        rw [min_eq_left hik, getD_of_lt _ _ (by omega), getD_of_lt _ _ (by omega),
          List.getElem_take]
      rw [h1, pavaBlocks_get_eq hw i]
  rw [hsum_eq]
  exact hpref_zip bs hspec.2.1 (k.val + 1)

/-- The total weighted residual of `pavaFun` is zero. -/
theorem pavaFun_total_zero {m : ℕ} {w y : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    ∑ i : Fin m, w i * (y i - pavaFun w y i) = 0 := by
  let xs := List.ofFn fun j : Fin m ↦ (w j, y j)
  let bs := pavaBlocks xs
  have hspec := pavaBlocks_spec (xs := xs) fun p hp ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hw j
  have htot_zip : ∀ (cs : List (List (ℝ × ℝ))),
      (∀ b ∈ cs, ValidBlock b) →
      ((zipBlocks cs).map fun q ↦ q.1.1 * (q.1.2 - q.2)).sum = 0 := by
    intro cs
    induction cs with
    | nil => simp [zipBlocks]
    | cons b cs ih =>
      intro hcs
      have hb : ValidBlock b := hcs b (List.mem_cons_self ..)
      have hwb : 0 < blockWeight b := blockWeight_pos hb.1 hb.2.1
      simp only [zipBlocks, List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
      have h0 := block_residual_sum_zero hwb.ne'
      rw [show (b.map ((fun q ↦ q.1.1 * (q.1.2 - q.2)) ∘ fun p ↦ (p, blockMean b))) =
        b.map fun p ↦ p.1 * (p.2 - blockMean b) from rfl, h0, zero_add]
      exact ih (fun c hc ↦ hcs c (List.mem_cons_of_mem b hc))
  have hlen : (zipBlocks bs).length = m := by
    rw [zipBlocks_length, hspec.1, List.length_ofFn]
  have hsum_eq : (∑ i : Fin m, w i * (y i - pavaFun w y i)) =
      ((zipBlocks bs).map fun q ↦ q.1.1 * (q.1.2 - q.2)).sum := by
    let f : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1 * (q.1.2 - q.2)
    rw [list_sum_map_eq_fin_sum (zipBlocks bs) ((0, 0), 0) f hlen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pavaBlocks_get_eq hw i]
  rw [hsum_eq]
  exact htot_zip bs hspec.2.1

/-- On every level set of `pavaFun`, the weighted residual sums to zero. -/
theorem pavaFun_level_sum_zero {m : ℕ} {w y : Fin m → ℝ} (hw : ∀ i, 0 < w i) (v : ℝ) :
    ∑ i : Fin m, (if pavaFun w y i = v then w i * (y i - v) else 0) = 0 := by
  let xs := List.ofFn fun j : Fin m ↦ (w j, y j)
  let bs := pavaBlocks xs
  have hspec := pavaBlocks_spec (xs := xs) fun p hp ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hw j
  have hlev_zip : ∀ (cs : List (List (ℝ × ℝ))),
      (∀ b ∈ cs, ValidBlock b) →
      ((zipBlocks cs).map fun q ↦ if q.2 = v then q.1.1 * (q.1.2 - v) else 0).sum = 0 := by
    intro cs
    induction cs with
    | nil => simp [zipBlocks]
    | cons b cs ih =>
      intro hcs
      have hb : ValidBlock b := hcs b (List.mem_cons_self ..)
      have hwb : 0 < blockWeight b := blockWeight_pos hb.1 hb.2.1
      simp only [zipBlocks, List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
      have hb_zero : (b.map fun p ↦ if blockMean b = v then p.1 * (p.2 - v) else 0).sum = 0 := by
        by_cases heq : blockMean b = v
        · simp only [heq, ↓reduceIte]
          simpa [heq] using block_residual_sum_zero hwb.ne'
        · simp [heq]
      rw [show (b.map ((fun q ↦ if q.2 = v then q.1.1 * (q.1.2 - v) else 0) ∘
        fun p ↦ (p, blockMean b))) =
        b.map fun p ↦ if blockMean b = v then p.1 * (p.2 - v) else 0 from rfl, hb_zero, zero_add]
      exact ih (fun c hc ↦ hcs c (List.mem_cons_of_mem b hc))
  have hlen : (zipBlocks bs).length = m := by
    rw [zipBlocks_length, hspec.1, List.length_ofFn]
  have hsum_eq : (∑ i : Fin m, if pavaFun w y i = v then w i * (y i - v) else 0) =
      ((zipBlocks bs).map fun q ↦ if q.2 = v then q.1.1 * (q.1.2 - v) else 0).sum := by
    let f : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ if q.2 = v then q.1.1 * (q.1.2 - v) else 0
    rw [list_sum_map_eq_fin_sum (zipBlocks bs) ((0, 0), 0) f hlen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pavaBlocks_get_eq hw i]
  rw [hsum_eq]
  exact hlev_zip bs hspec.2.1

/-- `pavaFun` preserves coordinatewise box bounds `[a, b]`. -/
theorem pavaFun_mem_Icc {m : ℕ} {w y : Fin m → ℝ} {a b : ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, y i ∈ Icc a b) (i : Fin m) :
    pavaFun w y i ∈ Icc a b := by
  let v := pavaFun w y i
  have hlev := pavaFun_level_sum_zero (w := w) (y := y) hw v
  let S := Finset.univ.filter fun j : Fin m ↦ pavaFun w y j = v
  have hi : i ∈ S := by simp [S, v]
  have hW : 0 < ∑ j ∈ S, w j := Finset.sum_pos (fun j _ ↦ hw j) ⟨i, hi⟩
  have hsum_eq : ∑ j ∈ S, w j * y j = (∑ j ∈ S, w j) * v := by
    have : ∑ j ∈ S, w j * (y j - v) = 0 := by simpa [S, Finset.sum_filter] using hlev
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    linarith
  have hlo : (∑ j ∈ S, w j) * a ≤ ∑ j ∈ S, w j * y j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j).1 (hw j).le
  have hhi : ∑ j ∈ S, w j * y j ≤ (∑ j ∈ S, w j) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j).2 (hw j).le
  constructor <;> nlinarith

/-- If weights and values are rational, every `pavaFun` output is rational. -/
theorem pavaFun_exists_rat {m : ℕ} {w y : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hwQ : ∀ i, ∃ q : ℚ, w i = q) (hyQ : ∀ i, ∃ q : ℚ, y i = q)
    (i : Fin m) : ∃ q : ℚ, pavaFun w y i = q := by
  let v := pavaFun w y i
  have hlev := pavaFun_level_sum_zero (w := w) (y := y) hw v
  let S := Finset.univ.filter fun j : Fin m ↦ pavaFun w y j = v
  have hi : i ∈ S := by simp [S, v]
  have hW : 0 < ∑ j ∈ S, w j := Finset.sum_pos (fun j _ ↦ hw j) ⟨i, hi⟩
  have hsum_eq : pavaFun w y i = (∑ j ∈ S, w j * y j) / (∑ j ∈ S, w j) := by
    have : ∑ j ∈ S, w j * (y j - v) = 0 := by simpa [S, Finset.sum_filter] using hlev
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    field_simp [hW.ne']
    linarith
  choose qw hqw using hwQ
  choose qy hqy using hyQ
  refine ⟨(∑ j ∈ S, qw j * qy j) / (∑ j ∈ S, qw j), ?_⟩
  rw [hsum_eq]
  push_cast
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [hqw j, hqy j]
  · rw [hqw j]

/-! ## Summation by parts and PAVA convex/KL/Euclidean contraction -/

/-- Summation by parts inequality: if `r` is monotone, `∑ a = 0`, and all prefix
sums of `a` are nonnegative, then `∑ rᵢ aᵢ ≤ 0`. -/
theorem sum_mul_nonpos_of_monotone_of_prefix_nonneg {m : ℕ} {r a : Fin m → ℝ}
    (hr : Monotone r) (htot : ∑ i : Fin m, a i = 0)
    (hpref : ∀ k : Fin m, 0 ≤ ∑ i : Fin m, if i.val ≤ k.val then a i else 0) :
    ∑ i : Fin m, r i * a i ≤ 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let p : Fin m → ℝ := fun k ↦ ∑ i : Fin m, if i.val ≤ k.val then a i else 0
    have ha_rec : ∀ i : Fin m, a i =
        p i - (if h : 0 < i.val then p ⟨i.val - 1, by omega⟩ else 0) := by
      intro i
      by_cases hpos : 0 < i.val
      · simp only [hpos, ↓reduceDIte, p, ← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin m,
            (if j.val ≤ i.val then a j else 0) -
              (if j.val ≤ i.val - 1 then a j else 0) = if j = i then a j else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            have hnle : ¬ j.val ≤ j.val - 1 := by omega
            simp only [le_refl, ↓reduceIte, hnle, sub_zero]
          · have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            split_ifs with h1 h2 <;> [ring; omega; omega; ring]
        simp_rw [hterm]; simp
      · simp only [hpos, ↓reduceDIte, sub_zero, p]
        have hterm : ∀ j : Fin m,
            (if j.val ≤ i.val then a j else 0) = if j = i then a j else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp
          · have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            split_ifs with h1 <;> [omega; rfl]
        simp_rw [hterm]; simp
    let m' := m - 1
    have hm_eq : m = m' + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hsbp : ∑ i : Fin m, r i * a i =
        r ⟨m', by omega⟩ * p ⟨m', by omega⟩ -
          ∑ k : Fin m', (r ⟨k.val + 1, by omega⟩ - r ⟨k.val, by omega⟩) *
            p ⟨k.val, by omega⟩ := by
      conv_lhs =>
        arg 2; ext i; rw [ha_rec i, mul_sub]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin m, r i * p i) =
          r ⟨m', by omega⟩ * p ⟨m', by omega⟩ +
            ∑ k : Fin m', r ⟨k.val, by omega⟩ * p ⟨k.val, by omega⟩ := by
        let e : Fin (m' + 1) ≃ Fin m := finCongr hm_eq.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        have hlast_e : e (Fin.last m') = ⟨m', by omega⟩ := Fin.ext (by simp [e, Fin.last])
        have hcast_e : ∀ k : Fin m', e k.castSucc = ⟨k.val, by omega⟩ := fun k ↦
          Fin.ext (by simp [e])
        simp_rw [hlast_e, hcast_e]
        ring
      have h2 : (∑ i : Fin m,
          r i * if h : 0 < i.val then p ⟨i.val - 1, by omega⟩ else 0) =
          ∑ k : Fin m', r ⟨k.val + 1, by omega⟩ * p ⟨k.val, by omega⟩ := by
        let e : Fin (m' + 1) ≃ Fin m := finCongr hm_eq.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        have h0 : ¬ 0 < (e 0).val := by simp [e]
        have hsucc : ∀ k : Fin m', e k.succ = ⟨k.val + 1, by omega⟩ := fun k ↦
          Fin.ext (by simp [e])
        simp only [h0, ↓reduceDIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsucc k, dite_eq_left (Nat.succ_pos k.val)]
        simp only [Nat.add_sub_cancel]
      rw [h1, h2]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hp_last : p ⟨m', by omega⟩ = 0 := by
      unfold p
      have hterm : ∀ i : Fin m, (if i.val ≤ m' then a i else 0) = a i := fun i ↦ by
        simp [show i.val ≤ m' by omega]
      simp_rw [hterm]
      exact htot
    rw [hsbp, hp_last, mul_zero, zero_sub]
    refine neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ ?_)
    have hdiff : 0 ≤ r ⟨k.val + 1, by omega⟩ - r ⟨k.val, by omega⟩ :=
      sub_nonneg.mpr (hr (show (⟨k.val, by omega⟩ : Fin m) ≤ ⟨k.val + 1, by omega⟩ by
        simp [Fin.le_def]))
    exact mul_nonneg hdiff (hpref ⟨k.val, by omega⟩)

/-- Jensen contraction on level sets: for any convex function `f` on `s`,
weighted pooling decreases `∑ wᵢ f(Vᵢ)`. -/
theorem pava_convex_contraction {m : ℕ} {w y : Fin m → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, y i ∈ s) (hf : ConvexOn ℝ s f) :
    ∑ i : Fin m, w i * f (pavaFun w y i) ≤ ∑ i : Fin m, w i * f (y i) := by
  classical
  let vals : Finset ℝ := Finset.univ.image (pavaFun w y)
  have hpart_lhs : ∑ i : Fin m, w i * f (pavaFun w y i) =
      ∑ v ∈ vals, ∑ i ∈ Finset.univ.filter (fun j ↦ pavaFun w y j = v), w i * f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pavaFun w y)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi
    rw [hi.2]
  have hpart_rhs : ∑ i : Fin m, w i * f (y i) =
      ∑ v ∈ vals, ∑ i ∈ Finset.univ.filter (fun j ↦ pavaFun w y j = v), w i * f (y i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pavaFun w y)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  rw [hpart_lhs, hpart_rhs]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  let S := Finset.univ.filter (fun j : Fin m ↦ pavaFun w y j = v)
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hv
  have hSne : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
  have hW : 0 < ∑ i ∈ S, w i := Finset.sum_pos (fun i _ ↦ hw i) hSne
  have hlev : ∑ i ∈ S, w i * (y i - v) = 0 := by
    simpa [S, Finset.sum_filter] using pavaFun_level_sum_zero (w := w) (y := y) hw v
  have hmean : ∑ i ∈ S, (w i / ∑ j ∈ S, w j) * y i = v := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    have : ∑ i ∈ S, w i * y i = (∑ i ∈ S, w i) * v := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hlev
      linarith
    rw [this]
    field_simp [hW.ne']
  have hjensen := hf.map_sum_le (t := S) (w := fun i ↦ w i / ∑ j ∈ S, w j) (p := y)
    (fun i _ ↦ div_nonneg (hw i).le hW.le)
    (by rw [← Finset.sum_div, div_self hW.ne'])
    (fun i _ ↦ hy i)
  simp only [smul_eq_mul] at hjensen
  rw [hmean] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hW.le
  rw [Finset.mul_sum] at hmul
  calc
    ∑ i ∈ S, w i * f v = (∑ i ∈ S, w i) * f v := by rw [← Finset.sum_mul]
    _ ≤ ∑ i ∈ S, (∑ j ∈ S, w j) * ((w i / ∑ j ∈ S, w j) * f (y i)) := hmul
    _ = ∑ i ∈ S, w i * f (y i) := Finset.sum_congr rfl fun i _ ↦ by
        field_simp [hW.ne']

/-- Weighted Euclidean PAVA contraction: for any monotone target `r`,
`∑ wᵢ (pava(y)ᵢ - rᵢ)² ≤ ∑ wᵢ (yᵢ - rᵢ)²`. -/
theorem pava_sq_contraction {m : ℕ} {w y r : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hr : Monotone r) :
    ∑ i : Fin m, w i * (pavaFun w y i - r i) ^ 2 ≤
      ∑ i : Fin m, w i * (y i - r i) ^ 2 := by
  have hsq_conv : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
  have hsq : ∑ i : Fin m, w i * (pavaFun w y i) ^ 2 ≤ ∑ i : Fin m, w i * (y i) ^ 2 :=
    pava_convex_contraction (s := univ) (f := fun x ↦ x ^ 2) hw (fun _ ↦ mem_univ _) hsq_conv
  have hlin : ∑ i : Fin m, r i * (w i * (y i - pavaFun w y i)) ≤ 0 :=
    sum_mul_nonpos_of_monotone_of_prefix_nonneg hr
      (pavaFun_total_zero hw) (pavaFun_prefix_nonneg hw)
  have hdiff : (∑ i : Fin m, w i * (pavaFun w y i - r i) ^ 2) -
      (∑ i : Fin m, w i * (y i - r i) ^ 2) =
      ((∑ i : Fin m, w i * (pavaFun w y i) ^ 2) - (∑ i : Fin m, w i * (y i) ^ 2)) +
        2 * ∑ i : Fin m, r i * (w i * (y i - pavaFun w y i)) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Convexity of `binNegEntropy` on `[0, 1]`. -/
theorem convexOn_binNegEntropy : ConvexOn ℝ (Icc (0 : ℝ) 1) binNegEntropy := by
  refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h := binNegEntropy_convex_strong hu.1 hu.2 hv.1 hv.2 hb (by linarith)
  have ha' : a = 1 - b := by linarith
  subst ha'
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg hb (sub_nonneg.mpr (show b ≤ 1 by linarith)), sq_nonneg (u - v)]

/-- **Q-02 (weighted Bernoulli KL PAVA contraction).** For any positive weights
`w`, any input probabilities `u ∈ [0, 1]`, and any monotone reference logits `r`,
weighted probability PAVA strictly preserves `[0, 1]` monotonicity and contracts
weighted Bernoulli KL divergence toward `sigmoid ∘ r`. -/
theorem pava_divergence_contraction {m : ℕ} {w u r : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hr : Monotone r) :
    ∑ i : Fin m, w i *
        BernoulliQuantization.divergence (pavaFun w u i) (Real.sigmoid (r i)) ≤
      ∑ i : Fin m, w i *
        BernoulliQuantization.divergence (u i) (Real.sigmoid (r i)) := by
  have hent := pava_convex_contraction (s := Icc (0 : ℝ) 1) (f := binNegEntropy)
    hw hu convexOn_binNegEntropy
  have hlin : ∑ i : Fin m, r i * (w i * (u i - pavaFun w u i)) ≤ 0 :=
    sum_mul_nonpos_of_monotone_of_prefix_nonneg hr
      (pavaFun_total_zero hw) (pavaFun_prefix_nonneg hw)
  have hdiff :
      (∑ i : Fin m, w i *
          BernoulliQuantization.divergence (pavaFun w u i) (Real.sigmoid (r i))) -
        (∑ i : Fin m, w i *
          BernoulliQuantization.divergence (u i) (Real.sigmoid (r i))) =
      ((∑ i : Fin m, w i * binNegEntropy (pavaFun w u i)) -
        (∑ i : Fin m, w i * binNegEntropy (u i))) +
        ∑ i : Fin m, r i * (w i * (u i - pavaFun w u i)) := by
    simp only [← binBregman_eq_divergence, binBregman_sigmoid_eq,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-! ## Exact ordered-simplex variational bridge (O-01) and unconditional O-02 -/

/-- Simplex vector constructed from monotone logits `q : Fin m → ℝ`. -/
noncomputable def probFromLogits {m : ℕ} (q : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  (if h : j.val < m then Real.sigmoid (q ⟨j.val, h⟩) else 1) -
    (if h : 0 < j.val then Real.sigmoid (q ⟨j.val - 1, by omega⟩) else 0)

/-- `probFromLogits q` lies in the probability simplex whenever `q` is monotone. -/
theorem probFromLogits_mem_simplex {m : ℕ} {q : Fin m → ℝ} (hq : Monotone q) :
    probFromLogits q ∈ simplex (Fin (m + 1)) := by
  constructor
  · intro j
    unfold probFromLogits
    by_cases hlt : j.val < m
    · by_cases hpos : 0 < j.val
      · simp only [hlt, hpos, ↓reduceDIte]
        exact sub_nonneg.mpr (Real.sigmoid_strictMono.monotone
          (hq (show (⟨j.val - 1, by omega⟩ : Fin m) ≤ ⟨j.val, hlt⟩ by
            simp [Fin.le_def])))
      · simp only [hlt, hpos, ↓reduceDIte, sub_zero]
        exact (Real.sigmoid_pos _).le
    · by_cases hpos : 0 < j.val
      · simp only [hlt, hpos, ↓reduceDIte]
        exact sub_nonneg.mpr (Real.sigmoid_le_one _)
      · simp [hlt, hpos]
  · unfold probFromLogits
    have h1 : (∑ j : Fin (m + 1), if h : j.val < m then Real.sigmoid (q ⟨j.val, h⟩) else 1) =
        (∑ i : Fin m, Real.sigmoid (q i)) + 1 := by
      rw [Fin.sum_univ_castSucc]; simp
    have h2 : (∑ j : Fin (m + 1),
        if h : 0 < j.val then Real.sigmoid (q ⟨j.val - 1, by omega⟩) else 0) =
        ∑ i : Fin m, Real.sigmoid (q i) := by
      rw [Fin.sum_univ_succ]; simp
    rw [Finset.sum_sub_distrib, h1, h2]
    ring

/-- The cumulative probabilities of `probFromLogits q` are `sigmoid ∘ q`. -/
theorem cumProb_probFromLogits {m : ℕ} (q : Fin m → ℝ) :
    cumProb (probFromLogits q) = fun i ↦ Real.sigmoid (q i) := by
  let w : Fin (m + 1) → ℝ := fun j ↦ probFromLogits q j - if j = Fin.last m then 1 else 0
  have hw_eq : w = diffFromCum (fun i ↦ Real.sigmoid (q i)) := by
    funext j
    simp only [w, probFromLogits, diffFromCum]
    by_cases hlt : j.val < m
    · have hne : j ≠ Fin.last m := fun h ↦ by
        have : j.val = m := by simpa [Fin.last] using congrArg Fin.val h
        omega
      simp [hlt, hne]
    · have heq : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      simp [heq]
  funext i
  have hcw : cumProb w i = Real.sigmoid (q i) := by
    rw [hw_eq]
    exact cumProb_diffFromCum (fun i ↦ Real.sigmoid (q i)) i
  rw [← hcw]
  simp only [cumProb, w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2
  · subst h2; exact absurd h1 (not_le_of_gt i.isLt)
  · ring
  · rfl

/-- Optimal pooled logits for scores `t : Fin (m + 1) → ℝ` and gaps `d : Fin m → ℝ`. -/
noncomputable def pavaOptLogit {m : ℕ} (d : Fin m → ℝ) (t : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  pavaFun d (fun i ↦ (t i.castSucc - t i.succ) / d i)

/-- Optimal cumulative probabilities `P*ᵢ = σ(r*ᵢ)`. -/
noncomputable def pavaOptCum {m : ℕ} (d : Fin m → ℝ) (t : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i ↦ Real.sigmoid (pavaOptLogit d t i)

/-- Optimal simplex vector `p*` recovered from `P*` with endpoints `0` and `1`. -/
noncomputable def pavaOptProb {m : ℕ} (d : Fin m → ℝ) (t : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  probFromLogits (pavaOptLogit d t)

/-- The optimal PAVA distribution lies in the probability simplex. -/
theorem pavaOptProb_mem_simplex {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (t : Fin (m + 1) → ℝ) :
    pavaOptProb d t ∈ simplex (Fin (m + 1)) :=
  probFromLogits_mem_simplex (pavaFun_monotone hd)

/-- The cumulative probabilities of `pavaOptProb d t` equal `pavaOptCum d t`. -/
theorem cumProb_pavaOptProb {m : ℕ} (d : Fin m → ℝ) (t : Fin (m + 1) → ℝ) :
    cumProb (pavaOptProb d t) = pavaOptCum d t :=
  cumProb_probFromLogits (pavaOptLogit d t)

/-- The ordered-simplex spectral potential `Fₓ(t) = tₘ + ∑ᵢ dᵢ log(1 + exp r*ᵢ)`. -/
noncomputable def orderedPotential {m : ℕ} (d : Fin m → ℝ) (t : Fin (m + 1) → ℝ) : ℝ :=
  t (Fin.last m) + ∑ i : Fin m, d i * logPartition (pavaOptLogit d t i)

/-- **O-01 (exact variational identity with Bregman slack).** For every `p ∈ Δ_{m+1}`,
`orderedPotential d t - (t · p - R(p)) ≥ D_R(p, p*)`. -/
theorem orderedPotential_sub_ge_bregman {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (t : Fin (m + 1) → ℝ) {p : Fin (m + 1) → ℝ} (hp : p ∈ simplex (Fin (m + 1))) :
    cumEntropyBregman d p (pavaOptProb d t) ≤
      orderedPotential d t - (∑ j, t j * p j - cumEntropy d p) := by
  let a : Fin m → ℝ := fun i ↦ d i * ((t i.castSucc - t i.succ) / d i - pavaOptLogit d t i)
  have hsbp : ∑ j : Fin (m + 1), t j * p j =
      t (Fin.last m) + ∑ i : Fin m, (t i.castSucc - t i.succ) * cumProb p i :=
    sum_mul_eq_last_add_cumProb t p hp.2
  have hmonoP : Monotone (cumProb p) := monotone_cumProb hp.1
  have hres : ∑ i : Fin m, cumProb p i * a i ≤ 0 :=
    sum_mul_nonpos_of_monotone_of_prefix_nonneg hmonoP
      (pavaFun_total_zero hd) (pavaFun_prefix_nonneg hd)
  have hdiff : orderedPotential d t - (∑ j, t j * p j - cumEntropy d p) =
      cumEntropyBregman d p (pavaOptProb d t) - ∑ i : Fin m, cumProb p i * a i := by
    rw [hsbp]
    unfold orderedPotential cumEntropy cumEntropyBregman
    rw [cumProb_pavaOptProb]
    have hterm : ∀ i : Fin m,
        d i * logPartition (pavaOptLogit d t i) - (t i.castSucc - t i.succ) * cumProb p i +
          d i * binNegEntropy (cumProb p i) =
        d i * binBregman (cumProb p i) (pavaOptCum d t i) - cumProb p i * a i := by
      intro i
      rw [pavaOptCum, binBregman_sigmoid_eq]
      dsimp [a]
      field_simp [(hd i).ne']
      ring
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl fun i _ ↦ hterm i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    linarith
  linarith

/-- **O-01 (exact variational maximum).** `orderedPotential d t` is the exact
maximum of `t · p - cumEntropy d p` over the simplex, attained by `pavaOptProb d t`. -/
theorem orderedPotential_eq_at_opt {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (t : Fin (m + 1) → ℝ) :
    ∑ j, t j * pavaOptProb d t j - cumEntropy d (pavaOptProb d t) =
      orderedPotential d t := by
  let a : Fin m → ℝ := fun i ↦ d i * ((t i.castSucc - t i.succ) / d i - pavaOptLogit d t i)
  have hopt_mem := pavaOptProb_mem_simplex hd t
  have hsbp := sum_mul_eq_last_add_cumProb t (pavaOptProb d t) hopt_mem.2
  have hres_zero : ∑ i : Fin m, pavaOptCum d t i * a i = 0 := by
    classical
    let vals : Finset ℝ := Finset.univ.image (pavaOptLogit d t)
    rw [← Finset.sum_fiberwise_of_maps_to (g := pavaOptLogit d t)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ.filter (fun j ↦ pavaOptLogit d t j = v),
        pavaOptCum d t i * a i =
        Real.sigmoid v *
          ∑ i ∈ Finset.univ.filter (fun j ↦ pavaOptLogit d t j = v),
            d i * ((t i.castSucc - t i.succ) / d i - v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter] at hi
      simp [pavaOptCum, a, hi.2]
    rw [hconst]
    have hz : ∑ i ∈ Finset.univ.filter (fun j ↦ pavaOptLogit d t j = v),
        d i * ((t i.castSucc - t i.succ) / d i - v) = 0 := by
      have hlev := pavaFun_level_sum_zero (w := d)
        (y := fun i ↦ (t i.castSucc - t i.succ) / d i) hd v
      rw [Finset.sum_filter]
      exact hlev
    rw [hz, mul_zero]
  rw [hsbp]
  unfold orderedPotential cumEntropy
  rw [cumProb_pavaOptProb]
  have hzero_breg : ∀ i : Fin m,
      binNegEntropy (pavaOptCum d t i) =
        pavaOptLogit d t i * pavaOptCum d t i - logPartition (pavaOptLogit d t i) := by
    intro i
    have h := binBregman_sigmoid_eq (pavaOptCum d t i) (pavaOptLogit d t i)
    have hself : binBregman (pavaOptCum d t i) (Real.sigmoid (pavaOptLogit d t i)) = 0 := by
      simp [pavaOptCum, binBregman]
    linarith
  have hlin : ∑ i : Fin m, (t i.castSucc - t i.succ) * pavaOptCum d t i =
      ∑ i : Fin m, d i * pavaOptLogit d t i * pavaOptCum d t i := by
    have : ∑ i : Fin m, pavaOptCum d t i * a i =
        (∑ i : Fin m, (t i.castSucc - t i.succ) * pavaOptCum d t i) -
          ∑ i : Fin m, d i * pavaOptLogit d t i * pavaOptCum d t i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a]; field_simp [(hd i).ne']
    linarith
  have hent : ∑ i : Fin m, d i * binNegEntropy (pavaOptCum d t i) =
      (∑ i : Fin m, d i * pavaOptLogit d t i * pavaOptCum d t i) -
        ∑ i : Fin m, d i * logPartition (pavaOptLogit d t i) := by
    simp only [hzero_breg, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [hlin, hent]
  ring

/-- Upper bound half of the variational identity: `t · p - R(p) ≤ orderedPotential d t`. -/
theorem sum_mul_sub_cumEntropy_le_orderedPotential {m : ℕ} {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) (t : Fin (m + 1) → ℝ) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplex (Fin (m + 1))) :
    ∑ j, t j * p j - cumEntropy d p ≤ orderedPotential d t := by
  have hb := orderedPotential_sub_ge_bregman hd t hp
  have hnn : 0 ≤ cumEntropyBregman d p (pavaOptProb d t) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hc := cumProb_mem_Icc hp i
      have h2 := two_mul_sq_le_binBregman hc.1 hc.2
        (Real.sigmoid_pos (pavaOptLogit d t i)) (Real.sigmoid_lt_one (pavaOptLogit d t i))
      rw [cumProb_pavaOptProb, pavaOptCum]
      exact mul_nonneg (hd i).le (le_trans (by positivity) h2)
  linarith

/-- **O-02 (unconditional).** Discharging the repair inequality of
`orderedProx_logit_error_le` directly with `pavaFun`. -/
theorem orderedProx_logit_error_le_pava {m : ℕ}
    (weight truth rounded : Fin m → ℝ) (bits : Fin m → ℕ)
    (hw : ∀ i, 0 < weight i) (htruth : Monotone truth)
    (hround : ∀ i, |rounded i - truth i| ≤ bitScale (bits i) / 2) :
    (∑ i, weight i * logitGap (truth i) (pavaFun weight rounded i)) ≤
      (∑ i, weight i * bitScale (bits i) ^ 2) / 32 :=
  orderedProx_logit_error_le weight truth rounded (pavaFun weight rounded) bits
    (fun i ↦ (hw i).le) hround (pava_sq_contraction hw htruth)

/-! ## Cumulative-entropy / PAVA FTRL specialization and precision bound (O-05) -/

/-- Spatial loss energy `E(g) = ∑ᵢ (gᵢ₊₁ - gᵢ)² / dᵢ`. -/
noncomputable def spatialEnergy {m : ℕ} (d : Fin m → ℝ) (g : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, (g i.succ - g i.castSucc) ^ 2 / d i

/-- Cumulative losses `∑_{s < t} gₛ`. -/
def cumLoss {m : ℕ} (g : ℕ → Fin (m + 1) → ℝ) (t : ℕ) (j : Fin (m + 1)) : ℝ :=
  ∑ s ∈ Finset.range t, g s j

/-- The exact CPE-FTRL policy at round `t` with step size `η`. -/
noncomputable def ftrlAction {m : ℕ} (d : Fin m → ℝ) (η : ℝ)
    (g : ℕ → Fin (m + 1) → ℝ) (t : ℕ) : Fin (m + 1) → ℝ :=
  pavaOptProb d (fun j ↦ -η * cumLoss g t j)

/-- One-step FTRL stability inequality in cumulative coordinates:
`Φ(G - η g) - Φ(G) + η ⟨g, p*⟩ ≤ η² E(g) / 8`. -/
theorem ordered_ftrl_step {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (η : ℝ) (G g : Fin (m + 1) → ℝ) :
    orderedPotential d (fun j ↦ G j - η * g j) - orderedPotential d G +
      η * ∑ j, g j * pavaOptProb d G j ≤ η ^ 2 / 8 * spatialEnergy d g := by
  let p := pavaOptProb d G
  let p' := pavaOptProb d (fun j ↦ G j - η * g j)
  have hp_mem : p ∈ simplex (Fin (m + 1)) := pavaOptProb_mem_simplex hd G
  have hp'_mem : p' ∈ simplex (Fin (m + 1)) := pavaOptProb_mem_simplex hd (fun j ↦ G j - η * g j)
  have h1 : ∑ j, (G j - η * g j) * p' j - cumEntropy d p' =
      orderedPotential d (fun j ↦ G j - η * g j) :=
    orderedPotential_eq_at_opt hd (fun j ↦ G j - η * g j)
  have h2 : ∑ j, G j * p j - cumEntropy d p = orderedPotential d G :=
    orderedPotential_eq_at_opt hd G
  have h3 : cumEntropyBregman d p' p ≤
      orderedPotential d G - (∑ j, G j * p' j - cumEntropy d p') :=
    orderedPotential_sub_ge_bregman hd G hp'_mem
  have hlin : (∑ j, (G j - η * g j) * p' j) - (∑ j, G j * p' j) + η * ∑ j, g j * p j =
      η * ∑ j, g j * (p j - p' j) := by
    simp only [sub_mul, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsbp : ∑ j, g j * (p j - p' j) =
      ∑ i : Fin m, (g i.castSucc - g i.succ) * (cumProb p i - cumProb p' i) := by
    have hzero : ∑ j, (p j - p' j) = 0 := by
      rw [Finset.sum_sub_distrib, hp_mem.2, hp'_mem.2, sub_self]
    have hrec : diffFromCum (fun i ↦ cumProb p i - cumProb p' i) = fun j ↦ p j - p' j := by
      have hsub : (fun i ↦ cumProb p i - cumProb p' i) = cumProb (p - p') :=
        funext fun i ↦ (cumProb_sub p p' i).symm
      rw [hsub]
      exact diffFromCum_cumProb hzero
    calc
      ∑ j, g j * (p j - p' j)
        = ∑ j, g j * diffFromCum (fun i ↦ cumProb p i - cumProb p' i) j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hrec]
      _ = ∑ i : Fin m, (g i.castSucc - g i.succ) * (cumProb p i - cumProb p' i) :=
            sum_mul_diffFromCum g _
  have hbreg_lb : 2 * ∑ i : Fin m, d i * (cumProb p i - cumProb p' i) ^ 2 ≤
      cumEntropyBregman d p' p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc := cumProb_mem_Icc hp'_mem i
    have hcp : cumProb p i = Real.sigmoid (pavaOptLogit d G i) :=
      congrFun (cumProb_pavaOptProb d G) i
    have h := two_mul_sq_le_binBregman hc.1 hc.2
      (hcp ▸ Real.sigmoid_pos (pavaOptLogit d G i))
      (hcp ▸ Real.sigmoid_lt_one (pavaOptLogit d G i))
    have hsq : (cumProb p' i - cumProb p i) ^ 2 = (cumProb p i - cumProb p' i) ^ 2 := by ring
    rw [hsq] at h
    have hm := mul_le_mul_of_nonneg_left h (hd i).le
    linarith
  have hquad : η * ∑ i : Fin m, (g i.castSucc - g i.succ) * (cumProb p i - cumProb p' i) -
      2 * ∑ i : Fin m, d i * (cumProb p i - cumProb p' i) ^ 2 ≤
      η ^ 2 / 8 * spatialEnergy d g := by
    unfold spatialEnergy
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : 0 < d i := hd i
    have hsq : 0 ≤ (η * (g i.castSucc - g i.succ) -
        4 * d i * (cumProb p i - cumProb p' i)) ^ 2 := sq_nonneg _
    rw [show (g i.succ - g i.castSucc) ^ 2 = (g i.castSucc - g i.succ) ^ 2 by ring]
    rw [show η ^ 2 / 8 * ((g i.castSucc - g i.succ) ^ 2 / d i) =
      (η ^ 2 * (g i.castSucc - g i.succ) ^ 2) / (8 * d i) by ring]
    rw [le_div_iff₀ (by positivity : 0 < 8 * d i)]
    nlinarith
  have hmul_sbp : η * ∑ j, g j * (p j - p' j) =
      η * ∑ i : Fin m, (g i.castSucc - g i.succ) * (cumProb p i - cumProb p' i) :=
    congrArg (η * ·) hsbp
  change orderedPotential d (fun j ↦ G j - η * g j) - orderedPotential d G +
    η * ∑ j, g j * p j ≤ _
  linarith [h1, h3, hlin, hmul_sbp, hbreg_lb, hquad]

/-- Value of `orderedPotential` at zero scores equals `S log 2`. -/
theorem orderedPotential_zero {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    orderedPotential d 0 = (∑ i : Fin m, d i) * Real.log 2 := by
  have hz : pavaOptLogit d 0 = 0 := by
    funext i
    have hmem := pavaFun_mem_Icc (w := d) (y := fun _ : Fin m ↦ (0 : ℝ))
      (a := 0) (b := 0) hd (fun _ ↦ ⟨le_rfl, le_rfl⟩) i
    have hraw : (fun i : Fin m ↦ ((0 : Fin (m + 1) → ℝ) i.castSucc -
        (0 : Fin (m + 1) → ℝ) i.succ) / d i) = fun _ ↦ 0 := by funext j; simp
    change pavaFun d (fun i ↦ ((0 : Fin (m + 1) → ℝ) i.castSucc -
      (0 : Fin (m + 1) → ℝ) i.succ) / d i) i = 0
    rw [hraw]
    exact le_antisymm hmem.2 hmem.1
  unfold orderedPotential
  rw [hz, Finset.sum_mul]
  simp only [Pi.zero_apply, zero_add, logPartition, Real.exp_zero]
  norm_num

/-- **O-05 (exact FTRL regret bound).** For arbitrary finite grid `m`, arbitrary
horizon `T`, arbitrary step size `η > 0`, arbitrary positive spacings `d`,
arbitrary losses `g`, and every comparator `u ∈ Δ_{m+1}`:
`∑_{t<T} ⟨gₜ, pₜ - u⟩ ≤ S log 2 / η + η / 8 ∑_{t<T} E(gₜ)`. -/
theorem ordered_ftrl_regret_le {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {η : ℝ} (hη : 0 < η) (g : ℕ → Fin (m + 1) → ℝ) (T : ℕ)
    {u : Fin (m + 1) → ℝ} (hu : u ∈ simplex (Fin (m + 1))) :
    (∑ t ∈ Finset.range T, (∑ j, g t j * ftrlAction d η g t j - ∑ j, g t j * u j)) ≤
      (∑ i : Fin m, d i) * Real.log 2 / η +
        η / 8 * ∑ t ∈ Finset.range T, spatialEnergy d (g t) := by
  have htel : orderedPotential d (fun j ↦ -η * cumLoss g T j) - orderedPotential d 0 +
      η * ∑ t ∈ Finset.range T, ∑ j, g t j * ftrlAction d η g t j ≤
      η ^ 2 / 8 * ∑ t ∈ Finset.range T, spatialEnergy d (g t) := by
    induction T with
    | zero =>
      have hz : (fun j : Fin (m + 1) ↦ -η * cumLoss g 0 j) = 0 := by
        funext j; simp [cumLoss]
      rw [hz]; simp
    | succ T ih =>
      have hstep := ordered_ftrl_step hd η (fun j ↦ -η * cumLoss g T j) (g T)
      have heq : (fun j ↦ -η * cumLoss g T j - η * g T j) =
          fun j ↦ -η * cumLoss g (T + 1) j := by
        funext j; simp [cumLoss, Finset.sum_range_succ]; ring
      rw [heq] at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change orderedPotential d (fun j ↦ -η * cumLoss g (T + 1) j) - orderedPotential d 0 +
        η * ((∑ t ∈ Finset.range T, ∑ j, g t j * ftrlAction d η g t j) +
          ∑ j, g T j * pavaOptProb d (fun j ↦ -η * cumLoss g T j) j) ≤
        η ^ 2 / 8 * ((∑ t ∈ Finset.range T, spatialEnergy d (g t)) + spatialEnergy d (g T))
      linarith
  have hcomp : -η * ∑ t ∈ Finset.range T, ∑ j, g t j * u j ≤
      orderedPotential d (fun j ↦ -η * cumLoss g T j) := by
    have hvar := sum_mul_sub_cumEntropy_le_orderedPotential hd
      (fun j ↦ -η * cumLoss g T j) hu
    have hR : cumEntropy d u ≤ 0 := (cumEntropy_mem_Icc (fun i ↦ (hd i).le) hu).2
    have hswap : ∑ j, (-η * cumLoss g T j) * u j =
        -η * ∑ t ∈ Finset.range T, ∑ j, g t j * u j := by
      simp only [cumLoss, mul_assoc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    linarith
  rw [orderedPotential_zero hd] at htel
  have hcomb : η * (∑ t ∈ Finset.range T,
      (∑ j, g t j * ftrlAction d η g t j - ∑ j, g t j * u j)) ≤
      (∑ i : Fin m, d i) * Real.log 2 +
        η ^ 2 / 8 * ∑ t ∈ Finset.range T, spatialEnergy d (g t) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hdiv : (∑ t ∈ Finset.range T,
      (∑ j, g t j * ftrlAction d η g t j - ∑ j, g t j * u j)) ≤
      ((∑ i : Fin m, d i) * Real.log 2 +
        η ^ 2 / 8 * ∑ t ∈ Finset.range T, spatialEnergy d (g t)) / η :=
    (le_div_iff₀ hη).mpr (by linarith)
  refine hdiv.trans_eq ?_
  field_simp [hη.ne']

/-- Spatial energy of a spatially `L`-Lipschitz loss is at most `L² S`. -/
theorem spatialEnergy_le_of_lipschitz {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {g : Fin (m + 1) → ℝ} {L : ℝ}
    (hlip : ∀ i : Fin m, |g i.succ - g i.castSucc| ≤ L * d i) :
    spatialEnergy d g ≤ L ^ 2 * ∑ i : Fin m, d i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs := hlip i
  have hsq : (g i.succ - g i.castSucc) ^ 2 ≤ (L * d i) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) habs
    nlinarith [sq_abs (g i.succ - g i.castSucc)]
  rw [div_le_iff₀ (hd i)]
  nlinarith

/-- **O-05 (Lipschitz FTRL bound).** For spatially `L`-Lipschitz losses,
`Regret_T ≤ S log 2 / η + η L² S T / 8`. -/
theorem ordered_ftrl_lipschitz_regret_le {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {η L : ℝ} (hη : 0 < η) (g : ℕ → Fin (m + 1) → ℝ) (T : ℕ)
    (hlip : ∀ t < T, ∀ i : Fin m, |g t i.succ - g t i.castSucc| ≤ L * d i)
    {u : Fin (m + 1) → ℝ} (hu : u ∈ simplex (Fin (m + 1))) :
    (∑ t ∈ Finset.range T, (∑ j, g t j * ftrlAction d η g t j - ∑ j, g t j * u j)) ≤
      (∑ i : Fin m, d i) * Real.log 2 / η +
        η / 8 * (L ^ 2 * (∑ i : Fin m, d i) * (T : ℝ)) := by
  have hbase := ordered_ftrl_regret_le hd hη g T hu
  have hsumE : ∑ t ∈ Finset.range T, spatialEnergy d (g t) ≤
      L ^ 2 * (∑ i : Fin m, d i) * (T : ℝ) := by
    calc
      ∑ t ∈ Finset.range T, spatialEnergy d (g t)
        ≤ ∑ _t ∈ Finset.range T, (L ^ 2 * ∑ i : Fin m, d i) :=
          Finset.sum_le_sum fun t ht ↦
            spatialEnergy_le_of_lipschitz hd (hlip t (Finset.mem_range.mp ht))
      _ = L ^ 2 * (∑ i : Fin m, d i) * (T : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  nlinarith

/-- **O-05 (optimal tuned rate).** Choosing `η = 2 / L * √(2 log 2 / T)` gives
`Regret_T ≤ L S √(T log 2 / 2)`. -/
theorem ordered_ftrl_lipschitz_optimal_rate {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T) (g : ℕ → Fin (m + 1) → ℝ)
    (hlip : ∀ t < T, ∀ i : Fin m, |g t i.succ - g t i.castSucc| ≤ L * d i)
    {u : Fin (m + 1) → ℝ} (hu : u ∈ simplex (Fin (m + 1))) :
    let η := 2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ))
    (∑ t ∈ Finset.range T, (∑ j, g t j * ftrlAction d η g t j - ∑ j, g t j * u j)) ≤
      L * (∑ i : Fin m, d i) * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let η : ℝ := 2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ))
  have hη : 0 < η := by positivity
  have hbase := ordered_ftrl_lipschitz_regret_le hd hη g T hlip hu
  refine hbase.trans_eq ?_
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt (2 * Real.log 2 / (T : ℝ)) * (T : ℝ) =
      2 * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
    have hr : Real.sqrt (2 * Real.log 2 / (T : ℝ)) =
        Real.sqrt (2 * Real.log 2) / Real.sqrt T := Real.sqrt_div (by positivity) _
    rw [hr, div_mul_eq_mul_div,
      show Real.sqrt (2 * Real.log 2) * (T : ℝ) / Real.sqrt T =
        Real.sqrt (2 * Real.log 2) * Real.sqrt T by
          field_simp [(Real.sqrt_pos.mpr hTpos).ne']
          exact (Real.sq_sqrt hTpos.le).symm ▸ by ring,
      ← Real.sqrt_mul (by positivity)]
    have hmul : 2 * Real.sqrt ((T : ℝ) * Real.log 2 / 2) =
        Real.sqrt (4 * ((T : ℝ) * Real.log 2 / 2)) := by
      rw [Real.sqrt_mul (by norm_num), h4]
    rw [hmul]; congr 1; ring
  have hinv : 1 / Real.sqrt (2 * Real.log 2 / (T : ℝ)) * Real.log 2 =
      Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
    have hpos : 0 < Real.sqrt (2 * Real.log 2 / (T : ℝ)) := by positivity
    rw [one_div, inv_mul_eq_div, div_eq_iff hpos.ne', ← Real.sqrt_mul (by positivity)]
    have : Real.sqrt (((T : ℝ) * Real.log 2 / 2) * (2 * Real.log 2 / (T : ℝ))) =
        Real.sqrt (Real.log 2 ^ 2) := by congr 1; field_simp [hTpos.ne']
    rw [this, Real.sqrt_sq hlog.le]
  dsimp [η]
  have ht1 : (∑ i : Fin m, d i) * Real.log 2 /
      (2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ))) =
      L * (∑ i : Fin m, d i) / 2 * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
    have hpos : 0 < Real.sqrt (2 * Real.log 2 / (T : ℝ)) := by positivity
    calc _ = L * (∑ i : Fin m, d i) / 2 *
          (1 / Real.sqrt (2 * Real.log 2 / (T : ℝ)) * Real.log 2) := by
            field_simp [hL.ne', hpos.ne']
      _ = _ := by rw [hinv]
  have ht2 : 2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ)) / 8 *
      (L ^ 2 * (∑ i : Fin m, d i) * (T : ℝ)) =
      L * (∑ i : Fin m, d i) / 2 * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
    calc _ = L * (∑ i : Fin m, d i) / 4 *
          (Real.sqrt (2 * Real.log 2 / (T : ℝ)) * (T : ℝ)) := by field_simp [hL.ne']; ring
      _ = L * (∑ i : Fin m, d i) / 2 * Real.sqrt ((T : ℝ) * Real.log 2 / 2) := by
            rw [hsq]; ring
  rw [ht1, ht2]
  ring

/-- **O-05 (per-round mixed-precision excess loss).** Repaired logits obtained
from mixed-precision rounding (`|rounded i - truth i| ≤ 2⁻ᵇ⁽ⁱ⁾ / 2`) followed by
weighted Euclidean repair add at most `√(E(g) · ∑ dᵢ 4⁻ᵇ⁽ⁱ⁾) / 8` loss. -/
theorem repaired_logit_excess_loss_le {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (g : Fin (m + 1) → ℝ) (truth rounded repaired : Fin m → ℝ) (bits : Fin m → ℕ)
    (hrep_mono : Monotone repaired) (htruth_mono : Monotone truth)
    (hround : ∀ i, |rounded i - truth i| ≤ bitScale (bits i) / 2)
    (hrepair : ∑ i, d i * (repaired i - truth i) ^ 2 ≤
      ∑ i, d i * (rounded i - truth i) ^ 2) :
    ∑ j, g j * (probFromLogits repaired j - probFromLogits truth j) ≤
      Real.sqrt (spatialEnergy d g * ∑ i, d i * bitScale (bits i) ^ 2) / 8 := by
  have hzero : ∑ j, (probFromLogits repaired j - probFromLogits truth j) = 0 := by
    rw [Finset.sum_sub_distrib, (probFromLogits_mem_simplex hrep_mono).2,
      (probFromLogits_mem_simplex htruth_mono).2, sub_self]
  have hsbp : ∑ j, g j * (probFromLogits repaired j - probFromLogits truth j) =
      ∑ i : Fin m, (g i.castSucc - g i.succ) *
        (Real.sigmoid (repaired i) - Real.sigmoid (truth i)) := by
    have hrec : diffFromCum (fun i ↦ Real.sigmoid (repaired i) - Real.sigmoid (truth i)) =
        fun j ↦ probFromLogits repaired j - probFromLogits truth j := by
      have hsub : (fun i ↦ Real.sigmoid (repaired i) - Real.sigmoid (truth i)) =
          cumProb (probFromLogits repaired - probFromLogits truth) := by
        funext i; rw [cumProb_sub, cumProb_probFromLogits, cumProb_probFromLogits]
      rw [hsub]; exact diffFromCum_cumProb hzero
    calc ∑ j, g j * (probFromLogits repaired j - probFromLogits truth j)
        = ∑ j, g j * diffFromCum (fun i ↦ Real.sigmoid (repaired i) - Real.sigmoid (truth i)) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hrec]
      _ = ∑ i : Fin m, (g i.castSucc - g i.succ) *
            (Real.sigmoid (repaired i) - Real.sigmoid (truth i)) := sum_mul_diffFromCum g _
  have hlip : ∑ i : Fin m, (g i.castSucc - g i.succ) *
        (Real.sigmoid (repaired i) - Real.sigmoid (truth i)) ≤
      (1 / 4 : ℝ) * ∑ i : Fin m, |g i.succ - g i.castSucc| * |repaired i - truth i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (g i.castSucc - g i.succ) * (Real.sigmoid (repaired i) - Real.sigmoid (truth i))
        ≤ |(g i.castSucc - g i.succ) * (Real.sigmoid (repaired i) - Real.sigmoid (truth i))| :=
          le_abs_self _
      _ = |g i.succ - g i.castSucc| * |Real.sigmoid (repaired i) - Real.sigmoid (truth i)| := by
          rw [abs_mul, abs_sub_comm (g i.castSucc)]
      _ ≤ |g i.succ - g i.castSucc| * ((1 / 4 : ℝ) * |repaired i - truth i|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h := lipschitzWith_sigmoid_quarter.dist_le_mul (repaired i) (truth i)
          simpa [Real.dist_eq] using h
      _ = (1 / 4 : ℝ) * (|g i.succ - g i.castSucc| * |repaired i - truth i|) := by ring
  have hcs : (∑ i : Fin m, |g i.succ - g i.castSucc| * |repaired i - truth i|) ^ 2 ≤
      spatialEnergy d g * ∑ i : Fin m, d i * (repaired i - truth i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun i ↦ |g i.succ - g i.castSucc| / Real.sqrt (d i))
      (g := fun i ↦ Real.sqrt (d i) * |repaired i - truth i|)
    have hfg : ∀ i : Fin m,
        (|g i.succ - g i.castSucc| / Real.sqrt (d i)) *
          (Real.sqrt (d i) * |repaired i - truth i|) =
          |g i.succ - g i.castSucc| * |repaired i - truth i| := fun i ↦ by
      field_simp [(Real.sqrt_pos.mpr (hd i)).ne']
    have hf : ∀ i : Fin m, (|g i.succ - g i.castSucc| / Real.sqrt (d i)) ^ 2 =
        (g i.succ - g i.castSucc) ^ 2 / d i := fun i ↦ by
      rw [div_pow, sq_abs, Real.sq_sqrt (hd i).le]
    have hg : ∀ i : Fin m, (Real.sqrt (d i) * |repaired i - truth i|) ^ 2 =
        d i * (repaired i - truth i) ^ 2 := fun i ↦ by
      rw [mul_pow, Real.sq_sqrt (hd i).le, sq_abs]
    simpa only [hfg, hf, hg, spatialEnergy] using h
  have hrounded : ∑ i : Fin m, d i * (rounded i - truth i) ^ 2 ≤
      (∑ i : Fin m, d i * bitScale (bits i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq := mul_self_le_mul_self (abs_nonneg (rounded i - truth i)) (hround i)
    have hsq' : (rounded i - truth i) ^ 2 ≤ bitScale (bits i) ^ 2 / 4 := by
      nlinarith [sq_abs (rounded i - truth i)]
    linarith [mul_le_mul_of_nonneg_left hsq' (hd i).le]
  have hE_nn : 0 ≤ spatialEnergy d g :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hd i).le
  have hprod_le : spatialEnergy d g * ∑ i : Fin m, d i * (repaired i - truth i) ^ 2 ≤
      spatialEnergy d g * (∑ i : Fin m, d i * bitScale (bits i) ^ 2) / 4 := by
    linarith [mul_le_mul_of_nonneg_left (hrepair.trans hrounded) hE_nn]
  have hsqrt : ∑ i : Fin m, |g i.succ - g i.castSucc| * |repaired i - truth i| ≤
      Real.sqrt (spatialEnergy d g * ∑ i : Fin m, d i * bitScale (bits i) ^ 2) / 2 := by
    have hr := Real.sqrt_le_sqrt (hcs.trans hprod_le)
    have hpos_lhs : 0 ≤ ∑ i : Fin m, |g i.succ - g i.castSucc| * |repaired i - truth i| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hB_nn : 0 ≤ ∑ i : Fin m, d i * bitScale (bits i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _)
    rw [Real.sqrt_sq hpos_lhs, Real.sqrt_div (mul_nonneg hE_nn hB_nn)] at hr
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at hr
  rw [hsbp]; linarith

/-- Helper: per-round uniform repaired-logit excess loss bound for `L`-Lipschitz losses. -/
private theorem repaired_uniform_excess_sum_le {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {η L : ℝ} (hL : 0 ≤ L) (g : ℕ → Fin (m + 1) → ℝ) (T b : ℕ)
    (rounded : ℕ → Fin m → ℝ)
    (hlip : ∀ t < T, ∀ i : Fin m, |g t i.succ - g t i.castSucc| ≤ L * d i)
    (hround : ∀ t < T, ∀ i : Fin m,
      |rounded t i - pavaOptLogit d (fun j ↦ -η * cumLoss g t j) i| ≤ bitScale b / 2) :
    ∑ t ∈ Finset.range T,
      (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j -
        ∑ j, g t j * ftrlAction d η g t j) ≤
      L * (∑ i : Fin m, d i) * (T : ℝ) * bitScale b / 8 := by
  have hS : 0 ≤ ∑ i : Fin m, d i := Finset.sum_nonneg fun i _ ↦ (hd i).le
  calc _ ≤ ∑ _t ∈ Finset.range T, (L * (∑ i : Fin m, d i) * bitScale b / 8) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht' := Finset.mem_range.mp ht
        let truth := pavaOptLogit d (fun j ↦ -η * cumLoss g t j)
        have hsub : (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j -
            ∑ j, g t j * ftrlAction d η g t j) =
            ∑ j, g t j * (probFromLogits (pavaFun d (rounded t)) j -
              probFromLogits truth j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ftrlAction d η g t j = probFromLogits truth j from rfl]; ring
        rw [hsub]
        have hrep := pava_sq_contraction (w := d) (y := rounded t) (r := truth)
          hd (pavaFun_monotone hd)
        have hper := repaired_logit_excess_loss_le hd (g t) truth (rounded t)
          (pavaFun d (rounded t)) (fun _ ↦ b)
          (pavaFun_monotone hd) (pavaFun_monotone hd) (hround t ht') hrep
        refine hper.trans ?_
        have hE := spatialEnergy_le_of_lipschitz hd (hlip t ht')
        rw [show ∑ i : Fin m, d i * bitScale b ^ 2 = (∑ i : Fin m, d i) * bitScale b ^ 2 by
          rw [← Finset.sum_mul]]
        have hsq_le : spatialEnergy d (g t) * ((∑ i : Fin m, d i) * bitScale b ^ 2) ≤
            (L * (∑ i : Fin m, d i) * bitScale b) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hE (mul_nonneg hS (sq_nonneg (bitScale b)))
          linarith
        have hr := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq (mul_nonneg (mul_nonneg hL hS) (bitScale_pos b).le)] at hr
        linarith
    _ = L * (∑ i : Fin m, d i) * (T : ℝ) * bitScale b / 8 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **O-05 (repaired uniform `b`-bit FTRL regret bound).** Repaired uniform
`b`-bit logits add at most `L S T 2⁻ᵇ / 8` cumulative regret for spatially
`L`-Lipschitz losses, independently of the number of sites `m`. -/
theorem ordered_ftrl_repaired_uniform_regret_le {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (g : ℕ → Fin (m + 1) → ℝ) (T b : ℕ)
    (rounded : ℕ → Fin m → ℝ)
    (hlip : ∀ t < T, ∀ i : Fin m, |g t i.succ - g t i.castSucc| ≤ L * d i)
    (hround : ∀ t < T, ∀ i : Fin m,
      |rounded t i - pavaOptLogit d (fun j ↦ -η * cumLoss g t j) i| ≤ bitScale b / 2)
    {u : Fin (m + 1) → ℝ} (hu : u ∈ simplex (Fin (m + 1))) :
    (∑ t ∈ Finset.range T,
      (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j - ∑ j, g t j * u j)) ≤
      (∑ i : Fin m, d i) * Real.log 2 / η +
        η / 8 * ∑ t ∈ Finset.range T, spatialEnergy d (g t) +
        L * (∑ i : Fin m, d i) * (T : ℝ) * bitScale b / 8 := by
  have hexact := ordered_ftrl_regret_le hd hη g T hu
  have hexcess := repaired_uniform_excess_sum_le hd hL g T b rounded hlip hround
  have hsplit : (∑ t ∈ Finset.range T,
      (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j - ∑ j, g t j * u j)) =
      (∑ t ∈ Finset.range T,
        (∑ j, g t j * ftrlAction d η g t j - ∑ j, g t j * u j)) +
      (∑ t ∈ Finset.range T,
        (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j -
          ∑ j, g t j * ftrlAction d η g t j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplit]; linarith

/-- **O-05 (grid-independent `√T` rate at precision `T ≤ 4ᵇ`).** When `b` bits
satisfy `T ≤ 4ᵇ` (i.e. `b ≥ ⌈log₂(T)/2⌉`), repaired uniform `b`-bit logits
preserve the `O(L S √T)` minimax order independently of the grid size `m`. -/
theorem ordered_ftrl_repaired_sqrt_rate {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {L : ℝ} (hL : 0 < L) {T b : ℕ} (hT : 0 < T) (hb : (T : ℝ) ≤ (4 : ℝ) ^ b)
    (g : ℕ → Fin (m + 1) → ℝ) (rounded : ℕ → Fin m → ℝ)
    (hlip : ∀ t < T, ∀ i : Fin m, |g t i.succ - g t i.castSucc| ≤ L * d i)
    (hround : ∀ t < T, ∀ i : Fin m,
      |rounded t i -
        pavaOptLogit d (fun j ↦ -(2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ))) *
          cumLoss g t j) i| ≤ bitScale b / 2)
    {u : Fin (m + 1) → ℝ} (hu : u ∈ simplex (Fin (m + 1))) :
    (∑ t ∈ Finset.range T,
      (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j - ∑ j, g t j * u j)) ≤
      L * (∑ i : Fin m, d i) * Real.sqrt T * (Real.sqrt (Real.log 2 / 2) + 1 / 8) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hexact := ordered_ftrl_lipschitz_optimal_rate hd hL hT g hlip hu
  have hexcess := repaired_uniform_excess_sum_le hd hL.le g T b rounded hlip hround
  have hbit : (T : ℝ) * bitScale b ≤ Real.sqrt T := by
    have hsq_le : ((T : ℝ) * bitScale b) ^ 2 ≤ (T : ℝ) := by
      have h4 : (bitScale b) ^ 2 = ((4 : ℝ) ^ b)⁻¹ := by
        unfold bitScale; rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, h4]
      calc (T : ℝ) ^ 2 * ((4 : ℝ) ^ b)⁻¹ ≤ (T : ℝ) ^ 2 * (T : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hTpos hb) (sq_nonneg _)
        _ = (T : ℝ) := by field_simp [hTpos.ne']
    have hr := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (mul_nonneg hTpos.le (bitScale_pos b).le)] at hr
  have hsqrt_split : Real.sqrt ((T : ℝ) * Real.log 2 / 2) =
      Real.sqrt T * Real.sqrt (Real.log 2 / 2) := by
    rw [← Real.sqrt_mul hTpos.le]; congr 1; ring
  have hsplit : (∑ t ∈ Finset.range T,
      (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j - ∑ j, g t j * u j)) =
      (∑ t ∈ Finset.range T,
        (∑ j, g t j * ftrlAction d (2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ))) g t j -
          ∑ j, g t j * u j)) +
      (∑ t ∈ Finset.range T,
        (∑ j, g t j * probFromLogits (pavaFun d (rounded t)) j -
          ∑ j, g t j * ftrlAction d (2 / L * Real.sqrt (2 * Real.log 2 / (T : ℝ))) g t j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplit]; rw [hsqrt_split] at hexact
  have hLS : 0 ≤ L * (∑ i : Fin m, d i) :=
    mul_nonneg hL.le (Finset.sum_nonneg fun i _ ↦ (hd i).le)
  have hbit_term : L * (∑ i : Fin m, d i) * (T : ℝ) * bitScale b / 8 ≤
      L * (∑ i : Fin m, d i) * Real.sqrt T / 8 := by
    linarith [mul_le_mul_of_nonneg_left hbit hLS]
  nlinarith
end OptimizationDynamics.Precision
