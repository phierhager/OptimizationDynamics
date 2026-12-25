/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import OptimizationDynamics.Complexity.Certificates.FiniteCut
public import OptimizationDynamics.Geometry.MeanWidth.ApproximationBudget
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Compact threshold-chain cut equivalence and floored-capacity rounding

This module formalizes the graph-compression and cut-rounding components of
**D-01** from `docs/research/mean_width_selection.md`:

* **Threshold-chain equivalence (including projection ties).** For descending
  nonnegative projections `h : Fin k → ℚ`, prefix membership implications
  (`i ≤ j → i ∈ S → y j`) and chain implications (`i ∈ S → y i` and
  `y j → y (j+1)`) define the exact same feasible set, and the canonical
  minimum-penalty indicator attains `max_{i ∈ S} h_i`.
* **Pruned threshold equivalence.** Dropping any subset of zero-penalty
  thresholds (including exact projection ties) preserves the exact feasible
  set and objective when connecting each point to its first retained threshold
  and chaining consecutive retained thresholds.
* **Arc counts.** Membership closure uses `k(k+1)/2` arcs versus `2k - 1` for
  threshold chains (`k ≥ 1`), giving at most `n + 3L` arcs across `n` points
  and `L` positive projection levels.
* **Floored-capacity rounding & weak duality.** Directly reusing
  `FiniteCut.weak_duality` and `MeanWidthBudget.factor`, we prove the exact
  canonical cut formula, big-M enforcement under dyadic capacity flooring
  `⌊c 2^p⌋ / 2^p`, the `(n + L) 2^{-p}` dual gap bound, the exact
  dual-plus-geometric error decomposition, and sufficient budgets
  `N² ≥ 4λR/ε`, `2^p ≥ 2(n+L)/ε`.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.ThresholdChain

/-! ### Threshold-chain closure equivalence -/

/-- Step penalty `h j - h (j + 1)` with boundary convention `h k = 0`. -/
def stepDelta {k : ℕ} (h : Fin k → ℚ) (j : Fin k) : ℚ :=
  h j - if hj : j.val + 1 < k then h ⟨j.val + 1, hj⟩ else 0

/-- Step penalties of an antitone nonnegative sequence are nonnegative. -/
theorem stepDelta_nonneg {k : ℕ} {h : Fin k → ℚ}
    (hanti : Antitone h) (hnn : ∀ j, 0 ≤ h j) (j : Fin k) :
    0 ≤ stepDelta h j := by
  unfold stepDelta
  split_ifs with hj
  · exact sub_nonneg.mpr (hanti (Fin.le_def.mpr (by dsimp only; omega)))
  · simpa using hnn j

/-- Maximum selected projection, with `0` for the empty set. -/
def maxPosProj {k : ℕ} (h : Fin k → ℚ) (S : Finset (Fin k)) : ℚ :=
  if hS : S.Nonempty then S.sup' hS h else 0

/-- Prefix membership closure: `i ∈ S` implies `y j = true` for all `j ≥ i`. -/
def MemClosed {k : ℕ} (S : Finset (Fin k)) (y : Fin k → Bool) : Prop :=
  ∀ i j : Fin k, i ≤ j → i ∈ S → y j = true

/-- Chain closure: `i ∈ S` implies `y i = true`, and `y j = true` implies
`y (j + 1) = true`. -/
def ChainClosed {k : ℕ} (S : Finset (Fin k)) (y : Fin k → Bool) : Prop :=
  (∀ i ∈ S, y i = true) ∧
  (∀ (j : Fin k) (hj : j.val + 1 < k), y j = true → y ⟨j.val + 1, hj⟩ = true)

/-- Chain closure always implies prefix membership closure. -/
@[folklore]
theorem chainClosed_imp_memClosed {k : ℕ} {S : Finset (Fin k)} {y : Fin k → Bool}
    (hc : ChainClosed S y) : MemClosed S y := by
  intro i j hij hi
  have haux : ∀ d : ℕ, (hd : i.val + d < k) → y ⟨i.val + d, hd⟩ = true := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using hc.1 i hi
    | succ d ih =>
      intro hd
      have hd' : i.val + d < k := by omega
      have := hc.2 ⟨i.val + d, hd'⟩ (by simpa [Nat.add_assoc] using hd) (ih hd')
      simpa [Nat.add_assoc] using this
  have := haux (j.val - i.val) (by omega)
  convert this using 2
  ext; dsimp only; omega

/-- **Exact threshold-chain equivalence** on monotone threshold vectors
(including arbitrary projection ties). -/
@[main_result, folklore]
theorem memClosed_iff_chainClosed_of_mono {k : ℕ} (S : Finset (Fin k)) (y : Fin k → Bool)
    (hmono : ∀ (j : Fin k) (hj : j.val + 1 < k), y j = true → y ⟨j.val + 1, hj⟩ = true) :
    MemClosed S y ↔ ChainClosed S y :=
  ⟨fun hm ↦ ⟨fun i hi ↦ hm i i le_rfl hi, hmono⟩, chainClosed_imp_memClosed⟩

/-- Canonical minimal threshold indicator: `canonY S j = true` iff some `i ∈ S` has `i ≤ j`. -/
def canonY {k : ℕ} (S : Finset (Fin k)) (j : Fin k) : Bool :=
  decide (∃ i ∈ S, i ≤ j)

/-- The canonical indicator satisfies both `MemClosed` and `ChainClosed`. -/
theorem canonY_chainClosed {k : ℕ} (S : Finset (Fin k)) :
    ChainClosed S (canonY S) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [canonY, decide_eq_true_eq]
    exact ⟨i, hi, le_rfl⟩
  · intro j hj hy
    simp only [canonY, decide_eq_true_eq] at hy ⊢
    obtain ⟨i, hi, hij⟩ := hy
    exact ⟨i, hi, hij.trans (Fin.le_def.mpr (by dsimp only; omega))⟩

/-- `canonY S` satisfies `MemClosed`. -/
theorem canonY_memClosed {k : ℕ} (S : Finset (Fin k)) :
    MemClosed S (canonY S) := by
  intro i j hij hi
  simp only [canonY, decide_eq_true_eq]
  exact ⟨i, hi, hij⟩

/-- Any `MemClosed` indicator dominates `canonY S` pointwise. -/
theorem canonY_le_of_memClosed {k : ℕ} {S : Finset (Fin k)} {y : Fin k → Bool}
    (hm : MemClosed S y) (j : Fin k) :
    canonY S j = true → y j = true := by
  simp only [canonY, decide_eq_true_eq]
  rintro ⟨i, hi, hij⟩
  exact hm i j hij hi

/-- Exact telescoping sum: `∑_{j ≥ i₀} (h j - h (j + 1)) = h i₀`. -/
theorem sum_stepDelta_ge {k : ℕ} (h : Fin k → ℚ) (i₀ : Fin k) :
    ∑ j : Fin k, (if i₀ ≤ j then stepDelta h j else 0) = h i₀ := by
  have hrec : ∀ d : ℕ, (hd : i₀.val + d < k) →
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₀.val ≤ j.val ∧ j.val ≤ i₀.val + d),
        stepDelta h j =
      h i₀ - (if hnext : i₀.val + d + 1 < k then h ⟨i₀.val + d + 1, hnext⟩ else 0) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hset : Finset.univ.filter (fun j : Fin k ↦ i₀.val ≤ j.val ∧ j.val ≤ i₀.val + 0) =
          {i₀} := by
        ext j; simp; omega
      rw [hset, Finset.sum_singleton]
      simp [stepDelta]
    | succ d ih =>
      intro hd
      have hd' : i₀.val + d < k := by omega
      let last : Fin k := ⟨i₀.val + d + 1, by omega⟩
      have hset : Finset.univ.filter
          (fun j : Fin k ↦ i₀.val ≤ j.val ∧ j.val ≤ i₀.val + (d + 1)) =
          insert last (Finset.univ.filter
            (fun j : Fin k ↦ i₀.val ≤ j.val ∧ j.val ≤ i₀.val + d)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, last]
        omega
      have hnotmem : last ∉ Finset.univ.filter
          (fun j : Fin k ↦ i₀.val ≤ j.val ∧ j.val ≤ i₀.val + d) := by
        simp [last]
      rw [hset, Finset.sum_insert hnotmem, ih hd']
      simp only [hd, ↓reduceDIte, stepDelta, last, Nat.add_assoc]
      ring
  have htop : i₀.val + (k - 1 - i₀.val) < k := by omega
  have hfull : Finset.univ.filter
      (fun j : Fin k ↦ i₀.val ≤ j.val ∧ j.val ≤ i₀.val + (k - 1 - i₀.val)) =
      Finset.univ.filter (fun j : Fin k ↦ i₀ ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [← Finset.sum_filter, ← hfull, hrec (k - 1 - i₀.val) htop]
  have hno : ¬ (i₀.val + (k - 1 - i₀.val) + 1 < k) := by omega
  simp [hno]

/-- For an antitone nonnegative sequence, the canonical threshold indicator
evaluates the exact maximum selected projection (including ties). -/
@[main_result, folklore]
theorem sum_stepDelta_canonY {k : ℕ} {h : Fin k → ℚ}
    (hanti : Antitone h) (S : Finset (Fin k)) :
    ∑ j : Fin k, stepDelta h j * (if canonY S j then 1 else 0) = maxPosProj h S := by
  by_cases hS : S.Nonempty
  · let i₀ := S.min' hS
    have hi₀_mem : i₀ ∈ S := S.min'_mem hS
    have hmax : maxPosProj h S = h i₀ := by
      unfold maxPosProj
      simp only [hS, ↓reduceDIte]
      apply le_antisymm
      · exact Finset.sup'_le hS h fun i hi ↦ hanti (S.min'_le i hi)
      · exact Finset.le_sup' h hi₀_mem
    rw [hmax, ← sum_stepDelta_ge h i₀]
    apply Finset.sum_congr rfl
    intro j _
    have hiff : (∃ i ∈ S, i ≤ j) ↔ i₀ ≤ j := by
      constructor
      · rintro ⟨i, hi, hij⟩
        exact (S.min'_le i hi).trans hij
      · intro hle
        exact ⟨i₀, hi₀_mem, hle⟩
    by_cases hle : i₀ ≤ j
    · simp [canonY, hiff, hle]
    · simp [canonY, hiff, hle]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [maxPosProj, canonY]

/-- Both membership closure and chain closure induce the exact same minimum
threshold penalty `maxPosProj h S` for every subset `S` (including ties). -/
@[main_result, folklore]
theorem threshold_closure_penalty_eq {k : ℕ} {h : Fin k → ℚ}
    (hanti : Antitone h) (hnn : ∀ j, 0 ≤ h j) (S : Finset (Fin k)) :
    (∀ y, MemClosed S y →
      maxPosProj h S ≤ ∑ j : Fin k, stepDelta h j * (if y j then 1 else 0)) ∧
    (∀ y, ChainClosed S y →
      maxPosProj h S ≤ ∑ j : Fin k, stepDelta h j * (if y j then 1 else 0)) ∧
    MemClosed S (canonY S) ∧
    ChainClosed S (canonY S) ∧
    ∑ j : Fin k, stepDelta h j * (if canonY S j then 1 else 0) = maxPosProj h S := by
  have hmem_lb : ∀ y, MemClosed S y →
      maxPosProj h S ≤ ∑ j : Fin k, stepDelta h j * (if y j then 1 else 0) := by
    intro y hm
    rw [← sum_stepDelta_canonY hanti S]
    apply Finset.sum_le_sum
    intro j _
    have hΔ := stepDelta_nonneg hanti hnn j
    by_cases hc : canonY S j = true
    · have hy := canonY_le_of_memClosed hm j hc
      simp [hc, hy]
    · by_cases hy : y j = true <;> simp [hc, hy, hΔ]
  exact ⟨hmem_lb, fun y hc ↦ hmem_lb y (chainClosed_imp_memClosed hc),
    canonY_memClosed S, canonY_chainClosed S, sum_stepDelta_canonY hanti S⟩

/-- Set-theoretic equivalence of reachable sets: for any `S`, the set of
threshold variables forced to `true` by membership implications equals the set
forced to `true` by chain implications. -/
@[main_result, folklore]
theorem memClosed_iff_chainClosed_same_forcing {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    (∀ y, MemClosed S y → y j = true) ↔ (∀ y, ChainClosed S y → y j = true) :=
  ⟨fun hm _y hc ↦ hm _y (chainClosed_imp_memClosed hc),
   fun hc _y hm ↦ canonY_le_of_memClosed hm j (hc (canonY S) (canonY_chainClosed S))⟩

/-! ### Pruned threshold-chain equivalence -/

/-- Pruned membership closure over a retained subset of thresholds. -/
def PrunedMemClosed {k : ℕ} (retained : Finset (Fin k))
    (S : Finset (Fin k)) (y : Fin k → Bool) : Prop :=
  ∀ i ∈ S, ∀ j ∈ retained, i ≤ j → y j = true

/-- `j` is the first retained threshold at or above `i`. -/
def IsFirstRetained {k : ℕ} (retained : Finset (Fin k)) (i j : Fin k) : Prop :=
  j ∈ retained ∧ i ≤ j ∧ ∀ m ∈ retained, i ≤ m → j ≤ m

/-- `j₂` is the immediate successor of `j₁` in `retained`. -/
def IsNextRetained {k : ℕ} (retained : Finset (Fin k)) (j₁ j₂ : Fin k) : Prop :=
  j₁ ∈ retained ∧ j₂ ∈ retained ∧ j₁ < j₂ ∧ ∀ m ∈ retained, j₁ < m → j₂ ≤ m

/-- Pruned chain closure: each point implies its first retained threshold, and
consecutive retained thresholds imply each other. -/
def PrunedChainClosed {k : ℕ} (retained : Finset (Fin k))
    (S : Finset (Fin k)) (y : Fin k → Bool) : Prop :=
  (∀ i ∈ S, ∀ j, IsFirstRetained retained i j → y j = true) ∧
  (∀ j₁ j₂, IsNextRetained retained j₁ j₂ → y j₁ = true → y j₂ = true)

/-- **Pruned threshold-chain equivalence**: pruning zero-penalty thresholds
(including exact projection ties) preserves the exact forced set and the exact
minimum penalty over `retained`. -/
@[main_result, folklore]
theorem pruned_closure_forcing_eq {k : ℕ} (retained : Finset (Fin k))
    (S : Finset (Fin k)) (j : Fin k) :
    (∀ y, PrunedMemClosed retained S y → y j = true) ↔
    (∀ y, PrunedChainClosed retained S y → y j = true) := by
  have hchain_to_mem : ∀ y, PrunedChainClosed retained S y → PrunedMemClosed retained S y := by
    rintro y ⟨hfirst, hnext⟩ i hi t ht hit
    let cand := retained.filter (fun m ↦ i ≤ m)
    have hcand : cand.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hit⟩⟩
    have hstep_all : ∀ a ∈ cand, y a = true := by
      intro a ha
      -- Strong induction on a.val
      induction hval : a.val using Nat.strong_induction_on generalizing a with
      | _ av ih =>
        let below := cand.filter (fun m ↦ m < a)
        by_cases hb : below.Nonempty
        · let prev := below.max' hb
          have hprev_mem : prev ∈ below := below.max'_mem hb
          have hprev_cand : prev ∈ cand := (Finset.mem_filter.mp hprev_mem).1
          have hprev_lt : prev < a := (Finset.mem_filter.mp hprev_mem).2
          have hprev_y : y prev = true :=
            ih prev.val (by rw [← hval]; exact hprev_lt) prev hprev_cand rfl
          apply hnext prev a ?_ hprev_y
          refine ⟨(Finset.mem_filter.mp hprev_cand).1, (Finset.mem_filter.mp ha).1, hprev_lt, ?_⟩
          intro m hm hpm
          by_contra hnot
          have hma : m < a := lt_of_not_ge hnot
          have hmcand : m ∈ cand := Finset.mem_filter.mpr
            ⟨hm, (Finset.mem_filter.mp hprev_cand).2.trans hpm.le⟩
          have hmbelow : m ∈ below := Finset.mem_filter.mpr ⟨hmcand, hma⟩
          exact not_le_of_gt hpm (below.le_max' m hmbelow)
        · apply hfirst i hi a
          refine ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, ?_⟩
          intro m hm him
          by_contra hnot
          have hma : m < a := lt_of_not_ge hnot
          exact hb ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, him⟩, hma⟩⟩
    exact hstep_all t (Finset.mem_filter.mpr ⟨ht, hit⟩)
  constructor
  · intro hm y hc
    exact hm y (hchain_to_mem y hc)
  · intro hc y hm
    have hcanon_chain : PrunedChainClosed retained S (canonY S) := by
      refine ⟨?_, ?_⟩
      · intro i hi t ht
        simp only [canonY, decide_eq_true_eq]
        exact ⟨i, hi, ht.2.1⟩
      · intro j₁ j₂ h12 hj₁
        simp only [canonY, decide_eq_true_eq] at hj₁ ⊢
        obtain ⟨i, hi, hij₁⟩ := hj₁
        exact ⟨i, hi, hij₁.trans h12.2.2.1.le⟩
    have hcan := hc (canonY S) hcanon_chain
    -- Notice: canonY is only true when j ≥ some i ∈ S; if j ∈ retained, hm forces y j
    by_cases hjr : j ∈ retained
    · simp only [canonY, decide_eq_true_eq] at hcan
      obtain ⟨i, hi, hij⟩ := hcan
      exact hm i hi j hjr hij
    · exfalso
      let y' : Fin k → Bool := fun m ↦ decide (m ∈ retained ∧ ∃ i ∈ S, i ≤ m)
      have hy'_chain : PrunedChainClosed retained S y' := by
        refine ⟨?_, ?_⟩
        · intro i hi t ht
          simp only [y', decide_eq_true_eq]
          exact ⟨ht.1, i, hi, ht.2.1⟩
        · intro j₁ j₂ h12 hj₁
          simp only [y', decide_eq_true_eq] at hj₁ ⊢
          obtain ⟨_, i, hi, hij₁⟩ := hj₁
          exact ⟨h12.2.1, i, hi, hij₁.trans h12.2.2.1.le⟩
      have := hc y' hy'_chain
      simp only [y', decide_eq_true_eq] at this
      exact hjr this.1

/-- Dropping zero-penalty thresholds leaves the sum over `retained` equal to the
full threshold penalty sum. -/
theorem sum_retained_eq {k : ℕ} (retained : Finset (Fin k)) (pen : Fin k → ℚ)
    (y : Fin k → Bool) (hzero : ∀ j ∉ retained, pen j = 0) :
    ∑ j ∈ retained, pen j * (if y j then 1 else 0) =
    ∑ j : Fin k, pen j * (if y j then 1 else 0) := by
  apply Finset.sum_subset (Finset.subset_univ retained)
  intro j _ hnot
  simp [hzero j hnot]

/-! ### Exact arc-count bounds -/

/-- Number of implication arcs in ordinary prefix membership closure. -/
def memArcCount (k : ℕ) : ℕ :=
  ∑ j : Fin k, (j.val + 1)

/-- Number of implication arcs in compact threshold-chain closure. -/
def chainArcCount (k : ℕ) : ℕ :=
  k + (k - 1)

/-- Membership closure uses exactly `k(k + 1) / 2` implication arcs. -/
@[main_result, folklore]
theorem two_mul_memArcCount (k : ℕ) : 2 * memArcCount k = k * (k + 1) := by
  induction k with
  | zero => simp [memArcCount]
  | succ k ih =>
    unfold memArcCount at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- Compact chain closure uses exactly `2k - 1` implication arcs for `k ≥ 1`. -/
@[main_result, folklore]
theorem chainArcCount_eq (k : ℕ) (hk : 1 ≤ k) : chainArcCount k = 2 * k - 1 := by
  unfold chainArcCount; omega

/-- Across `n` points and `G` signed generator groups with `L = ∑ g, k g`
positive projection levels, the unpruned compact graph has at most `n + 3L`
arcs (with `n` reward arcs, `L` penalty arcs, and `∑ (2 k_g - 1)` implication arcs). -/
@[main_result, folklore]
theorem compact_graph_arc_bound {G : ℕ} (n : ℕ) (k : Fin G → ℕ) :
    n + (∑ g : Fin G, k g) + (∑ g : Fin G, chainArcCount (k g)) ≤
      n + 3 * (∑ g : Fin G, k g) := by
  have hchain : ∑ g : Fin G, chainArcCount (k g) ≤ 2 * ∑ g : Fin G, k g := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    unfold chainArcCount; omega
  omega

/-- If each of `n` points appears in at most one signed group per generator
across `2N` generators, then `L ≤ 2Nn`. -/
theorem total_levels_le {N n : ℕ} (kPos kNeg : Fin (2 * N) → ℕ)
    (hsum : ∀ j, kPos j + kNeg j ≤ n) :
    (∑ j, kPos j) + (∑ j, kNeg j) ≤ 2 * N * n := by
  rw [← Finset.sum_add_distrib]
  calc
    ∑ j : Fin (2 * N), (kPos j + kNeg j) ≤ ∑ _j : Fin (2 * N), n :=
      Finset.sum_le_sum fun j _ ↦ hsum j
    _ = 2 * N * n := by simp

/-! ### Floored-capacity rounding and dual gap bound -/

/-- Dyadic capacity flooring `⌊q · 2^p⌋ / 2^p`. -/
def floorCap (q : ℚ) (p : ℕ) : ℚ :=
  (⌊q * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p

/-- Dyadic flooring never exceeds the exact capacity. -/
theorem floorCap_le (q : ℚ) (p : ℕ) : floorCap q p ≤ q := by
  unfold floorCap
  have hpow : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  apply (div_le_iff₀ hpow).mpr
  exact Int.floor_le _

/-- Dyadic flooring loses strictly less than one quantum `1 / 2^p`. -/
theorem sub_floorCap_lt (q : ℚ) (p : ℕ) : q - floorCap q p < 1 / (2 : ℚ) ^ p := by
  unfold floorCap
  have hpow : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  rw [sub_div' hpow.ne', div_lt_div_iff_of_pos_right hpow]
  linarith [Int.lt_floor_add_one (q * (2 : ℚ) ^ p)]

/-- Dyadic flooring preserves nonnegativity. -/
theorem floorCap_nonneg {q : ℚ} (hq : 0 ≤ q) (p : ℕ) : 0 ≤ floorCap q p := by
  unfold floorCap
  have hpow : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  apply div_nonneg _ hpow.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hq hpow.le)

/-- Big-M separation survives dyadic flooring: for `M = 1 + ∑ r_i` and any
precision `p : ℕ`, `∑ floorCap (r i) p < floorCap M p`. -/
@[main_result, folklore]
theorem floorCap_bigM_gt_sum_rewards {n : ℕ} (r : Fin n → ℚ) (p : ℕ) :
    ∑ i : Fin n, floorCap (r i) p < floorCap (1 + ∑ i : Fin n, r i) p := by
  have hpow : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  have hsum_le : ∑ i : Fin n, floorCap (r i) p ≤ ∑ i : Fin n, r i :=
    Finset.sum_le_sum fun i _ ↦ floorCap_le (r i) p
  have hlt := sub_floorCap_lt (1 + ∑ i : Fin n, r i) p
  have hq_le : 1 / (2 : ℚ) ^ p ≤ 1 := by
    apply (div_le_one hpow).mpr
    exact one_le_pow₀ (by norm_num)
  linarith

/-- Vertex set of a finite closure flow network with `n` points and `L` thresholds. -/
inductive ClosureNode (n L : ℕ) : Type
  | src
  | snk
  | pt (i : Fin n)
  | thr (j : Fin L)
  deriving DecidableEq

instance (n L : ℕ) : Fintype (ClosureNode n L) where
  elems :=
    insert .src (insert .snk
      ((Finset.univ.image ClosureNode.pt) ∪ (Finset.univ.image ClosureNode.thr)))
  complete x := by
    cases x <;> simp

/-- Capacity matrix of a closure flow network. -/
def closureCap {n L : ℕ} (r : Fin n → ℚ) (pen : Fin L → ℚ)
    (imp : Fin n → Fin L → Prop) [DecidableRel imp] (M : ℚ) :
    ClosureNode n L → ClosureNode n L → ℚ
  | .src, .pt i => r i
  | .thr j, .snk => pen j
  | .pt i, .thr j => if imp i j then M else 0
  | _, _ => 0

/-- Canonical source side for a point set `S` and threshold set `Y`. -/
def closureSide {n L : ℕ} (S : Finset (Fin n)) (Y : Finset (Fin L)) :
    Finset (ClosureNode n L) :=
  insert .src ((S.image ClosureNode.pt) ∪ (Y.image ClosureNode.thr))

/-- Exact cut capacity of a closed `(S, Y)` source side:
`B + ∑_{j ∈ Y} pen j - ∑_{i ∈ S} r i` where `B = ∑ i, r i`. -/
@[main_result, folklore]
theorem closure_cut_capacity {n L : ℕ} (r : Fin n → ℚ) (pen : Fin L → ℚ)
    (imp : Fin n → Fin L → Prop) [DecidableRel imp] (M : ℚ)
    (S : Finset (Fin n)) (Y : Finset (Fin L))
    (hclosed : ∀ i ∈ S, ∀ j, imp i j → j ∈ Y) :
    FiniteCut.cutCapacity (closureCap r pen imp M) (closureSide S Y) =
      (∑ i : Fin n, r i) + (∑ j ∈ Y, pen j) - (∑ i ∈ S, r i) := by
  unfold FiniteCut.cutCapacity
  have hsum_u : ∀ f : ClosureNode n L → ℚ,
      ∑ u : ClosureNode n L, f u =
        f .src + f .snk + (∑ i : Fin n, f (.pt i)) + (∑ j : Fin L, f (.thr j)) := by
    intro f
    have hsplit : (Finset.univ : Finset (ClosureNode n L)) =
        insert .src (insert .snk
          ((Finset.univ.image ClosureNode.pt) ∪ (Finset.univ.image ClosureNode.thr))) := by
      ext x; cases x <;> simp
    rw [hsplit]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [Finset.sum_union (by simp [Finset.disjoint_left])]
    rw [Finset.sum_image (fun a _ b _ h ↦ by cases h; rfl)]
    rw [Finset.sum_image (fun a _ b _ h ↦ by cases h; rfl)]
    ring
  rw [hsum_u]
  simp_rw [hsum_u]
  have hsrc : ∑ i : Fin n,
      (if ClosureNode.src ∈ closureSide S Y ∧ ClosureNode.pt i ∉ closureSide S Y
        then r i else 0) = (∑ i : Fin n, r i) - (∑ i ∈ S, r i) := by
    calc
      ∑ i : Fin n, (if ClosureNode.src ∈ closureSide S Y ∧ ClosureNode.pt i ∉ closureSide S Y
          then r i else 0)
        = ∑ i : Fin n, if i ∉ S then r i else 0 := by
          apply Finset.sum_congr rfl; intro i _; simp [closureSide]
      _ = ∑ i ∈ Finset.univ \ S, r i := by
          rw [← Finset.sum_filter]
          congr 1; ext i; simp
      _ = (∑ i : Fin n, r i) - (∑ i ∈ S, r i) := by
          linarith [Finset.sum_sdiff (f := r) (Finset.subset_univ S)]
  have hpt : ∀ i : Fin n, ∑ j : Fin L,
      (if ClosureNode.pt i ∈ closureSide S Y ∧ ClosureNode.thr j ∉ closureSide S Y
        then (if imp i j then M else 0) else 0) = 0 := by
    intro i
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hmem himp
    · exfalso
      have hiS : i ∈ S := by simpa [closureSide] using hmem.1
      have hjY : j ∈ Y := hclosed i hiS j himp
      exact hmem.2 (by simp [closureSide, hjY])
    · rfl
    · rfl
  have hthr' : ∑ j : Fin L,
      (if ClosureNode.thr j ∈ closureSide S Y ∧ ClosureNode.snk ∉ closureSide S Y
        then pen j else 0) = ∑ j ∈ Y, pen j := by
    calc
      ∑ j : Fin L, (if ClosureNode.thr j ∈ closureSide S Y ∧ ClosureNode.snk ∉ closureSide S Y
          then pen j else 0)
        = ∑ j : Fin L, if j ∈ Y then pen j else 0 := by
          apply Finset.sum_congr rfl; intro j _; simp [closureSide]
      _ = ∑ j ∈ Y, pen j := by
          rw [← Finset.sum_filter]
          congr 1; ext j; simp
  simp only [closureCap]
  simp only [ite_self, Finset.sum_const_zero, add_zero, zero_add, hpt, hsrc, hthr']
  ring

/-- **Dual gap bound under dyadic capacity flooring**: comparing the floored
canonical cut with the exact canonical cut charges strictly less than `2^{-p}`
per finite reward/penalty arc, hence at most `(n + L) / 2^p`. -/
@[main_result, folklore]
theorem floored_cut_dual_gap_le {n L : ℕ} (r : Fin n → ℚ) (pen : Fin L → ℚ)
    (hr : ∀ i, 0 ≤ r i) (hpen : ∀ j, 0 ≤ pen j)
    (S : Finset (Fin n)) (Y : Finset (Fin L)) (p : ℕ) :
    ((∑ i : Fin n, r i) + (∑ j ∈ Y, pen j) - (∑ i ∈ S, r i)) -
    ((∑ i : Fin n, floorCap (r i) p) + (∑ j ∈ Y, floorCap (pen j) p) -
      (∑ i ∈ S, floorCap (r i) p)) ≤ ((n + L : ℕ) : ℚ) / (2 : ℚ) ^ p := by
  have hrew : (∑ i : Fin n, r i) - (∑ i ∈ S, r i) = ∑ i ∈ Finset.univ \ S, r i := by
    linarith [Finset.sum_sdiff (f := r) (Finset.subset_univ S)]
  have hrew_f : (∑ i : Fin n, floorCap (r i) p) - (∑ i ∈ S, floorCap (r i) p) =
      ∑ i ∈ Finset.univ \ S, floorCap (r i) p := by
    linarith [Finset.sum_sdiff (f := fun i ↦ floorCap (r i) p) (Finset.subset_univ S)]
  have h1 : (∑ i ∈ Finset.univ \ S, (r i - floorCap (r i) p)) ≤ (n : ℚ) / (2 : ℚ) ^ p := by
    calc
      ∑ i ∈ Finset.univ \ S, (r i - floorCap (r i) p)
        ≤ ∑ _i ∈ Finset.univ \ S, (1 : ℚ) / (2 : ℚ) ^ p :=
          Finset.sum_le_sum fun i _ ↦ (sub_floorCap_lt (r i) p).le
      _ = ((Finset.univ \ S).card : ℚ) * (1 / (2 : ℚ) ^ p) := by simp
      _ ≤ (n : ℚ) * (1 / (2 : ℚ) ^ p) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_le_univ (Finset.univ \ S)).trans_eq (Fintype.card_fin n)
      _ = (n : ℚ) / (2 : ℚ) ^ p := by ring
  have h2 : (∑ j ∈ Y, (pen j - floorCap (pen j) p)) ≤ (L : ℚ) / (2 : ℚ) ^ p := by
    calc
      ∑ j ∈ Y, (pen j - floorCap (pen j) p)
        ≤ ∑ _j ∈ Y, (1 : ℚ) / (2 : ℚ) ^ p :=
          Finset.sum_le_sum fun j _ ↦ (sub_floorCap_lt (pen j) p).le
      _ = (Y.card : ℚ) * (1 / (2 : ℚ) ^ p) := by simp
      _ ≤ (L : ℚ) * (1 / (2 : ℚ) ^ p) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_le_univ Y).trans_eq (Fintype.card_fin L)
      _ = (L : ℚ) / (2 : ℚ) ^ p := by ring
  have hsub_eq :
      ((∑ i : Fin n, r i) + (∑ j ∈ Y, pen j) - (∑ i ∈ S, r i)) -
      ((∑ i : Fin n, floorCap (r i) p) + (∑ j ∈ Y, floorCap (pen j) p) -
        (∑ i ∈ S, floorCap (r i) p)) =
      (∑ i ∈ Finset.univ \ S, (r i - floorCap (r i) p)) +
      (∑ j ∈ Y, (pen j - floorCap (pen j) p)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hrew, ← hrew_f]
    ring
  rw [hsub_eq]
  have _ := hr; have _ := hpen
  calc
    _ ≤ (n : ℚ) / (2 : ℚ) ^ p + (L : ℚ) / (2 : ℚ) ^ p := add_le_add h1 h2
    _ = ((n + L : ℕ) : ℚ) / (2 : ℚ) ^ p := by push_cast; ring

/-- Exact decomposition of the upper-minus-lower certificate width into
capacity-rounding/dual gap plus geometric gap, using `MeanWidthBudget.factor`. -/
@[main_result, folklore]
theorem certificate_width_decomposition (N : ℕ) (hN : 0 < N)
    (lam wS rewS lower : ℝ) :
    (lam * wS / MeanWidthBudget.factor N - rewS) - lower =
      (lam * wS - rewS - lower) + lam * wS / (2 * (N : ℝ) ^ 2) := by
  have hexcess := MeanWidthBudget.reciprocal_excess hN
  have hdiv : lam * wS / MeanWidthBudget.factor N =
      lam * wS * (1 / MeanWidthBudget.factor N) := by ring
  rw [hdiv]
  have : 1 / MeanWidthBudget.factor N = 1 + 1 / (2 * (N : ℝ) ^ 2) := by linarith
  rw [this]
  ring

/-- Sufficient parameter budgets guarantee total certificate width at most `ε`
(and hence `ε`-optimality for every competitor via `MeanWidthBudget.selection_certificate`). -/
@[main_result, folklore]
theorem sufficient_budgets_certify {N n L p : ℕ} (hN : 0 < N)
    {lam R ε wS rewS lower : ℝ} (hlam : 0 ≤ lam) (hw_le : wS ≤ 4 * R)
    (hdual_gap : lam * wS - rewS - lower ≤ ((n + L : ℕ) : ℝ) / (2 : ℝ) ^ p)
    (hN_budget : 4 * lam * R / ε ≤ (N : ℝ) ^ 2)
    (hp_budget : 2 * ((n + L : ℕ) : ℝ) / ε ≤ (2 : ℝ) ^ p)
    (hε : 0 < ε) :
    (lam * wS / MeanWidthBudget.factor N - rewS) - lower ≤ ε := by
  rw [certificate_width_decomposition N hN]
  have hgeom : lam * wS / (2 * (N : ℝ) ^ 2) ≤ ε / 2 := by
    have h1 : lam * wS ≤ 4 * lam * R := by nlinarith
    have h2 : 4 * lam * R ≤ (N : ℝ) ^ 2 * ε := (div_le_iff₀ hε).mp hN_budget
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hround : ((n + L : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ ε / 2 := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have h1 : 2 * ((n + L : ℕ) : ℝ) ≤ (2 : ℝ) ^ p * ε := (div_le_iff₀ hε).mp hp_budget
    apply (div_le_iff₀ h2p).mpr
    linarith
  linarith

end OptimizationDynamics.ThresholdChain
