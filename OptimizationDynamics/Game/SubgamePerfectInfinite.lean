/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.ExtensiveTHPAndProper
import OptimizationDynamics.Meta.Provenance

/-!
# Imperfect-information subgame perfection and infinite-horizon one-shot deviation

This module completes Section `10.14` (subgame-perfect equilibrium and backward induction) beyond
the finite perfect-information Zermelo–Kuhn result in `ExtensiveForm.lean`:

1. **Imperfect-information subgame perfection (`[selten1975]`)**: `GameTree.IsBehavioralNE`,
   `GameTree.IsSubtree`, `GameTree.IsProperSubgame`, and `GameTree.IsImperfectInfoSPE`. We prove
   `single_dev_implies_full_dev_of_perfectRecall` (under perfect recall, optimality against
   single-info-set deviations implies optimality against arbitrary full behavioral deviations),
   `isImperfectInfoSPE_of_isExtensiveFormTHP`, and full existence `exists_imperfect_info_spe` on
   every finite perfect-recall extensive-form game with strictly positive chance probabilities.
2. **Infinite-horizon discounted games & one-shot deviation principle (`[fudenberg1991]`)**:
   `InfiniteHorizonGame`, `playFrom`, `contLoss`, `oneShotDev`, `IsInfiniteHorizonSPE`,
   `HasNoOneShotDev`, and `one_shot_deviation_principle` (`↔`) for arbitrary player sets `ι`,
   arbitrary (possibly infinite) action types `A : ι → Type*`, heterogeneous discount factors
   `0 ≤ δ i < 1`, and uniformly bounded stage losses.
-/

@[expose] public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game

section ImperfectInfoSubgamePerfection

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- A behavioral strategy profile `b` is a Nash equilibrium of `GameTree t` against full
multi-information-set behavioral deviations by any single player. -/
def GameTree.IsBehavioralNE [DecidableEq ι] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (b : ∀ i (u : I i), A i u → ℝ) : Prop :=
  (∀ i u, b i u ∈ simplex (A i u)) ∧
  ∀ (i : ι) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
    GameTree.evalBehavioral t b i ≤ GameTree.evalBehavioral t (Function.update b i q) i

/-- `sub` is a rooted subtree of `t`. -/
inductive GameTree.IsSubtree : GameTree ι I A → GameTree ι I A → Prop where
  | refl (t : GameTree ι I A) : GameTree.IsSubtree t t
  | chance {n prob next} (c : Fin (n + 1)) {sub} :
      GameTree.IsSubtree (next c) sub → GameTree.IsSubtree (.chance n prob next) sub
  | decision {i u next} (a : A i u) {sub} :
      GameTree.IsSubtree (next a) sub → GameTree.IsSubtree (.decision i u next) sub

/-- `sub` is a *proper subgame* of `t` if it is a subtree of `t` closed under information sets:
every information set `(i, u)` occurring in `sub` contains all of its decision nodes from `t`. -/
def GameTree.IsProperSubgame [∀ i u, Fintype (A i u)]
    (t sub : GameTree ι I A) : Prop :=
  GameTree.IsSubtree t sub ∧
  ∀ (i : ι) (u : I i), GameTree.nodesAt sub i u ≠ [] →
    (GameTree.nodesAt sub i u).length = (GameTree.nodesAt t i u).length

/-- A behavioral strategy profile `b` is an *imperfect-information subgame-perfect equilibrium*
of `GameTree t` if its restriction to every proper subgame is a full behavioral Nash equilibrium
of that subgame. -/
def GameTree.IsImperfectInfoSPE [DecidableEq ι] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (b : ∀ i (u : I i), A i u → ℝ) : Prop :=
  (∀ i u, b i u ∈ simplex (A i u)) ∧
  ∀ sub : GameTree ι I A, GameTree.IsProperSubgame t sub → GameTree.IsBehavioralNE sub b

private lemma nodesAtAux_length_indep [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι) (u : I i) (cw cw' : ℝ)
      (ms ms' : List (Σ (j : ι) (v : I j), A j v)),
      (GameTree.nodesAtAux i u t cw ms).length = (GameTree.nodesAtAux i u t cw' ms').length
  | .terminal _, _, _, _, _, _, _ => rfl
  | .chance _ prob next, i, u, cw, cw', ms, ms' => by
      simp only [GameTree.nodesAtAux, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun c _ ↦ ?_
      exact nodesAtAux_length_indep (next c) i u (cw * prob c) (cw' * prob c) ms ms'
  | .decision j v next, i, u, cw, cw', ms, ms' => by
      classical
      dsimp only [GameTree.nodesAtAux]
      have hrest : ((Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
          GameTree.nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])).length =
          ((Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
          GameTree.nodesAtAux i u (next a) cw' (ms' ++ [⟨j, v, a⟩])).length := by
        simp only [List.length_flatMap]
        congr 1
        refine List.map_congr_left fun a _ ↦ ?_
        exact nodesAtAux_length_indep (next a) i u cw cw' _ _
      split_ifs <;> simp [hrest]

private lemma nodesAt_chance_length [∀ j v, Fintype (A j v)]
    (n : ℕ) (prob : Fin (n + 1) → ℝ) (next : Fin (n + 1) → GameTree ι I A)
    (i : ι) (u : I i) :
    (GameTree.nodesAt (.chance n prob next) i u).length =
      ∑ c : Fin (n + 1), (GameTree.nodesAt (next c) i u).length := by
  simp only [GameTree.nodesAt, GameTree.nodesAtAux, List.length_flatMap]
  rw [Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact nodesAtAux_length_indep (next c) i u (1 * prob c) 1 [] []

private lemma nodesAt_decision_length [∀ j v, Fintype (A j v)]
    (j : ι) (v : I j) (next : A j v → GameTree ι I A) (i : ι) (u : I i) :
    (GameTree.nodesAt (.decision j v next) i u).length =
      (open scoped Classical in if (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩ then 1 else 0) +
        ∑ a : A j v, (GameTree.nodesAt (next a) i u).length := by
  classical
  dsimp only [GameTree.nodesAt, GameTree.nodesAtAux]
  have hsum : ((Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
      GameTree.nodesAtAux i u (next a) 1 [⟨j, v, a⟩]).length =
      ∑ a : A j v, (GameTree.nodesAt (next a) i u).length := by
    rw [List.length_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact nodesAtAux_length_indep (next a) i u 1 1 [⟨j, v, a⟩] []
  split_ifs with h
  · rw [List.length_cons]; simp only [List.nil_append]; rw [hsum, add_comm]; rfl
  · simp only [List.nil_append]; rw [zero_add, hsum]; rfl

private lemma nodesAt_length_le_of_isSubtree [∀ j v, Fintype (A j v)]
    {t sub : GameTree ι I A} (hsub : GameTree.IsSubtree t sub) (i : ι) (u : I i) :
    (GameTree.nodesAt sub i u).length ≤ (GameTree.nodesAt t i u).length := by
  induction hsub with
  | refl _ => exact le_rfl
  | @chance n prob next c _ _ ih =>
      rw [nodesAt_chance_length]
      exact ih.trans (Finset.single_le_sum (f := fun c' ↦ (GameTree.nodesAt (next c') i u).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))
  | @decision j v next a _ _ ih =>
      rw [nodesAt_decision_length]
      refine ih.trans ?_
      have hle : (GameTree.nodesAt (next a) i u).length ≤
          ∑ a', (GameTree.nodesAt (next a') i u).length :=
        Finset.single_le_sum (f := fun a' ↦ (GameTree.nodesAt (next a') i u).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega

private lemma evalBehavioral_eq_of_eq_on_nodesAt [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (b b' : ∀ j (v : I j), A j v → ℝ) (i : ι),
      (∀ (j : ι) (v : I j), GameTree.nodesAt t j v ≠ [] → b' j v = b j v) →
      GameTree.evalBehavioral t b' i = GameTree.evalBehavioral t b i
  | .terminal _, _, _, _, _ => rfl
  | .chance n prob next, b, b', i, heq => by
      simp only [GameTree.evalBehavioral]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
      refine evalBehavioral_eq_of_eq_on_nodesAt (next c) b b' i fun j v hne ↦ heq j v ?_
      intro hempty
      have hlen := nodesAt_chance_length n prob next j v
      have hpos : 0 < (GameTree.nodesAt (next c) j v).length := List.length_pos_of_ne_nil hne
      have hle : (GameTree.nodesAt (next c) j v).length ≤
          ∑ c', (GameTree.nodesAt (next c') j v).length :=
        Finset.single_le_sum (f := fun c' ↦ (GameTree.nodesAt (next c') j v).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      rw [hempty, List.length_nil] at hlen
      omega
  | .decision j v next, b, b', i, heq => by
      classical
      simp only [GameTree.evalBehavioral]
      have hne_root : GameTree.nodesAt (.decision j v next) j v ≠ [] := by
        intro hempty
        have hlen := nodesAt_decision_length j v next j v
        rw [hempty, List.length_nil] at hlen
        simp only [↓reduceIte] at hlen
        omega
      rw [heq j v hne_root]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      refine evalBehavioral_eq_of_eq_on_nodesAt (next a) b b' i fun j' v' hne ↦ heq j' v' ?_
      intro hempty
      have hlen := nodesAt_decision_length j v next j' v'
      have hpos : 0 < (GameTree.nodesAt (next a) j' v').length := List.length_pos_of_ne_nil hne
      have hle : (GameTree.nodesAt (next a) j' v').length ≤
          ∑ a', (GameTree.nodesAt (next a') j' v').length :=
        Finset.single_le_sum (f := fun a' ↦ (GameTree.nodesAt (next a') j' v').length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      rw [hempty, List.length_nil] at hlen
      omega

private lemma evalBehavioral_update_on_subgame_pos [∀ j v, Fintype (A j v)]
    {t sub : GameTree ι I A} (hsub : GameTree.IsProperSubgame t sub)
    (ht_valid : t.ChanceValid)
    (b b' : ∀ j (v : I j), A j v → ℝ) (hb_nn : ∀ j v a, 0 ≤ b j v a) (i : ι)
    (hdiff : ∀ (j : ι) (v : I j), b' j v ≠ b j v → GameTree.nodesAt sub j v ≠ []) :
    ∃ w : ℝ, 0 ≤ w ∧
      (t.ChancePos → (∀ j v a, 0 < b j v a) → 0 < w) ∧
      GameTree.evalBehavioral t b' i - GameTree.evalBehavioral t b i =
        w * (GameTree.evalBehavioral sub b' i - GameTree.evalBehavioral sub b i) := by
  have htree := hsub.1
  have hclosed := hsub.2
  clear hsub
  induction htree with
  | refl _ =>
      exact ⟨1, zero_le_one, fun _ _ ↦ zero_lt_one, by ring⟩
  | @chance n prob next c sub hsub' ih =>
      have hclosed' : ∀ (j : ι) (v : I j), GameTree.nodesAt sub j v ≠ [] →
          (GameTree.nodesAt sub j v).length = (GameTree.nodesAt (next c) j v).length := by
        intro j v hne
        have hle1 := nodesAt_length_le_of_isSubtree hsub' j v
        have hlen := nodesAt_chance_length n prob next j v
        have hle2 : (GameTree.nodesAt (next c) j v).length ≤
            ∑ c', (GameTree.nodesAt (next c') j v).length :=
          Finset.single_le_sum (f := fun c' ↦ (GameTree.nodesAt (next c') j v).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
        have heq := hclosed j v hne
        omega
      obtain ⟨w', hw'_nn, hw'_pos, hw'_eq⟩ := ih (ht_valid.2.2 c) hdiff hclosed'
      have hother : ∀ c' : Fin (n + 1), c' ≠ c →
          GameTree.evalBehavioral (next c') b' i = GameTree.evalBehavioral (next c') b i := by
        intro c' hc'
        refine evalBehavioral_eq_of_eq_on_nodesAt (next c') b b' i fun j v hne ↦ ?_
        by_contra hne_b
        have hne_sub := hdiff j v hne_b
        have heq := hclosed j v hne_sub
        have hlen := nodesAt_chance_length n prob next j v
        have hle_sub := nodesAt_length_le_of_isSubtree hsub' j v
        have hpos' : 0 < (GameTree.nodesAt (next c') j v).length := List.length_pos_of_ne_nil hne
        have hpair : (GameTree.nodesAt (next c) j v).length +
            (GameTree.nodesAt (next c') j v).length ≤
            ∑ d : Fin (n + 1), (GameTree.nodesAt (next d) j v).length := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
          exact Nat.add_le_add_left
            (Finset.single_le_sum (f := fun d ↦ (GameTree.nodesAt (next d) j v).length)
              (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩)) _
        omega
      refine ⟨prob c * w', mul_nonneg (ht_valid.1 c) hw'_nn, ?_, ?_⟩
      · intro hpos hb_pos
        exact mul_pos (hpos.1 c) (hw'_pos (hpos.2.2 c) hb_pos)
      · simp only [GameTree.evalBehavioral]
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
        have hsum0 : ∑ c' ∈ Finset.univ.erase c,
            (prob c' * GameTree.evalBehavioral (next c') b' i -
             prob c' * GameTree.evalBehavioral (next c') b i) = 0 := by
          refine Finset.sum_eq_zero fun c' hc' ↦ ?_
          rw [hother c' (Finset.ne_of_mem_erase hc'), sub_self]
        rw [hsum0, add_zero, ← mul_sub, hw'_eq]
        ring
  | @decision j v next a sub hsub' ih =>
      classical
      have hclosed' : ∀ (j' : ι) (v' : I j'), GameTree.nodesAt sub j' v' ≠ [] →
          (GameTree.nodesAt sub j' v').length = (GameTree.nodesAt (next a) j' v').length := by
        intro j' v' hne
        have hle1 := nodesAt_length_le_of_isSubtree hsub' j' v'
        have hlen := nodesAt_decision_length j v next j' v'
        have hle2 : (GameTree.nodesAt (next a) j' v').length ≤
            ∑ a', (GameTree.nodesAt (next a') j' v').length :=
          Finset.single_le_sum (f := fun a' ↦ (GameTree.nodesAt (next a') j' v').length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        have heq := hclosed j' v' hne
        omega
      obtain ⟨w', hw'_nn, hw'_pos, hw'_eq⟩ := ih (ht_valid a) hdiff hclosed'
      have hroot_eq : b' j v = b j v := by
        by_contra hne_b
        have hne_sub := hdiff j v hne_b
        have heq := hclosed j v hne_sub
        have hlen := nodesAt_decision_length j v next j v
        have hle_sub := nodesAt_length_le_of_isSubtree hsub' j v
        have hle_a : (GameTree.nodesAt (next a) j v).length ≤
            ∑ a', (GameTree.nodesAt (next a') j v).length :=
          Finset.single_le_sum (f := fun a' ↦ (GameTree.nodesAt (next a') j v).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        simp only [↓reduceIte] at hlen
        omega
      have hother : ∀ a' : A j v, a' ≠ a →
          GameTree.evalBehavioral (next a') b' i = GameTree.evalBehavioral (next a') b i := by
        intro a' ha'
        refine evalBehavioral_eq_of_eq_on_nodesAt (next a') b b' i fun j' v' hne ↦ ?_
        by_contra hne_b
        have hne_sub := hdiff j' v' hne_b
        have heq := hclosed j' v' hne_sub
        have hlen := nodesAt_decision_length j v next j' v'
        have hle_sub := nodesAt_length_le_of_isSubtree hsub' j' v'
        have hpos' : 0 < (GameTree.nodesAt (next a') j' v').length := List.length_pos_of_ne_nil hne
        have hpair : (GameTree.nodesAt (next a) j' v').length +
            (GameTree.nodesAt (next a') j' v').length ≤
            ∑ d : A j v, (GameTree.nodesAt (next d) j' v').length := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          exact Nat.add_le_add_left
            (Finset.single_le_sum (f := fun d ↦ (GameTree.nodesAt (next d) j' v').length)
              (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨ha', Finset.mem_univ a'⟩)) _
        omega
      refine ⟨b j v a * w', mul_nonneg (hb_nn j v a) hw'_nn, ?_, ?_⟩
      · intro hpos hb_pos
        exact mul_pos (hb_pos j v a) (hw'_pos (hpos a) hb_pos)
      · simp only [GameTree.evalBehavioral, hroot_eq]
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hsum0 : ∑ a' ∈ Finset.univ.erase a,
            (b j v a' * GameTree.evalBehavioral (next a') b' i -
             b j v a' * GameTree.evalBehavioral (next a') b i) = 0 := by
          refine Finset.sum_eq_zero fun a' ha' ↦ ?_
          rw [hother a' (Finset.ne_of_mem_erase ha'), sub_self]
        rw [hsum0, add_zero, ← mul_sub, hw'_eq]
        ring

private def filterMoves [DecidableEq ι] (i : ι)
    (ms : List (Σ (j : ι) (v : I j), A j v)) : List (Σ v : I i, A i v) :=
  ms.filterMap fun m ↦
    if h : m.1 = i then some (h ▸ (⟨m.2.1, m.2.2⟩ : Σ v : I m.1, A m.1 v)) else none

private lemma filterMoves_append [DecidableEq ι] (i : ι)
    (ms₁ ms₂ : List (Σ (j : ι) (v : I j), A j v)) :
    filterMoves i (ms₁ ++ ms₂) = filterMoves i ms₁ ++ filterMoves i ms₂ := by
  simp [filterMoves]

private lemma filterMoves_singleton_self [DecidableEq ι] (i : ι) (v : I i) (a : A i v) :
    filterMoves i [⟨i, v, a⟩] = [⟨v, a⟩] := by
  simp [filterMoves]

private lemma filterMoves_singleton_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (v : I j) (a : A j v) :
    filterMoves i [⟨j, v, a⟩] = [] := by
  simp [filterMoves, h]

private lemma nodeWeight_eq_hist_mul_other [DecidableEq ι] (i : ι) {u : I i}
    (ν : GameTree.DecisionNode ι I A i u) (b : ∀ j (v : I j), A j v → ℝ) :
    GameTree.nodeWeight ν b =
      GameTree.histBehavWeight (filterMoves i ν.moves) b *
        (ν.chanceWeight * (ν.moves.map fun m ↦
          if m.1 = i then 1 else b m.1 m.2.1 m.2.2).prod) := by
  dsimp only [GameTree.nodeWeight, GameTree.histBehavWeight]
  have hprod : (ν.moves.map fun m ↦ b m.1 m.2.1 m.2.2).prod =
      ((filterMoves i ν.moves).map fun p ↦ b i p.1 p.2).prod *
        (ν.moves.map fun m ↦ if m.1 = i then 1 else b m.1 m.2.1 m.2.2).prod := by
    induction ν.moves with
    | nil => simp [filterMoves]
    | cons m ms ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih]
        rcases m with ⟨j, v, a⟩
        by_cases hji : j = i
        · subst hji
          have hcons : filterMoves j (⟨j, v, a⟩ :: ms) = ⟨v, a⟩ :: filterMoves j ms := by
            simp [filterMoves]
          rw [hcons]
          simp only [List.map_cons, List.prod_cons, ↓reduceIte, one_mul]
          ring
        · have hcons : filterMoves i (⟨j, v, a⟩ :: ms) = filterMoves i ms := by
            simp [filterMoves, hji]
          rw [hcons]
          simp only [hji, ↓reduceIte]
          ring
  rw [hprod]
  ring

private lemma filterMoves_eq_prior_of_mem_nodesAtAux [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] (i : ι) (prior : ∀ j, I j → List (Σ v : I j, A j v)) :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v))
      (cw : ℝ) (ms : List (Σ (j : ι) (v : I j), A j v)),
      (∀ j, h j = filterMoves j ms) →
      (∀ ℓ ∈ GameTree.leavesAux t h, ∀ (u : I i) p₁ p₂ (a : A i u),
        ℓ.hist i = p₁ ++ ⟨u, a⟩ :: p₂ → p₁ = prior i u) →
      ∀ (u : I i) (ν : GameTree.DecisionNode ι I A i u),
        ν ∈ GameTree.nodesAtAux i u t cw ms → filterMoves i ν.moves = prior i u
  | .terminal _, _, _, _, _, _, _, _, hν => by simp [GameTree.nodesAtAux] at hν
  | .chance _ prob next, h, cw, ms, hh, hpr, u, ν, hν => by
      simp only [GameTree.nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and] at hν
      rcases hν with ⟨c, hν⟩
      refine filterMoves_eq_prior_of_mem_nodesAtAux i prior (next c) h (cw * prob c) ms hh
        (fun ℓ hℓ ↦ ?_) u ν hν
      refine hpr ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ ?_
      simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        List.mem_map, true_and]
      exact ⟨c, ℓ, hℓ, rfl⟩
  | .decision j v next, h, cw, ms, hh, hpr, u, ν, hν => by
      classical
      have hrest : ∀ (a : A j v) (ν' : GameTree.DecisionNode ι I A i u),
          ν' ∈ GameTree.nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩]) →
          filterMoves i ν'.moves = prior i u := by
        intro a ν' hν'
        refine filterMoves_eq_prior_of_mem_nodesAtAux i prior (next a)
          (Function.update h j (h j ++ [⟨v, a⟩])) cw (ms ++ [⟨j, v, a⟩]) ?_ ?_ u ν' hν'
        · intro k
          by_cases hkj : k = j
          · subst hkj
            simp [Function.update_self, filterMoves_append, filterMoves_singleton_self, hh k]
          · rw [Function.update_of_ne hkj, hh k, filterMoves_append,
              filterMoves_singleton_ne (Ne.symm hkj), List.append_nil]
        · intro ℓ hℓ
          refine hpr ℓ ?_
          simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
            true_and]
          exact ⟨a, hℓ⟩
      dsimp only [GameTree.nodesAtAux] at hν
      split_ifs at hν with heq
      · rcases List.mem_cons.mp hν with rfl | hν'
        · have hji : j = i := congrArg Sigma.fst heq
          subst hji
          have hvu : v = u := by cases heq; rfl
          subst hvu
          let a₀ : A j v := Classical.arbitrary (A j v)
          have hne_l : GameTree.leavesAux (next a₀) (Function.update h j (h j ++ [⟨v, a₀⟩])) ≠
              [] := by
            have hgen : ∀ (t' : GameTree ι I A) (h' : ∀ k, List (Σ w : I k, A k w)),
                GameTree.leavesAux t' h' ≠ [] := fun t' ↦ by
              induction t' with
              | terminal _ => intro _; simp [GameTree.leavesAux]
              | chance _ _ _ ihc =>
                  intro h'
                  simp only [GameTree.leavesAux, ne_eq, List.flatMap_eq_nil_iff,
                    Finset.mem_toList, Finset.mem_univ, true_implies, List.map_eq_nil_iff,
                    not_forall]
                  exact ⟨0, ihc 0 h'⟩
              | decision p' u' _ ihd =>
                  intro h'
                  simp only [GameTree.leavesAux, ne_eq, List.flatMap_eq_nil_iff,
                    Finset.mem_toList, Finset.mem_univ, true_implies, not_forall]
                  exact ⟨Classical.arbitrary (A p' u'), ihd (Classical.arbitrary (A p' u')) _⟩
            exact hgen (next a₀) _
          rcases List.exists_cons_of_ne_nil hne_l with ⟨ℓ, _, hℓ_eq⟩
          have hℓ_mem : ℓ ∈ GameTree.leavesAux (next a₀)
              (Function.update h j (h j ++ [⟨v, a₀⟩])) := by simp [hℓ_eq]
          have hℓ_root : ℓ ∈ GameTree.leavesAux (.decision j v next) h := by
            simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and]
            exact ⟨a₀, hℓ_mem⟩
          have hsuf : ∀ (t' : GameTree ι I A) (h' : ∀ k, List (Σ w : I k, A k w)) ℓ',
              ℓ' ∈ GameTree.leavesAux t' h' → ∃ suf, ℓ'.hist j = h' j ++ suf := by
            intro t'
            induction t' with
            | terminal _ =>
                intro h' ℓ' hℓ'
                simp only [GameTree.leavesAux, List.mem_singleton] at hℓ'
                subst hℓ'; exact ⟨[], by simp⟩
            | chance _ _ _ ihc =>
                intro h' ℓ' hℓ'
                simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList,
                  Finset.mem_univ, List.mem_map, true_and] at hℓ'
                rcases hℓ' with ⟨c, ℓ'', hℓ'', rfl⟩
                exact ihc c h' ℓ'' hℓ''
            | decision k w _ ihd =>
                intro h' ℓ' hℓ'
                simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList,
                  Finset.mem_univ, true_and] at hℓ'
                rcases hℓ' with ⟨a, hℓ''⟩
                obtain ⟨suf, hsuf⟩ := ihd a (Function.update h' k (h' k ++ [⟨w, a⟩])) ℓ' hℓ''
                by_cases hkj : j = k
                · subst hkj
                  simp only [Function.update_self, List.append_assoc] at hsuf
                  exact ⟨[⟨w, a⟩] ++ suf, hsuf⟩
                · rw [Function.update_of_ne hkj] at hsuf
                  exact ⟨suf, hsuf⟩
          obtain ⟨suf, hsuf⟩ := hsuf (next a₀) (Function.update h j (h j ++ [⟨v, a₀⟩])) ℓ hℓ_mem
          simp only [Function.update_self, List.append_assoc, List.cons_append,
            List.nil_append] at hsuf
          have hEq := hpr ℓ hℓ_root v (h j) suf a₀ hsuf
          rw [← hh j]
          exact hEq
        · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν'
          rcases hν' with ⟨a, hν'⟩
          exact hrest a ν hν'
      · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν
        rcases hν with ⟨a, hν'⟩
        exact hrest a ν hν'

private lemma nodesAtAux_ne_nil_of_nodesAt_ne_nil [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (i : ι) (u : I i) (cw cw' : ℝ)
    (ms ms' : List (Σ (j : ι) (v : I j), A j v))
    (hne : GameTree.nodesAtAux i u t cw ms ≠ []) :
    GameTree.nodesAtAux i u t cw' ms' ≠ [] := by
  intro hempty
  have hlen := nodesAtAux_length_indep t i u cw cw' ms ms'
  rw [hempty, List.length_nil] at hlen
  exact hne (List.eq_nil_of_length_eq_zero hlen)

private lemma prior_len_lt_of_mem_cont [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] (i : ι) (prior : ∀ j, I j → List (Σ v : I j, A j v))
    (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v))
    (cw : ℝ) (ms : List (Σ (j : ι) (v : I j), A j v))
    (hh : ∀ j, h j = filterMoves j ms)
    (hpr : ∀ ℓ ∈ GameTree.leavesAux t h, ∀ (u : I i) p₁ p₂ (a : A i u),
      ℓ.hist i = p₁ ++ ⟨u, a⟩ :: p₂ → p₁ = prior i u)
    {u v : I i} {ν : GameTree.DecisionNode ι I A i u}
    (hν : ν ∈ GameTree.nodesAtAux i u t cw ms)
    (a : A i u) (hcont_ne : GameTree.nodesAt (ν.cont a) i v ≠ []) :
    (prior i u).length < (prior i v).length := by
  have hprefix_moves : ∀ (t' : GameTree ι I A) (h' : ∀ k, List (Σ w : I k, A k w))
      (cw' : ℝ) (ms' : List (Σ (j : ι) (w : I j), A j w))
      (_hh' : ∀ k, h' k = filterMoves k ms')
      (_hpr' : ∀ ℓ ∈ GameTree.leavesAux t' h', ∀ (w : I i) p₁ p₂ (a' : A i w),
        ℓ.hist i = p₁ ++ ⟨w, a'⟩ :: p₂ → p₁ = prior i w)
      {u' : I i} {ν' : GameTree.DecisionNode ι I A i u'},
      ν' ∈ GameTree.nodesAtAux i u' t' cw' ms' →
      ∀ (a' : A i u'), GameTree.nodesAt (ν'.cont a') i v ≠ [] →
        ∃ suf, prior i v = filterMoves i ν'.moves ++ ⟨u', a'⟩ :: suf := by
    intro t'
    induction t' with
    | terminal _ =>
        intro _ _ _ _ _ _ _ hν'
        simp [GameTree.nodesAtAux] at hν'
    | chance _ prob next ihc =>
        intro h' cw' ms' hh' hpr' u' ν' hν' a' hne
        simp only [GameTree.nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and] at hν'
        rcases hν' with ⟨c, hν'⟩
        refine ihc c h' (cw' * prob c) ms' hh' (fun ℓ hℓ ↦ hpr' ⟨prob c * ℓ.chanceWeight,
          ℓ.hist, ℓ.loss⟩ ?_) hν' a' hne
        simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          List.mem_map, true_and]
        exact ⟨c, ℓ, hℓ, rfl⟩
    | decision j w next ihd =>
        intro h' cw' ms' hh' hpr' u' ν' hν' a' hne
        classical
        have hstep : ∀ a₀ : A j w, ∀ (ν'' : GameTree.DecisionNode ι I A i u'),
            ν'' ∈ GameTree.nodesAtAux i u' (next a₀) cw' (ms' ++ [⟨j, w, a₀⟩]) →
            ∀ (a'' : A i u'), GameTree.nodesAt (ν''.cont a'') i v ≠ [] →
              ∃ suf, prior i v = filterMoves i ν''.moves ++ ⟨u', a''⟩ :: suf := by
          intro a₀ ν'' hν'' a'' hne''
          refine ihd a₀ (Function.update h' j (h' j ++ [⟨w, a₀⟩])) cw' (ms' ++ [⟨j, w, a₀⟩])
            ?_ ?_ hν'' a'' hne''
          · intro k
            by_cases hkj : k = j
            · subst hkj
              simp [Function.update_self, filterMoves_append, filterMoves_singleton_self, hh' k]
            · rw [Function.update_of_ne hkj, hh' k, filterMoves_append,
                filterMoves_singleton_ne (Ne.symm hkj), List.append_nil]
          · intro ℓ hℓ
            refine hpr' ℓ ?_
            simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and]
            exact ⟨a₀, hℓ⟩
        dsimp only [GameTree.nodesAtAux] at hν'
        split_ifs at hν' with heq
        · rcases List.mem_cons.mp hν' with rfl | hν''
          · have hji : j = i := congrArg Sigma.fst heq
            subst hji
            have hwu : w = u' := by cases heq; rfl
            subst hwu
            have hne_ext : GameTree.nodesAtAux j v (next a') cw' (ms' ++ [⟨j, w, a'⟩]) ≠ [] :=
              nodesAtAux_ne_nil_of_nodesAt_ne_nil (next a') j v 1 cw' [] (ms' ++ [⟨j, w, a'⟩]) hne
            rcases List.exists_cons_of_ne_nil hne_ext with ⟨νv, _, hνv_eq⟩
            have hνv_mem : νv ∈ GameTree.nodesAtAux j v (next a') cw' (ms' ++ [⟨j, w, a'⟩]) := by
              simp [hνv_eq]
            have hfilter_v := filterMoves_eq_prior_of_mem_nodesAtAux j prior (next a')
              (Function.update h' j (h' j ++ [⟨w, a'⟩])) cw' (ms' ++ [⟨j, w, a'⟩])
              (fun k ↦ by
                by_cases hkj : k = j
                · subst hkj
                  simp [Function.update_self, filterMoves_append, filterMoves_singleton_self, hh' k]
                · rw [Function.update_of_ne hkj, hh' k, filterMoves_append,
                    filterMoves_singleton_ne (Ne.symm hkj), List.append_nil])
              (fun ℓ hℓ ↦ hpr' ℓ (by
                simp only [GameTree.leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                exact ⟨a', hℓ⟩))
              v νv hνv_mem
            have hpref_v : ∀ (t'' : GameTree ι I A) (cw'' : ℝ)
                (ms'' : List (Σ (k : ι) (z : I k), A k z))
                (ν'' : GameTree.DecisionNode ι I A j v),
                ν'' ∈ GameTree.nodesAtAux j v t'' cw'' ms'' →
                ∃ s, ν''.moves = ms'' ++ s := by
              intro t''
              induction t'' with
              | terminal _ => intro _ _ _ hmem; simp [GameTree.nodesAtAux] at hmem
              | chance _ prob'' _ ihc' =>
                  intro cw'' ms'' ν'' hmem
                  simp only [GameTree.nodesAtAux, List.mem_flatMap, Finset.mem_toList,
                    Finset.mem_univ, true_and] at hmem
                  rcases hmem with ⟨c, hmem⟩
                  exact ihc' c (cw'' * prob'' c) ms'' ν'' hmem
              | decision k z _ ihd' =>
                  intro cw'' ms'' ν'' hmem
                  dsimp only [GameTree.nodesAtAux] at hmem
                  split_ifs at hmem
                  · rcases List.mem_cons.mp hmem with rfl | hmem'
                    · exact ⟨[], by simp⟩
                    · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                        true_and] at hmem'
                      rcases hmem' with ⟨a'', hmem'⟩
                      obtain ⟨s, hs⟩ := ihd' a'' cw'' (ms'' ++ [⟨k, z, a''⟩]) ν'' hmem'
                      exact ⟨⟨k, z, a''⟩ :: s, by simpa [List.append_assoc] using hs⟩
                  · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                      true_and] at hmem
                    rcases hmem with ⟨a'', hmem'⟩
                    obtain ⟨s, hs⟩ := ihd' a'' cw'' (ms'' ++ [⟨k, z, a''⟩]) ν'' hmem'
                    exact ⟨⟨k, z, a''⟩ :: s, by simpa [List.append_assoc] using hs⟩
            obtain ⟨s, hs⟩ := hpref_v (next a') cw' (ms' ++ [⟨j, w, a'⟩]) νv hνv_mem
            rw [hs, filterMoves_append, filterMoves_append, filterMoves_singleton_self] at hfilter_v
            exact ⟨filterMoves j s, by simpa [List.append_assoc] using hfilter_v.symm⟩
          · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν''
            rcases hν'' with ⟨a₀, hν''⟩
            exact hstep a₀ ν' hν'' a' hne
        · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν'
          rcases hν' with ⟨a₀, hν''⟩
          exact hstep a₀ ν' hν'' a' hne
  obtain ⟨suf, hsuf⟩ := hprefix_moves t h cw ms hh hpr hν a hcont_ne
  have hfm := filterMoves_eq_prior_of_mem_nodesAtAux i prior t h cw ms hh hpr u ν hν
  rw [hfm] at hsuf
  have := congrArg List.length hsuf
  simp at this
  omega

/-- **Single-to-full behavioral optimality under perfect recall (`[selten1975]`).**
Under `IsPerfectRecall`, any completely mixed behavioral profile `b` that is optimal against
single-information-set deviations inside a lower-bound polytope `lowerBoundSimplex (A i u) (d i u)`
is optimal against **all** full multi-information-set behavioral deviations by player `i` inside
those same polytopes. This differs from `[selten1975]` by proving the reduction directly over
`lowerBoundSimplex` polytopes via reverse induction on `(prior i u).length`. -/
@[main_result, cite selten1975 "Section 6, agent-normal-form optimality implies full behavioral
optimality under perfect recall" (relation := adapted)]
theorem single_dev_implies_full_dev_of_perfect_recall
    [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (b : ∀ i (u : I i), A i u → ℝ) (hb_pos : ∀ i u a, 0 < b i u a)
    (d : ∀ i (u : I i), A i u → ℝ)
    (hsingle : ∀ i u, ∀ q ∈ lowerBoundSimplex (A i u) (d i u),
      GameTree.evalBehavioral t b i ≤ GameTree.evalBehavioral t (GameTree.updateAt b i u q) i)
    (hb_mem : ∀ i u, b i u ∈ lowerBoundSimplex (A i u) (d i u))
    (i : ι) (q : ∀ u : I i, A i u → ℝ)
    (hq : ∀ u, q u ∈ lowerBoundSimplex (A i u) (d i u)) :
    GameTree.evalBehavioral t b i ≤ GameTree.evalBehavioral t (Function.update b i q) i := by
  have : ∀ j, Fintype (I j) := fun j ↦ Fintype.ofFinite (I j)
  classical
  have hnr : t.NoRepeat := GameTree.noRepeat_of_isPerfectRecall hpr
  obtain ⟨_, prior, hprior⟩ := hpr
  have hq_nn : ∀ u a, 0 ≤ q u a := fun u a ↦ (hq u).1.1 a
  have hmain : ∀ (n : ℕ) (q' : ∀ u : I i, A i u → ℝ),
      (∀ u, q' u ∈ lowerBoundSimplex (A i u) (d i u)) →
      (Finset.univ.filter fun u : I i ↦ q' u ≠ b i u).card ≤ n →
      GameTree.evalBehavioral t b i ≤ GameTree.evalBehavioral t (Function.update b i q') i := by
    intro n
    induction n with
    | zero =>
        intro q' _ hcard
        have hzero : (Finset.univ.filter fun u : I i ↦ q' u ≠ b i u) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have heq : Function.update b i q' = b := by
          funext j v
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            by_contra hne
            have hmem : v ∈ Finset.univ.filter (fun u : I j ↦ q' u ≠ b j u) := by simp [hne]
            rw [hzero] at hmem; simp at hmem
          · rw [Function.update_of_ne hj]
        rw [heq]
    | succ n ih =>
        intro q' hq' hcard
        let S : Finset (I i) := Finset.univ.filter fun u : I i ↦ q' u ≠ b i u
        by_cases hS : S.Nonempty
        · obtain ⟨u, huS, humax⟩ :=
            Finset.exists_max_image S (fun u ↦ (prior i u).length) hS
          let q'' : ∀ v : I i, A i v → ℝ := Function.update q' u (b i u)
          have hq''_mem : ∀ v, q'' v ∈ lowerBoundSimplex (A i v) (d i v) := by
            intro v
            by_cases hv : v = u
            · subst hv; simp only [q'', Function.update_self]; exact hb_mem i v
            · simp only [q'', Function.update_of_ne hv]; exact hq' v
          have hcard'' : (Finset.univ.filter fun v : I i ↦ q'' v ≠ b i v).card ≤ n := by
            have hsub : (Finset.univ.filter fun v : I i ↦ q'' v ≠ b i v) ⊆ S.erase u := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              have hvu : v ≠ u := by
                intro heq; subst heq; simp [q''] at hv
              simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hvu, by simpa [q'', hvu] using hv⟩
            have hle_erase : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem huS
            have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
            have hS_le : S.card ≤ n + 1 := hcard
            exact (Finset.card_le_card hsub).trans (by omega)
          have hstep_ih : GameTree.evalBehavioral t b i ≤
              GameTree.evalBehavioral t (Function.update b i q'') i :=
            ih q'' hq''_mem hcard''
          have hupd_eq : Function.update b i q' =
              GameTree.updateAt (Function.update b i q'') i u (q' u) := by
            funext j v a
            by_cases hji : j = i
            · subst hji
              by_cases hvu : v = u
              · subst hvu; simp [GameTree.updateAt]
              · simp [GameTree.updateAt, q'', hvu]
            · simp [GameTree.updateAt, hji]
          have hupd_self : Function.update b i q'' =
              GameTree.updateAt (Function.update b i q'') i u (b i u) := by
            funext j v a
            by_cases hji : j = i
            · subst hji
              by_cases hvu : v = u
              · subst hvu; simp [GameTree.updateAt, q'']
              · simp [GameTree.updateAt, hvu]
            · simp [GameTree.updateAt, hji]
          have hbase_self : b = GameTree.updateAt b i u (b i u) := by
            funext j v a
            by_cases hji : j = i
            · subst hji
              by_cases hvu : v = u
              · subst hvu; simp [GameTree.updateAt]
              · simp [GameTree.updateAt, hvu]
            · simp [GameTree.updateAt, hji]
          have hdiff_q := GameTree.evalBehavioral_updateAt_sub t hnr
            (Function.update b i q'') i u (q' u) (b i u) i
          rw [← hupd_eq, ← hupd_self] at hdiff_q
          have hdiff_b := GameTree.evalBehavioral_updateAt_sub t hnr
            b i u (q' u) (b i u) i
          rw [← hbase_self] at hdiff_b
          have hsingle_u : 0 ≤ GameTree.evalBehavioral t (GameTree.updateAt b i u (q' u)) i -
              GameTree.evalBehavioral t b i := sub_nonneg.mpr (hsingle i u (q' u) (hq' u))
          rw [hdiff_b] at hsingle_u
          have hcont_eq : ∀ ν ∈ GameTree.nodesAt t i u, ∀ a : A i u,
              GameTree.evalBehavioral (ν.cont a) (Function.update b i q'') i =
              GameTree.evalBehavioral (ν.cont a) b i := by
            intro ν hν a
            refine evalBehavioral_eq_of_eq_on_nodesAt (ν.cont a) b (Function.update b i q'') i
              fun j v hne ↦ ?_
            by_cases hji : j = i
            · subst hji
              rw [Function.update_self]
              by_contra hne_q
              have hvS : v ∈ S := by
                have hvu : v ≠ u := by intro heq; subst heq; simp [q''] at hne_q
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simpa [q'', hvu] using hne_q⟩
              have hlt := prior_len_lt_of_mem_cont j prior t (fun _ ↦ []) 1 []
                (fun _ ↦ rfl) (fun ℓ hℓ ↦ hprior ℓ hℓ j) hν a hne
              have hle := humax v hvS
              omega
            · rw [Function.update_of_ne hji]
          have hfactor_b : ((GameTree.nodesAt t i u).map fun ν ↦
              GameTree.nodeWeight ν b * ∑ a : A i u,
                (q' u a - b i u a) * GameTree.evalBehavioral (ν.cont a) b i).sum =
              GameTree.histBehavWeight (prior i u) b *
                ((GameTree.nodesAt t i u).map fun ν ↦
                  (ν.chanceWeight * (ν.moves.map fun m ↦
                    if m.1 = i then 1 else b m.1 m.2.1 m.2.2).prod) *
                    ∑ a : A i u,
                      (q' u a - b i u a) * GameTree.evalBehavioral (ν.cont a) b i).sum := by
            have hmap : ((GameTree.nodesAt t i u).map fun ν ↦
                GameTree.nodeWeight ν b * ∑ a : A i u,
                  (q' u a - b i u a) * GameTree.evalBehavioral (ν.cont a) b i) =
                ((GameTree.nodesAt t i u).map fun ν ↦
                  GameTree.histBehavWeight (prior i u) b *
                    ((ν.chanceWeight * (ν.moves.map fun m ↦
                      if m.1 = i then 1 else b m.1 m.2.1 m.2.2).prod) *
                      ∑ a : A i u, (q' u a - b i u a) *
                        GameTree.evalBehavioral (ν.cont a) b i)) := by
              refine List.map_congr_left fun ν hν ↦ ?_
              have hfm := filterMoves_eq_prior_of_mem_nodesAtAux i prior t (fun _ ↦ []) 1 []
                (fun _ ↦ rfl) (fun ℓ hℓ ↦ hprior ℓ hℓ i) u ν hν
              rw [nodeWeight_eq_hist_mul_other i ν b, hfm]
              ring
            rw [hmap]
            induction (GameTree.nodesAt t i u) with
            | nil => simp
            | cons x xs ihs => simp [ihs, mul_add]
          have hfactor_q : ((GameTree.nodesAt t i u).map fun ν ↦
              GameTree.nodeWeight ν (Function.update b i q'') * ∑ a : A i u,
                (q' u a - b i u a) *
                  GameTree.evalBehavioral (ν.cont a) (Function.update b i q'') i).sum =
              GameTree.histBehavWeight (prior i u) (Function.update b i q'') *
                ((GameTree.nodesAt t i u).map fun ν ↦
                  (ν.chanceWeight * (ν.moves.map fun m ↦
                    if m.1 = i then 1 else b m.1 m.2.1 m.2.2).prod) *
                    ∑ a : A i u,
                      (q' u a - b i u a) * GameTree.evalBehavioral (ν.cont a) b i).sum := by
            have hmap : ((GameTree.nodesAt t i u).map fun ν ↦
                GameTree.nodeWeight ν (Function.update b i q'') * ∑ a : A i u,
                  (q' u a - b i u a) *
                    GameTree.evalBehavioral (ν.cont a) (Function.update b i q'') i) =
                ((GameTree.nodesAt t i u).map fun ν ↦
                  GameTree.histBehavWeight (prior i u) (Function.update b i q'') *
                    ((ν.chanceWeight * (ν.moves.map fun m ↦
                      if m.1 = i then 1 else b m.1 m.2.1 m.2.2).prod) *
                      ∑ a : A i u, (q' u a - b i u a) *
                        GameTree.evalBehavioral (ν.cont a) b i)) := by
              refine List.map_congr_left fun ν hν ↦ ?_
              have hfm := filterMoves_eq_prior_of_mem_nodesAtAux i prior t (fun _ ↦ []) 1 []
                (fun _ ↦ rfl) (fun ℓ hℓ ↦ hprior ℓ hℓ i) u ν hν
              rw [nodeWeight_eq_hist_mul_other i ν (Function.update b i q''), hfm]
              have hother_eq : (ν.moves.map fun m ↦
                  if m.1 = i then 1 else Function.update b i q'' m.1 m.2.1 m.2.2) =
                  (ν.moves.map fun m ↦ if m.1 = i then 1 else b m.1 m.2.1 m.2.2) := by
                refine List.map_congr_left fun m _ ↦ ?_
                by_cases hmi : m.1 = i
                · simp [hmi]
                · simp [Function.update_of_ne hmi]
              rw [hother_eq]
              have hsum_eq : ∑ a : A i u, (q' u a - b i u a) *
                    GameTree.evalBehavioral (ν.cont a) (Function.update b i q'') i =
                  ∑ a : A i u, (q' u a - b i u a) * GameTree.evalBehavioral (ν.cont a) b i :=
                Finset.sum_congr rfl fun a _ ↦ by rw [hcont_eq ν hν a]
              rw [hsum_eq]
              ring
            rw [hmap]
            induction (GameTree.nodesAt t i u) with
            | nil => simp
            | cons x xs ihs => simp [ihs, mul_add]
          rw [hfactor_b] at hsingle_u
          have hhb_pos : 0 < GameTree.histBehavWeight (prior i u) b := by
            dsimp only [GameTree.histBehavWeight]
            refine List.prod_pos fun x hx ↦ ?_
            rw [List.mem_map] at hx
            rcases hx with ⟨p, _, rfl⟩
            exact hb_pos i p.1 p.2
          have hinner_nn := nonneg_of_mul_nonneg_right hsingle_u hhb_pos
          have hhq_nn : 0 ≤ GameTree.histBehavWeight (prior i u) (Function.update b i q'') := by
            dsimp only [GameTree.histBehavWeight]
            refine List.prod_nonneg fun x hx ↦ ?_
            rw [List.mem_map] at hx
            rcases hx with ⟨p, _, rfl⟩
            rw [Function.update_self]
            rcases p with ⟨pu, pa⟩
            by_cases hpu : pu = u
            · subst hpu; simp [q'', (hb_pos i pu pa).le]
            · simp [q'', Function.update_of_ne hpu, (hq' pu).1.1 pa]
          have hstep_q : 0 ≤ GameTree.evalBehavioral t (Function.update b i q') i -
              GameTree.evalBehavioral t (Function.update b i q'') i := by
            rw [hdiff_q, hfactor_q]
            exact mul_nonneg hhq_nn hinner_nn
          linarith
        · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          have heq : Function.update b i q' = b := by
            funext j v
            by_cases hj : j = i
            · subst hj
              rw [Function.update_self]
              by_contra hne
              have hmem : v ∈ S := by simp [S, hne]
              rw [hzero] at hmem; simp at hmem
            · rw [Function.update_of_ne hj]
          rw [heq]
  exact hmain (Finset.univ.filter fun u : I i ↦ q u ≠ b i u).card q hq le_rfl

/-- **Extensive-form trembling-hand perfection implies imperfect-information subgame perfection
(`[selten1975]`).** On every finite perfect-recall extensive-form game with strictly positive
chance probabilities, every extensive-form THP equilibrium is a full behavioral Nash equilibrium
on every proper (info-set-closed) subgame. This differs from `[selten1975]` by establishing full
multi-info-set behavioral optimality on every info-set-closed subtree directly from the
lower-bound trembling sequence. -/
@[main_result, cite selten1975 "Section 6, extensive-form THP implies subgame perfection"
  (relation := adapted)]
theorem imperfect_info_spe_of_extensive_form_thp
    [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (hpr : t.IsPerfectRecall)
    {b : ∀ i (u : I i), A i u → ℝ} (hthp : GameTree.IsExtensiveFormTHP t b) :
    GameTree.IsImperfectInfoSPE t b := by
  classical
  obtain ⟨d, bSeq, hd_pos, hd_sum, hd_lim, hbSeq_mem, hbSeq_opt, hbSeq_lim⟩ := hthp
  have ht_valid : t.ChanceValid := by
    have haux : ∀ t' : GameTree ι I A, t'.ChancePos → t'.ChanceValid := fun t' ↦ by
      induction t' with
      | terminal _ => intro _; trivial
      | chance _ _ _ ih => intro hp; exact ⟨fun c ↦ (hp.1 c).le, hp.2.1, fun c ↦ ih c (hp.2.2 c)⟩
      | decision _ _ _ ih => intro hp; exact fun a ↦ ih a (hp a)
    exact haux t hpos
  have hb_mem : ∀ i u, b i u ∈ simplex (A i u) := fun i u ↦
    isClosed_simplex.mem_of_tendsto (tendsto_pi_nhds.mpr fun a ↦ hbSeq_lim i u a)
      (Eventually.of_forall fun n ↦ (hbSeq_mem n i u).1)
  refine ⟨hb_mem, fun sub hsub ↦ ⟨hb_mem, fun i q hq ↦ ?_⟩⟩
  let qSeq : ℕ → ∀ u : I i, A i u → ℝ := fun n u a ↦
    (1 - ∑ a' : A i u, d n i u a') * q u a + d n i u a
  have hqSeq_mem : ∀ n u, qSeq n u ∈ lowerBoundSimplex (A i u) (d n i u) := by
    intro n u
    have hrem_nn : 0 ≤ 1 - ∑ a' : A i u, d n i u a' := sub_nonneg.mpr (hd_sum n i u)
    refine ⟨mem_simplex.mpr ⟨fun a ↦ add_nonneg (mul_nonneg hrem_nn ((hq u).1 a))
      (hd_pos n i u a).le, ?_⟩, fun a ↦ ?_⟩
    · simp only [qSeq, Finset.sum_add_distrib, ← Finset.mul_sum, (hq u).2, mul_one]
      ring
    · dsimp only [qSeq]
      linarith [mul_nonneg hrem_nn ((hq u).1 a)]
  have hqSeq_lim : ∀ u a, Tendsto (fun n ↦ qSeq n u a) atTop (𝓝 (q u a)) := by
    intro u a
    have hsum_lim : Tendsto (fun n ↦ ∑ a' : A i u, d n i u a') atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (A i u)) fun a' _ ↦ hd_lim i u a'
      simpa using this
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hsum_lim).mul_const (q u a)).add
      (hd_lim i u a)
    simpa [qSeq] using h1
  let bSub : ℕ → ∀ j (v : I j), A j v → ℝ := fun n ↦
    Function.update (bSeq n) i (fun v ↦ if GameTree.nodesAt sub i v ≠ [] then qSeq n v else
      bSeq n i v)
  have hstep : ∀ n, GameTree.evalBehavioral sub (bSeq n) i ≤
      GameTree.evalBehavioral sub (Function.update (bSeq n) i (qSeq n)) i := by
    intro n
    have hbSeq_pos : ∀ j v a, 0 < bSeq n j v a :=
      fun j v a ↦ lt_of_lt_of_le (hd_pos n j v a) ((hbSeq_mem n j v).2 a)
    have hfull := single_dev_implies_full_dev_of_perfect_recall t hpr (bSeq n) hbSeq_pos
      (d n) (hbSeq_opt n) (fun j v ↦ (hbSeq_mem n j v)) i
      (fun v ↦ if GameTree.nodesAt sub i v ≠ [] then qSeq n v else bSeq n i v)
      (fun v ↦ by
        split_ifs
        · exact hqSeq_mem n v
        · exact hbSeq_mem n i v)
    change GameTree.evalBehavioral t (bSeq n) i ≤ GameTree.evalBehavioral t (bSub n) i at hfull
    obtain ⟨w, _, hw_pos, hw_eq⟩ := evalBehavioral_update_on_subgame_pos hsub ht_valid
      (bSeq n) (bSub n) (fun j v a ↦ (hbSeq_pos j v a).le) i
      (fun j v hne ↦ by
        by_contra hempty
        apply hne
        by_cases hj : j = i
        · subst hj; simp [bSub, hempty]
        · simp [bSub, hj])
    have hw_gt : 0 < w := hw_pos hpos hbSeq_pos
    have hprod_nn : 0 ≤ w * (GameTree.evalBehavioral sub (bSub n) i -
        GameTree.evalBehavioral sub (bSeq n) i) := by
      linarith [hfull, hw_eq]
    have hsub_nn := nonneg_of_mul_nonneg_right hprod_nn hw_gt
    have hagree : GameTree.evalBehavioral sub (bSub n) i =
        GameTree.evalBehavioral sub (Function.update (bSeq n) i (qSeq n)) i :=
      evalBehavioral_eq_of_eq_on_nodesAt sub (Function.update (bSeq n) i (qSeq n)) (bSub n) i
        fun j v hne ↦ by
          by_cases hj : j = i
          · subst hj; simp [bSub, hne]
          · simp [bSub, hj]
    linarith [hsub_nn, hagree]
  have hcont_eval : ∀ (t' : GameTree ι I A) (f : ℕ → ∀ j (v : I j), A j v → ℝ)
      (g : ∀ j (v : I j), A j v → ℝ),
      (∀ j v a, Tendsto (fun n ↦ f n j v a) atTop (𝓝 (g j v a))) →
      Tendsto (fun n ↦ GameTree.evalBehavioral t' (f n) i) atTop
        (𝓝 (GameTree.evalBehavioral t' g i)) := by
    intro t'
    induction t' with
    | terminal _ => intro _ _ _; exact tendsto_const_nhds
    | chance _ _ next ihc =>
        intro f g hfg
        simp only [GameTree.evalBehavioral]
        exact tendsto_finsetSum _ fun c _ ↦ tendsto_const_nhds.mul (ihc c f g hfg)
    | decision j v next ihd =>
        intro f g hfg
        simp only [GameTree.evalBehavioral]
        exact tendsto_finsetSum _ fun a _ ↦ (hfg j v a).mul (ihd a f g hfg)
  have hL := hcont_eval sub bSeq b hbSeq_lim
  have hR := hcont_eval sub (fun n ↦ Function.update (bSeq n) i (qSeq n))
    (Function.update b i q) fun j v a ↦ by
      by_cases hj : j = i
      · subst hj; simpa [Function.update_self] using hqSeq_lim v a
      · simpa [Function.update_of_ne hj] using hbSeq_lim j v a
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hstep)

/-- **Existence of imperfect-information subgame-perfect equilibria (`[selten1975]`).** Every
finite perfect-recall extensive-form game with strictly positive chance probabilities admits a
behavioral strategy profile that is a Nash equilibrium on every proper (info-set-closed) subgame.
This differs from `exists_isExtensiveFormTHP` by establishing full multi-info-set behavioral
optimality on every proper subgame rather than only single-info-set trembling-hand optimality. -/
@[main_result, cite selten1975 "Section 6, existence of subgame-perfect equilibrium"
  (relation := adapted)]
theorem exists_imperfect_info_spe
    [Finite ι] [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (hpr : t.IsPerfectRecall) :
    ∃ b : ∀ i (u : I i), A i u → ℝ, GameTree.IsImperfectInfoSPE t b := by
  obtain ⟨b, hthp⟩ := exists_extensive_form_thp t hpr
  exact ⟨b, imperfect_info_spe_of_extensive_form_thp t hpos hpr hthp⟩

end ImperfectInfoSubgamePerfection

section InfiniteHorizonOneShotDeviation

/-- An infinite-horizon discounted extensive-form (multi-stage) game with arbitrary player set `ι`,
arbitrary (possibly infinite) action types `A : ι → Type*`, heterogeneous discount factors
`0 ≤ δ i < 1`, and uniformly bounded stage losses `|stageLoss i h a| ≤ M`. -/
structure InfiniteHorizonGame (ι : Type*) (A : ι → Type*) where
  /-- Discount factor for each player `i`. -/
  δ : ι → ℝ
  /-- Uniform bound on stage losses. -/
  M : ℝ
  /-- Stage loss suffered by player `i` at history `h` under joint action profile `a`. -/
  stageLoss : ι → List (∀ j, A j) → (∀ j, A j) → ℝ
  /-- Discount factors are nonnegative. -/
  δ_nonneg : ∀ i, 0 ≤ δ i
  /-- Discount factors are strictly less than `1`. -/
  δ_lt_one : ∀ i, δ i < 1
  /-- Loss bound is nonnegative. -/
  M_nonneg : 0 ≤ M
  /-- Stage losses are uniformly bounded by `M`. -/
  stageLoss_bound : ∀ i h a, |stageLoss i h a| ≤ M

namespace InfiniteHorizonGame

variable {ι : Type*} {A : ι → Type*}

/-- Pure strategy profile specifying an action for every player at every finite history. -/
abbrev Profile (ι : Type*) (A : ι → Type*) := ∀ i : ι, List (∀ j, A j) → A i

/-- Joint action selected by strategy profile `s` at history `h`. -/
def stepAction (s : Profile ι A) (h : List (∀ j, A j)) : ∀ j, A j :=
  fun j ↦ s j h

/-- History reached `t` stages after `h` under strategy profile `s`. -/
def playFrom (s : Profile ι A) (h : List (∀ j, A j)) : ℕ → List (∀ j, A j)
  | 0 => h
  | t + 1 => playFrom s h t ++ [stepAction s (playFrom s h t)]

lemma playFrom_length (s : Profile ι A) (h : List (∀ j, A j)) (t : ℕ) :
    (playFrom s h t).length = h.length + t := by
  induction t with
  | zero => simp [playFrom]
  | succ t ih => simp [playFrom, ih, add_assoc]

lemma playFrom_succ_shift (s : Profile ι A) (h : List (∀ j, A j)) (t : ℕ) :
    playFrom s h (t + 1) = playFrom s (h ++ [stepAction s h]) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change playFrom s h (t + 1) ++ [stepAction s (playFrom s h (t + 1))] =
        playFrom s (h ++ [stepAction s h]) t ++
          [stepAction s (playFrom s (h ++ [stepAction s h]) t)]
      rw [ih]

lemma playFrom_congr_of_length_ge (s₁ s₂ : Profile ι A) (h : List (∀ j, A j))
    (heq : ∀ h' : List (∀ j, A j), h.length ≤ h'.length → stepAction s₁ h' = stepAction s₂ h')
    (t : ℕ) :
    playFrom s₁ h t = playFrom s₂ h t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [playFrom, ih]
      have hlen : h.length ≤ (playFrom s₂ h t).length := by
        rw [playFrom_length]; omega
      rw [heq _ hlen]

/-- Discounted continuation loss of player `i` starting from history `h` under profile `s`. -/
noncomputable def contLoss (G : InfiniteHorizonGame ι A) (s : Profile ι A)
    (h : List (∀ j, A j)) (i : ι) : ℝ :=
  ∑' t : ℕ, G.δ i ^ t * G.stageLoss i (playFrom s h t) (stepAction s (playFrom s h t))

lemma summable_contLoss (G : InfiniteHorizonGame ι A) (s : Profile ι A)
    (h : List (∀ j, A j)) (i : ι) :
    Summable fun t : ℕ ↦
      G.δ i ^ t * G.stageLoss i (playFrom s h t) (stepAction s (playFrom s h t)) := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ G.δ i ^ t * G.M)
    ((summable_geometric_of_lt_one (G.δ_nonneg i) (G.δ_lt_one i)).mul_right G.M) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (G.δ_nonneg i) t)]
  exact mul_le_mul_of_nonneg_left (G.stageLoss_bound i _ _) (pow_nonneg (G.δ_nonneg i) t)

lemma contLoss_unfold (G : InfiniteHorizonGame ι A) (s : Profile ι A)
    (h : List (∀ j, A j)) (i : ι) :
    G.contLoss s h i =
      G.stageLoss i h (stepAction s h) +
        G.δ i * G.contLoss s (h ++ [stepAction s h]) i := by
  unfold contLoss
  rw [(G.summable_contLoss s h i).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ, mul_assoc]
  change G.stageLoss i h (stepAction s h) + _ = _
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  rw [playFrom_succ_shift s h t]
  ring

/-- One-shot deviation of player `i` at history `h₀` to action `a'`, reverting to `s i` at all
other histories. -/
noncomputable def oneShotDev [DecidableEq ι] (s : Profile ι A) (i : ι)
    (h₀ : List (∀ j, A j)) (a' : A i) : Profile ι A :=
  open scoped Classical in Function.update s i (Function.update (s i) h₀ a')

/-- A profile `s` is a *subgame-perfect equilibrium* of `G` if no player can strictly reduce its
discounted continuation loss after any finite history `h` via any full deviation strategy `s'`. -/
def IsInfiniteHorizonSPE [DecidableEq ι] (G : InfiniteHorizonGame ι A) (s : Profile ι A) : Prop :=
  ∀ (h : List (∀ j, A j)) (i : ι) (s' : List (∀ j, A j) → A i),
    G.contLoss s h i ≤ G.contLoss (Function.update s i s') h i

/-- A profile `s` has *no profitable one-shot deviation* if after every finite history `h`, no
player can strictly reduce its discounted continuation loss by changing only its action at `h`. -/
def HasNoOneShotDev [DecidableEq ι] (G : InfiniteHorizonGame ι A) (s : Profile ι A) : Prop :=
  ∀ (h : List (∀ j, A j)) (i : ι) (a' : A i),
    G.contLoss s h i ≤ G.contLoss (oneShotDev s i h a') h i

/-- **One-shot deviation principle for infinite-horizon discounted games (`[fudenberg1991]`).**
On any infinite-horizon game with arbitrary player set `ι`, arbitrary (possibly infinite) action
types `A : ι → Type*`, heterogeneous discount factors `0 ≤ δ i < 1`, and uniformly bounded stage
losses, a strategy profile `s` is subgame-perfect if and only if no player has a profitable one-shot
deviation at any finite history. This differs from the finite-horizon backward-induction version by
handling infinite horizons and general action spaces via finite-horizon truncation and geometric
tail bounds. -/
@[main_result, cite fudenberg1991 "Theorem 4.2, One-Shot Deviation Principle"
  (relation := adapted)]
theorem one_shot_deviation_principle [DecidableEq ι] (G : InfiniteHorizonGame ι A)
    (s : Profile ι A) :
    G.IsInfiniteHorizonSPE s ↔ G.HasNoOneShotDev s := by
  classical
  constructor
  · intro hspe h i a'
    exact hspe h i (Function.update (s i) h a')
  · intro hnod h i s'
    let splice : ℕ → List (∀ j, A j) → List (∀ j, A j) → A i :=
      fun T h₀ h' ↦ if h'.length < h₀.length + T then s' h' else s i h'
    have htrunc : ∀ (T : ℕ) (h₀ : List (∀ j, A j)),
        G.contLoss s h₀ i ≤ G.contLoss (Function.update s i (splice T h₀)) h₀ i := by
      intro T
      induction T with
      | zero =>
          intro h₀
          have hplay : ∀ t, playFrom (Function.update s i (splice 0 h₀)) h₀ t =
              playFrom s h₀ t := fun t ↦
            playFrom_congr_of_length_ge _ _ h₀ (fun h' hlen ↦ by
              funext j
              by_cases hj : j = i
              · subst hj; simp [stepAction, splice, not_lt.mpr (by omega)]
              · simp [stepAction, Function.update_of_ne hj]) t
          have hact : ∀ t, stepAction (Function.update s i (splice 0 h₀))
              (playFrom s h₀ t) = stepAction s (playFrom s h₀ t) := fun t ↦ by
            have hlen : h₀.length ≤ (playFrom s h₀ t).length := by rw [playFrom_length]; omega
            funext j
            by_cases hj : j = i
            · subst hj; simp [stepAction, splice, not_lt.mpr (by omega)]
            · simp [stepAction, Function.update_of_ne hj]
          exact le_of_eq (tsum_congr fun t ↦ by rw [hplay t, hact t])
      | succ T ih =>
          intro h₀
          let a' := s' h₀
          let s1 := oneShotDev s i h₀ a'
          let sT := Function.update s i (splice (T + 1) h₀)
          let h₁ := h₀ ++ [stepAction s1 h₀]
          have hact_eq : stepAction sT h₀ = stepAction s1 h₀ := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [sT, s1, oneShotDev, stepAction, splice, a']
            · simp [sT, s1, oneShotDev, stepAction, Function.update_of_ne hj]
          have hstep1 : G.contLoss s h₀ i ≤ G.contLoss s1 h₀ i := hnod h₀ i a'
          change G.contLoss s h₀ i ≤ G.contLoss sT h₀ i
          rw [G.contLoss_unfold sT h₀ i, hact_eq]
          rw [G.contLoss_unfold s1 h₀ i] at hstep1
          have htail_s1 : G.contLoss s1 h₁ i = G.contLoss s h₁ i := by
            have hplay : ∀ t, playFrom s1 h₁ t = playFrom s h₁ t := fun t ↦
              playFrom_congr_of_length_ge s1 s h₁ (fun h' hlen ↦ by
                have hne : h' ≠ h₀ := by
                  intro heq; subst heq; simp [h₁] at hlen
                funext j
                by_cases hj : j = i
                · subst hj; simp [s1, oneShotDev, stepAction, Function.update_of_ne hne]
                · simp [s1, oneShotDev, stepAction, Function.update_of_ne hj]) t
            have hact : ∀ t, stepAction s1 (playFrom s h₁ t) =
                stepAction s (playFrom s h₁ t) := fun t ↦ by
              have hne : playFrom s h₁ t ≠ h₀ := by
                intro heq
                have hlen := playFrom_length s h₁ t
                rw [heq] at hlen
                simp only [h₁, List.length_append, List.length_singleton] at hlen
                omega
              funext j
              by_cases hj : j = i
              · subst hj; simp [s1, oneShotDev, stepAction, Function.update_of_ne hne]
              · simp [s1, oneShotDev, stepAction, Function.update_of_ne hj]
            exact tsum_congr fun t ↦ by rw [hplay t, hact t]
          have htail_sT : G.contLoss sT h₁ i =
              G.contLoss (Function.update s i (splice T h₁)) h₁ i := by
            have hlen_eq : ∀ h' : List (∀ j, A j),
                (h'.length < h₀.length + (T + 1)) ↔ (h'.length < h₁.length + T) := fun h' ↦ by
              simp [h₁]; omega
            have hplay : ∀ t, playFrom sT h₁ t =
                playFrom (Function.update s i (splice T h₁)) h₁ t := fun t ↦
              playFrom_congr_of_length_ge _ _ h₁ (fun h' _ ↦ by
                funext j
                by_cases hj : j = i
                · subst hj; simp [sT, stepAction, splice, hlen_eq h']
                · simp [sT, stepAction, Function.update_of_ne hj]) t
            have hact : ∀ t, stepAction sT (playFrom (Function.update s i (splice T h₁)) h₁ t) =
                stepAction (Function.update s i (splice T h₁))
                  (playFrom (Function.update s i (splice T h₁)) h₁ t) := fun t ↦ by
              funext j
              by_cases hj : j = i
              · subst hj; simp [sT, stepAction, splice, hlen_eq _]
              · simp [sT, stepAction, Function.update_of_ne hj]
            exact tsum_congr fun t ↦ by rw [hplay t, hact t]
          rw [htail_s1] at hstep1
          rw [htail_sT]
          have hmul := mul_le_mul_of_nonneg_left (ih h₁) (G.δ_nonneg i)
          linarith [hstep1, hmul]
    have htail_bound : ∀ T : ℕ,
        G.contLoss (Function.update s i (splice T h)) h i -
          G.contLoss (Function.update s i s') h i ≤
          G.δ i ^ T * (2 * G.M / (1 - G.δ i)) := by
      intro T
      let sT := Function.update s i (splice T h)
      let sF := Function.update s i s'
      have hplay_lt : ∀ t < T, playFrom sT h t = playFrom sF h t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
            have iht' := iht (by omega)
            simp only [playFrom, iht']
            have hlen : (playFrom sF h t).length < h.length + T := by
              rw [playFrom_length]; omega
            have hact : stepAction sT (playFrom sF h t) = stepAction sF (playFrom sF h t) := by
              funext j
              by_cases hj : j = i
              · subst hj; simp [sT, sF, stepAction, splice, hlen]
              · simp [sT, sF, stepAction, Function.update_of_ne hj]
            rw [hact]
      have hsub_sum : G.contLoss sT h i - G.contLoss sF h i =
          ∑' t : ℕ, G.δ i ^ t *
            (G.stageLoss i (playFrom sT h t) (stepAction sT (playFrom sT h t)) -
             G.stageLoss i (playFrom sF h t) (stepAction sF (playFrom sF h t))) := by
        rw [contLoss, contLoss, ← (G.summable_contLoss sT h i).tsum_sub
          (G.summable_contLoss sF h i)]
        refine tsum_congr fun t ↦ by ring
      have hterm_zero : ∀ t < T, G.δ i ^ t *
          (G.stageLoss i (playFrom sT h t) (stepAction sT (playFrom sT h t)) -
           G.stageLoss i (playFrom sF h t) (stepAction sF (playFrom sF h t))) = 0 := by
        intro t ht
        have hp := hplay_lt t ht
        have hlen : (playFrom sF h t).length < h.length + T := by rw [playFrom_length]; omega
        have hact : stepAction sT (playFrom sF h t) = stepAction sF (playFrom sF h t) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [sT, sF, stepAction, splice, hlen]
          · simp [sT, sF, stepAction, Function.update_of_ne hj]
        rw [hp, hact, sub_self, mul_zero]
      have hterm_le : ∀ t : ℕ, G.δ i ^ t *
          (G.stageLoss i (playFrom sT h t) (stepAction sT (playFrom sT h t)) -
           G.stageLoss i (playFrom sF h t) (stepAction sF (playFrom sF h t))) ≤
          if t < T then 0 else G.δ i ^ t * (2 * G.M) := by
        intro t
        split_ifs with ht
        · rw [hterm_zero t ht]
        · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (G.δ_nonneg i) t)
          have h1 : G.stageLoss i (playFrom sT h t) (stepAction sT (playFrom sT h t)) ≤ G.M :=
            (abs_le.mp (G.stageLoss_bound i _ _)).2
          have h2 : -G.M ≤ G.stageLoss i (playFrom sF h t) (stepAction sF (playFrom sF h t)) :=
            (abs_le.mp (G.stageLoss_bound i _ _)).1
          linarith
      have hsum_dom : Summable fun t : ℕ ↦ if t < T then (0 : ℝ) else G.δ i ^ t * (2 * G.M) := by
        refine Summable.of_norm_bounded (g := fun t : ℕ ↦ G.δ i ^ t * (2 * G.M))
          ((summable_geometric_of_lt_one (G.δ_nonneg i) (G.δ_lt_one i)).mul_right (2 * G.M))
          fun t ↦ ?_
        split_ifs
        · simp only [norm_zero]
          exact mul_nonneg (pow_nonneg (G.δ_nonneg i) t) (by linarith [G.M_nonneg])
        · rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (pow_nonneg (G.δ_nonneg i) t) (by linarith [G.M_nonneg]))]
      rw [hsub_sum]
      calc ∑' t : ℕ, G.δ i ^ t *
              (G.stageLoss i (playFrom sT h t) (stepAction sT (playFrom sT h t)) -
               G.stageLoss i (playFrom sF h t) (stepAction sF (playFrom sF h t)))
          ≤ ∑' t : ℕ, if t < T then (0 : ℝ) else G.δ i ^ t * (2 * G.M) :=
            ((G.summable_contLoss sT h i).sub (G.summable_contLoss sF h i)
              |>.congr fun t ↦ by ring).tsum_le_tsum hterm_le hsum_dom
        _ = ∑' k : ℕ, G.δ i ^ (k + T) * (2 * G.M) := by
            rw [← hsum_dom.sum_add_tsum_nat_add T]
            have hfin0 : ∑ t ∈ Finset.range T,
                (if t < T then (0 : ℝ) else G.δ i ^ t * (2 * G.M)) = 0 :=
              Finset.sum_eq_zero fun t ht ↦ ite_eq_left_of_eq_true _ _
                (eq_true (Finset.mem_range.mp ht))
            rw [hfin0, zero_add]
            refine tsum_congr fun k ↦ ?_
            exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
        _ = G.δ i ^ T * (2 * G.M / (1 - G.δ i)) := by
            have hrew : (fun k : ℕ ↦ G.δ i ^ (k + T) * (2 * G.M)) =
                fun k : ℕ ↦ G.δ i ^ T * (2 * G.M) * G.δ i ^ k := by
              funext k; rw [pow_add]; ring
            rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (G.δ_nonneg i) (G.δ_lt_one i)]
            ring
    have hlim0 : Tendsto (fun T : ℕ ↦ G.δ i ^ T * (2 * G.M / (1 - G.δ i))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (G.δ_nonneg i) (G.δ_lt_one i)).mul_const
        (2 * G.M / (1 - G.δ i))
    have hle_seq : ∀ T : ℕ,
        G.contLoss s h i - G.contLoss (Function.update s i s') h i ≤
          G.δ i ^ T * (2 * G.M / (1 - G.δ i)) := fun T ↦ by
      linarith [htrunc T h, htail_bound T]
    linarith [ge_of_tendsto hlim0 (Eventually.of_forall hle_seq)]

end InfiniteHorizonGame

end InfiniteHorizonOneShotDeviation

end OptimizationDynamics.Game
