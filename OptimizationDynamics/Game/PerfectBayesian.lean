/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.ExtensiveForm
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.Game.TremblingHand

/-!
# Perfect Bayesian equilibrium in extensive-form games

This module formalizes Perfect Bayesian equilibrium (`10.15`) on finite imperfect-information
extensive-form game trees (`GameTree` from `ExtensiveForm.lean`):

1. **Decision-node decomposition**: `nodesAt t i u` collects all decision nodes belonging to
   information set `(i, u)` along with their root-to-node chance weight and move history. On any
   absentmindedness-free tree (`NoRepeat t`), deviating at `(i, u)` splits cleanly across
   `nodesAt t i u` (`evalBehavioral_updateAt_sub`).
2. **Perfect Bayesian equilibrium (`IsPerfectBayesianEquilibrium`)**: a behavioral strategy profile
   `b` and belief system `β` such that `b i u` minimizes expected continuation loss at every
   active information set `(i, u)` and `β i u` agrees with Bayes' rule at every positive-reach
   information set.
3. **Existence (`exists_isPerfectBayesianEquilibrium`)**: proved via agent-normal-form VI
   perturbations on `perturbedSimplex` and compactness extraction.
-/

@[expose] public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game.GameTree

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- Every chance node has strictly positive probabilities summing to `1`. -/
def ChancePos : GameTree ι I A → Prop
  | .terminal _ => True
  | .chance _ prob next => (∀ c, 0 < prob c) ∧ (∑ c, prob c = 1) ∧ ∀ c, ChancePos (next c)
  | .decision _ _ next => ∀ a, ChancePos (next a)

/-- Transport an action along an equality of `(player, infoSet)` pairs. -/
def castAction {j : ι} {v : I j} {i : ι} {u : I i}
    (h : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩) : A i u → A j v := by
  cases h
  exact id

/-- Inverse action transport along an equality of `(player, infoSet)` pairs. -/
def castActionSymm {j : ι} {v : I j} {i : ι} {u : I i}
    (h : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩) : A j v → A i u := by
  cases h
  exact id

@[simp]
lemma castAction_rfl {i : ι} {u : I i} (a : A i u) :
    castAction (A := A) (rfl : (⟨i, u⟩ : Σ k, I k) = ⟨i, u⟩) a = a := rfl

@[simp]
lemma castActionSymm_rfl {i : ι} {u : I i} (a : A i u) :
    castActionSymm (A := A) (rfl : (⟨i, u⟩ : Σ k, I k) = ⟨i, u⟩) a = a := rfl

/-- Decision node at player `i`'s information set `u`, storing the path's accumulated chance
weight, the sequence of player choices reaching the node, and the continuation subtrees. -/
structure DecisionNode (ι : Type*) (I : ι → Type*) (A : ∀ i, I i → Type*)
    (i : ι) (u : I i) where
  /-- Product of chance probabilities from the root to this node. -/
  chanceWeight : ℝ
  /-- Ordered sequence of `(player, infoSet, action)` moves from the root to this node. -/
  moves : List (Σ (j : ι) (v : I j), A j v)
  /-- Continuation game tree after each available action `a : A i u`. -/
  cont : A i u → GameTree ι I A

/-- Collect all decision nodes belonging to `(i, u)` in subtree `t`, starting from accumulated
chance weight `cw` and prior moves `ms`. -/
noncomputable def nodesAtAux [∀ i u, Fintype (A i u)] (i : ι) (u : I i) :
    GameTree ι I A → ℝ → List (Σ (j : ι) (v : I j), A j v) →
      List (DecisionNode ι I A i u)
  | .terminal _, _, _ => []
  | .chance _ prob next, cw, ms =>
      (Finset.univ : Finset (Fin _)).toList.flatMap fun c ↦
        nodesAtAux i u (next c) (cw * prob c) ms
  | .decision j v next, cw, ms =>
      let rest := (Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
        nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])
      open scoped Classical in
      if h : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩ then
        ⟨cw, ms, fun a ↦ next (castAction h a)⟩ :: rest
      else rest

/-- All decision nodes belonging to `(i, u)` in `t` starting from the root. -/
noncomputable def nodesAt [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (i : ι) (u : I i) : List (DecisionNode ι I A i u) :=
  nodesAtAux i u t 1 []

/-- Reach probability weight of a decision node `ν` under behavioral profile `b`. -/
def nodeWeight {i : ι} {u : I i} (ν : DecisionNode ι I A i u)
    (b : ∀ j (v : I j), A j v → ℝ) : ℝ :=
  ν.chanceWeight * (ν.moves.map fun m ↦ b m.1 m.2.1 m.2.2).prod

/-- Total reach probability of information set `(i, u)` under behavioral profile `b`. -/
noncomputable def infoSetReachProb [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (b : ∀ j (v : I j), A j v → ℝ) (i : ι) (u : I i) : ℝ :=
  ((nodesAt t i u).map fun ν ↦ nodeWeight ν b).sum

/-- Expected continuation loss of player `i` at information set `u` under belief `β_iu`,
continuation behavioral profile `b`, and action distribution `q` at `(i, u)`. -/
noncomputable def expectedContLossAt [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (i : ι) (u : I i) (β_iu : Fin (nodesAt t i u).length → ℝ)
    (b : ∀ j (v : I j), A j v → ℝ) (q : A i u → ℝ) : ℝ :=
  ∑ k : Fin (nodesAt t i u).length,
    β_iu k * ∑ a : A i u, q a * evalBehavioral ((nodesAt t i u)[k].cont a) b i

/-- **Perfect Bayesian equilibrium (`10.15`, Fudenberg–Tirole).** A pair `(b, β)` of a
behavioral strategy profile `b` and a belief system `β` (over decision nodes reaching each
active information set) is a PBE if:
1. every `b i u` lies in the action simplex and every active `β i u` lies in the belief simplex;
2. `b i u` minimizes expected continuation loss given belief `β i u` at every active information
   set `(i, u)` (sequential rationality); and
3. at every information set reached with positive probability under `b`, `β i u` is determined by
   Bayes' rule (`nodeWeight / infoSetReachProb`). -/
def IsPerfectBayesianEquilibrium [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (b : ∀ i (u : I i), A i u → ℝ)
    (β : ∀ i (u : I i), Fin (nodesAt t i u).length → ℝ) : Prop :=
  (∀ i u, b i u ∈ simplex (A i u)) ∧
    (∀ i u, nodesAt t i u ≠ [] → β i u ∈ simplex (Fin (nodesAt t i u).length)) ∧
    (∀ i u, nodesAt t i u ≠ [] → ∀ q ∈ simplex (A i u),
      expectedContLossAt t i u (β i u) b (b i u) ≤ expectedContLossAt t i u (β i u) b q) ∧
    (∀ i u, 0 < infoSetReachProb t b i u → ∀ k : Fin (nodesAt t i u).length,
      β i u k = nodeWeight ((nodesAt t i u)[k]) b / infoSetReachProb t b i u)

/-- Update a behavioral strategy profile `b` at the single information set `(i, u)` to `q`. -/
noncomputable def updateAt (b : ∀ j (v : I j), A j v → ℝ)
    (i : ι) (u : I i) (q : A i u → ℝ) (j : ι) (v : I j) : A j v → ℝ :=
  open scoped Classical in
  if h : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩ then fun a ↦ q (castActionSymm h a) else b j v

private lemma updateAt_self (b : ∀ j (v : I j), A j v → ℝ)
    (i : ι) (u : I i) (q : A i u → ℝ) : updateAt b i u q i u = q := by
  classical
  funext a
  simp [updateAt]

private lemma updateAt_of_ne (b : ∀ j (v : I j), A j v → ℝ)
    {i j : ι} {u : I i} {v : I j} (q : A i u → ℝ)
    (hne : (⟨j, v⟩ : Σ k, I k) ≠ ⟨i, u⟩) :
    updateAt b i u q j v = b j v := by
  classical
  simp [updateAt, hne]

/-- Player `i`'s information set `u` does not appear anywhere inside subtree `t`. -/
def NoVisit : GameTree ι I A → (i : ι) → I i → Prop
  | .terminal _, _, _ => True
  | .chance _ _ next, i, u => ∀ c, NoVisit (next c) i u
  | .decision j v next, i, u => (⟨j, v⟩ : Σ k, I k) ≠ ⟨i, u⟩ ∧ ∀ a, NoVisit (next a) i u

/-- Every information set `(i, u)` is visited at most once along every root-to-leaf path in `t`. -/
def NoRepeat : GameTree ι I A → Prop
  | .terminal _ => True
  | .chance _ _ next => ∀ c, NoRepeat (next c)
  | .decision i u next => (∀ a, NoVisit (next a) i u) ∧ ∀ a, NoRepeat (next a)

private lemma list_sum_flatMap_pb {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_getElem {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
      simp

private lemma list_sum_getElem {l : List ℝ} :
    l.sum = ∑ k : Fin l.length, l[k] := by
  simp

private lemma list_mem_leavesAux_of_nonempty [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v)),
      ∃ ℓ ∈ leavesAux t h, True
  | .terminal loss, h => ⟨⟨1, h, loss⟩, by simp [leavesAux], trivial⟩
  | .chance _ prob next, h => by
      obtain ⟨ℓ, hℓ, _⟩ := list_mem_leavesAux_of_nonempty (next 0) h
      refine ⟨⟨prob 0 * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩, ?_, trivial⟩
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
        true_and]
      exact ⟨0, ℓ, hℓ, rfl⟩
  | .decision j v next, h => by
      let a₀ : A j v := Classical.arbitrary (A j v)
      obtain ⟨ℓ, hℓ, _⟩ := list_mem_leavesAux_of_nonempty (next a₀)
        (Function.update h j (h j ++ [⟨v, a₀⟩]))
      refine ⟨ℓ, ?_, trivial⟩
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨a₀, hℓ⟩

private lemma exists_suffix_of_mem_leavesAux [DecidableEq ι] [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v)) (ℓ : Leaf ι I A),
      ℓ ∈ leavesAux t h → ∀ j, ∃ suf, ℓ.hist j = h j ++ suf
  | .terminal _, _, _, hℓ, j => by
      simp only [leavesAux, List.mem_singleton] at hℓ
      subst hℓ
      exact ⟨[], by simp⟩
  | .chance _ _ next, h, ℓ, hℓ, j => by
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
        true_and] at hℓ
      rcases hℓ with ⟨c, ℓ', hℓ', rfl⟩
      exact exists_suffix_of_mem_leavesAux (next c) h ℓ' hℓ' j
  | .decision k w next, h, ℓ, hℓ, j => by
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hℓ
      rcases hℓ with ⟨a, hℓ⟩
      obtain ⟨suf, hsuf⟩ := exists_suffix_of_mem_leavesAux (next a)
        (Function.update h k (h k ++ [⟨w, a⟩])) ℓ hℓ j
      by_cases hjk : j = k
      · subst hjk
        refine ⟨[⟨w, a⟩] ++ suf, ?_⟩
        simpa [List.append_assoc] using hsuf
      · refine ⟨suf, ?_⟩
        simpa [hjk] using hsuf

private lemma noVisit_of_not_mem_leavesAux [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v)) (i : ι) (u : I i),
      (∀ ℓ ∈ leavesAux t h, ((ℓ.hist i).map Sigma.fst).Nodup) →
      u ∈ (h i).map Sigma.fst → NoVisit t i u
  | .terminal _, _, _, _, _, _ => trivial
  | .chance _ prob next, h, i, u, hnodup, hu => fun c ↦
      noVisit_of_not_mem_leavesAux (next c) h i u (fun ℓ hℓ ↦ by
        refine hnodup ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ ?_
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
          true_and]
        exact ⟨c, ℓ, hℓ, rfl⟩) hu
  | .decision j v next, h, i, u, hnodup, hu => by
      refine ⟨?_, fun a ↦ noVisit_of_not_mem_leavesAux (next a)
        (Function.update h j (h j ++ [⟨v, a⟩])) i u ?_ ?_⟩
      · intro heq
        have hji : j = i := congrArg Sigma.fst heq
        subst hji
        have hvu : v = u := by cases heq; rfl
        subst hvu
        let a₀ : A j v := Classical.arbitrary (A j v)
        obtain ⟨ℓ, hℓ, _⟩ := list_mem_leavesAux_of_nonempty (next a₀)
          (Function.update h j (h j ++ [⟨v, a₀⟩]))
        have hmem_leaf : ℓ ∈ leavesAux (.decision j v next) h := by
          simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
          exact ⟨a₀, hℓ⟩
        have hnd := hnodup ℓ hmem_leaf
        obtain ⟨suf, hsuf⟩ := exists_suffix_of_mem_leavesAux (next a₀)
          (Function.update h j (h j ++ [⟨v, a₀⟩])) ℓ hℓ j
        simp only [Function.update_self, List.append_assoc, List.cons_append,
          List.nil_append] at hsuf
        rw [hsuf, List.map_append, List.map_cons, List.nodup_append] at hnd
        exact hnd.2.2 v hu v (List.mem_cons_self) rfl
      · intro ℓ hℓ
        refine hnodup ℓ ?_
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨a, hℓ⟩
      · by_cases hj : j = i
        · subst hj; simp [hu]
        · rw [Function.update_of_ne (Ne.symm hj)]; exact hu

private lemma noRepeat_of_leavesAux_nodup [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v)),
      (∀ ℓ ∈ leavesAux t h, ∀ j, ((ℓ.hist j).map Sigma.fst).Nodup) → NoRepeat t
  | .terminal _, _, _ => trivial
  | .chance _ prob next, h, hnodup => fun c ↦
      noRepeat_of_leavesAux_nodup (next c) h fun ℓ hℓ j ↦ by
        refine hnodup ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ ?_ j
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
          true_and]
        exact ⟨c, ℓ, hℓ, rfl⟩
  | .decision i u next, h, hnodup => by
      refine ⟨fun a ↦ noVisit_of_not_mem_leavesAux (next a)
        (Function.update h i (h i ++ [⟨u, a⟩])) i u ?_ ?_,
        fun a ↦ noRepeat_of_leavesAux_nodup (next a)
          (Function.update h i (h i ++ [⟨u, a⟩])) ?_⟩
      · intro ℓ hℓ
        refine hnodup ℓ ?_ i
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨a, hℓ⟩
      · simp
      · intro ℓ hℓ j
        refine hnodup ℓ ?_ j
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨a, hℓ⟩

lemma noRepeat_of_isPerfectRecall [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] {t : GameTree ι I A} (hpr : t.IsPerfectRecall) : t.NoRepeat :=
  noRepeat_of_leavesAux_nodup t (fun _ ↦ []) hpr.1

private lemma nodesAtAux_eq_nil_of_noVisit [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι) (u : I i) (cw : ℝ)
      (ms : List (Σ (j : ι) (v : I j), A j v)),
      NoVisit t i u → nodesAtAux i u t cw ms = []
  | .terminal _, _, _, _, _, _ => rfl
  | .chance _ prob next, i, u, cw, ms, hnv => by
      simp only [nodesAtAux, List.flatMap_eq_nil_iff, Finset.mem_toList, Finset.mem_univ,
        true_implies]
      exact fun c ↦ nodesAtAux_eq_nil_of_noVisit (next c) i u (cw * prob c) ms (hnv c)
  | .decision j v next, i, u, cw, ms, hnv => by
      have hrest : (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
          nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])) = [] := by
        simp only [List.flatMap_eq_nil_iff, Finset.mem_toList, Finset.mem_univ, true_implies]
        exact fun a ↦ nodesAtAux_eq_nil_of_noVisit (next a) i u cw _ (hnv.2 a)
      dsimp only [nodesAtAux]
      rw [hrest]
      classical
      simp [hnv.1]

private lemma evalBehavioral_updateAt_of_noVisit [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (b : ∀ j (v : I j), A j v → ℝ) (i : ι) (u : I i)
      (q : A i u → ℝ) (k : ι),
      NoVisit t i u → evalBehavioral t (updateAt b i u q) k = evalBehavioral t b k
  | .terminal _, _, _, _, _, _, _ => rfl
  | .chance _ _ next, b, i, u, q, k, hnv => by
      simp only [evalBehavioral]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [evalBehavioral_updateAt_of_noVisit (next c) b i u q k (hnv c)]
  | .decision j v next, b, i, u, q, k, hnv => by
      simp only [evalBehavioral]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [updateAt_of_ne b q hnv.1,
        evalBehavioral_updateAt_of_noVisit (next a) b i u q k (hnv.2 a)]

private lemma evalBehavioral_updateAt_sub_aux [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A), t.NoRepeat → ∀ (b : ∀ j (v : I j), A j v → ℝ)
      (i : ι) (u : I i) (q q' : A i u → ℝ) (k : ι)
      (cw : ℝ) (ms : List (Σ (j : ι) (v : I j), A j v)),
      ((nodesAtAux i u t cw ms).map fun ν ↦
        nodeWeight ν b * ∑ a : A i u, (q a - q' a) * evalBehavioral (ν.cont a) b k).sum =
        cw * (ms.map fun m ↦ b m.1 m.2.1 m.2.2).prod *
          (evalBehavioral t (updateAt b i u q) k - evalBehavioral t (updateAt b i u q') k)
  | .terminal _, _, _, _, _, _, _, _, _, _ => by
      simp [nodesAtAux, evalBehavioral]
  | .chance _ prob next, hnr, b, i, u, q, q', k, cw, ms => by
      simp only [nodesAtAux, List.map_flatMap, list_sum_flatMap_pb, evalBehavioral]
      rw [Finset.sum_map_toList, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [evalBehavioral_updateAt_sub_aux (next c) (hnr c) b i u q q' k (cw * prob c) ms]
      rw [← mul_sub]
      ring
  | .decision j v next, hnr, b, i, u, q, q', k, cw, ms => by
      classical
      dsimp only [nodesAtAux]
      by_cases h : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
      · have hji : j = i := congrArg Sigma.fst h
        subst hji
        have hvu : v = u := by cases h; rfl
        subst hvu
        have hnil : ∀ a : A j v, nodesAtAux j v (next a) cw (ms ++ [⟨j, v, a⟩]) = [] :=
          fun a ↦ nodesAtAux_eq_nil_of_noVisit (next a) j v cw _ (hnr.1 a)
        have hrest : (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
            nodesAtAux j v (next a) cw (ms ++ [⟨j, v, a⟩])) = [] := by
          simp [hnil]
        simp only [↓reduceDIte, hrest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, nodeWeight, evalBehavioral, updateAt_self, castAction_rfl]
        have hcont : ∀ a : A j v,
            evalBehavioral (next a) (updateAt b j v q) k = evalBehavioral (next a) b k ∧
            evalBehavioral (next a) (updateAt b j v q') k = evalBehavioral (next a) b k :=
          fun a ↦ ⟨evalBehavioral_updateAt_of_noVisit (next a) b j v q k (hnr.1 a),
            evalBehavioral_updateAt_of_noVisit (next a) b j v q' k (hnr.1 a)⟩
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [(hcont a).1, (hcont a).2]
        ring
      · simp only [h, ↓reduceDIte, List.map_flatMap, list_sum_flatMap_pb,
          evalBehavioral, updateAt_of_ne b q h, updateAt_of_ne b q' h]
        rw [Finset.sum_map_toList, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hih := evalBehavioral_updateAt_sub_aux (next a) (hnr.2 a) b i u q q' k cw
          (ms ++ [⟨j, v, a⟩])
        rw [hih]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, ← mul_sub]
        ring

lemma evalBehavioral_updateAt_sub [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hnr : t.NoRepeat) (b : ∀ j (v : I j), A j v → ℝ)
    (i : ι) (u : I i) (q q' : A i u → ℝ) (k : ι) :
    evalBehavioral t (updateAt b i u q) k - evalBehavioral t (updateAt b i u q') k =
      ((nodesAt t i u).map fun ν ↦
        nodeWeight ν b * ∑ a : A i u, (q a - q' a) * evalBehavioral (ν.cont a) b k).sum := by
  have h := evalBehavioral_updateAt_sub_aux t hnr b i u q q' k 1 []
  simpa [nodesAt] using h.symm

private lemma nodesAtAux_nodeWeight_pos [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A), t.ChancePos → ∀ (b : ∀ j (v : I j), A j v → ℝ),
      (∀ j v a, 0 < b j v a) → ∀ (i : ι) (u : I i)
      (cw : ℝ), 0 < cw → ∀ (ms : List (Σ (j : ι) (v : I j), A j v)),
      (∀ m ∈ ms, 0 < b m.1 m.2.1 m.2.2) →
      ∀ ν ∈ nodesAtAux i u t cw ms, 0 < nodeWeight ν b
  | .terminal _, _, _, _, _, _, _, _, _, _, ν, hν => by simp [nodesAtAux] at hν
  | .chance _ prob next, hpos, b, hb_pos, i, u, cw, hcw, ms, hms, ν, hν => by
      simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν
      rcases hν with ⟨c, hν⟩
      exact nodesAtAux_nodeWeight_pos (next c) (hpos.2.2 c) b hb_pos i u (cw * prob c)
        (mul_pos hcw (hpos.1 c)) ms hms ν hν
  | .decision j v next, hpos, b, hb_pos, i, u, cw, hcw, ms, hms, ν, hν => by
      have hrest : ∀ ν' ∈ (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
          nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])), 0 < nodeWeight ν' b := by
        intro ν' hν'
        simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν'
        rcases hν' with ⟨a, hν'⟩
        refine nodesAtAux_nodeWeight_pos (next a) (hpos a) b hb_pos i u cw hcw
          (ms ++ [⟨j, v, a⟩]) (fun m hm ↦ ?_) ν' hν'
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hms m hm
        · exact hb_pos j v a
      classical
      dsimp only [nodesAtAux] at hν
      split_ifs at hν with h
      · rcases List.mem_cons.mp hν with rfl | hν'
        · refine mul_pos hcw (List.prod_pos fun x hx ↦ ?_)
          simp only [List.mem_map] at hx
          rcases hx with ⟨m, hm, rfl⟩
          exact hms m hm
        · exact hrest ν hν'
      · exact hrest ν hν

private lemma infoSetReachProb_pos [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (b : ∀ j (v : I j), A j v → ℝ)
    (hb_pos : ∀ j v a, 0 < b j v a) {i : ι} {u : I i} (hne : nodesAt t i u ≠ []) :
    0 < infoSetReachProb t b i u := by
  have hmem : ∀ x ∈ (nodesAt t i u).map (fun ν ↦ nodeWeight ν b), 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨ν, hν, rfl⟩
    exact nodesAtAux_nodeWeight_pos t hpos b hb_pos i u 1 zero_lt_one [] (by simp) ν hν
  have hne_map : (nodesAt t i u).map (fun ν ↦ nodeWeight ν b) ≠ [] := by
    simpa [List.map_eq_nil_iff] using hne
  rcases List.exists_cons_of_ne_nil hne_map with ⟨y, ys, heq⟩
  have hy_pos : 0 < y := hmem y (by simp [heq])
  have hys_nn : 0 ≤ ys.sum := List.sum_nonneg fun z hz ↦ (hmem z (by simp [heq, hz])).le
  change 0 < ((nodesAt t i u).map fun ν ↦ nodeWeight ν b).sum
  rw [heq, List.sum_cons]
  linarith

private abbrev Agent (ι : Type*) (I : ι → Type*) := Σ i : ι, I i

private def fromAgent {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}
    (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ) (i : ι) (u : I i) : A i u → ℝ :=
  b ⟨i, u⟩

private def toAgent {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}
    (b : ∀ i (u : I i), A i u → ℝ) (iu : Agent ι I) : A iu.1 iu.2 → ℝ :=
  b iu.1 iu.2

private noncomputable def updateAgent (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ)
    (iu : Agent ι I) (q : A iu.1 iu.2 → ℝ) : ∀ jv : Agent ι I, A jv.1 jv.2 → ℝ :=
  toAgent (updateAt (fromAgent b) iu.1 iu.2 q)

private lemma fromAgent_updateAgent (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ)
    (iu : Agent ι I) (q : A iu.1 iu.2 → ℝ) :
    fromAgent (updateAgent b iu q) = updateAt (fromAgent b) iu.1 iu.2 q := rfl

private lemma updateAgent_self (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ)
    (iu : Agent ι I) (q : A iu.1 iu.2 → ℝ) :
    updateAgent b iu q iu = q :=
  updateAt_self (fromAgent b) iu.1 iu.2 q

private lemma updateAgent_of_ne (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ)
    {iu jv : Agent ι I} (q : A iu.1 iu.2 → ℝ) (hne : jv ≠ iu) :
    updateAgent b iu q jv = b jv :=
  updateAt_of_ne (fromAgent b) q hne

private lemma continuous_evalBehavioral_fromAgent [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι),
      Continuous (fun b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ ↦ evalBehavioral t (fromAgent b) i)
  | .terminal _, _ => continuous_const
  | .chance _ _ next, i => by
      simp only [evalBehavioral]
      exact continuous_finsetSum _ fun c _ ↦
        continuous_const.mul (continuous_evalBehavioral_fromAgent (next c) i)
  | .decision j v next, i => by
      simp only [evalBehavioral]
      refine continuous_finsetSum _ fun a _ ↦ ?_
      have hfst : Continuous (fun b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ ↦ b ⟨j, v⟩ a) :=
        (continuous_apply a).comp (continuous_apply (⟨j, v⟩ : Agent ι I))
      exact hfst.mul (continuous_evalBehavioral_fromAgent (next a) i)

private lemma continuous_nodeWeight_fromAgent {i : ι} {u : I i} (ν : DecisionNode ι I A i u) :
    Continuous (fun b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ ↦ nodeWeight ν (fromAgent b)) := by
  simp only [nodeWeight]
  refine continuous_const.mul ?_
  induction ν.moves with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact continuous_const
  | cons m ms ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfst : Continuous (fun b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ ↦
          fromAgent b m.1 m.2.1 m.2.2) :=
        (continuous_apply m.2.2).comp (continuous_apply (⟨m.1, m.2.1⟩ : Agent ι I))
      exact hfst.mul ih

private lemma continuous_updateAgent (iu : Agent ι I) (q : A iu.1 iu.2 → ℝ) :
    Continuous (fun b : ∀ jv : Agent ι I, A jv.1 jv.2 → ℝ ↦ updateAgent b iu q) := by
  classical
  rw [continuous_pi_iff]
  intro jv
  by_cases h : jv = iu
  · subst h
    simp_rw [updateAgent_self]
    exact continuous_const
  · simp_rw [updateAgent_of_ne _ q h]
    exact continuous_apply jv

private noncomputable def agentOperator [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A)
    (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ) :
    StrongDual ℝ (∀ iu : Agent ι I, A iu.1 iu.2 → ℝ) :=
  open scoped Classical in
  ∑ iu : Agent ι I, ∑ a : A iu.1 iu.2,
    (evalBehavioral t (fromAgent (updateAgent b iu (Pi.single a 1))) iu.1) •
      ((ContinuousLinearMap.proj (R := ℝ) (ι := A iu.1 iu.2) (φ := fun _ ↦ ℝ) a).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Agent ι I) iu))

private lemma continuous_agentOperator [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A) :
    Continuous (agentOperator t) := by
  classical
  unfold agentOperator
  refine continuous_finsetSum _ fun iu _ ↦ continuous_finsetSum _ fun a _ ↦ ?_
  have hc : Continuous (fun b : ∀ jv : Agent ι I, A jv.1 jv.2 → ℝ ↦
      evalBehavioral t (fromAgent (updateAgent b iu (Pi.single a 1))) iu.1) :=
    (continuous_evalBehavioral_fromAgent t iu.1).comp
      (continuous_updateAgent iu (Pi.single a 1))
  exact hc.smul continuous_const

private lemma agentOperator_apply_sub [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hnr : t.NoRepeat)
    (b : ∀ iu : Agent ι I, A iu.1 iu.2 → ℝ) (hb : ∀ iu, ∑ a, b iu a = 1)
    (iu : Agent ι I) (q : A iu.1 iu.2 → ℝ) (hq : ∑ a, q a = 1) :
    agentOperator t b (updateAgent b iu q - b) =
      evalBehavioral t (fromAgent (updateAgent b iu q)) iu.1 -
        evalBehavioral t (fromAgent b) iu.1 := by
  classical
  have happly : agentOperator t b (updateAgent b iu q - b) =
      ∑ a : A iu.1 iu.2, (q a - b iu a) *
        evalBehavioral t (fromAgent (updateAgent b iu (Pi.single a 1))) iu.1 := by
    simp only [agentOperator, _root_.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iu)]
    have hother : ∑ jv ∈ Finset.univ.erase iu, ∑ a : A jv.1 jv.2,
        evalBehavioral t (fromAgent (updateAgent b jv (Pi.single a 1))) jv.1 *
          (updateAgent b iu q jv a - b jv a) = 0 := by
      refine Finset.sum_eq_zero fun jv hjv ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      rw [updateAgent_of_ne b q (Finset.ne_of_mem_erase hjv), sub_self, mul_zero]
    rw [hother, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [updateAgent_self, mul_comm]
  have h1 : fromAgent b = updateAt (fromAgent b) iu.1 iu.2 (b iu) := by
    funext j v a'
    by_cases h : (⟨j, v⟩ : Agent ι I) = iu
    · rcases iu with ⟨i, u⟩
      have hji : j = i := congrArg Sigma.fst h
      subst hji
      have hvu : v = u := by cases h; rfl
      subst hvu
      rw [updateAt_self]
      rfl
    · rw [updateAt_of_ne (fromAgent b) (b iu) h]
  have hdiff_single : ∀ a : A iu.1 iu.2,
      evalBehavioral t (fromAgent (updateAgent b iu (Pi.single a 1))) iu.1 -
        evalBehavioral t (fromAgent b) iu.1 =
      ((nodesAt t iu.1 iu.2).map fun ν ↦
        nodeWeight ν (fromAgent b) * ∑ a' : A iu.1 iu.2,
          (((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') *
            evalBehavioral (ν.cont a') (fromAgent b) iu.1)).sum := by
    intro a
    rw [fromAgent_updateAgent]
    conv_lhs => rhs; rw [h1]
    exact evalBehavioral_updateAt_sub t hnr (fromAgent b) iu.1 iu.2 (Pi.single a 1) (b iu) iu.1
  have hsub_zero : ∑ a : A iu.1 iu.2, (q a - b iu a) * evalBehavioral t (fromAgent b) iu.1 = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hq, hb iu, sub_self, zero_mul]
  have hLHS : agentOperator t b (updateAgent b iu q - b) =
      ∑ a : A iu.1 iu.2, (q a - b iu a) *
        (evalBehavioral t (fromAgent (updateAgent b iu (Pi.single a 1))) iu.1 -
          evalBehavioral t (fromAgent b) iu.1) := by
    rw [happly, ← sub_zero (∑ a, (q a - b iu a) * _), ← hsub_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hLHS]
  simp_rw [hdiff_single]
  rw [fromAgent_updateAgent]
  conv_rhs => rhs; rw [h1]
  rw [evalBehavioral_updateAt_sub t hnr (fromAgent b) iu.1 iu.2 q (b iu) iu.1]
  simp_rw [list_sum_map_getElem, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_left_comm _ (nodeWeight _ _), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have hcoeff : ∑ a : A iu.1 iu.2,
      (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') =
      q a' - b iu a' := by
    have hsplit : ∀ a : A iu.1 iu.2,
        (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') =
          (if a = a' then q a - b iu a else 0) - (q a - b iu a) * b iu a' := by
      intro a
      by_cases ha : a = a'
      · subst ha; simp; ring
      · simp [ha]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, Finset.sum_sub_distrib, hq, hb iu, sub_self, zero_mul, sub_zero]
  rw [show (∑ a : A iu.1 iu.2, (q a - b iu a) * (((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' -
      b iu a') * evalBehavioral ((nodesAt t iu.1 iu.2)[k].cont a') (fromAgent b) iu.1)) =
      (∑ a : A iu.1 iu.2,
        (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a')) *
        evalBehavioral ((nodesAt t iu.1 iu.2)[k].cont a') (fromAgent b) iu.1 by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring]
  rw [hcoeff]

/-- **Existence of Perfect Bayesian Equilibrium (`10.15`, Fudenberg–Tirole).** Every finite
perfect-recall extensive-form game with strictly positive chance probabilities admits a Perfect
Bayesian Equilibrium `(b, β)` constructed via trembling agent-normal-form VI perturbations
and compactness. -/
@[main_result, folklore]
theorem exists_isPerfectBayesianEquilibrium [Finite ι] [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (hpr : t.IsPerfectRecall) :
    ∃ (b : ∀ i (u : I i), A i u → ℝ) (β : ∀ i (u : I i), Fin (nodesAt t i u).length → ℝ),
      IsPerfectBayesianEquilibrium t b β := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  classical
  have hnr : t.NoRepeat := noRepeat_of_isPerfectRecall hpr
  let eps : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℕ)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦
    div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))
  have heps_le : ∀ n, eps n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (Nat.cast_nonneg _)
  let K : ℕ → Set (∀ iu : Agent ι I, A iu.1 iu.2 → ℝ) :=
    fun n ↦ Set.pi Set.univ fun iu ↦ perturbedSimplex (A iu.1 iu.2) (eps n)
  have hKn_sol : ∀ n, ∃ b ∈ K n, VI.IsVISolution (agentOperator t) (K n) b := fun n ↦ by
    have hconv : Convex ℝ (K n) := convex_pi fun iu _ ↦ convex_perturbedSimplex (eps n)
    have hcomp : IsCompact (K n) :=
      isCompact_univ_pi fun iu ↦ isCompact_perturbedSimplex (eps n)
    have hne : (K n).Nonempty :=
      ⟨fun iu ↦ simplexBarycenter (A iu.1 iu.2),
        fun iu _ ↦ simplexBarycenter_mem_perturbedSimplex (heps_le n)⟩
    obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_continuousOn hconv hcomp hne
      (continuous_agentOperator t).continuousOn
    exact ⟨x, hx.1, hx⟩
  choose bSeq hbSeq_mem hbSeq_vi using hKn_sol
  let ActiveAgent := {iu : Agent ι I // nodesAt t iu.1 iu.2 ≠ []}
  let βActiveSeq : ℕ → ∀ iu : ActiveAgent, Fin (nodesAt t iu.1.1 iu.1.2).length → ℝ :=
    fun n iu k ↦ nodeWeight ((nodesAt t iu.1.1 iu.1.2)[k]) (fromAgent (bSeq n)) /
      infoSetReachProb t (fromAgent (bSeq n)) iu.1.1 iu.1.2
  have hb_pos : ∀ n j v a, 0 < fromAgent (bSeq n) j v a := fun n j v a ↦ by
    have hmem := (hbSeq_mem n ⟨j, v⟩ (mem_univ _)).2 a
    have hdiv_pos : 0 < eps n / Fintype.card (A j v) :=
      div_pos (heps_pos n) (Nat.cast_pos.mpr Fintype.card_pos)
    exact lt_of_lt_of_le hdiv_pos hmem
  have hreach_pos : ∀ n (iu : ActiveAgent),
      0 < infoSetReachProb t (fromAgent (bSeq n)) iu.1.1 iu.1.2 :=
    fun n iu ↦ infoSetReachProb_pos t hpos (fromAgent (bSeq n)) (hb_pos n) iu.2
  have hβ_mem : ∀ n (iu : ActiveAgent),
      βActiveSeq n iu ∈ simplex (Fin (nodesAt t iu.1.1 iu.1.2).length) := fun n iu ↦ by
    refine mem_simplex.mpr ⟨fun k ↦ div_nonneg
      (nodesAtAux_nodeWeight_pos t hpos (fromAgent (bSeq n)) (hb_pos n)
        iu.1.1 iu.1.2 1 zero_lt_one [] (by simp) _ (List.getElem_mem _)).le
      (hreach_pos n iu).le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq (hreach_pos n iu).ne']
    rw [infoSetReachProb, list_sum_getElem]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun k ↦ by simp
  let prodSet : Set ((∀ iu : Agent ι I, A iu.1 iu.2 → ℝ) ×
      (∀ iu : ActiveAgent, Fin (nodesAt t iu.1.1 iu.1.2).length → ℝ)) :=
    (Set.pi Set.univ fun iu : Agent ι I ↦ simplex (A iu.1 iu.2)) ×ˢ
      (Set.pi Set.univ fun iu : ActiveAgent ↦ simplex (Fin (nodesAt t iu.1.1 iu.1.2).length))
  have hcomp : IsCompact prodSet :=
    (isCompact_univ_pi fun _ ↦ isCompact_simplex).prod
      (isCompact_univ_pi fun _ ↦ isCompact_simplex)
  have hmem_prod : ∀ n, (bSeq n, βActiveSeq n) ∈ prodSet := fun n ↦
    ⟨fun iu _ ↦ (hbSeq_mem n iu (mem_univ _)).1, fun iu _ ↦ hβ_mem n iu⟩
  obtain ⟨⟨bLim, βLim⟩, hLim_mem, φ, hφ_strict, hφ_lim⟩ := hcomp.tendsto_subseq hmem_prod
  have hb_lim : Tendsto (fun n ↦ bSeq (φ n)) atTop (𝓝 bLim) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hβ_lim : Tendsto (fun n ↦ βActiveSeq (φ n)) atTop (𝓝 βLim) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  let hβ_eval : ∀ (iu' : ActiveAgent) (k' : Fin (nodesAt t iu'.1.1 iu'.1.2).length),
      Continuous (fun β' : ∀ jv : ActiveAgent, Fin (nodesAt t jv.1.1 jv.1.2).length → ℝ ↦
        β' iu' k') :=
    fun iu' k' ↦ (continuous_apply k').comp (continuous_apply iu')
  let b : ∀ i (u : I i), A i u → ℝ := fromAgent bLim
  let β : ∀ i (u : I i), Fin (nodesAt t i u).length → ℝ := fun i u k ↦
    if h : nodesAt t i u ≠ [] then βLim ⟨⟨i, u⟩, h⟩ k else 0
  refine ⟨b, β, ?_, ?_, ?_, ?_⟩
  · intro i u
    exact hLim_mem.1 ⟨i, u⟩ (mem_univ _)
  · intro i u hne
    simpa [β, hne] using hLim_mem.2 ⟨⟨i, u⟩, hne⟩ (mem_univ _)
  · intro i u hne q hq
    let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
    let qSeq : ℕ → A i u → ℝ := fun n a ↦
      (1 - eps n) * q a + eps n / Fintype.card (A i u)
    have hqSeq_mem : ∀ n, qSeq n ∈ perturbedSimplex (A i u) (eps n) := fun n ↦ by
      refine ⟨mem_simplex.mpr ⟨fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr (heps_le n))
        ((mem_simplex.mp hq).1 a)) (div_nonneg (heps_pos n).le (Nat.cast_nonneg _)), ?_⟩,
        fun a ↦ ?_⟩
      · simp only [qSeq, Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplex.mp hq).2,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (A i u) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hcard]
        ring
      · have hm : 0 ≤ (1 - eps n) * q a :=
          mul_nonneg (sub_nonneg.mpr (heps_le n)) ((mem_simplex.mp hq).1 a)
        linarith
    have hqSeq_lim : Tendsto (fun n ↦ qSeq (φ n)) atTop (𝓝 q) := by
      have heps_lim : Tendsto eps atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have heps_φ : Tendsto (fun n ↦ eps (φ n)) atTop (𝓝 0) :=
        heps_lim.comp hφ_strict.tendsto_atTop
      rw [tendsto_pi_nhds]
      intro a
      have hterm := (((tendsto_const_nhds (x := (1 : ℝ)).sub heps_φ).mul_const (q a)).add
        (heps_φ.div_const (Fintype.card (A i u) : ℝ)))
      simpa [qSeq] using hterm
    have hstep_le : ∀ n,
        expectedContLossAt t i u (βActiveSeq (φ n) iu) (fromAgent (bSeq (φ n)))
          (bSeq (φ n) ⟨i, u⟩) ≤
        expectedContLossAt t i u (βActiveSeq (φ n) iu) (fromAgent (bSeq (φ n)))
          (qSeq (φ n)) := by
      intro n
      have hvi := (hbSeq_vi (φ n)).2 (y := updateAgent (bSeq (φ n)) ⟨i, u⟩ (qSeq (φ n)))
        (fun jv _ ↦ by
          by_cases h : jv = ⟨i, u⟩
          · subst h; rw [updateAgent_self]; exact hqSeq_mem (φ n)
          · rw [updateAgent_of_ne _ _ h]; exact hbSeq_mem (φ n) jv (mem_univ _))
      have hop := agentOperator_apply_sub t hnr (bSeq (φ n))
        (fun jv ↦ ((hbSeq_mem (φ n) jv (mem_univ _)).1).2) ⟨i, u⟩ (qSeq (φ n))
        ((hqSeq_mem (φ n)).1.2)
      have hsub := evalBehavioral_updateAt_sub t hnr (fromAgent (bSeq (φ n))) i u
        (qSeq (φ n)) (bSeq (φ n) ⟨i, u⟩) i
      have h1 : fromAgent (bSeq (φ n)) =
          updateAt (fromAgent (bSeq (φ n))) i u (bSeq (φ n) ⟨i, u⟩) := by
        funext j v a'
        by_cases h : (⟨j, v⟩ : Agent ι I) = ⟨i, u⟩
        · have hji : j = i := congrArg Sigma.fst h
          subst hji
          have hvu : v = u := by cases h; rfl
          subst hvu
          rw [updateAt_self]
          rfl
        · rw [updateAt_of_ne _ _ h]
      rw [fromAgent_updateAgent] at hop
      conv_rhs at hop => rhs; rw [h1]
      rw [hsub] at hop
      have hsum_eq : ((nodesAt t i u).map fun ν ↦
          nodeWeight ν (fromAgent (bSeq (φ n))) * ∑ a : A i u,
            (qSeq (φ n) a - bSeq (φ n) ⟨i, u⟩ a) *
              evalBehavioral (ν.cont a) (fromAgent (bSeq (φ n))) i).sum =
          infoSetReachProb t (fromAgent (bSeq (φ n))) i u *
            (expectedContLossAt t i u (βActiveSeq (φ n) iu) (fromAgent (bSeq (φ n)))
              (qSeq (φ n)) -
             expectedContLossAt t i u (βActiveSeq (φ n) iu) (fromAgent (bSeq (φ n)))
              (bSeq (φ n) ⟨i, u⟩)) := by
        rw [list_sum_map_getElem]
        simp only [expectedContLossAt, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hβk : infoSetReachProb t (fromAgent (bSeq (φ n))) i u * βActiveSeq (φ n) iu k =
            nodeWeight ((nodesAt t i u)[k]) (fromAgent (bSeq (φ n))) :=
          mul_div_cancel₀ _ (hreach_pos (φ n) iu).ne'
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hstep : infoSetReachProb t (fromAgent (bSeq (φ n))) i u *
            (βActiveSeq (φ n) iu k *
              (qSeq (φ n) a * evalBehavioral ((nodesAt t i u)[k].cont a)
                (fromAgent (bSeq (φ n))) i)) =
            nodeWeight ((nodesAt t i u)[k]) (fromAgent (bSeq (φ n))) *
              (qSeq (φ n) a * evalBehavioral ((nodesAt t i u)[k].cont a)
                (fromAgent (bSeq (φ n))) i) := by
          rw [← mul_assoc, hβk]
        have hstep' : infoSetReachProb t (fromAgent (bSeq (φ n))) i u *
            (βActiveSeq (φ n) iu k *
              (bSeq (φ n) ⟨i, u⟩ a * evalBehavioral ((nodesAt t i u)[k].cont a)
                (fromAgent (bSeq (φ n))) i)) =
            nodeWeight ((nodesAt t i u)[k]) (fromAgent (bSeq (φ n))) *
              (bSeq (φ n) ⟨i, u⟩ a * evalBehavioral ((nodesAt t i u)[k].cont a)
                (fromAgent (bSeq (φ n))) i) := by
          rw [← mul_assoc, hβk]
        rw [mul_sub, hstep, hstep']
        ring
      have hprod_nn : 0 ≤ infoSetReachProb t (fromAgent (bSeq (φ n))) i u *
          (expectedContLossAt t i u (βActiveSeq (φ n) iu) (fromAgent (bSeq (φ n))) (qSeq (φ n)) -
           expectedContLossAt t i u (βActiveSeq (φ n) iu) (fromAgent (bSeq (φ n)))
            (bSeq (φ n) ⟨i, u⟩)) := by
        linarith [hvi, hop, hsum_eq]
      have hsub_nn := nonneg_of_mul_nonneg_right hprod_nn (hreach_pos (φ n) iu)
      linarith
    have hβ_iu : β i u = βLim iu := by
      funext k'
      simp [β, hne, iu]
    have hcontL : Tendsto (fun n ↦ expectedContLossAt t i u (βActiveSeq (φ n) iu)
        (fromAgent (bSeq (φ n))) (bSeq (φ n) ⟨i, u⟩)) atTop
        (𝓝 (expectedContLossAt t i u (β i u) b (b i u))) := by
      simp only [expectedContLossAt, hβ_iu]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have hβk := (hβ_eval iu k).continuousAt.tendsto.comp hβ_lim
      refine hβk.mul (tendsto_finsetSum _ fun a _ ↦ ?_)
      have hba := ((continuous_apply a).comp
        (continuous_apply (⟨i, u⟩ : Agent ι I))).continuousAt.tendsto.comp hb_lim
      have heval := (continuous_evalBehavioral_fromAgent ((nodesAt t i u)[k].cont a)
        i).continuousAt.tendsto.comp hb_lim
      exact hba.mul heval
    have hcontR : Tendsto (fun n ↦ expectedContLossAt t i u (βActiveSeq (φ n) iu)
        (fromAgent (bSeq (φ n))) (qSeq (φ n))) atTop
        (𝓝 (expectedContLossAt t i u (β i u) b q)) := by
      simp only [expectedContLossAt, hβ_iu]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have hβk := (hβ_eval iu k).continuousAt.tendsto.comp hβ_lim
      refine hβk.mul (tendsto_finsetSum _ fun a _ ↦ ?_)
      have hqa := (continuous_apply a).continuousAt.tendsto.comp hqSeq_lim
      have heval := (continuous_evalBehavioral_fromAgent ((nodesAt t i u)[k].cont a)
        i).continuousAt.tendsto.comp hb_lim
      exact hqa.mul heval
    exact le_of_tendsto_of_tendsto hcontL hcontR (Eventually.of_forall hstep_le)
  · intro i u hreach k
    have hne : nodesAt t i u ≠ [] := by
      intro hempty
      simp [infoSetReachProb, hempty] at hreach
    let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
    have hβ_pt : Tendsto (fun n ↦ βActiveSeq (φ n) iu k) atTop (𝓝 (β i u k)) := by
      have h0 : Tendsto (fun n ↦ βActiveSeq (φ n) iu k) atTop (𝓝 (βLim iu k)) :=
        (hβ_eval iu k).continuousAt.tendsto.comp hβ_lim
      simpa [β, hne, iu] using h0
    have hnum_pt : Tendsto (fun n ↦ nodeWeight ((nodesAt t i u)[k]) (fromAgent (bSeq (φ n))))
        atTop (𝓝 (nodeWeight ((nodesAt t i u)[k]) b)) :=
      (continuous_nodeWeight_fromAgent ((nodesAt t i u)[k])).continuousAt.tendsto.comp hb_lim
    have hden_rew : (fun b' : ∀ jv : Agent ι I, A jv.1 jv.2 → ℝ ↦
        infoSetReachProb t (fromAgent b') i u) =
        fun b' ↦ ∑ m : Fin (nodesAt t i u).length,
          nodeWeight ((nodesAt t i u)[m]) (fromAgent b') := by
      funext b'
      rw [infoSetReachProb, list_sum_getElem]
      exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun m ↦ by simp
    have hden_cont : Continuous (fun b' : ∀ jv : Agent ι I, A jv.1 jv.2 → ℝ ↦
        infoSetReachProb t (fromAgent b') i u) := by
      rw [hden_rew]
      exact continuous_finsetSum _ fun m _ ↦
        continuous_nodeWeight_fromAgent ((nodesAt t i u)[m])
    have hden_pt : Tendsto (fun n ↦ infoSetReachProb t (fromAgent (bSeq (φ n))) i u) atTop
        (𝓝 (infoSetReachProb t b i u)) :=
      hden_cont.continuousAt.tendsto.comp hb_lim
    exact tendsto_nhds_unique hβ_pt (hnum_pt.div hden_pt hreach.ne')

end OptimizationDynamics.Game.GameTree
