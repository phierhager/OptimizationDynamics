/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.CounterfactualRegret
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Real.Sqrt
import OptimizationDynamics.Convergence.Game.RegretMatching

/-!
# Convergence of counterfactual regret minimization (CFR) (`11.09`)

This module formalizes the core convergence theorems for Counterfactual Regret Minimization
(Zinkevich–Johanson–Bowling–Piccione) on finite imperfect-information extensive-form games
with perfect recall (`GameTree.IsPerfectRecall`):

1. `cfr_regret_decomposition`: exact counterfactual regret decomposition bounding full external
   behavioral regret by the sum of positive immediate counterfactual regrets over all information
   sets `u : I i`;
2. `cfr_regret_matching_rate`: running regret matching at every information set achieves
   `∑ u, (2 * M) * √(|A i u| * T)` cumulative external behavioral regret;
3. `cfr_zero_sum_nash_gap_rate`: in any two-player zero-sum perfect-recall extensive-form game,
   the reach-weighted average behavioral profile (`cfrAverageBehavioral`) converges to a behavioral
   Nash equilibrium at rate `O(1 / √T)`.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

namespace GameTree

section DecompositionHelpers

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

private lemma list_sum_flatMap_cfr {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_mul_left_cfr {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma list_mem_leavesAux_cfr [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v)),
      ∃ ℓ ∈ leavesAux t h, True
  | .terminal loss, h => ⟨⟨1, h, loss⟩, by simp [leavesAux], trivial⟩
  | .chance _ prob next, h => by
      obtain ⟨ℓ, hℓ, _⟩ := list_mem_leavesAux_cfr (next 0) h
      refine ⟨⟨prob 0 * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩, ?_, trivial⟩
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
        true_and]
      exact ⟨0, ℓ, hℓ, rfl⟩
  | .decision j v next, h => by
      let a₀ : A j v := Classical.arbitrary (A j v)
      obtain ⟨ℓ, hℓ, _⟩ := list_mem_leavesAux_cfr (next a₀)
        (Function.update h j (h j ++ [⟨v, a₀⟩]))
      refine ⟨ℓ, ?_, trivial⟩
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨a₀, hℓ⟩

private lemma exists_suffix_leavesAux_cfr [DecidableEq ι] [∀ j v, Fintype (A j v)] :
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
      exact exists_suffix_leavesAux_cfr (next c) h ℓ' hℓ' j
  | .decision k w next, h, ℓ, hℓ, j => by
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hℓ
      rcases hℓ with ⟨a, hℓ⟩
      obtain ⟨suf, hsuf⟩ := exists_suffix_leavesAux_cfr (next a)
        (Function.update h k (h k ++ [⟨w, a⟩])) ℓ hℓ j
      by_cases hjk : j = k
      · subst hjk
        refine ⟨[⟨w, a⟩] ++ suf, ?_⟩
        simpa [List.append_assoc] using hsuf
      · refine ⟨suf, ?_⟩
        simpa [hjk] using hsuf

private lemma evalBehavioral_sub_update_aux [DecidableEq ι] [∀ j v, Fintype (A j v)]
    {i : ι} [Fintype (I i)] :
    ∀ (t : GameTree ι I A) (b : ∀ j (v : I j), A j v → ℝ) (q : ∀ v : I i, A i v → ℝ)
      (cw : ℝ) (ms : List (Σ (j : ι) (v : I j), A j v)),
      ∑ u : I i, ((nodesAtAux i u t cw ms).map fun ν ↦
          cfNodeWeight ν b * selfNodeWeight ν q *
            ∑ a : A i u, (b i u a - q u a) * evalBehavioral (ν.cont a) b i).sum =
        cw * (ms.map (cfMoveFactor i b)).prod * (ms.map (selfMoveFactor i q)).prod *
          (evalBehavioral t b i - evalBehavioral t (Function.update b i q) i)
  | .terminal loss, b, q, cw, ms => by
      simp [nodesAtAux, evalBehavioral]
  | .chance _ prob next, b, q, cw, ms => by
      simp only [nodesAtAux, List.map_flatMap, list_sum_flatMap_cfr, evalBehavioral]
      simp_rw [Finset.sum_map_toList]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hih := evalBehavioral_sub_update_aux (next c) b q (cw * prob c) ms
      calc ∑ u : I i, ((nodesAtAux i u (next c) (cw * prob c) ms).map fun ν ↦
              cfNodeWeight ν b * selfNodeWeight ν q *
                ∑ a : A i u, (b i u a - q u a) * evalBehavioral (ν.cont a) b i).sum
          = cw * prob c * (ms.map (cfMoveFactor i b)).prod *
              (ms.map (selfMoveFactor i q)).prod *
              (evalBehavioral (next c) b i - evalBehavioral (next c) (Function.update b i q) i) :=
            hih
        _ = cw * (ms.map (cfMoveFactor i b)).prod * (ms.map (selfMoveFactor i q)).prod *
              (prob c * evalBehavioral (next c) b i -
                prob c * evalBehavioral (next c) (Function.update b i q) i) := by ring
  | .decision j v next, b, q, cw, ms => by
      classical
      by_cases hj : j = i
      · subst hj
        have hnode : ∀ u : I j,
            ((nodesAtAux j u (.decision j v next) cw ms).map fun ν ↦
              cfNodeWeight ν b * selfNodeWeight ν q *
                ∑ a : A j u, (b j u a - q u a) * evalBehavioral (ν.cont a) b j).sum =
              (if u = v then
                  cw * (ms.map (cfMoveFactor j b)).prod * (ms.map (selfMoveFactor j q)).prod *
                    ∑ a : A j v, (b j v a - q v a) * evalBehavioral (next a) b j
                else 0) +
              (((Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
                  nodesAtAux j u (next a) cw (ms ++ [⟨j, v, a⟩])).map fun ν ↦
                cfNodeWeight ν b * selfNodeWeight ν q *
                  ∑ a : A j u, (b j u a - q u a) * evalBehavioral (ν.cont a) b j).sum := by
          intro u
          dsimp only [nodesAtAux]
          by_cases huv : v = u
          · subst huv
            simp only [↓reduceDIte, List.map_cons, List.sum_cons, cfNodeWeight, selfNodeWeight,
              castAction_rfl, ↓reduceIte]
          · have hneq : (⟨j, v⟩ : Σ k, I k) ≠ ⟨j, u⟩ := by
              intro heq
              cases heq
              exact huv rfl
            simp only [hneq, ↓reduceDIte, show u ≠ v from Ne.symm huv, ↓reduceIte, zero_add]
        simp_rw [hnode, Finset.sum_add_distrib]
        have hhead : (∑ u : I j, if u = v then
            cw * (ms.map (cfMoveFactor j b)).prod * (ms.map (selfMoveFactor j q)).prod *
              ∑ a : A j v, (b j v a - q v a) * evalBehavioral (next a) b j else 0) =
            cw * (ms.map (cfMoveFactor j b)).prod * (ms.map (selfMoveFactor j q)).prod *
              ∑ a : A j v, (b j v a - q v a) * evalBehavioral (next a) b j := by
          simp
        have htail : (∑ u : I j, (((Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
              nodesAtAux j u (next a) cw (ms ++ [⟨j, v, a⟩])).map fun ν ↦
                cfNodeWeight ν b * selfNodeWeight ν q *
                  ∑ a' : A j u, (b j u a' - q u a') * evalBehavioral (ν.cont a') b j).sum) =
            cw * (ms.map (cfMoveFactor j b)).prod * (ms.map (selfMoveFactor j q)).prod *
              ∑ a : A j v, q v a *
                (evalBehavioral (next a) b j -
                  evalBehavioral (next a) (Function.update b j q) j) := by
          simp only [List.map_flatMap, list_sum_flatMap_cfr]
          simp_rw [Finset.sum_map_toList]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hih := evalBehavioral_sub_update_aux (next a) b q cw (ms ++ [⟨j, v, a⟩])
          rw [hih]
          simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
            List.prod_nil, mul_one, cfMoveFactor_self, selfMoveFactor_self]
          ring
        rw [hhead, htail]
        simp only [evalBehavioral, Function.update_self]
        rw [← mul_add, ← Finset.sum_sub_distrib]
        congr 1
        simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
        ring
      · have hnode : ∀ u : I i,
            nodesAtAux i u (.decision j v next) cw ms =
              (Finset.univ : Finset (A j v)).toList.flatMap fun a ↦
                nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩]) := by
          intro u
          have hneq : (⟨j, v⟩ : Σ k, I k) ≠ ⟨i, u⟩ := by
            intro heq
            exact hj (congrArg Sigma.fst heq)
          dsimp only [nodesAtAux]
          simp [hneq]
        simp_rw [hnode, List.map_flatMap, list_sum_flatMap_cfr, Finset.sum_map_toList]
        rw [Finset.sum_comm]
        simp only [evalBehavioral, Function.update_of_ne hj, ← Finset.sum_sub_distrib]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hih := evalBehavioral_sub_update_aux (next a) b q cw (ms ++ [⟨j, v, a⟩])
        rw [hih]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, cfMoveFactor_of_ne hj, selfMoveFactor_of_ne hj]
        ring

private lemma evalBehavioral_sub_update_eq [DecidableEq ι] [∀ j v, Fintype (A j v)]
    {i : ι} [Fintype (I i)]
    (t : GameTree ι I A) (b : ∀ j (v : I j), A j v → ℝ) (q : ∀ v : I i, A i v → ℝ) :
    evalBehavioral t b i - evalBehavioral t (Function.update b i q) i =
      ∑ u : I i, ((nodesAt t i u).map fun ν ↦
        cfNodeWeight ν b * selfNodeWeight ν q *
          ∑ a : A i u, (b i u a - q u a) * evalBehavioral (ν.cont a) b i).sum := by
  have h := evalBehavioral_sub_update_aux t b q 1 []
  simpa [nodesAt] using h.symm

private lemma nodesAtAux_leaf_hist [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι) (u : I i) (cw : ℝ)
      (ms : List (Σ (j : ι) (v : I j), A j v)) (h_hist : ∀ j, List (Σ v : I j, A j v)),
      h_hist i = playerHist i ms →
      ∀ ν ∈ nodesAtAux i u t cw ms, ∀ (a₀ : A i u),
        ∃ ℓ ∈ leavesAux t h_hist, ∃ suf,
          ℓ.hist i = playerHist i ν.moves ++ ⟨u, a₀⟩ :: suf
  | .terminal _, _, _, _, _, _, _, ν, hν, _ => by
      simp [nodesAtAux] at hν
  | .chance _ prob next, i, u, cw, ms, h_hist, hmatch, ν, hν, a₀ => by
      simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν
      rcases hν with ⟨c, hν⟩
      obtain ⟨ℓ, hℓ, suf, hsuf⟩ :=
        nodesAtAux_leaf_hist (next c) i u (cw * prob c) ms h_hist hmatch ν hν a₀
      refine ⟨⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩, ?_, suf, hsuf⟩
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
        true_and]
      exact ⟨c, ℓ, hℓ, rfl⟩
  | .decision j v next, i, u, cw, ms, h_hist, hmatch, ν, hν, a₀ => by
      classical
      have hsub : ∀ (a : A j v) (ν' : DecisionNode ι I A i u),
          ν' ∈ nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩]) →
          ∃ ℓ ∈ leavesAux (.decision j v next) h_hist, ∃ suf,
            ℓ.hist i = playerHist i ν'.moves ++ ⟨u, a₀⟩ :: suf := by
        intro a ν' hν'
        have hmatch' : Function.update h_hist j (h_hist j ++ [⟨v, a⟩]) i =
            playerHist i (ms ++ [⟨j, v, a⟩]) := by
          rw [playerHist_append]
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self, playerHist_singleton_self, hmatch]
          · rw [Function.update_of_ne (Ne.symm hji), playerHist_singleton_of_ne hji, hmatch,
              List.append_nil]
        obtain ⟨ℓ, hℓ, suf, hsuf⟩ :=
          nodesAtAux_leaf_hist (next a) i u cw (ms ++ [⟨j, v, a⟩])
            (Function.update h_hist j (h_hist j ++ [⟨v, a⟩])) hmatch' ν' hν' a₀
        refine ⟨ℓ, ?_, suf, hsuf⟩
        simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨a, hℓ⟩
      dsimp only [nodesAtAux] at hν
      by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
      · have hji : j = i := congrArg Sigma.fst heq
        subst hji
        have hvu : v = u := by cases heq; rfl
        subst hvu
        simp only [↓reduceDIte, List.mem_cons, List.mem_flatMap, Finset.mem_toList,
          Finset.mem_univ, true_and] at hν
        rcases hν with rfl | ⟨a, hν'⟩
        · obtain ⟨ℓ, hℓ, _⟩ := list_mem_leavesAux_cfr (next a₀)
            (Function.update h_hist j (h_hist j ++ [⟨v, a₀⟩]))
          obtain ⟨suf, hsuf⟩ := exists_suffix_leavesAux_cfr (next a₀)
            (Function.update h_hist j (h_hist j ++ [⟨v, a₀⟩])) ℓ hℓ j
          refine ⟨ℓ, ?_, suf, ?_⟩
          · simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨a₀, hℓ⟩
          · rw [hsuf, Function.update_self, hmatch, List.append_assoc, List.cons_append,
              List.nil_append]
        · exact hsub a ν hν'
      · simp only [heq, ↓reduceDIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and] at hν
        rcases hν with ⟨a, hν'⟩
        exact hsub a ν hν'

private lemma selfNodeWeight_eq_of_isPerfectRecall [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (i : ι) (u : I i) (ν : DecisionNode ι I A i u) (hν : ν ∈ nodesAt t i u)
    (q : ∀ v : I i, A i v → ℝ) :
    selfNodeWeight ν q =
      ((hpr.2.choose i u).map fun p ↦ q p.1 p.2).prod ∧
      ((hpr.2.choose i u).map Sigma.fst).Nodup := by
  let a₀ : A i u := Classical.arbitrary (A i u)
  obtain ⟨ℓ, hℓ, suf, hsuf⟩ :=
    nodesAtAux_leaf_hist t i u 1 [] (fun _ ↦ []) rfl ν hν a₀
  have hprior := hpr.2.choose_spec ℓ hℓ i u (playerHist i ν.moves) suf a₀ hsuf
  have hnodup_leaf := hpr.1 ℓ hℓ i
  rw [hsuf, hprior, List.map_append, List.nodup_append] at hnodup_leaf
  refine ⟨?_, hnodup_leaf.1⟩
  rw [selfNodeWeight_eq_prod_playerHist, hprior]

private lemma mem_leavesAux_of_mem_leavesAux_chance {c_num : ℕ}
    [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (prob : Fin (c_num + 1) → ℝ) (next : Fin (c_num + 1) → GameTree ι I A)
    {h : ∀ j, List (Σ v : I j, A j v)} {c : Fin (c_num + 1)} {ℓ : Leaf ι I A}
    (hℓ : ℓ ∈ leavesAux (next c) h) :
    (⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ : Leaf ι I A) ∈
      leavesAux (.chance c_num prob next) h := by
  simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
    true_and]
  exact ⟨c, ℓ, hℓ, rfl⟩

private lemma abs_evalBehavioral_le_of_leavesAux [DecidableEq ι] [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (h : ∀ j, List (Σ v : I j, A j v)) (i : ι) (M : ℝ),
      0 ≤ M → t.ChanceValid →
      (∀ ℓ ∈ leavesAux t h, |ℓ.loss i| ≤ M) →
      ∀ (b : ∀ j (v : I j), A j v → ℝ), (∀ j v, b j v ∈ simplex (A j v)) →
        |evalBehavioral t b i| ≤ M
  | .terminal loss, h, i, M, _, _, hbound, _, _ =>
      hbound ⟨1, h, loss⟩ (by simp [leavesAux])
  | .chance _ prob next, h, i, M, hM, hcv, hbound, b, hb => by
      simp only [evalBehavioral]
      calc |∑ c, prob c * evalBehavioral (next c) b i|
          ≤ ∑ c, |prob c * evalBehavioral (next c) b i| := abs_sum_le_sum_abs _ _
        _ = ∑ c, prob c * |evalBehavioral (next c) b i| := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hcv.1 c)]
        _ ≤ ∑ c, prob c * M := by
            refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hcv.1 c)
            refine abs_evalBehavioral_le_of_leavesAux (next c) h i M hM (hcv.2.2 c) ?_ b hb
            intro ℓ hℓ
            exact hbound ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩
              (mem_leavesAux_of_mem_leavesAux_chance prob next hℓ)
        _ = M := by rw [← Finset.sum_mul, hcv.2.1, one_mul]
  | .decision j v next, h, i, M, hM, hcv, hbound, b, hb => by
      simp only [evalBehavioral]
      calc |∑ a : A j v, b j v a * evalBehavioral (next a) b i|
          ≤ ∑ a : A j v, |b j v a * evalBehavioral (next a) b i| := abs_sum_le_sum_abs _ _
        _ = ∑ a : A j v, b j v a * |evalBehavioral (next a) b i| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_simplex (hb j v) a)]
        _ ≤ ∑ a : A j v, b j v a * M := by
            refine Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left ?_ (nonneg_of_mem_simplex (hb j v) a)
            refine abs_evalBehavioral_le_of_leavesAux (next a)
              (Function.update h j (h j ++ [⟨v, a⟩])) i M hM (hcv a) ?_ b hb
            intro ℓ hℓ
            refine hbound ℓ ?_
            simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨a, hℓ⟩
        _ = M := by rw [← Finset.sum_mul, sum_eq_one_of_mem_simplex (hb j v), one_mul]

private lemma nodesAtAux_eq_nil_of_noVisit_cfr [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι) (u : I i) (cw : ℝ)
      (ms : List (Σ (j : ι) (v : I j), A j v)),
      NoVisit t i u → nodesAtAux i u t cw ms = []
  | .terminal _, _, _, _, _, _ => rfl
  | .chance _ prob next, i, u, cw, ms, hnv => by
      simp only [nodesAtAux, List.flatMap_eq_nil_iff, Finset.mem_toList, Finset.mem_univ,
        true_implies]
      exact fun c ↦ nodesAtAux_eq_nil_of_noVisit_cfr (next c) i u (cw * prob c) ms (hnv c)
  | .decision j v next, i, u, cw, ms, hnv => by
      have hrest : (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
          nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])) = [] := by
        simp only [List.flatMap_eq_nil_iff, Finset.mem_toList, Finset.mem_univ, true_implies]
        exact fun a ↦ nodesAtAux_eq_nil_of_noVisit_cfr (next a) i u cw _ (hnv.2 a)
      dsimp only [nodesAtAux]
      rw [hrest]
      classical
      simp [hnv.1]

private lemma infoSetReachProb_aux_le [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A), t.NoRepeat → t.ChanceValid →
      ∀ (i : ι) (u : I i) (cw : ℝ) (ms : List (Σ (j : ι) (v : I j), A j v))
        (p : ∀ j (v : I j), A j v → ℝ),
        0 ≤ cw → (∀ j v, p j v ∈ simplex (A j v)) →
        (∀ m ∈ ms, 0 ≤ p m.1 m.2.1 m.2.2) →
        ((nodesAtAux i u t cw ms).map fun ν ↦ nodeWeight ν p).sum ≤
          cw * (ms.map fun m ↦ p m.1 m.2.1 m.2.2).prod
  | .terminal _, _, _, _, _, cw, ms, p, hcw, _, hms => by
      simp only [nodesAtAux, List.map_nil, List.sum_nil]
      exact mul_nonneg hcw (List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
        exact hms m hm)
  | .chance _ prob next, hnr, hcv, i, u, cw, ms, p, hcw, hp, hms => by
      simp only [nodesAtAux, List.map_flatMap, list_sum_flatMap_cfr]
      rw [Finset.sum_map_toList]
      calc ∑ c, ((nodesAtAux i u (next c) (cw * prob c) ms).map fun ν ↦ nodeWeight ν p).sum
          ≤ ∑ c, cw * prob c * (ms.map fun m ↦ p m.1 m.2.1 m.2.2).prod := by
            refine Finset.sum_le_sum fun c _ ↦
              infoSetReachProb_aux_le (next c) (hnr c) (hcv.2.2 c) i u (cw * prob c) ms p
                (mul_nonneg hcw (hcv.1 c)) hp hms
        _ = cw * (ms.map fun m ↦ p m.1 m.2.1 m.2.2).prod * ∑ c, prob c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = cw * (ms.map fun m ↦ p m.1 m.2.1 m.2.2).prod := by rw [hcv.2.1, mul_one]
  | .decision j v next, hnr, hcv, i, u, cw, ms, p, hcw, hp, hms => by
      classical
      dsimp only [nodesAtAux]
      by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
      · have hji : j = i := congrArg Sigma.fst heq
        subst hji
        have hvu : v = u := by cases heq; rfl
        subst hvu
        have hnil : ∀ a : A j v, nodesAtAux j v (next a) cw (ms ++ [⟨j, v, a⟩]) = [] :=
          fun a ↦ nodesAtAux_eq_nil_of_noVisit_cfr (next a) j v cw _ (hnr.1 a)
        have hrest : (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
            nodesAtAux j v (next a) cw (ms ++ [⟨j, v, a⟩])) = [] := by
          simp [hnil]
        simp [↓reduceDIte, hrest, nodeWeight]
      · simp only [heq, ↓reduceDIte, List.map_flatMap, list_sum_flatMap_cfr]
        rw [Finset.sum_map_toList]
        calc ∑ a : A j v, ((nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])).map
                fun ν ↦ nodeWeight ν p).sum
            ≤ ∑ a : A j v, cw * ((ms ++ [(⟨j, v, a⟩ : Σ (k : ι) (w : I k), A k w)]).map
                fun m ↦ p m.1 m.2.1 m.2.2).prod := by
              refine Finset.sum_le_sum fun a _ ↦
                infoSetReachProb_aux_le (next a) (hnr.2 a) (hcv a) i u cw _ p hcw hp ?_
              intro m hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hms m hm
              · simp only [List.mem_singleton] at hm
                subst hm
                exact nonneg_of_mem_simplex (hp j v) a
          _ = cw * (ms.map fun m ↦ p m.1 m.2.1 m.2.2).prod * ∑ a : A j v, p j v a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              let m₀ : Σ (k : ι) (w : I k), A k w := ⟨j, v, a⟩
              have hsplit : ((ms ++ [m₀]).map
                    fun (m : Σ (k : ι) (w : I k), A k w) ↦ p m.1 m.2.1 m.2.2).prod =
                  (ms.map fun (m : Σ (k : ι) (w : I k), A k w) ↦ p m.1 m.2.1 m.2.2).prod *
                    p j v a := by
                simp only [m₀, List.map_append, List.map_cons, List.map_nil, List.prod_append,
                  List.prod_cons, List.prod_nil, mul_one]
              rw [hsplit]
              ring
          _ = cw * (ms.map fun m ↦ p m.1 m.2.1 m.2.2).prod := by
              rw [sum_eq_one_of_mem_simplex (hp j v), mul_one]

private lemma nodup_second_eq {α : Type*} {β : α → Type*} :
    ∀ {h : List (Σ x : α, β x)}, (h.map Sigma.fst).Nodup →
      ∀ {x : α} {a b : β x}, ⟨x, a⟩ ∈ h → ⟨x, b⟩ ∈ h → a = b
  | [], _, _, _, _, ha, _ => by simp at ha
  | ⟨y, c⟩ :: hs, hnd, x, a, b, ha, hb => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map, Sigma.exists, exists_and_right,
        exists_eq_right, not_exists] at hnd
      rcases List.mem_cons.mp ha with ha_eq | ha_mem
      · cases ha_eq
        rcases List.mem_cons.mp hb with hb_eq | hb_mem
        · cases hb_eq; rfl
        · exact absurd hb_mem (hnd.1 b)
      · rcases List.mem_cons.mp hb with hb_eq | hb_mem
        · cases hb_eq
          exact absurd ha_mem (hnd.1 a)
        · exact nodup_second_eq hnd.2 ha_mem hb_mem

private lemma exists_simplex_matching_hist {i : ι}
    [∀ v : I i, Fintype (A i v)] [∀ v : I i, Nonempty (A i v)]
    (h : List (Σ v : I i, A i v)) (hnd : (h.map Sigma.fst).Nodup) :
    ∃ σ : ∀ v : I i, A i v → ℝ,
      (∀ v, σ v ∈ simplex (A i v)) ∧ (h.map fun p ↦ σ p.1 p.2).prod = 1 := by
  classical
  let s : PureStrat I A i := fun v ↦
    if hmem : ∃ a : A i v, ⟨v, a⟩ ∈ h then hmem.choose else Classical.arbitrary (A i v)
  let σ : ∀ v : I i, A i v → ℝ := fun v a ↦ if a = s v then 1 else 0
  have hσ_mem : ∀ v, σ v ∈ simplex (A i v) := fun v ↦ by
    refine mem_simplex.mpr ⟨fun a ↦ ?_, ?_⟩
    · dsimp only [σ]
      split_ifs <;> norm_num
    · dsimp only [σ]
      simp
  refine ⟨σ, hσ_mem, ?_⟩
  have hmatch : ∀ p ∈ h, σ p.1 p.2 = 1 := by
    intro p hp
    rcases p with ⟨v, a⟩
    have hex : ∃ a' : A i v, ⟨v, a'⟩ ∈ h := ⟨a, hp⟩
    have hs_eq : s v = hex.choose := dite_eq_left hex
    have ha_eq : a = hex.choose := nodup_second_eq hnd hp hex.choose_spec
    have hs_a : a = s v := ha_eq.trans hs_eq.symm
    dsimp only [σ]
    exact ite_eq_left_of_eq_true _ _ (eq_true hs_a)
  exact List.prod_eq_one fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact hmatch p hp

private lemma cfNodeWeight_nonneg_aux [DecidableEq ι] [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (_ht : t.ChanceValid) (i : ι) (u : I i) (cw : ℝ)
      (ms : List (Σ (j : ι) (v : I j), A j v)) (b : ∀ j (v : I j), A j v → ℝ),
      0 ≤ cw → (∀ j v, b j v ∈ simplex (A j v)) →
      (∀ m ∈ ms, 0 ≤ cfMoveFactor i b m) →
      ∀ ν ∈ nodesAtAux i u t cw ms, 0 ≤ cfNodeWeight ν b
  | .terminal _, _, _, _, _, _, _, _, _, _, ν, hν => by simp [nodesAtAux] at hν
  | .chance _ prob next, hcv, i, u, cw, ms, b, hcw, hb, hms, ν, hν => by
      simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν
      rcases hν with ⟨c, hν⟩
      exact cfNodeWeight_nonneg_aux (next c) (hcv.2.2 c) i u (cw * prob c) ms b
        (mul_nonneg hcw (hcv.1 c)) hb hms ν hν
  | .decision j v next, hcv, i, u, cw, ms, b, hcw, hb, hms, ν, hν => by
      classical
      have hms' : ∀ a : A j v, ∀ m ∈ ms ++ [⟨j, v, a⟩], 0 ≤ cfMoveFactor i b m := by
        intro a m hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hms m hm
        · simp only [List.mem_singleton] at hm
          subst hm
          by_cases hji : j = i
          · subst hji; simp [cfMoveFactor]
          · simp [cfMoveFactor, hji, nonneg_of_mem_simplex (hb j v) a]
      dsimp only [nodesAtAux] at hν
      by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
      · simp only [heq, ↓reduceDIte, List.mem_cons, List.mem_flatMap, Finset.mem_toList,
          Finset.mem_univ, true_and] at hν
        rcases hν with rfl | ⟨a, hν'⟩
        · exact mul_nonneg hcw (List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
            exact hms m hm)
        · exact cfNodeWeight_nonneg_aux (next a) (hcv a) i u cw _ b hcw hb (hms' a) ν hν'
      · simp only [heq, ↓reduceDIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and] at hν
        rcases hν with ⟨a, hν'⟩
        exact cfNodeWeight_nonneg_aux (next a) (hcv a) i u cw _ b hcw hb (hms' a) ν hν'

private lemma cfActionLoss_abs_le [DecidableEq ι] [∀ j v, Fintype (A j v)]
    [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    {i : ι} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ℓ ∈ t.leaves, |ℓ.loss i| ≤ M)
    (b : ∀ j (v : I j), A j v → ℝ) (hb : ∀ j v, b j v ∈ simplex (A j v))
    (u : I i) (a : A i u) :
    |cfActionLoss t i b u a| ≤ M := by
  by_cases hnil : nodesAt t i u = []
  · simp [cfActionLoss, hnil, hM]
  · obtain ⟨ν₀, hν₀⟩ := List.exists_mem_of_ne_nil (nodesAt t i u) hnil
    have hnd : ((hpr.2.choose i u).map Sigma.fst).Nodup :=
      (selfNodeWeight_eq_of_isPerfectRecall t hpr i u ν₀ hν₀ (fun _ _ ↦ 1)).2
    obtain ⟨σ, hσ_mem, hσ_prod⟩ := exists_simplex_matching_hist (hpr.2.choose i u) hnd
    have hcf_sum_le : ((nodesAt t i u).map fun ν ↦ cfNodeWeight ν b).sum ≤ 1 := by
      have hcongr : (nodesAt t i u).map (fun ν ↦ cfNodeWeight ν b) =
          (nodesAt t i u).map (fun ν ↦ nodeWeight ν (Function.update b i σ)) := by
        refine List.map_congr_left fun ν hν ↦ ?_
        have hself : selfNodeWeight ν σ = 1 := by
          rw [(selfNodeWeight_eq_of_isPerfectRecall t hpr i u ν hν σ).1]
          exact hσ_prod
        rw [nodeWeight_update_eq_cfNodeWeight_mul_selfNodeWeight, hself, mul_one]
      rw [hcongr]
      have hnr : t.NoRepeat := noRepeat_of_isPerfectRecall hpr
      have hupd_mem : ∀ j v, Function.update b i σ j v ∈ simplex (A j v) := by
        intro j v
        by_cases hj : j = i
        · subst hj; simpa using hσ_mem v
        · rw [Function.update_of_ne hj]; exact hb j v
      have hreach := infoSetReachProb_aux_le t hnr hcv i u 1 [] (Function.update b i σ)
        zero_le_one hupd_mem (fun _ hm ↦ absurd hm List.not_mem_nil)
      simpa [nodesAt] using hreach
    have hcont_bound : ∀ ν ∈ nodesAt t i u, |evalBehavioral (ν.cont a) b i| ≤ M := by
      intro ν _
      have hsub : ∀ (t' : GameTree ι I A) (h' : ∀ j, List (Σ v : I j, A j v)) (cw' : ℝ)
          (ms' : List (Σ (j : ι) (v : I j), A j v)) (ν' : DecisionNode ι I A i u),
          t'.ChanceValid → (∀ ℓ ∈ leavesAux t' h', |ℓ.loss i| ≤ M) →
          ν' ∈ nodesAtAux i u t' cw' ms' →
          |evalBehavioral (ν'.cont a) b i| ≤ M := by
        intro t'
        induction t' with
        | terminal _ =>
            intro _ _ _ _ _ _ hν'
            simp [nodesAtAux] at hν'
        | chance _ prob next ih =>
            intro h' cw' ms' ν' hcv' hbd' hν'
            simp only [nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and] at hν'
            rcases hν' with ⟨c, hν'⟩
            refine ih c h' (cw' * prob c) ms' ν' (hcv'.2.2 c) (fun ℓ hℓ ↦
              hbd' ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩
                (mem_leavesAux_of_mem_leavesAux_chance prob next hℓ)) hν'
        | decision j v next ih =>
            intro h' cw' ms' ν' hcv' hbd' hν'
            classical
            dsimp only [nodesAtAux] at hν'
            have hnext : ∀ (a' : A j v) (ν'' : DecisionNode ι I A i u),
                ν'' ∈ nodesAtAux i u (next a') cw' (ms' ++ [⟨j, v, a'⟩]) →
                |evalBehavioral (ν''.cont a) b i| ≤ M := by
              intro a' ν'' hν''
              refine ih a' (Function.update h' j (h' j ++ [⟨v, a'⟩])) cw'
                (ms' ++ [⟨j, v, a'⟩]) ν'' (hcv' a') (fun ℓ hℓ ↦ hbd' ℓ ?_) hν''
              simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and]
              exact ⟨a', hℓ⟩
            by_cases heq : (⟨j, v⟩ : Σ k, I k) = ⟨i, u⟩
            · have hji : j = i := congrArg Sigma.fst heq
              subst hji
              have hvu : v = u := by cases heq; rfl
              subst hvu
              simp only [↓reduceDIte, List.mem_cons, List.mem_flatMap, Finset.mem_toList,
                Finset.mem_univ, true_and] at hν'
              rcases hν' with rfl | ⟨a', hν''⟩
              · dsimp only [castAction_rfl]
                refine abs_evalBehavioral_le_of_leavesAux (next a)
                  (Function.update h' j (h' j ++ [⟨v, a⟩])) j M hM (hcv' a) (fun ℓ hℓ ↦
                    hbd' ℓ ?_) b hb
                simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                  true_and]
                exact ⟨a, hℓ⟩
              · exact hnext a' ν' hν''
            · simp only [heq, ↓reduceDIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and] at hν'
              rcases hν' with ⟨a', hν''⟩
              exact hnext a' ν' hν''
      exact hsub t (fun _ ↦ []) 1 [] ν hcv hbound ‹ν ∈ nodesAt t i u›
    have hnonneg : ∀ ν ∈ nodesAt t i u, 0 ≤ cfNodeWeight ν b := fun ν hν ↦
      cfNodeWeight_nonneg_aux t hcv i u 1 [] b zero_le_one hb
        (fun _ hm ↦ absurd hm List.not_mem_nil) ν hν
    have habs : ∀ L : List (DecisionNode ι I A i u),
        (∀ ν ∈ L, 0 ≤ cfNodeWeight ν b) →
        (∀ ν ∈ L, |evalBehavioral (ν.cont a) b i| ≤ M) →
        |(L.map fun ν ↦ cfNodeWeight ν b * evalBehavioral (ν.cont a) b i).sum| ≤
          (L.map fun ν ↦ cfNodeWeight ν b).sum * M := by
      intro L hnn hbd
      induction L with
      | nil => simp
      | cons ν L ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have h1 : |cfNodeWeight ν b * evalBehavioral (ν.cont a) b i| ≤ cfNodeWeight ν b * M := by
            rw [abs_mul, abs_of_nonneg (hnn ν List.mem_cons_self)]
            exact mul_le_mul_of_nonneg_left (hbd ν List.mem_cons_self)
              (hnn ν List.mem_cons_self)
          have h2 := ih (fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx))
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hmain := habs (nodesAt t i u) hnonneg hcont_bound
    dsimp only [cfActionLoss]
    exact hmain.trans (by
      calc ((nodesAt t i u).map fun ν ↦ cfNodeWeight ν b).sum * M
          ≤ 1 * M := mul_le_mul_of_nonneg_right hcf_sum_le hM
        _ = M := one_mul M)

end DecompositionHelpers

section MainTheorems

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

private lemma list_prod_le_one_of_Icc :
    ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) → l.prod ≤ 1
  | [], _ => by simp
  | x :: l, hl => by
      have hx := hl x List.mem_cons_self
      have hl' := list_prod_le_one_of_Icc fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      have hnn : 0 ≤ l.prod := List.prod_nonneg fun y hy ↦ (hl y (List.mem_cons_of_mem _ hy)).1
      simp only [List.prod_cons]
      nlinarith

/-- **Counterfactual regret decomposition (`11.09`, Zinkevich–Johanson–Bowling–Piccione).**
For any sequence of behavioral strategy profiles `b` on a finite perfect-recall extensive-form game
tree `t`, player `i`'s cumulative full behavioral regret against any alternative behavioral strategy
`q` over horizon `T` is bounded above by the sum over all information sets `u : I i` of the
positive parts of the immediate counterfactual regrets. This differs from [zinkevich2008] by
formulating the decomposition in loss-minimization form with explicit `GameTree.IsPerfectRecall`
reach factorization. -/
@[main_result, cite zinkevich2008 "Theorem 3, counterfactual regret decomposition"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret) (rate := "")]
theorem cfr_regret_decomposition [DecidableEq ι] (i : ι) [Fintype (I i)]
    [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (b : ℕ → ∀ j (v : I j), A j v → ℝ)
    (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) (T : ℕ) :
    ∑ r ∈ range T, (evalBehavioral t (b r) i - evalBehavioral t (Function.update (b r) i q) i) ≤
      ∑ u : I i, Finset.univ.sup' Finset.univ_nonempty fun a : A i u ↦
        max (∑ r ∈ range T,
          ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
            cfActionLoss t i (b r) u a)) 0 := by
  let prior := hpr.2.choose
  have hterm : ∀ r, evalBehavioral t (b r) i - evalBehavioral t (Function.update (b r) i q) i =
      ∑ u : I i, ((prior i u).map fun p ↦ q p.1 p.2).prod *
        ∑ a : A i u, q u a *
          ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
            cfActionLoss t i (b r) u a) := by
    intro r
    rw [evalBehavioral_sub_update_eq t (b r) q]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ((nodesAt t i u).map fun ν ↦
          cfNodeWeight ν (b r) * selfNodeWeight ν q *
            ∑ a : A i u, (b r i u a - q u a) * evalBehavioral (ν.cont a) (b r) i).sum =
        ((prior i u).map fun p ↦ q p.1 p.2).prod *
          ∑ a : A i u, (b r i u a - q u a) * cfActionLoss t i (b r) u a := by
      have hmap : ((nodesAt t i u).map fun ν ↦
            cfNodeWeight ν (b r) * selfNodeWeight ν q *
              ∑ a : A i u, (b r i u a - q u a) * evalBehavioral (ν.cont a) (b r) i).sum =
          ((prior i u).map fun p ↦ q p.1 p.2).prod *
            ((nodesAt t i u).map fun ν ↦
              ∑ a : A i u, (b r i u a - q u a) *
                (cfNodeWeight ν (b r) * evalBehavioral (ν.cont a) (b r) i)).sum := by
        rw [← list_sum_map_mul_left_cfr]
        congr 1
        refine List.map_congr_left fun ν hν ↦ ?_
        have hself := (selfNodeWeight_eq_of_isPerfectRecall t hpr i u ν hν q).1
        rw [hself]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hmap]
      congr 1
      dsimp only [cfActionLoss]
      clear hmap
      induction (nodesAt t i u) with
      | nil => simp
      | cons ν L ih =>
          simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
    rw [hconst]
    congr 1
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul,
      sum_eq_one_of_mem_simplex (hq u), one_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hpi_nonneg : 0 ≤ ((prior i u).map fun p ↦ q p.1 p.2).prod :=
    List.prod_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact nonneg_of_mem_simplex (hq p.1) p.2
  have hpi_le_one : ((prior i u).map fun p ↦ q p.1 p.2).prod ≤ 1 :=
    list_prod_le_one_of_Icc fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact ⟨nonneg_of_mem_simplex (hq p.1) p.2, le_one_of_mem_simplex (hq p.1) p.2⟩
  set M_u : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a : A i u ↦
    max (∑ r ∈ range T,
      ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
        cfActionLoss t i (b r) u a)) 0
  have hM_nonneg : 0 ≤ M_u := by
    let a₀ : A i u := Classical.arbitrary (A i u)
    exact (le_max_right _ 0).trans (Finset.le_sup' (f := fun a : A i u ↦
      max (∑ r ∈ range T,
        ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
          cfActionLoss t i (b r) u a)) 0) (Finset.mem_univ a₀))
  have hact_le : ∑ a : A i u, ∑ r ∈ range T, q u a *
      ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
        cfActionLoss t i (b r) u a) ≤ M_u := by
    calc ∑ a : A i u, ∑ r ∈ range T, q u a *
            ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
              cfActionLoss t i (b r) u a)
        = ∑ a : A i u, q u a * ∑ r ∈ range T,
            ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
              cfActionLoss t i (b r) u a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
      _ ≤ ∑ a : A i u, q u a * M_u := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ((le_max_left _ 0).trans
              (Finset.le_sup' (f := fun a' : A i u ↦
                max (∑ r ∈ range T,
                  ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
                    cfActionLoss t i (b r) u a')) 0) (Finset.mem_univ a)))
              (nonneg_of_mem_simplex (hq u) a)
      _ = M_u := by rw [← Finset.sum_mul, sum_eq_one_of_mem_simplex (hq u), one_mul]
  calc ((prior i u).map fun p ↦ q p.1 p.2).prod * ∑ a : A i u, ∑ r ∈ range T, q u a *
          ((∑ c : A i u, b r i u c * cfActionLoss t i (b r) u c) -
            cfActionLoss t i (b r) u a)
      ≤ ((prior i u).map fun p ↦ q p.1 p.2).prod * M_u :=
        mul_le_mul_of_nonneg_left hact_le hpi_nonneg
    _ ≤ 1 * M_u := mul_le_mul_of_nonneg_right hpi_le_one hM_nonneg
    _ = M_u := one_mul M_u

/-- **CFR with regret matching (`11.09`, Zinkevich–Johanson–Bowling–Piccione).**
When every information set independently updates its behavioral distribution via regret matching on
instantaneous counterfactual action losses (`cfrStrategy`), player `i`'s cumulative full behavioral
regret over horizon `T` is at most `∑ u : I i, (2 * M) * √(|A i u| * T)` whenever terminal losses
are bounded by `M`. This differs from [zinkevich2008] by using uniform action-loss range `2 * M`
derived from `cfActionLoss_abs_le`. -/
@[main_result, cite zinkevich2008 "Theorem 4, CFR with regret matching" (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "sum_u 2*M * sqrt(|A_u| * T)")]
theorem cfr_regret_matching_rate [DecidableEq ι] (i : ι) [Fintype (I i)]
    [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ℓ ∈ t.leaves, |ℓ.loss i| ≤ M)
    (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) (T : ℕ) :
    ∑ r ∈ range T,
        (evalBehavioral t (cfrStrategy t r) i -
          evalBehavioral t (Function.update (cfrStrategy t r) i q) i) ≤
      ∑ u : I i, (2 * M) * Real.sqrt ((Fintype.card (A i u) : ℝ) * T) := by
  have hdecomp := cfr_regret_decomposition i t hpr (cfrStrategy t) q hq T
  refine hdecomp.trans (Finset.sum_le_sum fun u _ ↦ ?_)
  refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
  have hnonneg : 0 ≤ (2 * M) * Real.sqrt ((Fintype.card (A i u) : ℝ) * T) := by positivity
  refine max_le ?_ hnonneg
  let ℓ_u : ℕ → A i u → ℝ := fun r c ↦ cfActionLoss t i (cfrStrategy t r) u c
  have hdiff : ∀ r c d, |ℓ_u r c - ℓ_u r d| ≤ 2 * M := fun r c d ↦ by
    have hc := cfActionLoss_abs_le t hpr hcv hM hbound (cfrStrategy t r)
      (fun j v ↦ cfrStrategy_mem t r j v) u c
    have hd := cfActionLoss_abs_le t hpr hcv hM hbound (cfrStrategy t r)
      (fun j v ↦ cfrStrategy_mem t r j v) u d
    calc |ℓ_u r c - ℓ_u r d|
        ≤ |ℓ_u r c| + |ℓ_u r d| := abs_sub _ _
      _ ≤ M + M := add_le_add hc hd
      _ = 2 * M := by ring
  have hrm := regretMatching_external_regret_le ℓ_u (by linarith) hdiff T a
  simpa [ℓ_u, cfrStrategy_eq_regretMatchingStrategy] using hrm

end MainTheorems

section TwoPlayerZeroSum

private lemma activeSum_behavioralToMixed_cfr {ι : Type*} {I : ι → Type*}
    {A : ∀ i, I i → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    (b : ∀ i (u : I i), A i u → ℝ) (i : ι) (hb : ∀ u, ∑ a : A i u, b i u a = 1)
    (h : List (Σ u : I i, A i u)) (hnodup : (h.map Sigma.fst).Nodup) :
    activeSum (behavioralToMixed b) i h = histBehavWeight h b := by
  classical
  let weight : List (Σ u : I i, A i u) → (u : I i) → A i u → ℝ :=
    fun h' u a ↦ if ∀ p ∈ h', (hp : p.1 = u) → hp ▸ p.2 = a then b i u a else 0
  have hprod_weight : ∀ (h' : List (Σ u : I i, A i u)) (s : PureStrat I A i),
      (if matchesHist h' s then behavioralToMixed b i s else 0) = ∏ u : I i, weight h' u (s u) := by
    intro h' s
    by_cases hm : matchesHist h' s
    · have hw : ∀ u : I i, weight h' u (s u) = b i u (s u) := fun u ↦ by
        have hfor : ∀ p ∈ h', (hp : p.1 = u) → hp ▸ p.2 = s u := fun p hp hpu ↦ by
          subst hpu; exact (hm p hp).symm
        exact ite_eq_left_of_eq_true _ _ (eq_true hfor)
      simp only [hm, ↓reduceIte, behavioralToMixed]
      exact (Finset.prod_congr rfl fun u _ ↦ hw u).symm
    · simp only [hm, ↓reduceIte]
      change ¬ ∀ p ∈ h', s p.1 = p.2 at hm
      push Not at hm
      rcases hm with ⟨p, hp, hne⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ p.1) ?_).symm
      have hneg : ¬ ∀ q ∈ h', (hq : q.1 = p.1) → hq ▸ q.2 = s p.1 := fun hfor ↦
        hne (hfor p hp rfl).symm
      exact ite_eq_right_of_eq_false _ _ (eq_false hneg)
  have hfactor : ∀ (h' : List (Σ u : I i, A i u)), (h'.map Sigma.fst).Nodup →
      (∏ u : I i, ∑ a : A i u, weight h' u a) = histBehavWeight h' b := by
    intro h'
    induction h' with
    | nil =>
        intro _
        simp only [weight, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte,
          histBehavWeight, List.map_nil, List.prod_nil]
        exact Finset.prod_eq_one fun u _ ↦ hb u
    | cons p h' ih =>
        intro hnd
        rcases p with ⟨u₀, a₀⟩
        simp only [List.map_cons, List.nodup_cons, List.mem_map, Sigma.exists, exists_and_right,
          exists_eq_right, not_exists] at hnd
        have ih' := ih hnd.2
        have hself : (∑ a : A i u₀, weight (⟨u₀, a₀⟩ :: h') u₀ a) = b i u₀ a₀ := by
          have hcond : ∀ a : A i u₀,
              weight (⟨u₀, a₀⟩ :: h') u₀ a = if a = a₀ then b i u₀ a₀ else 0 := by
            intro a
            by_cases ha : a = a₀
            · subst ha
              have hfor : ∀ q ∈ ⟨u₀, a⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a := by
                intro q hq hqu
                rcases List.mem_cons.mp hq with hq_eq | hq_mem
                · subst hq_eq; rfl
                · exfalso
                  rcases q with ⟨uq, aq⟩
                  dsimp only at hqu
                  subst hqu
                  exact hnd.1 aq hq_mem
              exact (ite_eq_left_of_eq_true _ _ (eq_true hfor)).trans
                (ite_eq_left_of_eq_true _ _ (eq_true rfl)).symm
            · have hneg : ¬ ∀ q ∈ ⟨u₀, a₀⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a := fun hfor ↦
                ha (hfor ⟨u₀, a₀⟩ List.mem_cons_self rfl).symm
              exact (ite_eq_right_of_eq_false _ _ (eq_false hneg)).trans
                (ite_eq_right_of_eq_false _ _ (eq_false ha)).symm
          simp_rw [hcond]
          simp
        have hself_old : (∑ a : A i u₀, weight h' u₀ a) = 1 := by
          have hcond : ∀ a : A i u₀, weight h' u₀ a = b i u₀ a := fun a ↦ by
            have hfor : ∀ q ∈ h', (hq : q.1 = u₀) → hq ▸ q.2 = a := by
              intro q hq hqu
              exfalso
              rcases q with ⟨uq, aq⟩
              dsimp only at hqu
              subst hqu
              exact hnd.1 aq hq
            exact ite_eq_left_of_eq_true _ _ (eq_true hfor)
          simp_rw [hcond]
          exact hb u₀
        have heq_erase : (∏ u ∈ Finset.univ.erase u₀, ∑ a : A i u, weight (⟨u₀, a₀⟩ :: h') u a) =
            ∏ u ∈ Finset.univ.erase u₀, ∑ a : A i u, weight h' u a := by
          refine Finset.prod_congr rfl fun u hu ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          have hne : u₀ ≠ u := (Finset.ne_of_mem_erase hu).symm
          dsimp only [weight]
          congr 1
          refine propext ⟨fun hfor q hq hqu ↦ hfor q (List.mem_cons_of_mem _ hq) hqu,
            fun hfor q hq hqu ↦ ?_⟩
          rcases List.mem_cons.mp hq with hq_eq | hq_mem
          · rw [hq_eq] at hqu
            exact absurd hqu hne
          · exact hfor q hq_mem hqu
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀), hself, heq_erase]
        rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ ∑ a : A i u, weight h' u a)
          (Finset.mem_univ u₀), hself_old, one_mul] at ih'
        rw [ih']
        simp [histBehavWeight]
  simp only [activeSum]
  simp_rw [hprod_weight h]
  rw [← Fintype.prod_sum fun u a ↦ weight h u a]
  exact hfactor h hnodup

private lemma histBehavWeight_kuhnBehavioral_cfr {ι : Type*} {I : ι → Type*}
    {A : ∀ i, I i → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [DecidableEq ι] [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A)
    (prior : ∀ i, I i → List (Σ u : I i, A i u))
    (hprior : ∀ ℓ ∈ leaves t, ∀ (i : ι) (u : I i) p₁ p₂ (a : A i u),
      ℓ.hist i = p₁ ++ ⟨u, a⟩ :: p₂ → p₁ = prior i u)
    (μ : ∀ i, PureStrat I A i → ℝ) (hμ : ∀ i, μ i ∈ simplex (PureStrat I A i))
    {ℓ : Leaf ι I A} (hℓ : ℓ ∈ leaves t) (i : ι) :
    histBehavWeight (ℓ.hist i) (kuhnBehavioral prior μ) = activeSum μ i (ℓ.hist i) := by
  classical
  have hpref : ∀ p₁ p₂ : List (Σ v : I i, A i v),
      ℓ.hist i = p₁ ++ p₂ →
        histBehavWeight p₁ (kuhnBehavioral prior μ) = activeSum μ i p₁ := by
    intro p₁ p₂ heq
    induction p₁ using List.reverseRecOn generalizing p₂ with
    | nil =>
        simp only [histBehavWeight, List.map_nil, List.prod_nil, activeSum, matchesHist,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte]
        exact (hμ i).2.symm
    | append_singleton q x ih =>
        rcases x with ⟨u, a⟩
        have hcons : ℓ.hist i = q ++ ⟨u, a⟩ :: p₂ := by
          simpa [List.append_assoc] using heq
        have hp_eq : q = prior i u := hprior ℓ hℓ i u q p₂ a hcons
        have ih_q := ih (⟨u, a⟩ :: p₂) hcons
        simp only [histBehavWeight, List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one] at ih_q ⊢
        rw [ih_q]
        dsimp only [kuhnBehavioral]
        split_ifs with hw
        · have hq0 : activeSum μ i q = 0 := by rwa [hp_eq]
          have hle : activeSum μ i (q ++ [⟨u, a⟩]) ≤ activeSum μ i q := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            by_cases hm : matchesHist (q ++ [⟨u, a⟩]) s
            · have hm' : matchesHist q s := fun r hr ↦ hm r (List.mem_append_left _ hr)
              simp only [hm, hm', ↓reduceIte, le_rfl]
            · simp only [hm, ↓reduceIte]
              split_ifs <;> [exact (hμ i).1 s; exact le_rfl]
          have hnn : 0 ≤ activeSum μ i (q ++ [⟨u, a⟩]) :=
            Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact (hμ i).1 s; exact le_rfl]
          have h0 : activeSum μ i (q ++ [⟨u, a⟩]) = 0 := le_antisymm (hle.trans_eq hq0) hnn
          rw [hq0, zero_mul, h0]
        · rw [← hp_eq] at hw ⊢
          exact mul_div_cancel₀ _ hw
  exact hpref (ℓ.hist i) [] (List.append_nil _).symm

private lemma activeSum_empiricalMixed {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (T : ℕ) (i : ι) (h : List (Σ u : I i, A i u)) :
    activeSum (empiricalMixed b T) i h =
      (∑ r ∈ range T, activeSum (behavioralToMixed (b r)) i h) / (T : ℝ) := by
  classical
  simp only [activeSum, empiricalMixed]
  have hterm : ∀ s : PureStrat I A i,
      (if matchesHist h s then (∑ r ∈ range T, behavioralToMixed (b r) i s) / (T : ℝ) else 0) =
        (∑ r ∈ range T, if matchesHist h s then behavioralToMixed (b r) i s else 0) / (T : ℝ) := by
    intro s
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_comm (s := Finset.univ)]

private lemma evalMixed_zeroSum {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)]
    (t : GameTree (Fin 2) I A) (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    (μ : ∀ j : Fin 2, PureStrat I A j → ℝ) :
    evalMixed t μ 0 + evalMixed t μ 1 = 0 := by
  rw [evalMixed_eq_leafSum, evalMixed_eq_leafSum]
  have haux : ∀ L : List (Leaf (Fin 2) I A), (∀ ℓ ∈ L, ℓ.loss 0 + ℓ.loss 1 = 0) →
      ∀ (w : Leaf (Fin 2) I A → ℝ),
        (L.map fun ℓ ↦ w ℓ * ℓ.loss 0).sum + (L.map fun ℓ ↦ w ℓ * ℓ.loss 1).sum = 0 := by
    intro L hL w
    induction L with
    | nil => simp
    | cons ℓ L ih =>
        simp only [List.map_cons, List.sum_cons]
        have h01 := hL ℓ List.mem_cons_self
        have hrest := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
        have hsum : w ℓ * ℓ.loss 0 + w ℓ * ℓ.loss 1 = 0 := by
          rw [← mul_add, h01, mul_zero]
        linarith
  exact haux t.leaves hzs fun ℓ ↦
    ℓ.chanceWeight * ∏ i : Fin 2, activeSum μ i (ℓ.hist i)

private lemma evalBehavioral_zeroSum {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j (v : I j), Fintype (A j v)]
    (t : GameTree (Fin 2) I A) (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    (b : ∀ j : Fin 2, ∀ (v : I j), A j v → ℝ) :
    evalBehavioral t b 0 + evalBehavioral t b 1 = 0 := by
  rw [evalBehavioral_eq_leafSum, evalBehavioral_eq_leafSum]
  have haux : ∀ L : List (Leaf (Fin 2) I A), (∀ ℓ ∈ L, ℓ.loss 0 + ℓ.loss 1 = 0) →
      ∀ (w : Leaf (Fin 2) I A → ℝ),
        (L.map fun ℓ ↦ w ℓ * ℓ.loss 0).sum + (L.map fun ℓ ↦ w ℓ * ℓ.loss 1).sum = 0 := by
    intro L hL w
    induction L with
    | nil => simp
    | cons ℓ L ih =>
        simp only [List.map_cons, List.sum_cons]
        have h01 := hL ℓ List.mem_cons_self
        have hrest := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
        have hsum : w ℓ * ℓ.loss 0 + w ℓ * ℓ.loss 1 = 0 := by
          rw [← mul_add, h01, mul_zero]
        linarith
  exact haux t.leaves hzs fun ℓ ↦
    ℓ.chanceWeight * ∏ i : Fin 2, histBehavWeight (ℓ.hist i) b

private lemma evalMixed_deviate_empirical_eq_avg {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)]
    (t : GameTree (Fin 2) I A) (b : ℕ → ∀ j : Fin 2, ∀ (v : I j), A j v → ℝ)
    (T : ℕ) (i : Fin 2) (ν : PureStrat I A i → ℝ) (k : Fin 2) :
    evalMixed t (Game.deviate (empiricalMixed b T) i ν) k =
      (∑ r ∈ range T, evalMixed t (Game.deviate (behavioralToMixed (b r)) i ν) k) / (T : ℝ) := by
  rw [evalMixed_eq_leafSum]
  simp_rw [evalMixed_eq_leafSum]
  have hleaf : ∀ ℓ ∈ t.leaves,
      ℓ.chanceWeight *
          (∏ j : Fin 2, activeSum (Game.deviate (empiricalMixed b T) i ν) j (ℓ.hist j)) *
        ℓ.loss k =
      (∑ r ∈ range T,
        ℓ.chanceWeight *
          (∏ j : Fin 2, activeSum (Game.deviate (behavioralToMixed (b r)) i ν) j (ℓ.hist j)) *
          ℓ.loss k) / (T : ℝ) := by
    intro ℓ _
    by_cases hi : i = 0
    · subst hi
      have h0 : activeSum (Game.deviate (empiricalMixed b T) 0 ν) 0 (ℓ.hist 0) =
          activeSum (Game.deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) := by
        simp only [activeSum, Game.deviate_same]
      have h0r : ∀ r, activeSum (Game.deviate (behavioralToMixed (b r)) 0 ν) 0 (ℓ.hist 0) =
          activeSum (Game.deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) := fun r ↦ by
        simp only [activeSum, Game.deviate_same]
      have h1 : activeSum (Game.deviate (empiricalMixed b T) 0 ν) 1 (ℓ.hist 1) =
          (∑ r ∈ range T, activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) / (T : ℝ) := by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        have heq : activeSum (Game.deviate (empiricalMixed b T) 0 ν) 1 (ℓ.hist 1) =
            activeSum (empiricalMixed b T) 1 (ℓ.hist 1) := by
          simp only [activeSum, Game.deviate_of_ne _ hne]
        rw [heq, activeSum_empiricalMixed]
      have h1r : ∀ r, activeSum (Game.deviate (behavioralToMixed (b r)) 0 ν) 1 (ℓ.hist 1) =
          activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1) := fun r ↦ by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [activeSum, Game.deviate_of_ne _ hne]
      rw [Fin.prod_univ_two, h0, h1]
      simp_rw [Fin.prod_univ_two, h0r, h1r]
      calc ℓ.chanceWeight *
            (activeSum (Game.deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) *
              ((∑ r ∈ range T, activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) / (T : ℝ))) *
            ℓ.loss k
          = (ℓ.chanceWeight * activeSum (Game.deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) *
              ℓ.loss k * ∑ r ∈ range T, activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) /
              (T : ℝ) := by ring
        _ = (∑ r ∈ range T,
              ℓ.chanceWeight *
                (activeSum (Game.deviate (behavioralToMixed (b 0)) 0 ν) 0 (ℓ.hist 0) *
                  activeSum (behavioralToMixed (b r)) 1 (ℓ.hist 1)) * ℓ.loss k) / (T : ℝ) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
    · have hi1 : i = 1 := by omega
      subst hi1
      have h1 : activeSum (Game.deviate (empiricalMixed b T) 1 ν) 1 (ℓ.hist 1) =
          activeSum (Game.deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1) := by
        simp only [activeSum, Game.deviate_same]
      have h1r : ∀ r, activeSum (Game.deviate (behavioralToMixed (b r)) 1 ν) 1 (ℓ.hist 1) =
          activeSum (Game.deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1) := fun r ↦ by
        simp only [activeSum, Game.deviate_same]
      have h0 : activeSum (Game.deviate (empiricalMixed b T) 1 ν) 0 (ℓ.hist 0) =
          (∑ r ∈ range T, activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0)) / (T : ℝ) := by
        have hne : (0 : Fin 2) ≠ 1 := by decide
        have heq : activeSum (Game.deviate (empiricalMixed b T) 1 ν) 0 (ℓ.hist 0) =
            activeSum (empiricalMixed b T) 0 (ℓ.hist 0) := by
          simp only [activeSum, Game.deviate_of_ne _ hne]
        rw [heq, activeSum_empiricalMixed]
      have h0r : ∀ r, activeSum (Game.deviate (behavioralToMixed (b r)) 1 ν) 0 (ℓ.hist 0) =
          activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0) := fun r ↦ by
        have hne : (0 : Fin 2) ≠ 1 := by decide
        simp only [activeSum, Game.deviate_of_ne _ hne]
      rw [Fin.prod_univ_two, h0, h1]
      simp_rw [Fin.prod_univ_two, h0r, h1r]
      calc ℓ.chanceWeight *
            (((∑ r ∈ range T, activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0)) / (T : ℝ)) *
              activeSum (Game.deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1)) *
            ℓ.loss k
          = (ℓ.chanceWeight * activeSum (Game.deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1) *
              ℓ.loss k * ∑ r ∈ range T, activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0)) /
              (T : ℝ) := by ring
        _ = (∑ r ∈ range T,
              ℓ.chanceWeight *
                (activeSum (behavioralToMixed (b r)) 0 (ℓ.hist 0) *
                  activeSum (Game.deviate (behavioralToMixed (b 0)) 1 ν) 1 (ℓ.hist 1)) *
                ℓ.loss k) / (T : ℝ) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hL_sum : ∀ L : List (Leaf (Fin 2) I A), ∀ g : ℕ → Leaf (Fin 2) I A → ℝ,
      (L.map fun ℓ ↦ (∑ r ∈ range T, g r ℓ) / (T : ℝ)).sum =
        (∑ r ∈ range T, (L.map fun ℓ ↦ g r ℓ).sum) / (T : ℝ) := by
    intro L g
    induction L with
    | nil => simp
    | cons ℓ L ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib, add_div]
  calc (t.leaves.map fun ℓ ↦
          ℓ.chanceWeight *
            (∏ j : Fin 2, activeSum (Game.deviate (empiricalMixed b T) i ν) j (ℓ.hist j)) *
            ℓ.loss k).sum
      = (t.leaves.map fun ℓ ↦
          (∑ r ∈ range T,
            ℓ.chanceWeight *
              (∏ j : Fin 2, activeSum (Game.deviate (behavioralToMixed (b r)) i ν) j (ℓ.hist j)) *
              ℓ.loss k) / (T : ℝ)).sum := by
        congr 1
        exact List.map_congr_left hleaf
    _ = _ := hL_sum t.leaves _

private lemma evalBehavioral_update_kuhnBehavioral {ι : Type*} {I : ι → Type*}
    {A : ∀ i, I i → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (μ : ∀ j, PureStrat I A j → ℝ) (hμ : ∀ j, μ j ∈ simplex (PureStrat I A j))
    (i : ι) (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) :
    evalBehavioral t (Function.update (kuhnBehavioral hpr.2.choose μ) i q) i =
      evalMixed t (Game.deviate μ i (fun s ↦ ∏ u : I i, q u (s u))) i := by
  let prior := hpr.2.choose
  have hprior := hpr.2.choose_spec
  let b := kuhnBehavioral prior μ
  have hb_mem : ∀ j u, b j u ∈ simplex (A j u) :=
    fun j u ↦ kuhnBehavioral_mem_simplex prior hμ j u
  have hb'_mem : ∀ j u, Function.update b i q j u ∈ simplex (A j u) := fun j u ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hq u
    · rw [Function.update_of_ne hj]; exact hb_mem j u
  rw [← evalMixed_behavioralToMixed_eq t hpr.1 (Function.update b i q) hb'_mem i,
    evalMixed_eq_leafSum, evalMixed_eq_leafSum]
  congr 1
  refine List.map_congr_left fun leaf hleaf ↦ ?_
  have hprod : (∏ j : ι, activeSum (behavioralToMixed (Function.update b i q)) j (leaf.hist j)) =
      ∏ j : ι, activeSum (Game.deviate μ i (fun s ↦ ∏ u : I i, q u (s u))) j (leaf.hist j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [activeSum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [behavioralToMixed, Game.deviate_same]
    · have hact : activeSum (Game.deviate μ i (fun s ↦ ∏ u : I i, q u (s u))) j (leaf.hist j) =
          activeSum μ j (leaf.hist j) := by
        simp only [activeSum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Game.deviate_of_ne _ hj]
      have h1 := activeSum_behavioralToMixed_cfr (Function.update b i q) j (fun u ↦ (hb'_mem j u).2)
        (leaf.hist j) (hpr.1 leaf hleaf j)
      have h2 : histBehavWeight (leaf.hist j) (Function.update b i q) =
          histBehavWeight (leaf.hist j) b := by
        simp only [histBehavWeight]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        rw [Function.update_of_ne hj]
      rw [hact, h1, h2]
      exact histBehavWeight_kuhnBehavioral_cfr t prior hprior μ hμ hleaf j
  rw [hprod]

private lemma evalMixed_deviate_behavioralToMixed {ι : Type*} {I : ι → Type*}
    {A : ∀ i, I i → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hnorep : ∀ ℓ ∈ t.leaves, ∀ j, ((ℓ.hist j).map Sigma.fst).Nodup)
    (b : ∀ j (v : I j), A j v → ℝ) (hb : ∀ j v, b j v ∈ simplex (A j v))
    (i : ι) (q : ∀ u : I i, A i u → ℝ) (hq : ∀ u, q u ∈ simplex (A i u)) (k : ι) :
    evalMixed t (Game.deviate (behavioralToMixed b) i (fun s ↦ ∏ u : I i, q u (s u))) k =
      evalBehavioral t (Function.update b i q) k := by
  have hb'_mem : ∀ j u, Function.update b i q j u ∈ simplex (A j u) := fun j u ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hq u
    · rw [Function.update_of_ne hj]; exact hb j u
  rw [← evalMixed_behavioralToMixed_eq t hnorep (Function.update b i q) hb'_mem k,
    evalMixed_eq_leafSum, evalMixed_eq_leafSum]
  congr 1
  refine List.map_congr_left fun ℓ _ ↦ ?_
  have hprod : (∏ j : ι, activeSum (Game.deviate (behavioralToMixed b) i
        (fun s ↦ ∏ u : I i, q u (s u))) j (ℓ.hist j)) =
      ∏ j : ι, activeSum (behavioralToMixed (Function.update b i q)) j (ℓ.hist j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [activeSum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [behavioralToMixed, Game.deviate_same]
    · simp only [activeSum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [behavioralToMixed, Game.deviate_of_ne _ hj, Function.update_of_ne hj]
  rw [hprod]

/-- **Two-player zero-sum convergence of CFR (`11.09`, Zinkevich–Johanson–Bowling–Piccione).**
In a two-player zero-sum perfect-recall extensive-form game with terminal losses bounded in
`[-M, M]`, the reach-weighted average behavioral profile `bAvg := cfrAverageBehavioral` of
independent CFR regret-matching iterates is an `O(1 / √T)`-approximate behavioral Nash
equilibrium: neither player can improve their expected loss by more than
`(∑ i, ∑ u, (2 * M) * √(|A i u|)) / √T`. This differs from [zinkevich2008] by representing the
reach-weighted average profile explicitly via `kuhnBehavioral` applied to `empiricalMixed`. -/
@[main_result, cite zinkevich2008 "Theorem 2 & Theorem 4, zero-sum Nash convergence"
    (relation := adapted),
  convergence (problem := convexConcave) (algorithm := betterResponse) (mode := ergodic)
    (rate := "O(1/sqrt(T))")]
theorem cfr_zero_sum_nash_gap_rate {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)] [∀ j (v : I j), Nonempty (A j v)]
    (t : GameTree (Fin 2) I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ℓ ∈ t.leaves, ∀ i, |ℓ.loss i| ≤ M)
    {T : ℕ} (hT : 0 < T) :
    let bAvg := cfrAverageBehavioral hpr.2.choose (cfrStrategy t) T
    (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
      ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
        evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤
          (∑ k : Fin 2, ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) /
            Real.sqrt T := by
  intro bAvg
  have hb_mem : ∀ r j v, cfrStrategy t r j v ∈ simplex (A j v) :=
    fun r j v ↦ cfrStrategy_mem t r j v
  refine ⟨fun i u ↦ cfrAverageBehavioral_mem_simplex hpr.2.choose (cfrStrategy t) hb_mem hT i u,
    fun i q hq ↦ ?_⟩
  let μBar := empiricalMixed (cfrStrategy t) T
  have hμBar_mem : ∀ j, μBar j ∈ simplex (PureStrat I A j) :=
    fun j ↦ empiricalMixed_mem_simplex (cfrStrategy t) hb_mem hT j
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  let ν : PureStrat I A i → ℝ := fun s ↦ ∏ u : I i, q u (s u)
  have hν_mem : ν ∈ simplex (PureStrat I A i) := by
    refine mem_simplex.mpr ⟨fun s ↦ Finset.prod_nonneg fun u _ ↦ (hq u).1 (s u), ?_⟩
    rw [← Fintype.prod_sum (fun u a ↦ q u a)]
    exact Finset.prod_eq_one fun u _ ↦ (hq u).2
  have hreg_bound : ∀ (k : Fin 2) (q_k : ∀ u : I k, A k u → ℝ),
      (∀ u, q_k u ∈ simplex (A k u)) →
      (∑ r ∈ range T, evalBehavioral t (cfrStrategy t r) k) / (T : ℝ) -
        evalMixed t (Game.deviate μBar k (fun s ↦ ∏ u : I k, q_k u (s u))) k ≤
          (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T := by
    intro k q_k hqk
    rw [evalMixed_deviate_empirical_eq_avg]
    have hdev_eq : ∀ r, evalMixed t (Game.deviate (behavioralToMixed (cfrStrategy t r)) k
          (fun s ↦ ∏ u : I k, q_k u (s u))) k =
        evalBehavioral t (Function.update (cfrStrategy t r) k q_k) k :=
      fun r ↦ evalMixed_deviate_behavioralToMixed t hpr.1 (cfrStrategy t r) (hb_mem r) k q_k hqk k
    simp_rw [hdev_eq, ← sub_div, ← Finset.sum_sub_distrib]
    have hrate := cfr_regret_matching_rate k t hpr hcv hM (fun ℓ hℓ ↦ hbound ℓ hℓ k) q_k hqk T
    have hsqrt_rewrite :
        ∑ u : I k, (2 * M) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T) =
          (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) * Real.sqrt T := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    rw [hsqrt_rewrite] at hrate
    calc (∑ r ∈ range T, (evalBehavioral t (cfrStrategy t r) k -
            evalBehavioral t (Function.update (cfrStrategy t r) k q_k) k)) / (T : ℝ)
        ≤ ((∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) * Real.sqrt T) / (T : ℝ) :=
          div_le_div_of_nonneg_right hrate hTpos.le
      _ = (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T := by
          have hsq : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hTpos.le).symm
          calc ((∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) * Real.sqrt T) /
                (T : ℝ)
              = (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) *
                  (Real.sqrt T / (Real.sqrt T * Real.sqrt T)) := by
                conv_lhs => rhs; rw [hsq]
                ring
            _ = (∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T := by
                rw [div_mul_cancel_left₀ hsqrt_pos.ne']
                ring
  have hbAvg_eq : evalBehavioral t bAvg i = evalMixed t μBar i :=
    (evalBehavioral_eq_leafSum t bAvg i).trans <| by
      rw [evalMixed_eq_leafSum]
      congr 1
      refine List.map_congr_left fun ℓ hℓ ↦ ?_
      have hprod : (∏ j : Fin 2, histBehavWeight (ℓ.hist j) bAvg) =
          ∏ j : Fin 2, activeSum μBar j (ℓ.hist j) :=
        Finset.prod_congr rfl fun j _ ↦
          histBehavWeight_kuhnBehavioral_cfr t hpr.2.choose hpr.2.choose_spec μBar hμBar_mem hℓ j
      rw [hprod]
  have hdev_eq : evalBehavioral t (Function.update bAvg i q) i =
      evalMixed t (Game.deviate μBar i ν) i :=
    evalBehavioral_update_kuhnBehavioral t hpr μBar hμBar_mem i q hq
  rw [hbAvg_eq, hdev_eq]
  have hbAvg_deviate_eq : ∀ k : Fin 2,
      evalMixed t (Game.deviate μBar k (fun s ↦ ∏ u : I k, bAvg k u (s u))) k =
        evalMixed t μBar k := fun k ↦ by
    rw [evalMixed_eq_leafSum, evalMixed_eq_leafSum]
    congr 1
    refine List.map_congr_left fun ℓ hℓ ↦ ?_
    have hprod : (∏ j : Fin 2, activeSum (Game.deviate μBar k
          (fun s ↦ ∏ u : I k, bAvg k u (s u))) j (ℓ.hist j)) =
        ∏ j : Fin 2, activeSum μBar j (ℓ.hist j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj
        have hact : activeSum (Game.deviate μBar j (fun s ↦ ∏ u : I j, bAvg j u (s u))) j
              (ℓ.hist j) =
            activeSum (behavioralToMixed bAvg) j (ℓ.hist j) := by
          simp only [activeSum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [behavioralToMixed, Game.deviate_same]
        rw [hact, activeSum_behavioralToMixed_cfr bAvg j
          (fun u ↦ (cfrAverageBehavioral_mem_simplex hpr.2.choose (cfrStrategy t) hb_mem
            hT j u).2) (ℓ.hist j) (hpr.1 ℓ hℓ j)]
        exact histBehavWeight_kuhnBehavioral_cfr t hpr.2.choose hpr.2.choose_spec μBar hμBar_mem
          hℓ j
      · simp only [activeSum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Game.deviate_of_ne _ hj]
    rw [hprod]
  have havg_zs :
      (∑ r ∈ range T, evalBehavioral t (cfrStrategy t r) 0) / (T : ℝ) +
        (∑ r ∈ range T, evalBehavioral t (cfrStrategy t r) 1) / (T : ℝ) = 0 := by
    rw [← add_div, ← Finset.sum_add_distrib]
    have hsum0 : ∑ r ∈ range T, (evalBehavioral t (cfrStrategy t r) 0 +
        evalBehavioral t (cfrStrategy t r) 1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ evalBehavioral_zeroSum t hzs (cfrStrategy t r)
    rw [hsum0, zero_div]
  have hμBar_zs : evalMixed t μBar 0 + evalMixed t μBar 1 = 0 := evalMixed_zeroSum t hzs μBar
  have hsum_rates :
      (∑ u : I 0, (2 * M) * Real.sqrt (Fintype.card (A 0 u) : ℝ)) / Real.sqrt T +
        (∑ u : I 1, (2 * M) * Real.sqrt (Fintype.card (A 1 u) : ℝ)) / Real.sqrt T =
      (∑ k : Fin 2, ∑ u : I k, (2 * M) * Real.sqrt (Fintype.card (A k u) : ℝ)) /
        Real.sqrt T := by
    rw [Fin.sum_univ_two, add_div]
  by_cases hi : i = 0
  · subst hi
    have h0 := hreg_bound 0 q hq
    have h1 := hreg_bound 1 (bAvg 1) (fun u ↦
      cfrAverageBehavioral_mem_simplex hpr.2.choose (cfrStrategy t) hb_mem hT 1 u)
    rw [hbAvg_deviate_eq 1] at h1
    dsimp only [ν] at *
    linarith [add_le_add h0 h1]
  · have hi1 : i = 1 := by omega
    subst hi1
    have h1 := hreg_bound 1 q hq
    have h0 := hreg_bound 0 (bAvg 0) (fun u ↦
      cfrAverageBehavioral_mem_simplex hpr.2.choose (cfrStrategy t) hb_mem hT 0 u)
    rw [hbAvg_deviate_eq 0] at h0
    dsimp only [ν] at *
    linarith [add_le_add h0 h1]

end TwoPlayerZeroSum

end GameTree

end OptimizationDynamics.Game
