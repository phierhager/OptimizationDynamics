/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Game.NashExistence

/-!
# Extensive-form games, Kuhn's theorem, and backward induction

This module formalizes finite extensive-form games (`10.11`–`10.14`):

1. **Perfect-information trees & subgame perfection (`10.14`)**: `PIGameTree`, `PIStrategy`,
   `PIStrategy.IsSubgamePerfect`, `backwardInduction`, and `backwardInduction_isSubgamePerfect`
   (Zermelo–Kuhn backward induction).
2. **Imperfect-information extensive-form games (`10.11`, `10.12`)**: `GameTree`, `PureStrat`,
   `behavioralToMixed`, `evalPure`, `evalMixed`, `evalBehavioral`, and
   `evalMixed_behavioralToMixed_eq` (realization equivalence of behavioral strategies and product
   mixed strategies on absentmindedness-free trees).
3. **Kuhn's theorem (`10.13`)**: under `IsPerfectRecall`, `kuhnBehavioral` constructs a
   realization-equivalent behavioral strategy for every mixed strategy profile
   (`kuhn_behavioral_equivalence`), yielding behavioral Nash equilibrium existence
   (`exists_behavioralNashEquilibrium`).

See `OptimizationDynamics.Game.PerfectBayesian` for Perfect Bayesian equilibrium (`10.15`).
-/

@[expose] public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game

section PerfectInformationAndBackwardInduction

/-- A finite extensive-form game tree with perfect information (singleton information sets). -/
inductive PIGameTree (ι : Type*) where
  /-- Terminal leaf charging loss vector `loss : ι → ℝ`. -/
  | terminal (loss : ι → ℝ) : PIGameTree ι
  /-- Chance move choosing branch `c : Fin (n + 1)` with probability `prob c`. -/
  | chance (n : ℕ) (prob : Fin (n + 1) → ℝ) (next : Fin (n + 1) → PIGameTree ι) :
      PIGameTree ι
  /-- Player `i` chooses an action `a : Fin (n + 1)`. -/
  | decision (i : ι) (n : ℕ) (next : Fin (n + 1) → PIGameTree ι) : PIGameTree ι

/-- Recursive pure strategy profile on a perfect-information tree `t`, specifying an action at
every decision node (including off-path subgames). -/
inductive PIStrategy {ι : Type*} : PIGameTree ι → Type _ where
  | terminal {loss : ι → ℝ} : PIStrategy (.terminal loss)
  | chance {n : ℕ} {prob : Fin (n + 1) → ℝ} {next : Fin (n + 1) → PIGameTree ι}
      (cont : ∀ c, PIStrategy (next c)) : PIStrategy (.chance n prob next)
  | decision {i : ι} {n : ℕ} {next : Fin (n + 1) → PIGameTree ι}
      (choice : Fin (n + 1)) (cont : ∀ a, PIStrategy (next a)) :
      PIStrategy (.decision i n next)

namespace PIGameTree

variable {ι : Type*}

/-- Every chance node in `t` has nonnegative probabilities summing to `1`. -/
def ChanceValid : PIGameTree ι → Prop
  | .terminal _ => True
  | .chance _ prob next => (∀ c, 0 ≤ prob c) ∧ (∑ c, prob c = 1) ∧ ∀ c, ChanceValid (next c)
  | .decision _ _ next => ∀ a, ChanceValid (next a)

/-- Expected loss vector induced by pure strategy profile `s` starting from tree `t`. -/
def eval {t : PIGameTree ι} : PIStrategy t → ι → ℝ
  | @PIStrategy.terminal _ loss => loss
  | @PIStrategy.chance _ _ prob _ cont => fun k ↦ ∑ c, prob c * eval (cont c) k
  | .decision choice cont => eval (cont choice)

/-- Splice player `p`'s choices from `sNew` into baseline profile `sBase` at every node owned by
player `p`, leaving all other players' choices unchanged. -/
def splicePlayer [DecidableEq ι] (p : ι) :
    {t : PIGameTree ι} → PIStrategy t → PIStrategy t → PIStrategy t
  | .terminal _, _, _ => .terminal
  | .chance _ _ _, .chance contNew, .chance contBase =>
      .chance fun c ↦ splicePlayer p (contNew c) (contBase c)
  | .decision i _ _, .decision cNew contNew, .decision cBase contBase =>
      .decision (if i = p then cNew else cBase)
        fun a ↦ splicePlayer p (contNew a) (contBase a)

/-- A strategy profile `s` is a *Nash equilibrium* of the perfect-information tree `t` if no
player can strictly lower its expected loss by changing its choices at its own nodes. -/
def IsNashEquilibrium [DecidableEq ι] (t : PIGameTree ι) (s : PIStrategy t) : Prop :=
  ∀ (p : ι) (s' : PIStrategy t), eval s p ≤ eval (splicePlayer p s' s) p

/-- A strategy profile `s` is a *subgame-perfect equilibrium (SPE)* of `t` if its restriction to
every subgame is a Nash equilibrium of that subgame. -/
def IsSubgamePerfect [DecidableEq ι] : {t : PIGameTree ι} → PIStrategy t → Prop
  | .terminal _, .terminal => True
  | .chance n prob next, .chance cont =>
      (PIGameTree.chance n prob next).IsNashEquilibrium (.chance cont) ∧
        ∀ c, IsSubgamePerfect (cont c)
  | .decision i n next, .decision c cont =>
      (PIGameTree.decision i n next).IsNashEquilibrium (.decision c cont) ∧
        ∀ a, IsSubgamePerfect (cont a)

/-- **Backward induction algorithm (`10.14`).** Recursively computes optimal continuation choices
from the leaves upward, choosing a minimum-loss action at every decision node. -/
noncomputable def backwardInduction : (t : PIGameTree ι) → PIStrategy t
  | .terminal _ => .terminal
  | .chance _ _ next => .chance fun c ↦ backwardInduction (next c)
  | .decision i _ next =>
      let val : Fin _ → ℝ := fun a ↦ eval (backwardInduction (next a)) i
      let aStar := Classical.choose (Finset.exists_min_image Finset.univ val Finset.univ_nonempty)
      .decision aStar fun a ↦ backwardInduction (next a)

lemma backwardInduction_optimal [DecidableEq ι] :
    ∀ (t : PIGameTree ι) (_ht : t.ChanceValid) (p : ι) (s' : PIStrategy t),
      eval (backwardInduction t) p ≤ eval (splicePlayer p s' (backwardInduction t)) p
  | .terminal _, _, _, .terminal => le_rfl
  | .chance _ prob next, ht, p, .chance contNew => by
      dsimp only [backwardInduction, eval, splicePlayer]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (backwardInduction_optimal (next c) (ht.2.2 c) p (contNew c)) (ht.1 c)
  | .decision i _ next, ht, p, .decision cNew contNew => by
      let val : Fin _ → ℝ := fun a ↦ eval (backwardInduction (next a)) i
      let aStar := Classical.choose
        (Finset.exists_min_image Finset.univ val Finset.univ_nonempty)
      have haStar_min : ∀ a, val aStar ≤ val a :=
        fun a ↦ (Classical.choose_spec
          (Finset.exists_min_image Finset.univ val Finset.univ_nonempty)).2 a (Finset.mem_univ a)
      change eval (.decision aStar fun a ↦ backwardInduction (next a)) p ≤
        eval (splicePlayer p (.decision cNew contNew)
          (.decision aStar fun a ↦ backwardInduction (next a))) p
      by_cases hip : i = p
      · subst hip
        simp only [splicePlayer, ↓reduceIte, eval]
        exact (haStar_min cNew).trans
          (backwardInduction_optimal (next cNew) (ht cNew) i (contNew cNew))
      · simp only [splicePlayer, hip, ↓reduceIte, eval]
        exact backwardInduction_optimal (next aStar) (ht aStar) p (contNew aStar)

/-- **Zermelo–Kuhn backward induction theorem (`10.14`).** On every finite perfect-information
extensive-form game tree with valid chance probabilities, the backward-induction strategy profile
is a subgame-perfect equilibrium (and in particular a Nash equilibrium). -/
@[main_result, folklore]
theorem backwardInduction_isSubgamePerfect [DecidableEq ι] :
    ∀ (t : PIGameTree ι) (_ht : t.ChanceValid), IsSubgamePerfect (backwardInduction t)
  | .terminal _, _ => trivial
  | .chance _ _ next, ht =>
      ⟨fun p s' ↦ backwardInduction_optimal (.chance _ _ next) ht p s',
        fun c ↦ backwardInduction_isSubgamePerfect (next c) (ht.2.2 c)⟩
  | .decision i _ next, ht =>
      ⟨fun p s' ↦ backwardInduction_optimal (.decision i _ next) ht p s',
        fun a ↦ backwardInduction_isSubgamePerfect (next a) (ht a)⟩

end PIGameTree

end PerfectInformationAndBackwardInduction

section ExtensiveFormAndKuhn

/-- A finite extensive-form game tree with imperfect information (`10.11`). Each decision node
belongs to player `i : ι` and information set `u : I i`, with available actions `A i u`. -/
inductive GameTree (ι : Type*) (I : ι → Type*) (A : ∀ i, I i → Type*) where
  | terminal (loss : ι → ℝ) : GameTree ι I A
  | chance (n : ℕ) (prob : Fin (n + 1) → ℝ) (next : Fin (n + 1) → GameTree ι I A) :
      GameTree ι I A
  | decision (i : ι) (u : I i) (next : A i u → GameTree ι I A) : GameTree ι I A

namespace GameTree

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- Pure strategy of player `i`: chooses an action at every information set `u : I i`. -/
abbrev PureStrat (I : ι → Type*) (A : ∀ i, I i → Type*) (i : ι) : Type _ :=
  ∀ u : I i, A i u

/-- Every chance node has nonnegative probabilities summing to `1`. -/
def ChanceValid : GameTree ι I A → Prop
  | .terminal _ => True
  | .chance _ prob next => (∀ c, 0 ≤ prob c) ∧ (∑ c, prob c = 1) ∧ ∀ c, ChanceValid (next c)
  | .decision _ _ next => ∀ a, ChanceValid (next a)

/-- Expected loss vector induced by pure strategy profile `s`. -/
noncomputable def evalPure :
    GameTree ι I A → (∀ i, PureStrat I A i) → ι → ℝ
  | .terminal loss, _ => loss
  | .chance _ prob next, s => fun k ↦ ∑ c, prob c * evalPure (next c) s k
  | .decision i u next, s => evalPure (next (s i u)) s

/-- Expected loss of player `k` under a product mixed strategy profile `μ` over pure strategies. -/
noncomputable def evalMixed [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (μ : ∀ i, PureStrat I A i → ℝ) (k : ι) : ℝ :=
  ∑ s : ∀ i, PureStrat I A i, (∏ i : ι, μ i (s i)) * evalPure t s k

/-- Expected loss vector under a behavioral strategy profile `b`. -/
noncomputable def evalBehavioral [∀ i u, Fintype (A i u)] :
    GameTree ι I A → (∀ i (u : I i), A i u → ℝ) → ι → ℝ
  | .terminal loss, _ => loss
  | .chance _ prob next, b => fun k ↦ ∑ c, prob c * evalBehavioral (next c) b k
  | .decision i u next, b => fun k ↦ ∑ a : A i u, b i u a * evalBehavioral (next a) b k

/-- Convert a behavioral strategy profile `b` into the corresponding independent product mixed
strategy `μ i s_i = ∏ u, b i u (s_i u)`. -/
def behavioralToMixed [∀ i, Fintype (I i)] (b : ∀ i (u : I i), A i u → ℝ)
    (i : ι) (s : PureStrat I A i) : ℝ :=
  ∏ u : I i, b i u (s u)

lemma behavioralToMixed_mem_simplex [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    {b : ∀ i (u : I i), A i u → ℝ} (hb : ∀ i u, b i u ∈ simplex (A i u)) (i : ι) :
    behavioralToMixed b i ∈ simplex (PureStrat I A i) := by
  refine mem_simplex.mpr ⟨fun s ↦ Finset.prod_nonneg fun u _ ↦ (hb i u).1 (s u), ?_⟩
  simp only [behavioralToMixed]
  rw [← Fintype.prod_sum (fun u a ↦ b i u a)]
  exact Finset.prod_eq_one fun u _ ↦ (hb i u).2

/-- Terminal leaf data recording chance weight, each player's ordered `(infoSet, action)` history
along the root-to-leaf path, and terminal loss vector. -/
structure Leaf (ι : Type*) (I : ι → Type*) (A : ∀ i, I i → Type*) where
  /-- Product of chance probabilities along the path to this leaf. -/
  chanceWeight : ℝ
  /-- For each player `i`, the ordered sequence of `(u, a)` choices made by `i`. -/
  hist : ∀ i, List (Σ u : I i, A i u)
  /-- Terminal payoff loss vector. -/
  loss : ι → ℝ

/-- Collect all leaves of `t` with accumulated player histories `h`. -/
noncomputable def leavesAux [DecidableEq ι] [∀ i u, Fintype (A i u)] :
    GameTree ι I A → (∀ i, List (Σ u : I i, A i u)) → List (Leaf ι I A)
  | .terminal loss, h => [⟨1, h, loss⟩]
  | .chance n prob next, h =>
      (Finset.univ : Finset (Fin (n + 1))).toList.flatMap fun c ↦
        (leavesAux (next c) h).map fun ℓ ↦ ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩
  | .decision i u next, h =>
      (Finset.univ : Finset (A i u)).toList.flatMap fun a ↦
        leavesAux (next a) (Function.update h i (h i ++ [⟨u, a⟩]))

/-- All leaves of `t` starting with empty histories. -/
noncomputable def leaves [DecidableEq ι] [∀ i u, Fintype (A i u)] (t : GameTree ι I A) :
    List (Leaf ι I A) :=
  leavesAux t (fun _ ↦ [])

/-- A pure strategy `s : PureStrat I A i` is compatible with history `h` if `s u = a` for all
`(u, a)` in `h`. -/
def matchesHist {i : ι} (h : List (Σ u : I i, A i u)) (s : PureStrat I A i) : Prop :=
  ∀ p ∈ h, s p.1 = p.2

/-- Product of behavioral weights along a player's history list `h`. -/
def histBehavWeight {i : ι} (h : List (Σ u : I i, A i u))
    (b : ∀ i (u : I i), A i u → ℝ) : ℝ :=
  (h.map fun p ↦ b i p.1 p.2).prod

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma mem_hist_of_mem_leavesAux [DecidableEq ι] [∀ i u, Fintype (A i u)] :
    ∀ (t : GameTree ι I A) (h : ∀ i, List (Σ u : I i, A i u)) (ℓ : Leaf ι I A),
      ℓ ∈ leavesAux t h → ∀ j x, x ∈ h j → x ∈ ℓ.hist j
  | .terminal _, _, _, hℓ, j, x, hx => by
      simp only [leavesAux, List.mem_singleton] at hℓ
      subst hℓ
      exact hx
  | .chance _ prob next, h, ℓ, hℓ, j, x, hx => by
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, List.mem_map,
        true_and] at hℓ
      rcases hℓ with ⟨c, ℓ', hℓ', rfl⟩
      exact mem_hist_of_mem_leavesAux (next c) h ℓ' hℓ' j x hx
  | .decision i u next, h, ℓ, hℓ, j, x, hx => by
      simp only [leavesAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hℓ
      rcases hℓ with ⟨a, hℓ⟩
      have hsub := mem_hist_of_mem_leavesAux (next a) (Function.update h i (h i ++ [⟨u, a⟩]))
        ℓ hℓ j x
      apply hsub
      by_cases hj : j = i
      · subst hj; simp [hx]
      · simp [hj, hx]

/-- Indicator (`1` or `0`) of whether a pure strategy profile matches all player histories of
leaf `ℓ`. -/
noncomputable def allMatchesInd (ℓ : Leaf ι I A) (s : ∀ i, PureStrat I A i) : ℝ :=
  open scoped Classical in if ∀ i, matchesHist (ℓ.hist i) (s i) then 1 else 0

private lemma allMatchesInd_of_pos {ℓ : Leaf ι I A} {s : ∀ i, PureStrat I A i}
    (h : ∀ i, matchesHist (ℓ.hist i) (s i)) : allMatchesInd ℓ s = 1 := by
  classical
  simp [allMatchesInd, h]

private lemma allMatchesInd_of_neg {ℓ : Leaf ι I A} {s : ∀ i, PureStrat I A i}
    (h : ¬ ∀ i, matchesHist (ℓ.hist i) (s i)) : allMatchesInd ℓ s = 0 := by
  classical
  simp [allMatchesInd, h]

private lemma evalPure_leavesAux [DecidableEq ι] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (h : ∀ i, List (Σ u : I i, A i u))
    (s : ∀ i, PureStrat I A i) (k : ι)
    (hs_init : ∀ i, matchesHist (h i) (s i)) :
    evalPure t s k =
      ((leavesAux t h).map fun ℓ ↦ ℓ.chanceWeight * allMatchesInd ℓ s * ℓ.loss k).sum := by
  classical
  induction t generalizing h with
  | terminal loss =>
      simp only [leavesAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        one_mul, evalPure]
      have hpos : allMatchesInd ⟨1, h, loss⟩ s = 1 := allMatchesInd_of_pos hs_init
      rw [hpos, one_mul]
  | chance _ prob next ih =>
      simp only [leavesAux, evalPure, List.map_flatMap, list_sum_flatMap, List.map_map]
      rw [Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ih c h hs_init, ← list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun ℓ _ ↦ ?_
      have hmk : allMatchesInd ⟨prob c * ℓ.chanceWeight, ℓ.hist, ℓ.loss⟩ s =
          allMatchesInd ℓ s := rfl
      dsimp only [Function.comp_def]
      rw [hmk]
      ring
  | decision i u next ih =>
      simp only [leavesAux, evalPure, List.map_flatMap, list_sum_flatMap]
      rw [Finset.sum_map_toList]
      have hterm : ∀ a : A i u,
          ((leavesAux (next a) (Function.update h i (h i ++ [⟨u, a⟩]))).map fun ℓ ↦
            ℓ.chanceWeight * allMatchesInd ℓ s * ℓ.loss k).sum =
            if a = s i u then evalPure (next (s i u)) s k else 0 := by
        intro a
        by_cases ha : a = s i u
        · subst ha
          simp only [↓reduceIte]
          symm
          refine ih (s i u) (Function.update h i (h i ++ [⟨u, s i u⟩])) fun j ↦ ?_
          by_cases hj : j = i
          · subst hj
            intro p hp
            simp only [Function.update_self, List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hs_init j p hp
            · rfl
          · rw [Function.update_of_ne hj]
            exact hs_init j
        · simp only [ha, ↓reduceIte]
          refine List.sum_eq_zero fun r hr ↦ ?_
          rw [List.mem_map] at hr
          rcases hr with ⟨ℓ, hℓ, rfl⟩
          have hmem : (⟨u, a⟩ : Σ v : I i, A i v) ∈ ℓ.hist i := by
            refine mem_hist_of_mem_leavesAux (next a)
              (Function.update h i (h i ++ [⟨u, a⟩])) ℓ hℓ i ⟨u, a⟩ ?_
            simp
          have hnot : ¬ ∀ j, matchesHist (ℓ.hist j) (s j) := fun hm ↦
            ha (hm i ⟨u, a⟩ hmem).symm
          rw [allMatchesInd_of_neg hnot, mul_zero, zero_mul]
      simp_rw [hterm]
      simp

lemma evalPure_eq_leafSum [DecidableEq ι] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (s : ∀ i, PureStrat I A i) (k : ι) :
    evalPure t s k =
      ((leaves t).map fun ℓ ↦ ℓ.chanceWeight * allMatchesInd ℓ s * ℓ.loss k).sum :=
  evalPure_leavesAux t (fun _ ↦ []) s k (fun _ _ hp ↦ absurd hp List.not_mem_nil)

private lemma evalBehavioral_leavesAux [Fintype ι] [DecidableEq ι] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (h : ∀ i, List (Σ u : I i, A i u))
    (b : ∀ i (u : I i), A i u → ℝ) (k : ι) :
    ((leavesAux t h).map fun ℓ ↦
        ℓ.chanceWeight * (∏ j : ι, histBehavWeight (ℓ.hist j) b) * ℓ.loss k).sum =
      (∏ j : ι, histBehavWeight (h j) b) * evalBehavioral t b k := by
  induction t generalizing h with
  | terminal loss =>
      simp [leavesAux, evalBehavioral, mul_comm]
  | chance _ prob next ih =>
      simp only [leavesAux, evalBehavioral, List.map_flatMap, list_sum_flatMap, List.map_map,
        Finset.mul_sum]
      rw [Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hpull : ((leavesAux (next c) h).map fun ℓ ↦
          prob c * ℓ.chanceWeight * (∏ j : ι, histBehavWeight (ℓ.hist j) b) * ℓ.loss k).sum =
          prob c * ((leavesAux (next c) h).map fun ℓ ↦
            ℓ.chanceWeight * (∏ j : ι, histBehavWeight (ℓ.hist j) b) * ℓ.loss k).sum := by
        rw [← list_sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun ℓ _ ↦ ?_
        ring
      dsimp only [Function.comp_def]
      rw [hpull, ih c h]
      ring
  | decision i u next ih =>
      simp only [leavesAux, evalBehavioral, List.map_flatMap, list_sum_flatMap, Finset.mul_sum]
      rw [Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hih := ih a (Function.update h i (h i ++ [⟨u, a⟩]))
      rw [hih]
      have hprod : (∏ j : ι, histBehavWeight (Function.update h i (h i ++ [⟨u, a⟩]) j) b) =
          (∏ j : ι, histBehavWeight (h j) b) * b i u a := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ histBehavWeight (h j) b)
            (Finset.mem_univ i)]
        have hself : histBehavWeight (Function.update h i (h i ++ [⟨u, a⟩]) i) b =
            histBehavWeight (h i) b * b i u a := by
          simp [histBehavWeight]
        have heq_erase : (∏ j ∈ Finset.univ.erase i,
            histBehavWeight (Function.update h i (h i ++ [⟨u, a⟩]) j) b) =
            ∏ j ∈ Finset.univ.erase i, histBehavWeight (h j) b := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hself, heq_erase]
        ring
      rw [hprod]
      ring

lemma evalBehavioral_eq_leafSum [Fintype ι] [DecidableEq ι] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (b : ∀ i (u : I i), A i u → ℝ) (k : ι) :
    evalBehavioral t b k =
      ((leaves t).map fun ℓ ↦
        ℓ.chanceWeight * (∏ j : ι, histBehavWeight (ℓ.hist j) b) * ℓ.loss k).sum := by
  have h := evalBehavioral_leavesAux t (fun _ ↦ []) b k
  simpa [leaves, histBehavWeight] using h.symm

/-- Active mixed-strategy probability mass compatible with a player's choice history `h`. -/
noncomputable def activeSum [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)]
    (μ : ∀ i, PureStrat I A i → ℝ) (i : ι) (h : List (Σ u : I i, A i u)) : ℝ :=
  open scoped Classical in ∑ s : PureStrat I A i, if matchesHist h s then μ i s else 0

lemma evalMixed_eq_leafSum [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (μ : ∀ i, PureStrat I A i → ℝ) (k : ι) :
    evalMixed t μ k =
      ((leaves t).map fun ℓ ↦
        ℓ.chanceWeight * (∏ i : ι, activeSum μ i (ℓ.hist i)) * ℓ.loss k).sum := by
  classical
  simp only [evalMixed, evalPure_eq_leafSum]
  have hswap : ∀ (L : List (Leaf ι I A)),
      (∑ s : ∀ i, PureStrat I A i, (∏ i : ι, μ i (s i)) *
        (L.map fun ℓ ↦ ℓ.chanceWeight * allMatchesInd ℓ s * ℓ.loss k).sum) =
        (L.map fun ℓ ↦ ℓ.chanceWeight * (∏ i : ι, activeSum μ i (ℓ.hist i)) * ℓ.loss k).sum := by
    intro L
    induction L with
    | nil => simp
    | cons ℓ L ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
        congr 1
        have hterm : ∑ s : ∀ i, PureStrat I A i,
            (∏ i : ι, μ i (s i)) * (ℓ.chanceWeight * allMatchesInd ℓ s * ℓ.loss k) =
            ℓ.chanceWeight *
              (∑ s : ∀ i, PureStrat I A i, ∏ i : ι,
                if matchesHist (ℓ.hist i) (s i) then μ i (s i) else 0) * ℓ.loss k := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hm : ∀ i, matchesHist (ℓ.hist i) (s i)
          · have hprod : (∏ i : ι, if matchesHist (ℓ.hist i) (s i) then μ i (s i) else 0) =
                ∏ i : ι, μ i (s i) :=
              Finset.prod_congr rfl fun i _ ↦ by simp [hm i]
            rw [allMatchesInd_of_pos hm, hprod]
            ring
          · obtain ⟨i₀, hi₀⟩ := not_forall.mp hm
            have hprod0 : (∏ i : ι, if matchesHist (ℓ.hist i) (s i) then μ i (s i) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
            rw [allMatchesInd_of_neg hm, hprod0, mul_zero, zero_mul, mul_zero]
        rw [hterm]
        congr 2
        exact (Fintype.prod_sum fun i s ↦
          if matchesHist (ℓ.hist i) s then μ i s else 0).symm
  exact hswap (leaves t)

private lemma activeSum_behavioralToMixed [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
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
              have hL : weight (⟨u₀, a⟩ :: h') u₀ a = b i u₀ a :=
                ite_eq_left_of_eq_true _ _ (eq_true hfor)
              have hR : (if a = a then b i u₀ a else 0) = b i u₀ a :=
                ite_eq_left_of_eq_true _ _ (eq_true rfl)
              exact hL.trans hR.symm
            · have hneg : ¬ ∀ q ∈ ⟨u₀, a₀⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a := fun hfor ↦
                ha (hfor ⟨u₀, a₀⟩ List.mem_cons_self rfl).symm
              have hL : weight (⟨u₀, a₀⟩ :: h') u₀ a = 0 :=
                ite_eq_right_of_eq_false _ _ (eq_false hneg)
              have hR : (if a = a₀ then b i u₀ a₀ else 0) = 0 :=
                ite_eq_right_of_eq_false _ _ (eq_false ha)
              exact hL.trans hR.symm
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

/-- **Behavioral and product-mixed strategy equivalence (`10.12`).** Whenever no player visits any
information set twice along any single root-to-leaf path (no absentmindedness), the independent
product mixed strategy `behavioralToMixed b` yields the exact same expected loss vector as the
behavioral profile `b`. -/
@[main_result, folklore]
theorem evalMixed_behavioralToMixed_eq [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A)
    (hnorep : ∀ ℓ ∈ leaves t, ∀ i, ((ℓ.hist i).map Sigma.fst).Nodup)
    (b : ∀ i (u : I i), A i u → ℝ) (hb : ∀ i u, b i u ∈ simplex (A i u)) (k : ι) :
    evalMixed t (behavioralToMixed b) k = evalBehavioral t b k := by
  rw [evalMixed_eq_leafSum, evalBehavioral_eq_leafSum]
  congr 1
  refine List.map_congr_left fun ℓ hℓ ↦ ?_
  have hprod : (∏ i : ι, activeSum (behavioralToMixed b) i (ℓ.hist i)) =
      ∏ i : ι, histBehavWeight (ℓ.hist i) b := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact activeSum_behavioralToMixed b i (fun u ↦ (hb i u).2) (ℓ.hist i) (hnorep ℓ hℓ i)
  rw [hprod]

/-- **Perfect recall (`10.13`, Kuhn).** Each player `i` never visits the same information set
twice on a single path (`no_repeat`), and whenever player `i` makes a move at information set
`u`, the sequence of player `i`'s own prior moves is uniquely determined by `u`
(`consistent_history`). -/
def IsPerfectRecall [DecidableEq ι] [∀ i u, Fintype (A i u)] (t : GameTree ι I A) : Prop :=
  (∀ ℓ ∈ leaves t, ∀ i, ((ℓ.hist i).map Sigma.fst).Nodup) ∧
    ∃ prior : ∀ i, I i → List (Σ u : I i, A i u),
      ∀ ℓ ∈ leaves t, ∀ (i : ι) (u : I i) p₁ p₂ (a : A i u),
        ℓ.hist i = p₁ ++ ⟨u, a⟩ :: p₂ → p₁ = prior i u

/-- **Kuhn's behavioral strategy construction (`10.13`).** Given a player-history prefix map
`prior` and mixed strategy profile `μ`, defines the conditional behavioral probability
`P(active(u) ∧ s u = a) / P(active(u))` whenever `P(active(u)) ≠ 0`, and a point mass otherwise. -/
noncomputable def kuhnBehavioral [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (prior : ∀ i, I i → List (Σ u : I i, A i u))
    (μ : ∀ i, PureStrat I A i → ℝ) (i : ι) (u : I i) : A i u → ℝ :=
  open scoped Classical in
  let w := activeSum μ i (prior i u)
  if w = 0 then Pi.single (Classical.arbitrary (A i u)) 1
  else fun a ↦ activeSum μ i (prior i u ++ [⟨u, a⟩]) / w

lemma kuhnBehavioral_mem_simplex [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (prior : ∀ i, I i → List (Σ u : I i, A i u))
    {μ : ∀ i, PureStrat I A i → ℝ} (hμ : ∀ i, μ i ∈ simplex (PureStrat I A i))
    (i : ι) (u : I i) :
    kuhnBehavioral prior μ i u ∈ simplex (A i u) := by
  classical
  dsimp only [kuhnBehavioral]
  split_ifs with hw
  · exact single_mem_simplex _
  · have hpos : 0 ≤ activeSum μ i (prior i u) :=
      Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact (hμ i).1 s; exact le_rfl]
    refine mem_simplex.mpr ⟨fun a ↦ div_nonneg
      (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact (hμ i).1 s; exact le_rfl]) hpos, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq hw]
    simp only [activeSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hm : matchesHist (prior i u) s
    · have hpart : ∀ a : A i u,
          (if matchesHist (prior i u ++ [⟨u, a⟩]) s then μ i s else 0) =
            if a = s u then μ i s else 0 := by
        intro a
        by_cases ha : a = s u
        · subst ha
          have hm' : matchesHist (prior i u ++ [⟨u, s u⟩]) s := fun q hq ↦ by
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl <;> [exact hm q hq; rfl]
          simp [hm']
        · have hm' : ¬ matchesHist (prior i u ++ [⟨u, a⟩]) s := fun h ↦
            ha (h ⟨u, a⟩ (by simp)).symm
          simp [hm', ha]
      simp_rw [hpart]
      simp [hm]
    · have hzero : ∀ a : A i u,
          (if matchesHist (prior i u ++ [⟨u, a⟩]) s then μ i s else 0) = 0 := by
        intro a
        have hm' : ¬ matchesHist (prior i u ++ [⟨u, a⟩]) s := fun h ↦
          hm fun q hq ↦ h q (List.mem_append_left _ hq)
        simp [hm']
      simp [hzero, hm]

private lemma histBehavWeight_kuhnBehavioral [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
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

/-- **Kuhn's theorem (`10.13`).** In any finite extensive-form game with perfect recall
(`IsPerfectRecall t`), every mixed strategy profile `μ` admits a realization-equivalent behavioral
strategy profile `b` (`kuhnBehavioral prior μ`) giving the exact same expected loss vector. -/
@[main_result, folklore]
theorem kuhn_behavioral_equivalence [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (μ : ∀ i, PureStrat I A i → ℝ) (hμ : ∀ i, μ i ∈ simplex (PureStrat I A i)) :
    ∃ b : ∀ i (u : I i), A i u → ℝ,
      (∀ i u, b i u ∈ simplex (A i u)) ∧
      ∀ k : ι, evalBehavioral t b k = evalMixed t μ k := by
  classical
  obtain ⟨_, prior, hprior⟩ := hpr
  refine ⟨kuhnBehavioral prior μ, fun i u ↦ kuhnBehavioral_mem_simplex prior hμ i u, fun k ↦ ?_⟩
  rw [evalBehavioral_eq_leafSum, evalMixed_eq_leafSum]
  congr 1
  refine List.map_congr_left fun ℓ hℓ ↦ ?_
  have hprod : (∏ i : ι, histBehavWeight (ℓ.hist i) (kuhnBehavioral prior μ)) =
      ∏ i : ι, activeSum μ i (ℓ.hist i) :=
    Finset.prod_congr rfl fun i _ ↦ histBehavWeight_kuhnBehavioral t prior hprior μ hμ hℓ i
  rw [hprod]

/-- **Existence of behavioral Nash equilibrium in perfect-recall extensive-form games (`10.13`).**
Combines Nash's theorem on the mixed normal form with Kuhn's theorem to yield a behavioral
strategy profile `b` (`b i u ∈ simplex (A i u)`) against which no player can improve via any
behavioral strategy deviation. -/
@[main_result, folklore]
theorem exists_behavioralNashEquilibrium [Finite ι] [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall) :
    ∃ b : ∀ i (u : I i), A i u → ℝ,
      (∀ i u, b i u ∈ simplex (A i u)) ∧
      ∀ (i : ι) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
        evalBehavioral t b i ≤ evalBehavioral t (Function.update b i q) i := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  classical
  let ℓ : ι → (∀ j, PureStrat I A j) → ℝ := fun i s ↦ evalPure t s i
  obtain ⟨μ, hμ⟩ := exists_isNashEquilibrium_mixedExtension ℓ
  have hμ_simplex : ∀ i, μ i ∈ simplex (PureStrat I A i) :=
    fun i ↦ (mixedExtension ℓ).mem_profiles.mp hμ.1 i
  obtain ⟨hnorep, prior, hprior⟩ := hpr
  let b : ∀ i (u : I i), A i u → ℝ := kuhnBehavioral prior μ
  have hb_mem : ∀ i u, b i u ∈ simplex (A i u) :=
    fun i u ↦ kuhnBehavioral_mem_simplex prior hμ_simplex i u
  refine ⟨b, hb_mem, fun i q hq ↦ ?_⟩
  have hq_mixed : (fun s : PureStrat I A i ↦ ∏ u : I i, q u (s u)) ∈
      simplex (PureStrat I A i) := by
    refine mem_simplex.mpr ⟨fun s ↦ Finset.prod_nonneg fun u _ ↦ (hq u).1 (s u), ?_⟩
    rw [← Fintype.prod_sum (fun u a ↦ q u a)]
    exact Finset.prod_eq_one fun u _ ↦ (hq u).2
  have hdev := hμ.2 i _ hq_mixed
  have heqL : evalBehavioral t b i = evalMixed t μ i := by
    rw [evalBehavioral_eq_leafSum, evalMixed_eq_leafSum]
    congr 1
    refine List.map_congr_left fun leaf hleaf ↦ ?_
    have hprod : (∏ j : ι, histBehavWeight (leaf.hist j) b) =
        ∏ j : ι, activeSum μ j (leaf.hist j) :=
      Finset.prod_congr rfl fun j _ ↦
        histBehavWeight_kuhnBehavioral t prior hprior μ hμ_simplex hleaf j
    rw [hprod]
  have heqR : evalBehavioral t (Function.update b i q) i =
      evalMixed t (Game.deviate μ i (fun s ↦ ∏ u : I i, q u (s u))) i := by
    have hb'_mem : ∀ j u, Function.update b i q j u ∈ simplex (A j u) := by
      intro j u
      by_cases hj : j = i
      · subst hj; simpa using hq u
      · rw [Function.update_of_ne hj]; exact hb_mem j u
    rw [← evalMixed_behavioralToMixed_eq t hnorep (Function.update b i q) hb'_mem i,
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
        have h1 := activeSum_behavioralToMixed (Function.update b i q) j (fun u ↦ (hb'_mem j u).2)
          (leaf.hist j) (hnorep leaf hleaf j)
        have h2 : histBehavWeight (leaf.hist j) (Function.update b i q) =
            histBehavWeight (leaf.hist j) b := by
          simp only [histBehavWeight]
          congr 1
          refine List.map_congr_left fun p _ ↦ ?_
          rw [Function.update_of_ne hj]
        rw [hact, h1, h2]
        exact histBehavWeight_kuhnBehavioral t prior hprior μ hμ_simplex hleaf j
    rw [hprod]
  rw [heqL, heqR]
  exact hdev

end GameTree

end ExtensiveFormAndKuhn


end OptimizationDynamics.Game
