/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.PerfectBayesian
public import OptimizationDynamics.Game.Learning.RegretMatching
import OptimizationDynamics.Game.MixedExtension

/-!
# Counterfactual regret minimization (CFR) in extensive-form games (`11.09`)

This module defines counterfactual reach weights, counterfactual action values (losses),
CFR with regret matching (`cfrState`, `cfrStrategy`), and the Kuhn reach-weighted average
behavioral profile (`cfrAverageBehavioral`), together with their simplex-invariance and
boundedness properties on perfect-recall extensive-form game trees (`GameTree`).

See `OptimizationDynamics.Convergence.Game.CounterfactualRegret` for Zinkevich's
counterfactual regret decomposition and `O(1/√T)` convergence rates.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

namespace GameTree

section CounterfactualWeights

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- Factor contributed by move `m` to player `i`'s counterfactual reach probability (ignoring
player `i`'s own choices). -/
def cfMoveFactor [DecidableEq ι] (i : ι) (b : ∀ j (v : I j), A j v → ℝ) :
    (Σ (j : ι) (v : I j), A j v) → ℝ
  | ⟨j, v, a⟩ => if j = i then 1 else b j v a

/-- Factor contributed by move `m` to player `i`'s own reach probability under strategy `q`. -/
def selfMoveFactor [DecidableEq ι] (i : ι) (q : ∀ v : I i, A i v → ℝ)
    (m : Σ (j : ι) (v : I j), A j v) : ℝ :=
  if h : m.1 = i then
    let p : Σ v : I i, A i v := h ▸ (⟨m.2.1, m.2.2⟩ : Σ v : I m.1, A m.1 v)
    q p.1 p.2
  else 1

/-- Project a full move list onto player `i`'s own `(infoSet, action)` history. -/
def playerHist [DecidableEq ι] (i : ι) :
    List (Σ (j : ι) (v : I j), A j v) → List (Σ v : I i, A i v)
  | [] => []
  | m :: ms =>
      if h : m.1 = i then
        (h ▸ (⟨m.2.1, m.2.2⟩ : Σ v : I m.1, A m.1 v)) :: playerHist i ms
      else playerHist i ms

/-- Counterfactual (chance and opponents') reach weight of decision node `ν` for player `i`
under behavioral profile `b`. -/
def cfNodeWeight [DecidableEq ι] {i : ι} {u : I i} (ν : DecisionNode ι I A i u)
    (b : ∀ j (v : I j), A j v → ℝ) : ℝ :=
  ν.chanceWeight * (ν.moves.map (cfMoveFactor i b)).prod

/-- Own reach weight of decision node `ν` for player `i` under strategy `q`. -/
def selfNodeWeight [DecidableEq ι] {i : ι} {u : I i} (ν : DecisionNode ι I A i u)
    (q : ∀ v : I i, A i v → ℝ) : ℝ :=
  (ν.moves.map (selfMoveFactor i q)).prod

lemma cfMoveFactor_self [DecidableEq ι] (i : ι) (b : ∀ j (v : I j), A j v → ℝ)
    (v : I i) (a : A i v) :
    cfMoveFactor i b ⟨i, v, a⟩ = 1 := by
  simp [cfMoveFactor]

lemma cfMoveFactor_of_ne [DecidableEq ι] {i j : ι} (hji : j ≠ i)
    (b : ∀ k (v : I k), A k v → ℝ) (v : I j) (a : A j v) :
    cfMoveFactor i b ⟨j, v, a⟩ = b j v a := by
  simp [cfMoveFactor, hji]

lemma selfMoveFactor_self [DecidableEq ι] (i : ι) (q : ∀ v : I i, A i v → ℝ)
    (v : I i) (a : A i v) :
    selfMoveFactor i q ⟨i, v, a⟩ = q v a := by
  simp [selfMoveFactor]

lemma selfMoveFactor_of_ne [DecidableEq ι] {i j : ι} (hji : j ≠ i)
    (q : ∀ v : I i, A i v → ℝ) (v : I j) (a : A j v) :
    selfMoveFactor i q ⟨j, v, a⟩ = 1 := by
  simp [selfMoveFactor, hji]

lemma cfMoveFactor_mul_selfMoveFactor [DecidableEq ι] (i : ι)
    (b : ∀ j (v : I j), A j v → ℝ) (q : ∀ v : I i, A i v → ℝ)
    (m : Σ (j : ι) (v : I j), A j v) :
    cfMoveFactor i b m * selfMoveFactor i q m =
      Function.update b i q m.1 m.2.1 m.2.2 := by
  rcases m with ⟨j, v, a⟩
  by_cases hj : j = i
  · subst hj
    simp [cfMoveFactor, selfMoveFactor]
  · simp [cfMoveFactor, selfMoveFactor, hj]

lemma playerHist_append [DecidableEq ι] (i : ι)
    (ms₁ ms₂ : List (Σ (j : ι) (v : I j), A j v)) :
    playerHist i (ms₁ ++ ms₂) = playerHist i ms₁ ++ playerHist i ms₂ := by
  induction ms₁ with
  | nil => rfl
  | cons m ms₁ ih =>
      rcases m with ⟨j, v, a⟩
      by_cases hj : j = i
      · subst hj
        simp [playerHist, ih]
      · simp [playerHist, hj, ih]

lemma playerHist_singleton_self [DecidableEq ι] (i : ι) (v : I i) (a : A i v) :
    playerHist i ([⟨i, v, a⟩] : List (Σ (j : ι) (w : I j), A j w)) = [⟨v, a⟩] := by
  simp [playerHist]

lemma playerHist_singleton_of_ne [DecidableEq ι] {i j : ι} (hji : j ≠ i)
    (v : I j) (a : A j v) :
    playerHist i ([⟨j, v, a⟩] : List (Σ (k : ι) (w : I k), A k w)) = [] := by
  simp [playerHist, hji]

lemma selfNodeWeight_eq_prod_playerHist [DecidableEq ι] {i : ι} {u : I i}
    (ν : DecisionNode ι I A i u) (q : ∀ v : I i, A i v → ℝ) :
    selfNodeWeight ν q = ((playerHist i ν.moves).map fun p ↦ q p.1 p.2).prod := by
  dsimp only [selfNodeWeight]
  induction ν.moves with
  | nil => simp [playerHist]
  | cons m ms ih =>
      rcases m with ⟨j, v, a⟩
      by_cases hj : j = i
      · subst hj
        simp [playerHist, selfMoveFactor, ih]
      · simp [playerHist, selfMoveFactor, hj, ih]

lemma nodeWeight_update_eq_cfNodeWeight_mul_selfNodeWeight [DecidableEq ι]
    {i : ι} {u : I i} (ν : DecisionNode ι I A i u)
    (b : ∀ j (v : I j), A j v → ℝ) (q : ∀ v : I i, A i v → ℝ) :
    nodeWeight ν (Function.update b i q) = cfNodeWeight ν b * selfNodeWeight ν q := by
  dsimp only [nodeWeight, cfNodeWeight, selfNodeWeight]
  have hprod : (ν.moves.map fun m ↦ Function.update b i q m.1 m.2.1 m.2.2).prod =
      (ν.moves.map (cfMoveFactor i b)).prod * (ν.moves.map (selfMoveFactor i q)).prod := by
    induction ν.moves with
    | nil => simp
    | cons m ms ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        rw [← cfMoveFactor_mul_selfMoveFactor i b q m]
        ring
  rw [hprod]
  ring

end CounterfactualWeights

section CounterfactualLossAndCFR

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- Counterfactual expected loss of action `a` at player `i`'s information set `u` under
behavioral profile `b` (not multiplying by player `i`'s own reach probability). -/
noncomputable def cfActionLoss [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (i : ι) (b : ∀ j (v : I j), A j v → ℝ)
    (u : I i) (a : A i u) : ℝ :=
  ((nodesAt t i u).map fun ν ↦ cfNodeWeight ν b * evalBehavioral (ν.cont a) b i).sum

/-- Cumulative counterfactual regret accumulator updated simultaneously at every information set
`(i, u)` using `posPartSimplexNormalize`. -/
noncomputable def cfrState [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) : ℕ → ∀ j (v : I j), A j v → ℝ :=
  Nat.rec (fun _ _ _ ↦ 0) fun _ R j v a ↦
    let b : ∀ k (w : I k), A k w → ℝ := fun k w ↦ posPartSimplexNormalize (R k w)
    R j v a + ((∑ c, b j v c * cfActionLoss t j b v c) - cfActionLoss t j b v a)

/-- Behavioral strategy profile produced by CFR with regret matching at round `s`. -/
noncomputable def cfrStrategy [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) : A j v → ℝ :=
  posPartSimplexNormalize (cfrState t s j v)

lemma cfrStrategy_mem [DecidableEq ι] [∀ j v, Fintype (A j v)] [∀ j v, Nonempty (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) :
    cfrStrategy t s j v ∈ simplex (A j v) :=
  posPartSimplexNormalize_mem _

lemma cfrState_eq_regretMatchingState [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) :
    cfrState t s j v =
      regretMatchingState (fun r a ↦ cfActionLoss t j (cfrStrategy t r) v a) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      funext a
      change cfrState t s j v a +
          ((∑ c, cfrStrategy t s j v c * cfActionLoss t j (cfrStrategy t s) v c) -
            cfActionLoss t j (cfrStrategy t s) v a) =
        regretMatchingState (fun r a ↦ cfActionLoss t j (cfrStrategy t r) v a) s a +
          ((∑ c, regretMatchingStrategy
              (fun r a ↦ cfActionLoss t j (cfrStrategy t r) v a) s c *
                cfActionLoss t j (cfrStrategy t s) v c) -
            cfActionLoss t j (cfrStrategy t s) v a)
      have hstrat : cfrStrategy t s j v =
          regretMatchingStrategy (fun r a ↦ cfActionLoss t j (cfrStrategy t r) v a) s := by
        dsimp only [cfrStrategy, regretMatchingStrategy]
        rw [ih]
      rw [ih, hstrat]

lemma cfrStrategy_eq_regretMatchingStrategy [DecidableEq ι] [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (s : ℕ) (j : ι) (v : I j) :
    cfrStrategy t s j v =
      regretMatchingStrategy (fun r a ↦ cfActionLoss t j (cfrStrategy t r) v a) s := by
  dsimp only [cfrStrategy, regretMatchingStrategy]
  rw [cfrState_eq_regretMatchingState]

/-- Empirical average product-mixed strategy over rounds `0 .. T - 1` of a sequence of
behavioral profiles `b`. -/
noncomputable def empiricalMixed [∀ i, Fintype (I i)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (T : ℕ) (i : ι) (s : PureStrat I A i) : ℝ :=
  (∑ r ∈ range T, behavioralToMixed (b r) i s) / (T : ℝ)

lemma empiricalMixed_mem_simplex [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (hb : ∀ r i u, b r i u ∈ simplex (A i u))
    {T : ℕ} (hT : 0 < T) (i : ι) :
    empiricalMixed b T i ∈ simplex (PureStrat I A i) := by
  have hbm : ∀ r, behavioralToMixed (b r) i ∈ simplex (PureStrat I A i) :=
    fun r ↦ behavioralToMixed_mem_simplex (fun j u ↦ hb r j u) i
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine mem_simplex.mpr ⟨fun s ↦ div_nonneg (sum_nonneg fun r _ ↦
    nonneg_of_mem_simplex (hbm r) s) hTpos.le, ?_⟩
  simp only [empiricalMixed, ← sum_div]
  rw [sum_comm]
  have hsum : ∑ r ∈ range T, ∑ s : PureStrat I A i, behavioralToMixed (b r) i s = T := by
    calc ∑ r ∈ range T, ∑ s : PureStrat I A i, behavioralToMixed (b r) i s
        = ∑ _r ∈ range T, (1 : ℝ) := sum_congr rfl fun r _ ↦ sum_eq_one_of_mem_simplex (hbm r)
      _ = (T : ℝ) := by simp
  rw [hsum, div_self hTpos.ne']

/-- Reach-weighted average behavioral strategy (via Kuhn's construction on `empiricalMixed`) over
rounds `0 .. T - 1` of behavioral strategy iterates `b`. -/
noncomputable def cfrAverageBehavioral [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (prior : ∀ i, I i → List (Σ u : I i, A i u))
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (T : ℕ) :
    ∀ i (u : I i), A i u → ℝ :=
  kuhnBehavioral prior (empiricalMixed b T)

lemma cfrAverageBehavioral_mem_simplex [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (prior : ∀ i, I i → List (Σ u : I i, A i u))
    (b : ℕ → ∀ i (u : I i), A i u → ℝ) (hb : ∀ r i u, b r i u ∈ simplex (A i u))
    {T : ℕ} (hT : 0 < T) (i : ι) (u : I i) :
    cfrAverageBehavioral prior b T i u ∈ simplex (A i u) :=
  kuhnBehavioral_mem_simplex prior (fun j ↦ empiricalMixed_mem_simplex b hb hT j) i u

end CounterfactualLossAndCFR

end GameTree

end OptimizationDynamics.Game
