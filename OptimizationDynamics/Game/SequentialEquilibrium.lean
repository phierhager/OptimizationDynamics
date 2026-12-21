/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.PerfectBayesian
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.Game.TremblingHand

/-!
# Kreps–Wilson sequential equilibrium and signaling refinements

This module completes Section `10.15` (Perfect Bayesian and sequential equilibrium) on top of
`ExtensiveForm.lean`, `PerfectBayesian.lean`, and `TremblingHand.lean`:

1. **Sequential equilibrium (`[kreps1982]`)**: `IsConsistentAssessment` and
   `IsSequentialEquilibrium` formalize Kreps–Wilson belief consistency as the limit of Bayesian
   beliefs induced by completely mixed behavioral perturbations `bSeq n → b`. We prove
   `sequential_eq_is_pbe` and full existence `exists_isSequentialEquilibrium` on every finite
   perfect-recall extensive-form game with strictly positive chance probabilities.
2. **Signaling games & Cho–Kreps Intuitive Criterion (`[cho1987]`)**: `SignalingGame`,
   `IsSignalingPBE`, `IsSignalingSequential`, `EquilibriumDominated`, and
   `PassesIntuitiveCriterion`. We prove `signaling_pbe_is_sequential` (every signaling PBE is
   sequential via explicit off-path vanishing trembles) and
   `intuitive_criterion_of_surviving_type_best_response` (unique surviving type elimination).
-/

@[expose] public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game

section SequentialEquilibrium

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- **Kreps–Wilson belief consistency (`[kreps1982]`).** An assessment `(b, β)` on `GameTree t`
is consistent if there exists a sequence of completely mixed behavioral strategy profiles
`bSeq n → b` whose induced Bayesian beliefs converge to `β` at every active information set. -/
def GameTree.IsConsistentAssessment [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A)
    (b : ∀ i (u : I i), A i u → ℝ)
    (β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ) : Prop :=
  ∃ bSeq : ℕ → ∀ i (u : I i), A i u → ℝ,
    (∀ n i u, bSeq n i u ∈ simplex (A i u)) ∧
    (∀ n i u a, 0 < bSeq n i u a) ∧
    (∀ i u a, Tendsto (fun n ↦ bSeq n i u a) atTop (𝓝 (b i u a))) ∧
    (∀ i u, GameTree.nodesAt t i u ≠ [] → ∀ k : Fin (GameTree.nodesAt t i u).length,
      Tendsto (fun n ↦
        GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (bSeq n) /
          GameTree.infoSetReachProb t (bSeq n) i u) atTop (𝓝 (β i u k)))

/-- **Kreps–Wilson sequential equilibrium (`[kreps1982]`).** An assessment `(b, β)` that is both
a Perfect Bayesian equilibrium (sequentially rational + Bayes' rule on path) and consistent with
a vanishing sequence of completely mixed behavioral trembles. -/
def GameTree.IsSequentialEquilibrium [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A)
    (b : ∀ i (u : I i), A i u → ℝ)
    (β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ) : Prop :=
  GameTree.IsPerfectBayesianEquilibrium t b β ∧ GameTree.IsConsistentAssessment t b β

/-- Every Kreps–Wilson sequential equilibrium is a Perfect Bayesian Equilibrium (`[kreps1982]`). -/
@[main_result, cite kreps1982 "Section 4, sequential equilibrium implies PBE"
  (relation := exact)]
theorem sequential_eq_is_pbe [∀ i u, Fintype (A i u)]
    {t : GameTree ι I A} {b : ∀ i (u : I i), A i u → ℝ}
    {β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ}
    (h : GameTree.IsSequentialEquilibrium t b β) :
    GameTree.IsPerfectBayesianEquilibrium t b β :=
  h.1

private lemma list_sum_map_getElem_seq {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
      simp

private lemma list_sum_getElem_seq {l : List ℝ} :
    l.sum = ∑ k : Fin l.length, l[k] := by
  simp

private lemma nodesAtAux_nodeWeight_pos_seq [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A), t.ChancePos → ∀ (b : ∀ j (v : I j), A j v → ℝ),
      (∀ j v a, 0 < b j v a) → ∀ (i : ι) (u : I i)
      (cw : ℝ), 0 < cw → ∀ (ms : List (Σ (j : ι) (v : I j), A j v)),
      (∀ m ∈ ms, 0 < b m.1 m.2.1 m.2.2) →
      ∀ ν ∈ GameTree.nodesAtAux i u t cw ms, 0 < GameTree.nodeWeight ν b
  | .terminal _, _, _, _, _, _, _, _, _, _, ν, hν => by simp [GameTree.nodesAtAux] at hν
  | .chance _ prob next, hpos, b, hb_pos, i, u, cw, hcw, ms, hms, ν, hν => by
      simp only [GameTree.nodesAtAux, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and] at hν
      rcases hν with ⟨c, hν⟩
      exact nodesAtAux_nodeWeight_pos_seq (next c) (hpos.2.2 c) b hb_pos i u (cw * prob c)
        (mul_pos hcw (hpos.1 c)) ms hms ν hν
  | .decision j v next, hpos, b, hb_pos, i, u, cw, hcw, ms, hms, ν, hν => by
      have hrest : ∀ ν' ∈ (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
          GameTree.nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])),
          0 < GameTree.nodeWeight ν' b := by
        intro ν' hν'
        simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν'
        rcases hν' with ⟨a, hν'⟩
        refine nodesAtAux_nodeWeight_pos_seq (next a) (hpos a) b hb_pos i u cw hcw
          (ms ++ [⟨j, v, a⟩]) (fun m hm ↦ ?_) ν' hν'
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hms m hm
        · exact hb_pos j v a
      classical
      dsimp only [GameTree.nodesAtAux] at hν
      split_ifs at hν with h
      · rcases List.mem_cons.mp hν with rfl | hν'
        · refine mul_pos hcw (List.prod_pos fun x hx ↦ ?_)
          simp only [List.mem_map] at hx
          rcases hx with ⟨m, hm, rfl⟩
          exact hms m hm
        · exact hrest ν hν'
      · exact hrest ν hν

private lemma infoSetReachProb_pos_seq [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (b : ∀ j (v : I j), A j v → ℝ)
    (hb_pos : ∀ j v a, 0 < b j v a) {i : ι} {u : I i} (hne : GameTree.nodesAt t i u ≠ []) :
    0 < GameTree.infoSetReachProb t b i u := by
  have hmem : ∀ x ∈ (GameTree.nodesAt t i u).map (fun ν ↦ GameTree.nodeWeight ν b), 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨ν, hν, rfl⟩
    exact nodesAtAux_nodeWeight_pos_seq t hpos b hb_pos i u 1 zero_lt_one [] (by simp) ν hν
  have hne_map : (GameTree.nodesAt t i u).map (fun ν ↦ GameTree.nodeWeight ν b) ≠ [] := by
    simpa [List.map_eq_nil_iff] using hne
  rcases List.exists_cons_of_ne_nil hne_map with ⟨y, ys, heq⟩
  have hy_pos : 0 < y := hmem y (by simp [heq])
  have hys_nn : 0 ≤ ys.sum := List.sum_nonneg fun z hz ↦ (hmem z (by simp [heq, hz])).le
  change 0 < ((GameTree.nodesAt t i u).map fun ν ↦ GameTree.nodeWeight ν b).sum
  rw [heq, List.sum_cons]
  linarith

private abbrev SeqAgent (ι : Type*) (I : ι → Type*) := Σ i : ι, I i

private def seqFromAgent (b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ) (i : ι) (u : I i) :
    A i u → ℝ := b ⟨i, u⟩

private def seqToAgent (b : ∀ i (u : I i), A i u → ℝ) (iu : SeqAgent ι I) :
    A iu.1 iu.2 → ℝ := b iu.1 iu.2

private noncomputable def seqUpdateAgent (b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ)
    (iu : SeqAgent ι I) (q : A iu.1 iu.2 → ℝ) : ∀ jv : SeqAgent ι I, A jv.1 jv.2 → ℝ :=
  seqToAgent (GameTree.updateAt (seqFromAgent b) iu.1 iu.2 q)

private lemma seqUpdateAgent_self (b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ)
    (iu : SeqAgent ι I) (q : A iu.1 iu.2 → ℝ) :
    seqUpdateAgent b iu q iu = q := by
  classical
  funext a; simp [seqUpdateAgent, seqToAgent, GameTree.updateAt]

private lemma seqUpdateAgent_of_ne (b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ)
    {iu jv : SeqAgent ι I} (q : A iu.1 iu.2 → ℝ) (hne : jv ≠ iu) :
    seqUpdateAgent b iu q jv = b jv := by
  classical
  funext a; simp [seqUpdateAgent, seqToAgent, GameTree.updateAt, seqFromAgent, hne]

private lemma continuous_evalBehav_seq [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι),
      Continuous (fun b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ ↦
        GameTree.evalBehavioral t (seqFromAgent b) i)
  | .terminal _, _ => continuous_const
  | .chance _ _ next, i => by
      simp only [GameTree.evalBehavioral]
      exact continuous_finsetSum _ fun c _ ↦
        continuous_const.mul (continuous_evalBehav_seq (next c) i)
  | .decision j v next, i => by
      simp only [GameTree.evalBehavioral]
      refine continuous_finsetSum _ fun a _ ↦ ?_
      have hfst : Continuous (fun b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ ↦ b ⟨j, v⟩ a) :=
        (continuous_apply a).comp (continuous_apply (⟨j, v⟩ : SeqAgent ι I))
      exact hfst.mul (continuous_evalBehav_seq (next a) i)

private lemma continuous_nodeWeight_seq {i : ι} {u : I i} (ν : GameTree.DecisionNode ι I A i u) :
    Continuous (fun b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ ↦
      GameTree.nodeWeight ν (seqFromAgent b)) := by
  simp only [GameTree.nodeWeight]
  refine continuous_const.mul ?_
  induction ν.moves with
  | nil => simp only [List.map_nil, List.prod_nil]; exact continuous_const
  | cons m ms ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfst : Continuous (fun b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ ↦
          seqFromAgent b m.1 m.2.1 m.2.2) :=
        (continuous_apply m.2.2).comp (continuous_apply (⟨m.1, m.2.1⟩ : SeqAgent ι I))
      exact hfst.mul ih

private lemma continuous_seqUpdateAgent (iu : SeqAgent ι I) (q : A iu.1 iu.2 → ℝ) :
    Continuous (fun b : ∀ jv : SeqAgent ι I, A jv.1 jv.2 → ℝ ↦ seqUpdateAgent b iu q) := by
  classical
  rw [continuous_pi_iff]
  intro jv
  by_cases h : jv = iu
  · subst h; simp_rw [seqUpdateAgent_self]; exact continuous_const
  · simp_rw [seqUpdateAgent_of_ne _ q h]; exact continuous_apply jv

private noncomputable def seqAgentOperator [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A)
    (b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ) :
    StrongDual ℝ (∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ) :=
  open scoped Classical in
  ∑ iu : SeqAgent ι I, ∑ a : A iu.1 iu.2,
    (GameTree.evalBehavioral t (seqFromAgent (seqUpdateAgent b iu (Pi.single a 1))) iu.1) •
      ((ContinuousLinearMap.proj (R := ℝ) (ι := A iu.1 iu.2) (φ := fun _ ↦ ℝ) a).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := SeqAgent ι I) iu))

private lemma continuous_seqAgentOperator [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A) : Continuous (seqAgentOperator t) := by
  classical
  unfold seqAgentOperator
  refine continuous_finsetSum _ fun iu _ ↦ continuous_finsetSum _ fun a _ ↦ ?_
  exact ((continuous_evalBehav_seq t iu.1).comp
    (continuous_seqUpdateAgent iu (Pi.single a 1))).smul continuous_const

private lemma seqAgentOperator_apply_sub [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A) (hnr : t.NoRepeat)
    (b : ∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ) (hb : ∀ iu, ∑ a, b iu a = 1)
    (iu : SeqAgent ι I) (q : A iu.1 iu.2 → ℝ) (hq : ∑ a, q a = 1) :
    seqAgentOperator t b (seqUpdateAgent b iu q - b) =
      GameTree.evalBehavioral t (seqFromAgent (seqUpdateAgent b iu q)) iu.1 -
        GameTree.evalBehavioral t (seqFromAgent b) iu.1 := by
  classical
  have happly : seqAgentOperator t b (seqUpdateAgent b iu q - b) =
      ∑ a : A iu.1 iu.2, (q a - b iu a) *
        GameTree.evalBehavioral t (seqFromAgent (seqUpdateAgent b iu (Pi.single a 1))) iu.1 := by
    simp only [seqAgentOperator, _root_.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iu)]
    have hother : ∑ jv ∈ Finset.univ.erase iu, ∑ a : A jv.1 jv.2,
        GameTree.evalBehavioral t (seqFromAgent (seqUpdateAgent b jv (Pi.single a 1))) jv.1 *
          (seqUpdateAgent b iu q jv a - b jv a) = 0 :=
      Finset.sum_eq_zero fun jv hjv ↦ Finset.sum_eq_zero fun a _ ↦ by
        rw [seqUpdateAgent_of_ne b q (Finset.ne_of_mem_erase hjv), sub_self, mul_zero]
    rw [hother, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [seqUpdateAgent_self, mul_comm]
  have h1 : seqFromAgent b = GameTree.updateAt (seqFromAgent b) iu.1 iu.2 (b iu) := by
    funext j v a'
    by_cases h : (⟨j, v⟩ : SeqAgent ι I) = iu
    · rcases iu with ⟨i, u⟩
      have hji : j = i := congrArg Sigma.fst h
      subst hji; have hvu : v = u := by cases h; rfl
      subst hvu
      simp [GameTree.updateAt, seqFromAgent]
    · simp [GameTree.updateAt, seqFromAgent, h]
  have hdiff_single (a : A iu.1 iu.2) :
      GameTree.evalBehavioral t (seqFromAgent (seqUpdateAgent b iu (Pi.single a 1))) iu.1 -
        GameTree.evalBehavioral t (seqFromAgent b) iu.1 =
      ((GameTree.nodesAt t iu.1 iu.2).map fun ν ↦
        GameTree.nodeWeight ν (seqFromAgent b) * ∑ a' : A iu.1 iu.2,
          (((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') *
            GameTree.evalBehavioral (ν.cont a') (seqFromAgent b) iu.1)).sum := by
    change GameTree.evalBehavioral t (GameTree.updateAt (seqFromAgent b) iu.1 iu.2
        (Pi.single a 1)) iu.1 - _ = _
    conv_lhs => rhs; rw [h1]
    exact GameTree.evalBehavioral_updateAt_sub t hnr (seqFromAgent b) iu.1 iu.2
      (Pi.single a 1) (b iu) iu.1
  have hsub_zero : ∑ a : A iu.1 iu.2,
      (q a - b iu a) * GameTree.evalBehavioral t (seqFromAgent b) iu.1 = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hq, hb iu, sub_self, zero_mul]
  have hLHS : seqAgentOperator t b (seqUpdateAgent b iu q - b) =
      ∑ a : A iu.1 iu.2, (q a - b iu a) *
        (GameTree.evalBehavioral t (seqFromAgent (seqUpdateAgent b iu (Pi.single a 1))) iu.1 -
          GameTree.evalBehavioral t (seqFromAgent b) iu.1) := by
    rw [happly, ← sub_zero (∑ a, (q a - b iu a) * _), ← hsub_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hLHS]; simp_rw [hdiff_single]
  change _ = GameTree.evalBehavioral t (GameTree.updateAt (seqFromAgent b) iu.1 iu.2 q) iu.1 - _
  conv_rhs => rhs; rw [h1]
  rw [GameTree.evalBehavioral_updateAt_sub t hnr (seqFromAgent b) iu.1 iu.2 q (b iu) iu.1]
  simp_rw [list_sum_map_getElem_seq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_left_comm _ (GameTree.nodeWeight _ _), ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have hcoeff : ∑ a : A iu.1 iu.2,
      (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') =
      q a' - b iu a' := by
    have hsplit (a : A iu.1 iu.2) :
        (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') =
          (if a = a' then q a - b iu a else 0) - (q a - b iu a) * b iu a' := by
      by_cases ha : a = a' <;> simp [ha]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, Finset.sum_sub_distrib, hq, hb iu, sub_self, zero_mul, sub_zero]
  rw [show (∑ a : A iu.1 iu.2, (q a - b iu a) * (((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' -
      b iu a') * GameTree.evalBehavioral ((GameTree.nodesAt t iu.1 iu.2)[k].cont a')
        (seqFromAgent b) iu.1)) =
      (∑ a : A iu.1 iu.2,
        (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a')) *
        GameTree.evalBehavioral ((GameTree.nodesAt t iu.1 iu.2)[k].cont a')
          (seqFromAgent b) iu.1 by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring]
  rw [hcoeff]

/-- **Existence of Kreps–Wilson sequential equilibrium (`[kreps1982]`).** Every finite
perfect-recall extensive-form game with strictly positive chance probabilities admits a sequential
equilibrium `(b, β)` — simultaneously a PBE and the limit of Bayesian beliefs along a completely
mixed trembling sequence `bSeq n → b`. This differs from Proposition 1 in `[kreps1982]` by
extracting `(b, β)` via agent-normal-form VI perturbations on `perturbedSimplex` and product
compactness over arbitrary finite player, information-set, and action types. -/
@[main_result, cite kreps1982 "Proposition 1, existence of sequential equilibria"
  (relation := adapted)]
theorem exists_sequential_equilibrium [Finite ι] [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (hpr : t.IsPerfectRecall) :
    ∃ (b : ∀ i (u : I i), A i u → ℝ) (β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ),
      GameTree.IsSequentialEquilibrium t b β := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  classical
  have hnr : t.NoRepeat := GameTree.noRepeat_of_isPerfectRecall hpr
  let eps : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℕ)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦
    div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))
  have heps_le : ∀ n, eps n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (Nat.cast_nonneg _)
  let K : ℕ → Set (∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ) :=
    fun n ↦ Set.pi Set.univ fun iu ↦ perturbedSimplex (A iu.1 iu.2) (eps n)
  have hKn_sol : ∀ n, ∃ b ∈ K n, VI.IsVISolution (seqAgentOperator t) (K n) b := fun n ↦ by
    obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_continuousOn
      (s := K n)
      (convex_pi fun iu _ ↦ convex_perturbedSimplex (eps n))
      (isCompact_univ_pi fun iu ↦ isCompact_perturbedSimplex (eps n))
      ⟨fun iu ↦ simplexBarycenter (A iu.1 iu.2),
        fun iu _ ↦ simplexBarycenter_mem_perturbedSimplex (heps_le n)⟩
      (continuous_seqAgentOperator t).continuousOn
    exact ⟨x, hx.1, hx⟩
  choose bSeq hbSeq_mem hbSeq_vi using hKn_sol
  let ActiveAgent := {iu : SeqAgent ι I // GameTree.nodesAt t iu.1 iu.2 ≠ []}
  let βActiveSeq : ℕ → ∀ iu : ActiveAgent, Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length → ℝ :=
    fun n iu k ↦ GameTree.nodeWeight ((GameTree.nodesAt t iu.1.1 iu.1.2)[k])
        (seqFromAgent (bSeq n)) /
      GameTree.infoSetReachProb t (seqFromAgent (bSeq n)) iu.1.1 iu.1.2
  have hb_pos : ∀ n j v a, 0 < seqFromAgent (bSeq n) j v a := fun n j v a ↦
    lt_of_lt_of_le (div_pos (heps_pos n) (Nat.cast_pos.mpr Fintype.card_pos))
      ((hbSeq_mem n ⟨j, v⟩ (mem_univ _)).2 a)
  have hreach_pos : ∀ n (iu : ActiveAgent),
      0 < GameTree.infoSetReachProb t (seqFromAgent (bSeq n)) iu.1.1 iu.1.2 :=
    fun n iu ↦ infoSetReachProb_pos_seq t hpos (seqFromAgent (bSeq n)) (hb_pos n) iu.2
  have hβ_mem : ∀ n (iu : ActiveAgent),
      βActiveSeq n iu ∈ simplex (Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length) := fun n iu ↦ by
    refine mem_simplex.mpr ⟨fun k ↦ div_nonneg
      (nodesAtAux_nodeWeight_pos_seq t hpos (seqFromAgent (bSeq n)) (hb_pos n)
        iu.1.1 iu.1.2 1 zero_lt_one [] (by simp) _ (List.getElem_mem _)).le
      (hreach_pos n iu).le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq (hreach_pos n iu).ne',
      GameTree.infoSetReachProb, list_sum_getElem_seq]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun k ↦ by simp
  let prodSet : Set ((∀ iu : SeqAgent ι I, A iu.1 iu.2 → ℝ) ×
      (∀ iu : ActiveAgent, Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length → ℝ)) :=
    (Set.pi Set.univ fun iu : SeqAgent ι I ↦ simplex (A iu.1 iu.2)) ×ˢ
      (Set.pi Set.univ fun iu : ActiveAgent ↦
        simplex (Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length))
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
  let b : ∀ i (u : I i), A i u → ℝ := seqFromAgent bLim
  let β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ := fun i u k ↦
    if h : GameTree.nodesAt t i u ≠ [] then βLim ⟨⟨i, u⟩, h⟩ k else 0
  refine ⟨b, β, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i u; exact hLim_mem.1 ⟨i, u⟩ (mem_univ _)
  · intro i u hne; simpa [β, hne] using hLim_mem.2 ⟨⟨i, u⟩, hne⟩ (mem_univ _)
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
        field_simp [hcard]; ring
      · have hm : 0 ≤ (1 - eps n) * q a :=
          mul_nonneg (sub_nonneg.mpr (heps_le n)) ((mem_simplex.mp hq).1 a)
        linarith
    have hqSeq_lim : Tendsto (fun n ↦ qSeq (φ n)) atTop (𝓝 q) := by
      have heps_lim : Tendsto eps atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have heps_φ : Tendsto (fun n ↦ eps (φ n)) atTop (𝓝 0) :=
        heps_lim.comp hφ_strict.tendsto_atTop
      rw [tendsto_pi_nhds]; intro a
      simpa [qSeq] using (((tendsto_const_nhds (x := (1 : ℝ)).sub heps_φ).mul_const (q a)).add
        (heps_φ.div_const (Fintype.card (A i u) : ℝ)))
    have hstep_le (n : ℕ) :
        GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (seqFromAgent (bSeq (φ n)))
          (bSeq (φ n) ⟨i, u⟩) ≤
        GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (seqFromAgent (bSeq (φ n)))
          (qSeq (φ n)) := by
      have hvi := (hbSeq_vi (φ n)).2 (y := seqUpdateAgent (bSeq (φ n)) ⟨i, u⟩ (qSeq (φ n)))
        (fun jv _ ↦ by
          by_cases h : jv = ⟨i, u⟩
          · subst h; rw [seqUpdateAgent_self]; exact hqSeq_mem (φ n)
          · rw [seqUpdateAgent_of_ne _ _ h]; exact hbSeq_mem (φ n) jv (mem_univ _))
      have hop := seqAgentOperator_apply_sub t hnr (bSeq (φ n))
        (fun jv ↦ ((hbSeq_mem (φ n) jv (mem_univ _)).1).2) ⟨i, u⟩ (qSeq (φ n))
        ((hqSeq_mem (φ n)).1.2)
      have hsub := GameTree.evalBehavioral_updateAt_sub t hnr (seqFromAgent (bSeq (φ n))) i u
        (qSeq (φ n)) (bSeq (φ n) ⟨i, u⟩) i
      have h1 : seqFromAgent (bSeq (φ n)) =
          GameTree.updateAt (seqFromAgent (bSeq (φ n))) i u (bSeq (φ n) ⟨i, u⟩) := by
        funext j v a'
        by_cases h : (⟨j, v⟩ : SeqAgent ι I) = ⟨i, u⟩
        · have hji : j = i := congrArg Sigma.fst h
          subst hji; have hvu : v = u := by cases h; rfl
          subst hvu
          simp [GameTree.updateAt, seqFromAgent]
        · simp [GameTree.updateAt, seqFromAgent, h]
      change _ = GameTree.evalBehavioral t (GameTree.updateAt (seqFromAgent (bSeq (φ n))) i u
        (qSeq (φ n))) i - _ at hop
      conv_rhs at hop => rhs; rw [h1]
      rw [hsub] at hop
      have hsum_eq : ((GameTree.nodesAt t i u).map fun ν ↦
          GameTree.nodeWeight ν (seqFromAgent (bSeq (φ n))) * ∑ a : A i u,
            (qSeq (φ n) a - bSeq (φ n) ⟨i, u⟩ a) *
              GameTree.evalBehavioral (ν.cont a) (seqFromAgent (bSeq (φ n))) i).sum =
          GameTree.infoSetReachProb t (seqFromAgent (bSeq (φ n))) i u *
            (GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (seqFromAgent (bSeq (φ n)))
              (qSeq (φ n)) -
             GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (seqFromAgent (bSeq (φ n)))
              (bSeq (φ n) ⟨i, u⟩)) := by
        rw [list_sum_map_getElem_seq]
        simp only [GameTree.expectedContLossAt, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hβk : GameTree.infoSetReachProb t (seqFromAgent (bSeq (φ n))) i u *
            βActiveSeq (φ n) iu k =
            GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (seqFromAgent (bSeq (φ n))) :=
          mul_div_cancel₀ _ (hreach_pos (φ n) iu).ne'
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hstep : GameTree.infoSetReachProb t (seqFromAgent (bSeq (φ n))) i u *
            (βActiveSeq (φ n) iu k *
              (qSeq (φ n) a * GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a)
                (seqFromAgent (bSeq (φ n))) i)) =
            GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (seqFromAgent (bSeq (φ n))) *
              (qSeq (φ n) a * GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a)
                (seqFromAgent (bSeq (φ n))) i) := by rw [← mul_assoc, hβk]
        have hstep' : GameTree.infoSetReachProb t (seqFromAgent (bSeq (φ n))) i u *
            (βActiveSeq (φ n) iu k *
              (bSeq (φ n) ⟨i, u⟩ a * GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a)
                (seqFromAgent (bSeq (φ n))) i)) =
            GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (seqFromAgent (bSeq (φ n))) *
              (bSeq (φ n) ⟨i, u⟩ a * GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a)
                (seqFromAgent (bSeq (φ n))) i) := by rw [← mul_assoc, hβk]
        rw [mul_sub, hstep, hstep']; ring
      have hprod_nn : 0 ≤ GameTree.infoSetReachProb t (seqFromAgent (bSeq (φ n))) i u *
          (GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (seqFromAgent (bSeq (φ n)))
              (qSeq (φ n)) -
           GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (seqFromAgent (bSeq (φ n)))
              (bSeq (φ n) ⟨i, u⟩)) := by linarith [hvi, hop, hsum_eq]
      linarith [nonneg_of_mul_nonneg_right hprod_nn (hreach_pos (φ n) iu)]
    have hβ_lim_pt (k : Fin (GameTree.nodesAt t i u).length) :
        Tendsto (fun n ↦ βActiveSeq (φ n) iu k) atTop (𝓝 (βLim iu k)) := by
      have h := ((continuous_apply k).comp (continuous_apply iu)).continuousAt.tendsto.comp hβ_lim
      exact h
    have hb_lim_pt (j : ι) (v : I j) (a : A j v) :
        Tendsto (fun n ↦ seqFromAgent (bSeq (φ n)) j v a) atTop (𝓝 (b j v a)) := by
      have h := ((continuous_apply a).comp
        (continuous_apply (⟨j, v⟩ : SeqAgent ι I))).continuousAt.tendsto.comp hb_lim
      exact h
    have hlimL : Tendsto (fun n ↦ GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu)
        (seqFromAgent (bSeq (φ n))) (bSeq (φ n) ⟨i, u⟩)) atTop
        (𝓝 (GameTree.expectedContLossAt t i u (β i u) b (b i u))) := by
      have hβ_eq : β i u = βLim iu := funext fun k ↦ dite_eq_left hne
      rw [hβ_eq]
      simp only [GameTree.expectedContLossAt]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      refine (hβ_lim_pt k).mul (tendsto_finsetSum _ fun a _ ↦ ?_)
      have h3 := (continuous_evalBehav_seq ((GameTree.nodesAt t i u)[k].cont a)
        i).continuousAt.tendsto.comp hb_lim
      exact (hb_lim_pt i u a).mul h3
    have hlimR : Tendsto (fun n ↦ GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu)
        (seqFromAgent (bSeq (φ n))) (qSeq (φ n))) atTop
        (𝓝 (GameTree.expectedContLossAt t i u (β i u) b q)) := by
      have hβ_eq : β i u = βLim iu := funext fun k ↦ dite_eq_left hne
      rw [hβ_eq]
      simp only [GameTree.expectedContLossAt]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      refine (hβ_lim_pt k).mul (tendsto_finsetSum _ fun a _ ↦ ?_)
      have h2 := (continuous_apply a).continuousAt.tendsto.comp hqSeq_lim
      have h3 := (continuous_evalBehav_seq ((GameTree.nodesAt t i u)[k].cont a)
        i).continuousAt.tendsto.comp hb_lim
      exact h2.mul h3
    exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hstep_le)
  · intro i u hreach k
    have hne : GameTree.nodesAt t i u ≠ [] := by
      intro hemp; simp [GameTree.infoSetReachProb, hemp] at hreach
    let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
    have hβ_pt : Tendsto (fun n ↦ βActiveSeq (φ n) iu k) atTop (𝓝 (β i u k)) := by
      have hβ_eq : β i u k = βLim iu k := dite_eq_left hne
      rw [hβ_eq]
      have h := ((continuous_apply k).comp (continuous_apply iu)).continuousAt.tendsto.comp hβ_lim
      exact h
    have hnum : Tendsto (fun n ↦ GameTree.nodeWeight ((GameTree.nodesAt t i u)[k])
        (seqFromAgent (bSeq (φ n)))) atTop
        (𝓝 (GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) b)) :=
      (continuous_nodeWeight_seq _).continuousAt.tendsto.comp hb_lim
    have hden : Tendsto (fun n ↦ GameTree.infoSetReachProb t (seqFromAgent (bSeq (φ n))) i u)
        atTop (𝓝 (GameTree.infoSetReachProb t b i u)) := by
      simp only [GameTree.infoSetReachProb, list_sum_map_getElem_seq]
      exact tendsto_finsetSum _ fun j _ ↦
        (continuous_nodeWeight_seq _).continuousAt.tendsto.comp hb_lim
    exact tendsto_nhds_unique hβ_pt (hnum.div hden hreach.ne')
  · -- Direct Kreps–Wilson consistency witness: the exact trembling sequence `bSeq (φ n)`.
    refine ⟨fun n ↦ seqFromAgent (bSeq (φ n)),
      fun n i u ↦ (hbSeq_mem (φ n) ⟨i, u⟩ (mem_univ _)).1,
      fun n i u a ↦ hb_pos (φ n) i u a,
      fun i u a ↦ ?_,
      fun i u hne k ↦ ?_⟩
    · have h := ((continuous_apply a).comp
        (continuous_apply (⟨i, u⟩ : SeqAgent ι I))).continuousAt.tendsto.comp hb_lim
      exact h
    · let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
      have hβ_eq : β i u k = βLim iu k := dite_eq_left hne
      rw [hβ_eq]
      have h := ((continuous_apply k).comp (continuous_apply iu)).continuousAt.tendsto.comp hβ_lim
      exact h

end SequentialEquilibrium

section SignalingAndIntuitiveCriterion

/-- A finite two-player signaling game (`[cho1987]`): Nature draws type `θ : Θ` with prior `p θ`,
the Sender observes `θ` and sends message `m : M`, and the Receiver observes `m` and picks `r : R`.
Both players minimize expected loss (`uS` and `uR`). -/
structure SignalingGame (Θ M R : Type*) [Fintype Θ] [Fintype M] [Fintype R] where
  /-- Strictly positive prior distribution over sender types. -/
  prior : Θ → ℝ
  /-- Every type has strictly positive prior probability. -/
  prior_pos : ∀ θ, 0 < prior θ
  /-- Prior sums to `1`. -/
  prior_sum : ∑ θ : Θ, prior θ = 1
  /-- Sender loss `uS θ m r`. -/
  uS : Θ → M → R → ℝ
  /-- Receiver loss `uR θ m r`. -/
  uR : Θ → M → R → ℝ

variable {Θ M R : Type*} [Fintype Θ] [Fintype M] [Fintype R]

/-- Reach probability of message `m` under sender behavioral strategy `σ`. -/
def SignalingGame.msgReach (G : SignalingGame Θ M R) (σ : Θ → M → ℝ) (m : M) : ℝ :=
  ∑ θ : Θ, G.prior θ * σ θ m

/-- Expected receiver loss of mixed response `r` at message `m` under belief `μ_m`. -/
def SignalingGame.recvLoss (G : SignalingGame Θ M R) (m : M) (μ_m : Θ → ℝ) (r : R → ℝ) : ℝ :=
  ∑ θ : Θ, μ_m θ * ∑ a : R, r a * G.uR θ m a

/-- Expected sender loss of type `θ` sending message `m` against receiver strategy `ρ`. -/
def SignalingGame.sendLoss (G : SignalingGame Θ M R) (ρ : M → R → ℝ) (θ : Θ) (m : M) : ℝ :=
  ∑ a : R, ρ m a * G.uS θ m a

/-- Perfect Bayesian equilibrium of a finite signaling game. -/
def SignalingGame.IsPBE (G : SignalingGame Θ M R)
    (σ : Θ → M → ℝ) (ρ : M → R → ℝ) (μ : M → Θ → ℝ) : Prop :=
  (∀ θ, σ θ ∈ simplex M) ∧
  (∀ m, ρ m ∈ simplex R) ∧
  (∀ m, μ m ∈ simplex Θ) ∧
  (∀ θ m, ∑ m' : M, σ θ m' * G.sendLoss ρ θ m' ≤ G.sendLoss ρ θ m) ∧
  (∀ m, ∀ r ∈ simplex R, G.recvLoss m (μ m) (ρ m) ≤ G.recvLoss m (μ m) r) ∧
  (∀ m, 0 < G.msgReach σ m → ∀ θ, μ m θ = G.prior θ * σ θ m / G.msgReach σ m)

/-- Sequential equilibrium consistency for a signaling game: there exists a sequence of completely
mixed sender strategies `σSeq n → σ` whose Bayesian posteriors converge to `μ m` at every `m`. -/
def SignalingGame.IsSequential (G : SignalingGame Θ M R)
    (σ : Θ → M → ℝ) (ρ : M → R → ℝ) (μ : M → Θ → ℝ) : Prop :=
  G.IsPBE σ ρ μ ∧
    ∃ σSeq : ℕ → Θ → M → ℝ,
      (∀ n θ, σSeq n θ ∈ simplex M) ∧
      (∀ n θ m, 0 < σSeq n θ m) ∧
      (∀ θ m, Tendsto (fun n ↦ σSeq n θ m) atTop (𝓝 (σ θ m))) ∧
      (∀ m θ, Tendsto (fun n ↦ G.prior θ * σSeq n θ m / G.msgReach (σSeq n) m)
        atTop (𝓝 (μ m θ)))

/-- **Every signaling PBE is sequential (`[kreps1982]`, `[cho1987]`).** In any two-player finite
signaling game with strictly positive prior, every PBE `(σ, ρ, μ)` is consistent with explicit
completely mixed sender perturbations `σSeq n → σ` whose Bayesian posteriors converge to `μ m`
even at zero-probability off-path messages. This differs from Section 2 in `[cho1987]` by giving an
explicit closed-form vanishing-tremble construction. -/
@[main_result, cite cho1987 "Section II, sequential consistency of signaling PBE"
  (relation := adapted)]
theorem signaling_pbe_is_sequential [Nonempty M]
    {G : SignalingGame Θ M R} {σ : Θ → M → ℝ} {ρ : M → R → ℝ} {μ : M → Θ → ℝ}
    (hpbe : G.IsPBE σ ρ μ) :
    G.IsSequential σ ρ μ := by
  classical
  rcases hpbe with ⟨hσ, hρ, hμ, hSopt, hRopt, hBayes⟩
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Target weight `w θ m`: positive on every `(θ, m)`, proportional to `μ m θ / prior θ`
  -- at off-path messages so the Bayesian posterior converges exactly to `μ m θ`!
  let w : Θ → M → ℝ := fun θ m ↦
    if 0 < G.msgReach σ m then 1 else μ m θ / G.prior θ
  have hw_nn : ∀ θ m, 0 ≤ w θ m := fun θ m ↦ by
    dsimp [w]; split_ifs
    · exact zero_le_one
    · exact div_nonneg ((mem_simplex.mp (hμ m)).1 θ) (G.prior_pos θ).le
  let W : Θ → ℝ := fun θ ↦ ∑ m : M, w θ m
  have hW_nn : ∀ θ, 0 ≤ W θ := fun θ ↦ sum_nonneg fun m _ ↦ hw_nn θ m
  -- Add tiny `eps n ^ 2` floor to ensure strict positivity even when `μ m θ = 0`.
  let perturb : ℕ → Θ → M → ℝ := fun n θ m ↦ eps n * w θ m + eps n ^ 2
  let Z : ℕ → Θ → ℝ := fun n θ ↦ 1 + ∑ m : M, perturb n θ m
  let σSeq : ℕ → Θ → M → ℝ := fun n θ m ↦ (σ θ m + perturb n θ m) / Z n θ
  have hpert_pos : ∀ n θ m, 0 < perturb n θ m := fun n θ m ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (heps_pos n).le (hw_nn θ m)) (sq_pos_of_pos (heps_pos n))
  have hZ_pos : ∀ n θ, 0 < Z n θ := fun n θ ↦
    add_pos zero_lt_one (sum_pos (fun m _ ↦ hpert_pos n θ m) Finset.univ_nonempty)
  have hσSeq_pos : ∀ n θ m, 0 < σSeq n θ m := fun n θ m ↦
    div_pos (add_pos_of_nonneg_of_pos ((mem_simplex.mp (hσ θ)).1 m) (hpert_pos n θ m)) (hZ_pos n θ)
  have hσSeq_sim : ∀ n θ, σSeq n θ ∈ simplex M := fun n θ ↦ by
    refine mem_simplex.mpr ⟨fun m ↦ (hσSeq_pos n θ m).le, ?_⟩
    simp only [σSeq, ← Finset.sum_div, Finset.sum_add_distrib, (mem_simplex.mp (hσ θ)).2]
    exact div_self (hZ_pos n θ).ne'
  have hpert_lim : ∀ θ m, Tendsto (fun n ↦ perturb n θ m) atTop (𝓝 0) := fun θ m ↦ by
    simpa [perturb] using (heps_lim.mul_const (w θ m)).add (heps_lim.pow 2)
  have hZ_lim : ∀ θ, Tendsto (fun n ↦ Z n θ) atTop (𝓝 1) := fun θ ↦ by
    simpa [Z] using tendsto_const_nhds.add (tendsto_finsetSum univ fun m _ ↦ hpert_lim θ m)
  have hσSeq_lim : ∀ θ m, Tendsto (fun n ↦ σSeq n θ m) atTop (𝓝 (σ θ m)) := fun θ m ↦ by
    have hnum : Tendsto (fun n ↦ σ θ m + perturb n θ m) atTop (𝓝 (σ θ m)) := by
      simpa using tendsto_const_nhds.add (hpert_lim θ m)
    simpa [σSeq, div_eq_mul_inv] using hnum.mul ((hZ_lim θ).inv₀ one_ne_zero)
  refine ⟨⟨hσ, hρ, hμ, hSopt, hRopt, hBayes⟩, σSeq, hσSeq_sim, hσSeq_pos, hσSeq_lim,
    fun m θ ↦ ?_⟩
  by_cases hreach : 0 < G.msgReach σ m
  · have hnum := (hσSeq_lim θ m).const_mul (G.prior θ)
    have hden : Tendsto (fun n ↦ G.msgReach (σSeq n) m) atTop (𝓝 (G.msgReach σ m)) :=
      tendsto_finsetSum univ fun θ' _ ↦ (hσSeq_lim θ' m).const_mul (G.prior θ')
    rw [hBayes m hreach θ]
    exact hnum.div hden hreach.ne'
  · have hreach0 : G.msgReach σ m = 0 :=
      le_antisymm (le_of_not_gt hreach)
        (sum_nonneg fun θ' _ ↦ mul_nonneg (G.prior_pos θ').le ((mem_simplex.mp (hσ θ')).1 m))
    have hσ0 : ∀ θ', σ θ' m = 0 := fun θ' ↦ by
      have hterm := (sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (G.prior_pos a).le ((mem_simplex.mp (hσ a)).1 m)).mp hreach0 θ' (mem_univ θ')
      exact (mul_eq_zero.mp hterm).resolve_left (G.prior_pos θ').ne'
    -- Divide numerator and denominator by `eps n`!
    have hscale (n : ℕ) :
        G.prior θ * σSeq n θ m / G.msgReach (σSeq n) m =
          (G.prior θ * (w θ m + eps n) / Z n θ) /
            ∑ θ' : Θ, G.prior θ' * (w θ' m + eps n) / Z n θ' := by
      have hne : eps n ≠ 0 := (heps_pos n).ne'
      have hf : ∀ θ', G.prior θ' * σSeq n θ' m =
          eps n * (G.prior θ' * (w θ' m + eps n) / Z n θ') := fun θ' ↦ by
        simp only [σSeq, hσ0 θ', zero_add, perturb]; ring
      rw [hf θ, SignalingGame.msgReach]
      simp_rw [hf, ← Finset.mul_sum]
      exact mul_div_mul_left _ _ hne
    simp_rw [hscale]
    have hnum_lim : Tendsto (fun n ↦ G.prior θ * (w θ m + eps n) / Z n θ) atTop (𝓝 (μ m θ)) := by
      have h1 : G.prior θ * w θ m = μ m θ := by
        simp only [w, hreach, ↓reduceIte]
        exact mul_div_cancel₀ _ (G.prior_pos θ).ne'
      have htop : Tendsto (fun n ↦ G.prior θ * (w θ m + eps n)) atTop (𝓝 (μ m θ)) := by
        have h := ((tendsto_const_nhds (x := w θ m)).add heps_lim).const_mul (G.prior θ)
        simpa [h1] using h
      simpa [div_eq_mul_inv] using htop.mul ((hZ_lim θ).inv₀ one_ne_zero)
    have hden_lim : Tendsto (fun n ↦ ∑ θ' : Θ, G.prior θ' * (w θ' m + eps n) / Z n θ')
        atTop (𝓝 1) := by
      have hsum : ∑ θ' : Θ, μ m θ' = 1 := (mem_simplex.mp (hμ m)).2
      rw [← hsum]
      refine tendsto_finsetSum univ fun θ' _ ↦ ?_
      have h1 : G.prior θ' * w θ' m = μ m θ' := by
        simp only [w, hreach, ↓reduceIte]
        exact mul_div_cancel₀ _ (G.prior_pos θ').ne'
      have htop : Tendsto (fun n ↦ G.prior θ' * (w θ' m + eps n)) atTop (𝓝 (μ m θ')) := by
        have h := ((tendsto_const_nhds (x := w θ' m)).add heps_lim).const_mul (G.prior θ')
        simpa [h1] using h
      simpa [div_eq_mul_inv] using htop.mul ((hZ_lim θ').inv₀ one_ne_zero)
    simpa [div_eq_mul_inv] using hnum_lim.mul (hden_lim.inv₀ one_ne_zero)

/-- Set of receiver mixed best responses at message `m` to some belief supported on `S ⊆ Θ`. -/
def SignalingGame.bestResponsesOn (G : SignalingGame Θ M R) (S : Set Θ) (m : M) :
    Set (R → ℝ) :=
  {r ∈ simplex R | ∃ μ_m ∈ simplex Θ, (∀ θ ∉ S, μ_m θ = 0) ∧
    ∀ r' ∈ simplex R, G.recvLoss m μ_m r ≤ G.recvLoss m μ_m r'}

/-- Equilibrium loss of sender type `θ` under `(σ, ρ)`. -/
def SignalingGame.eqSenderLoss (G : SignalingGame Θ M R)
    (σ : Θ → M → ℝ) (ρ : M → R → ℝ) (θ : Θ) : ℝ :=
  ∑ m : M, σ θ m * G.sendLoss ρ θ m

/-- **Equilibrium dominance (`[cho1987]`).** Type `θ` is equilibrium-dominated at message `m` if
every receiver best response (for any belief on `Θ`) gives `θ` strictly higher loss than its
equilibrium loss. -/
def SignalingGame.EquilibriumDominated (G : SignalingGame Θ M R)
    (σ : Θ → M → ℝ) (ρ : M → R → ℝ) (θ : Θ) (m : M) : Prop :=
  ∀ r ∈ G.bestResponsesOn Set.univ m, G.eqSenderLoss σ ρ θ < ∑ a : R, r a * G.uS θ m a

/-- **Cho–Kreps Intuitive Criterion (`[cho1987]`).** A signaling PBE `(σ, ρ, μ)` passes the
Intuitive Criterion if for every off-path message `m` with nonempty surviving type set
`J(m) = {θ | ¬ EquilibriumDominated G σ ρ θ m}`, no surviving type `θ ∈ J(m)` would strictly lower
its loss relative to equilibrium against every receiver best response supported on `J(m)`. -/
def SignalingGame.PassesIntuitiveCriterion (G : SignalingGame Θ M R)
    (σ : Θ → M → ℝ) (ρ : M → R → ℝ) (μ : M → Θ → ℝ) : Prop :=
  G.IsPBE σ ρ μ ∧
  ∀ m : M, G.msgReach σ m = 0 →
    let J := {θ : Θ | ¬ G.EquilibriumDominated σ ρ θ m}
    J.Nonempty →
    ¬ ∃ θ ∈ J, ∀ r ∈ G.bestResponsesOn J m, ∑ a : R, r a * G.uS θ m a < G.eqSenderLoss σ ρ θ

/-- **Cho–Kreps unique surviving type elimination (`[cho1987]`).** In any signaling equilibrium
passing the Intuitive Criterion, if an off-path message `m` is equilibrium-dominated for every type
except a unique surviving type `θStar`, then there exists a receiver best response `r` to the
point-mass belief `δ_{θStar}` against which `θStar` does not strictly gain over equilibrium. This
differs from Section IV in `[cho1987]` by stating the sharp elimination inequality in loss form. -/
@[main_result, cite cho1987 "Section IV, Intuitive Criterion elimination of equilibria"
  (relation := adapted)]
theorem intuitive_criterion_of_surviving_type_best_response [DecidableEq Θ]
    {G : SignalingGame Θ M R} {σ : Θ → M → ℝ} {ρ : M → R → ℝ} {μ : M → Θ → ℝ}
    (hic : G.PassesIntuitiveCriterion σ ρ μ)
    {m : M} (hoff : G.msgReach σ m = 0)
    {θStar : Θ}
    (hdom_other : ∀ θ : Θ, θ ≠ θStar → G.EquilibriumDominated σ ρ θ m)
    (hsurv : ¬ G.EquilibriumDominated σ ρ θStar m) :
    ∃ r ∈ simplex R,
      (∀ r' ∈ simplex R,
        G.recvLoss m (Pi.single θStar 1) r ≤ G.recvLoss m (Pi.single θStar 1) r') ∧
      G.eqSenderLoss σ ρ θStar ≤ ∑ a : R, r a * G.uS θStar m a := by
  let J : Set Θ := {θ : Θ | ¬ G.EquilibriumDominated σ ρ θ m}
  have hJ_eq : J = {θStar} := by
    ext θ; constructor
    · intro hθ; by_contra hne; exact hθ (hdom_other θ hne)
    · intro hθ; rwa [Set.mem_singleton_iff.mp hθ]
  have hnot := hic.2 m hoff ⟨θStar, hsurv⟩
  change ¬ ∃ θ ∈ J, ∀ r ∈ G.bestResponsesOn J m,
    ∑ a : R, r a * G.uS θ m a < G.eqSenderLoss σ ρ θ at hnot
  rw [hJ_eq] at hnot
  push Not at hnot
  obtain ⟨r, ⟨hr_sim, μ_m, hμ_sim, hμ_supp, hμ_opt⟩, hloss⟩ := hnot θStar rfl
  have hμ_eq : μ_m = Pi.single θStar 1 := by
    funext θ
    by_cases hθ : θ = θStar
    · subst hθ
      have hsum := (mem_simplex.mp hμ_sim).2
      rw [← Finset.add_sum_erase _ _ (mem_univ θ)] at hsum
      have hzero : ∑ θ' ∈ univ.erase θ, μ_m θ' = 0 :=
        sum_eq_zero fun θ' hθ' ↦ hμ_supp θ' (by
          simp [Set.mem_singleton_iff, (Finset.ne_of_mem_erase hθ')])
      rw [hzero, add_zero] at hsum
      simpa using hsum
    · simp [hθ, hμ_supp θ (by simp [Set.mem_singleton_iff, hθ])]
  rw [hμ_eq] at hμ_opt
  exact ⟨r, hr_sim, hμ_opt, hloss⟩

end SignalingAndIntuitiveCriterion

end OptimizationDynamics.Game
