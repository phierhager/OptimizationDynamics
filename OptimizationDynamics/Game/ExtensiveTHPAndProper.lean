/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.SequentialEquilibrium
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.Existence
public import OptimizationDynamics.Game.TremblingHand
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional

/-!
# Extensive-form trembling-hand perfection and Myerson proper equilibria

This module completes Section `10.16` (trembling-hand perfection and proper equilibrium refinements)
by extending `TremblingHand.lean` to:

1. **Extensive-form (agent-normal-form) trembling-hand perfection (`[selten1975]`)**:
   `IsExtensiveFormTHP t b` requires `b` to be the limit of constrained agent-normal-form equilibria
   along vanishing full-support behavioral tremble lower bounds `d n → 0`. We prove existence on
   every finite perfect-recall tree (`exists_isExtensiveFormTHP`), that every extensive-form THP
   equilibrium is a behavioral Nash equilibrium against single-info-set deviations
   (`extensiveFormTHP_is_single_dev_nash`), and the celebrated inclusion into Kreps–Wilson
   sequential equilibrium (`extensiveFormTHP_induces_sequential`).
2. **Myerson proper equilibria (`[myerson1978]`)**: `IsEpsProper` and `IsProperEquilibrium`
   formalize Myerson's requirement that costlier pure errors receive at most `ε` times the
   probability of less costly errors. We prove **Myerson's existence theorem**
   (`exists_isProperEquilibrium`) via `kakutani_fixedPoint` and that every proper equilibrium is
   trembling-hand perfect (`isProperEquilibrium_isTremblingHandPerfect`).
-/

@[expose] public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game

section ExtensiveFormTHP

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- **Extensive-form (agent-normal-form) trembling-hand perfection (`[selten1975]`).** A behavioral
strategy profile `b` on `GameTree t` is extensive-form trembling-hand perfect if it is the limit of
behavioral profiles `bSeq n` that are agent-normal-form Nash equilibria under full-support
lower-bound trembles `d n i u a > 0` vanishing to `0`. -/
def GameTree.IsExtensiveFormTHP [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A) (b : ∀ i (u : I i), A i u → ℝ) : Prop :=
  ∃ (d : ℕ → ∀ i (u : I i), A i u → ℝ) (bSeq : ℕ → ∀ i (u : I i), A i u → ℝ),
    (∀ n i u a, 0 < d n i u a) ∧
    (∀ n i u, ∑ a : A i u, d n i u a ≤ 1) ∧
    (∀ i u a, Tendsto (fun n ↦ d n i u a) atTop (𝓝 0)) ∧
    (∀ n i u, bSeq n i u ∈ lowerBoundSimplex (A i u) (d n i u)) ∧
    (∀ n i u, ∀ q ∈ lowerBoundSimplex (A i u) (d n i u),
      GameTree.evalBehavioral t (bSeq n) i ≤
        GameTree.evalBehavioral t (GameTree.updateAt (bSeq n) i u q) i) ∧
    (∀ i u a, Tendsto (fun n ↦ bSeq n i u a) atTop (𝓝 (b i u a)))

private lemma list_sum_getElem_thp {l : List ℝ} : l.sum = ∑ k : Fin l.length, l[k] := by
  simp

private lemma nodesAtAux_nodeWeight_pos_thp [∀ j v, Fintype (A j v)] :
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
      exact nodesAtAux_nodeWeight_pos_thp (next c) (hpos.2.2 c) b hb_pos i u (cw * prob c)
        (mul_pos hcw (hpos.1 c)) ms hms ν hν
  | .decision j v next, hpos, b, hb_pos, i, u, cw, hcw, ms, hms, ν, hν => by
      have hrest : ∀ ν' ∈ (Finset.univ : Finset (A j v)).toList.flatMap (fun a ↦
          GameTree.nodesAtAux i u (next a) cw (ms ++ [⟨j, v, a⟩])),
          0 < GameTree.nodeWeight ν' b := by
        intro ν' hν'
        simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hν'
        rcases hν' with ⟨a, hν'⟩
        refine nodesAtAux_nodeWeight_pos_thp (next a) (hpos a) b hb_pos i u cw hcw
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

private lemma infoSetReachProb_pos_thp [∀ j v, Fintype (A j v)]
    (t : GameTree ι I A) (hpos : t.ChancePos) (b : ∀ j (v : I j), A j v → ℝ)
    (hb_pos : ∀ j v a, 0 < b j v a) {i : ι} {u : I i} (hne : GameTree.nodesAt t i u ≠ []) :
    0 < GameTree.infoSetReachProb t b i u := by
  have hmem : ∀ x ∈ (GameTree.nodesAt t i u).map (fun ν ↦ GameTree.nodeWeight ν b), 0 < x := by
    intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨ν, hν, rfl⟩
    exact nodesAtAux_nodeWeight_pos_thp t hpos b hb_pos i u 1 zero_lt_one [] (by simp) ν hν
  have hne_map : (GameTree.nodesAt t i u).map (fun ν ↦ GameTree.nodeWeight ν b) ≠ [] := by
    simpa [List.map_eq_nil_iff] using hne
  rcases List.exists_cons_of_ne_nil hne_map with ⟨y, ys, heq⟩
  have hy_pos : 0 < y := hmem y (by simp [heq])
  have hys_nn : 0 ≤ ys.sum := List.sum_nonneg fun z hz ↦ (hmem z (by simp [heq, hz])).le
  change 0 < ((GameTree.nodesAt t i u).map fun ν ↦ GameTree.nodeWeight ν b).sum
  rw [heq, List.sum_cons]; linarith

private abbrev THPAgent (ι : Type*) (I : ι → Type*) := Σ i : ι, I i

private def thpFromAgent (b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ) (i : ι) (u : I i) :
    A i u → ℝ := b ⟨i, u⟩

private def thpToAgent (b : ∀ i (u : I i), A i u → ℝ) (iu : THPAgent ι I) :
    A iu.1 iu.2 → ℝ := b iu.1 iu.2

private noncomputable def thpUpdateAgent (b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ)
    (iu : THPAgent ι I) (q : A iu.1 iu.2 → ℝ) : ∀ jv : THPAgent ι I, A jv.1 jv.2 → ℝ :=
  thpToAgent (GameTree.updateAt (thpFromAgent b) iu.1 iu.2 q)

private lemma thpUpdateAgent_self (b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ)
    (iu : THPAgent ι I) (q : A iu.1 iu.2 → ℝ) : thpUpdateAgent b iu q iu = q := by
  classical
  funext a; simp [thpUpdateAgent, thpToAgent, GameTree.updateAt]

private lemma thpUpdateAgent_of_ne (b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ)
    {iu jv : THPAgent ι I} (q : A iu.1 iu.2 → ℝ) (hne : jv ≠ iu) :
    thpUpdateAgent b iu q jv = b jv := by
  classical
  funext a; simp [thpUpdateAgent, thpToAgent, GameTree.updateAt, thpFromAgent, hne]

private lemma continuous_evalBehav_thp [∀ j v, Fintype (A j v)] :
    ∀ (t : GameTree ι I A) (i : ι),
      Continuous (fun b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ ↦
        GameTree.evalBehavioral t (thpFromAgent b) i)
  | .terminal _, _ => continuous_const
  | .chance _ _ next, i => by
      simp only [GameTree.evalBehavioral]
      exact continuous_finsetSum _ fun c _ ↦
        continuous_const.mul (continuous_evalBehav_thp (next c) i)
  | .decision j v next, i => by
      simp only [GameTree.evalBehavioral]
      refine continuous_finsetSum _ fun a _ ↦ ?_
      have hfst : Continuous (fun b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ ↦ b ⟨j, v⟩ a) :=
        (continuous_apply a).comp (continuous_apply (⟨j, v⟩ : THPAgent ι I))
      exact hfst.mul (continuous_evalBehav_thp (next a) i)

private lemma continuous_nodeWeight_thp {i : ι} {u : I i} (ν : GameTree.DecisionNode ι I A i u) :
    Continuous (fun b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ ↦
      GameTree.nodeWeight ν (thpFromAgent b)) := by
  simp only [GameTree.nodeWeight]
  refine continuous_const.mul ?_
  induction ν.moves with
  | nil => simp only [List.map_nil, List.prod_nil]; exact continuous_const
  | cons m ms ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfst : Continuous (fun b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ ↦
          thpFromAgent b m.1 m.2.1 m.2.2) :=
        (continuous_apply m.2.2).comp (continuous_apply (⟨m.1, m.2.1⟩ : THPAgent ι I))
      exact hfst.mul ih

private lemma continuous_thpUpdateAgent (iu : THPAgent ι I) (q : A iu.1 iu.2 → ℝ) :
    Continuous (fun b : ∀ jv : THPAgent ι I, A jv.1 jv.2 → ℝ ↦ thpUpdateAgent b iu q) := by
  classical
  rw [continuous_pi_iff]; intro jv
  by_cases h : jv = iu
  · subst h; simp_rw [thpUpdateAgent_self]; exact continuous_const
  · simp_rw [thpUpdateAgent_of_ne _ q h]; exact continuous_apply jv

private lemma list_sum_map_getElem_thp {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]; simp

private noncomputable def thpAgentOperator [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A)
    (b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ) :
    StrongDual ℝ (∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ) :=
  open scoped Classical in
  ∑ iu : THPAgent ι I, ∑ a : A iu.1 iu.2,
    (GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent b iu (Pi.single a 1))) iu.1) •
      ((ContinuousLinearMap.proj (R := ℝ) (ι := A iu.1 iu.2) (φ := fun _ ↦ ℝ) a).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := THPAgent ι I) iu))

private lemma continuous_thpAgentOperator [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A) : Continuous (thpAgentOperator t) := by
  classical
  unfold thpAgentOperator
  refine continuous_finsetSum _ fun iu _ ↦ continuous_finsetSum _ fun a _ ↦ ?_
  exact ((continuous_evalBehav_thp t iu.1).comp
    (continuous_thpUpdateAgent iu (Pi.single a 1))).smul continuous_const

private lemma thpAgentOperator_apply_sub [Fintype ι] [∀ j, Fintype (I j)]
    [∀ j v, Fintype (A j v)] (t : GameTree ι I A) (hnr : t.NoRepeat)
    (b : ∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ) (hb : ∀ iu, ∑ a, b iu a = 1)
    (iu : THPAgent ι I) (q : A iu.1 iu.2 → ℝ) (hq : ∑ a, q a = 1) :
    thpAgentOperator t b (thpUpdateAgent b iu q - b) =
      GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent b iu q)) iu.1 -
        GameTree.evalBehavioral t (thpFromAgent b) iu.1 := by
  classical
  have happly : thpAgentOperator t b (thpUpdateAgent b iu q - b) =
      ∑ a : A iu.1 iu.2, (q a - b iu a) *
        GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent b iu (Pi.single a 1))) iu.1 := by
    simp only [thpAgentOperator, _root_.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iu)]
    have hother : ∑ jv ∈ Finset.univ.erase iu, ∑ a : A jv.1 jv.2,
        GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent b jv (Pi.single a 1))) jv.1 *
          (thpUpdateAgent b iu q jv a - b jv a) = 0 :=
      Finset.sum_eq_zero fun jv hjv ↦ Finset.sum_eq_zero fun a _ ↦ by
        rw [thpUpdateAgent_of_ne b q (Finset.ne_of_mem_erase hjv), sub_self, mul_zero]
    rw [hother, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [thpUpdateAgent_self, mul_comm]
  have h1 : thpFromAgent b = GameTree.updateAt (thpFromAgent b) iu.1 iu.2 (b iu) := by
    funext j v a'
    by_cases h : (⟨j, v⟩ : THPAgent ι I) = iu
    · rcases iu with ⟨i, u⟩
      have hji : j = i := congrArg Sigma.fst h
      subst hji; have hvu : v = u := by cases h; rfl
      subst hvu
      simp [GameTree.updateAt, thpFromAgent]
    · simp [GameTree.updateAt, thpFromAgent, h]
  have hdiff_single (a : A iu.1 iu.2) :
      GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent b iu (Pi.single a 1))) iu.1 -
        GameTree.evalBehavioral t (thpFromAgent b) iu.1 =
      ((GameTree.nodesAt t iu.1 iu.2).map fun ν ↦
        GameTree.nodeWeight ν (thpFromAgent b) * ∑ a' : A iu.1 iu.2,
          (((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a') *
            GameTree.evalBehavioral (ν.cont a') (thpFromAgent b) iu.1)).sum := by
    change GameTree.evalBehavioral t (GameTree.updateAt (thpFromAgent b) iu.1 iu.2
        (Pi.single a 1)) iu.1 - _ = _
    conv_lhs => rhs; rw [h1]
    exact GameTree.evalBehavioral_updateAt_sub t hnr (thpFromAgent b) iu.1 iu.2
      (Pi.single a 1) (b iu) iu.1
  have hsub_zero : ∑ a : A iu.1 iu.2,
      (q a - b iu a) * GameTree.evalBehavioral t (thpFromAgent b) iu.1 = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hq, hb iu, sub_self, zero_mul]
  have hLHS : thpAgentOperator t b (thpUpdateAgent b iu q - b) =
      ∑ a : A iu.1 iu.2, (q a - b iu a) *
        (GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent b iu (Pi.single a 1))) iu.1 -
          GameTree.evalBehavioral t (thpFromAgent b) iu.1) := by
    rw [happly, ← sub_zero (∑ a, (q a - b iu a) * _), ← hsub_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hLHS]; simp_rw [hdiff_single]
  change _ = GameTree.evalBehavioral t (GameTree.updateAt (thpFromAgent b) iu.1 iu.2 q) iu.1 - _
  conv_rhs => rhs; rw [h1]
  rw [GameTree.evalBehavioral_updateAt_sub t hnr (thpFromAgent b) iu.1 iu.2 q (b iu) iu.1]
  simp_rw [list_sum_map_getElem_thp, Finset.mul_sum]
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
        (thpFromAgent b) iu.1)) =
      (∑ a : A iu.1 iu.2,
        (q a - b iu a) * ((Pi.single a (1 : ℝ) : A iu.1 iu.2 → ℝ) a' - b iu a')) *
        GameTree.evalBehavioral ((GameTree.nodesAt t iu.1 iu.2)[k].cont a')
          (thpFromAgent b) iu.1 by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring]
  rw [hcoeff]

/-- **Existence of extensive-form trembling-hand perfect equilibrium (`[selten1975]`).** Every
finite perfect-recall extensive-form game with nonempty action sets admits an extensive-form
trembling-hand perfect behavioral strategy profile. This differs from Theorem 7 in `[selten1975]`
by extracting agent-normal-form trembling-hand equilibria via VI existence on `perturbedSimplex`. -/
@[main_result, cite selten1975 "Theorem 7, existence of perfect equilibria in extensive games"
  (relation := adapted)]
theorem exists_extensive_form_thp [Finite ι] [DecidableEq ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall) :
    ∃ b : ∀ i (u : I i), A i u → ℝ, GameTree.IsExtensiveFormTHP t b := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  classical
  have hnr : t.NoRepeat := GameTree.noRepeat_of_isPerfectRecall hpr
  let eps : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℕ)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦
    div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))
  have heps_le : ∀ n, eps n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (Nat.cast_nonneg _)
  let d : ℕ → ∀ i (u : I i), A i u → ℝ := fun n i u _ ↦ eps n / Fintype.card (A i u)
  have hd_pos : ∀ n i u a, 0 < d n i u a := fun n i u _ ↦
    div_pos (heps_pos n) (Nat.cast_pos.mpr Fintype.card_pos)
  have hd_sum : ∀ n i u, ∑ a : A i u, d n i u a ≤ 1 := fun n i u ↦ by
    have hcard : (Fintype.card (A i u) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq : ∑ _a : A i u, d n i u _a = eps n := by
      simp only [d, sum_const, card_univ, nsmul_eq_mul]; field_simp [hcard]
    rw [heq]; exact heps_le n
  have hd_lim : ∀ i u a, Tendsto (fun n ↦ d n i u a) atTop (𝓝 0) := fun i u _ ↦ by
    have hlim : Tendsto eps atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [d] using hlim.div_const (Fintype.card (A i u) : ℝ)
  let K : ℕ → Set (∀ iu : THPAgent ι I, A iu.1 iu.2 → ℝ) :=
    fun n ↦ Set.pi Set.univ fun iu ↦ lowerBoundSimplex (A iu.1 iu.2) (d n iu.1 iu.2)
  have hKn_sol : ∀ n, ∃ b ∈ K n, VI.IsVISolution (thpAgentOperator t) (K n) b := fun n ↦ by
    obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_continuousOn
      (s := K n)
      (convex_pi fun iu _ ↦ convex_lowerBoundSimplex (d n iu.1 iu.2))
      (isCompact_univ_pi fun iu ↦ isCompact_lowerBoundSimplex (d n iu.1 iu.2))
      ⟨fun iu ↦ simplexBarycenter (A iu.1 iu.2),
        fun iu _ ↦ simplexBarycenter_mem_perturbedSimplex (heps_le n)⟩
      (continuous_thpAgentOperator t).continuousOn
    exact ⟨x, hx.1, hx⟩
  choose bSeq hbSeq_mem hbSeq_vi using hKn_sol
  have hcomp : IsCompact (Set.pi Set.univ fun iu : THPAgent ι I ↦ simplex (A iu.1 iu.2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_simplex
  obtain ⟨bLim, _, φ, hφ_strict, hφ_lim⟩ := hcomp.tendsto_subseq
    (fun n iu _ ↦ (hbSeq_mem n iu (mem_univ _)).1)
  refine ⟨thpFromAgent bLim, fun n ↦ d (φ n), fun n ↦ thpFromAgent (bSeq (φ n)),
    fun n ↦ hd_pos (φ n), fun n ↦ hd_sum (φ n),
    fun i u a ↦ (hd_lim i u a).comp hφ_strict.tendsto_atTop,
    fun n i u ↦ hbSeq_mem (φ n) ⟨i, u⟩ (mem_univ _),
    fun n i u q hq ↦ ?_,
    fun i u a ↦ by
      have h := ((continuous_apply a).comp
        (continuous_apply (⟨i, u⟩ : THPAgent ι I))).continuousAt.tendsto.comp hφ_lim
      exact h⟩
  have hvi := (hbSeq_vi (φ n)).2 (y := thpUpdateAgent (bSeq (φ n)) ⟨i, u⟩ q) (fun jv _ ↦ by
    by_cases h : jv = ⟨i, u⟩
    · subst h; rw [thpUpdateAgent_self]; exact hq
    · rw [thpUpdateAgent_of_ne _ _ h]; exact hbSeq_mem (φ n) jv (mem_univ _))
  have hop := thpAgentOperator_apply_sub t hnr (bSeq (φ n))
    (fun jv ↦ ((hbSeq_mem (φ n) jv (mem_univ _)).1).2) ⟨i, u⟩ q hq.1.2
  change GameTree.evalBehavioral t (thpFromAgent (bSeq (φ n))) i ≤
    GameTree.evalBehavioral t (thpFromAgent (thpUpdateAgent (bSeq (φ n)) ⟨i, u⟩ q)) i
  linarith [hvi, hop]

/-- **Extensive-form THP refines single-information-set behavioral Nash (`[selten1975]`).**
Every extensive-form trembling-hand perfect behavioral profile `b` satisfies
`evalBehavioral t b i ≤ evalBehavioral t (updateAt b i u q) i` for every player `i`, information
set `u`, and simplex deviation `q`. This differs from Section 6 in `[selten1975]` by stating
the optimality condition directly on `GameTree.evalBehavioral`. -/
@[main_result, cite selten1975 "Section 6, perfection implies Nash equilibrium"
  (relation := adapted)]
theorem extensiveFormTHP_is_single_dev_nash [Finite ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)]
    {t : GameTree ι I A} {b : ∀ i (u : I i), A i u → ℝ}
    (hthp : GameTree.IsExtensiveFormTHP t b) :
    (∀ i u, b i u ∈ simplex (A i u)) ∧
    ∀ (i : ι) (u : I i) (q : A i u → ℝ), q ∈ simplex (A i u) →
      GameTree.evalBehavioral t b i ≤
        GameTree.evalBehavioral t (GameTree.updateAt b i u q) i := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  classical
  rcases hthp with ⟨d, bSeq, hd_pos, hd_sum, hd_lim, hb_mem, hb_opt, hb_lim⟩
  have hb_tend : Tendsto (fun n ↦ thpToAgent (bSeq n)) atTop (𝓝 (thpToAgent b)) := by
    rw [tendsto_pi_nhds]; intro iu; rw [tendsto_pi_nhds]; intro a; exact hb_lim iu.1 iu.2 a
  have hb_simplex : ∀ i u, b i u ∈ simplex (A i u) := fun i u ↦
    isClosed_simplex.mem_of_tendsto
      ((continuous_apply (⟨i, u⟩ : THPAgent ι I)).continuousAt.tendsto.comp hb_tend)
      (Eventually.of_forall fun n ↦ (hb_mem n i u).1)
  refine ⟨hb_simplex, fun i u q hq ↦ ?_⟩
  let qSeq : ℕ → A i u → ℝ := fun n a ↦
    (1 - ∑ c : A i u, d n i u c) * q a + d n i u a
  have hqSeq_mem : ∀ n, qSeq n ∈ lowerBoundSimplex (A i u) (d n i u) := fun n ↦ by
    refine ⟨mem_simplex.mpr ⟨fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr (hd_sum n i u))
      ((mem_simplex.mp hq).1 a)) (hd_pos n i u a).le, ?_⟩, fun a ↦ ?_⟩
    · simp only [qSeq, Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplex.mp hq).2, mul_one]
      ring
    · have hm : 0 ≤ (1 - ∑ c : A i u, d n i u c) * q a :=
        mul_nonneg (sub_nonneg.mpr (hd_sum n i u)) ((mem_simplex.mp hq).1 a)
      linarith
  have hqSeq_lim : Tendsto qSeq atTop (𝓝 q) := by
    have hsum_lim : Tendsto (fun n ↦ ∑ c : A i u, d n i u c) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum univ fun c _ ↦ hd_lim i u c
    rw [tendsto_pi_nhds]; intro a
    simpa [qSeq] using ((tendsto_const_nhds (x := (1 : ℝ)).sub hsum_lim).mul_const (q a)).add
      (hd_lim i u a)
  have hdev_lim : Tendsto (fun n ↦ thpToAgent (GameTree.updateAt (bSeq n) i u (qSeq n)))
      atTop (𝓝 (thpToAgent (GameTree.updateAt b i u q))) := by
    rw [tendsto_pi_nhds]; intro jv
    by_cases h : jv = ⟨i, u⟩
    · subst h; rw [tendsto_pi_nhds]; intro a
      have ha : Tendsto (fun n ↦ qSeq n a) atTop (𝓝 (q a)) :=
        (continuous_apply a).continuousAt.tendsto.comp hqSeq_lim
      simpa [thpToAgent, GameTree.updateAt] using ha
    · rw [tendsto_pi_nhds]; intro a
      simpa [thpToAgent, GameTree.updateAt, h] using hb_lim jv.1 jv.2 a
  exact le_of_tendsto_of_tendsto
    ((continuous_evalBehav_thp t i).continuousAt.tendsto.comp hb_tend)
    ((continuous_evalBehav_thp t i).continuousAt.tendsto.comp hdev_lim)
    (Eventually.of_forall fun n ↦ hb_opt n i u (qSeq n) (hqSeq_mem n))

/-- **Extensive-form THP implies Kreps–Wilson sequential equilibrium (`[selten1975]`,
`[kreps1982]`).** Every extensive-form trembling-hand perfect behavioral profile `b` on a finite
no-repeat game tree with strictly positive chance probabilities admits a consistent belief system
`β` such that `(b, β)` is a Kreps–Wilson sequential equilibrium (and hence a PBE). This differs from
Proposition 6 in `[kreps1982]` by deriving sequential rationality directly from the
agent-normal-form lower-bound perturbation sequence. -/
@[main_result, cite kreps1982 "Proposition 6, trembling-hand perfection implies sequential"
  (relation := adapted)]
theorem extensiveFormTHP_induces_sequential [Finite ι] [∀ i, Finite (I i)]
    [∀ i u, Fintype (A i u)]
    {t : GameTree ι I A} (hpos : t.ChancePos) (hnr : t.NoRepeat)
    {b : ∀ i (u : I i), A i u → ℝ} (hthp : GameTree.IsExtensiveFormTHP t b) :
    ∃ β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ,
      GameTree.IsSequentialEquilibrium t b β := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
  classical
  rcases hthp with ⟨d, bSeq, hd_pos, hd_sum, hd_lim, hb_mem, hb_opt, hb_lim⟩
  let ActiveAgent := {iu : THPAgent ι I // GameTree.nodesAt t iu.1 iu.2 ≠ []}
  let βActiveSeq : ℕ → ∀ iu : ActiveAgent, Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length → ℝ :=
    fun n iu k ↦ GameTree.nodeWeight ((GameTree.nodesAt t iu.1.1 iu.1.2)[k]) (bSeq n) /
      GameTree.infoSetReachProb t (bSeq n) iu.1.1 iu.1.2
  have hb_pos : ∀ n j v a, 0 < bSeq n j v a := fun n j v a ↦
    lt_of_lt_of_le (hd_pos n j v a) ((hb_mem n j v).2 a)
  have hreach_pos : ∀ n (iu : ActiveAgent),
      0 < GameTree.infoSetReachProb t (bSeq n) iu.1.1 iu.1.2 :=
    fun n iu ↦ infoSetReachProb_pos_thp t hpos (bSeq n) (hb_pos n) iu.2
  have hβ_mem : ∀ n (iu : ActiveAgent),
      βActiveSeq n iu ∈ simplex (Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length) := fun n iu ↦ by
    refine mem_simplex.mpr ⟨fun k ↦ div_nonneg
      (nodesAtAux_nodeWeight_pos_thp t hpos (bSeq n) (hb_pos n)
        iu.1.1 iu.1.2 1 zero_lt_one [] (by simp) _ (List.getElem_mem _)).le
      (hreach_pos n iu).le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq (hreach_pos n iu).ne',
      GameTree.infoSetReachProb, list_sum_getElem_thp]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun k ↦ by simp
  have hcomp : IsCompact (Set.pi Set.univ fun iu : ActiveAgent ↦
      simplex (Fin (GameTree.nodesAt t iu.1.1 iu.1.2).length)) :=
    isCompact_univ_pi fun _ ↦ isCompact_simplex
  obtain ⟨βLim, hβLim_mem, φ, hφ_strict, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n iu _ ↦ hβ_mem n iu)
  have hb_tend : Tendsto (fun n ↦ thpToAgent (bSeq (φ n))) atTop (𝓝 (thpToAgent b)) := by
    rw [tendsto_pi_nhds]; intro iu; rw [tendsto_pi_nhds]; intro a
    exact (hb_lim iu.1 iu.2 a).comp hφ_strict.tendsto_atTop
  let β : ∀ i (u : I i), Fin (GameTree.nodesAt t i u).length → ℝ := fun i u k ↦
    if h : GameTree.nodesAt t i u ≠ [] then βLim ⟨⟨i, u⟩, h⟩ k else 0
  refine ⟨β, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i u
    exact isClosed_simplex.mem_of_tendsto
      ((continuous_apply (⟨i, u⟩ : THPAgent ι I)).continuousAt.tendsto.comp hb_tend)
      (Eventually.of_forall fun n ↦ (hb_mem (φ n) i u).1)
  · intro i u hne; simpa [β, hne] using hβLim_mem ⟨⟨i, u⟩, hne⟩ (mem_univ _)
  · intro i u hne q hq
    let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
    let qSeq : ℕ → A i u → ℝ := fun n a ↦
      (1 - ∑ c : A i u, d n i u c) * q a + d n i u a
    have hqSeq_mem : ∀ n, qSeq n ∈ lowerBoundSimplex (A i u) (d n i u) := fun n ↦ by
      refine ⟨mem_simplex.mpr ⟨fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr (hd_sum n i u))
        ((mem_simplex.mp hq).1 a)) (hd_pos n i u a).le, ?_⟩, fun a ↦ ?_⟩
      · simp only [qSeq, Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplex.mp hq).2, mul_one]
        ring
      · linarith [mul_nonneg (sub_nonneg.mpr (hd_sum n i u)) ((mem_simplex.mp hq).1 a)]
    have hqSeq_lim : Tendsto (fun n ↦ qSeq (φ n)) atTop (𝓝 q) := by
      have hsum_lim : Tendsto (fun n ↦ ∑ c : A i u, d (φ n) i u c) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum univ fun c _ ↦
          (hd_lim i u c).comp hφ_strict.tendsto_atTop
      rw [tendsto_pi_nhds]; intro a
      simpa [qSeq] using ((tendsto_const_nhds (x := (1 : ℝ)).sub hsum_lim).mul_const (q a)).add
        ((hd_lim i u a).comp hφ_strict.tendsto_atTop)
    have hstep_le (n : ℕ) :
        GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (bSeq (φ n))
          (bSeq (φ n) i u) ≤
        GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (bSeq (φ n))
          (qSeq (φ n)) := by
      have hopt := hb_opt (φ n) i u (qSeq (φ n)) (hqSeq_mem (φ n))
      have hsub := GameTree.evalBehavioral_updateAt_sub t hnr (bSeq (φ n)) i u
        (qSeq (φ n)) (bSeq (φ n) i u) i
      have h1 : bSeq (φ n) = GameTree.updateAt (bSeq (φ n)) i u (bSeq (φ n) i u) := by
        funext j v a'
        by_cases h : (⟨j, v⟩ : THPAgent ι I) = ⟨i, u⟩
        · have hji : j = i := congrArg Sigma.fst h
          subst hji; have hvu : v = u := by cases h; rfl
          subst hvu
          simp [GameTree.updateAt]
        · simp [GameTree.updateAt, h]
      have hdiff_nn : 0 ≤ GameTree.evalBehavioral t (GameTree.updateAt (bSeq (φ n)) i u
          (qSeq (φ n))) i -
          GameTree.evalBehavioral t (GameTree.updateAt (bSeq (φ n)) i u (bSeq (φ n) i u)) i := by
        rw [← h1]; linarith
      rw [hsub] at hdiff_nn
      have hsum_eq : ((GameTree.nodesAt t i u).map fun ν ↦
          GameTree.nodeWeight ν (bSeq (φ n)) * ∑ a : A i u,
            (qSeq (φ n) a - bSeq (φ n) i u a) *
              GameTree.evalBehavioral (ν.cont a) (bSeq (φ n)) i).sum =
          GameTree.infoSetReachProb t (bSeq (φ n)) i u *
            (GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (bSeq (φ n)) (qSeq (φ n)) -
             GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu) (bSeq (φ n))
              (bSeq (φ n) i u)) := by
        rw [list_sum_map_getElem_thp]
        simp only [GameTree.expectedContLossAt, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hβk : GameTree.infoSetReachProb t (bSeq (φ n)) i u * βActiveSeq (φ n) iu k =
            GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (bSeq (φ n)) :=
          mul_div_cancel₀ _ (hreach_pos (φ n) iu).ne'
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hs1 : GameTree.infoSetReachProb t (bSeq (φ n)) i u *
            (βActiveSeq (φ n) iu k * (qSeq (φ n) a *
              GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a) (bSeq (φ n)) i)) =
            GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (bSeq (φ n)) *
              (qSeq (φ n) a * GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a)
                (bSeq (φ n)) i) := by rw [← mul_assoc, hβk]
        have hs2 : GameTree.infoSetReachProb t (bSeq (φ n)) i u *
            (βActiveSeq (φ n) iu k * (bSeq (φ n) i u a *
              GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a) (bSeq (φ n)) i)) =
            GameTree.nodeWeight ((GameTree.nodesAt t i u)[k]) (bSeq (φ n)) *
              (bSeq (φ n) i u a * GameTree.evalBehavioral ((GameTree.nodesAt t i u)[k].cont a)
                (bSeq (φ n)) i) := by rw [← mul_assoc, hβk]
        rw [mul_sub, hs1, hs2]; ring
      rw [hsum_eq] at hdiff_nn
      linarith [nonneg_of_mul_nonneg_right hdiff_nn (hreach_pos (φ n) iu)]
    have hβ_lim_pt (k : Fin (GameTree.nodesAt t i u).length) :
        Tendsto (fun n ↦ βActiveSeq (φ n) iu k) atTop (𝓝 (βLim iu k)) := by
      have h := ((continuous_apply k).comp (continuous_apply iu)).continuousAt.tendsto.comp hφ_lim
      exact h
    have hlimL : Tendsto (fun n ↦ GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu)
        (bSeq (φ n)) (bSeq (φ n) i u)) atTop
        (𝓝 (GameTree.expectedContLossAt t i u (β i u) b (b i u))) := by
      have hβ_eq : β i u = βLim iu := funext fun k ↦ dite_eq_left hne
      rw [hβ_eq]
      simp only [GameTree.expectedContLossAt]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      refine (hβ_lim_pt k).mul (tendsto_finsetSum _ fun a _ ↦ ?_)
      exact ((hb_lim i u a).comp hφ_strict.tendsto_atTop).mul
        ((continuous_evalBehav_thp ((GameTree.nodesAt t i u)[k].cont a)
          i).continuousAt.tendsto.comp hb_tend)
    have hlimR : Tendsto (fun n ↦ GameTree.expectedContLossAt t i u (βActiveSeq (φ n) iu)
        (bSeq (φ n)) (qSeq (φ n))) atTop
        (𝓝 (GameTree.expectedContLossAt t i u (β i u) b q)) := by
      have hβ_eq : β i u = βLim iu := funext fun k ↦ dite_eq_left hne
      rw [hβ_eq]
      simp only [GameTree.expectedContLossAt]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      refine (hβ_lim_pt k).mul (tendsto_finsetSum _ fun a _ ↦ ?_)
      have ha : Tendsto (fun n ↦ qSeq (φ n) a) atTop (𝓝 (q a)) :=
        (continuous_apply a).continuousAt.tendsto.comp hqSeq_lim
      exact ha.mul
        ((continuous_evalBehav_thp ((GameTree.nodesAt t i u)[k].cont a)
          i).continuousAt.tendsto.comp hb_tend)
    exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hstep_le)
  · intro i u hreach k
    have hne : GameTree.nodesAt t i u ≠ [] := by
      intro hemp; simp [GameTree.infoSetReachProb, hemp] at hreach
    let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
    have hβ_pt : Tendsto (fun n ↦ βActiveSeq (φ n) iu k) atTop (𝓝 (β i u k)) := by
      have hβ_eq : β i u k = βLim iu k := dite_eq_left hne
      rw [hβ_eq]
      have h := ((continuous_apply k).comp (continuous_apply iu)).continuousAt.tendsto.comp hφ_lim
      exact h
    have hnum := (continuous_nodeWeight_thp ((GameTree.nodesAt t i u)[k])).continuousAt.tendsto.comp
      hb_tend
    have hden : Tendsto (fun n ↦ GameTree.infoSetReachProb t (bSeq (φ n)) i u) atTop
        (𝓝 (GameTree.infoSetReachProb t b i u)) := by
      simp only [GameTree.infoSetReachProb, list_sum_map_getElem_thp]
      exact tendsto_finsetSum _ fun j _ ↦
        (continuous_nodeWeight_thp _).continuousAt.tendsto.comp hb_tend
    exact tendsto_nhds_unique hβ_pt (hnum.div hden hreach.ne')
  · refine ⟨fun n ↦ bSeq (φ n),
      fun n i u ↦ (hb_mem (φ n) i u).1,
      fun n i u a ↦ hb_pos (φ n) i u a,
      fun i u a ↦ (hb_lim i u a).comp hφ_strict.tendsto_atTop,
      fun i u hne k ↦ ?_⟩
    let iu : ActiveAgent := ⟨⟨i, u⟩, hne⟩
    have hβ_eq : β i u k = βLim iu k := dite_eq_left hne
    rw [hβ_eq]
    have h := ((continuous_apply k).comp (continuous_apply iu)).continuousAt.tendsto.comp hφ_lim
    exact h

end ExtensiveFormTHP

section MyersonProper

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- **`ε`-proper equilibrium (`[myerson1978]`).** A completely mixed strategy profile `x` is
`ε`-proper if whenever pure action `b` yields strictly lower expected loss than pure action `a`
against `x`, player `i` assigns at most `ε` times as much weight to `a` as to `b`:
`x i a ≤ ε * x i b`. -/
def IsEpsProper (ℓ : ι → (∀ j, A j) → ℝ) (ε : ℝ) (x : ∀ i, A i → ℝ) : Prop :=
  (∀ i, x i ∈ simplex (A i)) ∧
  (∀ i a, 0 < x i a) ∧
  (∀ i a b, lossVector ℓ i x b < lossVector ℓ i x a → x i a ≤ ε * x i b)

/-- **Myerson proper equilibrium (`[myerson1978]`).** A mixed strategy profile `x` is proper if it
is the limit of `ε n`-proper profiles along a sequence `ε n → 0⁺`. -/
def IsProperEquilibrium (ℓ : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) : Prop :=
  ∃ (ε : ℕ → ℝ) (xSeq : ℕ → ∀ i, A i → ℝ),
    (∀ n, 0 < ε n) ∧
    Tendsto ε atTop (𝓝 0) ∧
    (∀ n, IsEpsProper ℓ (ε n) (xSeq n)) ∧
    Tendsto xSeq atTop (𝓝 x)

private lemma continuous_lossVector_proper (ℓ : ι → (∀ j, A j) → ℝ) (i : ι) (a : A i) :
    Continuous (fun x : ∀ j, A j → ℝ ↦ lossVector ℓ i x a) := by
  classical
  have hrew : ∀ x : ∀ j, A j → ℝ, lossVector ℓ i x a =
      ∑ p : ∀ j, A j, (∏ j : ι, deviate x i (Pi.single a 1) j (p j)) * ℓ i p := fun _ ↦ rfl
  simp_rw [hrew]
  refine continuous_finsetSum _ fun p _ ↦ ?_
  refine (continuous_finsetProd _ fun j _ ↦ ?_).mul continuous_const
  by_cases hj : j = i
  · subst hj; simp_rw [deviate_same]; exact continuous_const
  · simp_rw [deviate_of_ne _ hj]
    exact (continuous_apply (p j)).comp (continuous_apply j)

/-- **Myerson's existence theorem (`[myerson1978]`).** Every finite game with nonempty action sets
admits a proper equilibrium, constructed via `kakutani_fixedPoint` on the exact `ε`-proper
correspondence with lower bound `δ_i = ε ^ |A i| / |A i|`. This differs from Theorem 1 in
`[myerson1978]` by using loss-minimization sign conventions and `kakutani_fixedPoint` directly. -/
@[main_result, cite myerson1978 "Theorem 1, existence of proper equilibria"
  (relation := adapted)]
theorem exists_proper_equilibrium [∀ i, Nonempty (A i)] (ℓ : ι → (∀ j, A j) → ℝ) :
    ∃ x, IsProperEquilibrium ℓ x := by
  classical
  have hex_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      ∃ x, IsEpsProper ℓ ε x := by
    let δ : ∀ i, ℝ := fun i ↦ ε ^ Fintype.card (A i) / Fintype.card (A i)
    have hδ_pos : ∀ i, 0 < δ i := fun i ↦
      div_pos (pow_pos hε0 _) (Nat.cast_pos.mpr Fintype.card_pos)
    let K : Set (∀ i, A i → ℝ) :=
      Set.pi Set.univ fun i ↦ lowerBoundSimplex (A i) (fun _ ↦ δ i)
    let F : (∀ i, A i → ℝ) → Set (∀ i, A i → ℝ) := fun x ↦
      {y ∈ K | ∀ i a b, lossVector ℓ i x b < lossVector ℓ i x a → y i a ≤ ε * y i b}
    have hK_conv : Convex ℝ K := convex_pi fun i _ ↦ convex_lowerBoundSimplex _
    have hK_comp : IsCompact K := isCompact_univ_pi fun i ↦ isCompact_lowerBoundSimplex _
    have hK_ne : K.Nonempty := by
      have hsum : ∀ i, ∑ _a : A i, δ i ≤ 1 := fun i ↦ by
        have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have heq : ∑ _a : A i, δ i = ε ^ Fintype.card (A i) := by
          simp only [δ, sum_const, card_univ, nsmul_eq_mul]; field_simp [hcard]
        rw [heq]; exact pow_le_one₀ hε0.le hε1.le
      choose r hr using fun i ↦ nonempty_lowerBoundSimplex (fun _ ↦ (hδ_pos i).le) (hsum i)
      exact ⟨r, fun i _ ↦ hr i⟩
    have hF_graph : IsClosed {z : K × (∀ i, A i → ℝ) | z.2 ∈ F z.1} := by
      rw [← isOpen_compl_iff]
      have hcompl : ({z : K × (∀ i, A i → ℝ) | z.2 ∈ F z.1})ᶜ =
          {z : K × (∀ i, A i → ℝ) | z.2 ∉ K} ∪
          ⋃ (i : ι) (a : A i) (b : A i),
            {z : K × (∀ i, A i → ℝ) |
              lossVector ℓ i z.1 b < lossVector ℓ i z.1 a ∧ ε * z.2 i b < z.2 i a} := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, F]
        constructor
        · intro hn
          by_cases h2 : z.2 ∈ K
          · right
            have hnot : ¬ ∀ i a b, lossVector ℓ i z.1 b < lossVector ℓ i z.1 a →
                z.2 i a ≤ ε * z.2 i b := fun h ↦ hn ⟨h2, h⟩
            push Not at hnot; exact hnot
          · exact Or.inl h2
        · rintro (h2 | ⟨i, a, b, hlt, hgt⟩)
          · intro h; exact h2 h.1
          · intro h; linarith [h.2 i a b hlt]
      rw [hcompl]
      refine IsOpen.union (hK_comp.isClosed.isOpen_compl.preimage continuous_snd)
        (isOpen_iUnion fun i ↦ isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ ?_)
      have h1 : IsOpen {z : K × (∀ j, A j → ℝ) | lossVector ℓ i z.1 b < lossVector ℓ i z.1 a} :=
        isOpen_lt
          ((continuous_lossVector_proper ℓ i b).comp (continuous_subtype_val.comp continuous_fst))
          ((continuous_lossVector_proper ℓ i a).comp (continuous_subtype_val.comp continuous_fst))
      have h2 : IsOpen {z : K × (∀ j, A j → ℝ) | ε * z.2 i b < z.2 i a} :=
        isOpen_lt
          (continuous_const.mul
            ((continuous_apply b).comp ((continuous_apply i).comp continuous_snd)))
          ((continuous_apply a).comp ((continuous_apply i).comp continuous_snd))
      exact h1.inter h2
    have hF_conv : ∀ x ∈ K, Convex ℝ (F x) := fun x _ ↦
      hK_conv.inter fun y₁ hy₁ y₂ hy₂ s t hs ht _ i a b hlt ↦ by
        calc s * y₁ i a + t * y₂ i a
            ≤ s * (ε * y₁ i b) + t * (ε * y₂ i b) :=
              add_le_add (mul_le_mul_of_nonneg_left (hy₁ i a b hlt) hs)
                (mul_le_mul_of_nonneg_left (hy₂ i a b hlt) ht)
          _ = ε * (s * y₁ i b + t * y₂ i b) := by ring
    have hF_ne : ∀ x ∈ K, (F x).Nonempty := fun x _ ↦ by
      -- Myerson's weight construction: `k(i, a) = #{b | loss b < loss a}`, `w = ε ^ k`.
      let k : ∀ i, A i → ℕ := fun i a ↦
        (univ.filter fun b : A i ↦ lossVector ℓ i x b < lossVector ℓ i x a).card
      let w : ∀ i, A i → ℝ := fun i a ↦ ε ^ k i a
      let y : ∀ i, A i → ℝ := fun i a ↦ w i a / ∑ c : A i, w i c
      have hw_pos : ∀ i a, 0 < w i a := fun i a ↦ pow_pos hε0 _
      have hw_le1 : ∀ i a, w i a ≤ 1 := fun i a ↦ pow_le_one₀ hε0.le hε1.le
      have hsum_pos : ∀ i, 0 < ∑ c : A i, w i c :=
        fun i ↦ sum_pos (fun c _ ↦ hw_pos i c) Finset.univ_nonempty
      have hsum_le : ∀ i, ∑ c : A i, w i c ≤ Fintype.card (A i) := fun i ↦ by
        calc ∑ c : A i, w i c ≤ ∑ _c : A i, (1 : ℝ) := sum_le_sum fun c _ ↦ hw_le1 i c
          _ = Fintype.card (A i) := by simp
      refine ⟨y, fun i _ ↦ ⟨mem_simplex.mpr ⟨fun a ↦ div_nonneg (hw_pos i a).le (hsum_pos i).le,
        by rw [← Finset.sum_div, div_self (hsum_pos i).ne']⟩, fun a ↦ ?_⟩, fun i a b hlt ↦ ?_⟩
      · have hk_le : k i a ≤ Fintype.card (A i) :=
          le_trans (card_filter_le _ _) (by simp)
        have hpow_ge : ε ^ Fintype.card (A i) ≤ w i a :=
          pow_le_pow_of_le_one hε0.le hε1.le hk_le
        exact div_le_div₀ (pow_nonneg hε0.le _) hpow_ge (hsum_pos i) (hsum_le i)
      · have hsub : insert b (univ.filter fun c : A i ↦ lossVector ℓ i x c < lossVector ℓ i x b) ⊆
            univ.filter fun c : A i ↦ lossVector ℓ i x c < lossVector ℓ i x a := fun c hc ↦ by
          rcases mem_insert.mp hc with rfl | hc'
          · exact mem_filter.mpr ⟨mem_univ c, hlt⟩
          · exact mem_filter.mpr ⟨mem_univ c, lt_trans (mem_filter.mp hc').2 hlt⟩
        have hb_not : b ∉ univ.filter fun c : A i ↦ lossVector ℓ i x c < lossVector ℓ i x b := by
          simp
        have hk_lt : k i b + 1 ≤ k i a := by
          calc k i b + 1
              = (insert b (univ.filter fun c : A i ↦
                  lossVector ℓ i x c < lossVector ℓ i x b)).card :=
                  (card_insert_of_notMem hb_not).symm
            _ ≤ k i a := card_le_card hsub
        have hw_le : w i a ≤ ε * w i b := by
          calc w i a = ε ^ k i a := rfl
            _ ≤ ε ^ (k i b + 1) := pow_le_pow_of_le_one hε0.le hε1.le hk_lt
            _ = ε * w i b := by rw [pow_succ']
        dsimp [y]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hw_le (hsum_pos i).le
    obtain ⟨x, hxK, hxF⟩ := kakutani_fixedPoint hK_conv hK_comp hK_ne hF_graph
      (fun _ _ y hy ↦ hy.1) hF_conv hF_ne
    exact ⟨x, fun i ↦ (hxK i (mem_univ i)).1,
      fun i a ↦ lt_of_lt_of_le (hδ_pos i) ((hxK i (mem_univ i)).2 a), hxF.2⟩
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lt1 : ∀ n, eps n < 1 := fun n ↦ by
    dsimp [eps]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose xSeq hxSeq using fun n ↦ hex_eps (eps n) (heps_pos n) (heps_lt1 n)
  have hcomp : IsCompact (Set.pi Set.univ fun i : ι ↦ simplex (A i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_simplex
  obtain ⟨x, _, φ, hφ_strict, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n i _ ↦ (hxSeq n).1 i)
  exact ⟨x, fun n ↦ eps (φ n), fun n ↦ xSeq (φ n),
    fun n ↦ heps_pos (φ n), heps_lim.comp hφ_strict.tendsto_atTop,
    fun n ↦ hxSeq (φ n), hφ_lim⟩

/-- **Every proper equilibrium is trembling-hand perfect (`[myerson1978]`).** Given an `ε n`-proper
sequence `xSeq n → x`, setting `d n i a = xSeq n i a` on non-best-responses and
`min (xSeq n i a) (1 / (n + 2))` on best responses yields full-support lower bounds `d n → 0` for
which `xSeq n` is an exact Nash equilibrium of `perturbedGame ℓ (d n)`. -/
@[main_result, cite myerson1978 "Theorem 1, every proper equilibrium is perfect"
  (relation := exact)]
theorem proper_equilibrium_is_trembling_hand_perfect [∀ i, Nonempty (A i)]
    {ℓ : ι → (∀ j, A j) → ℝ} {x : ∀ i, A i → ℝ}
    (hprop : IsProperEquilibrium ℓ x) :
    IsTremblingHandPerfect ℓ x := by
  classical
  rcases hprop with ⟨ε, xSeq, hε_pos, hε_lim, hx_eps, hx_lim⟩
  let d : ℕ → ∀ i, A i → ℝ := fun n i a ↦
    if ∃ b : A i, lossVector ℓ i (xSeq n) b < lossVector ℓ i (xSeq n) a then
      xSeq n i a
    else min (xSeq n i a) (1 / ((n : ℝ) + 2))
  have hd_pos : ∀ n i a, 0 < d n i a := fun n i a ↦ by
    dsimp [d]; split_ifs
    · exact (hx_eps n).2.1 i a
    · exact lt_min ((hx_eps n).2.1 i a) (by positivity)
  have hd_le_x : ∀ n i a, d n i a ≤ xSeq n i a := fun n i a ↦ by
    dsimp [d]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hd_sum : ∀ n i, ∑ a : A i, d n i a ≤ 1 := fun n i ↦
    (sum_le_sum fun a _ ↦ hd_le_x n i a).trans_eq ((hx_eps n).1 i).2
  have hd_le_max : ∀ n i a, d n i a ≤ max (ε n) (1 / ((n : ℝ) + 2)) := fun n i a ↦ by
    dsimp [d]; split_ifs with h
    · obtain ⟨b, hlt⟩ := h
      have hx_le := (hx_eps n).2.2 i a b hlt
      have hb_le1 : xSeq n i b ≤ 1 :=
        (Finset.single_le_sum (fun c _ ↦ ((hx_eps n).1 i).1 c) (mem_univ b)).trans_eq
          ((hx_eps n).1 i).2
      have h1 : xSeq n i a ≤ ε n :=
        hx_le.trans ((mul_le_mul_of_nonneg_left hb_le1 (hε_pos n).le).trans_eq (mul_one _))
      exact h1.trans (le_max_left _ _)
    · exact (min_le_right _ _).trans (le_max_right _ _)
  have hd_lim : ∀ i a, Tendsto (fun n ↦ d n i a) atTop (𝓝 0) := fun i a ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmax : Tendsto (fun n : ℕ ↦ max (ε n) (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using hε_lim.max hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun n ↦ (hd_pos n i a).le) (fun n ↦ hd_le_max n i a)
  have hx_ne : ∀ n, (perturbedGame ℓ (d n)).IsNashEquilibrium (xSeq n) := fun n ↦ by
    refine ⟨fun i _ ↦ ⟨(hx_eps n).1 i, fun a ↦ hd_le_x n i a⟩, fun i y hy ↦ ?_⟩
    obtain ⟨bMin, _, hbMin⟩ :=
      Finset.exists_min_image univ (fun c : A i ↦ lossVector ℓ i (xSeq n) c)
      Finset.univ_nonempty
    let m : ℝ := lossVector ℓ i (xSeq n) bMin
    have hdiff : expectedLoss ℓ i (deviate (xSeq n) i y) - expectedLoss ℓ i (xSeq n) =
        ∑ a : A i, (y a - xSeq n i a) * (lossVector ℓ i (xSeq n) a - m) := by
      rw [expectedLoss_deviate_eq_sum_mul_lossVector, expectedLoss_eq_sum_mul_lossVector,
        ← sum_sub_distrib]
      have hsub_m : ∑ a : A i, (y a - xSeq n i a) * m = 0 := by
        rw [← sum_mul, sum_sub_distrib, hy.1.2, ((hx_eps n).1 i).2, sub_self, zero_mul]
      rw [← sub_zero (∑ a, (y a * _ - xSeq n i a * _)), ← hsub_m, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    have hnn : 0 ≤ ∑ a : A i, (y a - xSeq n i a) * (lossVector ℓ i (xSeq n) a - m) :=
      sum_nonneg fun a _ ↦ by
        by_cases hbad : ∃ b : A i, lossVector ℓ i (xSeq n) b < lossVector ℓ i (xSeq n) a
        · have hya : xSeq n i a ≤ y a := by
            have := hy.2 a; dsimp [d] at this; rwa [ite_eq_left hbad] at this
          exact mul_nonneg (sub_nonneg.mpr hya) (sub_nonneg.mpr (hbMin a (mem_univ a)))
        · push Not at hbad
          have heq : lossVector ℓ i (xSeq n) a = m :=
            le_antisymm (hbad bMin) (hbMin a (mem_univ a))
          rw [heq, sub_self, mul_zero]
    change expectedLoss ℓ i (xSeq n) ≤ expectedLoss ℓ i (deviate (xSeq n) i y)
    linarith
  exact ⟨d, xSeq, hd_pos, hd_sum, hd_lim, hx_ne, hx_lim⟩

end MyersonProper

end OptimizationDynamics.Game
