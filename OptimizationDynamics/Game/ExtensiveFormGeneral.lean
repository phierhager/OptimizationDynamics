/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import OptimizationDynamics.Game.ExtensiveForm
import OptimizationDynamics.Foundations.Probability.Kernel.Trajectory
import OptimizationDynamics.Meta.Provenance

/-!
# General extensive-form games, Kuhn's theorem, and Aumann–Kuhn (`10.11`–`10.13`)

This module extends `OptimizationDynamics.Game.ExtensiveForm` to full outcome-distribution
realization equivalence, imperfect-recall necessity, and countable-horizon continuous-action
extensive-form games:

1. **Exact leaf-distribution realization equivalence on `GameTree` (`[kuhn1953]`):**
   - `GameTree.leafProbBehavioral` and `GameTree.leafProbMixed`: exact probability mass assigned
     to each terminal leaf `ℓ : Leaf ι I A`.
   - `GameTree.behavioral_leaf_realization_equivalence`: under absentmindedness-freedom,
     `behavioralToMixed b` assigns the exact same probability to every leaf as `b`.
   - `GameTree.kuhn_leaf_realization_equivalence`: under `IsPerfectRecall`,
     `kuhnBehavioral prior μ` assigns the exact same probability to every leaf as `μ`, and
     therefore yields the same expected value for every payoff function `f : Leaf ι I A → ℝ`
     (`GameTree.kuhn_arbitrary_leaf_payoff_equivalence`).
2. **Imperfect-recall necessity (`[kuhn1953]`):**
   - `forgetfulGame`: a 1-player, 2-stage game tree with **no absentmindedness** (`no_repeat`
     holds) in which the player forgets its first move (`¬ IsPerfectRecall`).
   - `imperfect_recall_no_equivalent_behavioral`: explicit mixed strategy with no
     realization-equivalent behavioral strategy.
3. **Countable-horizon continuous-action extensive-form games and Aumann–Kuhn (`[aumann1964]`):**
   - `aumannBehavioralKernel`: constructs a sequence of Markov kernels via regular conditional
     distributions `condDistrib (fun x ↦ x (n + 1)) (frestrictLe n) μ.toMeasure` on arbitrary
     standard Borel spaces `X : ℕ → Type*` (covering continuous and uncountable actions).
   - `aumann_kuhn_countable_realization_equivalence`: the Ionescu–Tulcea trajectory measure
     `Kernel.trajMeasure μ₀ (aumannBehavioralKernel μ)` equals `μ` on the infinite-horizon
     product σ-algebra `∀ n : ℕ, X n` (and conversely every behavioral kernel induces a
     mixed strategy whose conditional kernel recovers `β n` almost everywhere,
     `behavioral_to_mixed_countable_realization`).
   - `CountableExtensiveGame`: multi-player countable-horizon extensive-form games with arbitrary
     standard Borel chance/state spaces `C n`, action spaces `A i n`, and chance Markov kernels,
     proving exact joint trajectory-law equivalence between independent player mixed strategies and
     perfect-recall behavioral kernels (`countable_extensive_kuhn_realization`).
-/

@[expose] public section

open MeasureTheory Preorder ProbabilityTheory

namespace OptimizationDynamics.Game

section FiniteLeafRealization

namespace GameTree

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*}

/-- Exact realization probability assigned to terminal leaf `ℓ` by a behavioral strategy `b`. -/
def leafProbBehavioral [Fintype ι] (b : ∀ i (u : I i), A i u → ℝ)
    (ℓ : Leaf ι I A) : ℝ :=
  ℓ.chanceWeight * ∏ i : ι, histBehavWeight (ℓ.hist i) b

/-- Exact realization probability at terminal leaf `ℓ` under a product mixed strategy `μ`. -/
noncomputable def leafProbMixed [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)] (μ : ∀ i, PureStrat I A i → ℝ) (ℓ : Leaf ι I A) : ℝ :=
  ℓ.chanceWeight * ∏ i : ι, activeSum μ i (ℓ.hist i)

private lemma activeSum_behavioral_to_mixed [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i u, Fintype (A i u)]
    (b : ∀ i (u : I i), A i u → ℝ) (i : ι) (hb : ∀ u, ∑ a : A i u, b i u a = 1)
    (h : List (Σ u : I i, A i u)) (hnodup : (h.map Sigma.fst).Nodup) :
    activeSum (behavioralToMixed b) i h = histBehavWeight h b := by
  classical
  let weight : List (Σ u : I i, A i u) → (u : I i) → A i u → ℝ :=
    fun h' u a ↦ if ∀ p ∈ h', (hp : p.1 = u) → hp ▸ p.2 = a then b i u a else 0
  have hprod_weight : ∀ (h' : List (Σ u : I i, A i u)) (s : PureStrat I A i),
      (if matchesHist h' s then behavioralToMixed b i s else 0) =
        ∏ u : I i, weight h' u (s u) := by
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
        have hself : (∑ a : A i u₀, weight (⟨u₀, a₀⟩ :: h') u₀ a) =
            b i u₀ a₀ := by
          have hcond : ∀ a : A i u₀,
              weight (⟨u₀, a₀⟩ :: h') u₀ a = if a = a₀ then b i u₀ a₀ else 0 := by
            intro a
            by_cases ha : a = a₀
            · subst ha
              have hfor : ∀ q ∈ ⟨u₀, a⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a := by
                intro q hq hqu
                rcases List.mem_cons.mp hq with hq_eq | hq_mem
                · subst hq_eq; rfl
                · exfalso; rcases q with ⟨uq, aq⟩; dsimp only at hqu; subst hqu
                  exact hnd.1 aq hq_mem
              exact (ite_eq_left_of_eq_true _ _ (eq_true hfor)).trans
                (ite_eq_left_of_eq_true _ _ (eq_true rfl)).symm
            · have hneg :
                ¬ ∀ q ∈ ⟨u₀, a₀⟩ :: h', (hq : q.1 = u₀) → hq ▸ q.2 = a :=
                fun hfor ↦ ha (hfor ⟨u₀, a₀⟩ List.mem_cons_self rfl).symm
              exact (ite_eq_right_of_eq_false _ _ (eq_false hneg)).trans
                (ite_eq_right_of_eq_false _ _ (eq_false ha)).symm
          simp_rw [hcond]; simp
        have hself_old : (∑ a : A i u₀, weight h' u₀ a) = 1 := by
          have hcond : ∀ a : A i u₀, weight h' u₀ a = b i u₀ a := fun a ↦
            ite_eq_left_of_eq_true _ _ (eq_true fun q hq hqu ↦ by
              exfalso; rcases q with ⟨uq, aq⟩; dsimp only at hqu; subst hqu; exact hnd.1 aq hq)
          simp_rw [hcond]; exact hb u₀
        have heq_erase :
            (∏ u ∈ Finset.univ.erase u₀, ∑ a : A i u, weight (⟨u₀, a₀⟩ :: h') u a) =
            ∏ u ∈ Finset.univ.erase u₀, ∑ a : A i u, weight h' u a := by
          refine Finset.prod_congr rfl fun u hu ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          have hne : u₀ ≠ u := (Finset.ne_of_mem_erase hu).symm
          dsimp only [weight]; congr 1
          refine propext ⟨fun hfor q hq hqu ↦ hfor q (List.mem_cons_of_mem _ hq) hqu,
            fun hfor q hq hqu ↦ ?_⟩
          rcases List.mem_cons.mp hq with hq_eq | hq_mem
          · rw [hq_eq] at hqu; exact absurd hqu hne
          · exact hfor q hq_mem hqu
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀), hself, heq_erase]
        rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ ∑ a : A i u, weight h' u a)
          (Finset.mem_univ u₀), hself_old, one_mul] at ih'
        rw [ih']; simp [histBehavWeight]
  simp only [activeSum]
  simp_rw [hprod_weight h]
  rw [← Fintype.prod_sum fun u a ↦ weight h u a]
  exact hfactor h hnodup

private lemma hist_behav_weight_kuhn [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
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
        have hcons : ℓ.hist i = q ++ ⟨u, a⟩ :: p₂ := by simpa [List.append_assoc] using heq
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
            · simp only [hm, ↓reduceIte]; split_ifs <;> [exact (hμ i).1 s; exact le_rfl]
          have hnn : 0 ≤ activeSum μ i (q ++ [⟨u, a⟩]) :=
            Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact (hμ i).1 s; exact le_rfl]
          rw [hq0, zero_mul, le_antisymm (hle.trans_eq hq0) hnn]
        · rw [← hp_eq] at hw ⊢; exact mul_div_cancel₀ _ hw
  exact hpref (ℓ.hist i) [] (List.append_nil _).symm

/-- **Behavioral-to-mixed leaf realization equivalence (`10.12`, [kuhn1953]).**
Whenever no player visits the same information set twice on any root-to-leaf path, the product
mixed strategy `behavioralToMixed b` assigns the exact same realization probability to every leaf
`ℓ ∈ leaves t` as `b`. This differs from [kuhn1953] Theorem 1 by stating the leaf-by-leaf
identity directly on `GameTree` leaves (strengthening `evalMixed_behavioralToMixed_eq`). -/
@[main_result, cite kuhn1953 "Theorem 1, behavioral to mixed realization equivalence"
    (relation := adapted)]
theorem behavioral_leaf_realization_equivalence [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)]
    (t : GameTree ι I A)
    (hnorep : ∀ ℓ ∈ leaves t, ∀ i, ((ℓ.hist i).map Sigma.fst).Nodup)
    (b : ∀ i (u : I i), A i u → ℝ) (hb : ∀ i u, b i u ∈ simplex (A i u))
    {ℓ : Leaf ι I A} (hℓ : ℓ ∈ leaves t) :
    leafProbMixed (behavioralToMixed b) ℓ = leafProbBehavioral b ℓ := by
  simp only [leafProbMixed, leafProbBehavioral]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦
    activeSum_behavioral_to_mixed b i (fun u ↦ (hb i u).2) (ℓ.hist i) (hnorep ℓ hℓ i)

/-- **Kuhn's leaf-distribution realization theorem (`10.13`, [kuhn1953]).**
Under `IsPerfectRecall t`, for every mixed strategy profile `μ`, `kuhnBehavioral prior μ` assigns
the exact same realization probability to every terminal leaf `ℓ ∈ leaves t` as `μ`. This
differs from [kuhn1953] Theorem 4 by proving leaf-by-leaf equality directly via `activeSum`
ratios. -/
@[main_result, cite kuhn1953 "Theorem 4, Kuhn's theorem on realization equivalence"
    (relation := adapted)]
theorem kuhn_leaf_realization_equivalence [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (μ : ∀ i, PureStrat I A i → ℝ) (hμ : ∀ i, μ i ∈ simplex (PureStrat I A i)) :
    ∃ b : ∀ i (u : I i), A i u → ℝ,
      (∀ i u, b i u ∈ simplex (A i u)) ∧
      ∀ ℓ ∈ leaves t, leafProbBehavioral b ℓ = leafProbMixed μ ℓ := by
  obtain ⟨_, prior, hprior⟩ := hpr
  refine ⟨kuhnBehavioral prior μ, fun i u ↦ kuhnBehavioral_mem_simplex prior hμ i u,
    fun ℓ hℓ ↦ ?_⟩
  simp only [leafProbBehavioral, leafProbMixed]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ hist_behav_weight_kuhn t prior hprior μ hμ hℓ i

/-- **Kuhn's arbitrary leaf-payoff equivalence (`10.13`, [kuhn1953]).**
Under perfect recall, Kuhn's behavioral strategy matches the expected value of every leaf payoff
function `f : Leaf ι I A → ℝ` (not just the tree's built-in loss vector). This differs from
[kuhn1953] Theorem 4 by quantifying simultaneously over all payoff functions on `leaves t`. -/
@[main_result, cite kuhn1953 "Theorem 4, payoff equivalence corollary" (relation := adapted)]
theorem kuhn_arbitrary_leaf_payoff_equivalence [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i u, Fintype (A i u)] [∀ i u, Nonempty (A i u)]
    (t : GameTree ι I A) (hpr : t.IsPerfectRecall)
    (μ : ∀ i, PureStrat I A i → ℝ) (hμ : ∀ i, μ i ∈ simplex (PureStrat I A i)) :
    ∃ b : ∀ i (u : I i), A i u → ℝ,
      (∀ i u, b i u ∈ simplex (A i u)) ∧
      ∀ f : Leaf ι I A → ℝ,
        ((leaves t).map fun ℓ ↦ leafProbBehavioral b ℓ * f ℓ).sum =
          ((leaves t).map fun ℓ ↦ leafProbMixed μ ℓ * f ℓ).sum := by
  obtain ⟨b, hb, hprob⟩ := kuhn_leaf_realization_equivalence t hpr μ hμ
  refine ⟨b, hb, fun f ↦ ?_⟩
  congr 1
  exact List.map_congr_left fun ℓ hℓ ↦ by rw [hprob ℓ hℓ]

end GameTree

end FiniteLeafRealization

section ImperfectRecallCounterexample

/-- The classic 1-player **forgetful game** with **no absentmindedness**: the player first moves
at information set `false` (`false`/`true`), then moves again at a single shared information set
`true` without remembering its first move. -/
def forgetfulGame : GameTree Unit (fun _ ↦ Bool) (fun _ _ ↦ Bool) :=
  .decision () false fun a₁ ↦
    .decision () true fun a₂ ↦
      .terminal (fun _ ↦ if a₁ = a₂ then 0 else 1)

lemma forgetfulGame_no_repeat :
    ∀ ℓ ∈ GameTree.leaves forgetfulGame, ∀ i, ((ℓ.hist i).map Sigma.fst).Nodup := by
  intro ℓ hℓ _
  simp only [GameTree.leaves, GameTree.leavesAux, forgetfulGame, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, List.mem_singleton, true_and] at hℓ
  rcases hℓ with ⟨a₁, a₂, rfl⟩
  simp

lemma forgetfulGame_not_perfect_recall : ¬ forgetfulGame.IsPerfectRecall := by
  rintro ⟨_, prior, hprior⟩
  have h1 : (⟨1, Function.update (Function.update (fun _ : Unit ↦ []) ()
        ([⟨false, false⟩] ++ [⟨true, false⟩])) ()
        ([⟨false, false⟩] ++ [⟨true, false⟩]), fun _ ↦ 0⟩ :
      GameTree.Leaf Unit (fun _ ↦ Bool) (fun _ _ ↦ Bool)) ∈
        GameTree.leaves forgetfulGame := by
    simp [GameTree.leaves, GameTree.leavesAux, forgetfulGame]
  have h2 : (⟨1, Function.update (Function.update (fun _ : Unit ↦ []) ()
        ([⟨false, true⟩] ++ [⟨true, false⟩])) ()
        ([⟨false, true⟩] ++ [⟨true, false⟩]), fun _ ↦ 1⟩ :
      GameTree.Leaf Unit (fun _ ↦ Bool) (fun _ _ ↦ Bool)) ∈
        GameTree.leaves forgetfulGame := by
    simp [GameTree.leaves, GameTree.leavesAux, forgetfulGame]
  have e1 := hprior _ h1 () true [⟨false, false⟩] [] false (by simp)
  have e2 := hprior _ h2 () true [⟨false, true⟩] [] false (by simp)
  have heq : (⟨false, false⟩ : Σ _ : Bool, Bool) = ⟨false, true⟩ := by
    have := e1.trans e2.symm
    exact List.cons.inj this |>.1
  exact Bool.false_ne_true (eq_of_heq (Sigma.mk.inj heq).2)

/-- **Necessity of perfect recall for Kuhn's theorem (`10.13`, [kuhn1953]).**
On `forgetfulGame` (which satisfies `no_repeat` and fails `IsPerfectRecall`), the valid mixed
strategy `μ = (1/2) δ_{(false, false)} + (1/2) δ_{(true, true)}` admits **no**
realization-equivalent behavioral strategy `b`. This differs from [kuhn1953] by isolating the
minimal 1-player, 4-leaf non-absentminded counterexample. -/
@[main_result, cite kuhn1953 "Section 4, necessity of perfect recall" (relation := adapted)]
theorem imperfect_recall_no_equivalent_behavioral :
    ∃ μ : ∀ i : Unit, GameTree.PureStrat (fun _ ↦ Bool) (fun _ _ ↦ Bool) i → ℝ,
      (∀ i, μ i ∈ simplex (GameTree.PureStrat (fun _ ↦ Bool) (fun _ _ ↦ Bool) i)) ∧
      ¬ ∃ b : Unit → Bool → Bool → ℝ,
        (∀ i u, b i u ∈ simplex Bool) ∧
        ∀ ℓ ∈ GameTree.leaves forgetfulGame,
          GameTree.leafProbBehavioral b ℓ = GameTree.leafProbMixed μ ℓ := by
  let s0 : Bool → Bool := fun _ ↦ false
  let s1 : Bool → Bool := fun _ ↦ true
  let μ : ∀ _ : Unit, (Bool → Bool) → ℝ := fun _ s ↦
    if s = s0 then (1 / 2 : ℝ) else if s = s1 then (1 / 2 : ℝ) else 0
  have hs01 : s0 ≠ s1 := fun h ↦ Bool.false_ne_true (congrFun h false)
  refine ⟨μ, fun _ ↦ mem_simplex.mpr
    ⟨fun s ↦ by dsimp [μ]; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · have huniv : (Finset.univ : Finset (Bool → Bool)) =
        {s0, s1, (fun u ↦ u), (fun u ↦ !u)} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : s false <;> cases h1 : s true
      · left; funext u; cases u <;> simp [s0, h0, h1]
      · right; right; left; funext u; cases u <;> simp [h0, h1]
      · right; right; right; funext u; cases u <;> simp [h0, h1]
      · right; left; funext u; cases u <;> simp [s1, h0, h1]
    rw [huniv]
    have hne1 : s0 ≠ (fun u : Bool ↦ u) := fun h ↦ Bool.false_ne_true (congrFun h true)
    have hne2 : s0 ≠ (fun u : Bool ↦ !u) := fun h ↦ Bool.false_ne_true (congrFun h false)
    have hne3 : s1 ≠ (fun u : Bool ↦ u) := fun h ↦ Bool.false_ne_true (congrFun h false).symm
    have hne4 : s1 ≠ (fun u : Bool ↦ !u) := fun h ↦ Bool.false_ne_true (congrFun h true).symm
    have hne5 : (fun u : Bool ↦ u) ≠ (fun u : Bool ↦ !u) :=
      fun h ↦ Bool.false_ne_true (congrFun h false)
    simp [Finset.sum_insert, Finset.sum_singleton, hs01, hs01.symm, hne1, hne1.symm, hne2,
      hne2.symm, hne3, hne3.symm, hne4, hne4.symm, hne5, μ]
    norm_num
  · rintro ⟨b, _, heq⟩
    have hleaf : ∀ a₁ a₂ : Bool,
        b () false a₁ * b () true a₂ =
          GameTree.activeSum μ () [⟨false, a₁⟩, ⟨true, a₂⟩] := by
      intro a₁ a₂
      let ℓ : GameTree.Leaf Unit (fun _ ↦ Bool) (fun _ _ ↦ Bool) :=
        ⟨1, fun _ ↦ [⟨false, a₁⟩, ⟨true, a₂⟩],
          fun _ ↦ if a₁ = a₂ then 0 else 1⟩
      have hmem : ℓ ∈ GameTree.leaves forgetfulGame := by
        simp only [GameTree.leaves, GameTree.leavesAux, forgetfulGame, List.mem_flatMap,
          Finset.mem_toList, Finset.mem_univ, List.mem_singleton, true_and]
        refine ⟨a₁, a₂, ?_⟩
        change (⟨1, _, _⟩ : GameTree.Leaf Unit (fun _ ↦ Bool) (fun _ _ ↦ Bool)) = ℓ
        dsimp only [ℓ]
      have h := heq ℓ hmem
      simpa [GameTree.leafProbBehavioral, GameTree.leafProbMixed, GameTree.histBehavWeight, ℓ]
        using h
    have huniv : (Finset.univ : Finset (Bool → Bool)) =
        {s0, s1, (fun u ↦ u), (fun u ↦ !u)} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : s false <;> cases h1 : s true
      · left; funext u; cases u <;> simp [s0, h0, h1]
      · right; right; left; funext u; cases u <;> simp [h0, h1]
      · right; right; right; funext u; cases u <;> simp [h0, h1]
      · right; left; funext u; cases u <;> simp [s1, h0, h1]
    have hff := hleaf false false
    have hft := hleaf false true
    have htf := hleaf true false
    have htt := hleaf true true
    have hcalc : ∀ a₁ a₂ : Bool,
        GameTree.activeSum μ () [⟨false, a₁⟩, ⟨true, a₂⟩] =
          if a₁ = a₂ then (1 / 2 : ℝ) else 0 := by
      intro a₁ a₂
      simp only [GameTree.activeSum, huniv]
      have hne1 : s0 ≠ (fun u : Bool ↦ u) := fun h ↦ Bool.false_ne_true (congrFun h true)
      have hne2 : s0 ≠ (fun u : Bool ↦ !u) := fun h ↦ Bool.false_ne_true (congrFun h false)
      have hne3 : s1 ≠ (fun u : Bool ↦ u) :=
        fun h ↦ Bool.false_ne_true (congrFun h false).symm
      have hne4 : s1 ≠ (fun u : Bool ↦ !u) :=
        fun h ↦ Bool.false_ne_true (congrFun h true).symm
      have hne5 : (fun u : Bool ↦ u) ≠ (fun u : Bool ↦ !u) :=
        fun h ↦ Bool.false_ne_true (congrFun h false)
      cases a₁ <;> cases a₂ <;>
        simp [Finset.sum_insert, Finset.sum_singleton, hs01, hs01.symm, hne1, hne1.symm, hne2,
          hne2.symm, hne3, hne3.symm, hne4, hne4.symm, hne5, μ, GameTree.matchesHist,
          s0, s1]
    rw [hcalc] at hff hft htf htt
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hff hft htf htt
    nlinarith [mul_mul_mul_comm (b () false false) (b () true false)
      (b () false true) (b () true true)]

end ImperfectRecallCounterexample

section CountableHorizonAumannKuhn

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmp := measurePreserving_piFinSuccAbove μ 0
      rw [← hmp.symm.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
      have hrew : ∀ z : E 0 × (∀ j : Fin n, E (Fin.succAbove 0 j)),
          ∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove E 0).symm z i) =
          f 0 z.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (z.2 j) := by
        intro z
        rw [Fin.prod_univ_succ]
        congr 1
      have hm_tail : Measurable (fun w : ∀ j : Fin n, E (Fin.succAbove 0 j) ↦
          ∏ j : Fin n, f (Fin.succAbove 0 j) (w j)) :=
        Finset.measurable_prod Finset.univ fun j _ ↦
          (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      rw [lintegral_congr hrew, lintegral_prod_mul (hf 0).aemeasurable hm_tail.aemeasurable,
        ih (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ f (Fin.succAbove 0 j))
          (fun j ↦ hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
      rfl

private lemma lintegral_fintype_prod_eq_prod_ennreal {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun i ↦ μ i) e
  have h := lintegral_fin_prod_eq_prod (fun k ↦ μ (e k)) (fun k ↦ f (e k)) (fun k ↦ hf (e k))
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft E e).measurableEmbedding]
  have hl : (fun x : ∀ k, E (e k) ↦ ∏ i : ι, f i (MeasurableEquiv.piCongrLeft E e x i)) =
      fun x ↦ ∏ k, f (e k) (x k) := by
    funext x
    symm
    exact Fintype.prod_equiv e (fun k ↦ f (e k) (x k))
      (fun i ↦ f i (MeasurableEquiv.piCongrLeft E e x i))
      fun k ↦ by simp [MeasurableEquiv.piCongrLeft]
  have hr : (∏ i : ι, ∫⁻ x, f i x ∂(μ i)) = ∏ k, ∫⁻ x, f (e k) x ∂(μ (e k)) :=
    (e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(μ i))).symm
  rw [hl, hr]
  exact h

private lemma is_projective_measure_family_map_restrict {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (μ : Measure (∀ n : ℕ, X n)) :
    IsProjectiveMeasureFamily (fun S : Finset ℕ ↦ μ.map S.restrict) :=
  fun I J hJI ↦ by
    have hcomp : (Finset.restrict₂ (π := X) hJI) ∘ (I.restrict (π := X)) = J.restrict := rfl
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I), hcomp]

/-- Finite product of Markov kernels sharing a common source space `α`. -/
noncomputable def piMarkovKernel {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel α (∀ i, β i) where
  toFun a := Measure.pi fun i ↦ κ i a
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hrect : ∀ (t : ∀ i, Set (β i)), (∀ i, MeasurableSet (t i)) →
        Measurable fun a ↦ (Measure.pi fun i ↦ κ i a) (Set.univ.pi t) := fun t ht ↦ by
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_prod Finset.univ fun i _ ↦ Kernel.measurable_coe (κ i) (ht i)
    refine MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi
      (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨t, ht, rfl⟩
      exact hrect t fun i ↦ ht i (Set.mem_univ i)
    · intro u hu hmu
      have heq : (fun a ↦ (Measure.pi fun i ↦ κ i a) uᶜ) =
          fun a ↦ 1 - (Measure.pi fun i ↦ κ i a) u := funext fun a ↦ by
        rw [measure_compl hu (measure_ne_top _ _), measure_univ]
      rw [heq]; exact measurable_const.sub hmu
    · intro f hdisj hf hmf
      have heq : (fun a ↦ (Measure.pi fun i ↦ κ i a) (⋃ n, f n)) =
          fun a ↦ ∑' n, (Measure.pi fun i ↦ κ i a) (f n) :=
        funext fun a ↦ measure_iUnion hdisj hf
      rw [heq]; exact Measurable.tsum hmf

instance {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piMarkovKernel κ) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

@[simp]
lemma piMarkovKernel_apply {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    piMarkovKernel κ a = Measure.pi fun i ↦ κ i a := rfl

/-- **Aumann–Kuhn behavioral kernel** on a countable-horizon sequence of action spaces
`X : ℕ → Type*`: given `μ : ProbabilityMeasure (∀ n : ℕ, X n)`, defines the
regular conditional distribution of stage `n + 1` given the prefix history up to stage `n`. -/
noncomputable def aumannBehavioralKernel {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (μ : ProbabilityMeasure (∀ n : ℕ, X n)) (n : ℕ) :
    Kernel (∀ k : Finset.Iic n, X k) (X (n + 1)) :=
  condDistrib (fun x : ∀ k : ℕ, X k ↦ x (n + 1)) (frestrictLe n)
    (μ : Measure (∀ k : ℕ, X k))

instance {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (μ : ProbabilityMeasure (∀ n : ℕ, X n)) (n : ℕ) :
    IsMarkovKernel (aumannBehavioralKernel μ n) := by
  unfold aumannBehavioralKernel; infer_instance

/-- **Countable-horizon prefix equivalence for Aumann–Kuhn behavioral kernels.** -/
private lemma map_frestrict_le_traj_aumann {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (μ : ProbabilityMeasure (∀ n : ℕ, X n)) (n : ℕ) :
    (Kernel.trajMeasure ((μ : Measure (∀ k, X k)).map (fun x ↦ x 0))
        (aumannBehavioralKernel μ)).map (frestrictLe n) =
      (μ : Measure (∀ k, X k)).map (frestrictLe n) := by
  let ν : Measure (∀ k, X k) :=
    Kernel.trajMeasure ((μ : Measure (∀ k, X k)).map (fun x ↦ x 0)) (aumannBehavioralKernel μ)
  induction n with
  | zero =>
      let e0 : (∀ k : Finset.Iic 0, X k) ≃ᵐ X 0 :=
        MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ X k)
      have hν0 : ν.map (fun x ↦ x 0) = (μ : Measure (∀ k, X k)).map (fun x ↦ x 0) :=
        Kernel.trajMeasure_map_eval_zero _ _
      have heq : frestrictLe 0 = e0.symm ∘ (fun x : ∀ k, X k ↦ x 0) := by
        funext x; funext ⟨k, hk⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk)
        subst hk0; rfl
      rw [heq, ← Measure.map_map e0.symm.measurable (measurable_pi_apply 0),
        ← Measure.map_map e0.symm.measurable (measurable_pi_apply 0), hν0]
  | succ n ih =>
      let φ : (∀ k : Finset.Iic n, X k) × X (n + 1) → ∀ k : Finset.Iic (n + 1), X k :=
        fun z ⟨k, hk⟩ ↦
          if h : k ≤ n then z.1 ⟨k, Finset.mem_Iic.mpr h⟩
          else (show k = n + 1 by have := Finset.mem_Iic.mp hk; omega) ▸ z.2
      have hφ_meas : Measurable φ :=
        measurable_pi_iff.mpr fun ⟨k, hk⟩ ↦ by
          by_cases h : k ≤ n
          · have heq : (fun z : (∀ j : Finset.Iic n, X j) × X (n + 1) ↦ φ z ⟨k, hk⟩) =
                fun z ↦ z.1 ⟨k, Finset.mem_Iic.mpr h⟩ := funext fun z ↦ by simp [φ, h]
            rw [heq]
            exact (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp
              measurable_fst
          · have hk' : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
            subst hk'
            have heq : (fun z : (∀ j : Finset.Iic n, X j) × X (n + 1) ↦ φ z ⟨n + 1, hk⟩) =
                fun z ↦ z.2 := funext fun z ↦ by simp [φ, h]
            rw [heq]; exact measurable_snd
      have hcomp_fr : φ ∘ (fun x : ∀ k, X k ↦ (frestrictLe n x, x (n + 1))) =
          frestrictLe (n + 1) := by
        funext x; funext ⟨k, hk⟩
        by_cases h : k ≤ n
        · simp [φ, h, frestrictLe]
        · have hk' : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
          subst hk'; simp [φ, h, frestrictLe]
      have hpair_eq : ν.map (fun x ↦ (frestrictLe n x, x (n + 1))) =
          (μ : Measure (∀ k, X k)).map (fun x ↦ (frestrictLe n x, x (n + 1))) := by
        rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, ih]
        exact compProd_map_condDistrib (X := frestrictLe n) (Y := fun x : ∀ k, X k ↦ x (n + 1))
          (μ := (μ : Measure (∀ k, X k)))
          (measurable_frestrictLe n).aemeasurable (measurable_pi_apply (n + 1)).aemeasurable
      have hmeas_pair : Measurable (fun x : ∀ k, X k ↦ (frestrictLe n x, x (n + 1))) :=
        (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
      rw [← hcomp_fr, ← Measure.map_map hφ_meas hmeas_pair,
        ← Measure.map_map hφ_meas hmeas_pair, hpair_eq]

/-- **Countable-horizon continuous-action Aumann–Kuhn theorem (`10.11`–`10.13`, [aumann1964]).**
On any sequence `X : ℕ → Type*` of nonempty standard Borel spaces (allowing continuous /
uncountable actions and countably infinite horizon), every mixed strategy
`μ : ProbabilityMeasure (∀ n : ℕ, X n)` is **realization-equivalent** to
`aumannBehavioralKernel μ`: the induced Ionescu–Tulcea trajectory measure equals `μ` on the
infinite-horizon product σ-algebra. This differs from [aumann1964] Theorem 4 by specializing to
countable stage sequences via `Kernel.trajMeasure` and `condDistrib`. -/
@[main_result, cite aumann1964 "Theorem 4, behavior strategies in infinite extensive games"
    (relation := adapted)]
theorem aumann_kuhn_countable_realization_equivalence {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (μ : ProbabilityMeasure (∀ n : ℕ, X n)) :
    Kernel.trajMeasure ((μ : Measure (∀ k, X k)).map (fun x ↦ x 0))
        (aumannBehavioralKernel μ) =
      (μ : Measure (∀ k, X k)) := by
  let ν : Measure (∀ k, X k) :=
    Kernel.trajMeasure ((μ : Measure (∀ k, X k)).map (fun x ↦ x 0)) (aumannBehavioralKernel μ)
  have hfam := is_projective_measure_family_map_restrict (μ : Measure (∀ k, X k))
  have hlim_μ : IsProjectiveLimit (μ : Measure (∀ k, X k))
      (fun S : Finset ℕ ↦ (μ : Measure (∀ k, X k)).map S.restrict) := fun _ ↦ rfl
  have hlim_ν : IsProjectiveLimit ν
      (fun S : Finset ℕ ↦ (μ : Measure (∀ k, X k)).map S.restrict) := by
    rw [isProjectiveLimit_nat_iff hfam]
    intro n
    exact map_frestrict_le_traj_aumann μ n
  exact hlim_ν.unique hlim_μ

/-- **Behavioral-to-mixed equivalence on countable-horizon continuous-action spaces (`10.12`,
[aumann1964]).** Every Markov-kernel behavioral strategy `(μ₀, β)` induces a mixed strategy
`μ := Kernel.trajMeasure μ₀ β` on `∀ n : ℕ, X n` whose conditional kernel recovers
`β n` almost everywhere under the stage-`n` prefix law. This differs from [aumann1964] by stating
the uniqueness directly via `Kernel.condDistrib_trajMeasure`. -/
@[main_result, cite aumann1964 "Section 3, behavioral to mixed equivalence" (relation := adapted)]
theorem behavioral_to_mixed_countable_realization {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (μ₀ : ProbabilityMeasure (X 0))
    (β : ∀ n : ℕ, Kernel (∀ k : Finset.Iic n, X k) (X (n + 1)))
    [∀ n, IsMarkovKernel (β n)] :
    let μ : ProbabilityMeasure (∀ n : ℕ, X n) :=
      ⟨Kernel.trajMeasure μ₀.toMeasure β, inferInstance⟩
    ∀ n : ℕ, aumannBehavioralKernel μ n
      =ᵐ[(μ : Measure (∀ k, X k)).map (frestrictLe n)] β n :=
  fun n ↦ Kernel.condDistrib_trajMeasure (μ₀ := μ₀.toMeasure) (κ := β) (a := n)

/-- **Multi-player countable-horizon extensive-form game with continuous chance/action spaces**
(`10.11`, `[aumann1964]`): players `ι`, chance/state outcome spaces `C n`, action spaces `A i n`,
initial chance law `initChance`, and chance transition Markov kernels `chanceKernel n`. -/
structure CountableExtensiveGame (ι : Type*) (C : ℕ → Type*) (A : ι → ℕ → Type*)
    [∀ n, MeasurableSpace (C n)] [∀ i n, MeasurableSpace (A i n)] where
  /-- Initial chance outcome distribution at stage `0`. -/
  initChance : ProbabilityMeasure (C 0)
  /-- Chance Markov kernel generating stage `n + 1`'s chance outcome from history up to `n`. -/
  chanceKernel : ∀ n : ℕ, Kernel (∀ k : Finset.Iic n, C k × (∀ i, A i k)) (C (n + 1))
  [isMarkovKernel_chance : ∀ n, IsMarkovKernel (chanceKernel n)]

attribute [instance] CountableExtensiveGame.isMarkovKernel_chance

/-- Stage-`n` combined chance-and-action space for a `CountableExtensiveGame`. -/
abbrev StageOutcome (ι : Type*) (C : ℕ → Type*) (A : ι → ℕ → Type*) (n : ℕ) :
    Type _ :=
  C n × (∀ i : ι, A i n)

/-- Joint product kernel combining Nature's history-dependent chance kernel and all players'
independent behavioral kernels depending only on their own prior actions (perfect recall). -/
noncomputable def CountableExtensiveGame.jointStepKernel {ι : Type*} [Fintype ι]
    {C : ℕ → Type*} {A : ι → ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ i n, MeasurableSpace (A i n)]
    (G : CountableExtensiveGame ι C A)
    (β : ∀ i (n : ℕ), Kernel (∀ k : Finset.Iic n, A i k) (A i (n + 1)))
    [∀ i n, IsMarkovKernel (β i n)] (n : ℕ) :
    Kernel (∀ k : Finset.Iic n, StageOutcome ι C A k) (StageOutcome ι C A (n + 1)) :=
  G.chanceKernel n ×ₖ
    piMarkovKernel (fun i ↦
      (β i n).comap (fun h (k : Finset.Iic n) ↦ (h k).2 i)
        (measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply k))))

instance {ι : Type*} [Fintype ι] {C : ℕ → Type*} {A : ι → ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ i n, MeasurableSpace (A i n)]
    (G : CountableExtensiveGame ι C A)
    (β : ∀ i (n : ℕ), Kernel (∀ k : Finset.Iic n, A i k) (A i (n + 1)))
    [∀ i n, IsMarkovKernel (β i n)] (n : ℕ) :
    IsMarkovKernel (G.jointStepKernel β n) := by
  unfold CountableExtensiveGame.jointStepKernel; infer_instance

/-- **Multi-player countable-horizon extensive-form Kuhn realization (`10.11`–`10.13`,
[aumann1964]).** For any `CountableExtensiveGame` with arbitrary standard Borel chance/action
spaces and any independent profile of player mixed strategies
`μ i : ProbabilityMeasure (∀ n, A i n)`, there exist perfect-recall Markov-kernel behavioral
strategies `β i` (depending solely on player `i`'s own prior actions) whose coupled Nature-and-all-
players Ionescu–Tulcea trajectory measure `ν` satisfies:
1. every player `i`'s marginal infinite action sequence law equals `μ i`;
2. the joint law of all players' action sequences equals `Measure.pi μ`;
3. Nature's conditional transition kernel given the full history equals `G.chanceKernel n` a.e.
This differs from [aumann1964] Theorem 4 by proving the full countable-horizon realization via
`Kernel.trajMeasure`, `condDistrib`, and `piMarkovKernel`. -/
@[main_result, cite aumann1964 "Theorem 4, multi-player countable-horizon realization"
    (relation := adapted)]
theorem countable_extensive_kuhn_realization {ι : Type*} [Fintype ι]
    {C : ℕ → Type*} {A : ι → ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, StandardBorelSpace (C n)] [∀ n, Nonempty (C n)]
    [∀ i n, MeasurableSpace (A i n)] [∀ i n, StandardBorelSpace (A i n)]
    [∀ i n, Nonempty (A i n)]
    (G : CountableExtensiveGame ι C A)
    (μ : ∀ i, ProbabilityMeasure (∀ n : ℕ, A i n)) :
    ∃ (μ₀ : ∀ i, ProbabilityMeasure (A i 0))
      (β : ∀ i (n : ℕ), Kernel (∀ k : Finset.Iic n, A i k) (A i (n + 1)))
      (_ : ∀ i n, IsMarkovKernel (β i n)),
      let ν : Measure (∀ n : ℕ, StageOutcome ι C A n) :=
        Kernel.trajMeasure (G.initChance.toMeasure.prod (Measure.pi fun i ↦ (μ₀ i).toMeasure))
          (G.jointStepKernel β)
      (∀ i, ν.map (fun z n ↦ (z n).2 i) = (μ i).toMeasure) ∧
      (ν.map (fun z i n ↦ (z n).2 i) = Measure.pi fun i ↦ (μ i).toMeasure) ∧
      (∀ n, condDistrib (fun z ↦ (z (n + 1)).1) (frestrictLe n) ν
        =ᵐ[ν.map (frestrictLe n)] G.chanceKernel n) := by
  let μ₀ : ∀ i, ProbabilityMeasure (A i 0) := fun i ↦ (μ i).map (fun x ↦ x 0)
  let β : ∀ i (n : ℕ), Kernel (∀ k : Finset.Iic n, A i k) (A i (n + 1)) :=
    fun i ↦ aumannBehavioralKernel (μ i)
  refine ⟨μ₀, β, fun i n ↦ inferInstance, ?_⟩
  let ν : Measure (∀ n : ℕ, StageOutcome ι C A n) :=
    Kernel.trajMeasure (G.initChance.toMeasure.prod (Measure.pi fun i ↦ (μ₀ i).toMeasure))
      (G.jointStepKernel β)
  have hprefix : ∀ n : ℕ,
      ν.map (fun z (i : ι) (k : Finset.Iic n) ↦ (z k).2 i) =
        Measure.pi fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n) := by
    intro n
    induction n with
    | zero =>
        let ei : ∀ i : ι, (∀ k : Finset.Iic 0, A i k) ≃ᵐ A i 0 := fun i ↦
          { toFun := fun f ↦ f ⟨0, Finset.mem_Iic.mpr le_rfl⟩
            invFun := fun a ⟨k, hk⟩ ↦ (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk)) ▸ a
            left_inv := fun f ↦ by
              funext ⟨k, hk⟩; cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); rfl
            right_inv := fun _ ↦ rfl
            measurable_toFun :=
              measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
            measurable_invFun := measurable_pi_iff.mpr fun ⟨k, hk⟩ ↦ by
              cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); exact measurable_id }
        let e0 : (∀ i : ι, ∀ k : Finset.Iic 0, A i k) ≃ᵐ (∀ i : ι, A i 0) :=
          MeasurableEquiv.piCongrRight ei
        have hν0 : ν.map (fun z ↦ z 0) =
            G.initChance.toMeasure.prod (Measure.pi fun i ↦ (μ₀ i).toMeasure) :=
          Kernel.trajMeasure_map_eval_zero _ _
        have hμ_zero : ∀ i : ι, (μ i).toMeasure.map (frestrictLe 0) =
            (μ₀ i).toMeasure.map (ei i).symm := by
          intro i
          have heq : frestrictLe 0 = (ei i).symm ∘ (fun x : ∀ k, A i k ↦ x 0) := by
            funext x ⟨k, hk⟩; cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); rfl
          rw [heq, ← Measure.map_map (ei i).symm.measurable (measurable_pi_apply 0)]
          rfl
        have hpi0 : Measure.pi (fun i : ι ↦ (μ i).toMeasure.map (frestrictLe 0)) =
            (Measure.pi fun i ↦ (μ₀ i).toMeasure).map e0.symm := by
          simp_rw [hμ_zero]
          exact (Measure.pi_map_pi (fun i ↦ (ei i).symm.measurable.aemeasurable)).symm
        rw [hpi0]
        have heq_fn :
            (fun z : ∀ m, StageOutcome ι C A m ↦ fun i (k : Finset.Iic 0) ↦ (z k).2 i) =
              e0.symm ∘ Prod.snd ∘ (fun z ↦ z 0) := by
          funext z i ⟨k, hk⟩; cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); rfl
        rw [heq_fn, ← Measure.map_map e0.symm.measurable
            (measurable_snd.comp (measurable_pi_apply 0)),
          ← Measure.map_map measurable_snd (measurable_pi_apply 0), hν0,
          Measure.map_snd_prod, measure_univ, one_smul]
    | succ n ih =>
        let proj_n : (∀ k : Finset.Iic n, StageOutcome ι C A k) →
            ∀ i, ∀ k : Finset.Iic n, A i k :=
          fun h i k ↦ (h k).2 i
        have hproj_m : Measurable proj_n :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
            (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply k))
        let step_p : Kernel (∀ i, ∀ k : Finset.Iic n, A i k) (∀ i, A i (n + 1)) :=
          piMarkovKernel (fun i : ι ↦ (β i n).comap (fun p ↦ p i) (measurable_pi_apply i))
        have hpair : ν.map (fun z ↦ (proj_n (frestrictLe n z), (z (n + 1)).2)) =
            (Measure.pi fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n)) ⊗ₘ step_p := by
          have hstep := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (μ₀ := G.initChance.toMeasure.prod (Measure.pi fun i ↦ (μ₀ i).toMeasure))
            (κ := G.jointStepKernel β) (a := n)
          have hmap := congrArg (Measure.map (Prod.map proj_n Prod.snd)) hstep
          have hm_pm : Measurable (Prod.map proj_n
              (Prod.snd : StageOutcome ι C A (n + 1) → ∀ i, A i (n + 1))) :=
            hproj_m.prodMap measurable_snd
          rw [Measure.map_map hm_pm
              ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))] at hmap
          have hL : (Measure.map (Prod.map proj_n Prod.snd)
              (ν.map (frestrictLe n) ⊗ₘ G.jointStepKernel β n)) =
              (ν.map (frestrictLe n)).map proj_n ⊗ₘ step_p := by
            ext s hs
            rw [Measure.map_apply hm_pm hs, Measure.compProd_apply (hm_pm hs),
              Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs)
                hproj_m]
            refine lintegral_congr fun h ↦ ?_
            have hker_snd : (G.jointStepKernel β n h).map Prod.snd = step_p (proj_n h) := by
              rw [CountableExtensiveGame.jointStepKernel, Kernel.prod_apply, Measure.map_snd_prod,
                measure_univ, one_smul]; rfl
            rw [← hker_snd, Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
            rfl
          rw [hL, Measure.map_map hproj_m (measurable_frestrictLe n)] at hmap
          rw [← ih]
          exact hmap.symm
        let ext_map : (∀ i, ∀ k : Finset.Iic n, A i k) × (∀ i, A i (n + 1)) →
            ∀ i, ∀ k : Finset.Iic (n + 1), A i k :=
          fun ⟨p, q⟩ i ⟨k, hk⟩ ↦
            if h : k ≤ n then p i ⟨k, Finset.mem_Iic.mpr h⟩
            else (show k = n + 1 by have := Finset.mem_Iic.mp hk; omega) ▸ q i
        have hext_m : Measurable ext_map :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun ⟨k, hk⟩ ↦ by
            by_cases h : k ≤ n
            · have heq : (fun z : (∀ i, ∀ k : Finset.Iic n, A i k) × (∀ i, A i (n + 1)) ↦
                  ext_map z i ⟨k, hk⟩) = fun z ↦ z.1 i ⟨k, Finset.mem_Iic.mpr h⟩ :=
                funext fun z ↦ by simp [ext_map, h]
              rw [heq]
              exact (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp
                ((measurable_pi_apply i).comp measurable_fst)
            · have hk' : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
              subst hk'
              have heq : (fun z : (∀ i, ∀ k : Finset.Iic n, A i k) × (∀ i, A i (n + 1)) ↦
                  ext_map z i ⟨n + 1, hk⟩) = fun z ↦ z.2 i :=
                funext fun z ↦ by simp [ext_map, h]
              rw [heq]
              exact (measurable_pi_apply i).comp measurable_snd
        have hcomp_ext : ext_map ∘ (fun z : ∀ m, StageOutcome ι C A m ↦
            (proj_n (frestrictLe n z), (z (n + 1)).2)) =
            fun z i (k : Finset.Iic (n + 1)) ↦ (z k).2 i := by
          funext z i ⟨k, hk⟩
          by_cases h : k ≤ n
          · simp [ext_map, proj_n, h, frestrictLe]
          · have hk' : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
            subst hk'; simp [ext_map, h]
        have hm_pair_z : Measurable (fun z : ∀ m, StageOutcome ι C A m ↦
            (proj_n (frestrictLe n z), (z (n + 1)).2)) :=
          (hproj_m.comp (measurable_frestrictLe n)).prodMk
            (measurable_snd.comp (measurable_pi_apply (n + 1)))
        rw [← hcomp_ext, ← Measure.map_map hext_m hm_pair_z, hpair]
        let ν_i : ∀ i, Measure (∀ k : Finset.Iic (n + 1), A i k) :=
          fun i ↦ (μ i).toMeasure.map (frestrictLe (n + 1))
        let ψ_i : ∀ i, (∀ k : Finset.Iic n, A i k) × A i (n + 1) →
            ∀ k : Finset.Iic (n + 1), A i k :=
          fun i ⟨p, q⟩ ⟨k, hk⟩ ↦
            if h : k ≤ n then p ⟨k, Finset.mem_Iic.mpr h⟩
            else (show k = n + 1 by have := Finset.mem_Iic.mp hk; omega) ▸ q
        have hψ_m : ∀ i, Measurable (ψ_i i) := fun i ↦
          measurable_pi_iff.mpr fun ⟨k, hk⟩ ↦ by
            by_cases h : k ≤ n
            · have heq : (fun z : (∀ k : Finset.Iic n, A i k) × A i (n + 1) ↦
                  ψ_i i z ⟨k, hk⟩) = fun z ↦ z.1 ⟨k, Finset.mem_Iic.mpr h⟩ :=
                funext fun z ↦ by simp [ψ_i, h]
              rw [heq]
              exact (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp
                measurable_fst
            · have hk' : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
              subst hk'
              have heq : (fun z : (∀ k : Finset.Iic n, A i k) × A i (n + 1) ↦
                  ψ_i i z ⟨n + 1, hk⟩) = fun z ↦ z.2 :=
                funext fun z ↦ by simp [ψ_i, h]
              rw [heq]; exact measurable_snd
        have hν_i_eq : ∀ i, ν_i i =
            ((μ i).toMeasure.map (frestrictLe n) ⊗ₘ β i n).map (ψ_i i) := by
          intro i
          have hcd : (μ i).toMeasure.map (frestrictLe n) ⊗ₘ β i n =
              (μ i).toMeasure.map (fun x ↦ (frestrictLe n x, x (n + 1))) :=
            compProd_map_condDistrib (X := frestrictLe n) (Y := fun x : ∀ k, A i k ↦ x (n + 1))
              (μ := (μ i).toMeasure)
              (measurable_frestrictLe n).aemeasurable (measurable_pi_apply (n + 1)).aemeasurable
          rw [hcd, Measure.map_map (hψ_m i)
            ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
          refine congrArg (fun f ↦ (μ i).toMeasure.map f) ?_
          funext x; funext ⟨k, hk⟩
          by_cases h : k ≤ n
          · simp [ψ_i, h, frestrictLe]
          · have hk' : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
            subst hk'; simp [ψ_i, h, frestrictLe]
        have hpi_rhs : Measure.pi ν_i =
            (Measure.pi fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n) ⊗ₘ β i n).map
              (fun w i ↦ ψ_i i (w i)) := by
          have heq : ν_i = fun i ↦
              ((μ i).toMeasure.map (frestrictLe n) ⊗ₘ β i n).map (ψ_i i) :=
            funext hν_i_eq
          rw [heq]
          exact (Measure.pi_map_pi fun i ↦ (hψ_m i).aemeasurable).symm
        change _ = Measure.pi ν_i
        rw [hpi_rhs]
        let unzip : (∀ i, (∀ k : Finset.Iic n, A i k) × A i (n + 1)) ≃ᵐ
            (∀ i, ∀ k : Finset.Iic n, A i k) × (∀ i, A i (n + 1)) :=
          { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
            invFun := fun pq i ↦ (pq.1 i, pq.2 i)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            measurable_toFun :=
              (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
                (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
            measurable_invFun := measurable_pi_iff.mpr fun i ↦
              ((measurable_pi_apply i).comp measurable_fst).prodMk
                ((measurable_pi_apply i).comp measurable_snd) }
        have : ∀ i : ι, IsProbabilityMeasure ((μ i).toMeasure.map (frestrictLe n)) :=
          fun i ↦ ⟨by
            rw [Measure.map_apply (measurable_frestrictLe n) MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
        have : ∀ i : ι,
            IsProbabilityMeasure ((μ i).toMeasure.map (frestrictLe n) ⊗ₘ β i n) :=
          fun i ↦ inferInstance
        have hunzip_eq :
            (Measure.pi fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n) ⊗ₘ β i n) =
            ((Measure.pi fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n)) ⊗ₘ step_p).map
              unzip.symm := by
          refine Measure.pi_eq fun t ht ↦ ?_
          have hpre_m : MeasurableSet (unzip.symm ⁻¹' Set.univ.pi t) :=
            unzip.symm.measurable (MeasurableSet.univ_pi ht)
          rw [Measure.map_apply unzip.symm.measurable (MeasurableSet.univ_pi ht),
            Measure.compProd_apply hpre_m]
          have hl : ∀ p : ∀ i, ∀ k : Finset.Iic n, A i k,
              step_p p (Prod.mk p ⁻¹' (unzip.symm ⁻¹' Set.univ.pi t)) =
              ∏ i : ι, β i n (p i) (Prod.mk (p i) ⁻¹' t i) := by
            intro p
            have hset : Prod.mk p ⁻¹' (unzip.symm ⁻¹' Set.univ.pi t) =
                Set.univ.pi fun i ↦ Prod.mk (p i) ⁻¹' t i := by
              ext q; simp [unzip]
            rw [hset]; change (Measure.pi fun i ↦ β i n (p i)) _ = _
            exact Measure.pi_pi _ _
          simp_rw [hl]
          have hmeas_b : ∀ i, Measurable (fun x : ∀ k : Finset.Iic n, A i k ↦
              β i n x (Prod.mk x ⁻¹' t i)) := fun i ↦
            Kernel.measurable_kernel_prodMk_left (ht i)
          have hlint := lintegral_fintype_prod_eq_prod_ennreal
            (fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n))
            (fun i x ↦ β i n x (Prod.mk x ⁻¹' t i)) hmeas_b
          rw [hlint]
          exact Finset.prod_congr rfl fun i _ ↦ (Measure.compProd_apply (ht i)).symm
        let g_rhs : (∀ i, (∀ k : Finset.Iic n, A i k) × A i (n + 1)) →
            ∀ i, ∀ k : Finset.Iic (n + 1), A i k := fun w i ↦ ψ_i i (w i)
        have hg_rhs_m : Measurable g_rhs :=
          measurable_pi_iff.mpr fun i ↦ (hψ_m i).comp (measurable_pi_apply i)
        rw [hunzip_eq, Measure.map_map hg_rhs_m unzip.symm.measurable]
        rfl
  have hjoint : ν.map (fun z i n ↦ (z n).2 i) = Measure.pi fun i ↦ (μ i).toMeasure := by
    let Q := Measure.pi fun i : ι ↦ (μ i).toMeasure
    let flip : (∀ i : ι, ∀ n : ℕ, A i n) ≃ᵐ (∀ n : ℕ, ∀ i : ι, A i n) :=
      { toFun := fun f n i ↦ f i n
        invFun := fun g i n ↦ g n i
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.mpr fun n ↦
          measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply n).comp (measurable_pi_apply i)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦
          measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply i).comp (measurable_pi_apply n) }
    have hm_act : Measurable (fun z : ∀ m, StageOutcome ι C A m ↦ fun i m ↦ (z m).2 i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun m ↦
        (measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_pi_apply (X := fun k : ℕ ↦ StageOutcome ι C A k) m))
    have hm_act_le : ∀ n, Measurable (fun z : ∀ m, StageOutcome ι C A m ↦
        fun i (k : Finset.Iic n) ↦ (z k).2 i) := fun n ↦
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun (k : Finset.Iic n) ↦
        (measurable_pi_apply i).comp
          (measurable_snd.comp
            (measurable_pi_apply (X := fun m : ℕ ↦ StageOutcome ι C A m) k.1))
    have hm_tr : ∀ n, Measurable (fun (p : ∀ i, ∀ k : Finset.Iic n, A i k)
        (k : Finset.Iic n) (i : ι) ↦ p i k) := fun n ↦
      measurable_pi_iff.mpr fun (k : Finset.Iic n) ↦ measurable_pi_iff.mpr fun (i : ι) ↦
        (measurable_pi_apply (X := fun k : Finset.Iic n ↦ A i k.1) k).comp
          (measurable_pi_apply (X := fun i : ι ↦ ∀ k : Finset.Iic n, A i k.1) i)
    have hlim_ν : IsProjectiveLimit ((ν.map (fun z i n ↦ (z n).2 i)).map flip)
        (fun S : Finset ℕ ↦ (Q.map flip).map S.restrict) := by
      rw [isProjectiveLimit_nat_iff (is_projective_measure_family_map_restrict (Q.map flip))]
      intro n
      have hLHS : ((ν.map (fun z i m ↦ (z m).2 i)).map flip).map (frestrictLe n) =
          (ν.map (fun z i (k : Finset.Iic n) ↦ (z k).2 i)).map
            (fun p (k : Finset.Iic n) i ↦ p i k) := by
        rw [Measure.map_map (measurable_frestrictLe n) flip.measurable,
          Measure.map_map ((measurable_frestrictLe n).comp flip.measurable) hm_act,
          Measure.map_map (hm_tr n) (hm_act_le n)]
        rfl
      have hm_fr :
          Measurable (fun (x : ∀ i : ι, ∀ m : ℕ, A i m) i ↦ frestrictLe n (x i)) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_frestrictLe n).comp (measurable_pi_apply i)
      have hRHS : (Q.map flip).map (frestrictLe n) =
          (Measure.pi fun i : ι ↦ (μ i).toMeasure.map (frestrictLe n)).map
            (fun p (k : Finset.Iic n) i ↦ p i k) := by
        rw [← Measure.pi_map_pi (fun i ↦ (measurable_frestrictLe n).aemeasurable),
          Measure.map_map (measurable_frestrictLe n) flip.measurable,
          Measure.map_map (hm_tr n) hm_fr]
        rfl
      change ((ν.map (fun z i m ↦ (z m).2 i)).map flip).map (frestrictLe n) =
        (Q.map flip).map (frestrictLe n)
      rw [hLHS, hRHS, hprefix n]
    have heq_flip : (ν.map (fun z i n ↦ (z n).2 i)).map flip = Q.map flip :=
      hlim_ν.unique (fun _ ↦ rfl)
    have h := congrArg (Measure.map flip.symm) heq_flip
    simpa only [Measure.map_map flip.symm.measurable flip.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id] using h
  refine ⟨fun i ↦ ?_, hjoint, fun n ↦ ?_⟩
  · have hm_act : Measurable (fun z : ∀ m, StageOutcome ι C A m ↦ fun j m ↦ (z m).2 j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun m ↦
        (measurable_pi_apply j).comp
          (measurable_snd.comp (measurable_pi_apply (X := fun k : ℕ ↦ StageOutcome ι C A k) m))
    have h := congrArg (Measure.map (Function.eval i)) hjoint
    rw [Measure.map_map (measurable_pi_apply i) hm_act,
      (measurePreserving_eval (fun j ↦ (μ j).toMeasure) i).map_eq] at h
    exact h
  · have hcd := Kernel.condDistrib_trajMeasure
      (μ₀ := G.initChance.toMeasure.prod (Measure.pi fun i ↦ (μ₀ i).toMeasure))
      (κ := G.jointStepKernel β) (a := n)
    have hcomp := condDistrib_comp (μ := ν)
      (X := frestrictLe n) (Y := fun z : ∀ m, StageOutcome ι C A m ↦ z (n + 1))
      (f := Prod.fst)
      (measurable_frestrictLe n).aemeasurable
      (measurable_pi_apply (n + 1)).aemeasurable measurable_fst
    filter_upwards [hcomp, hcd] with h hh hch
    have hmap_fst : (G.jointStepKernel β n h).map Prod.fst = G.chanceKernel n h := by
      rw [CountableExtensiveGame.jointStepKernel, Kernel.prod_apply, Measure.map_fst_prod,
        measure_univ, one_smul]
    exact hh.trans (by
      rw [Kernel.map_apply _ measurable_fst,
        show condDistrib (fun z ↦ z (n + 1)) (frestrictLe n) ν h = G.jointStepKernel β n h
          from hch, hmap_fst])

end CountableHorizonAumannKuhn

end OptimizationDynamics.Game
