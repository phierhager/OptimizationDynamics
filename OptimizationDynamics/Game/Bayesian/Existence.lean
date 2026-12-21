/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Bayesian.Subjective
public import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Basic
import OptimizationDynamics.Game.Bayesian.UpperHemicontinuity
import OptimizationDynamics.Game.ContinuousExistence

/-!
# Bayesian Nash equilibrium existence (`10.05`)

We establish two general existence theorems for Bayes–Nash equilibria in subjective Bayesian games
(covering common-prior games as the special case where `belief i` is `commonPriorBelief μ i`):

1. **Continuous-action Bayes–Nash existence (`exists_isBayesNashEquilibriumOn_of_convexOn`)**:
   with finitely many players and finitely many measurable types, compact convex nonempty action
   sets `K i` in real topological vector spaces, and continuous losses convex in each player's own
   action, there exists a measurable strategy profile `σ` in `K` that is a Bayes–Nash equilibrium
   for every type (with no full-support assumption).
2. **Finite-action mixed Bayes–Nash existence (`exists_isMixedBayesNashEquilibrium`)**:
   for every finite-player, finite-type, finite-action Bayesian game with arbitrary losses and
   arbitrary Markov belief kernels, there exists a behavioral mixed-strategy profile
   `σ : ∀ i, S i → A i → ℝ` taking values in `simplex (A i)` that is a Bayes–Nash equilibrium for
   every type.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics.SubjectiveBayesianGame

section ContinuousActions

variable {ι : Type*} [Finite ι] [DecidableEq ι] {S E : ι → Type*}
  [∀ i, Finite (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)]

/-- Strategy profile `σ` is a constrained *Bayes–Nash equilibrium* on action sets `K`: every
player maps types measurably into `K i`, interim losses are integrable, and no type can strictly
lower its interim loss by a unilateral deviation into `K i`. -/
def IsBayesNashEquilibriumOn [∀ i, MeasurableSpace (E i)]
    (G : SubjectiveBayesianGame ι S E) (K : ∀ i, Set (E i)) (σ : ∀ i, S i → E i) : Prop :=
  (∀ i t, σ i t ∈ K i) ∧ (∀ i, Measurable (σ i)) ∧ G.IsInterimIntegrable σ ∧
    ∀ i (τ : S i → E i), (∀ t, τ t ∈ K i) → Measurable τ → ∀ t,
      G.interimLoss σ i t ≤ G.interimLoss (Function.update σ i τ) i t

omit [Finite ι] [∀ i, Finite (S i)] [∀ i, MeasurableSingletonClass (S i)]
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)] in
theorem isBayesNashEquilibriumOn_univ_iff [∀ i, MeasurableSpace (E i)]
    (G : SubjectiveBayesianGame ι S E) (σ : ∀ i, S i → E i) :
    G.IsBayesNashEquilibriumOn (fun _ ↦ univ) σ ↔ G.IsBayesNashEquilibrium σ := by
  simp [IsBayesNashEquilibriumOn, IsBayesNashEquilibrium]

/-- Agent normal-form game over `(i, t) : Σ i, S i` with strategy set `K p.1`. -/
noncomputable def continuousAgentGame (G : SubjectiveBayesianGame ι S E) (K : ∀ i, Set (E i)) :
    Game (Σ i, S i) (fun p ↦ E p.1) where
  strategies p := K p.1
  loss p x := G.actionInterimLoss (fun i t ↦ x ⟨i, t⟩) p.1 p.2 (x p)

/-- **Continuous-action Bayes–Nash existence (`10.05`).**
In any finite-player, finite-type Bayesian game with compact convex nonempty action sets `K i` in
real topological vector spaces, continuous losses in action profiles, and losses convex in each
player's own action, a Bayes–Nash equilibrium in `K` exists. -/
@[main_result, folklore]
theorem exists_isBayesNashEquilibriumOn_of_convexOn [∀ i, MeasurableSpace (E i)]
    (G : SubjectiveBayesianGame ι S E) (K : ∀ i, Set (E i))
    (hconv : ∀ i, Convex ℝ (K i))
    (hcomp : ∀ i, IsCompact (K i))
    (hne : ∀ i, (K i).Nonempty)
    (hcont : ∀ i s, ContinuousOn (G.loss i s) (univ.pi K))
    (hown : ∀ i s, ∀ a ∈ univ.pi K,
      ConvexOn ℝ (K i) (fun z ↦ G.loss i s (Function.update a i z))) :
    ∃ σ, G.IsBayesNashEquilibriumOn K σ := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  have : Fintype (Σ i, S i) := Fintype.ofFinite (Σ i, S i)
  have : DecidableEq (Σ i, S i) := Classical.decEq _
  let Γ := G.continuousAgentGame K
  have hΓ_cont : ∀ p : Σ i, S i, ContinuousOn (Γ.loss p) Γ.profiles := by
    intro ⟨i, t⟩
    have heq : (fun x : ∀ q : Σ j, S j, E q.1 ↦ Γ.loss ⟨i, t⟩ x) =
        fun x ↦ ∑ s : ∀ j, S j, (G.belief i t).real {s} *
          G.loss i (Function.update s i t)
            (Function.update (play (fun j t' ↦ x ⟨j, t'⟩) (Function.update s i t)) i
              (x ⟨i, t⟩)) := by
      funext x
      exact G.actionInterimLoss_eq_sum (fun j t' ↦ x ⟨j, t'⟩) i t (x ⟨i, t⟩)
    change ContinuousOn (fun x ↦ Γ.loss ⟨i, t⟩ x) Γ.profiles
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun s _ ↦ ?_
    refine continuousOn_const.mul ?_
    refine (hcont i (Function.update s i t)).comp ?_ fun x hx ↦ ?_
    · refine Continuous.continuousOn (continuous_pi fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj
        have hfn : (fun x : ∀ q : Σ k, S k, E q.1 ↦
            Function.update (play (fun k t' ↦ x ⟨k, t'⟩) (Function.update s j t)) j
              (x ⟨j, t⟩) j) = fun x ↦ x ⟨j, t⟩ := by
          funext x; exact Function.update_self _ _ _
        rw [hfn]; exact continuous_apply _
      · have hfn : (fun x : ∀ q : Σ k, S k, E q.1 ↦
            Function.update (play (fun k t' ↦ x ⟨k, t'⟩) (Function.update s i t)) i
              (x ⟨i, t⟩) j) = fun x ↦ x ⟨j, Function.update s i t j⟩ := by
          funext x
          rw [Function.update_of_ne hj]
          rfl
        rw [hfn]; exact continuous_apply _
    · intro j _
      have hx' := Γ.mem_profiles.mp hx
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hx' ⟨j, t⟩
      · rw [Function.update_of_ne hj]; exact hx' ⟨j, Function.update s i t j⟩
  have hΓ_own : ∀ x ∈ Γ.profiles, ∀ p : Σ i, S i,
      ConvexOn ℝ (Γ.strategies p) (fun z ↦ Γ.loss p (Game.deviate x p z)) := by
    intro x hx ⟨i, t⟩
    have h_eq : (fun z : E i ↦ Γ.loss ⟨i, t⟩ (Game.deviate x ⟨i, t⟩ z)) =
        fun z ↦ ∑ s : ∀ j, S j, (G.belief i t).real {s} *
          G.loss i (Function.update s i t)
            (Function.update (play (fun j t' ↦ x ⟨j, t'⟩) (Function.update s i t)) i z) := by
      funext z
      dsimp only [Γ, continuousAgentGame]
      rw [G.actionInterimLoss_eq_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 2
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self, Game.deviate_same]
      · have hneq : (⟨j, Function.update s i t j⟩ : Σ k, S k) ≠ ⟨i, t⟩ :=
          fun h ↦ hj (congrArg Sigma.fst h)
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact Game.deviate_of_ne x hneq z
    rw [h_eq]
    refine ⟨hconv i, fun a ha b hb c d hc hd hcd ↦ ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have ha_mem : play (fun j t' ↦ x ⟨j, t'⟩) (Function.update s i t) ∈ univ.pi K := by
      intro j _
      exact (Γ.mem_profiles.mp hx) ⟨j, _⟩
    have hcv := (hown i (Function.update s i t) _ ha_mem).2 ha hb hc hd hcd
    simp only [smul_eq_mul] at hcv ⊢
    have hnn : 0 ≤ (G.belief i t).real {s} := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hcv hnn]
  obtain ⟨x, hx, hne_x⟩ := Game.exists_isNashEquilibrium_of_convexOn Γ
    (fun p ↦ hconv p.1) (fun p ↦ hcomp p.1) (fun p ↦ hne p.1) hΓ_cont hΓ_own
  let σ : ∀ i, S i → E i := fun i t ↦ x ⟨i, t⟩
  refine ⟨σ, fun i t ↦ (Γ.mem_profiles.mp hx) ⟨i, t⟩, fun i ↦ measurable_of_countable _,
    ?_, fun i τ hτK _ t ↦ ?_⟩
  · intro i t b
    have := G.isMarkovKernel_belief i
    exact Integrable.of_finite
  · rw [G.interimLoss_update, ← G.actionInterimLoss_self]
    have hdev := hne_x ⟨i, t⟩ (τ t) (hτK t)
    dsimp only [Γ, continuousAgentGame] at hdev
    rw [Game.deviate_same] at hdev
    have h_rhs : G.actionInterimLoss (fun j t' ↦ Game.deviate x ⟨i, t⟩ (τ t) ⟨j, t'⟩) i t (τ t) =
        G.actionInterimLoss σ i t (τ t) := by
      rw [G.actionInterimLoss_eq_sum, G.actionInterimLoss_eq_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 2
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]
      · have hneq : (⟨j, Function.update s i t j⟩ : Σ k, S k) ≠ ⟨i, t⟩ :=
          fun h ↦ hj (congrArg Sigma.fst h)
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact Game.deviate_of_ne x hneq (τ t)
    exact hdev.trans_eq h_rhs

end ContinuousActions

section MixedFiniteActions

variable {ι : Type*} [Finite ι] [DecidableEq ι] {S A : ι → Type*}
  [∀ i, Finite (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
  [∀ i, Fintype (A i)]

/-- The *mixed extension* of a finite-action subjective Bayesian game: each player `i` of type `t`
selects a mixed action `m i t : A i → ℝ` (intended in `simplex (A i)`) and minimizes multilinear
expected loss under its subjective belief kernel. -/
noncomputable def mixedBayesianExtension [Fintype ι] (G : SubjectiveBayesianGame ι S A) :
    SubjectiveBayesianGame ι S (fun i ↦ A i → ℝ) where
  loss i s m := ∑ a : ∀ j, A j, (∏ j : ι, m j (a j)) * G.loss i s a
  belief := G.belief
  isMarkovKernel_belief := G.isMarkovKernel_belief

/-- Behavioral mixed strategy profile `σ : ∀ i, S i → A i → ℝ` is a *mixed Bayes–Nash
equilibrium* if every type plays a probability distribution in `simplex (A i)` and no type can
strictly lower its expected interim loss via any mixed or pure deviation. -/
def IsMixedBayesNashEquilibrium [Fintype ι] (G : SubjectiveBayesianGame ι S A)
    [∀ i, MeasurableSpace (A i → ℝ)] (σ : ∀ i, S i → A i → ℝ) : Prop :=
  G.mixedBayesianExtension.IsBayesNashEquilibriumOn (fun i ↦ simplex (A i)) σ

/-- **Bayesian Nash existence for finite-action Bayesian games (`10.05`, [harsanyi1968c]).**
Every finite-player, finite-type, finite-action Bayesian game admits a behavioral mixed
Bayes–Nash equilibrium `σ` in `simplex (A i)` for every type. This differs from [harsanyi1968c]
by allowing arbitrary subjective Markov belief kernels (not necessarily consistent with a common
prior) and minimizing losses. -/
@[main_result, cite harsanyi1968c "Bayesian equilibrium existence" (relation := adapted)]
theorem exists_isMixedBayesNashEquilibrium [Fintype ι] [∀ i, Nonempty (A i)]
    (G : SubjectiveBayesianGame ι S A) [∀ i, MeasurableSpace (A i → ℝ)] :
    ∃ σ, G.IsMixedBayesNashEquilibrium σ := by
  have hcont : ∀ i s, ContinuousOn (G.mixedBayesianExtension.loss i s)
      (univ.pi fun j ↦ simplex (A j)) := by
    intro i s
    refine Continuous.continuousOn ?_
    dsimp only [mixedBayesianExtension]
    refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
    refine (continuous_finsetProd Finset.univ fun j _ ↦ ?_).mul continuous_const
    exact (continuous_apply (a j)).comp (continuous_apply j)
  have hown : ∀ i s, ∀ m ∈ univ.pi (fun j ↦ simplex (A j)),
      ConvexOn ℝ (simplex (A i))
        (fun z ↦ G.mixedBayesianExtension.loss i s (Function.update m i z)) := by
    intro i s m _
    refine ⟨convex_simplex, fun z₁ hz₁ z₂ hz₂ c d hc hd hcd ↦ ?_⟩
    dsimp only [mixedBayesianExtension]
    have hsplit (z : A i → ℝ) :
        (∑ a : ∀ j, A j, (∏ j : ι, Function.update m i z j (a j)) * G.loss i s a) =
          ∑ a : ∀ j, A j, z (a i) *
            ((∏ j ∈ Finset.univ.erase i, m j (a j)) * G.loss i s a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update m i z j (a j))
        (Finset.mem_univ i), Function.update_self]
      have hprod : ∏ j ∈ Finset.univ.erase i, Function.update m i z j (a j) =
          ∏ j ∈ Finset.univ.erase i, m j (a j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod]
      ring
    rw [hsplit (c • z₁ + d • z₂), hsplit z₁, hsplit z₂, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact G.mixedBayesianExtension.exists_isBayesNashEquilibriumOn_of_convexOn
    (fun i ↦ simplex (A i)) (fun _ ↦ convex_simplex) (fun _ ↦ isCompact_simplex)
    (fun i ↦ ⟨simplexBarycenter (A i), simplexBarycenter_mem_simplex⟩) hcont hown

omit [Finite ι] in
/-- At a mixed Bayes–Nash equilibrium, no type of any player can improve by switching to any pure
action `b : A i` (embedded as `Pi.single b 1`). -/
theorem IsMixedBayesNashEquilibrium.le_pure [Fintype ι]
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    {G : SubjectiveBayesianGame ι S A} [∀ i, MeasurableSpace (A i → ℝ)]
    {σ : ∀ i, S i → A i → ℝ} (h : G.IsMixedBayesNashEquilibrium σ)
    (i : ι) (t : S i) (b : A i) :
    G.mixedBayesianExtension.interimLoss σ i t ≤
      G.mixedBayesianExtension.interimLoss
        (Function.update σ i (Function.update (σ i) t (Pi.single b 1))) i t := by
  refine h.2.2.2 i (Function.update (σ i) t (Pi.single b 1)) ?_ (measurable_of_countable _) t
  intro t'
  by_cases ht : t' = t
  · subst ht; simpa [Function.update_self] using single_mem_simplex b
  · simpa [Function.update_of_ne ht] using h.1 i t'

end MixedFiniteActions

end OptimizationDynamics.SubjectiveBayesianGame
