/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.StateDependent
public import OptimizationDynamics.DecisionProcess.Finite.PolicyGradient
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.DecisionProcess.Finite.Optimality
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Fink's stationary equilibrium theorem

Finite state and player sets, nonempty finite state-dependent actions, arbitrary real costs,
and player-specific discounts below one suffice for stationary Markov-perfect equilibrium.

The Bellman resolvent constructs continuous policy values. The one-step action values averaged
over opponents are then continuous on the compact convex product of simplices. Kakutani
applies to the product of their linear-minimizer faces: values are nonempty by finite action
minima, convex by linearity, and the graph is closed by the proved continuity. Its fixed point
satisfies every player's Bellman inequalities, hence no stationary policy deviation improves
any initial state. No candidate equilibrium, optimality certificate, or coverage is supplied.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.FiniteStateMarkovGame

variable {I S : Type*} {A : S → I → Type*} [Fintype S] [Fintype I] [DecidableEq I]
  [∀ s i, Fintype (A s i)] (G : FiniteStateMarkovGame I S A)

/-- Real coordinates for every player's state-dependent action distribution. -/
abbrev PolicyWeights := (i : I) → (s : S) → A s i → ℝ

/-- The compact convex product of all state-player action simplices. -/
def policySimplex : Set (PolicyWeights (S := S) (A := A)) :=
  Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ simplex _

/-- Normalized coordinates interpreted as actual stationary randomized policies. -/
def policyProfileOfWeights {w : PolicyWeights (S := S) (A := A)} (hw : w ∈ policySimplex) :
    PolicyProfile (S := S) (A := A) :=
  fun i s ↦ ⟨w i s, hw i (mem_univ _) s (mem_univ _)⟩

/-- Polynomial joint action weights from independent real policy coordinates. -/
noncomputable def ambientJoint (w : PolicyWeights (S := S) (A := A)) :
    (s : S) → ((i : I) → A s i) → ℝ := fun s a ↦ ∏ i, w i s (a i)

omit [Fintype S] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem continuous_ambientJoint : Continuous (ambientJoint (S := S) (A := A)) := by
  unfold ambientJoint
  fun_prop

/-- Each player's resolvent value extended to real policy coordinates. -/
noncomputable def ambientPlayerValue (w : PolicyWeights (S := S) (A := A)) (i : I) : S → ℝ :=
  (G.playerMDP i).ambientPolicyValue (ambientJoint w)

theorem ambientPlayerValue_eq {w : PolicyWeights (S := S) (A := A)} (hw : w ∈ policySimplex)
    (i : I) : G.ambientPlayerValue w i = G.playerValue (policyProfileOfWeights hw) i :=
  (G.playerMDP i).ambientPolicyValue_eq_policyValue (jointPolicy (policyProfileOfWeights hw))

/-- Continuity of policy values follows from the constructed invertible Bellman resolvent. -/
theorem continuousOn_ambientPlayerValue (i : I) :
    ContinuousOn (fun w ↦ G.ambientPlayerValue w i) policySimplex := by
  intro w hw
  exact (((G.playerMDP i).hasFDerivAt_ambientPolicyValue
    (jointPolicy (policyProfileOfWeights hw))).continuousAt.comp
    continuous_ambientJoint.continuousAt).continuousWithinAt

/-- Each pure unilateral one-step deviation against the current continuation values. -/
noncomputable def ambientActionValue (w : PolicyWeights (S := S) (A := A))
    (i : I) (s : S) (a : A s i) : ℝ := by
  classical
  exact Game.lossVector (fun _ ab ↦
    (G.playerMDP i).actionValue (G.ambientPlayerValue w i) s ab) i (fun j ↦ w j s) a

/-- Expected one-step deviations are continuous on the actual policy simplex. -/
theorem continuousOn_ambientActionValue (i : I) (s : S) (a : A s i) :
    ContinuousOn (fun w ↦ G.ambientActionValue w i s a) policySimplex := by
  classical
  simp_rw [ambientActionValue, Game.lossVector_eq_sum, FiniteMDP.actionValue,
    FiniteProbability.expectation]
  have hV := G.continuousOn_ambientPlayerValue i
  fun_prop

theorem ambientActionValue_eq {w : PolicyWeights (S := S) (A := A)} (hw : w ∈ policySimplex)
    (i : I) (s : S) (a : A s i) : G.ambientActionValue w i s a =
      (G.bestResponseMDP (policyProfileOfWeights hw) i).actionValue
        (G.playerValue (policyProfileOfWeights hw) i) s a := by
  classical
  rw [G.actionValue_bestResponseMDP]
  change Game.expectedLoss (fun _ ab ↦
      (G.playerMDP i).actionValue (G.ambientPlayerValue w i) s ab) i
      (Game.deviate (fun j ↦ w j s) i (Pi.single a 1)) =
    Game.expectedLoss (fun _ ab ↦
      (G.playerMDP i).actionValue (G.playerValue (policyProfileOfWeights hw) i) s ab) i
      (Game.deviate (fun j ↦ w j s) i (Pi.single a 1))
  rw [G.ambientPlayerValue_eq hw]

/-- **Fink's stationary equilibrium theorem** for finite state-dependent actions and
player-specific discounts below one. This differs from [fink1964], Theorem 2, by expressing
equilibrium as absence of every unilateral stationary policy improvement at every initial state.
The Bellman comparison proves this from the fixed point's one-stage optimality inequalities. -/
@[main_result, cite fink1964 "Theorem 2" (relation := adapted)]
theorem exists_isMarkovPerfect [∀ s i, Nonempty (A s i)] :
    ∃ π : PolicyProfile (S := S) (A := A), G.IsMarkovPerfect π := by
  classical
  let D := policySimplex (S := S) (A := A)
  have hconv : Convex ℝ D := convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_simplex
  have hcomp : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_simplex
  have hne : D.Nonempty :=
    ⟨fun i s ↦ simplexBarycenter (A s i), fun _ _ _ _ ↦ simplexBarycenter_mem_simplex⟩
  let R : PolicyWeights (S := S) (A := A) → Set (PolicyWeights (S := S) (A := A)) :=
    fun x ↦ {y | y ∈ D ∧ ∀ i s a,
      FiniteProbability.expectation (y i s) (G.ambientActionValue x i s) ≤
        G.ambientActionValue x i s a}
  have hQ (i : I) (s : S) (a : A s i) :
      Continuous fun p : D × PolicyWeights (S := S) (A := A) ↦
        G.ambientActionValue p.1 i s a :=
    (G.continuousOn_ambientActionValue i s a).domRestrict.comp continuous_fst
  have hgraph : IsClosed {p : D × PolicyWeights (S := S) (A := A) | p.2 ∈ R p.1} := by
    change IsClosed {p : D × PolicyWeights (S := S) (A := A) |
      p.2 ∈ D ∧ ∀ i s a, (∑ b, p.2 i s b * G.ambientActionValue p.1 i s b) ≤
        G.ambientActionValue p.1 i s a}
    apply (hcomp.isClosed.preimage continuous_snd).inter
    change IsClosed {p : D × PolicyWeights (S := S) (A := A) |
      ∀ i s a, (∑ b, p.2 i s b * G.ambientActionValue p.1 i s b) ≤
        G.ambientActionValue p.1 i s a}
    simp only [ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ ?_
    exact isClosed_le (continuous_finsetSum _ fun b _ ↦
      (by fun_prop : Continuous fun p : D × PolicyWeights (S := S) (A := A) ↦ p.2 i s b).mul
        (hQ i s b)) (hQ i s a)
  have hvalues : ∀ x ∈ D, Convex ℝ (R x) := by
    intro x _ y hy z hz a b ha hb hab
    refine ⟨hconv hy.1 hz.1 ha hb hab, fun i s c ↦ ?_⟩
    change (∑ d, (a * y i s d + b * z i s d) * G.ambientActionValue x i s d) ≤ _
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    calc
      a * (∑ d, y i s d * G.ambientActionValue x i s d) +
          b * (∑ d, z i s d * G.ambientActionValue x i s d) ≤
          a * G.ambientActionValue x i s c + b * G.ambientActionValue x i s c :=
        add_le_add (mul_le_mul_of_nonneg_left (hy.2 i s c) ha)
          (mul_le_mul_of_nonneg_left (hz.2 i s c) hb)
      _ = G.ambientActionValue x i s c := by rw [← add_mul, hab, one_mul]
  have hnonempty : ∀ x ∈ D, (R x).Nonempty := by
    intro x _
    have hex : ∀ i s, ∃ a : A s i, ∀ b, G.ambientActionValue x i s a ≤
        G.ambientActionValue x i s b := by
      intro i s
      obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty (G.ambientActionValue x i s)
      exact ⟨a, fun b ↦ by rw [← ha]; exact inf'_le _ (mem_univ b)⟩
    choose a ha using hex
    let y : PolicyWeights (S := S) (A := A) := fun i s ↦ Pi.single (a i s) 1
    refine ⟨y, fun i _ s _ ↦ OptimizationDynamics.single_mem_simplex (a i s), fun i s b ↦ ?_⟩
    simpa [FiniteProbability.expectation, y, Pi.single_apply] using ha i s b
  obtain ⟨x, hx, hRx⟩ := kakutani_fixedPoint hconv hcomp hne hgraph
    (fun _ _ _ hy ↦ hy.1) hvalues hnonempty
  let π := policyProfileOfWeights hx
  have hfixed (i : I) (s : S) :
      FiniteProbability.expectation (x i s) (G.ambientActionValue x i s) =
        G.playerValue π i s := by
    change (∑ a, x i s a * G.ambientActionValue x i s a) = _
    simp_rw [G.ambientActionValue_eq hx]
    change (G.bestResponseMDP π i).policyOperator (π i) (G.playerValue π i) s = _
    rw [G.policyOperator_bestResponseMDP, Game.deviate_self]
    exact congrFun ((G.playerMDP i).policyValue_fixed (jointPolicy π)) s
  refine ⟨π, fun i σ ↦ ?_⟩
  rw [G.playerValue_deviate]
  apply (G.bestResponseMDP π i).le_policyValue_of_subsolution
  calc
    G.playerValue π i ≤ (G.bestResponseMDP π i).bellmanOperator (G.playerValue π i) := by
      intro s
      apply (G.bestResponseMDP π i).le_bellmanOperator
      intro a
      rw [← G.ambientActionValue_eq hx, ← hfixed i s]
      exact hRx.2 i s a
    _ ≤ (G.bestResponseMDP π i).policyOperator σ (G.playerValue π i) :=
      (G.bestResponseMDP π i).bellmanOperator_le_policyOperator σ _

/-- The coupled best-response Bellman equations have an actual common stationary solution. -/
@[main_result, folklore]
theorem exists_coupled_bellman_best_response [∀ s i, Nonempty (A s i)] :
    ∃ π : PolicyProfile (S := S) (A := A),
      ∀ i, G.playerValue π i = (G.bestResponseMDP π i).optimalValue := by
  obtain ⟨π, hπ⟩ := G.exists_isMarkovPerfect
  exact ⟨π, (G.isMarkovPerfect_iff_bellman_best_response π).mp hπ⟩

end OptimizationDynamics.FiniteStateMarkovGame
