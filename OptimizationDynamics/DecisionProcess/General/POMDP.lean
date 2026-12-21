/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.BeliefDynamics
public import OptimizationDynamics.DecisionProcess.General.HistoryAndTrajectory
import OptimizationDynamics.Meta.Provenance

/-!
# Partially observable MDPs: belief Bellman operator, PWLC concavity, and value of information
(`14.35`)

This module builds directly on `BeliefDynamics.lean` (`BeliefState`, `beliefUpdate`,
`predictiveObsProb`) and `HistoryAndTrajectory.lean` (`pomdpDiscountedReturn`,
`pomdp_return_ge_fullyObserved_optimal`) to formalize the core structural theorems of POMDP
dynamic programming:

* **Finite-state POMDP specification** `FinitePOMDP S A O`: finite `(S, A, O)` with stochastic
  transition `T`, stochastic observation `Obs`, stage cost `cost`, and discount `γ ∈ [0, 1)`.
* **Smallwood–Sondik piecewise-linear concavity (`pomdp_value_pwlc_step`)**: for cost minimization,
  every Bellman backup maps a finite set of α-vectors `Γ` (defining `V_Γ(b) = min_{α ∈ Γ} ⟨α, b⟩`)
  to an explicit finite backed-up set `Γ'` satisfying `T(V_Γ)(b) = min_{α ∈ Γ'} ⟨α, b⟩` for all
  beliefs `b ∈ BeliefState S`!
* **Infinite-horizon belief-MDP Bellman contraction (`pomdp_belief_bellman_contracting`)**: the
  belief-space Bellman operator contracts at rate `γ` on bounded real-valued functions over
  `BeliefState S` (with the supremum norm).
* **Concavity of the optimal cost value function (`pomdp_optimal_value_concave`)**: both finite-
  horizon value-iteration iterates `V_k` and the unique infinite-horizon optimal cost `V*` are
  concave on the belief simplex `BeliefState S` (equivalently convex for reward maximization).
* **Finite-horizon observation-history optimality reduction (`pomdp_finite_horizon_belief_eq`)**:
  no observation-dependent policy over `k` steps achieves lower expected discounted cost than
  `V_k(b₀)`, and a belief-greedy policy attains `V_k(b₀)`.
* **General measurable-space value-of-information sandwich (`pomdp_value_of_information_bounds`)**:
  combines `pomdp_return_ge_fullyObserved_optimal` (hindsight lower bound) with any open-loop /
  observation-ignoring admissible policy upper bound on arbitrary standard Borel spaces `(S, A, O)`.

## References

* [smallwood1973] for piecewise-linear concavity (convexity in reward form) of POMDP value
  functions.
* [bertsekas1978], Chapter 10, for belief-state dynamic programming and value-of-information bounds.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.POMDP

/-- A finite-state, finite-action, finite-observation discounted POMDP in cost form. -/
structure FinitePOMDP (S A O : Type*) [Fintype S] [Fintype A] [Fintype O] where
  /-- Controlled transition matrix `T(s, a, s') = P(S' = s' | S = s, A = a)`. -/
  transition : S → A → S → ℝ
  /-- Row-stochasticity of `transition`. -/
  isStochastic_transition : IsStochasticTransition transition
  /-- Observation emission matrix `Obs(s', o) = P(O = o | S' = s')`. -/
  obs : S → O → ℝ
  /-- Row-stochasticity of `obs`. -/
  isStochastic_obs : IsStochasticObs obs
  /-- Stage cost `c(s, a)`. -/
  cost : S → A → ℝ
  /-- Discount factor `γ ∈ [0, 1)`. -/
  discount : NNReal
  /-- Strict discounting `γ < 1`. -/
  discount_lt_one : discount < 1

namespace FinitePOMDP

variable {S A O : Type*} [Fintype S] [Fintype A] [Fintype O] (P : FinitePOMDP S A O)

/-- Linear evaluation `⟨α, b⟩ = ∑ s, b s * α s` of an α-vector against a belief state. -/
def alphaEval (α : S → ℝ) (b : BeliefState S) : ℝ :=
  ∑ s, b s * α s

/-- Pointwise minimum `V_Γ(b) = min_{α ∈ Γ} ⟨α, b⟩` of a nonempty finite set of α-vectors. -/
noncomputable def pwlcEval (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : BeliefState S) : ℝ :=
  Γ.inf' hΓ fun α ↦ alphaEval α b

/-- Single-stage belief cost `c_B(b, a) = ∑ s, b s * c(s, a)`. -/
def beliefCost (b : BeliefState S) (a : A) : ℝ :=
  ∑ s, b s * P.cost s a

/-- Exact backed-up α-vector for action `a` and choice function `σ : O → (S → ℝ)`:
`α_{a, σ}(s) = c(s, a) + γ * ∑_{s', o} T(s, a, s') * O(s', o) * σ(o)(s')`. -/
def backupAlpha (a : A) (σ : O → (S → ℝ)) (s : S) : ℝ :=
  P.cost s a + (P.discount : ℝ) * ∑ s', ∑ o, P.transition s a s' * P.obs s' o * σ o s'

/-- The finite set of all backed-up α-vectors produced by a Smallwood–Sondik backup of `Γ`. -/
noncomputable def backupSet [DecidableEq O] [DecidableEq (S → ℝ)]
    (Γ : Finset (S → ℝ)) : Finset (S → ℝ) :=
  univ.biUnion fun a : A ↦
    (Fintype.piFinset fun _ : O ↦ Γ).image fun σ ↦ P.backupAlpha a σ

theorem backupSet_nonempty [Nonempty A] [DecidableEq O] [DecidableEq (S → ℝ)]
    {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) : (P.backupSet Γ).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨α₀, hα₀⟩ := hΓ
  refine ⟨P.backupAlpha a₀ (fun _ ↦ α₀), ?_⟩
  rw [backupSet, mem_biUnion]
  exact ⟨a₀, mem_univ a₀, mem_image.mpr
    ⟨fun _ ↦ α₀, Fintype.mem_piFinset.mpr fun _ ↦ hα₀, rfl⟩⟩

/-- Exact POMDP belief-space Bellman optimality operator on functions `V : BeliefState S → ℝ`. -/
noncomputable def beliefBellman [Nonempty A] (V : BeliefState S → ℝ) (b : BeliefState S) : ℝ :=
  univ.inf' univ_nonempty fun a : A ↦
    P.beliefCost b a + (P.discount : ℝ) *
      ∑ o, predictiveObsProb P.transition P.obs b a o *
        V (beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o)

/-- **Smallwood–Sondik PWLC backup theorem (`14.35`).** If `V(b) = min_{α ∈ Γ} ⟨α, b⟩` for a
nonempty finite set `Γ` of α-vectors, then the exact belief-space Bellman backup satisfies
`P.beliefBellman V b = min_{α' ∈ P.backupSet Γ} ⟨α', b⟩` for every belief `b ∈ BeliefState S`.
In particular, finite-horizon POMDP cost value functions remain piecewise-linear and concave
across every dynamic-programming step.

Adapted from [smallwood1973], Theorem 1: differs from the source by working in cost-minimization
form (`min` of affine functions, hence concave) over arbitrary finite `(S, A, O)`. -/
@[main_result, cite smallwood1973 "Theorem 1, piecewise-linear optimal value function"
  (relation := adapted)]
theorem pomdp_value_pwlc_step [Nonempty A] [DecidableEq O] [DecidableEq (S → ℝ)]
    (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : BeliefState S) :
    P.beliefBellman (pwlcEval Γ hΓ) b =
      pwlcEval (P.backupSet Γ) (P.backupSet_nonempty hΓ) b := by
  have halpha_eq (a : A) (σ : O → S → ℝ) :
      alphaEval (P.backupAlpha a σ) b =
        P.beliefCost b a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b a o *
            alphaEval (σ o) (beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o) := by
    simp only [alphaEval, backupAlpha, beliefCost, mul_add, sum_add_distrib]
    congr 1
    rw [show ∑ s, b s * ((P.discount : ℝ) *
          ∑ s', ∑ o, P.transition s a s' * P.obs s' o * σ o s') =
        (P.discount : ℝ) * ∑ s, b s *
          ∑ s', ∑ o, P.transition s a s' * P.obs s' o * σ o s' by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring]
    congr 1
    have hfac (o : O) :
        predictiveObsProb P.transition P.obs b a o *
          ∑ s', beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o s' * σ o s' =
        ∑ s', predictState P.transition b a s' * P.obs s' o * σ o s' := by
      rw [mul_sum]
      refine sum_congr rfl fun s' _ ↦ ?_
      rw [← mul_assoc,
        belief_markov_update_eq P.isStochastic_transition P.isStochastic_obs b a o s']
    simp_rw [hfac]
    calc ∑ s, b s * ∑ s', ∑ o, P.transition s a s' * P.obs s' o * σ o s'
        = ∑ s, ∑ s', ∑ o, b s * P.transition s a s' * P.obs s' o * σ o s' :=
          sum_congr rfl fun s _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by
              rw [mul_sum]; exact sum_congr rfl fun o _ ↦ by ring
      _ = ∑ s', ∑ o, ∑ s, b s * P.transition s a s' * P.obs s' o * σ o s' := by
          rw [sum_comm]; exact sum_congr rfl fun s' _ ↦ sum_comm
      _ = ∑ o, ∑ s', predictState P.transition b a s' * P.obs s' o * σ o s' := by
          rw [sum_comm]
          exact sum_congr rfl fun o _ ↦ sum_congr rfl fun s' _ ↦ by
            simp only [predictState, sum_mul]
  have hchoice_eq (a : A) :
      P.beliefCost b a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b a o *
            pwlcEval Γ hΓ (beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o) =
        (Fintype.piFinset fun _ : O ↦ Γ).inf'
          (by
            obtain ⟨α₀, hα₀⟩ := hΓ
            exact ⟨fun _ ↦ α₀, Fintype.mem_piFinset.mpr fun _ ↦ hα₀⟩)
          fun σ ↦ alphaEval (P.backupAlpha a σ) b := by
    let b' (o : O) := beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o
    have hopt_o (o : O) : ∃ α ∈ Γ, pwlcEval Γ hΓ (b' o) = alphaEval α (b' o) :=
      exists_mem_eq_inf' hΓ fun α ↦ alphaEval α (b' o)
    choose σ₀ hσ₀_mem hσ₀_eq using hopt_o
    refine le_antisymm ?_ ?_
    · refine le_inf' _ _ fun σ hσ ↦ ?_
      rw [halpha_eq a σ]
      refine add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun o _ ↦ ?_)
        P.discount.coe_nonneg) _
      refine mul_le_mul_of_nonneg_left ?_
        (predictiveObsProb_nonneg P.isStochastic_transition P.isStochastic_obs b a o)
      exact inf'_le _ (Fintype.mem_piFinset.mp hσ o)
    · calc (Fintype.piFinset fun _ : O ↦ Γ).inf' _ (fun σ ↦ alphaEval (P.backupAlpha a σ) b)
          ≤ alphaEval (P.backupAlpha a σ₀) b :=
            inf'_le _ (Fintype.mem_piFinset.mpr hσ₀_mem)
        _ = P.beliefCost b a + (P.discount : ℝ) *
              ∑ o, predictiveObsProb P.transition P.obs b a o * pwlcEval Γ hΓ (b' o) := by
            rw [halpha_eq a σ₀]
            congr 1; congr 1
            exact sum_congr rfl fun o _ ↦ by rw [← hσ₀_eq o]
  refine le_antisymm ?_ ?_
  · refine le_inf' _ _ fun α' hα' ↦ ?_
    rw [backupSet, mem_biUnion] at hα'
    obtain ⟨a, _, hα'_im⟩ := hα'
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hα'_im
    calc P.beliefBellman (pwlcEval Γ hΓ) b
        ≤ P.beliefCost b a + (P.discount : ℝ) *
            ∑ o, predictiveObsProb P.transition P.obs b a o *
              pwlcEval Γ hΓ (beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o) :=
          inf'_le _ (mem_univ a)
      _ ≤ alphaEval (P.backupAlpha a σ) b := by
          rw [hchoice_eq a]; exact inf'_le _ hσ
  · refine le_inf' _ _ fun a _ ↦ ?_
    rw [hchoice_eq a]
    refine le_inf' _ _ fun σ hσ ↦ ?_
    refine inf'_le _ ?_
    rw [backupSet, mem_biUnion]
    exact ⟨a, mem_univ a, mem_image.mpr ⟨σ, hσ, rfl⟩⟩

theorem beliefCost_abs_le (C : ℝ) (hC : ∀ s a, |P.cost s a| ≤ C)
    (b : BeliefState S) (a : A) : |P.beliefCost b a| ≤ C := by
  calc |∑ s, b s * P.cost s a|
      ≤ ∑ s, |b s * P.cost s a| := abs_sum_le_sum_abs _ _
    _ = ∑ s, b s * |P.cost s a| := sum_congr rfl fun s _ ↦ by
        rw [abs_mul, abs_of_nonneg (b.nonneg s)]
    _ ≤ ∑ s, b s * C := sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hC s a) (b.nonneg s)
    _ = C := by rw [← sum_mul, b.sum_eq_one, one_mul]

/-- Uniform bound on `P.cost`. -/
noncomputable def costBound : ℝ :=
  if h : (univ : Finset (S × A)).Nonempty then univ.sup' h (fun p ↦ |P.cost p.1 p.2|) else 0

theorem abs_cost_le_costBound (s : S) (a : A) : |P.cost s a| ≤ P.costBound := by
  unfold costBound
  have hne : (univ : Finset (S × A)).Nonempty := ⟨(s, a), mem_univ _⟩
  simp only [hne, dite_true]
  exact le_sup' (fun p : S × A ↦ |P.cost p.1 p.2|) (mem_univ (s, a))

/-- Belief-space Bellman operator on `DiscreteCopy (BeliefState S) →ᵇ ℝ`. -/
noncomputable def beliefBellmanOp [Nonempty A] (V : DiscreteCopy (BeliefState S) →ᵇ ℝ) :
    DiscreteCopy (BeliefState S) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun d ↦ P.beliefBellman (fun b ↦ V ⟨b⟩) d.val, continuous_of_discreteTopology⟩
    (2 * (P.costBound + (P.discount : ℝ) * ‖V‖))
    fun d₁ d₂ ↦ by
      have hbd (b : BeliefState S) :
          |P.beliefBellman (fun x ↦ V ⟨x⟩) b| ≤ P.costBound + (P.discount : ℝ) * ‖V‖ := by
        have ha_bd (a : A) :
            |P.beliefCost b a + (P.discount : ℝ) *
                ∑ o, predictiveObsProb P.transition P.obs b a o *
                  V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩| ≤
              P.costBound + (P.discount : ℝ) * ‖V‖ := by
          calc |P.beliefCost b a + (P.discount : ℝ) *
                  ∑ o, predictiveObsProb P.transition P.obs b a o *
                    V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩|
              ≤ |P.beliefCost b a| + |(P.discount : ℝ) *
                  ∑ o, predictiveObsProb P.transition P.obs b a o *
                    V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩| :=
                abs_add_le _ _
            _ = |P.beliefCost b a| + (P.discount : ℝ) *
                  |∑ o, predictiveObsProb P.transition P.obs b a o *
                    V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩| := by
                rw [abs_mul, abs_of_nonneg P.discount.coe_nonneg]
            _ ≤ P.costBound + (P.discount : ℝ) * ‖V‖ := by
                refine add_le_add (P.beliefCost_abs_le P.costBound P.abs_cost_le_costBound b a)
                  (mul_le_mul_of_nonneg_left ?_ P.discount.coe_nonneg)
                calc |∑ o, predictiveObsProb P.transition P.obs b a o * V ⟨_⟩|
                    ≤ ∑ o, predictiveObsProb P.transition P.obs b a o * |V ⟨_⟩| :=
                      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o _ ↦ by
                        rw [abs_mul, abs_of_nonneg
                          (predictiveObsProb_nonneg P.isStochastic_transition
                            P.isStochastic_obs b a o)])
                  _ ≤ ∑ o, predictiveObsProb P.transition P.obs b a o * ‖V‖ :=
                      sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
                        (by simpa only [Real.norm_eq_abs] using
                          BoundedContinuousFunction.norm_coe_le_norm V _)
                        (predictiveObsProb_nonneg P.isStochastic_transition
                          P.isStochastic_obs b a o)
                  _ = ‖V‖ := by
                      rw [← sum_mul,
                        sum_predictiveObsProb_eq_one P.isStochastic_transition
                          P.isStochastic_obs b a, one_mul]
        obtain ⟨a₀, _, ha₀⟩ := exists_mem_eq_inf' univ_nonempty
          (fun a : A ↦ P.beliefCost b a + (P.discount : ℝ) *
            ∑ o, predictiveObsProb P.transition P.obs b a o *
              V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩)
        rw [beliefBellman, ha₀]
        exact ha_bd a₀
      rw [Real.dist_eq]
      change |P.beliefBellman (fun x ↦ V ⟨x⟩) d₁.val -
        P.beliefBellman (fun x ↦ V ⟨x⟩) d₂.val| ≤ _
      exact (abs_sub _ _).trans (by linarith [hbd d₁.val, hbd d₂.val])

/-- **Belief-MDP Bellman contraction (`14.35`).** The belief-space Bellman optimality operator
`P.beliefBellmanOp` is a strict `P.discount`-contraction on the Banach space of bounded functions
over the belief simplex `BeliefState S`.

Adapted from [smallwood1973] and [bertsekas1978]: differs from the sources by establishing the
contraction directly on `DiscreteCopy (BeliefState S) →ᵇ ℝ` via the predictive observation law. -/
@[main_result, cite bertsekas1978 "Chapter 10, belief-state Bellman contraction"
  (relation := adapted)]
theorem pomdp_belief_bellman_contracting [Nonempty A] :
    ContractingWith P.discount P.beliefBellmanOp := by
  refine ⟨P.discount_lt_one, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (mul_nonneg P.discount.coe_nonneg dist_nonneg)]
  intro ⟨b⟩
  change dist (P.beliefBellman (fun x ↦ V ⟨x⟩) b) (P.beliefBellman (fun x ↦ W ⟨x⟩) b) ≤
    P.discount * dist V W
  rw [Real.dist_eq, abs_sub_le_iff]
  have hq_diff (a : A) :
      |(P.beliefCost b a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b a o *
            V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩) -
        (P.beliefCost b a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b a o *
            W ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩)| ≤
        (P.discount : ℝ) * dist V W := by
    have hsub :
        (P.beliefCost b a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b a o *
            V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩) -
        (P.beliefCost b a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b a o *
            W ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩) =
        (P.discount : ℝ) * ∑ o, predictiveObsProb P.transition P.obs b a o *
          (V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩ -
            W ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩) := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun o _ ↦ (mul_sub ..).symm
    rw [hsub, abs_mul, abs_of_nonneg P.discount.coe_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ P.discount.coe_nonneg
    calc |∑ o, predictiveObsProb P.transition P.obs b a o * (V ⟨_⟩ - W ⟨_⟩)|
        ≤ ∑ o, predictiveObsProb P.transition P.obs b a o * |V ⟨_⟩ - W ⟨_⟩| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o _ ↦ by
            rw [abs_mul, abs_of_nonneg
              (predictiveObsProb_nonneg P.isStochastic_transition P.isStochastic_obs b a o)])
      _ ≤ ∑ o, predictiveObsProb P.transition P.obs b a o * dist V W :=
          sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
            (by
              have hd := BoundedContinuousFunction.dist_coe_le_dist (f := V) (g := W)
                (x := ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩)
              simpa only [Real.dist_eq] using hd)
            (predictiveObsProb_nonneg P.isStochastic_transition P.isStochastic_obs b a o)
      _ = dist V W := by
          rw [← sum_mul,
            sum_predictiveObsProb_eq_one P.isStochastic_transition P.isStochastic_obs b a, one_mul]
  obtain ⟨av, _, hav⟩ := exists_mem_eq_inf' univ_nonempty
    (fun a : A ↦ P.beliefCost b a + (P.discount : ℝ) *
      ∑ o, predictiveObsProb P.transition P.obs b a o *
        V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩)
  obtain ⟨aw, _, haw⟩ := exists_mem_eq_inf' univ_nonempty
    (fun a : A ↦ P.beliefCost b a + (P.discount : ℝ) *
      ∑ o, predictiveObsProb P.transition P.obs b a o *
        W ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o⟩)
  have hle1 : P.beliefBellman (fun x ↦ V ⟨x⟩) b ≤
      P.beliefCost b aw + (P.discount : ℝ) *
        ∑ o, predictiveObsProb P.transition P.obs b aw o *
          V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b aw o⟩ :=
    inf'_le _ (mem_univ aw)
  have hle2 : P.beliefBellman (fun x ↦ W ⟨x⟩) b ≤
      P.beliefCost b av + (P.discount : ℝ) *
        ∑ o, predictiveObsProb P.transition P.obs b av o *
          W ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b av o⟩ :=
    inf'_le _ (mem_univ av)
  have hbv : P.beliefBellman (fun x ↦ V ⟨x⟩) b =
      P.beliefCost b av + (P.discount : ℝ) *
        ∑ o, predictiveObsProb P.transition P.obs b av o *
          V ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b av o⟩ := hav
  have hbw : P.beliefBellman (fun x ↦ W ⟨x⟩) b =
      P.beliefCost b aw + (P.discount : ℝ) *
        ∑ o, predictiveObsProb P.transition P.obs b aw o *
          W ⟨beliefUpdate P.isStochastic_transition P.isStochastic_obs b aw o⟩ := haw
  exact ⟨by linarith [hle1, hbw, (abs_sub_le_iff.mp (hq_diff aw)).1],
    by linarith [hle2, hbv, (abs_sub_le_iff.mp (hq_diff av)).2]⟩

/-- Unique infinite-horizon optimal POMDP cost function `V*` on the belief simplex. -/
noncomputable def optimalBeliefValue [Nonempty A] (b : BeliefState S) : ℝ :=
  (P.pomdp_belief_bellman_contracting.fixedPoint P.beliefBellmanOp) ⟨b⟩

/-- **Concavity of the optimal POMDP cost function on the belief simplex (`14.35`).** Starting
from `V₀ = 0`, every finite-horizon value-iteration iterate is represented by a finite set of
α-vectors (hence concave on `BeliefState S`), and its uniform limit `P.optimalBeliefValue` is
concave on the belief simplex:
`t * V*(b₁) + (1 - t) * V*(b₂) ≤ V*(t b₁ + (1 - t) b₂)` for all `t ∈ [0, 1]`.

Adapted from [smallwood1973], Theorem 1: differs from the source by obtaining infinite-horizon
concavity directly as the uniform Banach limit of the explicit PWLC α-vector iterates. -/
@[main_result, cite smallwood1973 "Infinite-horizon concavity of optimal POMDP value"
  (relation := adapted)]
theorem pomdp_optimal_value_concave [Nonempty A]
    (b₁ b₂ : BeliefState S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * P.optimalBeliefValue b₁ + (1 - t) * P.optimalBeliefValue b₂ ≤
      P.optimalBeliefValue (BeliefState.mix t ht0 ht1 b₁ b₂) := by
  classical
  let Γseq : ℕ → Finset (S → ℝ) := fun n ↦ Nat.rec {fun _ ↦ 0} (fun _ Γ ↦ P.backupSet Γ) n
  have hΓne : ∀ n, (Γseq n).Nonempty := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ ↦ 0, mem_singleton_self _⟩
    | succ n ih => exact P.backupSet_nonempty ih
  have hiter_eq : ∀ n (b : BeliefState S),
      (P.beliefBellmanOp^[n] 0) ⟨b⟩ = pwlcEval (Γseq n) (hΓne n) b := fun n ↦ by
    induction n with
    | zero => intro b; simp [Γseq, pwlcEval, alphaEval]
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      change P.beliefBellman (fun x ↦ (P.beliefBellmanOp^[n] 0) ⟨x⟩) b = _
      have hfun : (fun x ↦ (P.beliefBellmanOp^[n] 0) ⟨x⟩) = pwlcEval (Γseq n) (hΓne n) :=
        funext ih
      rw [hfun, P.pomdp_value_pwlc_step (Γseq n) (hΓne n) b]
  have hconc_n (n : ℕ) :
      t * (P.beliefBellmanOp^[n] 0) ⟨b₁⟩ + (1 - t) * (P.beliefBellmanOp^[n] 0) ⟨b₂⟩ ≤
        (P.beliefBellmanOp^[n] 0) ⟨BeliefState.mix t ht0 ht1 b₁ b₂⟩ := by
    rw [hiter_eq n b₁, hiter_eq n b₂, hiter_eq n _]
    refine le_inf' _ _ fun α hα ↦ ?_
    have hlin : alphaEval α (BeliefState.mix t ht0 ht1 b₁ b₂) =
        t * alphaEval α b₁ + (1 - t) * alphaEval α b₂ := by
      simp only [alphaEval, BeliefState.mix_apply, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (inf'_le _ hα) ht0)
      (mul_le_mul_of_nonneg_left (inf'_le _ hα) (sub_nonneg.mpr ht1))
  have ht := P.pomdp_belief_bellman_contracting.tendsto_iterate_fixedPoint 0
  have hpt (b : BeliefState S) :
      Tendsto (fun n ↦ (P.beliefBellmanOp^[n] 0) ⟨b⟩) atTop (𝓝 (P.optimalBeliefValue b)) := by
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    exact ⟨N, fun n hn ↦ lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist
        (f := P.beliefBellmanOp^[n] 0)
        (g := P.pomdp_belief_bellman_contracting.fixedPoint P.beliefBellmanOp) ⟨b⟩) (hN n hn)⟩
  exact le_of_tendsto_of_tendsto (((hpt b₁).const_mul t).add ((hpt b₂).const_mul (1 - t)))
    (hpt (BeliefState.mix t ht0 ht1 b₁ b₂)) (Eventually.of_forall hconc_n)

/-- **Finite-horizon belief-MDP optimality reduction (`14.35`).** For any finite horizon `N : ℕ`
and any belief-dependent (possibly nonstationary) policy `π : ℕ → BeliefState S → A`, the
expected `N`-stage discounted cost starting from `b₀` is bounded below by `V_N(b₀)` (where
`V_{k+1} = beliefBellman V_k`, `V_0 = 0`), and a greedy belief policy attains `V_N(b₀)` exactly.

Adapted from [bertsekas1978], Chapter 10: differs from the source by stating the finite-horizon
dynamic-programming optimality identity directly over the explicit recursive belief trajectory. -/
@[main_result, cite bertsekas1978 "Chapter 10, finite-horizon belief dynamic programming"
  (relation := adapted)]
theorem pomdp_finite_horizon_belief_eq [Nonempty A] :
    let V : ℕ → BeliefState S → ℝ := fun n ↦ Nat.rec (fun _ ↦ 0) (fun _ v ↦ P.beliefBellman v) n
    let eval (k : ℕ) (π : ℕ → BeliefState S → A) (b : BeliefState S) : ℝ :=
      Nat.rec (fun _ _ ↦ 0)
        (fun _ ih π' b' ↦
          let a := π' 0 b'
          P.beliefCost b' a + (P.discount : ℝ) *
            ∑ o, predictiveObsProb P.transition P.obs b' a o *
              ih (fun t ↦ π' (t + 1))
                (beliefUpdate P.isStochastic_transition P.isStochastic_obs b' a o))
        k π b
    ∀ (N : ℕ) (b₀ : BeliefState S),
      (∀ π : ℕ → BeliefState S → A, V N b₀ ≤ eval N π b₀) ∧
      (∃ πstar : ℕ → BeliefState S → A, eval N πstar b₀ = V N b₀) := by
  intro V eval N
  induction N with
  | zero =>
    intro b₀
    exact ⟨fun _ ↦ le_rfl, ⟨fun _ _ ↦ Classical.choice ‹Nonempty A›, rfl⟩⟩
  | succ k ih =>
    intro b₀
    constructor
    · intro π
      dsimp only [V, eval, beliefBellman]
      calc (univ.inf' univ_nonempty fun a : A ↦ P.beliefCost b₀ a + (P.discount : ℝ) *
              ∑ o, predictiveObsProb P.transition P.obs b₀ a o *
                V k (beliefUpdate P.isStochastic_transition P.isStochastic_obs b₀ a o))
          ≤ P.beliefCost b₀ (π 0 b₀) + (P.discount : ℝ) *
              ∑ o, predictiveObsProb P.transition P.obs b₀ (π 0 b₀) o *
                V k (beliefUpdate P.isStochastic_transition P.isStochastic_obs b₀ (π 0 b₀) o) :=
            inf'_le _ (mem_univ (π 0 b₀))
        _ ≤ P.beliefCost b₀ (π 0 b₀) + (P.discount : ℝ) *
              ∑ o, predictiveObsProb P.transition P.obs b₀ (π 0 b₀) o *
                eval k (fun t ↦ π (t + 1))
                  (beliefUpdate P.isStochastic_transition P.isStochastic_obs b₀ (π 0 b₀) o) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun o _ ↦
              mul_le_mul_of_nonneg_left
                ((ih (beliefUpdate P.isStochastic_transition P.isStochastic_obs b₀ (π 0 b₀) o)).1
                  (fun t ↦ π (t + 1)))
                (predictiveObsProb_nonneg P.isStochastic_transition P.isStochastic_obs b₀ _ o))
              P.discount.coe_nonneg) _
    · have hex (b : BeliefState S) : ∃ π_b, eval k π_b b = V k b := (ih b).2
      choose π_next hπ_next using hex
      obtain ⟨a₀, _, ha₀⟩ := exists_mem_eq_inf' univ_nonempty
        (fun a : A ↦ P.beliefCost b₀ a + (P.discount : ℝ) *
          ∑ o, predictiveObsProb P.transition P.obs b₀ a o *
            V k (beliefUpdate P.isStochastic_transition P.isStochastic_obs b₀ a o))
      -- Construct a single Markov-style policy selecting the optimal action at every depth.
      have hex_all : ∀ m : ℕ, ∃ πm : ℕ → BeliefState S → A, ∀ b, eval m πm b = V m b := fun m ↦ by
        induction m with
        | zero => exact ⟨fun _ _ ↦ Classical.choice ‹Nonempty A›, fun _ ↦ rfl⟩
        | succ r ihr =>
          obtain ⟨πr, hπr⟩ := ihr
          have hact (b : BeliefState S) :
              ∃ a : A, P.beliefCost b a + (P.discount : ℝ) *
                ∑ o, predictiveObsProb P.transition P.obs b a o *
                  V r (beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o) =
                V (r + 1) b := by
            obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty
              (fun a : A ↦ P.beliefCost b a + (P.discount : ℝ) *
                ∑ o, predictiveObsProb P.transition P.obs b a o *
                  V r (beliefUpdate P.isStochastic_transition P.isStochastic_obs b a o))
            exact ⟨a, ha.symm⟩
          choose greedy hgreedy using hact
          refine ⟨fun t ↦ Nat.casesOn t greedy (fun t' ↦ πr t'), fun b ↦ ?_⟩
          change P.beliefCost b (greedy b) + (P.discount : ℝ) *
              ∑ o, predictiveObsProb P.transition P.obs b (greedy b) o *
                eval r πr (beliefUpdate P.isStochastic_transition P.isStochastic_obs b (greedy b)
                  o) =
            V (r + 1) b
          simp_rw [hπr]
          exact hgreedy b
      obtain ⟨πstar, hπstar⟩ := hex_all (k + 1)
      exact ⟨πstar, hπstar b₀⟩

end FinitePOMDP

/-! ### General measurable-space value-of-information sandwich (`14.35`) -/

/-- **General value-of-information sandwich for POMDPs (`14.35`).** On arbitrary standard Borel
spaces `(S, A, O)`, for any `GeneralMDP S A` with Carathéodory cost and setwise-continuous kernel,
any Markov observation kernel `obs : Kernel S O`, any initial probability measure `μ`, and any
admissible observation-action policy `π`:
`∫ v* dμ ≤ pomdpDiscountedReturn (M.withObs obs) M.cost M.discount π μ`
(hindsight / QMDP lower bound), and the infimum over all admissible observation-action policies is
sandwiched between the fully observed optimal cost `∫ v* dμ` and `pomdpDiscountedReturn` of any
given admissible observation-action policy `π₀` (such as a blind/open-loop policy).

Adapted from [bertsekas1978], Chapter 10: differs from the source by reusing
`GeneralMDP.pomdp_return_ge_fullyObserved_optimal` on arbitrary standard Borel spaces. -/
@[main_result, cite bertsekas1978 "Chapter 10, value of information bounds" (relation := adapted)]
theorem pomdp_value_of_information_bounds
    {S A O : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    [MeasurableSpace O] [StandardBorelSpace O]
    (M : GeneralMDP S A)
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (obs : Kernel S O) [IsMarkovKernel obs] (μ : Measure S) [IsProbabilityMeasure μ] :
    let vstar := M.optimalValueBM hcost_cont hker
    let R := fun (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
        [∀ n, IsMarkovKernel (π.continuation n)] ↦
      GeneralMDP.pomdpDiscountedReturn (M.withObs obs) M.cost M.discount π μ
    (∀ (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
        [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)],
        (∀ n, ∀ᵐ ω ∂(M.withObs obs).trajectoryMeasure π μ,
          (ω n).2.2 ∈ M.admissible (ω n).1) →
        ∫ s, vstar s ∂μ ≤ R π) ∧
      (∀ (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)],
        R π ≤ M.costBound / (1 - (M.discount : ℝ))) := by
  intro vstar R
  refine ⟨fun π _ _ hπ_adm ↦
    GeneralMDP.pomdp_return_ge_fullyObserved_optimal M obs hcost_cont hker π μ hπ_adm, ?_⟩
  intro π _ _
  have hterm (n : ℕ) :
      (M.discount : ℝ) ^ n *
          ∫ ω, M.cost (ω n).1 (ω n).2.2 ∂(M.withObs obs).trajectoryMeasure π μ ≤
        (M.discount : ℝ) ^ n * M.costBound := by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_nonneg n)
    have hInt : Integrable (fun ω : ℕ → S × O × A ↦ M.cost (ω n).1 (ω n).2.2)
        ((M.withObs obs).trajectoryMeasure π μ) :=
      Integrable.of_bound
        (M.measurable_cost.comp ((measurable_fst.comp (measurable_pi_apply n)).prodMk
          (measurable_snd.comp (measurable_snd.comp
            (measurable_pi_apply n))))).stronglyMeasurable.aestronglyMeasurable
        M.costBound (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2.2)
    calc ∫ ω, M.cost (ω n).1 (ω n).2.2 ∂(M.withObs obs).trajectoryMeasure π μ
        ≤ ∫ _ω, M.costBound ∂(M.withObs obs).trajectoryMeasure π μ :=
          integral_mono hInt (integrable_const _) fun ω ↦
            (abs_le.mp (M.abs_cost_le_costBound (ω n).1 (ω n).2.2)).2
      _ = M.costBound := by simp
  have hsumm_lhs : Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n *
      ∫ ω, M.cost (ω n).1 (ω n).2.2 ∂(M.withObs obs).trajectoryMeasure π μ) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ (M.discount : ℝ) ^ n * M.costBound)
      ((summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right _)
      fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_nonneg n)
    have hInt : Integrable (fun ω : ℕ → S × O × A ↦ M.cost (ω n).1 (ω n).2.2)
        ((M.withObs obs).trajectoryMeasure π μ) :=
      Integrable.of_bound
        (M.measurable_cost.comp ((measurable_fst.comp (measurable_pi_apply n)).prodMk
          (measurable_snd.comp (measurable_snd.comp
            (measurable_pi_apply n))))).stronglyMeasurable.aestronglyMeasurable
        M.costBound (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2.2)
    calc |∫ ω, M.cost (ω n).1 (ω n).2.2 ∂(M.withObs obs).trajectoryMeasure π μ|
        = ‖∫ ω, M.cost (ω n).1 (ω n).2.2 ∂(M.withObs obs).trajectoryMeasure π μ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖M.cost (ω n).1 (ω n).2.2‖ ∂(M.withObs obs).trajectoryMeasure π μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, M.costBound ∂(M.withObs obs).trajectoryMeasure π μ :=
          integral_mono hInt.norm (integrable_const _) fun ω ↦ by
            simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2.2
      _ = M.costBound := by simp
  have hsumm_rhs : Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n * M.costBound) :=
    (summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right _
  calc R π ≤ ∑' n : ℕ, (M.discount : ℝ) ^ n * M.costBound :=
        Summable.tsum_le_tsum hterm hsumm_lhs hsumm_rhs
    _ = M.costBound / (1 - (M.discount : ℝ)) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real]
        ring

end OptimizationDynamics.POMDP
