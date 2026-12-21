/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.HistoryAndTrajectory

/-!
# Tests for history policies, stationary sufficiency, and trajectories (`14.06`–`14.08`)

Exercises `HistoryAndTrajectory.lean` on concrete `Bool` controlled processes (exact equality of
Ionescu–Tulcea prefix law with recursive `compProd`, exact Markov semigroup iterate equality, and
`#print axioms` on all 6 new `@[main_result]` declarations).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Preorder
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMDPHistory

open OptimizationDynamics OptimizationDynamics.GeneralMDP

/-- Binary flip MDP on `Bool` with action-independent cost `c(s, a) = 0`. -/
noncomputable def boolFlipMDP : GeneralMDP Bool Bool :=
  GeneralMDP.ofCompactAction
    { transition := Kernel.deterministic (fun p : Bool × Bool ↦ !p.1) (measurable_of_countable _)
      isMarkov_transition := inferInstance }
    (fun _ _ ↦ 0)
    measurable_const
    ⟨0, fun _ _ ↦ by simp⟩
    ⟨1 / 2, by norm_num⟩
    (by change (1 / 2 : ℝ) < 1; norm_num)

/-- Exact prefix equality on `boolFlipMDP` for horizon `n = 2`. -/
theorem boolFlipMDP_prefix_eq :
    (boolFlipMDP.stateActionTrajectoryMeasure
      (stationaryPolicy (Kernel.deterministic (fun s : Bool ↦ s) (measurable_of_countable _)))
      (Measure.dirac false)).map (frestrictLe 2) =
    boolFlipMDP.recursivePrefixLaw
      (stationaryPolicy (Kernel.deterministic (fun s : Bool ↦ s) (measurable_of_countable _)))
      (Measure.dirac false) 2 :=
  boolFlipMDP.trajMeasure_prefix_eq_recursivePrefixLaw _ _ 2

/-- Exact Markov semigroup iterate equality on `boolFlipMDP` at stage `n = 3`. -/
theorem boolFlipMDP_marginal_iter :
    boolFlipMDP.stateMarginal
      (stationaryPolicy (Kernel.deterministic (fun s : Bool ↦ s) (measurable_of_countable _)))
      (Measure.dirac false) 3 =
    (fun ν : Measure Bool ↦
      boolFlipMDP.policyTransition
        (Kernel.deterministic (fun s : Bool ↦ s) (measurable_of_countable _)) ∘ₘ ν)^[3]
      (Measure.dirac false) :=
  boolFlipMDP.stateMarginal_stationary_eq_iterate _ _ 3

#print axioms OptimizationDynamics.GeneralMDP.trajMeasure_prefix_eq_recursivePrefixLaw
#print axioms OptimizationDynamics.GeneralMDP.stateMarginal_stationary_eq_iterate
#print axioms OptimizationDynamics.GeneralMDP.discountedReturn_inf_stationary_eq_history
#print axioms OptimizationDynamics.WeightedMDP.weighted_nonstationary_markov_sufficiency
#print axioms OptimizationDynamics.GeneralMDP.pomdp_stageCost_eq_belief_integral
#print axioms OptimizationDynamics.GeneralMDP.pomdp_return_ge_fullyObserved_optimal

end OptimizationDynamicsTest.GeneralMDPHistory
