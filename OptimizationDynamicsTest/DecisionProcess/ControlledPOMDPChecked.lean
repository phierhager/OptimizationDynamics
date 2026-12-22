/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.AdmissibleControlledProcess
import OptimizationDynamics.Probability.ControlledObservation
import OptimizationDynamics.Probability.ControlledSDE
import Mathlib.Tactic.NormNum

/-! # Regression tests for admissible controls, POMDP filtering, and controlled SDEs -/

open MeasureTheory ProbabilityTheory Finset OptimizationDynamics
open scoped ENNReal NNReal

namespace ControlledPOMDPCheckedTest

-- 1. State-dependent admissibility on `ℝ × ℝ`: `A(s) = [-|s|, |s|]`.
example :
    let P : ControlledMarkovProcess ℝ ℝ :=
      { transition := Kernel.deterministic (fun p : ℝ × ℝ ↦ p.1 + p.2) (by fun_prop)
        isMarkov_transition := inferInstance }
    let 𝒜 : ControlledMarkovProcess.AdmissibleActions ℝ ℝ :=
      { set := fun s ↦ Set.Icc (-|s|) |s|
        nonempty := fun s ↦ ⟨0, by simp [abs_nonneg]⟩
        isClosed := fun _ ↦ isClosed_Icc
        isEffrosMeasurable := fun U hU ↦ by
          classical
          have h_lhc : ∀ s : ℝ, (Set.Icc (-|s|) |s| ∩ U).Nonempty ↔
              ∃ q : ℚ, (q : ℝ) ∈ U ∧ -|s| ≤ (q : ℝ) ∧ (q : ℝ) ≤ |s| := fun s ↦ by
            constructor
            · rintro ⟨x, hxI, hxU⟩
              by_cases hs : s = 0
              · subst hs
                simp only [abs_zero, neg_zero, Set.Icc_self, Set.mem_singleton_iff] at hxI
                subst hxI
                exact ⟨0, by simpa using hxU, by simp, by simp⟩
              · have hpos : 0 < |s| := abs_pos.mpr hs
                obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
                let lo := max (-|s|) (x - r / 2)
                let hi := min |s| (x + r / 2)
                have hlt : lo < hi := by
                  simp only [lo, hi, lt_min_iff, max_lt_iff]
                  refine ⟨⟨by linarith, by linarith [hxI.2]⟩,
                    ⟨by linarith [hxI.1], by linarith⟩⟩
                obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlt
                refine ⟨q, hball ?_, ?_, ?_⟩
                · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                  constructor <;> linarith [le_max_right (-|s|) (x - r / 2),
                    min_le_right |s| (x + r / 2)]
                · linarith [le_max_left (-|s|) (x - r / 2)]
                · linarith [min_le_left |s| (x + r / 2)]
            · rintro ⟨q, hqU, hlo, hhi⟩
              exact ⟨(q : ℝ), ⟨hlo, hhi⟩, hqU⟩
          have heq : {s : ℝ | (Set.Icc (-|s|) |s| ∩ U).Nonempty} =
              ⋃ q : ℚ, if (q : ℝ) ∈ U then {s : ℝ | |(q : ℝ)| ≤ |s|} else ∅ := by
            ext s
            simp only [Set.mem_ofPred_eq, h_lhc s, Set.mem_iUnion]
            constructor
            · rintro ⟨q, hqU, hlo, hhi⟩
              exact ⟨q, by simp [hqU, abs_le, hlo, hhi]⟩
            · rintro ⟨q, hq⟩
              by_cases hqU : (q : ℝ) ∈ U
              · simp only [hqU, ↓reduceIte, Set.mem_ofPred_eq, abs_le] at hq
                exact ⟨q, hqU, hq.1, hq.2⟩
              · simp [hqU] at hq
          rw [heq]
          refine MeasurableSet.iUnion fun q ↦ ?_
          by_cases hqU : (q : ℝ) ∈ U
          · simp only [hqU, ↓reduceIte]
            exact (isClosed_le continuous_const continuous_abs).measurableSet
          · simp [hqU] }
    ∃ (f : ℝ → ℝ) (hf : Measurable f),
      ControlledMarkovProcess.IsAdmissibleStationaryPolicy 𝒜.set (Kernel.deterministic f hf) ∧
      ∀ s : ℝ, P.policyTransition (Kernel.deterministic f hf) s = P.transition (s, f s) := by
  intro P 𝒜
  obtain ⟨f, hf, -, hadm, htr⟩ := ControlledMarkovProcess.exists_admissible_stationary_policy P 𝒜
  exact ⟨f, hf, hadm, htr⟩

-- 2. Binary POMDP exact Bayesian belief-update disintegration identity (`4.05`).
example (ν : Measure Bool) [IsProbabilityMeasure ν] (obs : Kernel Bool Bool) [IsMarkovKernel obs]
    (B C : Set Bool) :
    let post := condDistrib Prod.fst Prod.snd (ν.compProd obs)
    ∫⁻ o in C, post o B ∂(obs ∘ₘ ν) = ∫⁻ s in B, obs s C ∂ν :=
  ControlledObservationProcess.bayes_belief_update_disintegration ν obs
    MeasurableSet.of_discrete MeasurableSet.of_discrete

#print axioms ControlledMarkovProcess.exists_admissible_stationary_policy
#print axioms ControlledMarkovProcess.repair_admissible_policy_of_ae
#print axioms ControlledMarkovProcess.admissible_stateActionTrajectoryMeasure_ae
#print axioms ControlledObservationProcess.condDistrib_nextState_given_obsHistory
#print axioms ControlledObservationProcess.condDistrib_nextObs_given_obsHistory
#print axioms ControlledObservationProcess.bayes_belief_update_disintegration
#print axioms ControlledObservationProcess.bayes_belief_update_density
#print axioms OptimizationDynamics.Probability.Multidim.existsUnique_controlled_multi_sde

end ControlledPOMDPCheckedTest
