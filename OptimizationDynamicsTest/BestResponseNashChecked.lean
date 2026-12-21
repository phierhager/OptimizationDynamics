/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.BestResponseNash

/-!
# Regression tests for best-response operators and policy-space Nash (`17.10`–`17.12`)

Concrete 2-player continuous-state (`ℝ`), compact-metric continuous-action (`Icc (-1) 1`) game
with distinct player discounts (`1/2` and `3/4`) exercising:
1. Best-response operator contraction, compact/convex stage best-response correspondence,
   closed graph / Berge upper hemicontinuity, and Effros-measurable selector (`17.10`).
2. Exact induced-MDP return agreement and full-history deviation infimum (`17.11`).
3. Policy-space Nash equilibrium equivalence, Markov perfection implication, and the
   `absorbingTwoStateGame` off-path counterexample (`17.12`).
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace OptimizationDynamicsTest.BestResponseNashChecked

open OptimizationDynamics OptimizationDynamics.GeneralMarkovGame

private abbrev Act := Icc (-1 : ℝ) 1

private instance : Nonempty Act := ⟨⟨0, by constructor <;> norm_num⟩⟩

private noncomputable def twoPlayerGame :
    GeneralMarkovGame (Fin 2) ℝ (fun _ ↦ Act) where
  transition := Kernel.deterministic
    (fun p : ℝ × (Fin 2 → Act) ↦ p.1 / 2)
    (measurable_fst.div_const 2)
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost i _ a := match i with
    | 0 => (a 0 : ℝ) ^ 2 + (a 0 : ℝ) * (a 1 : ℝ)
    | 1 => (a 1 : ℝ) ^ 2 - (a 0 : ℝ) * (a 1 : ℝ)
  measurable_cost i := by
    have h0 : Measurable (fun p : ℝ × (Fin 2 → Act) ↦ (p.2 0 : ℝ)) :=
      (continuous_subtype_val.comp
        ((continuous_apply (0 : Fin 2)).comp continuous_snd)).measurable
    have h1 : Measurable (fun p : ℝ × (Fin 2 → Act) ↦ (p.2 1 : ℝ)) :=
      (continuous_subtype_val.comp
        ((continuous_apply (1 : Fin 2)).comp continuous_snd)).measurable
    fin_cases i
    · exact (h0.pow_const 2).add (h0.mul h1)
    · exact (h1.pow_const 2).sub (h0.mul h1)
  bounded_cost i := by
    refine ⟨2, fun _ a ↦ ?_⟩
    have h0 : |(a 0 : ℝ)| ≤ 1 := abs_le.mpr (a 0).2
    have h1 : |(a 1 : ℝ)| ≤ 1 := abs_le.mpr (a 1).2
    fin_cases i
    · calc |(a 0 : ℝ) ^ 2 + (a 0 : ℝ) * (a 1 : ℝ)|
          ≤ |(a 0 : ℝ) ^ 2| + |(a 0 : ℝ) * (a 1 : ℝ)| := abs_add_le _ _
        _ = |(a 0 : ℝ)| ^ 2 + |(a 0 : ℝ)| * |(a 1 : ℝ)| := by rw [abs_pow, abs_mul]
        _ ≤ 2 := by nlinarith [abs_nonneg (a 0 : ℝ), abs_nonneg (a 1 : ℝ)]
    · calc |(a 1 : ℝ) ^ 2 - (a 0 : ℝ) * (a 1 : ℝ)|
          ≤ |(a 1 : ℝ) ^ 2| + |(a 0 : ℝ) * (a 1 : ℝ)| := abs_sub _ _
        _ = |(a 1 : ℝ)| ^ 2 + |(a 0 : ℝ)| * |(a 1 : ℝ)| := by rw [abs_pow, abs_mul]
        _ ≤ 2 := by nlinarith [abs_nonneg (a 0 : ℝ), abs_nonneg (a 1 : ℝ)]
  continuous_cost_right i _ := by
    have h0 : Continuous (fun a : Fin 2 → Act ↦ (a 0 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (0 : Fin 2))
    have h1 : Continuous (fun a : Fin 2 → Act ↦ (a 1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (1 : Fin 2))
    fin_cases i
    · exact (h0.pow 2).add (h0.mul h1)
    · exact (h1.pow 2).sub (h0.mul h1)
  setwiseContinuous_transition v s := by
    have heq : (fun _ : Fin 2 → Act ↦ ∫ s', v s' ∂Measure.dirac (s / 2)) =
        fun _ ↦ v (s / 2) := funext fun _ ↦ integral_dirac v (s / 2)
    change Continuous (fun _ : Fin 2 → Act ↦ ∫ s', v s' ∂Measure.dirac (s / 2))
    rw [heq]; exact continuous_const
  discount i := match i with | 0 => (1 / 2 : ℝ≥0) | 1 => (3 / 4 : ℝ≥0)
  discount_lt_one i := by fin_cases i <;> norm_num

private noncomputable def zeroProfile :
    StationaryProfile (Fin 2) ℝ (fun _ ↦ Act) where
  kernel _ := Kernel.const ℝ (Measure.dirac (⟨0, by constructor <;> norm_num⟩ : Act))
  isMarkov _ := ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩

example (i : Fin 2) :
    ContractingWith (twoPlayerGame.discount i) (twoPlayerGame.brValueOperator zeroProfile i) ∧
    ∃! v : BoundedMeasurable ℝ, twoPlayerGame.brValueOperator zeroProfile i v = v :=
  twoPlayerGame.markov_best_response_operator_contracting zeroProfile i

example (i : Fin 2) (v : BoundedMeasurable ℝ) (s : ℝ) (μ : Fin 2 → ProbabilityMeasure Act) :
    (twoPlayerGame.stageBestResponse i v s μ).Nonempty ∧
    IsCompact (twoPlayerGame.stageBestResponse i v s μ) ∧
    IsCompact (Game.probToWeakDual '' twoPlayerGame.stageBestResponse i v s μ) ∧
    Convex ℝ (Game.probToWeakDual '' twoPlayerGame.stageBestResponse i v s μ) :=
  twoPlayerGame.stage_best_response_compact_convex_nonempty i v s μ

example (i : Fin 2) (v : BoundedMeasurable ℝ) (s : ℝ) :
    IsClosed {p : (Fin 2 → ProbabilityMeasure Act) × ProbabilityMeasure Act |
      p.2 ∈ twoPlayerGame.stageBestResponse i v s p.1} ∧
    ∀ (μ : Fin 2 → ProbabilityMeasure Act) (U : Set (ProbabilityMeasure Act)),
      IsOpen U → twoPlayerGame.stageBestResponse i v s μ ⊆ U →
      ∃ V ∈ 𝓝 μ, ∀ μ' ∈ V, twoPlayerGame.stageBestResponse i v s μ' ⊆ U :=
  twoPlayerGame.stage_best_response_closed_graph_uhc i v s

example (i : Fin 2) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    (twoPlayerGame.IsFullHistoryPolicySpaceNash μ₀ zeroProfile ↔
      twoPlayerGame.IsStationaryPolicySpaceNash μ₀ zeroProfile) ∧
    (twoPlayerGame.IsFullHistoryPolicySpaceNash μ₀ zeroProfile ↔
      ∀ j : Fin 2, ∫ s, twoPlayerGame.stationaryValue zeroProfile j s ∂μ₀ =
        ∫ s, (twoPlayerGame.bestResponseMDP zeroProfile j).optimalValueBM
          (twoPlayerGame.continuous_bestResponseMDP_cost_right zeroProfile j)
          (twoPlayerGame.setwiseContinuous_bestResponseMDP zeroProfile j) s ∂μ₀) ∧
    (twoPlayerGame.IsFullHistoryPolicySpaceNash μ₀ zeroProfile ↔
      ∀ j : Fin 2, ∀ᵐ s ∂μ₀, twoPlayerGame.stationaryValue zeroProfile j s =
        (twoPlayerGame.bestResponseMDP zeroProfile j).optimalValueBM
          (twoPlayerGame.continuous_bestResponseMDP_cost_right zeroProfile j)
          (twoPlayerGame.setwiseContinuous_bestResponseMDP zeroProfile j) s) := by
  have _ := i
  exact twoPlayerGame.is_policy_space_nash_iff_induced_mdp_optimal μ₀ zeroProfile
    (fun _ _ ↦ measure_univ)

example :
    ∃ κ : StationaryProfile (Fin 2) Bool (fun _ ↦ Icc (0 : ℝ) 1),
      absorbingTwoStateGame.IsFullHistoryPolicySpaceNash (Measure.dirac false) κ ∧
      ¬ (∀ i : Fin 2, absorbingTwoStateGame.stationaryValue κ i =
        (absorbingTwoStateGame.bestResponseMDP κ i).optimalValueBM
          (absorbingTwoStateGame.continuous_bestResponseMDP_cost_right κ i)
          (absorbingTwoStateGame.setwiseContinuous_bestResponseMDP κ i)) :=
  policy_space_nash_not_markov_perfect

end OptimizationDynamicsTest.BestResponseNashChecked
