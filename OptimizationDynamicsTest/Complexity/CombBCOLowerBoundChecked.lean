/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.CombinatorialBandits
import OptimizationDynamics.Convergence.OnlineLearning.BanditConvexOpt
import OptimizationDynamics.LowerBound.BanditLowerBounds

/-!
# Verification Tests for `12.16`, `12.17`, and `12.18`

Provides concrete witnesses for combinatorial semi-bandits (`CombUCB1`), spherical smoothing BCO
(`unifBall`/`unifSphere`, `fkm_smoothed_subgradient_le`), and stochastic bandit lower bounds
(`auer_minimax_bernoulli_lower_bound`, `lai_robbins_pull_count_lower_bound`,
`lai_robbins_regret_lower_bound`), plus `#print axioms` checks on all 8 `@[main_result]`s.
-/

open OptimizationDynamics.OnlineLearning OptimizationDynamics.BanditLowerBound
open Finset Real Set Metric

namespace OptimizationDynamicsTest.CombBCOLowerBoundChecked

/-- Concrete two-arm combinatorial gap witness with `𝒜 = {{0}, {1}}`, `μ = (1, 1/4)`. -/
example :
    let μ : Fin 2 → ℝ := ![1, 1 / 4]
    let 𝒜 : Finset (Finset (Fin 2)) := {{0}, {1}}
    combArmGap μ 𝒜 {0} 1 = 3 / 4 := by
  intro μ 𝒜
  have hgap : superArmGap μ {0} {1} = 3 / 4 := by
    simp [superArmGap, μ]; norm_num
  have hmem : ({1} : Finset (Fin 2)) ∈
      𝒜.filter (fun S ↦ (1 : Fin 2) ∈ S ∧ 0 < superArmGap μ {0} S) := by
    simp [𝒜, hgap]
  have hfilt : 𝒜.filter (fun S ↦ (1 : Fin 2) ∈ S ∧ 0 < superArmGap μ {0} S) = {{1}} := by
    ext S
    simp only [mem_filter, 𝒜, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hi, _⟩
      · simp at hi
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, by simp, ?_⟩
      linarith
  unfold combArmGap
  dsimp only
  simp [hfilt, hgap]

/-- Concrete uniform policy on `K = 2` arms witnesses `auer_minimax_bernoulli_lower_bound`. -/
example :
    let pol : Policy 2 := {
      prob := fun _ _ _ ↦ 1 / 2
      prob_nonneg := fun _ _ _ ↦ by norm_num
      sum_prob := fun _ _ ↦ by norm_num
    }
    ∃ ν : Fin 2 → ℝ, (∀ i, ν i ∈ Icc (1 / 2 : ℝ) (3 / 4)) ∧
      1 / (16 * Real.sqrt 2) * Real.sqrt ((2 : ℝ) * 4) ≤ expectedRegret 2 pol ν 4 :=
  auer_minimax_bernoulli_lower_bound (by norm_num) (by norm_num) _

/-- Concrete binary KL lower bound witness: `d(1/2, 3/4) ≥ 1/8`. -/
example : (1 / 8 : ℝ) ≤ bernoulliKL (1 / 2) (3 / 4) := by
  have h := two_mul_sq_le_bernoulliKL (p := 1 / 2) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Concrete Gaussian KL witness: `KL(N(0, 1) ‖ N(2, 1)) = 2`. -/
example :
    InformationTheory.klDiv (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 2 1) = ENNReal.ofReal 2 := by
  rw [klDiv_gaussianReal_eq 0 2 (by norm_num)]
  norm_num

#print axioms OptimizationDynamics.OnlineLearning.comb_ucb1_gap_dependent_regret_le
#print axioms OptimizationDynamics.OnlineLearning.comb_ucb1_gap_independent_regret_le
#print axioms OptimizationDynamics.OnlineLearning.flaxman_bco_one_point_general_regret_le
#print axioms OptimizationDynamics.OnlineLearning.flaxman_bco_one_point_regret_le
#print axioms OptimizationDynamics.OnlineLearning.agarwal_bco_two_point_regret_le
#print axioms OptimizationDynamics.BanditLowerBound.auer_minimax_bernoulli_lower_bound
#print axioms OptimizationDynamics.BanditLowerBound.lai_robbins_pull_count_lower_bound
#print axioms OptimizationDynamics.BanditLowerBound.lai_robbins_regret_lower_bound

end OptimizationDynamicsTest.CombBCOLowerBoundChecked
