/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.ParameterFree
import OptimizationDynamics.Convergence.OnlineLearning.SleepingExperts
import OptimizationDynamics.Convergence.OnlineLearning.UCB

/-!
# Checked tests for parameter-free learning, sleeping experts, and UCB

Concrete non-vacuous witnesses for roadmap entries `12.07`, `12.08`, and `12.09`, together with
`#print axioms` checks on all 11 `@[main_result]` declarations.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamicsTest.ParamFreeSleepingUCBChecked

/-! ### `12.07`: Parameter-free coin betting on `ℂ` (2D Hilbert space) -/

example (T : ℕ) (hT : 0 < T) (u : ℂ) :
    let v : ℕ → ℂ := fun t ↦ if t % 2 = 0 then (1 : ℂ) else -1
    ∑ t ∈ range T, ⟪v t, OptimizationDynamics.OnlineLearning.paramFreeIterate T v t - u⟫_ℝ ≤
      ‖u‖ * (Real.sqrt T +
        Real.sqrt (((T : ℝ) + 1) * (1 + 2 * Real.log (1 + ‖u‖ * ((T : ℝ) + 1))))) + 1 := by
  refine OptimizationDynamics.OnlineLearning.parameter_free_hilbert_regret_le (fun t ↦ ?_) hT u
  split_ifs <;> simp

/-! ### `12.08`: Countable sleeping experts on `ℕ` with geometric prior `2^{-(n+1)}` -/

example (T : ℕ) (i : ℕ) (hi : 0 < OptimizationDynamics.OnlineLearning.activeCount
    (fun n ↦ {n, i}) T i) :
    let π : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)
    let A : ℕ → Finset ℕ := fun n ↦ {n, i}
    let ℓ : ℕ → ℕ → ℝ := fun n k ↦ if n = k then 0 else 1
    let η := Real.sqrt (8 * Real.log (1 / π i) /
      (OptimizationDynamics.OnlineLearning.activeCount A T i : ℝ))
    ∑ n ∈ (range T).filter (fun n ↦ i ∈ A n),
        (OptimizationDynamics.OnlineLearning.sleepingRoundLoss η π A ℓ n - ℓ n i) ≤
      Real.sqrt ((OptimizationDynamics.OnlineLearning.activeCount A T i : ℝ) *
        Real.log (1 / π i) / 2) := by
  intro π A ℓ η
  have hπ : ∀ k : ℕ, 0 < π k := fun k ↦ by dsimp [π]; positivity
  have hπ_sum : Summable π := by
    have h := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹
    exact h.congr fun k ↦ by dsimp [π]; rw [pow_succ']
  have hπ_one : ∑' k : ℕ, π k = 1 := by
    have heq : π = fun k ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := funext fun k ↦ by
      dsimp [π]; rw [pow_succ']
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hℓ : ∀ n k, ℓ n k ∈ Set.Icc (0 : ℝ) 1 := fun n k ↦ by
    dsimp [ℓ]; split_ifs <;> norm_num
  have hπ_lt : π i < 1 := by
    dsimp [π]
    calc (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos i)
      _ < 1 := by norm_num
  exact OptimizationDynamics.OnlineLearning.sleeping_experts_prior_sqrt_regret_le
    hπ hπ_sum hπ_one A hℓ T i hπ_lt hi

/-! ### `12.09`: Concrete two-arm `UCB1` bandit on a singleton probability space -/

section UCBWitness

local instance : MeasurableSpace Unit := ⊤

example :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (X : Bool → ℕ → Unit → ℝ) (μ_arm : Bool → ℝ),
      OptimizationDynamics.OnlineLearning.HasArmSubgaussianTails μ X μ_arm (1 / 2) 10 := by
  let μ : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let X : Bool → ℕ → Unit → ℝ := fun i _ _ ↦ if i then 1 else 0
  let μ_arm : Bool → ℝ := fun i ↦ if i then 1 else 0
  refine ⟨μ, inferInstance, X, μ_arm, ?_⟩
  refine OptimizationDynamics.OnlineLearning.hasArmSubgaussianTails_of_iIndep_Icc
    (fun i _ _ ↦ by dsimp [X]; split_ifs <;> norm_num)
    (fun _ _ ↦ aemeasurable_const)
    (fun i _ ↦ by simp [X, μ_arm, μ])
    (fun i ↦ ?_)
  rw [show (fun k ω ↦ X i k ω - μ_arm i) = fun _ _ ↦ (0 : ℝ) by
    funext _ _; simp [X, μ_arm]]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  by_cases h0 : ∀ k ∈ S, (0 : ℝ) ∈ s k
  · have hL : (⋂ k ∈ S, (fun _ : Unit ↦ (0 : ℝ)) ⁻¹' s k) = Set.univ := by
      ext ⟨⟩; simpa using h0
    have hR : ∀ k ∈ S, μ ((fun _ : Unit ↦ (0 : ℝ)) ⁻¹' s k) = 1 := fun k hk ↦ by
      rw [show ((fun _ : Unit ↦ (0 : ℝ)) ⁻¹' s k) = Set.univ by ext ⟨⟩; simpa using h0 k hk]
      simp [μ]
    rw [hL, Finset.prod_eq_one hR]; simp [μ]
  · push Not at h0
    obtain ⟨k, hk, hkn⟩ := h0
    have hL : (⋂ j ∈ S, (fun _ : Unit ↦ (0 : ℝ)) ⁻¹' s j) = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨k, hk, hkn⟩
    have hR : μ ((fun _ : Unit ↦ (0 : ℝ)) ⁻¹' s k) = 0 := by
      rw [show ((fun _ : Unit ↦ (0 : ℝ)) ⁻¹' s k) = ∅ by ext ⟨⟩; simpa using hkn]
      simp [μ]
    rw [hL, Finset.prod_eq_zero hk hR]; simp [μ]

end UCBWitness

end OptimizationDynamicsTest.ParamFreeSleepingUCBChecked

/-! ### Axiom checks for all 11 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.OnlineLearning.coin_betting_wealth_ge
#print axioms OptimizationDynamics.OnlineLearning.coin_betting_1d_regret_le
#print axioms OptimizationDynamics.OnlineLearning.parameter_free_hilbert_regret_le
#print axioms OptimizationDynamics.OnlineLearning.sleeping_experts_prior_regret_le
#print axioms OptimizationDynamics.OnlineLearning.sleeping_experts_prior_sqrt_regret_le
#print axioms OptimizationDynamics.OnlineLearning.sleeping_experts_uniform_sqrt_regret_le
#print axioms OptimizationDynamics.OnlineLearning.sleeping_experts_multiplicative_loss_le
#print axioms OptimizationDynamics.OnlineLearning.ucb_suboptimal_pull_expectation_le
#print axioms OptimizationDynamics.OnlineLearning.ucb_pseudo_regret_gap_dependent_le
#print axioms OptimizationDynamics.OnlineLearning.ucb_pseudo_regret_gap_independent_le
#print axioms OptimizationDynamics.OnlineLearning.ucb1_bounded_pseudo_regret_le
