/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.KernelsAndPolicies

/-!
# Verification tests for actions, distributional kernels, and policies (`14.03`–`14.05`)

Tests `KernelsAndPolicies.lean` on a concrete distributional continuous-state (`ℝ`) MDP whose
cost kernel is a genuine two-point random distribution `((1/2) δ_0 + (1/2) δ_2) × δ_{s'}` (mean
cost `1`), verifying mean-cost recovery, `secondMomentOperator_contracting`,
`distributionalBellman_mean_eq`, and `#print axioms` on all 7 new `@[main_result]` declarations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMDPKernels

open OptimizationDynamics

/-- Compact action interval `[0, 1]`. -/
abbrev Act := Set.Icc (0 : ℝ) 1

/-- Constant state transition kernel `δ_0`. -/
noncomputable def stayZeroKernel : Kernel (ℝ × Act) ℝ :=
  Kernel.deterministic (fun _ : ℝ × Act ↦ (0 : ℝ)) measurable_const

instance : IsMarkovKernel stayZeroKernel := by dsimp only [stayZeroKernel]; infer_instance

/-- Joint `(cost, nextState)` kernel with genuinely stochastic cost `(1/2) δ_0 + (1/2) δ_2`
and deterministic next state `0`. -/
noncomputable def coinJointKernel : Kernel (ℝ × Act) (ℝ × ℝ) :=
  Kernel.const (ℝ × Act)
    ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ)))

instance : IsMarkovKernel coinJointKernel := ⟨fun _ ↦ ⟨by
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ))) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)⟩⟩

/-- Distributional MDP with random cost `(1/2) δ_0 + (1/2) δ_2` (mean `1`) and `γ = 1/2`. -/
noncomputable def coinDistMDP : DistributionalMDP ℝ Act where
  transition := stayZeroKernel
  isMarkov_transition := inferInstance
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := isCompact_univ
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  jointTransition := coinJointKernel
  isMarkov_jointTransition := inferInstance
  jointTransition_snd s a := by
    ext B hB
    rw [Measure.snd_apply hB]
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ))) (Prod.snd ⁻¹' B) =
      (Measure.dirac (0 : ℝ)) B
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_snd hB), Measure.dirac_apply' _ hB]
    have h1 : Set.indicator (Prod.snd ⁻¹' B) (1 : ℝ × ℝ → ℝ≥0∞) (0, 0) =
        Set.indicator B (1 : ℝ → ℝ≥0∞) 0 := by by_cases h : (0 : ℝ) ∈ B <;> simp [h]
    have h2 : Set.indicator (Prod.snd ⁻¹' B) (1 : ℝ × ℝ → ℝ≥0∞) (2, 0) =
        Set.indicator B (1 : ℝ → ℝ≥0∞) 0 := by by_cases h : (0 : ℝ) ∈ B <;> simp [h]
    rw [h1, h2, ← add_mul, show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by
      simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞), one_mul]
  costSupportBound := 2
  costSupportBound_nonneg := by norm_num
  ae_abs_cost_le _ _ := by
    rw [ae_iff]
    let bad : Set (ℝ × ℝ) := {p : ℝ × ℝ | ¬ |p.1| ≤ 2}
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ))) bad = 0
    simp [bad, Measure.add_apply, Measure.smul_apply]
  discount := ⟨1 / 2, by norm_num⟩
  discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num

/-- Exact mean cost recovery: `coinDistMDP.meanCost s a = 1` for every `(s, a)`. -/
theorem coinDistMDP_meanCost_eq_one (s : ℝ) (a : Act) :
    coinDistMDP.meanCost s a = 1 := by
  rw [coinDistMDP.meanCost_eq_integral_joint s a]
  change ∫ p : ℝ × ℝ, p.1 ∂((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ))) = 1
  rw [integral_add_measure
        ((integrable_dirac (f := fun p : ℝ × ℝ ↦ p.1) (a := ((0 : ℝ), (0 : ℝ)))
          enorm_lt_top).smul_measure (by simp))
        ((integrable_dirac (f := fun p : ℝ × ℝ ↦ p.1) (a := ((2 : ℝ), (0 : ℝ)))
          enorm_lt_top).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      integral_dirac' _ _ measurable_fst.stronglyMeasurable,
      integral_dirac' _ _ measurable_fst.stronglyMeasurable]
  norm_num

#print axioms OptimizationDynamics.exists_measurable_admissible_selector
#print axioms OptimizationDynamics.GeneralMDP.optimalValueBM_le_restrictAdmissible
#print axioms OptimizationDynamics.GeneralMDP.randomized_history_realization_invariance
#print axioms OptimizationDynamics.GeneralMDP.convex_achievable_discountedReturn
#print axioms OptimizationDynamics.GeneralMDP.optimal_deterministic_le_every_randomized
#print axioms OptimizationDynamics.DistributionalMDP.secondMomentOperator_contracting
#print axioms OptimizationDynamics.DistributionalMDP.distributionalBellman_mean_eq

end OptimizationDynamicsTest.GeneralMDPKernels
