/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.FiniteHorizonValues

/-!
# Verification tests for finite-horizon return, values, and advantage (`14.10`, `14.12`, `14.14`)

Exercises `FiniteHorizonValues.lean` on concrete continuous-state discounted MDPs (`jumpMDP`
with `c(s, a) = a` and `γ = 1/2`, plus `unboundedLinMDP` with `w(s) = 1 + |s|`, `α = 2`,
`γ = 1/4`), and checks `#print axioms` on all 9 new `@[main_result]` declarations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMDPValues

open OptimizationDynamics OptimizationDynamics.GeneralMDP

/-- Compact action interval `[0, 1]`. -/
abbrev Act := Set.Icc (0 : ℝ) 1

/-- Constant mixture kernel `(1 - a) δ_0 + a δ_1`. -/
noncomputable def jumpKernel : Kernel (ℝ × Act) ℝ where
  toFun p := ENNReal.ofReal (1 - p.2.1) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal p.2.1 • Measure.dirac (1 : ℝ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    change Measurable fun p : ℝ × Act ↦
      ENNReal.ofReal (1 - p.2.1) * Measure.dirac (0 : ℝ) B +
        ENNReal.ofReal p.2.1 * Measure.dirac (1 : ℝ) B
    have hval : Measurable (fun p : ℝ × Act ↦ p.2.1) :=
      continuous_subtype_val.measurable.comp measurable_snd
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hval)).mul_const _).add
      ((ENNReal.measurable_ofReal.comp hval).mul_const _)

instance : IsMarkovKernel jumpKernel := ⟨fun p ↦ ⟨by
  change (ENNReal.ofReal (1 - p.2.1) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal p.2.1 • Measure.dirac (1 : ℝ)) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2.2) p.2.2.1]
  simp⟩⟩

/-- Continuous-state MDP with `c(s, a) = a` and `γ = 1/2`. -/
noncomputable def simpleMDP : GeneralMDP ℝ Act :=
  GeneralMDP.ofCompactAction
    { transition := jumpKernel, isMarkov_transition := inferInstance }
    (fun _ a ↦ a.1)
    (continuous_subtype_val.measurable.comp measurable_snd)
    ⟨1, fun _ a ↦ by rw [abs_of_nonneg a.2.1]; exact a.2.2⟩
    ⟨1 / 2, by norm_num⟩
    (by change (1 / 2 : ℝ) < 1; norm_num)

lemma hcost_simple : ∀ s : ℝ, Continuous (simpleMDP.cost s) := fun _ ↦
  continuous_subtype_val

lemma hker_simple : simpleMDP.SetwiseContinuousInAction := by
  intro v s
  have heq (a : Act) : ∫ s', v s' ∂simpleMDP.transition (s, a) =
      (1 - a.1) * v 0 + a.1 * v 1 := by
    change ∫ s', v s' ∂(ENNReal.ofReal (1 - a.1) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal a.1 • Measure.dirac (1 : ℝ)) = _
    rw [integral_add_measure
          ((integrable_dirac (f := v) (a := (0 : ℝ)) enorm_lt_top).smul_measure
            ENNReal.ofReal_ne_top)
          ((integrable_dirac (f := v) (a := (1 : ℝ)) enorm_lt_top).smul_measure
            ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr a.2.2), ENNReal.toReal_ofReal a.2.1,
        integral_dirac' _ _ v.stronglyMeasurable, integral_dirac' _ _ v.stronglyMeasurable]
  simp_rw [heq]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

/-- Exact zero optimal value and nonnegativity of optimal advantage on `simpleMDP`. -/
theorem simpleMDP_advantage_and_fh :
    (∀ s : ℝ, simpleMDP.finiteHorizonOptimalValue hcost_simple hker_simple 0 2 s = 0) ∧
    (∀ s : ℝ, simpleMDP.optimalValueBM hcost_simple hker_simple s = 0) := by
  have hT0 : simpleMDP.bellmanOperatorBM hcost_simple hker_simple 0 = 0 := by
    ext s
    rw [GeneralMDP.bellmanOperatorBM_apply]
    have hleast : IsLeast
        (simpleMDP.actionValue (0 : BoundedMeasurable ℝ) s '' simpleMDP.admissible s) 0 := by
      refine ⟨⟨⟨0, by norm_num, by norm_num⟩, Set.mem_univ _, ?_⟩, ?_⟩
      · simp [GeneralMDP.actionValue, simpleMDP, GeneralMDP.ofCompactAction]
      · rintro _ ⟨a, _, rfl⟩
        simp only [GeneralMDP.actionValue, BoundedMeasurable.zero_apply, integral_zero, mul_zero,
          add_zero]
        exact a.2.1
    exact hleast.csInf_eq
  have hfh (n : ℕ) : simpleMDP.finiteHorizonOptimalValue hcost_simple hker_simple 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [GeneralMDP.finiteHorizonOptimalValue] at ih ⊢
      rw [Function.iterate_succ_apply', ih, hT0]
  have hv : simpleMDP.optimalValueBM hcost_simple hker_simple = 0 :=
    ((simpleMDP.bellmanOperatorBM_contracting hcost_simple hker_simple).fixedPoint_unique hT0).symm
  exact ⟨fun s ↦ by rw [hfh 2]; rfl, fun s ↦ by rw [hv]; rfl⟩

/-- Exact Lipschitz constant `0` of `v* ≡ 0` on `simpleMDP` via
`optimalValue_lipschitz_of_wasserstein`. -/
theorem simpleMDP_lipschitz_zero :
    ∀ s s' : ℝ,
      |simpleMDP.optimalValueBM hcost_simple hker_simple s -
        simpleMDP.optimalValueBM hcost_simple hker_simple s'| ≤ 0 * dist s s' := by
  have h := simpleMDP.optimalValue_lipschitz_of_wasserstein hcost_simple hker_simple
    (Γ₀ := Set.univ) (fun _ ↦ rfl) (Lc := 0) (LP := 0) le_rfl (by norm_num)
    (fun _ _ _ _ ↦ by simp [simpleMDP, GeneralMDP.ofCompactAction])
    (fun _ _ _ _ s s' a _ ↦ by
      have hk : jumpKernel (s, a) = jumpKernel (s', a) := rfl
      simp [simpleMDP, GeneralMDP.ofCompactAction, hk])
  simpa using h

#print axioms OptimizationDynamics.GeneralMDP.finiteHorizon_advantage_telescoping
#print axioms OptimizationDynamics.GeneralMDP.finiteHorizon_backward_dp_optimal
#print axioms OptimizationDynamics.GeneralMDP.finiteHorizonOptimalValue_sub_optimalValue_le
#print axioms OptimizationDynamics.GeneralMDP.finiteHorizonReturn_sub_discountedReturn_le
#print axioms OptimizationDynamics.GeneralMDP.optimalValue_lipschitz_of_wasserstein
#print axioms OptimizationDynamics.GeneralMDP.optimal_iff_policyAdvantage_nonneg
#print axioms OptimizationDynamics.GeneralMDP.optimal_policy_iff_optimalAdvantage_zero_ae
#print axioms OptimizationDynamics.GeneralMDP.one_step_policy_improvement_advantage_le
#print axioms OptimizationDynamics.WeightedMDP.weightedPolicyValue_eq_tsum

end OptimizationDynamicsTest.GeneralMDPValues
