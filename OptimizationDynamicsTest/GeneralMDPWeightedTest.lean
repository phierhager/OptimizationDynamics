/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.WeightedBellman

/-!
# Verification tests for weighted Bellman operators, contraction, and uniqueness (`14.15`–`14.18`)

Tests `WeightedMDP` on a genuinely unbounded continuous-state (`ℝ`) discounted MDP with weight
`w(s) = 1 + |s|`, unbounded linear cost `c(s, a) = s + a`, setwise-continuous convex-combination
transition `P(s, a) = (1 - a) δ_{s/2} + a δ_{s/2 + 1}` over compact actions `Icc (0 : ℝ) 1`,
drift factor `α = 2 > 1`, and discount `γ = 1/4` (`γ α = 1/2 < 1`), computing the exact
unbounded optimal value function `v*(s) = (8/7) s` and checking `#print axioms` on all 8 new
`@[main_result]` declarations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMDPWeighted

open OptimizationDynamics OptimizationDynamics.WeightedMDP

/-- Compact action interval `[0, 1]`. -/
abbrev UnitAction := Set.Icc (0 : ℝ) 1

/-- Linear state weight `w(s) = 1 + |s| ≥ 1` on `ℝ`. -/
def linWeight : StateWeight ℝ where
  toFun s := 1 + |s|
  measurable_toFun := measurable_const.add continuous_abs.measurable
  one_le s := by linarith [abs_nonneg s]

/-- Setwise-continuous mixture kernel `(1 - a) δ_{s/2} + a δ_{s/2 + 1}`. -/
noncomputable def mixTransition : Kernel (ℝ × UnitAction) ℝ where
  toFun p :=
    ENNReal.ofReal (1 - p.2.1) • Measure.dirac ((1 / 2 : ℝ) * p.1) +
      ENNReal.ofReal p.2.1 • Measure.dirac ((1 / 2 : ℝ) * p.1 + 1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hm1 : Measurable (fun p : ℝ × UnitAction ↦ ENNReal.ofReal (1 - p.2.1)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.sub (continuous_subtype_val.measurable.comp measurable_snd))
    have hm2 : Measurable (fun p : ℝ × UnitAction ↦ ENNReal.ofReal p.2.1) :=
      ENNReal.measurable_ofReal.comp (continuous_subtype_val.measurable.comp measurable_snd)
    have hd1 : Measurable (fun p : ℝ × UnitAction ↦
        Measure.dirac ((1 / 2 : ℝ) * p.1) B) := by
      have hf : Measurable (fun p : ℝ × UnitAction ↦ (1 / 2 : ℝ) * p.1) :=
        measurable_const.mul measurable_fst
      simpa only [Kernel.deterministic_apply] using
        (Kernel.deterministic _ hf).measurable_coe hB
    have hd2 : Measurable (fun p : ℝ × UnitAction ↦
        Measure.dirac ((1 / 2 : ℝ) * p.1 + 1) B) := by
      have hf : Measurable (fun p : ℝ × UnitAction ↦ (1 / 2 : ℝ) * p.1 + 1) :=
        (measurable_const.mul measurable_fst).add measurable_const
      simpa only [Kernel.deterministic_apply] using
        (Kernel.deterministic _ hf).measurable_coe hB
    change Measurable fun p : ℝ × UnitAction ↦
      ENNReal.ofReal (1 - p.2.1) * Measure.dirac ((1 / 2 : ℝ) * p.1) B +
        ENNReal.ofReal p.2.1 * Measure.dirac ((1 / 2 : ℝ) * p.1 + 1) B
    exact (hm1.mul hd1).add (hm2.mul hd2)

instance : IsMarkovKernel mixTransition := ⟨fun p ↦ ⟨by
  change (ENNReal.ofReal (1 - p.2.1) • Measure.dirac ((1 / 2 : ℝ) * p.1) +
    ENNReal.ofReal p.2.1 • Measure.dirac ((1 / 2 : ℝ) * p.1 + 1)) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2.2) p.2.2.1]
  simp⟩⟩

lemma integral_mixTransition {f : ℝ → ℝ} (hf : StronglyMeasurable f)
    (s : ℝ) (a : UnitAction) :
    ∫ s', f s' ∂mixTransition (s, a) =
      (1 - a.1) * f ((1 / 2 : ℝ) * s) + a.1 * f ((1 / 2 : ℝ) * s + 1) := by
  change ∫ s', f s' ∂(ENNReal.ofReal (1 - a.1) • Measure.dirac ((1 / 2 : ℝ) * s) +
    ENNReal.ofReal a.1 • Measure.dirac ((1 / 2 : ℝ) * s + 1)) = _
  rw [integral_add_measure
        ((integrable_dirac (f := f) (a := (1 / 2 : ℝ) * s) enorm_lt_top).smul_measure
          ENNReal.ofReal_ne_top)
        ((integrable_dirac (f := f) (a := (1 / 2 : ℝ) * s + 1) enorm_lt_top).smul_measure
          ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr a.2.2), ENNReal.toReal_ofReal a.2.1,
      integral_dirac' _ _ hf, integral_dirac' _ _ hf]

/-- Unbounded continuous-state `WeightedMDP` with `α = 2 > 1`, `γ = 1/4`, `γ α = 1/2 < 1`,
and unbounded stage cost `c(s, a) = s + a`. -/
noncomputable def unboundedLinMDP : WeightedMDP ℝ UnitAction where
  transition := mixTransition
  isMarkov_transition := inferInstance
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := isCompact_univ
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  weight := linWeight
  cost s a := s + a.1
  measurable_cost := measurable_fst.add (continuous_subtype_val.measurable.comp measurable_snd)
  cost_bound := ⟨1, fun s a ↦ by
    change |s + a.1| ≤ 1 * (1 + |s|)
    have h1 := abs_add_le s a.1
    rw [abs_of_nonneg a.2.1] at h1
    linarith [a.2.2]⟩
  integrable_weight s a := by
    change Integrable (fun s' : ℝ ↦ 1 + |s'|)
      (ENNReal.ofReal (1 - a.1) • Measure.dirac ((1 / 2 : ℝ) * s) +
        ENNReal.ofReal a.1 • Measure.dirac ((1 / 2 : ℝ) * s + 1))
    exact Integrable.add_measure
      ((integrable_dirac (f := fun s' : ℝ ↦ 1 + |s'|) enorm_lt_top).smul_measure
        ENNReal.ofReal_ne_top)
      ((integrable_dirac (f := fun s' : ℝ ↦ 1 + |s'|) enorm_lt_top).smul_measure
        ENNReal.ofReal_ne_top)
  drift := 2
  integral_weight_le s a := by
    have hsm : StronglyMeasurable (fun s' : ℝ ↦ 1 + |s'|) :=
      (measurable_const.add continuous_abs.measurable).stronglyMeasurable
    change ∫ s', (1 + |s'|) ∂mixTransition (s, a) ≤ 2 * (1 + |s|)
    rw [integral_mixTransition hsm s a]
    have h1 : |(1 / 2 : ℝ) * s| = (1 / 2 : ℝ) * |s| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h2 : |(1 / 2 : ℝ) * s + 1| ≤ (1 / 2 : ℝ) * |s| + 1 := by
      calc |(1 / 2 : ℝ) * s + 1| ≤ |(1 / 2 : ℝ) * s| + |(1 : ℝ)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |s| + 1 := by rw [h1, abs_one]
    have ha0 : 0 ≤ a.1 := a.2.1
    have ha1 : a.1 ≤ 1 := a.2.2
    nlinarith [abs_nonneg s]
  discount := ⟨1 / 4, by norm_num⟩
  discount_mul_drift_lt_one := by
    change ((1 / 4 : ℝ) * 2) < 1
    norm_num

lemma hcost_cont_unbounded : ∀ s : ℝ, Continuous (unboundedLinMDP.cost s) := fun _ ↦
  continuous_const.add continuous_subtype_val

lemma hker_cont_unbounded : unboundedLinMDP.SetwiseContinuousInAction := by
  intro v s
  have heq : (fun a : UnitAction ↦ ∫ s', v s' ∂unboundedLinMDP.transition (s, a)) =
      fun a : UnitAction ↦
        (1 - a.1) * v ((1 / 2 : ℝ) * s) + a.1 * v ((1 / 2 : ℝ) * s + 1) :=
    funext fun a ↦ integral_mixTransition v.stronglyMeasurable s a
  rw [heq]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

/-- Exact unbounded optimal value function `v*(s) = (8/7) s` in `WeightedMeasurable linWeight`. -/
noncomputable def vStarUnbounded : WeightedMeasurable unboundedLinMDP.weight where
  toFun s := (8 / 7 : ℝ) * s
  measurable_toFun := measurable_const.mul measurable_id
  exists_bound := ⟨8 / 7, fun s ↦ by
    change |(8 / 7 : ℝ) * s| ≤ (8 / 7 : ℝ) * (1 + |s|)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7)]
    linarith⟩

/-- Exact verification of `v*(s) = (8/7) s` and optimality of `a* = 0` on `unboundedLinMDP`. -/
theorem unboundedLinMDP_optimal_exact :
    vStarUnbounded =
      unboundedLinMDP.weightedOptimalValue hcost_cont_unbounded hker_cont_unbounded ∧
    unboundedLinMDP.weightedPolicyValue
      (Kernel.deterministic (fun _ : ℝ ↦ (⟨0, by norm_num, by norm_num⟩ : UnitAction))
        measurable_const) =
      unboundedLinMDP.weightedOptimalValue hcost_cont_unbounded hker_cont_unbounded := by
  have hv_apply (x : ℝ) : vStarUnbounded x = (8 / 7 : ℝ) * x := rfl
  have hQ (s : ℝ) (a : UnitAction) :
      unboundedLinMDP.actionValue vStarUnbounded s a =
        (8 / 7 : ℝ) * s + (9 / 7 : ℝ) * a.1 := by
    dsimp only [WeightedMDP.actionValue]
    change (s + a.1) + (1 / 4 : ℝ) *
      ∫ s', vStarUnbounded s' ∂mixTransition (s, a) = _
    rw [integral_mixTransition vStarUnbounded.stronglyMeasurable s a, hv_apply, hv_apply]
    ring
  have hfix : unboundedLinMDP.weightedBellmanOperator hcost_cont_unbounded hker_cont_unbounded
      vStarUnbounded = vStarUnbounded := by
    ext s
    rw [WeightedMDP.weightedBellmanOperator_apply]
    have hleast : IsLeast
        (unboundedLinMDP.actionValue vStarUnbounded s '' unboundedLinMDP.admissible s)
        ((8 / 7 : ℝ) * s) := by
      refine ⟨⟨⟨0, by norm_num, by norm_num⟩, Set.mem_univ _, ?_⟩, ?_⟩
      · rw [hQ]; ring
      · rintro _ ⟨a, _, rfl⟩
        rw [hQ]
        linarith [a.2.1]
    exact hleast.csInf_eq
  have hsel (s : ℝ) :
      unboundedLinMDP.actionValue vStarUnbounded s ⟨0, by norm_num, by norm_num⟩ =
        vStarUnbounded s := by
    rw [hQ, hv_apply]; ring
  have hres := unboundedLinMDP.optimal_policy_of_bellman_fixed_point_weighted
    hcost_cont_unbounded hker_cont_unbounded hfix measurable_const
    (fun _ ↦ Set.mem_univ _) hsel
  exact ⟨hres.1, hres.2.2.1⟩

#print axioms OptimizationDynamics.WeightedMDP.weightedPolicyOperator_contracting
#print axioms OptimizationDynamics.WeightedMDP.weightedPolicyValue_unique
#print axioms OptimizationDynamics.WeightedMDP.weightedBellmanOperator_contracting
#print axioms OptimizationDynamics.WeightedMDP.weightedOptimalValue_unique
#print axioms OptimizationDynamics.WeightedMDP.weightedOptimalQ_unique
#print axioms OptimizationDynamics.WeightedMDP.exists_optimal_stationary_policy_weighted
#print axioms OptimizationDynamics.WeightedMDP.optimal_policy_of_bellman_fixed_point_weighted
#print axioms OptimizationDynamics.GeneralMDP.optimal_policy_of_bellman_fixed_point_general

end OptimizationDynamicsTest.GeneralMDPWeighted
