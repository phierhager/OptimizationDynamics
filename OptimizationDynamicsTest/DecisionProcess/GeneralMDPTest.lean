/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Bellman
public import OptimizationDynamics.DecisionProcess.General.Sufficiency
import Mathlib.Tactic.NormNum

/-!
# Regression tests for general measurable-state discounted MDPs

We test both optimality regimes and full-history sufficiency on uncountable state spaces (`ℝ`) with
compact Polish action spaces (`Set.Icc (0 : ℝ) 1`):

1. **Carathéodory / setwise-continuous regime (Schäl 1975)** with a **discontinuous**
   state-dependent admissible correspondence `Γ(s) = [0, 1/2]` for `s < 0` and `[1/2, 1]` for
   `s ≥ 0`, affine mixture kernel `P(· | s, a) = (1 - a) δ_{-1} + a δ_1`, cost `c(s, a) = a`,
   and discount `γ = 1/2`. The unique bounded measurable Bellman value is `v*(s) = 0` for `s < 0`
   and `v*(s) = 2/3` for `s ≥ 0`, attained by `f*(s) = if s < 0 then 0 else 1/2`.
2. **Weakly continuous / Feller regime (Maitra 1968)** with continuous deterministic dynamics
   `s' = (1/2) * s + a`, cost `c(s, a) = a`, compact action space `[0, 1]`, and discount `1/2`.
   The unique bounded continuous value is identically `0`, attained by `f*(s) = 0`.
3. **Full-history sufficiency (Puterman Theorem 6.2.10)** producing an admissible stationary
   randomized Markov kernel with identical discounted state-action occupation measure and return.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.GeneralMDPTest

abbrev Act := Set.Icc (0 : ℝ) 1

/-- Jumping state-dependent admissible set: `[0, 1/2]` for `s < 0` and `[1/2, 1]` for `s ≥ 0`. -/
def jumpAdmissible (s : ℝ) : Set Act :=
  if s < 0 then {a : Act | a.1 ≤ 1 / 2} else {a : Act | 1 / 2 ≤ a.1}

lemma isCompact_jumpAdmissible (s : ℝ) : IsCompact (jumpAdmissible s) := by
  dsimp only [jumpAdmissible]
  split_ifs
  · exact isClosed_le continuous_subtype_val continuous_const |>.isCompact
  · exact isClosed_le continuous_const continuous_subtype_val |>.isCompact

lemma nonempty_jumpAdmissible (s : ℝ) : (jumpAdmissible s).Nonempty := by
  dsimp only [jumpAdmissible]
  split_ifs
  · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num⟩

lemma isEffrosMeasurable_jumpAdmissible : Correspondence.IsEffrosMeasurable jumpAdmissible := by
  have hl : Correspondence.IsEffrosMeasurable (fun _ : ℝ ↦ {a : Act | a.1 ≤ 1 / 2}) :=
    Correspondence.isEffrosMeasurable_const _
  have hr : Correspondence.IsEffrosMeasurable (fun _ : ℝ ↦ {a : Act | 1 / 2 ≤ a.1}) :=
    Correspondence.isEffrosMeasurable_const _
  intro U hU
  have hs : MeasurableSet {s : ℝ | s < 0} := measurableSet_Iio
  have heq : {s : ℝ | (jumpAdmissible s ∩ U).Nonempty} =
      ({s : ℝ | s < 0} ∩ {s : ℝ | ({a : Act | a.1 ≤ 1 / 2} ∩ U).Nonempty}) ∪
        ({s : ℝ | s < 0}ᶜ ∩ {s : ℝ | ({a : Act | 1 / 2 ≤ a.1} ∩ U).Nonempty}) := by
    ext s
    by_cases h : s < 0 <;> simp [jumpAdmissible, h]
  rw [heq]
  exact (hs.inter (hl U hU)).union (hs.compl.inter (hr U hU))

/-- Affine mixture transition kernel `P(· | s, a) = (1 - a) δ_{-1} + a δ_1`. -/
noncomputable def mixKernel : Kernel (ℝ × Act) ℝ where
  toFun p :=
    ENNReal.ofReal (1 - p.2.1) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal p.2.1 • Measure.dirac (1 : ℝ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    change Measurable (fun p : ℝ × Act ↦
      ENNReal.ofReal (1 - p.2.1) * Measure.dirac (-1 : ℝ) B +
        ENNReal.ofReal p.2.1 * Measure.dirac (1 : ℝ) B)
    have hval : Measurable (fun p : ℝ × Act ↦ p.2.1) :=
      measurable_subtype_coe.comp measurable_snd
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hval)).mul_const _).add
      ((ENNReal.measurable_ofReal.comp hval).mul_const _)

instance : IsMarkovKernel mixKernel := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  change (ENNReal.ofReal (1 - p.2.1) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal p.2.1 • Measure.dirac (1 : ℝ)) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [p.2.2.2]) p.2.2.1]
  simp

/-- General discounted MDP with discontinuous state-dependent action sets on `ℝ`. -/
noncomputable def jumpMDP : GeneralMDP ℝ Act where
  transition := mixKernel
  isMarkov_transition := inferInstance
  admissible := jumpAdmissible
  nonempty_admissible := nonempty_jumpAdmissible
  isCompact_admissible := isCompact_jumpAdmissible
  isEffrosMeasurable_admissible := isEffrosMeasurable_jumpAdmissible
  cost _ a := a.1
  measurable_cost := measurable_subtype_coe.comp measurable_snd
  bounded_cost := ⟨1, fun _ a ↦ by
    rw [abs_of_nonneg a.2.1]
    exact a.2.2⟩
  discount := 1 / 2
  discount_lt_one := by norm_num

lemma mixKernel_integral (v : BoundedMeasurable ℝ) (p : ℝ × Act) :
    ∫ s', v s' ∂mixKernel p = (1 - p.2.1) * v (-1) + p.2.1 * v 1 := by
  change ∫ s', v s' ∂(ENNReal.ofReal (1 - p.2.1) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal p.2.1 • Measure.dirac (1 : ℝ)) = _
  rw [integral_add_measure ((v.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((v.integrable _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith [p.2.2.2]), ENNReal.toReal_ofReal p.2.2.1]

lemma setwiseContinuous_jumpMDP : jumpMDP.SetwiseContinuousInAction := by
  intro v s
  have heq : (fun a : Act ↦ ∫ s', v s' ∂jumpMDP.transition (s, a)) =
      fun a : Act ↦ (1 - a.1) * v (-1) + a.1 * v 1 := by
    funext a
    exact mixKernel_integral v (s, a)
  rw [heq]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

/-- Exact closed-form optimal value function: `0` for `s < 0` and `2/3` for `s ≥ 0`. -/
noncomputable def exactValue : BoundedMeasurable ℝ where
  toFun s := if s < 0 then 0 else 2 / 3
  measurable_toFun := Measurable.ite measurableSet_Iio measurable_const measurable_const
  exists_bound := ⟨1, fun s ↦ by split_ifs <;> norm_num⟩

theorem optimalValueBM_jumpMDP_eq :
    jumpMDP.optimalValueBM (fun _ ↦ continuous_subtype_val) setwiseContinuous_jumpMDP =
      exactValue := by
  symm
  refine jumpMDP.optimalValueBM_unique (fun _ ↦ continuous_subtype_val) setwiseContinuous_jumpMDP ?_
  ext s
  change ParametricOptimization.minimumValue jumpAdmissible
    (Function.uncurry (jumpMDP.actionValue exactValue)) s = exactValue s
  have hQ (a : Act) : jumpMDP.actionValue exactValue s a = (4 / 3 : ℝ) * a.1 := by
    change a.1 + (1 / 2 : ℝ) * ∫ s', exactValue s' ∂mixKernel (s, a) = _
    rw [mixKernel_integral exactValue (s, a)]
    have hneg : exactValue (-1) = 0 := by
      change (if (-1 : ℝ) < 0 then (0 : ℝ) else 2 / 3) = 0; norm_num
    have hpos : exactValue 1 = 2 / 3 := by
      change (if (1 : ℝ) < 0 then (0 : ℝ) else 2 / 3) = 2 / 3; norm_num
    rw [hneg, hpos]
    ring
  by_cases hs : s < 0
  · have hval : exactValue s = 0 := by change (if s < 0 then (0 : ℝ) else 2 / 3) = 0; simp [hs]
    rw [hval]
    have hleast :
        IsLeast ((fun a : Act ↦ jumpMDP.actionValue exactValue s a) '' jumpAdmissible s) 0 := by
      refine ⟨⟨⟨0, by norm_num, by norm_num⟩, by simp [jumpAdmissible, hs], ?_⟩, ?_⟩
      · dsimp only; rw [hQ]; norm_num
      · rintro _ ⟨a, _, rfl⟩; dsimp only; rw [hQ]; linarith [a.2.1]
    exact hleast.csInf_eq
  · have hval : exactValue s = 2 / 3 := by
      change (if s < 0 then (0 : ℝ) else 2 / 3) = 2 / 3; simp [hs]
    rw [hval]
    have hleast : IsLeast ((fun a : Act ↦ jumpMDP.actionValue exactValue s a) '' jumpAdmissible s)
        (2 / 3) := by
      refine ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, by simp [jumpAdmissible, hs], ?_⟩, ?_⟩
      · dsimp only; rw [hQ]; norm_num
      · rintro _ ⟨a, ha, rfl⟩
        have hage : (1 / 2 : ℝ) ≤ a.1 := by simpa [jumpAdmissible, hs] using ha
        dsimp only; rw [hQ]
        linarith
    exact hleast.csInf_eq

/-- Weakly continuous (Feller) MDP on `ℝ` with continuous deterministic transition
`s' = (1/2) * s + a` and cost `c(s, a) = a`. -/
noncomputable def fellerMDP : GeneralMDP ℝ Act :=
  GeneralMDP.ofCompactAction
    { transition := Kernel.deterministic
        (fun p : ℝ × Act ↦ (1 / 2 : ℝ) * p.1 + p.2.1)
        ((measurable_const.mul measurable_fst).add (measurable_subtype_coe.comp measurable_snd))
      isMarkov_transition := inferInstance }
    (fun _ a ↦ a.1)
    (measurable_subtype_coe.comp measurable_snd)
    ⟨1, fun _ a ↦ by rw [abs_of_nonneg a.2.1]; exact a.2.2⟩
    (1 / 2)
    (by norm_num)

lemma weaklyContinuous_fellerMDP : fellerMDP.WeaklyContinuousTransition := by
  intro v
  have heq : (fun p : ℝ × Act ↦ ∫ s', v s' ∂fellerMDP.transition p) =
      fun p : ℝ × Act ↦ v ((1 / 2 : ℝ) * p.1 + p.2.1) := by
    funext p
    change ∫ s', v s' ∂Measure.dirac ((1 / 2 : ℝ) * p.1 + p.2.1) = _
    exact integral_dirac _ _
  rw [heq]
  exact v.continuous.comp
    ((continuous_const.mul continuous_fst).add (continuous_subtype_val.comp continuous_snd))

lemma upperHemicontinuous_fellerMDP : UpperHemicontinuous fellerMDP.admissible :=
  fun _ _ hU ↦ Filter.Eventually.of_forall fun _ ↦ hU

lemma lowerHemicontinuous_fellerMDP : LowerHemicontinuous fellerMDP.admissible :=
  fun _ _ h ↦ Filter.Eventually.of_forall fun _ ↦ h

theorem optimalValueCB_fellerMDP_eq_zero :
    fellerMDP.optimalValueCB
      (continuous_subtype_val.comp continuous_snd)
      weaklyContinuous_fellerMDP
      upperHemicontinuous_fellerMDP
      lowerHemicontinuous_fellerMDP = 0 := by
  symm
  refine fellerMDP.optimalValueCB_unique _ _ _ _ ?_
  ext s
  change ParametricOptimization.minimumValue (fun _ : ℝ ↦ (Set.univ : Set Act))
    (Function.uncurry (fellerMDP.actionValue (0 : ℝ →ᵇ ℝ))) s = 0
  have hQ (a : Act) : fellerMDP.actionValue (0 : ℝ →ᵇ ℝ) s a = a.1 := by
    simp only [GeneralMDP.actionValue, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
      integral_zero, mul_zero, add_zero]
    rfl
  have hleast : IsLeast
      ((fun a : Act ↦ fellerMDP.actionValue (0 : ℝ →ᵇ ℝ) s a) '' Set.univ) 0 := by
    refine ⟨⟨⟨0, by norm_num, by norm_num⟩, Set.mem_univ _, ?_⟩, ?_⟩
    · dsimp only; rw [hQ]
    · rintro _ ⟨a, _, rfl⟩; dsimp only; rw [hQ]; exact a.2.1
  exact hleast.csInf_eq

/-- Suboptimal admissible policy `a = 1` starting at `s = 1` pays `2 > 2/3`. -/
theorem suboptimal_policy_strictly_worse :
    jumpMDP.optimalValueBM (fun _ ↦ continuous_subtype_val) setwiseContinuous_jumpMDP 1 <
      jumpMDP.discountedReturn
        (GeneralMDP.deterministicPolicy (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
          measurable_const)
        (Measure.dirac 1) := by
  rw [optimalValueBM_jumpMDP_eq]
  have hlhs : exactValue 1 = 2 / 3 := by
    change (if (1 : ℝ) < 0 then (0 : ℝ) else 2 / 3) = 2 / 3; norm_num
  have hstage (n : ℕ) :
      jumpMDP.stageCost
        (GeneralMDP.deterministicPolicy (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
          measurable_const)
        (Measure.dirac 1) n = 1 := by
    rw [jumpMDP.stageCost_eq_integral_jointMarginal]
    have hdet : jumpMDP.jointMarginal
        (GeneralMDP.deterministicPolicy (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
          measurable_const)
        (Measure.dirac 1) n =
      jumpMDP.stateMarginal
        (GeneralMDP.deterministicPolicy (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
          measurable_const)
        (Measure.dirac 1) n ⊗ₘ
          Kernel.deterministic (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
            measurable_const :=
      jumpMDP.jointMarginal_stationary_eq_compProd _ _ _
    rw [hdet]
    have hbd : Integrable (fun p : ℝ × Act ↦ p.2.1)
        (jumpMDP.stateMarginal
          (GeneralMDP.deterministicPolicy (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
            measurable_const)
          (Measure.dirac 1) n ⊗ₘ
            Kernel.deterministic (fun _ : ℝ ↦ (⟨1, by norm_num, by norm_num⟩ : Act))
              measurable_const) :=
      Integrable.of_bound (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg p.2.2.1]; exact p.2.2.2)
    change ∫ p : ℝ × Act, p.2.1 ∂_ = 1
    rw [Measure.integral_compProd hbd]
    simp [Kernel.deterministic_apply]
  rw [hlhs, GeneralMDP.discountedReturn]
  simp_rw [hstage, mul_one]
  change (2 / 3 : ℝ) < ∑' n : ℕ, ((1 / 2 : ℝ) ^ n)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Instantiate the general Carathéodory / Schäl optimal stationary policy existence theorem. -/
theorem jumpMDP_has_optimal_stationary_policy :
    ∃ (f : ℝ → Act) (hf : Measurable f),
      (∀ s, f s ∈ jumpAdmissible s) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        jumpMDP.discountedReturn (GeneralMDP.deterministicPolicy f hf) μ =
          ∫ s, exactValue s ∂μ) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := ℝ) (A := Act))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure ℝ) [IsProbabilityMeasure μ],
        jumpMDP.IsAdmissiblePolicy π →
        jumpMDP.discountedReturn (GeneralMDP.deterministicPolicy f hf) μ ≤
          jumpMDP.discountedReturn π μ) := by
  obtain ⟨f, hf, hmem, _, hret, hopt⟩ :=
    jumpMDP.exists_optimal_stationary_policy_of_caratheodory
      (fun _ ↦ continuous_subtype_val) setwiseContinuous_jumpMDP
  rw [optimalValueBM_jumpMDP_eq] at hret
  exact ⟨f, hf, hmem, hret, hopt⟩

/-- Instantiate the general Feller / Maitra optimal stationary policy existence theorem. -/
theorem fellerMDP_has_optimal_stationary_policy :
    ∃ (f : ℝ → Act) (hf : Measurable f),
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        fellerMDP.discountedReturn (GeneralMDP.deterministicPolicy f hf) μ = 0) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := ℝ) (A := Act))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure ℝ) [IsProbabilityMeasure μ],
        fellerMDP.IsAdmissiblePolicy π →
        0 ≤ fellerMDP.discountedReturn π μ) := by
  obtain ⟨f, hf, _, _, hret, hopt⟩ :=
    fellerMDP.exists_optimal_stationary_policy_of_feller
      (continuous_subtype_val.comp continuous_snd)
      weaklyContinuous_fellerMDP
      upperHemicontinuous_fellerMDP
      lowerHemicontinuous_fellerMDP
  have hv := optimalValueCB_fellerMDP_eq_zero
  have hret0 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      fellerMDP.discountedReturn (GeneralMDP.deterministicPolicy f hf) μ = 0 := by
    rw [hret μ, hv]; simp
  refine ⟨f, hf, hret0, fun π _ _ μ _ hπ ↦ ?_⟩
  rw [← hret0 μ]
  exact hopt π μ hπ

/-- Instantiate the general stationary randomized occupancy-sufficiency theorem on `jumpMDP`. -/
theorem jumpMDP_stationary_sufficiency
    (π : ControlledMarkovProcess.StateActionPolicy (S := ℝ) (A := Act))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (hπ : jumpMDP.IsAdmissiblePolicy π) :
    ∃ (κ : Kernel ℝ Act) (_ : IsMarkovKernel κ),
      jumpMDP.IsAdmissibleStationary κ ∧
      jumpMDP.occupationMeasure (GeneralMDP.stationaryPolicy κ) (Measure.dirac 1) =
        jumpMDP.occupationMeasure π (Measure.dirac 1) ∧
      jumpMDP.discountedReturn (GeneralMDP.stationaryPolicy κ) (Measure.dirac 1) =
        jumpMDP.discountedReturn π (Measure.dirac 1) :=
  jumpMDP.stationary_realization_of_history_policy π (Measure.dirac 1) hπ

#print axioms OptimizationDynamics.GeneralMDP.discountedReturn_eq_integral_tsum
#print axioms OptimizationDynamics.GeneralMDP.integral_le_discountedReturn_of_bellman_le
#print axioms OptimizationDynamics.GeneralMDP.discountedReturn_le_integral_of_bellman_ge
#print axioms OptimizationDynamics.GeneralMDP.bellmanOperatorBM_contracting
#print axioms OptimizationDynamics.GeneralMDP.exists_optimal_stationary_policy_of_caratheodory
#print axioms OptimizationDynamics.GeneralMDP.bellmanOperatorCB_contracting
#print axioms OptimizationDynamics.GeneralMDP.exists_optimal_stationary_policy_of_feller
#print axioms OptimizationDynamics.GeneralMDP.stationary_realization_of_history_policy

end OptimizationDynamics.GeneralMDPTest
