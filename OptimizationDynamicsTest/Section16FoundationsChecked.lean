/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.MeasurabilityTheory
import OptimizationDynamics.OptimalControl.Stochastic.StoppingControls
import OptimizationDynamics.OptimalControl.Stochastic.PartialObsAndJump

/-! # Verification tests for Section 16.01–16.03 foundations

Concrete instantiations covering:
* `16.03`: predictable = left-continuous = continuous σ-algebra chain on a real filtered space,
  and stochastic-interval measurability.
* `16.02`: stopping-time random concatenation of `L³` predictable admissible controls on `ℝ`
  (`PredictableLpControl.concatStoppingTime`).
* `16.01`: concrete deterministic zero-rate `CompensatedPoissonDriver` verifying zero mean and
  exact Itô–Lévy isometry `0 = 0`.
* `#print axioms` on all 12 `@[main_result]` declarations.
-/

open MeasureTheory ProbabilityTheory OptimizationDynamics.OptimalControl.Stochastic
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Section16FoundationsChecked

/-- Concrete trivial filtered probability space on `Unit`. -/
private noncomputable def unitProb : Measure Unit := Measure.dirac ()

private instance : IsProbabilityMeasure unitProb := by
  unfold unitProb; infer_instance

private def unitFilt : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊤

/-- Concrete `16.03` instantiation: full σ-algebra hierarchy `predictable ≤ optional ≤ progressive`
and characterization by continuous and left-continuous adapted processes. -/
example :
    unitFilt.predictable = continuousAdaptedSigma unitFilt ∧
    unitFilt.predictable = leftContinuousSigma unitFilt ∧
    unitFilt.predictable ≤ optionalSigma unitFilt ∧
    optionalSigma unitFilt ≤ progressiveSigma unitFilt :=
  ⟨predictable_eq_generateFrom_continuous unitFilt,
   predictable_eq_generateFrom_leftContinuous unitFilt,
   predictable_le_optional unitFilt,
   optional_le_progressive unitFilt⟩

/-- Concrete `16.02` instantiation: stopping-time random concatenation of two `L³`
predictable controls on `[-1, 1]` at a constant stopping time `τ ≡ 1`. -/
example :
    let u₁ := PredictableLpControl.const (ℱ := unitFilt) (μ := unitProb) 2 3
      (c := (1 : ℝ)) (U_set := Set.Icc (-1 : ℝ) 1) (by constructor <;> norm_num)
    let u₂ := PredictableLpControl.const (ℱ := unitFilt) (μ := unitProb) 2 3
      (c := (-1 : ℝ)) (U_set := Set.Icc (-1 : ℝ) 1) (by constructor <;> norm_num)
    let u := u₁.concatStoppingTime (isStoppingTime_const unitFilt (1 : ℝ≥0)) u₂
    u.process 0 () = 1 ∧ u.process 2 () = -1 := by
  intro u₁ u₂ u
  constructor
  · change (if WithTop.some (0 : ℝ≥0) ≤ WithTop.some (1 : ℝ≥0) then (1 : ℝ) else -1) = 1
    simp
  · change (if WithTop.some (2 : ℝ≥0) ≤ WithTop.some (1 : ℝ≥0) then (1 : ℝ) else -1) = -1
    simp

/-- Concrete `16.01` instantiation: zero-intensity compensated counting driver (`N_t ≡ 0`,
`rate = 0`) verifying `integral_poissonSimpleIntegral_eq_zero` and `poissonSimpleIntegral_isometry`
on a concrete two-point grid. -/
private noncomputable def zeroDriver : CompensatedPoissonDriver unitFilt unitProb 0 where
  isProbability := inferInstance
  count := fun _ _ ↦ 0
  count_zero := fun _ ↦ rfl
  count_mono := fun _ _ _ _ ↦ le_rfl
  count_cadlag := fun _ ↦ ⟨fun _ ↦ continuousWithinAt_const,
    fun _ ↦ ⟨0, by simp only [Nat.cast_zero]; exact tendsto_const_nhds⟩⟩
  count_adapted := fun _ ↦ stronglyMeasurable_const
  isMartingale := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun s t _ ↦ ?_⟩
    simp only [Nat.cast_zero, NNReal.coe_zero, zero_mul, sub_zero]
    exact condExp_zero.eventuallyEq
  integrable_sq := fun _ ↦ by
    simp only [Nat.cast_zero, NNReal.coe_zero, zero_mul, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrable_const 0
  isMartingale_quadVar := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun s t _ ↦ ?_⟩
    simp only [Nat.cast_zero, NNReal.coe_zero, zero_mul, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact condExp_zero.eventuallyEq

example :
    let t : Fin 2 → ℝ≥0 := ![0, 1]
    let H : Fin 1 → Unit → ℝ := fun _ _ ↦ 5
    ∫ ω, zeroDriver.poissonSimpleIntegral t H ω ∂unitProb = 0 ∧
    ∫ ω, (zeroDriver.poissonSimpleIntegral t H ω) ^ 2 ∂unitProb = 0 := by
  intro t H
  have ht : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hH_meas : ∀ k, StronglyMeasurable[unitFilt (t k.castSucc)] (H k) :=
    fun _ ↦ stronglyMeasurable_const
  have hH_bd : ∀ k, ∃ C : ℝ, ∀ ω, ‖H k ω‖ ≤ C := fun _ ↦ ⟨5, fun _ ↦ by norm_num [H]⟩
  refine ⟨zeroDriver.integral_poissonSimpleIntegral_eq_zero ht hH_meas hH_bd, ?_⟩
  rw [zeroDriver.poissonSimpleIntegral_isometry ht hH_meas hH_bd]
  simp

/-! ### Axiom checks for all 12 `@[main_result]` declarations -/

#print axioms predictable_eq_generateFrom_leftContinuous
#print axioms predictable_eq_generateFrom_continuous
#print axioms predictable_le_optional
#print axioms optional_le_progressive
#print axioms predictable_eq_generateFrom_stopping_Ioi
#print axioms exists_predictable_indistinguishable_of_ae_leftContinuous
#print axioms exists_rightCont_progressive_indistinguishable_of_ae_rightContinuous
#print axioms isStronglyPredictable_piecewise_stoppingTime
#print axioms PredictableLpControl.concatStoppingTime_admissible
#print axioms PartialObsControlledProcess.ofDiscretePOMDP_measurable
#print axioms CompensatedPoissonDriver.integral_poissonSimpleIntegral_eq_zero
#print axioms CompensatedPoissonDriver.poissonSimpleIntegral_isometry

end OptimizationDynamicsTest.Section16FoundationsChecked
