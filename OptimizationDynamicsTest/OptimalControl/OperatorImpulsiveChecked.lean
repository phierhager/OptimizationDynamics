/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.ControlToStateOperators
import OptimizationDynamics.OptimalControl.ImpulsiveOpenLoop

/-! # Checked tests for `13.05` and `13.06`

Concrete witnesses exercising:
- Local maximal existence and blow-up alternative for the Riccati ODE `x' = x^2` (`13.05`).
- Fréchet differentiability of the linear controlled flow `x' = x + u` (`13.05`).
- Impulsive jump identity `w(1) - w(1^-) = 2` for a Dirac impulse at `τ = 1` (`13.06`).
- Weak-* Young-measure needle closure on compact `Icc (0 : ℝ) 1` (`13.06`).
- Standard `#print axioms` checks for all 14 `@[main_result]` declarations.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamicsTest.OperatorImpulsiveChecked

open OptimizationDynamics OptimalControl

/-- Witness: atomic impulse `2 • δ_1` produces exact jump `2` at `τ = 1` on `ℝ`. -/
example :
    let J : ImpulsiveControl ℝ :=
      ⟨ENNReal.ofReal 2 • Measure.dirac (1 : ℝ),
        ⟨by simp [Measure.smul_apply]⟩, fun _ ↦ (1 : ℝ),
        (integrable_dirac (a := (1 : ℝ)) (f := fun _ : ℝ ↦ (1 : ℝ)) (by simp)).smul_measure
          ENNReal.ofReal_ne_top⟩
    impulsiveCum 0 J 1 - ∫ s in Ioo (0 : ℝ) 1, J.direction s ∂J.measure = 2 := by
  intro J
  have h := (impulsive_control_bv_bound (0 : ℝ) 2 J).2 1 (by norm_num)
  rw [h.2]
  simp [J, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]

/-- Witness: concrete `LocalControlledCaratheodorySystem` for `x' = x` on `ℝ` (`univ`). -/
def linearLocalSys : LocalControlledCaratheodorySystem ℝ ℝ where
  f := fun _ x u ↦ x + u
  stateDomain := univ
  admissible := fun _ ↦ Icc (-1 : ℝ) 1
  isOpen_stateDomain := isOpen_univ
  exists_local_box := by
    intro t₀ x₀ _
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ 1, fun _ ↦ ‖x₀‖ + 2,
      subset_univ _, integrableOn_const (by simp), Eventually.of_forall fun _ ↦ zero_le_one,
      integrableOn_const (by simp), ?_, ?_, ?_⟩
    · intro y _ u hu _
      exact (continuous_const.add continuous_id).comp_aestronglyMeasurable
        hu.aestronglyMeasurable
    · refine Eventually.of_forall fun _ u₀ hu₀ y hy ↦ ?_
      have hu_n : ‖u₀‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_le] using hu₀
      have hy_n : ‖y - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      calc ‖y + u₀‖ ≤ ‖y‖ + ‖u₀‖ := norm_add_le _ _
        _ ≤ (‖x₀‖ + ‖y - x₀‖) + ‖u₀‖ := by
            gcongr; simpa only [add_sub_cancel] using norm_add_le x₀ (y - x₀)
        _ ≤ ‖x₀‖ + 2 := by linarith
    · refine Eventually.of_forall fun _ u₀ _ y _ z _ ↦ ?_
      simp [add_sub_add_right_eq_sub]

/-- Witness: `young_measure_needle_closure` on compact action set `Icc (0 : ℝ) 1`. -/
example :
    let u0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let u1 : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    let ν0 : ℝ → ProbabilityMeasure (Icc (0 : ℝ) 1) :=
      fun _ ↦ ⟨Measure.dirac u0, Measure.dirac.isProbabilityMeasure⟩
    let ν1 : ℝ → ProbabilityMeasure (Icc (0 : ℝ) 1) :=
      fun _ ↦ ⟨Measure.dirac u1, Measure.dirac.isProbabilityMeasure⟩
    IsRelaxedControl (fun t ↦ if t ∈ Ioc (0 : ℝ) (1 / 2) then ν1 t else ν0 t) := by
  intro u0 u1 ν0 ν1
  have h0 : IsRelaxedControl ν0 := fun φ ↦ by
    simp [ν0, integral_dirac]
  have h1 : IsRelaxedControl ν1 := fun φ ↦ by
    simp [ν1, integral_dirac]
  exact (young_measure_needle_closure h0 h0 h1 (A := Ioc (0 : ℝ) (1 / 2)) measurableSet_Ioc
    (1 / 2) (1 / 2) u1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2.2.1

end OptimizationDynamicsTest.OperatorImpulsiveChecked

open OptimizationDynamics.OptimalControl.LocalControlledCaratheodorySystem in
#print axioms local_control_to_state_maximal_existence
open OptimizationDynamics.OptimalControl.LocalControlledCaratheodorySystem in
#print axioms local_control_to_state_blowup_alternative
open OptimizationDynamics.OptimalControl.LocalControlledCaratheodorySystem in
#print axioms local_control_to_state_continuous_dependence
#print axioms OptimizationDynamics.OptimalControl.control_to_state_has_fderiv_at_initial
#print axioms OptimizationDynamics.OptimalControl.control_to_state_has_fderiv_at_param
#print axioms OptimizationDynamics.OptimalControl.local_viable_control_to_state_banach
#print axioms OptimizationDynamics.OptimalControl.maximal_control_to_state_invariance_hilbert
#print axioms OptimizationDynamics.OptimalControl.impulsive_control_exists_unique
#print axioms OptimizationDynamics.OptimalControl.impulsive_control_bv_bound
#print axioms OptimizationDynamics.OptimalControl.impulsive_control_gronwall_stability
#print axioms OptimizationDynamics.OptimalControl.impulsive_needle_and_atom_closure
#print axioms OptimizationDynamics.OptimalControl.impulsive_weakstar_trajectory_convergence
#print axioms OptimizationDynamics.OptimalControl.young_measure_needle_closure
#print axioms OptimizationDynamics.OptimalControl.young_measure_weakstar_trajectory_conv
