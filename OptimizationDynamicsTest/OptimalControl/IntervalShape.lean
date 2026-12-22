/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.IntervalShape
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual physical interval shapes, PDE states and boundary derivatives

Original physical integrals and nonstationary competitor domains check the
constructed optimum. Native material and Eulerian derivatives have different
values, including the moving boundary. The lower admissible length bound is
essential: a shorter excluded interval has strictly smaller original cost.
An actual feasible extension agrees inside the PDE domain and differs outside,
checking the scope of native state uniqueness.
-/

noncomputable section
open MeasureTheory Set
open OptimizationDynamics.IntervalShape
namespace OptimizationDynamicsTest.IntervalShape

example : (1 : ℝ) ∈ domain (3 / 2) ∧ (2 : ℝ) ∉ domain (3 / 2) ∧
    (2 : ℝ) ∈ domain 3 := by
  norm_num [domain]

example : (volume : Measure ℝ).real (domain (3 / 2)) = 3 / 2 ∧
    (volume : Measure ℝ).real (domain 3) = 3 := by
  constructor <;> apply domain_volume <;> norm_num

example : StateEquation 2 (state 2) := state_equation 2

example : state (3 / 2) 1 = 1 / 4 ∧ state 2 1 = 1 / 2 ∧ state 3 1 = 1 := by
  norm_num [state]

example : state 2 0 = 0 ∧ state 2 2 = 0 ∧ deriv (state 2) 2 = -1 := by
  rw [deriv_state]
  norm_num [state]

example : (∫ x in 0..2, (state 2 x - 1 / 2) ^ 2) = (1 / 10 : ℝ) := by
  have h := reducedCost_formula 2
  norm_num [reducedCost, cost] at h
  linarith

example : cost 2 (state 2) = (2 / 15 : ℝ) ∧
    cost (3 / 2) (state (3 / 2)) = (361 / 2560 : ℝ) ∧
      cost 3 (state 3) = (31 / 80 : ℝ) := by
  change reducedCost 2 = _ ∧ reducedCost (3 / 2) = _ ∧ reducedCost 3 = _
  norm_num [reducedCost_formula]

example : reducedCost (3 / 2) - reducedCost 2 = (59 / 7680 : ℝ) := by
  norm_num [reducedCost_gap]

example : cost 2 (state 2) < cost (3 / 2) (state (3 / 2)) ∧
    cost 2 (state 2) < cost 3 (state 3) := by
  change reducedCost 2 < reducedCost (3 / 2) ∧ reducedCost 2 < reducedCost 3
  norm_num [reducedCost_formula]

example {l : ℝ} (hl : l ∈ Icc (3 / 2 : ℝ) 3) {y : ℝ → ℝ}
    (hy : StateEquation l y) :
    cost 2 (state 2) ≤ cost l y ∧ (cost l y = cost 2 (state 2) ↔ l = 2) :=
  ⟨original_cost_minimal hl.1 hy, original_cost_eq_minimum_iff hl.1 hy⟩

example {y : ℝ → ℝ} (hy : StateEquation 2 y) : y 1 = 1 / 2 := by
  rw [state_unique (by norm_num : (0 : ℝ) < 2) hy (by norm_num : (1 : ℝ) ∈ Icc 0 2)]
  norm_num [state]

example : reducedCost 1 = (31 / 240 : ℝ) ∧ reducedCost 1 < reducedCost 2 := by
  norm_num [reducedCost_formula]

example : BijOn (deformation 2) (Ioo (0 : ℝ) 1) (domain 2) :=
  deformation_bijOn (by norm_num)

example : deformation 2 (1 / 4) = (1 / 2 : ℝ) ∧
    materialState 2 (1 / 4) = (3 / 8 : ℝ) := by
  norm_num [deformation, materialState_formula]

example : HasDerivAt (fun l ↦ materialState l (1 / 4)) (3 / 8) 2 := by
  convert! hasDerivAt_materialState 2 (1 / 4) using 1
  norm_num

example : HasDerivAt (fun l ↦ state l (1 / 2)) (1 / 4) 2 := by
  convert! hasDerivAt_shape 2 (1 / 2) using 1
  norm_num [shapeDerivative]

example : HasDerivAt (fun l ↦ materialState l 1) 0 2 ∧
    HasDerivAt (fun l ↦ state l 2) 1 2 := by
  refine ⟨(material_boundary_derivative 2).2, ?_⟩
  convert! hasDerivAt_shape 2 2 using 1
  norm_num [shapeDerivative]

example : shapeDerivative 2 = 1 ∧ shapeDerivative 2 ≠ 0 ∧
    shapeDerivative 2 = -deriv (state 2) 2 := by
  rw [deriv_state]
  norm_num [shapeDerivative]

example : HasDerivAt reducedCost 0 2 := by
  convert! hasDerivAt_reducedCost 2 using 1
  norm_num

example : HasDerivAt reducedCost (35 / 48) 3 := by
  convert! hasDerivAt_reducedCost 3 using 1
  norm_num

example : ¬BijOn (deformation 0) (Ioo (0 : ℝ) 1) (domain 0) := by
  intro h
  have hm := h.mapsTo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  norm_num [deformation, domain] at hm

private def alternate (x : ℝ) : ℝ := state 2 x + (max 0 (x - 3)) ^ 3

private lemma alternate_eq (x : ℝ) (hx : x ≤ 3) : alternate x = state 2 x := by
  simp [alternate, max_eq_left (by linarith : x - 3 ≤ 0)]

private lemma alternate_eventuallyEq {x : ℝ} (hx : x < 3) :
    alternate =ᶠ[nhds x] state 2 := by
  filter_upwards [Iio_mem_nhds hx] with s hs
  exact alternate_eq s hs.le

private lemma alternate_deriv {x : ℝ} (hx : x < 3) :
    deriv alternate x = deriv (state 2) x :=
  (alternate_eventuallyEq hx).deriv_eq

private lemma alternate_equation : StateEquation 2 alternate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold alternate state
    fun_prop
  · have he : EqOn (deriv alternate) (fun x ↦ 1 - x) (Icc (0 : ℝ) 2) := by
      intro x hx
      rw [alternate_deriv (by linarith [hx.2] : x < 3), deriv_state]
      norm_num
    exact (by fun_prop : Continuous (fun x : ℝ ↦ 1 - x)).continuousOn.congr he
  · intro x hx
    rw [alternate_deriv (by linarith [hx.2] : x < 3), deriv_state]
    exact (hasDerivAt_state 2 x).congr_of_eventuallyEq
      (alternate_eventuallyEq (by linarith [hx.2] : x < 3))
  · intro x hx
    have he : deriv alternate =ᶠ[nhds x] fun s ↦ 1 - s := by
      filter_upwards [Iio_mem_nhds (by linarith [hx.2] : x < 3)] with s hs
      rw [alternate_deriv hs, deriv_state]
      norm_num
    convert! ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_of_eventuallyEq he
      using 1
    norm_num
  · norm_num [alternate, state]
  · norm_num [alternate, state]

example : StateEquation 2 alternate ∧ EqOn alternate (state 2) (Icc 0 2) ∧
    alternate 4 ≠ state 2 4 := by
  refine ⟨alternate_equation, state_unique (by norm_num) alternate_equation, ?_⟩
  norm_num [alternate, state]

end OptimizationDynamicsTest.IntervalShape
