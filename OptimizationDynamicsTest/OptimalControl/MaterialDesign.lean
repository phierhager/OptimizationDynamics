/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.MaterialDesign.TwoCell
import Mathlib.Tactic

/-!
# Independent physical material-design checks

The physical domain is (0,1), the original phases are 1 and 3, and half
of the domain may use the high phase. The native physical integral and
actual transmission states distinguish density and binary designs.
-/

noncomputable section
open MeasureTheory Set
open OptimizationDynamics.MaterialDesign

private def leftState (a b : ℝ) : ℝ → ℝ :=
  cellState (1 / 2) a (interfaceValue (1 / 2) a b)

private def rightState (a b : ℝ) : ℝ → ℝ :=
  cellState (1 / 2) b (interfaceValue (1 / 2) a b)

-- These are actual original PDE states for three different material layouts.
example : TransmissionState (1 / 2) 3 1 (leftState 3 1) (rightState 3 1) :=
  constructed_transmission (by norm_num) (by norm_num) (by norm_num)

example : TransmissionState (1 / 2) 1 3 (leftState 1 3) (rightState 1 3) :=
  constructed_transmission (by norm_num) (by norm_num) (by norm_num)

example : TransmissionState (1 / 2) 2 2 (leftState 2 2) (rightState 2 2) :=
  constructed_transmission (by norm_num) (by norm_num) (by norm_num)

example : cost (1 / 2) (leftState 2 2) (rightState 2 2) = (1 / 24 : ℝ) := by
  change compliance (1 / 2) 2 2 = _
  rw [compliance_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : cost (1 / 2) (leftState 3 1) (rightState 3 1) = (13 / 288 : ℝ) := by
  change compliance (1 / 2) 3 1 = _
  rw [compliance_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : cost (1 / 2) (leftState 1 1) (rightState 1 1) = (1 / 12 : ℝ) := by
  change compliance (1 / 2) 1 1 = _
  rw [compliance_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : compliance (1 / 2) 1 3 - compliance (1 / 2) 2 2 = (1 / 288 : ℝ) := by
  convert! binary_density_gap (l := (1 / 2 : ℝ)) (α := 1) (β := 3)
    (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

-- The original volume is a physical integral, and the equal density is not binary.
example : (∫ x in (0 : ℝ)..1, conductivity (1 / 2) (1 / 2) (1 / 2) x) = (1 / 2 : ℝ) := by
  convert! conductivity_integral (l := (1 / 2 : ℝ)) (by norm_num) (1 / 2) (1 / 2) using 1 <;>
    norm_num

example : DensityFeasible 1 (1 / 2) (1 / 2) := by norm_num [DensityFeasible]
example : ¬BinaryFeasible 1 (1 / 2) (1 / 2) := by norm_num [BinaryFeasible]
example : BinaryFeasible 1 1 0 ∧ BinaryFeasible 1 0 1 := by norm_num [BinaryFeasible]

example : conductivity (1 / 2) (phase 1 3 1) (phase 1 3 0) (1 / 4) = (3 : ℝ) := by
  norm_num [conductivity, phase]
example : conductivity (1 / 2) (phase 1 3 1) (phase 1 3 0) (3 / 4) = (1 : ℝ) := by
  norm_num [conductivity, phase]

-- Reflection preserves cost but changes the physical state and flux.
example : physicalState (1 / 2) (leftState 3 1) (rightState 3 1) (1 / 4) = (1 / 24 : ℝ) := by
  norm_num [physicalState, leftState, cellState, interfaceValue]
example : physicalState (1 / 2) (leftState 1 3) (rightState 1 3) (1 / 4) = (1 / 16 : ℝ) := by
  norm_num [physicalState, leftState, cellState, interfaceValue]
example : physicalState (1 / 2) (leftState 3 1) (rightState 3 1) ≠
    physicalState (1 / 2) (leftState 1 3) (rightState 1 3) := by
  intro h
  have he := congrFun h (1 / 4)
  norm_num [physicalState, leftState, cellState, interfaceValue] at he

example : conductivity (1 / 2) 3 1 (1 / 4) *
    deriv (physicalState (1 / 2) (leftState 3 1) (rightState 3 1)) (1 / 4) = (3 / 8 : ℝ) := by
  unfold leftState rightState
  rw [physical_flux (l := (1 / 2 : ℝ)) (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (constructed_transmission (by norm_num) (by norm_num) (by norm_num))
    (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 (2 * (1 / 2))) (by norm_num)]
  norm_num [fluxIntercept]

-- Original comparisons quantify over arbitrary feasible physical states, not just the formula.
example {s t : ℝ} {u v : ℝ → ℝ} (hθ : DensityFeasible 1 s t)
    (h : TransmissionState (1 / 2) (phase 1 3 s) (phase 1 3 t) u v) :
    (1 / 24 : ℝ) ≤ cost (1 / 2) u v := by
  have hh := original_density_cost_minimal (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) ∈ Icc 0 2) hθ h
  norm_num [phase, compliance_formula (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)] at hh
  exact hh

example {s t : ℝ} {u v : ℝ → ℝ} (hθ : BinaryFeasible 1 s t)
    (h : TransmissionState (1 / 2) (phase 1 3 s) (phase 1 3 t) u v) :
    cost (1 / 2) u v = (13 / 288 : ℝ) ↔ (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  have hh := original_binary_cost_eq_iff (by norm_num) (by norm_num) (by norm_num) hθ h
  rw [compliance_formula (by norm_num) (by norm_num) (by norm_num)] at hh
  norm_num at hh
  exact hh

-- Endpoint budgets and non-unit physical domains retain their original meaning.
example : compliance (1 / 2) (phase 1 3 (0 / 2)) (phase 1 3 (0 / 2)) = (1 / 12 : ℝ) := by
  rw [density_optimum_cost (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [materialBudget]
example : compliance (1 / 2) (phase 1 3 (2 / 2)) (phase 1 3 (2 / 2)) = (1 / 36 : ℝ) := by
  rw [density_optimum_cost (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [materialBudget]
example : compliance 2 1 1 = (16 / 3 : ℝ) := by
  rw [compliance_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- The physical weak identity uses an arbitrary actual C1 Dirichlet test.
example {ψ : ℝ → ℝ} (hψ : DirichletTest (1 / 2) ψ) :
    (∫ x in (0 : ℝ)..1, conductivity (1 / 2) 3 1 x *
      deriv (physicalState (1 / 2) (leftState 3 1) (rightState 3 1)) x * deriv ψ x) =
      ∫ x in (0 : ℝ)..1, ψ x := by
  convert! weak_equation (l := (1 / 2 : ℝ)) (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (constructed_transmission (by norm_num) (by norm_num) (by norm_num)) hψ using 1 <;>
    norm_num [leftState, rightState]
