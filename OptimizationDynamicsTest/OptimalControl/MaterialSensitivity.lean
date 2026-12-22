/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.MaterialDesign.Sensitivity
import Mathlib.Tactic

/-!
# Native physical material sensitivities

Unit-domain conductivities 3 and 1 give nonzero interface and physical cost
sensitivities. Original feasible state families need no parameter-regularity
certificate. The weak equation is tested with a concrete nonzero source integral.
Material-preserving and unconstrained density variations give different derivatives.
-/

noncomputable section
open MeasureTheory Set
open OptimizationDynamics.MaterialDesign

private def stateLeft (a : ℝ) : ℝ → ℝ :=
  cellState (1 / 2) a (interfaceValue (1 / 2) a 1)
private def stateRight (a : ℝ) : ℝ → ℝ :=
  cellState (1 / 2) 1 (interfaceValue (1 / 2) a 1)
private theorem feasible (a : ℝ) (ha : 0 < a) :
    TransmissionState (1 / 2) a 1 (stateLeft a) (stateRight a) :=
  constructed_transmission (by norm_num) ha (by norm_num)

example : HasDerivAt (fun a ↦ cost (1 / 2) (stateLeft a) (stateRight a))
    (-(31 / 3456 : ℝ)) 3 := by
  convert! hasDerivAt_original_cost_family (l := (1 / 2 : ℝ)) (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) feasible using 1
  norm_num

example : HasDerivAt (fun b ↦ compliance (1 / 2) 3 b) (-(7 / 384 : ℝ)) 1 := by
  convert! hasDerivAt_compliance_right (l := (1 / 2 : ℝ)) (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

example : (∫ x in (0 : ℝ)..(1 / 2), (deriv (stateLeft 3) x) ^ 2) = (31 / 3456 : ℝ) := by
  unfold stateLeft
  rw [cell_gradient_energy (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : leftCoefficientStateDerivative (1 / 2) 3 1 (1 / 4) = (-(13 / 1152) : ℝ) := by
  norm_num [leftCoefficientStateDerivative, physicalState, leftCoefficientDerivativeLeft]
example : leftCoefficientStateDerivative (1 / 2) 3 1 (3 / 4) = (-(1 / 128) : ℝ) := by
  norm_num [leftCoefficientStateDerivative, physicalState, leftCoefficientDerivativeRight]
example : leftCoefficientStateDerivative (1 / 2) 3 1 (1 / 2) = (-(1 / 64) : ℝ) := by
  norm_num [leftCoefficientStateDerivative, physicalState, leftCoefficientDerivativeLeft]
example : leftCoefficientStateDerivative (1 / 2) 3 1 0 = 0 ∧
    leftCoefficientStateDerivative (1 / 2) 3 1 1 = 0 := by
  norm_num [leftCoefficientStateDerivative, physicalState,
    leftCoefficientDerivativeLeft, leftCoefficientDerivativeRight]

-- Differentiability follows for every original feasible family, not only its explicit formula.
example {u v : ℝ → ℝ → ℝ}
    (hf : ∀ a : ℝ, 0 < a → TransmissionState (1 / 2) a 1 (u a) (v a)) :
    HasDerivAt (fun a ↦ physicalState (1 / 2) (u a) (v a) (1 / 4)) (-(13 / 1152 : ℝ)) 3 := by
  have hh := hasDerivAt_original_state_family (l := (1 / 2 : ℝ)) (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) hf
    (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 (2 * (1 / 2)))
  norm_num [leftCoefficientStateDerivative, physicalState, leftCoefficientDerivativeLeft] at hh
  simpa only [physicalState, ite_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] using hh

-- The differentiated conductive flux includes the original state slope.
example : (3 : ℝ) * deriv (leftCoefficientDerivativeLeft (1 / 2) 3 1) (1 / 2) +
    deriv (leftCoefficientDerivativeRight (1 / 2) 3 1) (1 / 2) = -(1 / 24 : ℝ) := by
  rw [(hasDerivAt_leftCoefficientDerivativeLeft (1 / 2) 3 1 (1 / 2)).deriv,
    (hasDerivAt_leftCoefficientDerivativeRight (1 / 2) 3 1 (1 / 2)).deriv]
  norm_num
example : deriv (stateLeft 3) (1 / 2) = (1 / 24 : ℝ) := by
  unfold stateLeft
  rw [deriv_cellState]
  norm_num [interfaceValue]
example : -3 * deriv (deriv (leftCoefficientDerivativeLeft (1 / 2) 3 1)) (1 / 4) =
    (-(1 / 3) : ℝ) := by
  rw [(coefficientDerivative_second_derivative (1 / 2) 3 1 (1 / 4)).1.deriv]
  norm_num

private def testFunction : ℝ → ℝ := OptimizationDynamics.IntervalShape.state 1
private theorem test_dirichlet : DirichletTest (1 / 2) testFunction := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold testFunction OptimizationDynamics.IntervalShape.state
    fun_prop
  · unfold testFunction
    rw [OptimizationDynamics.IntervalShape.deriv_state]
    fun_prop
  · intro x _
    unfold testFunction
    rw [OptimizationDynamics.IntervalShape.deriv_state]
    exact OptimizationDynamics.IntervalShape.hasDerivAt_state 1 x
  · norm_num [testFunction, OptimizationDynamics.IntervalShape.state]
  · norm_num [testFunction, OptimizationDynamics.IntervalShape.state]

private theorem source_integral :
    (∫ x in (0 : ℝ)..1, conductivity (1 / 2) 1 0 x * deriv (stateLeft 3) x *
      deriv testFunction x) = (11 / 576 : ℝ) := by
  have he (x : ℝ) : deriv (stateLeft 3) x * deriv testFunction x =
      (5 / 24 - x / 3) * (1 / 2 - x) := by
    unfold stateLeft testFunction
    rw [deriv_cellState, OptimizationDynamics.IntervalShape.deriv_state]
    dsimp only [interfaceValue]
    ring
  have hi : (fun x ↦ conductivity (1 / 2) 1 0 x * deriv (stateLeft 3) x *
      deriv testFunction x) =
      {x : ℝ | x ≤ 1 / 2}.indicator (fun x ↦ deriv (stateLeft 3) x * deriv testFunction x) := by
    funext x
    by_cases hx : x ≤ 1 / 2
    · simp only [conductivity, ite_eq_left hx, one_mul]
      exact (Set.indicator_of_mem (show x ∈ {y : ℝ | y ≤ 1 / 2} from hx)
        (fun y : ℝ ↦ deriv (stateLeft 3) y * deriv testFunction y)).symm
    · simp only [conductivity, ite_eq_right hx, zero_mul]
      exact (Set.indicator_of_notMem (show x ∉ {y : ℝ | y ≤ 1 / 2} from hx)
        (fun y : ℝ ↦ deriv (stateLeft 3) y * deriv testFunction y)).symm
  rw [hi, intervalIntegral.integral_indicator (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
  simp_rw [he]
  let P : ℝ → ℝ := fun x ↦ 5 * x / 48 - 3 * x ^ 2 / 16 + x ^ 3 / 9
  have hd (x : ℝ) : HasDerivAt P ((5 / 24 - x / 3) * (1 / 2 - x)) x := by
    convert! ((((hasDerivAt_id x).const_mul 5).div_const 48).sub
      ((((hasDerivAt_id x).pow 2).const_mul 3).div_const 16)).add
      (((hasDerivAt_id x).pow 3).div_const 9) using 1
    dsimp only [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ (5 / 24 - x / 3) * (1 / 2 - x))).intervalIntegrable
      0 (1 / 2))]
  norm_num [P]

-- A concrete nonzero linearized weak equation across the actual physical interface.
example : (∫ x in (0 : ℝ)..1, conductivity (1 / 2) 3 1 x *
    deriv (leftCoefficientStateDerivative (1 / 2) 3 1) x * deriv testFunction x) =
      -(11 / 576 : ℝ) := by
  have hh := original_coefficientDerivative_weak_equation (l := (1 / 2 : ℝ)) (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (feasible 3 (by norm_num)) test_dirichlet
  rw [show (2 * (1 / 2) : ℝ) = 1 by norm_num, source_integral] at hh
  exact hh

-- The actual constrained optimum has a nonzero unconstrained partial derivative.
example : deriv (fun s : ℝ ↦ compliance (1 / 2) (phase 1 3 s) 2) (1 / 2) = -(1 / 48 : ℝ) := by
  rw [(hasDerivAt_density_left (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)).deriv]
  norm_num [phase]
example : deriv (fun s : ℝ ↦ compliance (1 / 2) (phase 1 3 s) 2) (1 / 2) ≠ 0 := by
  exact ne_of_lt (density_derivative_neg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2))

example : HasDerivAt (fun q : ℝ ↦ compliance (1 / 2)
    (phase 1 3 (1 / 2 + q)) (phase 1 3 (1 / 2 - q))) 0 0 := by
  exact balanced_density_transfer_derivative (l := (1 / 2 : ℝ)) (α := 1) (β := 3) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : HasDerivAt (fun q : ℝ ↦ compliance (1 / 2)
    (phase 1 3 (3 / 4 + q)) (phase 1 3 (1 / 4 - q))) (4 / 675) 0 := by
  convert! density_transfer_derivative (l := (1 / 2 : ℝ)) (α := 1) (β := 3)
    (s := 3 / 4) (t := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num [phase]
example (q : ℝ) (hq : q ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    DensityFeasible 1 (1 / 2 + q) (1 / 2 - q) := by
  dsimp [DensityFeasible]
  constructor
  · linarith [hq.1]
  constructor
  · linarith [hq.2]
  constructor
  · linarith [hq.2]
  constructor <;> linarith [hq.1]
example : compliance (1 / 2) (phase 1 3 (3 / 4)) (phase 1 3 (1 / 4)) -
    compliance (1 / 2) 2 2 = (1 / 1440 : ℝ) := by
  norm_num [phase]
  rw [compliance_formula (by norm_num) (by norm_num) (by norm_num),
    compliance_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num
example : ¬DensityFeasible 0 (1 / 10) (-(1 / 10) : ℝ) := by norm_num [DensityFeasible]
