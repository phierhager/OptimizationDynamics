/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Sobolev
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Actual Sobolev states from a discontinuous interval load

The original forcing is the complex-valued indicator of [0,1] on the real line.
Its L² norm is derived from Lebesgue measure. A real scalar control acts through
this distributed load, and the target is the H² solution for three times the
forcing. The computed unconstrained optimum is one, while a nonpositive-control
constraint has the active optimum zero and a nonzero reduced derivative.
-/

noncomputable section

open MeasureTheory TemperedDistribution Set
open OptimizationDynamics.PDE.Elliptic.Bessel
open OptimizationDynamics.OptimalControl
open scoped SchwartzMap Laplacian Real ENNReal

namespace OptimizationDynamicsTest.SobolevControl

private def forcing : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) 1

private theorem norm_forcing : ‖forcing‖ = 1 := by
  rw [forcing, norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num [Measure.real, Real.volume_Icc]

private def actuator : ℝ →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight forcing

private theorem actuator_apply (u : ℝ) : actuator u = u • forcing := rfl

private theorem norm_actuator : ‖actuator‖ = 1 := by
  simp [actuator, ContinuousLinearMap.norm_smulRight_apply, norm_forcing]

/-- The constructed state has actual native H² regularity and satisfies the
original differential equation with the interval forcing. -/
example (u : ℝ) : MemSobolev 2 2 (Sobolev.state actuator forcing u) ∧
    Sobolev.state actuator forcing u - (((2 * π) ^ 2)⁻¹ : ℝ) •
      (Δ (Sobolev.state actuator forcing u)) =
        ((forcing + u • forcing : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) :=
  ⟨Sobolev.state_memSobolev _ _ _, Sobolev.state_spec _ _ _⟩

/-- The output is not the zero state: injectivity and the independently computed
norm of the original load distinguish actual tempered distributions. -/
example : solution forcing ≠ solution (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
  intro h
  have he := solution_injective h
  have hn := congrArg norm he
  rw [norm_forcing, norm_zero] at hn
  norm_num at hn

private theorem reduced_eq (u : ℝ) :
    Sobolev.reducedObjective actuator forcing (3 • forcing) 1 u =
      (1 / 2 : ℝ) * (u - 2) ^ 2 + (1 / 2 : ℝ) * u ^ 2 := by
  rw [Sobolev.reducedObjective_eq]
  have hr : actuator u - (3 • forcing - forcing) = (u - 2) • forcing := by
    rw [actuator_apply]
    module
  simp only [trackingObjective, hr, norm_smul, norm_forcing, mul_one,
    Real.norm_eq_abs, sq_abs]

private theorem unconstrained_optimal :
    Sobolev.IsOptimalControl actuator forcing (3 • forcing) 1 univ 1 := by
  apply (Sobolev.isOptimalControl_iff _ _ _ _ _ _).mpr
  refine ⟨mem_univ _, fun v _ ↦ ?_⟩
  change trackingObjective actuator (3 • forcing - forcing) 1 1 ≤
    trackingObjective actuator (3 • forcing - forcing) 1 v
  rw [← Sobolev.reducedObjective_eq, reduced_eq, reduced_eq]
  nlinarith only [sq_nonneg (v - 1)]

private theorem constrained_optimal :
    Sobolev.IsOptimalControl actuator forcing (3 • forcing) 1 (Iic 0) 0 := by
  apply (Sobolev.isOptimalControl_iff _ _ _ _ _ _).mpr
  refine ⟨by simp, fun v hv ↦ ?_⟩
  change trackingObjective actuator (3 • forcing - forcing) 1 0 ≤
    trackingObjective actuator (3 • forcing - forcing) 1 v
  rw [← Sobolev.reducedObjective_eq, reduced_eq, reduced_eq]
  have hv0 : v ≤ 0 := hv
  nlinarith only [sq_nonneg v, hv0]

/-- The original Sobolev-constrained problem, including all feasible physical
states, has the independently computed unique unconstrained control. -/
example : ∀ u, Sobolev.IsOptimalControl actuator forcing (3 • forcing) 1 univ u ↔ u = 1 := by
  obtain ⟨p, hp, huniq⟩ := Sobolev.existsUnique_optimal_control actuator forcing (3 • forcing) 1
    convex_univ isClosed_univ univ_nonempty (by norm_num)
  have he : 1 = p := huniq 1 unconstrained_optimal
  intro u
  constructor
  · intro hu
    exact (huniq u hu).trans he.symm
  · rintro rfl
    exact unconstrained_optimal

/-- A nonpositive-control constraint changes the actual optimum from one to
zero; every competing distributional H² state is included in the guarantee. -/
example : ∀ u, Sobolev.IsOptimalControl actuator forcing (3 • forcing) 1 (Iic 0) u ↔ u = 0 := by
  obtain ⟨p, hp, huniq⟩ := Sobolev.existsUnique_optimal_control actuator forcing (3 • forcing) 1
    (K := Iic (0 : ℝ)) (convex_Iic _) isClosed_Iic ⟨0, by simp⟩ (by norm_num)
  have he : 0 = p := huniq 0 constrained_optimal
  intro u
  constructor
  · intro hu
    exact (huniq u hu).trans he.symm
  · rintro rfl
    exact constrained_optimal

/-- Active constraints permit a nonzero reduced derivative. The derivative here
is computed from the independently evaluated original scalar cost. -/
example : HasFDerivAt (Sobolev.reducedObjective actuator forcing (3 • forcing) 1)
    (innerSL ℝ (-2 : ℝ)) 0 := by
  have he : Sobolev.reducedObjective actuator forcing (3 • forcing) 1 =
      fun u : ℝ ↦ (1 / 2 : ℝ) * (u - 2) ^ 2 + (1 / 2 : ℝ) * u ^ 2 := funext reduced_eq
  rw [he]
  convert! (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).sub_const 2).pow 2
    |>.const_mul (1 / 2 : ℝ)).add
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 2 |>.const_mul (1 / 2 : ℝ)) using 1
  ext
  norm_num

/-- The constrained physical state and the unconstrained physical state differ,
despite sharing the same original distributed forcing and target. -/
example : Sobolev.state actuator forcing 0 ≠ Sobolev.state actuator forcing 1 := by
  intro he
  have hl := solution_injective he
  simp only [actuator_apply, zero_smul, one_smul, add_zero] at hl
  have hf : forcing = 0 := (add_eq_left.mp hl.symm)
  have hn := congrArg norm hf
  rw [norm_forcing, norm_zero] at hn
  norm_num at hn

/-- The actual H² difference saturates the input-data stability bound. -/
example : ‖coordinate (Sobolev.state actuator forcing 1)
      (Sobolev.state_memSobolev _ _ _) -
    coordinate (Sobolev.state actuator forcing 0) (Sobolev.state_memSobolev _ _ _)‖ =
      ‖actuator‖ * ‖(1 : ℝ) - 0‖ := by
  simp only [Sobolev.state_coordinate, actuator_apply, one_smul, zero_smul, add_zero,
    add_sub_cancel_left, norm_forcing, norm_actuator, sub_zero, norm_one, mul_one]

end OptimizationDynamicsTest.SobolevControl
