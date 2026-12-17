/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.SobolevStateConstraints
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Actual physical state moments, active and inactive multipliers

The original load is the interval indicator on the real line. A native smooth
bump equals one on that interval. Testing the physical state at the elliptic
image of this bump gives an independently computed state moment. The original
H² cost, active optimum and multiplier, inactive threshold, infeasible data,
empty family and redundant active observations test the precise conclusions.
-/

noncomputable section
open MeasureTheory TemperedDistribution Set
open OptimizationDynamics.PDE.Elliptic.Bessel
open scoped SchwartzMap Laplacian Real ENNReal

namespace OptimizationDynamicsTest.StateConstraints
open OptimizationDynamics.OptimalControl

private def forcing : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) 1
private theorem norm_forcing : ‖forcing‖ = 1 := by
  rw [forcing, norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num [Measure.real, Real.volume_Icc]
private def actuator : ℝ →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight forcing
private theorem actuator_apply (u : ℝ) : actuator u = u • forcing := rfl
private def bump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
private def test : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.toSchwartzMap bump.contDiff).postcompCLM Complex.ofRealCLM
private def physicalTest : 𝓢(ℝ, ℂ) := test - (((2 * π) ^ 2)⁻¹ : ℝ) • Δ test
private theorem test_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : test x = 1 := by
  change (bump x : ℂ) = 1
  have he : bump x = 1 := bump.one_of_mem_closedBall (by
    change dist x 0 ≤ 2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2])
  simp only [he, Complex.ofReal_one]
private theorem observation_forcing : Sobolev.stateObservation physicalTest forcing = 1 := by
  rw [physicalTest, Sobolev.observation_elliptic_test]
  rw [Lp.toTemperedDistribution_apply]
  have hi : (∫ x, test x • forcing x) =
      ∫ x, ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) x := by
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℂ))]
      with x hx
    rw [show forcing x = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x from hx]
    by_cases hmem : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hmem, test_one hmem, one_smul]
    · rw [indicator_of_notMem hmem, smul_zero]
  rw [hi, integral_indicator measurableSet_Icc]
  norm_num [Measure.real, Real.volume_Icc]
private theorem actual_observation (u : ℝ) :
    (Sobolev.state actuator 0 u physicalTest).re = u := by
  change Sobolev.stateObservation physicalTest (0 + actuator u) = u
  change Sobolev.stateObservation physicalTest (0 + u • forcing) = u
  simp only [zero_add, map_smul, smul_eq_mul, observation_forcing, mul_one]
private theorem actual_objective (u : ℝ) :
    Sobolev.reducedObjective actuator 0 (3 • forcing) 1 u =
      (1 / 2 : ℝ) * (u - 3) ^ 2 + (1 / 2 : ℝ) * u ^ 2 := by
  rw [Sobolev.reducedObjective_eq]
  have he : actuator u - (3 • forcing - 0) = (u - 3) • forcing := by
    change u • forcing - (3 • forcing - 0) = _
    module
  simp only [trackingObjective, he, norm_smul, norm_forcing, mul_one,
    Real.norm_eq_abs, sq_abs]
private theorem actual_gradient (u : ℝ) :
    trackingGradient actuator (3 • forcing - 0) 1 u = 2 * u - 3 := by
  have hf : HasFDerivAt (Sobolev.reducedObjective actuator 0 (3 • forcing) 1)
      (innerSL ℝ (2 * u - 3 : ℝ)) u := by
    rw [show Sobolev.reducedObjective actuator 0 (3 • forcing) 1 =
      (fun v : ℝ ↦ (1 / 2 : ℝ) * (v - 3) ^ 2 + (1 / 2 : ℝ) * v ^ 2)
      from funext actual_objective]
    convert! ((((hasFDerivAt_id (𝕜 := ℝ) u).sub_const 3).pow 2).const_mul (1 / 2 : ℝ)).add
      (((hasFDerivAt_id (𝕜 := ℝ) u).pow 2).const_mul (1 / 2 : ℝ)) using 1
    ext
    simp only [innerSL_apply_apply, Real.inner_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, id_eq]
    ring
  have he := congrArg (fun l : ℝ →L[ℝ] ℝ ↦ l 1)
    ((Sobolev.hasFDerivAt_reducedObjective actuator 0 (3 • forcing) 1 u).unique hf)
  simpa only [innerSL_apply_apply, Real.inner_apply, mul_one] using he

private theorem active_kkt : Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 1) 1 (fun _ ↦ 1) := by
  refine ⟨mem_univ _, ?_, (fun _ ↦ by norm_num), ?_, ?_⟩
  · intro i
    rw [actual_observation]
  · intro i
    rw [actual_observation]
    norm_num
  · intro v hv
    have ho : Sobolev.stateObservation physicalTest (actuator (v - 1)) = v - 1 := by
      simpa only [Sobolev.state, ← Sobolev.stateObservation_apply, zero_add] using
        actual_observation (v - 1)
    simp only [actual_gradient, Real.inner_apply, Finset.univ_unique,
      Finset.sum_singleton, one_mul, ho]
    norm_num

example : (Sobolev.state actuator 0 1 physicalTest).re = 1 := actual_observation 1
example : Sobolev.IsStateConstrainedOptimal actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 1) 1 :=
  active_kkt.optimal convex_univ (by norm_num)
example : Sobolev.reducedObjective actuator 0 (3 • forcing) 1 1 = 5 / 2 := by
  rw [actual_objective]
  norm_num
example : trackingGradient actuator (3 • forcing - 0) 1 1 = -1 := by
  rw [actual_gradient]
  norm_num

/-- The original distributional PDE and native H² regularity hold for every competing control. -/
example (u : ℝ) : MemSobolev 2 2 (Sobolev.state actuator 0 u) ∧
    ellipticOperator (Sobolev.state actuator 0 u) =
      ((u • forcing : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) := by
  refine ⟨Sobolev.state_memSobolev _ _ _, ?_⟩
  simpa only [zero_add, actuator_apply] using Sobolev.state_spec actuator 0 u

/-- Strict feasibility is computed on the original physical state, before obtaining multipliers. -/
example : ∃ v ∈ (univ : Set ℝ), ∀ _ : Unit,
    (Sobolev.state actuator 0 v physicalTest).re < 1 := by
  exact ⟨0, mem_univ _, fun _ ↦ by rw [actual_observation]; norm_num⟩

/-- Uniqueness applies to the control, with comparisons against every feasible original state. -/
example (u : ℝ) : Sobolev.IsStateConstrainedOptimal actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 1) u ↔ u = 1 := by
  obtain ⟨p, hp, huniq⟩ := Sobolev.existsUnique_stateConstrainedOptimal actuator 0
    (3 • forcing) 1 convex_univ isClosed_univ (fun _ : Unit ↦ physicalTest) (fun _ ↦ 1)
      ⟨0, mem_univ _, fun _ ↦ by rw [actual_observation]; norm_num⟩ (by norm_num)
  have ha := active_kkt.optimal convex_univ (by norm_num)
  have he := huniq 1 ha
  exact ⟨fun hu ↦ (huniq u hu).trans he.symm, fun h ↦ h ▸ ha⟩

/-- A single nonzero physical observer determines the active scalar multiplier. -/
example (q : Unit → ℝ) (hq : Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 1) 1 q) : q () = 1 := by
  have he := congrArg (fun l : ℝ →L[ℝ] ℝ ↦ l 1) hq.stationarity_univ
  have ho : Sobolev.stateObservation physicalTest (actuator 1) = 1 := by
    simpa only [Sobolev.state, ← Sobolev.stateObservation_apply, zero_add] using
      actual_observation 1
  have hg : trackingGradient actuator (3 • forcing - 0) 1 1 = -1 := by
    rw [actual_gradient]
    norm_num
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, hg, Real.inner_apply, ho, Finset.univ_unique,
    Finset.sum_singleton, zero_apply, smul_eq_mul, mul_one] at he
  linarith only [he]

/-- Enlarging the physical threshold makes the unconstrained optimum feasible. -/
private theorem inactive_kkt : Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 2) (3 / 2) (fun _ ↦ 0) := by
  refine ⟨mem_univ _, ?_, (fun _ ↦ le_rfl), (fun _ ↦ by simp), fun v _ ↦ ?_⟩
  · intro i
    rw [actual_observation]
    norm_num
  · simp only [actual_gradient, zero_mul, Finset.sum_const_zero, add_zero, Real.inner_apply]
    norm_num

example : Sobolev.IsStateConstrainedOptimal actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 2) (3 / 2) :=
  inactive_kkt.optimal convex_univ (by norm_num)

example (q : Unit → ℝ) (hq : Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ
    (fun _ : Unit ↦ physicalTest) (fun _ ↦ 2) (3 / 2) q) : q () = 0 :=
  hq.multiplier_eq_zero_of_strict () (by rw [actual_observation]; norm_num)

/-- The original forcing contributes to the state moment rather than disappearing in reduction. -/
example (u : ℝ) : (Sobolev.state actuator forcing u physicalTest).re = 1 + u := by
  change Sobolev.stateObservation physicalTest (forcing + u • forcing) = 1 + u
  simp only [map_add, map_smul, observation_forcing, smul_eq_mul, mul_one]

/-- A zero actuator and an incompatible physical threshold give an infeasible PDE problem. -/
example : ¬ ∃ (u : ℝ) (y : 𝓢'(ℝ, ℂ)),
    ellipticOperator y = ((forcing + (0 : ℝ →L[ℝ] Lp ℂ 2 volume) u : Lp ℂ 2 volume) :
      𝓢'(ℝ, ℂ)) ∧ (y physicalTest).re ≤ 0 := by
  rintro ⟨u, y, he, hs⟩
  have ho := Sobolev.observation_of_equation physicalTest _ he
  simp only [zero_apply, add_zero, observation_forcing] at ho
  linarith

/-- Empty observation families retain the actual unconstrained minimizer. -/
example : Sobolev.IsStateConstrainedOptimal actuator 0 (3 • forcing) 1 univ
    (fun _ : Empty ↦ physicalTest) (fun _ ↦ 1) (3 / 2) := by
  apply Sobolev.IsStateKKT.optimal convex_univ (by norm_num)
    (q := fun _ : Empty ↦ 0)
  refine ⟨mem_univ _, (fun i ↦ nomatch i), (fun i ↦ nomatch i),
    (fun i ↦ nomatch i), fun v _ ↦ ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, actual_gradient, Real.inner_apply]
  norm_num

/-- Redundant active observations have distinct valid multiplier vectors. -/
private theorem redundant_kkt (q : Bool → ℝ) (hn : ∀ i, 0 ≤ q i)
    (hs : q false + q true = 1) :
    Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ (fun _ : Bool ↦ physicalTest)
      (fun _ ↦ 1) 1 q := by
  refine ⟨mem_univ _, (fun _ ↦ by rw [actual_observation]), hn,
    (fun _ ↦ by rw [actual_observation]; norm_num), fun v _ ↦ ?_⟩
  have ho : Sobolev.stateObservation physicalTest (actuator (v - 1)) = v - 1 := by
    simpa only [Sobolev.state, ← Sobolev.stateObservation_apply, zero_add] using
      actual_observation (v - 1)
  simp only [actual_gradient, Real.inner_apply, Fintype.sum_bool, ho]
  have he := congrArg (fun t : ℝ ↦ t * (v - 1)) hs
  nlinarith only [he]

/-- Two different multiplier vectors satisfy the same original physical state constraints. -/
example : ∃ q r : Bool → ℝ,
    Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ (fun _ : Bool ↦ physicalTest)
      (fun _ ↦ 1) 1 q ∧
    Sobolev.IsStateKKT actuator 0 (3 • forcing) 1 univ (fun _ : Bool ↦ physicalTest)
      (fun _ ↦ 1) 1 r ∧ q ≠ r := by
  let q : Bool → ℝ := fun i ↦ if i then 0 else 1
  let r : Bool → ℝ := fun i ↦ if i then 1 else 0
  refine ⟨q, r, redundant_kkt q ?_ ?_, redundant_kkt r ?_ ?_, ?_⟩
  · intro i; cases i <;> norm_num [q]
  · norm_num [q]
  · intro i; cases i <;> norm_num [r]
  · norm_num [r]
  · intro he
    have hh := congrFun he false
    norm_num [q, r] at hh

/-- The computed multiplier also yields a physical feasible-pair error estimate. -/
example (v : ℝ) (y : 𝓢'(ℝ, ℂ)) (hy : MemSobolev 2 2 y)
    (he : ellipticOperator y = ((0 + actuator v : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)))
    (hs : (y physicalTest).re ≤ 1) :
    (1 / 2 : ℝ) * ‖v - 1‖ ^ 2 ≤ Sobolev.objective (3 • forcing) 1 v y hy - 5 / 2 := by
  have h := active_kkt.quadratic_growth convex_univ (by norm_num) (mem_univ v) y hy he
    (fun _ ↦ hs)
  rw [actual_objective] at h
  norm_num at h ⊢
  exact h

end OptimizationDynamicsTest.StateConstraints
