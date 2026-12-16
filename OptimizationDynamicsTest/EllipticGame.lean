/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.EllipticGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Actual constrained weak Nash controls differ from a social optimum

Two nonnegative controls enter one scalar weak equation. The targets are zero
and two. The Nash profile is `(0,1)` with a nonzero first-player gradient on the
active constraint; the social minimizer is `(2/5,2/5)` and fails Nash optimality.
State and adjoint values are derived from their weak equations.
-/

noncomputable section
open Set OptimizationDynamics OptimizationDynamics.OptimalControl
namespace OptimizationDynamicsTest.EllipticGame

private def scalarForm : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ
private theorem scalar_coercive : IsCoercive scalarForm := by
  refine ⟨1, by norm_num, fun v ↦ ?_⟩
  change 1 * |v| * |v| ≤ v * v
  nlinarith only [sq_abs v]
private def B (_i : Fin 2) : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ
private def C : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
private def z : Fin 2 → ℝ := ![0, 2]
private def K (_i : Fin 2) : Set ℝ := Ici 0
private def equilibrium : Fin 2 → ℝ := ![0, 1]
private def planner : Fin 2 → ℝ := ![2/5, 2/5]
private def G : Game (Fin 2) (fun _ ↦ ℝ) :=
  EllipticGame.game scalarForm scalar_coercive B 0 C z 1 K

private theorem scalar_state (u : Fin 2 → ℝ) :
    EllipticGame.state scalarForm scalar_coercive B 0 u = u 0 + u 1 := by
  have h := EllipticGame.state_spec scalarForm scalar_coercive B 0 u (1 : ℝ)
  change 1 * EllipticGame.state scalarForm scalar_coercive B 0 u =
    (EllipticGame.load B u + 0) 1 at h
  simp only [EllipticGame.load, Fin.sum_univ_two, _root_.add_apply,
    _root_.zero_apply] at h
  change 1 * EllipticGame.state scalarForm scalar_coercive B 0 u =
    1 * u 0 + 1 * u 1 + 0 at h
  simpa only [one_mul, add_zero] using h

private theorem scalar_adjoint (u : Fin 2 → ℝ) (i : Fin 2) :
    EllipticGame.adjointState scalarForm scalar_coercive B 0 C z u i = u 0 + u 1 - z i := by
  have h := EllipticGame.adjointState_spec scalarForm scalar_coercive B 0 C z u i (1 : ℝ)
  change EllipticGame.adjointState scalarForm scalar_coercive B 0 C z u i * 1 =
    1 * (EllipticGame.state scalarForm scalar_coercive B 0 u - z i) at h
  simpa [scalar_state] using h

example : G.IsNashEquilibrium equilibrium := by
  apply (EllipticGame.isNashEquilibrium_iff_variationalInequality
    scalarForm scalar_coercive B 0 C z 1 K
    (fun _ ↦ convex_Ici _) (by norm_num) equilibrium).mpr
  constructor
  · intro i
    fin_cases i <;> norm_num [K, equilibrium]
  · intro i v hv
    rw [scalar_adjoint]
    fin_cases i
    · change 0 ≤ (0 + 1 - 0) * (v - 0) + 1 * ((v - 0) * 0)
      change 0 ≤ v at hv
      simpa using hv
    · change 0 ≤ (0 + 1 - 2) * (v - 1) + 1 * ((v - 1) * 1)
      nlinarith

private theorem scalar_loss (u : Fin 2 → ℝ) (i : Fin 2) :
    G.loss i u = (1/2 : ℝ) * (u 0 + u 1 - z i)^2 + (1/2 : ℝ) * (u i)^2 := by
  simp [G, EllipticGame.game, C, scalar_state, Real.norm_eq_abs, sq_abs]

example : G.loss 0 equilibrium + G.loss 1 equilibrium = (3/2 : ℝ) := by
  norm_num [scalar_loss, equilibrium, z]
example : G.loss 0 planner + G.loss 1 planner = (6/5 : ℝ) := by
  norm_num [scalar_loss, planner, z]
example : IsMinOn (fun u ↦ G.loss 0 u + G.loss 1 u) G.profiles planner := by
  intro u _
  simp only [scalar_loss]
  norm_num [planner, z]
  nlinarith only [sq_nonneg (u 0 + u 1 - 4/5), sq_nonneg (u 0 - 2/5),
    sq_nonneg (u 1 - 2/5)]

example : ¬ G.IsNashEquilibrium planner := by
  intro h
  have hv := (EllipticGame.isNashEquilibrium_iff_variationalInequality
    scalarForm scalar_coercive B 0 C z 1 K
    (fun _ ↦ convex_Ici _) (by norm_num) planner).mp h
  have hh := hv.2 0 0 (by norm_num [K])
  rw [scalar_adjoint] at hh
  change (0 : ℝ) ≤ (2/5 + 2/5 - 0) * (0 - 2/5) + 1 * ((0 - 2/5) * (2/5)) at hh
  norm_num at hh

-- Different original targets give different actual player adjoints at one shared state.
example : EllipticGame.adjointState scalarForm scalar_coercive B 0 C z equilibrium 0 = 1 ∧
    EllipticGame.adjointState scalarForm scalar_coercive B 0 C z equilibrium 1 = -1 := by
  constructor <;> rw [scalar_adjoint] <;> norm_num [equilibrium, z]

private def negativeGame : Game (Fin 1) (fun _ ↦ ℝ) :=
  EllipticGame.game scalarForm scalar_coercive (fun _ ↦ 0) 0 C (fun _ ↦ 0) (-1)
    (fun _ ↦ univ)

private theorem negative_loss (u : Fin 1 → ℝ) (i : Fin 1) :
    negativeGame.loss i u = -(1 / 2 : ℝ) * (u i) ^ 2 := by
  simp [negativeGame, EllipticGame.game, EllipticGame.state, EllipticGame.load, C,
    Real.norm_eq_abs, sq_abs]
  ring

-- Coercive state well-posedness alone does not give Nash existence with negative regularization.
example : ¬ ∃ u, negativeGame.IsNashEquilibrium u := by
  rintro ⟨u, hu⟩
  have h := hu.2 0 (2 * |u 0| + 1) (mem_univ _)
  simp only [negative_loss, Game.deviate_same] at h
  nlinarith only [h, sq_abs (u 0), abs_nonneg (u 0), sq_nonneg (u 0)]

end OptimizationDynamicsTest.EllipticGame
