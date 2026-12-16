/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.SobolevGame
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# A forced elliptic Nash game with an actual interval actuator

Two nonnegative scalar controls share the original whole-line equation. The
actuator and fixed forcing are the indicator of [0,1], whose L² norm is derived
from Lebesgue measure. The physical H² targets have coordinates zero and three
times that indicator. The actual Nash controls are `(0,1)`, with a nonzero
first-player derivative at its active constraint. A unilateral guarantee ranges
over every original feasible H² distributional state.
-/

noncomputable section

open MeasureTheory TemperedDistribution Set OptimizationDynamics
open OptimizationDynamics.OptimalControl OptimizationDynamics.PDE.Elliptic.Bessel
open scoped SchwartzMap Laplacian Real ENNReal

namespace OptimizationDynamicsTest.SobolevNash

private def forcing : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) 1

private theorem norm_forcing : ‖forcing‖ = 1 := by
  rw [forcing, norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num [Measure.real, Real.volume_Icc]

private def actuator : ℝ →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight forcing

private def B (_i : Fin 2) : ℝ →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) := actuator
private def targetScalar : Fin 2 → ℝ := ![0, 3]
private def z (i : Fin 2) : Lp ℂ 2 (volume : Measure ℝ) := targetScalar i • forcing
private def K (_i : Fin 2) : Set ℝ := Ici 0
private def equilibrium : Fin 2 → ℝ := ![0, 1]
private def G : Game (Fin 2) (fun _ ↦ ℝ) := SobolevGame.game B forcing z 1 K

private theorem load_eq (u : Fin 2 → ℝ) :
    SobolevGame.load B forcing u = (1 + u 0 + u 1) • forcing := by
  simp only [SobolevGame.load, Fin.sum_univ_two, B, actuator,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  module

private theorem loss_eq (u : Fin 2 → ℝ) (i : Fin 2) :
    G.loss i u = (1 / 2 : ℝ) * (1 + u 0 + u 1 - targetScalar i) ^ 2 +
      (1 / 2 : ℝ) * (u i) ^ 2 := by
  rw [G, SobolevGame.loss_eq, load_eq, z, ← sub_smul]
  simp only [norm_smul, Real.norm_eq_abs, norm_forcing, mul_one, sq_abs]

private theorem equilibrium_nash : G.IsNashEquilibrium equilibrium := by
  constructor
  · apply (Game.mem_profiles G).mpr
    intro i
    fin_cases i <;> norm_num [G, SobolevGame.game, K, equilibrium]
  · intro i v hv
    change 0 ≤ v at hv
    rw [loss_eq, loss_eq]
    fin_cases i <;>
      norm_num [equilibrium, targetScalar, Game.deviate, Function.update] <;>
      nlinarith only [hv, sq_nonneg v, sq_nonneg (v - 1)]

-- All admissible unilateral controls and all original feasible physical states are included.
example : SobolevGame.IsNashControl B forcing z 1 K equilibrium :=
  (SobolevGame.isNashControl_iff B forcing z 1 K equilibrium).mpr equilibrium_nash

-- The actual physical state has native H² regularity and solves the original Laplacian equation.
example : MemSobolev 2 2 (SobolevGame.state B forcing equilibrium) ∧
    SobolevGame.state B forcing equilibrium - (((2 * π) ^ 2)⁻¹ : ℝ) •
      (Δ (SobolevGame.state B forcing equilibrium)) =
        (((2 : ℝ) • forcing : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) := by
  refine ⟨SobolevGame.state_memSobolev _ _ _, ?_⟩
  have h := SobolevGame.state_spec B forcing equilibrium
  convert h using 1 <;> norm_num [ellipticOperator, load_eq, equilibrium]

-- The constructed physical output is distinguished from the zero-load target.
example : SobolevGame.state B forcing equilibrium ≠
    solution (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
  have he : SobolevGame.state B forcing equilibrium = solution ((2 : ℝ) • forcing) := by
    norm_num [SobolevGame.state, load_eq, equilibrium]
  rw [he]
  intro h
  have hn := congrArg norm (solution_injective h)
  norm_num [norm_smul, norm_forcing] at hn

example : G.loss 0 equilibrium = 2 ∧ G.loss 1 equilibrium = 1 := by
  constructor <;> norm_num [loss_eq, equilibrium, targetScalar]

-- This is a guarantee for every original physical state solving the deviating PDE.
example (v : ℝ) (hv : 0 ≤ v) (y : 𝓢'(ℝ, ℂ)) (hy : MemSobolev 2 2 y)
    (he : y - (((2 * π) ^ 2)⁻¹ : ℝ) • (Δ y) =
      (((2 + v) • forcing : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ))) :
    2 ≤ Sobolev.objective (0 : Lp ℂ 2 volume) 1 v y hy := by
  have hn := (SobolevGame.isNashControl_iff B forcing z 1 K equilibrium).mpr equilibrium_nash
  have he' : ellipticOperator y =
      ((SobolevGame.load B forcing (Game.deviate equilibrium 0 v)) : 𝓢'(ℝ, ℂ)) := by
    rw [show (2 + v : ℝ) = 1 + v + 1 by ring] at he
    simpa [ellipticOperator, load_eq, equilibrium, Game.deviate, Function.update] using he
  have hh := hn.2 0 v hv y hy he'
  change G.loss 0 equilibrium ≤ Sobolev.objective (z 0) 1 v y hy at hh
  have hc : G.loss 0 equilibrium = 2 := by rw [loss_eq]; norm_num [equilibrium, targetScalar]
  rw [hc] at hh
  simpa [z, targetScalar] using hh

-- The scalar native derivative is independently computed from the original physical cost.
example : HasFDerivAt (fun v ↦ G.loss 0 (Game.deviate equilibrium 0 v))
    (innerSL ℝ (2 : ℝ)) 0 := by
  have he : (fun v ↦ G.loss 0 (Game.deviate equilibrium 0 v)) =
      fun v : ℝ ↦ (1 / 2 : ℝ) * (v + 2) ^ 2 + (1 / 2 : ℝ) * v ^ 2 := by
    funext v
    simp only [loss_eq]
    norm_num [equilibrium, targetScalar, Game.deviate, Function.update]
    ring
  rw [he]
  convert! (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).add_const 2).pow 2
    |>.const_mul (1 / 2 : ℝ)).add
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 2 |>.const_mul (1 / 2 : ℝ)) using 1
  ext
  norm_num

end OptimizationDynamicsTest.SobolevNash
