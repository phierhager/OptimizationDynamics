/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.GradientFlow.Constructed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual gradient-flow factories, constructed targets and the forward-time boundary -/

noncomputable section

open Set Filter Topology OptimizationDynamics

namespace OptimizationDynamicsTest.ConstructedGradientFlow

private def Q (x : ℝ) : ℝ := ‖x‖ ^ 2 / 2

private lemma identity_lipschitz : LipschitzWith 1 (fun x : ℝ ↦ x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp

private lemma Q_derivative (x : ℝ) : HasFDerivAt Q (innerSL ℝ x) x := by
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
  · funext y
    dsimp only [Q]
    ring
  · ext
    simp

private lemma Q_convex : ConvexOn ℝ univ Q := by
  have hh : ConvexOn ℝ univ (fun x : ℝ ↦ ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun x _ ↦ norm_nonneg x) 2
  simpa only [Q, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using!
    ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) hh

private lemma Q_pl : IsPolyakLojasiewicz 1 Q (fun x : ℝ ↦ x) 0 := by
  intro x
  change 2 * (1 : ℝ) * (‖x‖ ^ 2 / 2 - 0) ≤ ‖x‖ ^ 2
  nlinarith

private lemma Q_lower (x : ℝ) : 0 ≤ Q x := by unfold Q; positivity

-- The actual chosen trajectory is identified at every real time, without input solutions.
example (x₀ t : ℝ) : gradientFlow identity_lipschitz x₀ t = Real.exp (-t) * x₀ := by
  have hh := ODE.globalLipschitzFlow_smul_id (-1)
    (show LipschitzWith 1 (fun x : ℝ ↦ (-1 : ℝ) • x) by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp) t x₀
  simpa [gradientFlow] using hh

example (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    Q (gradientFlow identity_lipschitz x₀ t) ≤ ‖x₀‖ ^ 2 / (2 * t) := by
  simpa [Q] using gradientFlow_objective_gap_le_inv_time identity_lipschitz Q_convex
    Q_derivative x₀ 0 ht

-- The positive-time guard is needed even for this smooth convex quadratic.
example : ¬ (Q (gradientFlow identity_lipschitz 1 0) - Q 0 ≤
    ‖(1 : ℝ) - 0‖ ^ 2 / (2 * 0)) := by norm_num [Q]

-- A floor and PL inequality construct a minimum, rather than accept its attainment.
example (x₀ : ℝ) : ∃ p : ℝ, IsMinOn Q univ p ∧ Q p = 0 ∧
    (∀ t : ℝ, 0 ≤ t → Q (gradientFlow identity_lipschitz x₀ t) ≤
      Real.exp (-2 * t) * Q x₀) ∧
    Tendsto (fun t ↦ Q (gradientFlow identity_lipschitz x₀ t)) atTop (𝓝 0) := by
  simpa only [sub_zero, mul_one] using gradientFlow_exists_minimum_tendsto_of_pl
    identity_lipschitz Q_derivative (by norm_num : (0 : ℝ) < 1) Q_pl Q_lower x₀

private def affineField (c x : ℝ) : ℝ := x + c

private lemma affine_lipschitz (c : ℝ) : LipschitzWith 1 (affineField c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [affineField]

private lemma affine_strong (c : ℝ) :
    IsStronglyMonotoneOn 1 (fun x ↦ innerSL ℝ (affineField c x)) univ := by
  rw [isStronglyMonotoneOn_innerSL_iff]
  intro x _ y _
  have hsub : affineField c x - affineField c y = x - y := by dsimp [affineField]; ring
  rw [hsub, real_inner_self_eq_norm_sq, one_mul]

-- The zero is constructed from field data; its value follows from the returned equation.
example (c x₀ : ℝ) : Tendsto (gradientFlow (affine_lipschitz c) x₀) atTop (𝓝 (-c)) := by
  obtain ⟨p, hp, _, hpath⟩ := gradientFlow_exists_stationary_tendsto_of_strongly_monotone
    (affine_lipschitz c) (by norm_num : (0 : ℝ) < 1) (affine_strong c)
  have heq : p = -c := by dsimp [affineField] at hp; linarith
  simpa only [heq] using (hpath x₀).2

-- Zero smoothness is permitted: the proof constructs a minimum even at L=0.
private lemma zero_lipschitz : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) :=
  LipschitzWith.const 0

example (x₀ : ℝ) : ∃ p : ℝ, IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) univ p ∧
    (fun _ : ℝ ↦ (0 : ℝ)) p = 0 ∧
    (∀ t : ℝ, 0 ≤ t → (0 : ℝ) ≤ Real.exp (-2 * t) * 0) ∧
    Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := by
  have hF (z : ℝ) : HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) z := by
    simpa only [map_zero] using (hasFDerivAt_const (0 : ℝ) z)
  have hPL : IsPolyakLojasiewicz 1 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ 0) 0 := by
    intro z
    norm_num [IsPolyakLojasiewicz]
  simpa only [sub_zero, mul_one] using gradientFlow_exists_minimum_tendsto_of_pl
    zero_lipschitz hF (by norm_num : (0 : ℝ) < 1) hPL (fun _ ↦ le_rfl) x₀

private def patchedZero (t : ℝ) : ℝ := if 0 ≤ t then 0 else 1

private lemma patchedZero_isGradientFlow : IsGradientFlow (fun _ : ℝ ↦ 0) patchedZero := by
  intro t ht
  have heq : EqOn patchedZero (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs
    simp only [patchedZero, hs0, ↓reduceIte]
  simpa only [neg_zero] using
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr heq (heq ht)

-- Forward uniqueness holds despite completely different negative-time values.
example : EqOn patchedZero (gradientFlow zero_lipschitz 0) (Ici 0) :=
  patchedZero_isGradientFlow.eq_gradientFlow zero_lipschitz (by norm_num [patchedZero])

example : patchedZero ≠ gradientFlow zero_lipschitz 0 := by
  intro hh
  have hv := congrFun hh (-1)
  rw [gradientFlow_eq_of_zero zero_lipschitz rfl] at hv
  norm_num [patchedZero] at hv

end OptimizationDynamicsTest.ConstructedGradientFlow
