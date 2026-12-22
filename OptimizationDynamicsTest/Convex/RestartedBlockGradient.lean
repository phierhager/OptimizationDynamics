/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.Restarted
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Mul

/-! # Actual restarted coordinates, sample consumption, rejection, and expected rates -/

noncomputable section

open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.RestartedBlockGradient

private abbrev V := EuclideanSpace ℝ (Fin 2)
private def Q (p : V) : ℝ := ‖p‖ ^ 2 / 2
private def x₀ : V := WithLp.toLp 2 ![1, 1]

private lemma Q_derivative (p : V) : HasFDerivAt Q (innerSL ℝ p) p := by
  convert! (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
  · funext v
    dsimp only [Q]
    ring
  · ext v
    simp

private lemma Q_regular (i : Fin 2) (x : V) (h : ℝ) :
    ‖(x + (PiLp.single 2 i h : V)) i - x i‖ ≤ (1 : ℝ) * ‖h‖ := by simp

private lemma Q_PL : IsPolyakLojasiewicz 1 Q id 0 := by
  intro p
  dsimp only [Q, id_eq]
  linarith

private lemma Q_lower (p : V) : 0 ≤ Q p := by dsimp only [Q]; positivity

private lemma Q_convex : ConvexOn ℝ univ Q := by
  have hs : ConvexOn ℝ univ (fun p : V ↦ ‖p‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun p _ ↦ norm_nonneg p) 2
  change ConvexOn ℝ univ (fun p : V ↦ ‖p‖ ^ 2 / 2)
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using!
    ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) hs

private def choices (n : ℕ) : Fin 2 := if n = 0 then 0 else 1
private def schedule (r : ℕ) : ℕ := if r = 1 then 0 else 1

-- Empty epochs consume no draws. The next nonempty epoch uses the next fresh sample,
-- and so the two different coordinate draws erase both initial coordinates.
example : restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id schedule x₀ choices 2 =
      WithLp.toLp 2 ![0, 1] ∧
    restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id schedule x₀ choices 3 = 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [restartedAcceleratedBlockGradient, acceleratedBlockGradient,
      acceleratedBlockGradientStep, blockGradientStep, blockAccelerationParameter,
      Q, x₀, choices, schedule, Finset.sum_range_succ,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

-- Acceptance is actual: an objective-increasing candidate is rejected. This test
-- deliberately uses a direction that is not the derivative of Q; the path definition
-- and pathwise monotonicity do not assume differentiability or gradient correctness.
example : restartedAcceleratedBlockGradient Q (fun _ ↦ 1) (fun x ↦ -x)
    (fun _ ↦ 1) x₀ choices 1 = x₀ := by
  ext i
  fin_cases i <;> norm_num [restartedAcceleratedBlockGradient, acceleratedBlockGradient,
    acceleratedBlockGradientStep, blockGradientStep, blockAccelerationParameter,
    Q, x₀, choices, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def e₂ : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun := fun u ↦ ![u.1, u.2]
  invFun := fun u ↦ (u 0, u 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun u ↦ by ext i; fin_cases i <;> rfl

-- Exact integration of both completed one-step epochs checks that the second epoch
-- uses an independent new draw, rather than restarting with the first draw again.
example : (∫ ω : ℕ → Fin 2,
    Q (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id (fun _ ↦ 1) x₀ ω 2)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 1 / 4 := by
  let F : (Fin 2 → Fin 2) → ℝ := fun u ↦ Q
    (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id (fun _ ↦ 1) x₀
      (fun j ↦ if j = 0 then u 0 else u 1) 2)
  have heq : (fun ω ↦ Q
      (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id (fun _ ↦ 1) x₀ ω 2)) =
        fun ω : ℕ → Fin 2 ↦ F (ω ∘ Fin.val) := by
    funext ω
    dsimp only [F]
    apply congrArg Q
    apply restartedAcceleratedBlockGradient_congr_prefix
    intro k hk
    norm_num at hk
    interval_cases k <;> simp
  rw [heq, integral_infinitePi_finPrefix, ← Equiv.sum_comp e₂]
  norm_num [e₂, F, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_two,
    restartedAcceleratedBlockGradient, acceleratedBlockGradient, acceleratedBlockGradientStep,
    blockGradientStep, blockAccelerationParameter, Finset.sum_range_succ,
    Q, x₀, EuclideanSpace.real_norm_sq_eq]

-- A positive, numerically checked period gives the all-horizon geometric expected
-- rate from actual derivative and block regularity. No minimizer or QG bound is passed.
example (R : ℕ) : (∫ ω : ℕ → Fin 2,
    Q (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id (fun _ ↦ 5) x₀ ω R)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
        (1 / 2 : ℝ) ^ R := by
  have hh := restartedAcceleratedBlockGradient_expected_objective_le_of_fixed_period
    (L := fun _ ↦ 1) Q_derivative (by norm_num) Q_regular Q_convex
    (B := 1) (by norm_num) (by intro i; norm_num) (μ := 1) (by norm_num) Q_PL Q_lower
    (k := 5) (by norm_num) (ζ := 1 / 2) (by norm_num) (by norm_num) x₀ R
  simpa [Q, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using! hh

private def rateSchedule (r : ℕ) : ℕ := if r = 0 then 0 else if r = 2 then 1 else 5

-- Empty and too-short epochs contribute the safe factor one; the two long epochs
-- contribute 3/8 each. The schedule theorem supplies the actual expected bound.
example : (∫ ω : ℕ → Fin 2,
    Q (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id rateSchedule x₀ ω 4)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
        9 / 64 := by
  have hh := (restartedAcceleratedBlockGradient_expected_objective_le
    (L := fun _ ↦ 1) Q_derivative (by norm_num) Q_regular Q_convex
    (B := 1) (by norm_num) (by intro i; norm_num) (μ := 1) (by norm_num) Q_PL Q_lower
    rateSchedule x₀ 4).2
  norm_num [rateSchedule, Finset.prod_range_succ, Q, x₀,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hh ⊢
  exact hh

end OptimizationDynamicsTest.RestartedBlockGradient
