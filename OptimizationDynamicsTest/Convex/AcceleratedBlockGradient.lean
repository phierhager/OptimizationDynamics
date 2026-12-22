/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.Accelerated
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul

/-! # Actual accelerated momentum, fresh sampling, and the inverse-quadratic bound -/

noncomputable section

open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.AcceleratedBlockGradient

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

private lemma Q_lipschitz (i : Fin 2) (x : V) (h : ℝ) :
    ‖(x + (PiLp.single 2 i h : V)) i - x i‖ ≤ (1 : ℝ) * ‖h‖ := by simp

private lemma Q_convex : ConvexOn ℝ univ Q := by
  have hs : ConvexOn ℝ univ (fun p : V ↦ ‖p‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun p _ ↦ norm_nonneg p) 2
  change ConvexOn ℝ univ (fun p : V ↦ ‖p‖ ^ 2 / 2)
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using!
    ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) hs

private lemma Q_min : IsMinOn Q univ 0 := by
  intro p _
  change Q 0 ≤ Q p
  simp only [Q, norm_zero, zero_pow two_ne_zero, zero_div]
  positivity

private lemma Q_initial : Q x₀ = 1 := by
  norm_num [Q, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def choices (n : ℕ) : Fin 2 := if n = 1 then 1 else 0

-- Two distinct initial draws reach the minimum in the first component, while the
-- momentum component overshoots. A third draw revives a nonzero accepted coordinate.
example :
    (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) choices 2).1 = 0 ∧
    (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) choices 2).2 =
      WithLp.toLp 2 ![0, -(1 / 4)] ∧
    (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) choices 3).1 =
      WithLp.toLp 2 ![0, -(1 / 12)] := by
  constructor
  · ext i
    fin_cases i <;> norm_num [acceleratedBlockGradient, acceleratedBlockGradientStep,
      blockGradientStep, blockAccelerationParameter, choices, x₀]
  · constructor <;> ext i <;> fin_cases i <;>
      norm_num [acceleratedBlockGradient, acceleratedBlockGradientStep,
        blockGradientStep, blockAccelerationParameter, choices, x₀]

-- Exact integration of all eight actual three-step sampled paths. The small excess
-- over plain RBCD's 1/8 comes from momentum after two distinct initial blocks.
example : (∫ ω, Q (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) ω 3).1
    ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 145 / 1152 := by
  let T (k : ℕ) (i : Fin 2) (s : V × V) :=
    acceleratedBlockGradientStep (fun _ ↦ 1) id (blockAccelerationParameter 2 k) i s
  let F : (Fin 3 → Fin 2) → ℝ := fun u ↦ Q (T 2 (u 2) (T 1 (u 1) (T 0 (u 0) (x₀, x₀)))).1
  have heq : (fun ω ↦ Q (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) ω 3).1) =
      fun ω : ℕ → Fin 2 ↦ F (ω ∘ Fin.val) := rfl
  rw [heq, integral_infinitePi_finPrefix]
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun u ↦ ![u.1, u.2.1, u.2.2]
      invFun := fun u ↦ (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [e, F, T, blockAccelerationParameter, acceleratedBlockGradientStep, blockGradientStep,
    Q, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.prod_univ_three]

-- Actual derivative and block regularity suffice at every horizon; no sublevel radius
-- or assumed energy estimate is supplied to the rate theorem.
example (n : ℕ) : (∫ ω, Q (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) ω (n + 1)).1
    ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
      24 / ((n : ℝ) + 4) ^ 2 := by
  have hh := (acceleratedBlockGradient_expected_objective_le (L := fun _ ↦ 1)
    Q_derivative (by norm_num) Q_lipschitz Q_convex x₀ 0 Q_min n).2
  norm_num [Q_initial, x₀, Q, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hh ⊢
  convert! hh using 1
  ring

-- The post-update Lyapunov bound cannot be applied to the initial state.
example : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 * Q x₀ +
      2 * ‖x₀‖ ^ 2 < (∫ ω,
        (Q (acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) ω 0).1 / (1 / 2 : ℝ) ^ 2 +
          2 * ‖(acceleratedBlockGradient (fun _ ↦ 1) id (x₀, x₀) ω 0).2‖ ^ 2)
        ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) := by
  simp only [acceleratedBlockGradient_zero, integral_const, probReal_univ, one_smul]
  rw [Q_initial]
  norm_num

end OptimizationDynamicsTest.AcceleratedBlockGradient
