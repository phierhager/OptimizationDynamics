/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.Randomized
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Distributions.Uniform

/-! # Actual repeated and distinct sampled blocks, biased draws, and expected rates -/

noncomputable section

open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamicsTest.RandomizedBlockGradient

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

private lemma Q_initial : Q x₀ = 1 := by
  norm_num [Q, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma Q_level (p : V) (hp : Q p ≤ Q x₀) : ‖p - 0‖ ≤ 2 := by
  rw [sub_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Q_initial] at hp
  dsimp only [Q] at hp
  nlinarith only [hp]

private def biased : PMF (Fin 2) := PMF.ofFintype
  (fun i ↦ if i = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3) (by
    rw [Fin.sum_univ_two]
    change (1 / 3 : ℝ≥0∞) + 2 / 3 = 1
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, ENNReal.div_self] <;>
      norm_num)

private lemma biased_zero : (biased 0).toReal = 1 / 3 := by simp [biased]
private lemma biased_one : (biased 1).toReal = 2 / 3 := by simp [biased, ENNReal.toReal_div]

-- Repeating a selected block leaves the other coordinate intact. Distinct draws erase both.
-- The infinite-product integral is evaluated from the actual two-step algorithm.
private lemma expected_two (p : PMF (Fin 2)) :
    (∫ ω, Q (blockGradient (fun _ ↦ 1) id x₀ ω 2)
      ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) =
        ((p 0).toReal ^ 2 + (p 1).toReal ^ 2) / 2 := by
  let F : (Fin 2 → Fin 2) → ℝ := fun u ↦
    Q (blockGradientStep (fun _ ↦ 1) id (u 1) (blockGradientStep (fun _ ↦ 1) id (u 0) x₀))
  have heq : (fun ω ↦ Q (blockGradient (fun _ ↦ 1) id x₀ ω 2)) =
      fun ω : ℕ → Fin 2 ↦ F (ω ∘ Fin.val) := rfl
  rw [heq, integral_infinitePi_finPrefix]
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun u ↦ ![u.1, u.2]
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [e, F, Q, blockGradientStep, x₀, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.prod_univ_two]
  ring

example : (∫ ω, Q (blockGradient (fun _ ↦ 1) id x₀ ω 2)
    ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 1 / 4 := by
  rw [expected_two]
  norm_num

-- Treating biased sampling as uniform would give the wrong two-step expected cost.
example : (∫ ω, Q (blockGradient (fun _ ↦ 1) id x₀ ω 2)
    ∂Measure.infinitePi (fun _ : ℕ ↦ biased.toMeasure)) = 5 / 18 ∧
    (5 / 18 : ℝ) ≠ 1 / 4 := by
  rw [expected_two, biased_zero, biased_one]
  norm_num

-- Actual derivative and block regularity yield the geometric bound at every horizon.
example (n : ℕ) : (∫ ω, Q (blockGradient (fun _ ↦ 1) id x₀ ω n)
    ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
      (1 / 2 : ℝ) ^ n := by
  have hh := (blockGradient_expected_objective_le_of_polyak_lojasiewicz (L := fun _ ↦ 1)
    Q_derivative (by norm_num) Q_lipschitz
    (PMF.uniformOfFintype (Fin 2)) (C := 2) (by intro i; norm_num)
    (μ := 1) (by norm_num) (by norm_num) Q_PL Q_lower x₀ n).2
  simpa only [sub_zero, Q_initial, mul_one, show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num]
    using! hh

example (n : ℕ) : (∫ ω, Q (blockGradient (fun _ ↦ 1) id x₀ ω n)
    ∂Measure.infinitePi (fun _ : ℕ ↦ biased.toMeasure)) ≤ (2 / 3 : ℝ) ^ n := by
  have hweight (i : Fin 2) : (1 : ℝ) ≤ 3 * (biased i).toReal := by
    fin_cases i <;> norm_num [biased_zero, biased_one]
  have hh := (blockGradient_expected_objective_le_of_polyak_lojasiewicz (L := fun _ ↦ 1)
    Q_derivative (by norm_num) Q_lipschitz
    biased hweight (μ := 1) (by norm_num) (by norm_num) Q_PL Q_lower x₀ n).2
  simpa only [sub_zero, Q_initial, mul_one, show (1 - (1 : ℝ) / 3) = 2 / 3 by norm_num]
    using! hh

example : Summable (fun n ↦ ∫ ω, ‖blockGradient (fun _ ↦ 1) id x₀ ω n‖ ^ 2
    ∂Measure.infinitePi (fun _ : ℕ ↦ biased.toMeasure)) := by
  apply blockGradient_expected_gradient_sq_summable (L := fun _ ↦ 1)
    Q_derivative (by norm_num) Q_lipschitz
    biased (C := 3) (by norm_num) _ Q_lower x₀
  intro i
  fin_cases i <;> norm_num [biased_zero, biased_one]

-- Convexity and a proved initial sublevel radius suffice without PL as an input.
example {n : ℕ} (hn : 0 < n) : (∫ ω, Q (blockGradient (fun _ ↦ 1) id x₀ ω n)
    ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
      16 / n := by
  have hmin : IsMinOn Q univ 0 := by
    intro p _
    change Q 0 ≤ Q p
    simpa [Q] using Q_lower p
  have hh := blockGradient_expected_objective_le_of_convex (L := fun _ ↦ 1)
    Q_derivative (by norm_num)
    Q_lipschitz Q_convex (PMF.uniformOfFintype (Fin 2)) (C := 2) (by norm_num)
    (by intro i; norm_num) (R := 2) (by norm_num) x₀ 0 hmin Q_level hn
  simpa only [Q, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero,
    show (2 * (2 : ℝ) * 2 ^ 2) = 16 by norm_num] using! hh

end OptimizationDynamicsTest.RandomizedBlockGradient
