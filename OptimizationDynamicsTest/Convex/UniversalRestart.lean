/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.UniversalRestart
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Mul

/-! # Constructed universal periods, consumed samples, work and actual expected rates -/

noncomputable section

open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.UniversalRestart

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


-- The actual schedule repeats short periods between doublings; it is not a sequence
-- that merely doubles every epoch. All finite computations are kernel checked.
example : List.ofFn (fun r : Fin 8 ↦ coordinateRestartPeriod 3 r) =
    [3, 6, 3, 12, 3, 6, 3, 24] := by
  simp only [coordinateRestartPeriod]
  decide +kernel

example : (∑ r ∈ Finset.range 8, coordinateRestartPeriod 1 r) = 20 := by
  simpa using coordinateRestartPeriod_work (K₀ := 1) (by norm_num) 3

example : ((Finset.range 16).filter (fun r ↦ 8 ≤ coordinateRestartPeriod 1 r)).card = 2 := by
  simp only [coordinateRestartPeriod]
  decide +kernel

-- The phase constraint i<=p matters: before the first length-eight epoch, the proposed
-- lower bound 2^(p-i)=1 would be false.
example : ((Finset.range 4).filter (fun r ↦ 8 ≤ coordinateRestartPeriod 1 r)).card = 0 := by
  simp only [coordinateRestartPeriod]
  decide +kernel

private def e₃ : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun := fun u ↦ ![u.1, u.2.1, u.2.2]
  invFun := fun u ↦ (u 0, u 1, u 2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun u ↦ by ext i; fin_cases i <;> rfl

-- Two actual universal epochs have lengths one and two, so use three independent draws.
-- Exact integration of the eight histories has objective 1/8.
example : (∫ ω : ℕ → Fin 2,
    Q (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id (coordinateRestartPeriod 1) x₀ ω 2)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) = 1 / 8 := by
  let F : (Fin 3 → Fin 2) → ℝ := fun u ↦ Q
    (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id (coordinateRestartPeriod 1) x₀
      (fun j ↦ if j = 0 then u 0 else if j = 1 then u 1 else u 2) 2)
  have hwork : (∑ r ∈ Finset.range 2, coordinateRestartPeriod 1 r) = 3 := by
    simpa using coordinateRestartPeriod_work (K₀ := 1) (by norm_num) 1
  have heq : (fun ω ↦ Q (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id
      (coordinateRestartPeriod 1) x₀ ω 2)) = fun ω : ℕ → Fin 2 ↦ F (ω ∘ Fin.val) := by
    funext ω
    dsimp only [F]
    apply congrArg Q
    apply restartedAcceleratedBlockGradient_congr_prefix
    intro k hk
    rw [hwork] at hk
    interval_cases k <;> simp
  have h₀ : coordinateRestartPeriod 1 0 = 1 := by simp [coordinateRestartPeriod]
  have h₁ : coordinateRestartPeriod 1 1 = 2 := by
    simp only [coordinateRestartPeriod]
    decide +kernel
  rw [heq, integral_infinitePi_finPrefix, ← Equiv.sum_comp e₃]
  norm_num [e₃, F, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_three,
    restartedAcceleratedBlockGradient, acceleratedBlockGradient, acceleratedBlockGradientStep,
    blockGradientStep, blockAccelerationParameter, Finset.sum_range_succ,
    h₀, h₁, Q, x₀, EuclideanSpace.real_norm_sq_eq]

-- No phase index, PL-tuned period, nearest minimum or distance-growth bound is supplied
-- to this actual all-eventual-horizons rate construction.
example : ∃ i : ℕ, ∀ p : ℕ, i ≤ p →
    (∫ ω : ℕ → Fin 2,
      Q (restartedAcceleratedBlockGradient Q (fun _ ↦ 1) id
        (coordinateRestartPeriod 1) x₀ ω (2 ^ p))
        ∂Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype (Fin 2)).toMeasure)) ≤
          (1 / 2 : ℝ) ^ (2 ^ (p - i)) := by
  obtain ⟨i, hi⟩ := restartedAcceleratedBlockGradient_universal_rate_exists
    (L := fun _ ↦ 1) Q_derivative (by norm_num) Q_regular Q_convex
    (B := 1) (by norm_num) (by intro j; norm_num) (μ := 1) (by norm_num) Q_PL Q_lower
    (K₀ := 1) (by norm_num) x₀
  refine ⟨i, fun p hp ↦ ?_⟩
  simpa [Q, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using! hi p hp

end OptimizationDynamicsTest.UniversalRestart
