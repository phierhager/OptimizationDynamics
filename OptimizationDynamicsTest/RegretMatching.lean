/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.RegretMatching

/-!
# Regression tests for regret matching, RM+, Blum–Mansour, and internal regret (`11.05`–`11.08`)
-/

open Finset OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.RegretMatching

/-- Bounded 2-action online loss sequence in `[0, 1]`. -/
def altLoss (t : ℕ) (a : Bool) : ℝ :=
  if a = (t % 2 = 0) then 0 else 1

private lemma altLoss_bound (t : ℕ) (a b : Bool) : |altLoss t a - altLoss t b| ≤ 1 := by
  cases a <;> cases b <;> by_cases h : t % 2 = 0 <;> simp [altLoss, h]

example (T : ℕ) (a : Bool) :
    ∑ t ∈ range T, ((∑ b, regretMatchingStrategy altLoss t b * altLoss t b) - altLoss t a) ≤
      1 * Real.sqrt ((Fintype.card Bool : ℝ) * T) :=
  regretMatching_external_regret_le altLoss zero_le_one altLoss_bound T a

example (T : ℕ) (a : Bool) :
    ∑ t ∈ range T, ((∑ b, regretMatchingPlusStrategy altLoss t b * altLoss t b) - altLoss t a) ≤
      1 * Real.sqrt ((Fintype.card Bool : ℝ) * T) :=
  regretMatchingPlus_external_regret_le altLoss zero_le_one altLoss_bound T a

example (T : ℕ) (φ : Bool → Bool) :
    swapRegret altLoss (blumMansourRMStrategy altLoss) T φ ≤
      (Fintype.card Bool : ℝ) * 1 * Real.sqrt T :=
  blumMansourRM_swap_regret_le altLoss zero_le_one altLoss_bound T φ

example (T : ℕ) :
    (∀ i j, internalRegret altLoss (hartMasColellStrategy altLoss) T i j ≤
        1 * Real.sqrt ((Fintype.card Bool : ℝ) * T)) ∧
      (∀ φ : Bool → Bool, swapRegret altLoss (hartMasColellStrategy altLoss) T φ ≤
        (Fintype.card Bool : ℝ) * 1 * Real.sqrt T) :=
  hartMasColell_internal_and_swap_regret_le altLoss zero_le_one altLoss_bound T

/-- Two-player zero-sum matching pennies loss for CCE/CE convergence tests. -/
def matchingPennies (i : Bool) (a : Bool → Bool) : ℝ :=
  if i then (if a false = a true then 1 else 0)
  else (if a false = a true then 0 else 1)

example (x : ℕ → ∀ _i : Bool, Bool → ℝ)
    (hx : ∀ t i, x t i ∈ simplex Bool)
    (hreg : ∀ i (T : ℕ) (b : Bool),
      ∑ t ∈ range T,
          ((∑ a, x t i a * lossVector matchingPennies i (x t) a) -
            lossVector matchingPennies i (x t) b) ≤
        1 * Real.sqrt ((Fintype.card Bool : ℝ) * T))
    {T : ℕ} (hT : 0 < T) :
    IsApproxCoarseCorrelatedEquilibrium matchingPennies (1 * Real.sqrt ((2 : ℝ) / T))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) :=
  regretMatching_approx_coarse_correlated_equilibrium matchingPennies zero_le_one x hx 2
    (fun _ ↦ le_rfl) (fun i T b ↦ by
      simpa [expectedLoss_eq_sum_mul_lossVector] using hreg i T b) hT

example (x : ℕ → ∀ _i : Bool, Bool → ℝ)
    (hx : ∀ t i, x t i ∈ simplex Bool)
    (hswap : ∀ i (T : ℕ) (φ : Bool → Bool),
      swapRegret (fun t ↦ lossVector matchingPennies i (x t)) (fun t ↦ x t i) T φ ≤
        (Fintype.card Bool : ℝ) * 1 * Real.sqrt T)
    {T : ℕ} (hT : 0 < T) :
    IsApproxCorrelatedEquilibrium matchingPennies ((2 : ℝ) * 1 / Real.sqrt T)
      (averageDistribution (fun t ↦ productDistribution (x t)) T) :=
  swapRegret_approx_correlated_equilibrium matchingPennies zero_le_one x hx 2
    (fun _ ↦ le_rfl) hswap hT

end OptimizationDynamicsTest.RegretMatching
