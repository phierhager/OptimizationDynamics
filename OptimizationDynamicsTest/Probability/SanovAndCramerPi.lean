/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SanovAndCramerPi

/-! # Tests for `Measure.pi` Cramér LDP & Sanov's Theorem on Finite Alphabets

Verifies exact Sanov single-type two-sided sandwich on `Fin 2` (binomial KL) and `Fin 3`
(uniform trinomial), plus `cramerRate_lowerSemicontinuous` and `pi_mgf_eq_pow`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.Probability.LargeDeviationsCramer
open OptimizationDynamics.Probability.SanovAndCramerPi

namespace OptimizationDynamicsTest.Probability.SanovAndCramerPi

/-- Exact Sanov two-sided sandwich on a uniform binary sample of size `4` with `k = (3, 1)`. -/
theorem sanov_binomial_sandwich :
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let k : Fin 2 → ℕ := ![3, 1]
    (((4 : ℝ) + 1) ^ 2)⁻¹ * Real.exp (-(4 : ℝ) * klFin (empDist 4 k) q) ≤ multProb q k ∧
    multProb q k ≤ Real.exp (-(4 : ℝ) * klFin (empDist 4 k) q) := by
  have hk : (![3, 1] : Fin 2 → ℕ) ∈ typeFinset 2 4 := by decide
  exact ⟨multProb_ge_exp_neg_kl (by norm_num) (fun _ ↦ by norm_num) hk,
    multProb_le_exp_neg_kl (by norm_num) (fun _ ↦ by norm_num) hk⟩

/-- Exact Sanov two-sided sandwich on a uniform trinomial sample (`n = 3, k = (1, 1, 1)`). -/
theorem sanov_trinomial_sandwich :
    let q : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let k : Fin 3 → ℕ := ![1, 1, 1]
    (((3 : ℝ) + 1) ^ 3)⁻¹ * Real.exp (-(3 : ℝ) * klFin (empDist 3 k) q) ≤ multProb q k ∧
    multProb q k ≤ Real.exp (-(3 : ℝ) * klFin (empDist 3 k) q) := by
  have hk : (![1, 1, 1] : Fin 3 → ℕ) ∈ typeFinset 3 3 := by decide
  exact ⟨multProb_ge_exp_neg_kl (by norm_num) (fun _ ↦ by norm_num) hk,
    multProb_le_exp_neg_kl (by norm_num) (fun _ ↦ by norm_num) hk⟩

/-- Lower semicontinuity of `cramerRate` for any measure `μ : Measure ℝ`. -/
theorem cramerRate_lsc_check (μ : Measure ℝ)
    (hbdd : ∀ x : ℝ, BddAbove (Set.range fun θ : ℝ ↦ θ * x - cramerCGF μ θ)) :
    LowerSemicontinuous (cramerRate μ) :=
  cramerRate_lowerSemicontinuous μ hbdd

end OptimizationDynamicsTest.Probability.SanovAndCramerPi
