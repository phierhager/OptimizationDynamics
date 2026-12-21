/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.StochasticInclusion
import Mathlib.Tactic.NormNum

/-! # Regression tests for stochastic differential inclusions (`4.22`) -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace StochasticInclusionRegression

private def driftInterval (x : ℝ) : Set ℝ := Set.Icc (x - 1) (x + 1)

private def diffSingleton (_ : ℝ) : Set ℝ := {1}

private theorem driftInterval_lip : IsSetLipschitz 1 driftInterval := by
  intro x y u hu
  rcases hu with ⟨hlo, hhi⟩
  refine ⟨max (y - 1) (min u (y + 1)), ⟨le_max_left _ _, ?_⟩, ?_⟩
  · refine max_le ?_ (min_le_right _ _)
    linarith
  · by_cases h1 : u ≤ y + 1
    · by_cases h2 : y - 1 ≤ u
      · have hmin : min u (y + 1) = u := min_eq_left h1
        have hmax : max (y - 1) u = u := max_eq_right h2
        rw [hmin, hmax, sub_self, abs_zero]
        exact mul_nonneg (by norm_num) (abs_nonneg _)
      · have hmin : min u (y + 1) = u := min_eq_left h1
        have hmax : max (y - 1) u = y - 1 := max_eq_left (le_of_not_ge h2)
        rw [hmin, hmax, NNReal.coe_one, one_mul, abs_le]
        constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · have hmin : min u (y + 1) = y + 1 := min_eq_right (le_of_not_ge h1)
      have hmax : max (y - 1) (y + 1) = y + 1 := max_eq_right (by linarith)
      rw [hmin, hmax, NNReal.coe_one, one_mul, abs_le]
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]

private theorem diffSingleton_lip : IsSetLipschitz 0 diffSingleton := by
  intro x y u hu
  rw [diffSingleton, Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨1, Set.mem_singleton 1, by simp⟩

-- Distinct extremal solutions exist when the drift correspondence separates at `x₀ = 0`.
example :
    ∃ (X₁ X₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (β₁ H₁ β₂ H₂ : PredictableL2 wienerMeasure wienerFiltration 1),
      IsWienerSDISolution 1 driftInterval diffSingleton 0 X₁ β₁ H₁ ∧
      IsWienerSDISolution 1 driftInterval diffSingleton 0 X₂ β₂ H₂ ∧
      ¬ (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ 1, X₁ t ω = X₂ t ω) := by
  refine exists_distinct_wiener_sdi_solutions 1 zero_lt_one
    (fun x ↦ ⟨x, by constructor <;> linarith⟩)
    (fun x ↦ isCompact_Icc)
    driftInterval_lip
    (fun _ ↦ ⟨1, Set.mem_singleton 1⟩)
    (fun _ ↦ isCompact_singleton)
    (fun _ ↦ convex_singleton 1)
    diffSingleton_lip 0 ?_
  have hlo : lowerSelection driftInterval 0 = -1 := by
    apply le_antisymm
    · exact csInf_le (isCompact_Icc.bddBelow) (by norm_num [driftInterval])
    · exact le_csInf ⟨0, by norm_num [driftInterval]⟩ fun u hu ↦ by linarith [hu.1]
  have hhi : upperSelection driftInterval 0 = 1 := by
    apply le_antisymm
    · exact csSup_le ⟨0, by norm_num [driftInterval]⟩ fun u hu ↦ by linarith [hu.2]
    · exact le_csSup (isCompact_Icc.bddAbove) (by norm_num [driftInterval])
  change lowerSelection driftInterval 0 ≠ upperSelection driftInterval 0
  rw [hlo, hhi]
  norm_num

-- Closed-graph linear-growth Euler–Maruyama approximations exist without Lipschitz drift.
example :
    ∃ (Xh : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (βh Hh : PredictableL2 wienerMeasure wienerFiltration (wienerEulerTime (1 / 4) 4)),
      IsWienerEulerInclusionApprox (fun _ ↦ Set.Icc (-1 : ℝ) 1) (fun _ ↦ {1}) 0 (1 / 4) 4
        Xh βh Hh := by
  have hFclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1} :=
    isClosed_Icc.preimage continuous_snd
  have hGclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ ({1} : Set ℝ)} :=
    isClosed_singleton.preimage continuous_snd
  obtain ⟨Xh, βh, Hh, happrox, _⟩ := exists_wiener_marchaud_euler_inclusion
    (F := fun _ ↦ Set.Icc (-1 : ℝ) 1) (G := fun _ ↦ ({1} : Set ℝ))
    (fun _ ↦ ⟨0, by norm_num⟩) hFclosed
    (fun _ ↦ ⟨1, Set.mem_singleton 1⟩) hGclosed
    (Cb := 1) (Cσ := 1) (by norm_num) (by norm_num)
    (fun x y hy ↦ by have h : |y| ≤ 1 := abs_le.mpr hy; linarith [abs_nonneg x])
    (fun _ y hy ↦ by rw [Set.mem_singleton_iff] at hy; subst hy; norm_num)
    0 (h := 1 / 4) (by rw [← NNReal.coe_le_coe]; norm_num) 4
  exact ⟨Xh, βh, Hh, happrox⟩

#print axioms exists_wiener_lipschitz_sdi
#print axioms exists_global_wiener_lipschitz_sdi
#print axioms exists_wiener_marchaud_euler_inclusion
#print axioms exists_predictable_control_of_sdi_solution

end StochasticInclusionRegression
