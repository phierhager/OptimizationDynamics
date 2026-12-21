/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.PEP.OptimizedGradient
import OptimizationDynamics.Complexity.PEP.ProximalPEP
import OptimizationDynamics.Complexity.PEP.ExtragradientPEP

/-!
# Regression tests for Section 9 OGM, proximal PEP, and extragradient PEP (9.07-9.09)

Pins concrete witnesses and verifies `#print axioms` for every `@[main_result]` declaration in
`OptimizedGradient`, `ProximalPEP`, and `ExtragradientPEP`.
-/

open OptimizationDynamics

section Witnesses

/-- OGM matches the exact `L R² / (2 Θ_1²) = L R² / 8` bound on `f(x) = x² / 2`. -/
example (R : ℝ) :
    let f : ℝ → ℝ := fun z ↦ (1 : ℝ) / 2 * z ^ 2
    let F : ℝ → ℝ := fun z ↦ (1 : ℝ) * z
    f (ogmFinalPoint 1 F R 1) - f 0 = (1 : ℝ) * ‖R - 0‖ ^ 2 / (2 * ogmLastTheta 1 ^ 2) :=
  (ogm_one_step_exact_worst_case (L := 1) (by norm_num) R).2.2.2.2.1

/-- The 2D skew-symmetric rotation attains `‖x₂ - x₁‖² = R² / 4` at `N = 1`. -/
example (R : ℝ) :
    let c : ℝ := (Real.sqrt (1 : ℝ))⁻¹
    let step : ℝ × ℝ → ℝ × ℝ := fun p ↦
      ((p.1 + c * p.2) / (1 + c ^ 2), (p.2 - c * p.1) / (1 + c ^ 2))
    let x := fun k ↦ step^[k] (R, 0)
    ((x 2).1 - (x 1).1) ^ 2 + ((x 2).2 - (x 1).2) ^ 2 = ((1 : ℝ) ^ 1 / ((1 : ℝ) + 1) ^ 2) * R ^ 2 :=
  by simpa using ppa_skew_exact_lower_bound 1 le_rfl R

/-- At `γ = 1 / L`, extragradient on a 2D rotation keeps constant operator norm. -/
example (x₀ : ℝ × ℝ) (k : ℕ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-1 * p.2, 1 * p.1)
    let x := extragradientPlus (1 : ℝ)⁻¹ (1 : ℝ)⁻¹ F x₀ k
    (F x).1 ^ 2 + (F x).2 ^ 2 = (1 : ℝ) ^ 2 * (x₀.1 ^ 2 + x₀.2 ^ 2) :=
  eg_at_inverse_lip_const_norm 1 (by norm_num) x₀ k

end Witnesses

#print axioms OptimizationDynamics.ogm_worst_case_objective_gap_le
#print axioms OptimizationDynamics.ogm_inv_sq_rate
#print axioms OptimizationDynamics.ogm_last_iterate_grad_norm_sq_le
#print axioms OptimizationDynamics.ogm_one_step_exact_worst_case

#print axioms OptimizationDynamics.ppa_monotone_residual_sq_le
#print axioms OptimizationDynamics.ppa_one_step_sharp_residual_sq_le
#print axioms OptimizationDynamics.ppa_skew_exact_lower_bound
#print axioms OptimizationDynamics.ppa_strongly_monotone_sharp_contraction
#print axioms OptimizationDynamics.ppa_convex_sharp_objective_gap_le
#print axioms OptimizationDynamics.ppa_convex_exact_worst_case
#print axioms OptimizationDynamics.fbs_strongly_convex_smooth_sharp_contraction
#print axioms OptimizationDynamics.reflected_resolvent_strongly_monotone_contraction
#print axioms OptimizationDynamics.douglas_rachford_contraction_of_reflected
#print axioms OptimizationDynamics.peaceman_rachford_contraction_of_reflected

#print axioms OptimizationDynamics.eg_monotone_lipschitz_norm_sq_antitone
#print axioms OptimizationDynamics.eg_monotone_lipschitz_last_iterate_sq_le
#print axioms OptimizationDynamics.eg_monotone_lipschitz_optimal_step_sq_le
#print axioms OptimizationDynamics.eg_at_inverse_lip_const_norm
#print axioms OptimizationDynamics.og_monotone_lipschitz_lyapunov_descent
#print axioms OptimizationDynamics.og_monotone_lipschitz_sum_sq_le
#print axioms OptimizationDynamics.og_monotone_lipschitz_residual_tendsto_zero
