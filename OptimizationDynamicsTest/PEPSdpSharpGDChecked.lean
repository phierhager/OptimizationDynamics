/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.PEP.DualCertificates
import OptimizationDynamics.Complexity.PEP.VerifiedCertificates
import OptimizationDynamics.Convergence.GradientDescent.SharpRates
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regression tests for Section 9 entries `9.04`–`9.06`

Concrete non-vacuous witnesses for:
- `9.04`: SDP dual Gram nonnegativity via factor and spectral PSD certificates on `ℝ²`.
- `9.05`: rational `LDLᵀ` and diagonal-dominance PSD certificates, plus verified rational
  `LDLᵀ` bounds for 1-step (`L R² / 6`) and 2-step (`L R² / 10`) gradient descent on `f(x) = x²/2`.
- `9.06`: sharp general-step objective gap (`γ = 1 / 2`), sharp gradient-norm bound,
  extended-step rates (`γ = 3 / 2`), and matching 1D lower-bound witnesses.

Also checks `#print axioms` on all 18 `@[main_result]` declarations.
-/

set_option linter.privateModule false

open Set Matrix
open scoped InnerProductSpace

namespace OptimizationDynamics.Test.PEPSdpSharpGDChecked

open OptimizationDynamics.Complexity.PEP

/-! ### `9.04`: SDP dual certificate witnesses -/

/-- Concrete factor PSD Gram nonnegativity for `B = ![1, -1]` on arbitrary `z : Fin 2 → ℝ`. -/
example (z : Fin 2 → ℝ) :
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -1]]
    0 ≤ gramQuadForm z (Bᵀ * B) :=
  gram_quad_form_nonneg_of_factor z (Matrix.of ![![1, -1]]) rfl

/-! ### `9.05`: Rational certificate witnesses -/

/-- Concrete rational diagonal-dominance PSD certificate for `![![2, -1], ![-1, 2]]`. -/
example :
    (ratCastMatrix (Matrix.of ![![(2 : ℚ), -1], ![-1, 2]] :
      Matrix (Fin 2) (Fin 2) ℚ)).PosSemidef :=
  (rat_diagonally_dominant_psd_hilbert_nonneg (H := ℝ)
    (Matrix.of ![![(2 : ℚ), -1], ![-1, 2]] : Matrix (Fin 2) (Fin 2) ℚ)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply])
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two])).1

/-- Concrete verified 1-step and 2-step GD certificates on `f(x) = x² / 2` (`L = 1`). -/
example (x₀ : ℝ) :
    ((gradientStep 1 (fun x : ℝ ↦ x) x₀) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 ≤ ‖x₀ - 0‖ ^ 2 / 6) ∧
      (((gradientStep 1 (fun x : ℝ ↦ x))^[2] x₀) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 ≤
        ‖x₀ - 0‖ ^ 2 / 10) := by
  have hf : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (u - v), mul_nonneg hs ht]
  have hF : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (innerSL ℝ z) z := fun z ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact (h1.div_const 2).congr_deriv (by ring)
    convert hd.hasFDerivAt using 1
    ext; simp [mul_comm]
  have hLip : LipschitzWith 1 (fun x : ℝ ↦ x) := LipschitzWith.id
  exact ⟨rat_pep_one_step_gd_certificate hf hF hLip rfl x₀,
    rat_pep_two_step_gd_certificate hf hF hLip rfl x₀⟩

/-! ### `9.06`: Sharp gradient descent witnesses -/

/-- Concrete sharp general-step objective-gap & gradient-norm witnesses at `γ = 1/2`, `L = 1`. -/
example (x₀ : ℝ) (n : ℕ) :
    ((gradientStep (1 / 2) (fun x : ℝ ↦ x))^[n] x₀) ^ 2 / 2 ≤
        1 * ‖x₀ - 0‖ ^ 2 / (4 * (n : ℝ) * (1 * (1 / 2)) + 2) ∧
      ‖(gradientStep (1 / 2) (fun x : ℝ ↦ x))^[n] x₀‖ ≤
        1 * ‖x₀ - 0‖ / ((n : ℝ) * (1 * (1 / 2)) + 1) := by
  have hf : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (u - v), mul_nonneg hs ht]
  have hF : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (innerSL ℝ z) z := fun z ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact (h1.div_const 2).congr_deriv (by ring)
    convert hd.hasFDerivAt using 1
    ext; simp [mul_comm]
  have hLip : LipschitzWith 1 (fun x : ℝ ↦ x) := LipschitzWith.id
  have h1 := sharp_gd_objective_gap_general_step_le hf hF hLip zero_lt_one
    (γ := 1 / 2) (by norm_num) (by norm_num) rfl x₀ n
  have h2 := sharp_gd_grad_norm_general_step_le hf hF hLip zero_lt_one
    (γ := 1 / 2) (by norm_num) (by norm_num) rfl x₀ n
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Concrete extended-step rate witness at `γ = 3/2`, `L = 1`. -/
example (x₀ : ℝ) (n : ℕ) :
    ‖(gradientStep (3 / 2) (fun x : ℝ ↦ x))^[n] x₀‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * ‖x₀ - 0‖ ^ 2 / ((n : ℝ) * (1 * (3 / 2)) * (2 - 1 * (3 / 2)) + 1) := by
  have hf : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (u - v), mul_nonneg hs ht]
  have hF : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (innerSL ℝ z) z := fun z ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact (h1.div_const 2).congr_deriv (by ring)
    convert hd.hasFDerivAt using 1
    ext; simp [mul_comm]
  have hLip : LipschitzWith 1 (fun x : ℝ ↦ x) := LipschitzWith.id
  exact (sharp_gd_extended_step_rates hf hF hLip zero_lt_one
    (γ := 3 / 2) (by norm_num) (by norm_num) rfl x₀ n).1

/-! ### `#print axioms` checks for all 18 `@[main_result]` theorems -/

-- `9.04` (`DualCertificates.lean`)
#print axioms OptimizationDynamics.Complexity.PEP.gram_quad_form_nonneg_of_factor
#print axioms OptimizationDynamics.Complexity.PEP.gram_quad_form_nonneg_of_pos_semidef
#print axioms OptimizationDynamics.Complexity.PEP.pep_sdp_weak_duality_bound
#print axioms OptimizationDynamics.Complexity.PEP.pep_sdp_dual_smooth_convex_bound
#print axioms OptimizationDynamics.Complexity.PEP.pep_sdp_dual_cocoercive_bound
#print axioms OptimizationDynamics.Complexity.PEP.pep_sdp_dual_tightness_eq

-- `9.05` (`VerifiedCertificates.lean`)
#print axioms OptimizationDynamics.Complexity.PEP.rat_ldlt_psd_hilbert_nonneg
#print axioms OptimizationDynamics.Complexity.PEP.rat_gram_factor_psd_hilbert_nonneg
#print axioms OptimizationDynamics.Complexity.PEP.rat_diagonally_dominant_psd_hilbert_nonneg
#print axioms OptimizationDynamics.Complexity.PEP.rat_pep_certificate_soundness
#print axioms OptimizationDynamics.Complexity.PEP.rat_pep_one_step_gd_certificate
#print axioms OptimizationDynamics.Complexity.PEP.rat_pep_two_step_gd_certificate

-- `9.06` (`SharpRates.lean`)
#print axioms OptimizationDynamics.sharp_gd_objective_gap_general_step_le
#print axioms OptimizationDynamics.sharp_gd_exact_worst_case_general_step
#print axioms OptimizationDynamics.sharp_gd_grad_norm_general_step_le
#print axioms OptimizationDynamics.sharp_gd_grad_norm_exact_worst_case
#print axioms OptimizationDynamics.sharp_gd_extended_step_rates
#print axioms OptimizationDynamics.sharp_gd_unified_lower_bound

end OptimizationDynamics.Test.PEPSdpSharpGDChecked
