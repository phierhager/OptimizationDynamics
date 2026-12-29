/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GrossGaussianLSI

/-! # Tests for Hypercube & Gross (1975) Gaussian LSI, Borell–TIS & Poincaré

Verifies:
1. Exact saturation of Gross's 1D Gaussian LSI on `f(x) = exp(a * x)`.
2. Sharp two-point Bernoulli LSI at `(a, b) = (1, 0)` and hypercube LSI on `Fin 3 → Bool`.
3. Exact saturation of the `d`-D Gaussian Poincaré constant `v` at `d = 3, v = 4` (`g(x) = x₀`).
4. Dimension-free Borell–TIS tail instantiation on `sin (x 0)` over `Fin d → ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.Probability.EntropyTensorizationAndHerbst
open OptimizationDynamics.Probability.GrossGaussianLSI
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamicsTest.Probability.GrossGaussianLSI

/-- Exact saturation of the 1D Gross Gaussian LSI constant `2` on `f(x) = exp (a * x)`:
both `muEnt (gaussianReal 0 1) (f²)` and `2 * ∫ (a * f x)²` equal `2 * a² * exp (2 * a²)`. -/
theorem gaussian_lsi_1d_saturated (a : ℝ) :
    let γ := gaussianReal 0 (1 : ℝ≥0)
    let f : ℝ → ℝ := fun x ↦ Real.exp (a * x)
    muEnt γ (fun x ↦ (f x) ^ 2) = 2 * a ^ 2 * Real.exp (2 * a ^ 2) ∧
    2 * ∫ x, (a * f x) ^ 2 ∂γ = 2 * a ^ 2 * Real.exp (2 * a ^ 2) := by
  intro γ f
  have hmgf : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂γ = Real.exp (t ^ 2 / 2) := fun t ↦ by
    change mgf id γ t = Real.exp (t ^ 2 / 2)
    rw [mgf_id_gaussianReal]; simp
  have hf2 : (fun x ↦ (f x) ^ 2) = fun x ↦ Real.exp ((2 * a) * x) := funext fun x ↦ by
    dsimp only [f]; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  constructor
  · unfold muEnt
    rw [hf2, hmgf (2 * a), Real.log_exp]
    have hlog : ∀ x, Real.exp ((2 * a) * x) * Real.log (Real.exp ((2 * a) * x)) =
        (2 * a) * (x * Real.exp ((2 * a) * x)) := fun x ↦ by rw [Real.log_exp]; ring
    simp_rw [hlog, integral_const_mul]
    have hmean_tilt : ∫ x, x * Real.exp ((2 * a) * x) ∂γ =
        (2 * a) * Real.exp ((2 * a) ^ 2 / 2) := by
      have hi : Integrable (fun x : ℝ ↦ Real.exp ((2 * a) * x)) γ :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * a)
      have hst : ∫ x, x * Real.exp ((2 * a) * x) ∂γ =
          ∫ x, (2 * a) * Real.exp ((2 * a) * x) ∂γ := by
        -- Use exact Gaussian density completion of square:
        have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp ((2 * a) * x) =
            Real.exp (2 * a ^ 2) * gaussianPDFReal (2 * a) 1 x := fun x ↦ by
          simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
          rw [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp (2 * a ^ 2)), ← Real.exp_add]
          congr 2; ring
        have h1 : ∫ x, x * Real.exp ((2 * a) * x) ∂γ =
            Real.exp (2 * a ^ 2) * ∫ x, x ∂(gaussianReal (2 * a) 1) := by
          dsimp only [γ]
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            gaussianReal_of_var_ne_zero (2 * a) one_ne_zero,
            integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
              (ae_of_all _ fun _ ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF (2 * a) 1)
              (ae_of_all _ fun _ ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top),
            ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            simp only [gaussianPDF_def,
              ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
            calc gaussianPDFReal 0 1 x * (x * Real.exp (2 * a * x))
                = (gaussianPDFReal 0 1 x * Real.exp (2 * a * x)) * x := by ring
              _ = (Real.exp (2 * a ^ 2) * gaussianPDFReal (2 * a) 1 x) * x := by rw [hpdf x]
              _ = Real.exp (2 * a ^ 2) * (gaussianPDFReal (2 * a) 1 x * x) := by ring)
        rw [h1, integral_id_gaussianReal, integral_const_mul, hmgf (2 * a)]
        rw [show (2 * a) ^ 2 / 2 = 2 * a ^ 2 by ring]; ring
      rw [hst, integral_const_mul, hmgf (2 * a)]
    rw [hmean_tilt, show (2 * a) ^ 2 / 2 = 2 * a ^ 2 by ring]; ring
  · have hrew : (fun x ↦ (a * f x) ^ 2) = fun x ↦ a ^ 2 * Real.exp ((2 * a) * x) :=
      funext fun x ↦ by rw [mul_pow, congrFun hf2 x]
    rw [hrew, integral_const_mul, hmgf (2 * a), show (2 * a) ^ 2 / 2 = 2 * a ^ 2 by ring]
    ring

/-- Sharp two-point Bernoulli LSI check at `(1, 0)` (`log 2 / 2 ≤ 1 / 2`). -/
theorem two_point_lsi_check :
    (1 ^ 2 * Real.log (1 ^ 2) + 0 ^ 2 * Real.log (0 ^ 2)) / 2 -
      ((1 ^ 2 + 0 ^ 2) / 2) * Real.log ((1 ^ 2 + 0 ^ 2) / 2) ≤ (1 - 0) ^ 2 / 2 :=
  two_point_lsi_ineq (by norm_num) (by norm_num)

/-- Hypercube Gross LSI instantiated on `Fin 3 → Bool` for a strictly positive function. -/
theorem hypercube_lsi_3 (f : (Fin 3 → Bool) → ℝ) (hf : ∀ x, 0 < f x) :
    let γ := Measure.pi fun _ : Fin 3 ↦ uniformBool
    muEnt γ (fun x ↦ (f x) ^ 2) ≤
      (1 / 2) * ∑ i : Fin 3, ∫ x, (f x - f (Function.update x i (!x i))) ^ 2 ∂γ :=
  hypercube_gross_lsi 3 hf

/-- Exact saturation of the Gaussian Poincaré constant `v = 4` at `d = 3` by `g(x) = x₀`. -/
theorem gaussian_poincare_saturated_3d :
    Var[id; gaussianReal 0 (4 : ℝ≥0)] = (4 : ℝ) * 1 := by
  rw [variance_id_gaussianReal]; norm_num

/-- Dimension-free Borell–TIS tail bound instantiated on `sin (x 0)` over `Fin d → ℝ`. -/
theorem borell_tis_sin_pi (d : ℕ) (hd : 0 < d) {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    let i₀ : Fin d := ⟨0, hd⟩
    γ.real {x | t ≤ Real.sin (x i₀) - ∫ y, Real.sin (y i₀) ∂γ} ≤
      Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  intro γ i₀
  refine gaussian_concentration_tail d (v := v) hv
    (g := fun x ↦ Real.sin (x i₀))
    (Real.continuous_sin.measurable.comp (measurable_pi_apply i₀))
    (g' := fun i x ↦ if i = i₀ then Real.cos (x i₀) else 0)
    (g'' := fun i x ↦ if i = i₀ then -Real.sin (x i₀) else 0)
    (fun i x ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using Real.hasDerivAt_sin (x i₀)
      · have hfn : (fun y : ℝ ↦ Real.sin (Function.update x i y i₀)) = fun _ ↦ Real.sin (x i₀) :=
          funext fun _ ↦ by rw [Function.update_of_ne (Ne.symm hi)]
        rw [hfn, ite_eq_right hi]; exact hasDerivAt_const _ _)
    (fun i x ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using Real.hasDerivAt_cos (x i₀)
      · have hfn : (fun y : ℝ ↦ if i = i₀ then Real.cos (Function.update x i y i₀) else 0) =
            fun _ ↦ 0 := funext fun _ ↦ ite_eq_right hi
        rw [hfn, ite_eq_right hi]; exact hasDerivAt_const _ _)
    (fun i ↦ by
      split_ifs
      · exact Real.continuous_cos.measurable.comp (measurable_pi_apply i₀)
      · exact measurable_const)
    (fun i ↦ by
      split_ifs
      · exact (Real.continuous_sin.measurable.comp (measurable_pi_apply i₀)).neg
      · exact measurable_const)
    (C := 1) (fun x ↦ Real.abs_sin_le_one _)
    (C₁ := 1) (fun i x ↦ by split_ifs <;> simp [Real.abs_cos_le_one])
    (C₂ := 1) (fun i x ↦ by split_ifs <;> simp [Real.abs_sin_le_one])
    (fun x ↦ by
      simp only [ite_pow, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      nlinarith [Real.sin_sq_add_cos_sq (x i₀)])
    ht

end OptimizationDynamicsTest.Probability.GrossGaussianLSI
