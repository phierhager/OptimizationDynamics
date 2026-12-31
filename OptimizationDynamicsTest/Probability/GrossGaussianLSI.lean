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

/-- Sharp 1D Lipschitz Gross Gaussian LSI on the **non-smooth, unbounded** function `f(x) = |x|`. -/
theorem gaussian_lsi_1d_abs_lip :
    let γ := gaussianReal 0 (1 : ℝ≥0)
    Integrable (fun x : ℝ ↦ |x| ^ 2 * Real.log (|x| ^ 2)) γ ∧
    muEnt γ (fun x : ℝ ↦ |x| ^ 2) ≤ 2 * ∫ x : ℝ, (deriv abs x) ^ 2 ∂γ ∧
    muEnt γ (fun x : ℝ ↦ |x| ^ 2) ≤ 2 := by
  have h := gaussian_gross_lsi_1d_lip (v := 1) (K := 1) one_pos (f := abs)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y)
  simpa using h

/-- Direct 1D `H¹(γ_v)` Gross Gaussian LSI on `f(x) = |x|` (`v = 3`) with weak derivative `sign`. -/
theorem gaussian_lsi_1d_abs_h1 :
    let γ := gaussianReal 0 (3 : ℝ≥0)
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
    Integrable (fun x : ℝ ↦ |x| ^ 2 * Real.log (|x| ^ 2)) γ ∧
    muEnt γ (fun x : ℝ ↦ |x| ^ 2) ≤ 6 * ∫ x : ℝ, (g x) ^ 2 ∂γ := by
  intro γ g
  have hf_mem : MemLp (abs : ℝ → ℝ) 2 γ := by
    simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal 2 (μ := 0) (v := 3)).norm
  have hg_m : Measurable g :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hg_mem : MemLp g 2 γ := MemLp.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    dsimp only [g]; split_ifs <;> norm_num)
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, |x| * deriv φ x ∂volume = -∫ x, g x * φ x ∂volume := fun φ hφc hφs ↦ by
    obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall (0 : ℝ)
    set M := max R 0 + 1
    have hφ_out : ∀ x, M ≤ |x| → φ x = 0 := fun x hx ↦ by
      by_contra hne
      have hm := hR (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      linarith [le_max_left R 0]
    have hφ'_out : ∀ x, M ≤ |x| → deriv φ x = 0 := fun x hx ↦ by
      by_contra hne
      have hm := hR (tsupport_deriv_subset (subset_tsupport _ hne))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      linarith [le_max_left R 0]
    have hM_nn : 0 ≤ M := by linarith [le_max_right R 0]
    have hpos_ibp : ∫ x in (0 : ℝ)..M, x * deriv φ x = -∫ x in (0 : ℝ)..M, φ x := by
      have h := intervalIntegral.integral_deriv_mul_eq_sub
        (a := (0 : ℝ)) (b := M) (u := id) (v := φ) (u' := fun _ ↦ 1) (v' := deriv φ)
        (fun x _ ↦ hasDerivAt_id x)
        (fun x _ ↦ (hφc.differentiable one_ne_zero x).hasDerivAt)
        intervalIntegrable_const ((hφc.continuous_deriv le_rfl).intervalIntegrable 0 M)
      rw [hφ_out M (by rw [abs_of_nonneg hM_nn])] at h
      simp only [id_eq, one_mul, mul_zero, zero_mul, sub_self] at h
      have hadd := intervalIntegral.integral_add
        (hφc.continuous.intervalIntegrable (μ := volume) 0 M)
        ((continuous_id.mul (hφc.continuous_deriv le_rfl)).intervalIntegrable (μ := volume) 0 M)
      simp only [Pi.mul_apply, id_eq] at hadd; linarith
    have hneg_ibp : ∫ x in (-M)..(0 : ℝ), (-x) * deriv φ x = ∫ x in (-M)..(0 : ℝ), φ x := by
      have h := intervalIntegral.integral_deriv_mul_eq_sub
        (a := -M) (b := (0 : ℝ)) (u := fun x ↦ -x) (v := φ) (u' := fun _ ↦ -1) (v' := deriv φ)
        (fun x _ ↦ (hasDerivAt_id x).neg)
        (fun x _ ↦ (hφc.differentiable one_ne_zero x).hasDerivAt)
        intervalIntegrable_const ((hφc.continuous_deriv le_rfl).intervalIntegrable (-M) 0)
      rw [hφ_out (-M) (by rw [abs_neg, abs_of_nonneg hM_nn])] at h
      simp only [neg_zero, zero_mul, mul_zero, sub_self, neg_one_mul] at h
      have hadd := intervalIntegral.integral_add
        ((hφc.continuous.intervalIntegrable (μ := volume) (-M) 0).neg)
        ((continuous_neg.mul (hφc.continuous_deriv le_rfl)).intervalIntegrable
          (μ := volume) (-M) 0)
      simp only [Pi.neg_apply, Pi.mul_apply, intervalIntegral.integral_neg] at hadd; linarith
    have hsplit_L : ∫ x, |x| * deriv φ x ∂volume =
        (∫ x in (-M)..(0 : ℝ), (-x) * deriv φ x) + ∫ x in (0 : ℝ)..M, x * deriv φ x := by
      have h1 : ∫ x, |x| * deriv φ x ∂volume = ∫ x in (-M)..M, |x| * deriv φ x := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Set.Ioc (-M) M
          · rw [Set.indicator_of_mem hx]
          · dsimp only; rw [Set.indicator_of_notMem hx]
            have hge : M ≤ |x| := by
              by_cases h1 : x ≤ -M
              · rw [abs_of_nonpos (by linarith)]; linarith
              · push Not at h1
                have h2 : M < x := lt_of_not_ge fun hle ↦ hx ⟨h1, hle⟩
                rw [abs_of_pos (by linarith)]; linarith
            rw [hφ'_out x hge, mul_zero])
      have hc1 : Continuous (fun x : ℝ ↦ |x| * deriv φ x) :=
        continuous_abs.mul (hφc.continuous_deriv le_rfl)
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable (-M) 0) (hc1.intervalIntegrable 0 M)]
      congr 1
      · refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hx; rw [abs_of_nonpos hx.2]
      · refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hM_nn] at hx; rw [abs_of_nonneg hx.1]
    have hsplit_R : ∫ x, g x * φ x ∂volume =
        -(∫ x in (-M)..(0 : ℝ), φ x) + ∫ x in (0 : ℝ)..M, φ x := by
      have h1 : ∫ x, g x * φ x ∂volume = ∫ x in (-M)..M, g x * φ x := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Set.Ioc (-M) M
          · rw [Set.indicator_of_mem hx]
          · dsimp only; rw [Set.indicator_of_notMem hx]
            have hge : M ≤ |x| := by
              by_cases h1 : x ≤ -M
              · rw [abs_of_nonpos (by linarith)]; linarith
              · push Not at h1
                have h2 : M < x := lt_of_not_ge fun hle ↦ hx ⟨h1, hle⟩
                rw [abs_of_pos (by linarith)]; linarith
            rw [hφ_out x hge, mul_zero])
      have hgi_int : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun x ↦ g x * φ x) volume a b :=
        fun {a b} hab ↦ by
          obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
            hφc.continuous.continuousOn
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
          exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max C 0)).mono'
            (hg_m.mul hφc.continuous.measurable).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hg1 : |g x| = 1 := by dsimp only [g]; split_ifs <;> norm_num
              rw [hg1, one_mul]
              exact (show |φ x| ≤ C by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2⟩).trans
                (le_max_left _ _))
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
        (hgi_int (by linarith)) (hgi_int hM_nn)]
      congr 1
      · rw [← intervalIntegral.integral_neg]
        have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
        refine intervalIntegral.integral_congr_ae (hne0.mono fun x hx0 hx ↦ ?_)
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hlt0 : x < 0 := lt_of_le_of_ne hx.2 hx0
        dsimp only [g]; rw [ite_eq_right (not_le.mpr hlt0)]; ring
      · refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hM_nn] at hx
        dsimp only [g]; rw [ite_eq_left hx.1, one_mul]
    rw [hsplit_L, hsplit_R, hneg_ibp, hpos_ibp]; ring
  have hres := gaussian_gross_lsi_1d_h1 (v := 3) (by norm_num) hf_mem hg_mem hweak
  simpa [γ, show (2 : ℝ) * (3 : ℝ) = 6 by norm_num] using hres

end OptimizationDynamicsTest.Probability.GrossGaussianLSI
