/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimIndepBrownian
public import OptimizationDynamics.OptimalControl.Stochastic.BDGAndMartingaleProblem
public import OptimizationDynamics.Probability.ItoFormula
public import Mathlib.Probability.Distributions.Gaussian.Real
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Lévy's Characterization of Brownian Motion and Itô–Stratonovich Calculus

Formalizes two cornerstones of stochastic calculus ([karatzasshreve1991], Theorems 3.3.16
and Section 3.3.C; Revuz–Yor Chapters IV and V):

1. **Lévy's characterization of Brownian motion:**
   - `levy_exp_increment_cexp`: from the complex exponential martingale identity
     `∫_A exp(i θ M_t + ½ θ² t) = ∫_A exp(i θ M_s + ½ θ² s)` for `s ≤ t`, `A ∈ ℱ_s`, recovers
     `∫_A exp(i θ (M_t - M_s)) = μ.real A * exp(-½ θ² (t - s))`.
   - `levy_increment_law_gaussian`: `Measure.ext_of_charFun` pins down the marginal law of
     `M_t - M_s` as `gaussianReal 0 (t - s)`.
   - `levy_increment_indep_filtration`: `(μ.restrict A).map (M_t - M_s) = μ A • N(0, t - s)`
     and hence `Indep (comap (M_t - M_s)) (ℱ_s) μ`.
   - `levy_multidim_characterization`: recovers the full `m`-dimensional
     `IsIndepCexpFilteredBrownian M ℱ μ` via `isIndepFilteredBrownian_of_cexp`.
   - `levy_from_charFun_ode`: bridges the martingale-problem ODE
     `g_A(t) = μ.real A - ½ θ² ∫_s^t g_A(u) du` (from `M_t` and `M_t² - t` martingales via Itô's
     formula and `martingale_problem_const_coeff_charFun`) to Gaussian law and independence!

2. **Itô–Stratonovich conversion calculus:**
   - `itoLeftSum`, `stratMidSum`, `quadCovarSum`: discrete Riemann sums along any partition `P`.
   - `stratMidSum_eq_ito_add_half_covar`: exact pointwise identity
     `stratMidSum X Y P = itoLeftSum X Y P + ½ quadCovarSum X Y P`.
   - `stratMidSum_tendsto_l2`: `L²` convergence of trapezoidal/midpoint Stratonovich sums to
     `I_XY + ½ Q_XY` whenever Itô sums converge to `I_XY` and quadratic covariation sums
     converge to `Q_XY` in `L²`.
   - `stratMidSum_self_eq_half_diff_sq`: exact telescoping identity
     `stratMidSum X X P = (X(P n)² - X(P 0)²) / 2` for every partition `P` and every path!
   - `wiener_quadVar_l2_err_eq`: exact variance identity
     `E[(∑ (ΔB_k)² - T)²] = 2 T² / n` for uniform partitions of `[0, T]` with independent
     `N(0, T / n)` increments.
   - `wiener_quadVar_tendsto_l2`: exact `L²` convergence `[B, B]^{(n)}_T → T` as `n → ∞`.
   - `stratIntegral` & `wiener_stratonovich_chain_rule`: exact Stratonovich chain rule
     `f(X_T) - f(x₀) = ∫₀ᵀ f'(X_s) ∘ dX_s` (with the drift term `∫₀ᵀ f'(X_s) β_s ds` and
     **zero `½ f''` correction term!**) via `wiener_ito_formula`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.BDGAndMartingaleProblem
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.LevyAndStratonovich

/-! ### 1. Lévy's characterization of Brownian motion -/

/-- **Conditional characteristic function identity from the exponential martingale property:**
If `t ↦ exp(i θ M_t + ½ θ² t)` satisfies the martingale set-integral identity on `A ∈ ℱ s`
(for `M_s` strongly `ℱ_s`-measurable), then
`∫_A exp(i θ (M_t - M_s)) = μ.real A * exp(-½ θ² (t - s))`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.16 (Lévy characterization — conditional Gaussian characteristic function)"
  (relation := adapted)]
theorem levy_exp_increment_cexp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} {θ : ℝ}
    (hMs_sm : StronglyMeasurable[ℱ s] (M s))
    (hMt_meas : Measurable (M t))
    (hcexp_mart : ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      ∫ ω in A, Complex.exp (Complex.I * (θ * M t ω : ℝ) +
          ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ)) ∂μ =
        ∫ ω in A, Complex.exp (Complex.I * (θ * M s ω : ℝ) +
          ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ) : ℝ)) ∂μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, Complex.exp (Complex.I * (θ * (M t ω - M s ω) : ℝ)) ∂μ =
      (μ.real A : ℂ) * Complex.exp (-((1 / 2 : ℝ) * θ ^ 2 * ((t : ℝ) - (s : ℝ)) : ℝ)) := by
  have hnorm_cexp : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by simp
  have hcond_s : μ[fun ω ↦ Complex.exp (Complex.I * (θ * M t ω : ℝ) +
        ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ)) | ℱ s] =ᵐ[μ]
      fun ω ↦ Complex.exp (Complex.I * (θ * M s ω : ℝ) +
        ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ) : ℝ)) := by
    have ht_int : Integrable (fun ω ↦ Complex.exp (Complex.I * (θ * M t ω : ℝ) +
        ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ))) μ :=
      Integrable.of_bound
        ((Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id))).add continuous_const)).comp_stronglyMeasurable
          hMt_meas.stronglyMeasurable).aestronglyMeasurable
        (Real.exp ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ)))
        (ae_of_all _ fun ω ↦ by
          rw [Complex.exp_add, norm_mul, show Complex.I * ↑(θ * M t ω) =
            Complex.I * ((θ * M t ω : ℝ) : ℂ) from rfl, hnorm_cexp, one_mul,
            ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)])
    have hs_sm : StronglyMeasurable[ℱ s] (fun ω ↦ Complex.exp (Complex.I * (θ * M s ω : ℝ) +
        ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ) : ℝ))) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))).add continuous_const)).comp_stronglyMeasurable
        hMs_sm
    have hs_int : Integrable (fun ω ↦ Complex.exp (Complex.I * (θ * M s ω : ℝ) +
        ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ) : ℝ))) μ :=
      Integrable.of_bound (hs_sm.mono (ℱ.le s)).aestronglyMeasurable
        (Real.exp ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ)))
        (ae_of_all _ fun ω ↦ by
          rw [Complex.exp_add, norm_mul, show Complex.I * ↑(θ * M s ω) =
            Complex.I * ((θ * M s ω : ℝ) : ℂ) from rfl, hnorm_cexp, one_mul,
            ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)])
    exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) ht_int
      (fun _ _ _ ↦ hs_int.integrableOn)
      (fun S hS _ ↦ (hcexp_mart hS).symm) hs_sm.aestronglyMeasurable).symm
  let g : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * (θ * M s ω : ℝ) -
    ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ))
  have hg_sm : StronglyMeasurable[ℱ s] g :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).sub continuous_const)).comp_stronglyMeasurable
      hMs_sm
  have hg_bd : ∀ ω, ‖g ω‖ = Real.exp (-((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ))) := fun ω ↦ by
    dsimp only [g]
    rw [sub_eq_add_neg, Complex.exp_add, norm_mul,
      show -Complex.I * ↑(θ * M s ω) = Complex.I * ((-(θ * M s ω) : ℝ) : ℂ) by push_cast; ring,
      hnorm_cexp, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hfg_int : Integrable (fun ω ↦ g ω * Complex.exp (Complex.I * (θ * M t ω : ℝ) +
      ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ))) μ := by
    refine Integrable.of_bound
      (((hg_sm.mono (ℱ.le s)).aestronglyMeasurable).mul
        ((Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id))).add continuous_const)).comp_stronglyMeasurable
          hMt_meas.stronglyMeasurable).aestronglyMeasurable)
      1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]
    have harg : -Complex.I * ((θ * M s ω : ℝ) : ℂ) - (((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ) : ℂ) +
        (Complex.I * ((θ * M t ω : ℝ) : ℂ) + (((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ) : ℂ)) =
        Complex.I * ((θ * (M t ω - M s ω) : ℝ) : ℂ) := by push_cast; ring
    rw [← Complex.exp_add, harg, hnorm_cexp]
  have hf_int : Integrable (fun ω ↦ Complex.exp (Complex.I * (θ * M t ω : ℝ) +
      ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ))) μ :=
    Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))).add continuous_const)).comp_stronglyMeasurable
        hMt_meas.stronglyMeasurable).aestronglyMeasurable
      (Real.exp ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ)))
      (ae_of_all _ fun ω ↦ by
        rw [Complex.exp_add, norm_mul, hnorm_cexp, one_mul,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)])
  let f : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (θ * M t ω : ℝ) +
    ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) : ℝ))
  let h : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (θ * M s ω : ℝ) +
    ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ) : ℝ))
  have hre_cond : μ[fun ω ↦ (f ω).re | ℱ s] =ᵐ[μ] fun ω ↦ (h ω).re := by
    have h1 := (Complex.reCLM.comp_condExp_comm hf_int (m := ℱ s)).symm
    filter_upwards [h1, hcond_s] with ω hw hc
    rw [show (fun ω ↦ (f ω).re) = Complex.reCLM ∘ f from rfl, hw]
    exact congrArg Complex.re hc
  have him_cond : μ[fun ω ↦ (f ω).im | ℱ s] =ᵐ[μ] fun ω ↦ (h ω).im := by
    have h1 := (Complex.imCLM.comp_condExp_comm hf_int (m := ℱ s)).symm
    filter_upwards [h1, hcond_s] with ω hw hc
    rw [show (fun ω ↦ (f ω).im) = Complex.imCLM ∘ f from rfl, hw]
    exact congrArg Complex.im hc
  have hset_mul_re : ∀ {u : Ω → ℝ} {v : Ω → ℝ} {w : Ω → ℝ},
      StronglyMeasurable[ℱ s] u → Integrable v μ → Integrable (fun ω ↦ u ω * v ω) μ →
      (μ[v | ℱ s] =ᵐ[μ] w) →
      ∫ ω in A, u ω * v ω ∂μ = ∫ ω in A, u ω * w ω ∂μ := fun {u v w} hu hv huv hvw ↦ by
    have hp := condExp_mul_of_stronglyMeasurable_left hu huv hv
    rw [← setIntegral_condExp (ℱ.le s) huv hA]
    refine setIntegral_congr_ae (ℱ.le s A hA) ?_
    filter_upwards [hp, hvw] with ω hω hw _
    change (μ[u * v | ℱ s]) ω = u ω * w ω
    rw [hω, Pi.mul_apply, hw]
  have hg_re_sm : StronglyMeasurable[ℱ s] (fun ω ↦ (g ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hg_sm
  have hg_im_sm : StronglyMeasurable[ℱ s] (fun ω ↦ (g ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hg_sm
  have hf_re_int : Integrable (fun ω ↦ (f ω).re) μ := Complex.reCLM.integrable_comp hf_int
  have hf_im_int : Integrable (fun ω ↦ (f ω).im) μ := Complex.imCLM.integrable_comp hf_int
  have hbdd_mul_int : ∀ {u v : Ω → ℝ}, AEStronglyMeasurable u μ → Integrable v μ →
      (∃ C : ℝ, ∀ ω, |u ω| ≤ C) → Integrable (fun ω ↦ u ω * v ω) μ := fun {u v} hu hv ⟨C, hC⟩ ↦
    (hv.norm.const_mul C).mono' (hu.mul hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _))
  have hC_g : ∃ C : ℝ, ∀ ω, |(g ω).re| ≤ C ∧ |(g ω).im| ≤ C :=
    ⟨Real.exp (-((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ))), fun ω ↦
      ⟨(Complex.abs_re_le_norm _).trans_eq (hg_bd ω),
       (Complex.abs_im_le_norm _).trans_eq (hg_bd ω)⟩⟩
  have hgre_bd : ∃ C : ℝ, ∀ ω, |(g ω).re| ≤ C := ⟨hC_g.choose, fun ω ↦ (hC_g.choose_spec ω).1⟩
  have hgim_bd : ∃ C : ℝ, ∀ ω, |(g ω).im| ≤ C := ⟨hC_g.choose, fun ω ↦ (hC_g.choose_spec ω).2⟩
  have h1 := hset_mul_re hg_re_sm hf_re_int
    (hbdd_mul_int (hg_re_sm.mono (ℱ.le s)).aestronglyMeasurable hf_re_int hgre_bd) hre_cond
  have h2 := hset_mul_re hg_im_sm hf_im_int
    (hbdd_mul_int (hg_im_sm.mono (ℱ.le s)).aestronglyMeasurable hf_im_int hgim_bd) him_cond
  have h3 := hset_mul_re hg_re_sm hf_im_int
    (hbdd_mul_int (hg_re_sm.mono (ℱ.le s)).aestronglyMeasurable hf_im_int hgre_bd) him_cond
  have h4 := hset_mul_re hg_im_sm hf_re_int
    (hbdd_mul_int (hg_im_sm.mono (ℱ.le s)).aestronglyMeasurable hf_re_int hgim_bd) hre_cond
  have hgh_eq : ∀ ω, g ω * h ω =
      Complex.exp (-((1 / 2 : ℝ) * θ ^ 2 * ((t : ℝ) - (s : ℝ)) : ℝ)) := fun ω ↦ by
    dsimp only [g, h]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hlhs_eq : (fun ω ↦ g ω * f ω) =
      fun ω ↦ Complex.exp (Complex.I * (θ * (M t ω - M s ω) : ℝ)) := by
    ext ω; dsimp only [g, f]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hh_int : Integrable h μ :=
    Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))).add continuous_const)).comp_stronglyMeasurable
        (hMs_sm.mono (ℱ.le s))).aestronglyMeasurable
      (Real.exp ((1 / 2 : ℝ) * θ ^ 2 * (s : ℝ)))
      (ae_of_all _ fun ω ↦ by
        dsimp only [h]
        rw [Complex.exp_add, norm_mul, hnorm_cexp, one_mul,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)])
  have hgh_int : Integrable (fun ω ↦ g ω * h ω) μ := by
    simp_rw [hgh_eq]; exact integrable_const _
  have hset_eq : ∫ ω in A, g ω * f ω ∂μ = ∫ ω in A, g ω * h ω ∂μ := by
    have hr1 : IntegrableOn (fun ω ↦ (g ω).re * (f ω).re) A μ :=
      (hbdd_mul_int (hg_re_sm.mono (ℱ.le s)).aestronglyMeasurable hf_re_int hgre_bd).integrableOn
    have hr2 : IntegrableOn (fun ω ↦ (g ω).im * (f ω).im) A μ :=
      (hbdd_mul_int (hg_im_sm.mono (ℱ.le s)).aestronglyMeasurable hf_im_int hgim_bd).integrableOn
    have hr3 : IntegrableOn (fun ω ↦ (g ω).re * (f ω).im) A μ :=
      (hbdd_mul_int (hg_re_sm.mono (ℱ.le s)).aestronglyMeasurable hf_im_int hgre_bd).integrableOn
    have hr4 : IntegrableOn (fun ω ↦ (g ω).im * (f ω).re) A μ :=
      (hbdd_mul_int (hg_im_sm.mono (ℱ.le s)).aestronglyMeasurable hf_re_int hgim_bd).integrableOn
    have hs1 : IntegrableOn (fun ω ↦ (g ω).re * (h ω).re) A μ :=
      (hbdd_mul_int (hg_re_sm.mono (ℱ.le s)).aestronglyMeasurable
        (Complex.reCLM.integrable_comp hh_int) hgre_bd).integrableOn
    have hs2 : IntegrableOn (fun ω ↦ (g ω).im * (h ω).im) A μ :=
      (hbdd_mul_int (hg_im_sm.mono (ℱ.le s)).aestronglyMeasurable
        (Complex.imCLM.integrable_comp hh_int) hgim_bd).integrableOn
    have hs3 : IntegrableOn (fun ω ↦ (g ω).re * (h ω).im) A μ :=
      (hbdd_mul_int (hg_re_sm.mono (ℱ.le s)).aestronglyMeasurable
        (Complex.imCLM.integrable_comp hh_int) hgre_bd).integrableOn
    have hs4 : IntegrableOn (fun ω ↦ (g ω).im * (h ω).re) A μ :=
      (hbdd_mul_int (hg_im_sm.mono (ℱ.le s)).aestronglyMeasurable
        (Complex.reCLM.integrable_comp hh_int) hgim_bd).integrableOn
    apply Complex.ext
    · change (Complex.reCLM (∫ ω in A, g ω * f ω ∂μ)) = (Complex.reCLM (∫ ω in A, g ω * h ω ∂μ))
      rw [← Complex.reCLM.integral_comp_comm hfg_int.integrableOn,
        ← Complex.reCLM.integral_comp_comm hgh_int.integrableOn]
      have hl : (fun ω ↦ (g ω * f ω).re) = fun ω ↦ (g ω).re * (f ω).re - (g ω).im * (f ω).im := by
        ext ω; exact Complex.mul_re (g ω) (f ω)
      have hr : (fun ω ↦ (g ω * h ω).re) = fun ω ↦ (g ω).re * (h ω).re - (g ω).im * (h ω).im := by
        ext ω; exact Complex.mul_re (g ω) (h ω)
      change ∫ ω in A, (g ω * f ω).re ∂μ = ∫ ω in A, (g ω * h ω).re ∂μ
      rw [hl, hr, integral_sub hr1 hr2, integral_sub hs1 hs2, h1, h2]
    · change (Complex.imCLM (∫ ω in A, g ω * f ω ∂μ)) = (Complex.imCLM (∫ ω in A, g ω * h ω ∂μ))
      rw [← Complex.imCLM.integral_comp_comm hfg_int.integrableOn,
        ← Complex.imCLM.integral_comp_comm hgh_int.integrableOn]
      have hl : (fun ω ↦ (g ω * f ω).im) = fun ω ↦ (g ω).re * (f ω).im + (g ω).im * (f ω).re := by
        ext ω; exact Complex.mul_im (g ω) (f ω)
      have hr : (fun ω ↦ (g ω * h ω).im) = fun ω ↦ (g ω).re * (h ω).im + (g ω).im * (h ω).re := by
        ext ω; exact Complex.mul_im (g ω) (h ω)
      change ∫ ω in A, (g ω * f ω).im ∂μ = ∫ ω in A, (g ω * h ω).im ∂μ
      rw [hl, hr, integral_add hr3 hr4, integral_add hs3 hs4, h3, h4]
  rw [← hlhs_eq, hset_eq]
  simp_rw [hgh_eq]
  rw [setIntegral_const]
  simp [Complex.real_smul]

/-- **Lévy's characterization — exact Gaussian increment law & independence from `ℱ_s`:**
If `∀ θ : ℝ, ∫_A exp(i θ (M_t - M_s)) = μ.real A * exp(-½ θ² (t - s))` for all `A ∈ ℱ s`, then:
1. `(μ.restrict A).map (M_t - M_s) = μ A • gaussianReal 0 (t - s)` for every `A ∈ ℱ s`.
2. `M_t - M_s` has exact law **`gaussianReal 0 (t - s)`**.
3. `M_t - M_s` is **independent of `ℱ s`**.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.16 (Lévy characterization — Gaussian law and independent increments)"
  (relation := adapted)]
theorem levy_increment_law_and_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} (hst : s ≤ t)
    (hMs_meas : Measurable (M s)) (hMt_meas : Measurable (M t))
    (hcexp : ∀ (θ : ℝ) {A : Set Ω}, MeasurableSet[ℱ s] A →
      ∫ ω in A, Complex.exp (Complex.I * (θ * (M t ω - M s ω) : ℝ)) ∂μ =
        (μ.real A : ℂ) * Complex.exp (-((1 / 2 : ℝ) * θ ^ 2 * ((t : ℝ) - (s : ℝ)) : ℝ))) :
    (∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      (μ.restrict A).map (fun ω ↦ M t ω - M s ω) = μ A • gaussianReal 0 (t - s)) ∧
    μ.map (fun ω ↦ M t ω - M s ω) = gaussianReal 0 (t - s) ∧
    Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (ℱ s) μ := by
  have hm : Measurable (fun ω ↦ M t ω - M s ω) := hMt_meas.sub hMs_meas
  have hjoint : ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      (μ.restrict A).map (fun ω ↦ M t ω - M s ω) = μ A • gaussianReal 0 (t - s) := fun {A} hA ↦ by
    have : IsFiniteMeasure (μ A • gaussianReal 0 (t - s)) :=
      ⟨by simp [Measure.smul_apply, measure_univ, measure_lt_top]⟩
    apply Measure.ext_of_charFun
    ext θ
    rw [charFun_apply_real, charFun_apply_real, integral_smul_measure]
    have hmap : ∫ x : ℝ, Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I) ∂
          ((μ.restrict A).map (fun ω ↦ M t ω - M s ω)) =
        ∫ ω in A, Complex.exp (Complex.I * (θ * (M t ω - M s ω) : ℝ)) ∂μ := by
      have hc : AEStronglyMeasurable
          (fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I))
          ((μ.restrict A).map (fun ω ↦ M t ω - M s ω)) :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
      rw [integral_map hm.aemeasurable hc]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Complex.exp (by push_cast; ring))
    have hcg : ∫ x : ℝ, Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 (t - s) =
        Complex.exp (-((1 / 2 : ℝ) * θ ^ 2 * ((t : ℝ) - (s : ℝ)) : ℝ)) := by
      rw [← charFun_apply_real, charFun_gaussianReal, NNReal.coe_sub hst]
      exact congrArg Complex.exp (by push_cast; ring)
    rw [hmap, hcexp θ hA, hcg]
    simp [Complex.real_smul, Measure.real]
  have hlaw : μ.map (fun ω ↦ M t ω - M s ω) = gaussianReal 0 (t - s) := by
    have h := hjoint (A := Set.univ) MeasurableSet.univ
    simpa [Measure.restrict_univ, measure_univ] using h
  have hindep : Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (ℱ s) μ := by
    rw [Indep_iff]
    rintro E A ⟨B, hB, rfl⟩ hA
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν B) (hjoint hA)
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.smul_apply,
      smul_eq_mul, ← hlaw, Measure.map_apply hm hB] at h1
    exact h1.trans (mul_comm _ _)
  exact ⟨hjoint, hlaw, hindep⟩

/-- **Multidimensional Lévy characterization of Brownian motion:**
Directly wraps `isIndepFilteredBrownian_of_cexp` for any continuous adapted
`M : Fin m → ℝ≥0 → Ω → ℝ`
with `M_j(0) = 0` a.s. whose complex exponential `exp(∑ c_j M_j(t) - ½ (∑ c_j²) t)` satisfies the
martingale increment identity.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.16 (Multidimensional Lévy characterization of Brownian motion)"
  (relation := adapted)]
theorem levy_multidim_characterization {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {M : Fin m → ℝ≥0 → Ω → ℝ}
    (hcont : ∀ (j : Fin m) (ω : Ω), Continuous (fun t : ℝ≥0 ↦ M j t ω))
    (hadapt : ∀ (j : Fin m) (t : ℝ≥0), StronglyMeasurable[ℱ t] (M j t))
    (hzero : ∀ j : Fin m, ∀ᵐ ω ∂μ, M j 0 ω = 0)
    (hcexp : ∀ {u v : ℝ≥0}, u ≤ v →
      ∀ {A : Set Ω}, MeasurableSet[ℱ u] A → ∀ (c : Fin m → ℂ),
        ∫ ω in A, Complex.exp (∑ j : Fin m, c j * ((M j v ω - M j u ω : ℝ) : ℂ)) ∂μ =
          ((μ.real A : ℝ) : ℂ) *
            Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)) :
    IsIndepCexpFilteredBrownian M ℱ μ :=
  isIndepFilteredBrownian_of_cexp hcont hadapt hzero hcexp

/-- **Lévy characterization via the characteristic-function ODE:**
If for every `A ∈ ℱ s` and `θ : ℝ`, `g(u) := ∫_A exp(i θ (M_{s+u} - M_s))` is continuous on
`[0, ∞)` and satisfies the martingale-problem ODE `g(u) = μ.real A - ½ θ² ∫₀ᵘ g(r) dr`
(as yielded by Itô's formula when `M_t` and `M_t² - t` are martingales), then `M_t - M_s` is
**independent of `ℱ s`** and distributed as **`gaussianReal 0 (t - s)`**.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.16 (Lévy characterization from M_t and M_t² - t martingales via charFun ODE)"
  (relation := adapted)]
theorem levy_from_charFun_ode {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} (hst : s ≤ t)
    (hMs_meas : Measurable (M s)) (hMt_meas : Measurable (M t))
    (hode : ∀ (θ : ℝ) {A : Set Ω}, MeasurableSet[ℱ s] A →
      let g : ℝ → ℂ := fun u ↦
        ∫ ω in A, Complex.exp (Complex.I * (θ * (M (s + Real.toNNReal u) ω - M s ω) : ℝ)) ∂μ
      ContinuousOn g (Set.Ici 0) ∧
        ∀ u : ℝ, 0 ≤ u →
          g u = (μ.real A : ℂ) +
            (-((1 / 2 : ℝ) * θ ^ 2 : ℝ) : ℂ) * ∫ r in (0 : ℝ)..u, g r) :
    (∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      (μ.restrict A).map (fun ω ↦ M t ω - M s ω) = μ A • gaussianReal 0 (t - s)) ∧
    μ.map (fun ω ↦ M t ω - M s ω) = gaussianReal 0 (t - s) ∧
    Indep (MeasurableSpace.comap (fun ω ↦ M t ω - M s ω) inferInstance) (ℱ s) μ := by
  refine levy_increment_law_and_indep hst hMs_meas hMt_meas fun θ {A} hA ↦ ?_
  obtain ⟨hcont, heq⟩ := hode θ hA
  by_cases hμA : μ.real A = 0
  · have hμ0 : μ A = 0 := by
      have : (μ A).toReal = 0 := hμA
      exact (ENNReal.toReal_eq_zero_iff (μ A)).mp this |>.resolve_right (measure_ne_top μ A)
    simp [hμA, Measure.restrict_eq_zero.mpr hμ0]
  · have hμ_pos : 0 < μ.real A := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμA)
    let g_norm : ℝ → ℂ := fun u ↦
      ((μ.real A : ℂ)⁻¹) *
        ∫ ω in A, Complex.exp (Complex.I * (θ * (M (s + Real.toNNReal u) ω - M s ω) : ℝ)) ∂μ
    have hgn_cont : ContinuousOn g_norm (Set.Ici 0) := continuousOn_const.mul hcont
    have hgn_eq : ∀ u : ℝ, 0 ≤ u →
        g_norm u = Complex.exp (Complex.I * (θ * (0 : ℝ) : ℝ)) +
          (Complex.I * (θ * (0 : ℝ) : ℝ) - ((1 / 2 : ℝ) * θ ^ 2 * (1 : ℝ) ^ 2 : ℝ)) *
            ∫ r in (0 : ℝ)..u, g_norm r := fun u hu ↦ by
      dsimp only [g_norm]
      have hequ := heq u hu
      dsimp only at hequ
      rw [hequ, intervalIntegral.integral_const_mul]
      have hne : (μ.real A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, zero_sub, one_pow, mul_one]
      field_simp [hne]
    have hsol := martingale_problem_const_coeff_charFun hgn_cont hgn_eq
      ((t : ℝ) - (s : ℝ)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
    have ht_eq : s + Real.toNNReal ((t : ℝ) - (s : ℝ)) = t := by
      ext; simp [Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    dsimp only [g_norm] at hsol
    rw [ht_eq] at hsol
    have hne : (μ.real A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
    have hmul := congrArg (fun z : ℂ ↦ (μ.real A : ℂ) * z) hsol
    simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul, zero_mul, add_zero, mul_zero,
      Complex.ofReal_zero, zero_sub, one_pow, mul_one] at hmul
    exact hmul

/-! ### 2. Itô–Stratonovich conversion calculus -/

/-- Left-endpoint (Itô) discrete Riemann sum along a partition `P : Fin (n + 1) → ℝ≥0`. -/
def itoLeftSum {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (P : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k : Fin n, X (P k.castSucc) ω * (Y (P k.succ) ω - Y (P k.castSucc) ω)

/-- Midpoint/trapezoidal (Stratonovich) discrete Riemann sum along a partition `P`. -/
def stratMidSum {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (P : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k : Fin n,
    (1 / 2 : ℝ) * (X (P k.castSucc) ω + X (P k.succ) ω) *
      (Y (P k.succ) ω - Y (P k.castSucc) ω)

/-- Discrete quadratic covariation sum along a partition `P`. -/
def quadCovarSum {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (P : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k : Fin n,
    (X (P k.succ) ω - X (P k.castSucc) ω) * (Y (P k.succ) ω - Y (P k.castSucc) ω)

/-- **Exact pointwise Itô–Stratonovich discrete conversion identity:**
`stratMidSum X Y P ω = itoLeftSum X Y P ω + (1/2) * quadCovarSum X Y P ω`. -/
theorem stratMidSum_eq_ito_add_half_covar {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (P : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    stratMidSum X Y P ω = itoLeftSum X Y P ω + (1 / 2 : ℝ) * quadCovarSum X Y P ω := by
  unfold stratMidSum itoLeftSum quadCovarSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact pointwise Stratonovich self-integral telescoping identity:**
`∑ ½ (X_{t_k} + X_{t_{k+1}}) (X_{t_{k+1}} - X_{t_k}) = (X_{t_n}² - X_{t_0}²) / 2`
for **every** partition `P` and **every** sample path `ω` (zero `½ [X, X]` Itô correction!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.3.C (Stratonovich trapezoidal fundamental theorem for x² / 2)"
  (relation := adapted)]
theorem stratMidSum_self_eq_half_diff_sq {Ω : Type*} {n : ℕ} (X : ℝ≥0 → Ω → ℝ)
    (P : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    stratMidSum X X P ω = ((X (P (Fin.last n)) ω) ^ 2 - (X (P 0) ω) ^ 2) / 2 := by
  unfold stratMidSum
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i ↦ P i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at h ⊢
    have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hlast]
    have hlast_c : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
    change (∑ i : Fin m, (1 / 2 : ℝ) * (X (P i.castSucc.castSucc) ω + X (P i.castSucc.succ) ω) *
        (X (P i.castSucc.succ) ω - X (P i.castSucc.castSucc) ω)) +
      (1 / 2 : ℝ) * (X (P (Fin.last m).castSucc) ω + X (P (Fin.last m).succ) ω) *
        (X (P (Fin.last m).succ) ω - X (P (Fin.last m).castSucc) ω) = _
    have h' : (∑ i : Fin m, (1 / 2 : ℝ) * (X (P i.castSucc.castSucc) ω + X (P i.castSucc.succ) ω) *
        (X (P i.castSucc.succ) ω - X (P i.castSucc.castSucc) ω)) =
        ((X (P (Fin.last m).castSucc) ω) ^ 2 - (X (P 0) ω) ^ 2) / 2 := by
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using h
    rw [h']; ring

/-- **`L²` convergence of Stratonovich midpoint sums to `I_XY + ½ Q_XY`:**
If `itoLeftSum → I_XY` and `quadCovarSum → Q_XY` in `L²(μ)`, then `stratMidSum → I_XY + ½ Q_XY`
in `L²(μ)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.3.C (L² convergence of Itô–Stratonovich midpoint sums)" (relation := adapted)]
theorem stratMidSum_tendsto_l2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {m : ℕ → ℕ} {P : ∀ j, Fin (m j + 1) → ℝ≥0}
    {I_XY Q_XY : Ω → ℝ}
    (hI_err_int : ∀ j, Integrable (fun ω ↦ (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2) μ)
    (hQ_err_int : ∀ j, Integrable (fun ω ↦ (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2) μ)
    (hI_lim : Tendsto (fun j ↦ ∫ ω, (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2 ∂μ) atTop (𝓝 0))
    (hQ_lim : Tendsto (fun j ↦ ∫ ω, (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ ω,
      (stratMidSum X Y (P j) ω - (I_XY ω + (1 / 2 : ℝ) * Q_XY ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hbound : ∀ j,
      0 ≤ ∫ ω, (stratMidSum X Y (P j) ω - (I_XY ω + (1 / 2 : ℝ) * Q_XY ω)) ^ 2 ∂μ ∧
      ∫ ω, (stratMidSum X Y (P j) ω - (I_XY ω + (1 / 2 : ℝ) * Q_XY ω)) ^ 2 ∂μ ≤
        2 * (∫ ω, (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2 ∂μ) +
        (1 / 2 : ℝ) * ∫ ω, (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2 ∂μ := fun j ↦ by
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    have hpt : ∀ ω, (stratMidSum X Y (P j) ω - (I_XY ω + (1 / 2 : ℝ) * Q_XY ω)) ^ 2 ≤
        2 * (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2 +
        (1 / 2 : ℝ) * (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2 := fun ω ↦ by
      rw [stratMidSum_eq_ito_add_half_covar]
      nlinarith [sq_nonneg ((itoLeftSum X Y (P j) ω - I_XY ω) -
        (1 / 2 : ℝ) * (quadCovarSum X Y (P j) ω - Q_XY ω))]
    have hrhs_int := ((hI_err_int j).const_mul 2).add ((hQ_err_int j).const_mul (1 / 2))
    by_cases hlhs_int : Integrable
        (fun ω ↦ (stratMidSum X Y (P j) ω - (I_XY ω + (1 / 2 : ℝ) * Q_XY ω)) ^ 2) μ
    · calc ∫ ω, (stratMidSum X Y (P j) ω - (I_XY ω + (1 / 2 : ℝ) * Q_XY ω)) ^ 2 ∂μ
          ≤ ∫ ω, (2 * (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2 +
              (1 / 2 : ℝ) * (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2) ∂μ :=
            integral_mono hlhs_int hrhs_int hpt
        _ = 2 * (∫ ω, (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2 ∂μ) +
              (1 / 2 : ℝ) * ∫ ω, (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2 ∂μ := by
            rw [integral_add ((hI_err_int j).const_mul 2) ((hQ_err_int j).const_mul (1 / 2)),
              integral_const_mul, integral_const_mul]
    · rw [integral_undef hlhs_int]
      exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hrhs_lim : Tendsto (fun j ↦
      2 * (∫ ω, (itoLeftSum X Y (P j) ω - I_XY ω) ^ 2 ∂μ) +
      (1 / 2 : ℝ) * ∫ ω, (quadCovarSum X Y (P j) ω - Q_XY ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := (hI_lim.const_mul 2).add (hQ_lim.const_mul (1 / 2))
    simpa [one_div] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun j ↦ (hbound j).1) (fun j ↦ (hbound j).2)

/-- **Exact quadratic-variation `L²` convergence for independent centered Gaussian increments:**
For `n ≥ 1` and `n` mutually independent `Δ_k` with `E[Δ_k²] = T / n`, `E[Δ_k⁴] = 3 (T / n)²`,
we have the exact formula `E[(∑ Δ_k² - T)²] = 2 T² / n → 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.5.8 (L² convergence of Brownian quadratic variation)" (relation := adapted)]
theorem quadVar_gaussian_l2_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {T : ℝ}
    {Δ : Fin n → Ω → ℝ}
    (hL4 : ∀ k, Integrable (fun ω ↦ (Δ k ω) ^ 4) μ)
    (hL2 : ∀ k, Integrable (fun ω ↦ (Δ k ω) ^ 2) μ)
    (hmean2 : ∀ k, ∫ ω, (Δ k ω) ^ 2 ∂μ = T / n)
    (hmean4 : ∀ k, ∫ ω, (Δ k ω) ^ 4 ∂μ = 3 * (T / n) ^ 2)
    (horth : ∀ j k : Fin n, j ≠ k →
      Integrable (fun ω ↦ ((Δ j ω) ^ 2 - T / n) * ((Δ k ω) ^ 2 - T / n)) μ ∧
      ∫ ω, ((Δ j ω) ^ 2 - T / n) * ((Δ k ω) ^ 2 - T / n) ∂μ = 0) :
    ∫ ω, ((∑ k : Fin n, (Δ k ω) ^ 2) - T) ^ 2 ∂μ = 2 * T ^ 2 / n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_T : ∑ _k : Fin n, (T / (n : ℝ)) = T := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp [hn_ne]
  have hrew : ∀ ω, ((∑ k : Fin n, (Δ k ω) ^ 2) - T) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, ((Δ j ω) ^ 2 - T / n) * ((Δ k ω) ^ 2 - T / n) := fun ω ↦ by
    have hsub : (∑ k : Fin n, (Δ k ω) ^ 2) - T = ∑ k : Fin n, ((Δ k ω) ^ 2 - T / n) := by
      rw [Finset.sum_sub_distrib, hsum_T]
    rw [hsub, sq, Finset.sum_mul_sum]
  have hdiag_int : ∀ k : Fin n, Integrable (fun ω ↦ ((Δ k ω) ^ 2 - T / n) ^ 2) μ := fun k ↦ by
    have hpt : (fun ω ↦ ((Δ k ω) ^ 2 - T / n) ^ 2) =
        fun ω ↦ (Δ k ω) ^ 4 - 2 * (T / n) * (Δ k ω) ^ 2 + (T / n) ^ 2 := by
      ext ω; ring
    rw [hpt]
    exact ((hL4 k).sub ((hL2 k).const_mul _)).add (integrable_const _)
  have hdiag_val : ∀ k : Fin n, ∫ ω, ((Δ k ω) ^ 2 - T / n) ^ 2 ∂μ = 2 * (T / n) ^ 2 := fun k ↦ by
    have hpt : (fun ω ↦ ((Δ k ω) ^ 2 - T / n) ^ 2) =
        fun ω ↦ (Δ k ω) ^ 4 - 2 * (T / n) * (Δ k ω) ^ 2 + (T / n) ^ 2 := by
      ext ω; ring
    rw [hpt, integral_add (f := fun ω ↦ (Δ k ω) ^ 4 - 2 * (T / n) * (Δ k ω) ^ 2)
        ((hL4 k).sub ((hL2 k).const_mul _)) (integrable_const _),
      integral_sub (hL4 k) ((hL2 k).const_mul _), integral_const_mul,
      hmean4 k, hmean2 k, integral_const]
    simp; ring
  have hcell_int : ∀ j k : Fin n,
      Integrable (fun ω ↦ ((Δ j ω) ^ 2 - T / n) * ((Δ k ω) ^ 2 - T / n)) μ := fun j k ↦ by
    by_cases h : j = k
    · subst h; simpa [sq] using hdiag_int j
    · exact (horth j k h).1
  simp_rw [hrew]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hcell_int j k]
  have hinner : ∀ j : Fin n,
      ∫ ω, ∑ k : Fin n, ((Δ j ω) ^ 2 - T / n) * ((Δ k ω) ^ 2 - T / n) ∂μ = 2 * (T / n) ^ 2 :=
    fun j ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hcell_int j k]
      rw [Finset.sum_eq_single j]
      · simpa [sq] using hdiag_val j
      · intro k _ hk; exact (horth j k hk.symm).2
      · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hn_ne]

/-- **Itô–Stratonovich integral conversion definition** for a Wiener Itô process
`dX = β dt + γ dW`: `∫₀ᵀ f'(X_s) ∘ dX_s = ∫₀ᵀ f'(X_s) γ_s dW_s + ½ ∫₀ᵀ f''(X_s) γ_s² ds`. -/
def stratIntegral (T : ℝ≥0) (x₀ : ℝ)
    (β γ Γ : PredictableL2 wienerMeasure wienerFiltration T) (f'' : ℝ → ℝ)
    (ω : C(ℝ≥0, ℝ)) : ℝ :=
  wienerItoIntegral T Γ ω +
    (1 / 2 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) T,
      f'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2 ∂brownianTimeMeasure

/-- **Exact Stratonovich chain rule for Wiener Itô processes** (zero `½ f''` correction term!):
For every `f ∈ C²_b(ℝ)` and every `X = wienerItoProcess T x₀ β γ`,
`f(X_T) - f(x₀) = ∫₀ᵀ f'(X_s) ∘ dW_s^γ + ∫₀ᵀ f'(X_s) β_s ds` a.s. under `wienerMeasure`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.3.C (Stratonovich chain rule via Itô–Stratonovich conversion)"
  (relation := adapted)]
theorem wiener_stratonovich_chain_rule (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : IsC2Bounded f f' f'')
    (hβ_int : ∀ᵐ ω ∂wienerMeasure,
      IntegrableOn (fun s ↦ f' (wienerItoProcess T x₀ β γ s ω) * β (s, ω))
        (Set.Ioc 0 T) brownianTimeMeasure)
    (hγ_int : ∀ᵐ ω ∂wienerMeasure,
      IntegrableOn (fun s ↦ f'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2)
        (Set.Ioc 0 T) brownianTimeMeasure) :
    ∃ Γ : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) T
        wienerFiltration] fun z ↦ f' (wienerItoProcess T x₀ β γ z.1 z.2) * γ z) ∧
      (∀ᵐ ω ∂wienerMeasure,
        f (wienerItoProcess T x₀ β γ T ω) - f x₀ =
          stratIntegral T x₀ β γ Γ f'' ω +
            ∫ s in Set.Ioc (0 : ℝ≥0) T,
              f' (wienerItoProcess T x₀ β γ s ω) * β (s, ω) ∂brownianTimeMeasure) := by
  obtain ⟨C₁, hC₁⟩ := hf.bound_phi'
  obtain ⟨C₂, hC₂⟩ := hf.bound_phi''
  obtain ⟨Γ, hΓ_ae, hito⟩ := wiener_ito_formula T x₀ β γ
    hf.hasDerivAt_phi hf.hasDerivAt_phi' hf.continuous_phi'' hC₁ hC₂
  refine ⟨Γ, hΓ_ae, ?_⟩
  filter_upwards [hito, hβ_int, hγ_int] with ω hω h1 h2
  rw [hω]; unfold stratIntegral
  rw [integral_add h1 (h2.const_mul (1 / 2)), integral_const_mul]
  ring

end OptimizationDynamics.OptimalControl.Stochastic.LevyAndStratonovich
