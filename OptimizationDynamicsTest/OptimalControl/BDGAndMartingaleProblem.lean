/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.BDGAndMartingaleProblem

/-! # Tests for BDG Inequalities and Stroock–Varadhan Martingale Problem

Instantiates:
1. `martingale_problem_const_coeff_charFun` on the exact Gaussian characteristic function
   `exp(i ξ (x₀ + b t) - ½ ξ² σ² t)`.
2. `bdg_continuous_p2` on any `PredictableL2 wienerMeasure wienerFiltration T`.
3. `wiener_ito_solves_martingale_problem` on `cos` `C²_b` test function.
4. `IsC2Bounded` for `cos(ξ ·)` and `sin(ξ ·)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic.BDGAndMartingaleProblem
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.BDGAndMartingaleProblem

/-- `x ↦ cos(ξ x)` belongs to `IsC2Bounded`. -/
theorem isC2Bounded_cos (ξ : ℝ) :
    IsC2Bounded (fun x ↦ Real.cos (ξ * x))
      (fun x ↦ -ξ * Real.sin (ξ * x))
      (fun x ↦ -ξ ^ 2 * Real.cos (ξ * x)) where
  hasDerivAt_phi x :=
    ((Real.hasDerivAt_cos (ξ * x)).comp x ((hasDerivAt_id x).const_mul ξ)).congr_deriv (by ring)
  hasDerivAt_phi' x :=
    (((Real.hasDerivAt_sin (ξ * x)).comp x
      ((hasDerivAt_id x).const_mul ξ)).const_mul (-ξ)).congr_deriv (by ring)
  continuous_phi'' := by fun_prop
  bound_phi' := ⟨|ξ|, fun x ↦ by
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg ξ) (Real.abs_sin_le_one _)⟩
  bound_phi'' := ⟨ξ ^ 2, fun x ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ξ)]
    exact mul_le_of_le_one_right (sq_nonneg ξ) (Real.abs_cos_le_one _)⟩

/-- `x ↦ sin(ξ x)` belongs to `IsC2Bounded`. -/
theorem isC2Bounded_sin (ξ : ℝ) :
    IsC2Bounded (fun x ↦ Real.sin (ξ * x))
      (fun x ↦ ξ * Real.cos (ξ * x))
      (fun x ↦ -ξ ^ 2 * Real.sin (ξ * x)) where
  hasDerivAt_phi x :=
    ((Real.hasDerivAt_sin (ξ * x)).comp x ((hasDerivAt_id x).const_mul ξ)).congr_deriv (by ring)
  hasDerivAt_phi' x :=
    (((Real.hasDerivAt_cos (ξ * x)).comp x
      ((hasDerivAt_id x).const_mul ξ)).const_mul ξ).congr_deriv (by ring)
  continuous_phi'' := by fun_prop
  bound_phi' := ⟨|ξ|, fun x ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ξ) (Real.abs_cos_le_one _)⟩
  bound_phi'' := ⟨ξ ^ 2, fun x ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ξ)]
    exact mul_le_of_le_one_right (sq_nonneg ξ) (Real.abs_sin_le_one _)⟩

/-- Exact Gaussian characteristic function solves the constant-coefficient Stroock–Varadhan ODE. -/
theorem gaussian_solves_const_coeff_ode (x₀ b σ ξ : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (ξ * (x₀ + b * u) : ℝ) -
      ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 * u : ℝ))
    g t = Complex.exp (Complex.I * (ξ * (x₀ + b * t) : ℝ) -
      ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 * t : ℝ)) := by
  intro g
  let lam : ℂ := Complex.I * (ξ * b : ℝ) - ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 : ℝ)
  have hcont : ContinuousOn g (Set.Ici 0) := (by fun_prop : Continuous g).continuousOn
  refine martingale_problem_const_coeff_charFun hcont (fun u _ ↦ ?_) t ht
  have hlin_eq : ∀ v : ℝ,
      Complex.I * (ξ * (x₀ + b * v) : ℝ) - ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 * v : ℝ) =
        Complex.I * (ξ * x₀ : ℝ) + lam * (v : ℂ) := fun v ↦ by
    dsimp only [lam]; push_cast; ring
  have hg_eq : ∀ v : ℝ, g v = Complex.exp (Complex.I * (ξ * x₀ : ℝ) + lam * (v : ℂ)) :=
    fun v ↦ congrArg Complex.exp (hlin_eq v)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt g (lam * g s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Complex.I * (ξ * x₀ : ℝ) + lam * (v : ℂ)) lam s := by
      have hc := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam
      simpa using hc.const_add (Complex.I * (ξ * x₀ : ℝ))
    have h2 : HasDerivAt (fun v : ℝ ↦ Complex.exp (Complex.I * (ξ * x₀ : ℝ) + lam * (v : ℂ)))
        (lam * g s) s := by
      rw [hg_eq s]; exact h1.cexp.congr_deriv (mul_comm _ _)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall hg_eq)
  by_cases hlam : lam = 0
  · rw [hg_eq u, show Complex.I * (ξ * b : ℝ) - ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 : ℝ) = lam from rfl,
      hlam]; simp
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ lam * g s).intervalIntegrable 0 u)
    have hg0 : g 0 = Complex.exp (Complex.I * (ξ * x₀ : ℝ)) := by rw [hg_eq 0]; simp
    have hmul : ∫ s in (0 : ℝ)..u, g s = (g u - g 0) / lam := by
      have h1 : lam * ∫ s in (0 : ℝ)..u, g s = g u - g 0 := by
        rw [← intervalIntegral.integral_const_mul]; exact hftc
      exact eq_div_of_mul_eq hlam (by rwa [mul_comm] at h1)
    rw [show Complex.I * (ξ * b : ℝ) - ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 : ℝ) = lam from rfl,
      hmul, mul_div_cancel₀ _ hlam, hg0]; ring

/-- Concrete instantiation of `bdg_continuous_p2` on `wienerItoIntegralProcess`. -/
theorem wiener_bdg_p2_check (T : ℝ≥0)
    (Z : PredictableL2 wienerMeasure wienerFiltration T)
    (hL2 : ∀ t : Set.Iic T, MemLp (wienerItoIntegralProcess T Z t.1) 2 wienerMeasure) :
    ∫ ω, (⨆ t : Set.Iic T, |wienerItoIntegralProcess T Z t.1 ω|) ^ 2 ∂wienerMeasure ≤
      4 * ‖Z‖ ^ 2 :=
  bdg_continuous_p2 T Z hL2

/-- Concrete instantiation of `wiener_ito_solves_martingale_problem` for `φ(x) = cos(x)`. -/
theorem wiener_ito_cos_zero_mean (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ ω, (Real.cos (wienerItoProcess T x₀ β γ T ω) - Real.cos x₀ -
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (-Real.sin (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
          (1 / 2 : ℝ) * (-Real.cos (wienerItoProcess T x₀ β γ s ω) *
            γ (s, ω) ^ 2)) ∂brownianTimeMeasure) ∂wienerMeasure = 0 := by
  simpa using wiener_ito_solves_martingale_problem T x₀ β γ
    (fun x ↦ Real.cos x) (fun x ↦ -Real.sin x) (fun x ↦ -Real.cos x)
    (by simpa using isC2Bounded_cos 1)

end OptimizationDynamicsTest.OptimalControl.BDGAndMartingaleProblem
