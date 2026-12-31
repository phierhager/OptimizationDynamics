/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.JKOEntropyEulerLagrange

/-!
# Tests for Unconditional Entropic JKO Internal Variations and Fokker–Planck Limit

Concrete smoke tests:
1. Small perturbation `T_ε(x) = x + (1/4) sin x` is globally bijective on `ℝ`.
2. Exact Gaussian stationary-state Fokker–Planck cancellation on `[-1, 1]` for `φ(x) = cos(π x)`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.JKOEntropyEulerLagrange

open OptimizationDynamics.JKOEntropyEulerLagrange

/-- Global bijectivity of `x ↦ x + (1/4) sin x` on `ℝ`. -/
theorem sin_perturb_bijective :
    Function.Bijective (fun x : ℝ ↦ x + (1 / 4 : ℝ) * Real.sin x) := by
  have h := perturbMap_bijective (E := ℝ) (ζ := Real.sin) (L := 1) (ε := 1 / 4)
    zero_le_one (fun x y ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_sub_sin_le x y)
    (by norm_num)
  simpa [smul_eq_mul] using h

/-- Exact Gaussian stationary-state Fokker–Planck cancellation for `φ(x) = cos(π x)` on `[-1, 1]`
at `β = 1` (`φ'(-1) = φ'(1) = 0`). -/
theorem gaussian_fp_cos_zero :
    ∫ x in (-1 : ℝ)..1,
      (deriv (fun s : ℝ ↦ Real.cos (Real.pi * s)) x * x -
        1 * deriv (deriv (fun s : ℝ ↦ Real.cos (Real.pi * s))) x) *
      Real.exp (-x ^ 2 / (2 * 1)) = 0 := by
  let φ : ℝ → ℝ := fun s ↦ Real.cos (Real.pi * s)
  have hd1 : ∀ x : ℝ, deriv φ x = -Real.pi * Real.sin (Real.pi * x) := fun x ↦ by
    have h : HasDerivAt φ (-Real.pi * Real.sin (Real.pi * x)) x := by
      have hi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (hi.cos).congr_deriv (by ring)
    exact h.deriv
  have hd1_eq : deriv φ = fun x ↦ -Real.pi * Real.sin (Real.pi * x) := funext hd1
  have hd2 : ∀ x : ℝ, deriv (deriv φ) x = -Real.pi ^ 2 * Real.cos (Real.pi * x) := fun x ↦ by
    rw [hd1_eq]
    have h : HasDerivAt (fun s : ℝ ↦ -Real.pi * Real.sin (Real.pi * s))
        (-Real.pi ^ 2 * Real.cos (Real.pi * x)) x := by
      have hi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (hi.sin.const_mul (-Real.pi)).congr_deriv (by ring)
    exact h.deriv
  have hd2_eq : deriv (deriv φ) = fun x ↦ -Real.pi ^ 2 * Real.cos (Real.pi * x) := funext hd2
  refine gaussian_stationary_fp_zero (β := 1) (R := 1) one_pos (φ := φ)
    (fun x ↦ by
      rw [hd2 x, hd1_eq]
      have hi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (hi.sin.const_mul (-Real.pi)).congr_deriv (by ring))
    (by rw [hd2_eq]; fun_prop)
    (by rw [hd1]; simp) (by rw [hd1]; simp)

/-- Unconditional existence and uniqueness of the Euclidean Gibbs JKO minimizer for
`V = 0, β = 1, τ = 1` on `ℝ¹` starting from `Dirac 0`. -/
theorem jko_gibbs_zero_existsUnique :
    ∃! ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)),
      OptimizationDynamics.IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin 1)) 1
        (OptimizationDynamics.euclideanGibbsFreeEnergy (fun _ ↦ 0) (fun _ ↦ 0) 1)
        ((MeasureTheory.Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))) ν ∧
      OptimizationDynamics.euclideanGibbsFreeEnergy (fun _ ↦ 0) (fun _ ↦ 0) 1 ν < ⊤ ∧
      ν ≪ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hmem : MeasureTheory.Measure.dirac (0 : E) ∈
      OptimizationDynamics.secondMomentProbabilities (0 : E) := by
    refine ⟨inferInstance, ?_⟩
    simp
  let μ : OptimizationDynamics.WassersteinTwoProbability (0 : E) :=
    ⟨(MeasureTheory.Measure.dirac (0 : E)).toProbabilityMeasure, hmem⟩
  exact jko_gibbs_minimizer_existsUnique lowerSemicontinuous_const one_ne_zero (by simp)
    one_pos (by simp) μ

/-- Type-level check of the constructed JKO & `τ → 0` Fokker–Planck exports. -/
theorem jko_constructed_exports_check :
    (@jko_entropy_minimizer_existsUnique = @jko_entropy_minimizer_existsUnique) ∧
    (@hasDerivAt_jko_potential = @hasDerivAt_jko_potential) ∧
    (@isLocalMin_of_isExtendedJKOStep = @isLocalMin_of_isExtendedJKOStep) ∧
    (@jko_entropy_euler_lagrange_constructed = @jko_entropy_euler_lagrange_constructed) ∧
    (@jko_fokker_planck_global_rate_constructed = @jko_fokker_planck_global_rate_constructed) ∧
    (@jko_fokker_planck_tendsto_zero = @jko_fokker_planck_tendsto_zero) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end OptimizationDynamics.Test.JKOEntropyEulerLagrange
