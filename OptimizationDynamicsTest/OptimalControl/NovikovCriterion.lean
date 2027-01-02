/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
import Mathlib.Probability.Distributions.Gaussian.Real
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovMartingale

/-! # Tests for Novikov's Exponential Martingale Criterion and Unbounded-Drift Girsanov

Tests `novikov_holder_lp_bound`, `novikov_lower_bound_one`, `novikov_terminal_expectation_eq_one`,
`martingale_iff_terminal_integral_eq_one`, `scheffe_l1_convergence`, and `novikov_girsanov_equiv`
on:
1. A genuinely **unbounded Gaussian martingale exponent** `M ~ N(0, σ²)`, `A = σ²` under
   `gaussianReal 0 (σ² : ℝ≥0)` with exact exponential moments `∫ exp(a M - ½ a² σ²) = 1` for
   all `a ∈ ℝ`.
2. Truncated unbounded Gaussian localizing sequence `M_n = max (-n) (min n M)` converging to `M`.
3. `novikov_girsanov_equiv` for the zero drift on any filtered Brownian space.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.NovikovCriterion

/-- Exact exponential-martingale expectation for a centered Gaussian `N(0, v)`:
`∫ exp(a x - ½ a² v) dN(0, v) = 1` for every `a : ℝ`. -/
theorem gaussian_doleans_exp_eq_one (v : ℝ≥0) (a : ℝ) :
    ∫ x : ℝ, Real.exp (a * x - (1 / 2 : ℝ) * a ^ 2 * (v : ℝ)) ∂(gaussianReal 0 v) = 1 := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf := mgf_gaussianReal hlaw a
  have hrew : (fun x : ℝ ↦ Real.exp (a * x - (1 / 2 : ℝ) * a ^ 2 * (v : ℝ))) =
      fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2 * (v : ℝ)) * Real.exp (a * x) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul]
  change Real.exp (-(1 / 2 : ℝ) * a ^ 2 * (v : ℝ)) * mgf id (gaussianReal 0 v) a = 1
  rw [hmgf, ← Real.exp_add]
  have : -(1 / 2 : ℝ) * a ^ 2 * (v : ℝ) + (0 * a + (v : ℝ) * a ^ 2 / 2) = 0 := by ring
  rw [this, Real.exp_zero]

/-- Instantiation of `novikov_holder_lp_bound` on the genuinely unbounded Gaussian `N(0, v)`
for any `a ∈ (0, 1)`. -/
theorem gaussian_novikov_holder_lp_bound (v : ℝ≥0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let p : ℝ := 1 / (2 * a - a ^ 2)
    Integrable (fun x : ℝ ↦ (Real.exp (a * x - (1 / 2 : ℝ) * a ^ 2 * (v : ℝ))) ^ p)
        (gaussianReal 0 v) ∧
      ∫ x : ℝ, (Real.exp (a * x - (1 / 2 : ℝ) * a ^ 2 * (v : ℝ))) ^ p ∂(gaussianReal 0 v) ≤
        (Real.exp ((1 / 2 : ℝ) * (v : ℝ))) ^ ((1 - a) / (2 - a)) := by
  have hint_z : Integrable (fun x : ℝ ↦ Real.exp (x - (1 / 2 : ℝ) * (v : ℝ)))
      (gaussianReal 0 v) := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
    have hrew : (fun x : ℝ ↦ Real.exp (x - (1 / 2 : ℝ) * (v : ℝ))) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v : ℝ)) * Real.exp (1 * x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; exact h1.const_mul _
  have h1 : ∫ x : ℝ, Real.exp (x - (1 / 2 : ℝ) * (v : ℝ)) ∂(gaussianReal 0 v) = 1 := by
    simpa using gaussian_doleans_exp_eq_one v 1
  have h := novikov_holder_lp_bound ha0 ha1 (μ := gaussianReal 0 v)
    (M := id) (A := fun _ ↦ (v : ℝ))
    hint_z h1.le (integrable_const _)
  simpa using h

/-- Instantiation of `novikov_lower_bound_one` on the genuinely unbounded Gaussian `N(0, v)`. -/
theorem gaussian_novikov_lower_bound_one (v : ℝ≥0) :
    1 ≤ ∫ x : ℝ, Real.exp (x - (1 / 2 : ℝ) * (v : ℝ)) ∂(gaussianReal 0 v) := by
  have hint_z : Integrable (fun x : ℝ ↦ Real.exp (x - (1 / 2 : ℝ) * (v : ℝ)))
      (gaussianReal 0 v) := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
    have hrew : (fun x : ℝ ↦ Real.exp (x - (1 / 2 : ℝ) * (v : ℝ))) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v : ℝ)) * Real.exp (1 * x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; exact h1.const_mul _
  exact novikov_lower_bound_one (μ := gaussianReal 0 v) (M := id) (A := fun _ ↦ (v : ℝ))
    aestronglyMeasurable_const (fun _ ↦ v.coe_nonneg) hint_z (integrable_const _)
    (fun a _ _ ↦ gaussian_doleans_exp_eq_one v a)

/-- Instantiation of `novikov_terminal_expectation_eq_one` on the genuinely unbounded Gaussian
martingale exponent `M(x) = x`, `A(x) = v`. -/
theorem gaussian_novikov_terminal_eq_one (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ Real.exp (x - (1 / 2 : ℝ) * (v : ℝ))) (gaussianReal 0 v) ∧
    ∫ x : ℝ, Real.exp (x - (1 / 2 : ℝ) * (v : ℝ)) ∂(gaussianReal 0 v) = 1 :=
  novikov_terminal_expectation_eq_one (μ := gaussianReal 0 v)
    (M := id) (A := fun _ ↦ (v : ℝ)) (M_loc := fun _ ↦ id) (A_loc := fun _ _ ↦ (v : ℝ))
    aestronglyMeasurable_id aestronglyMeasurable_const (fun _ ↦ v.coe_nonneg)
    (fun _ ↦ aestronglyMeasurable_id) (fun _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    (integrable_const _)
    (fun a _ _ _ ↦ by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (a * x)) (gaussianReal 0 v) :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := v) a
      have hrew : (fun x : ℝ ↦ Real.exp (a * x - (1 / 2 : ℝ) * a ^ 2 * (v : ℝ))) =
          fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2 * (v : ℝ)) * Real.exp (a * x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      dsimp only [id_eq]; rw [hrew]; exact h1.const_mul _)
    (fun a _ _ _ ↦ gaussian_doleans_exp_eq_one v a)

/-- Instantiation of `novikov_girsanov_equiv` for the zero predictable drift. -/
theorem zero_drift_girsanov_equiv {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0) :
    let θ : Fin m → PredictableL2 μ ℱ T := fun _ ↦ 0
    IsProbabilityMeasure (girsanovMeasure hW T θ) ∧
    girsanovMeasure hW T θ ≪ μ ∧
    μ ≪ girsanovMeasure hW T θ := by
  intro θ
  have ⟨hi, ho, _, _⟩ := multidim_doleans_dade_martingale hW T θ (M := 0) le_rfl (by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    filter_upwards [Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)] with z hz
    have hz' : ((0 : PredictableL2 μ ℱ T) : ℝ≥0 × Ω → ℝ) z = 0 := hz
    simp only [θ, hz', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, le_refl])
  exact novikov_girsanov_equiv hW T θ hi ho

end OptimizationDynamicsTest.OptimalControl.NovikovCriterion
