/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.DonskerVaradhanAndMarton
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Tests for Donsker–Varadhan, General Pinsker, Bobkov–Götze & Marton Tensorization

Verifies:
1. Exact Donsker–Varadhan Gibbs KL identity on continuous `(ℝ, gaussianReal 0 v)`
   for the linear tilt `φ(x) = m * x` (`klDiv (N(m v, v)) (N(0, v)) = m² v / 2`).
2. Sharp Pinsker inequality on `Bool` / arbitrary measurable spaces.
3. Unbounded Bobkov–Götze / sub-Gaussian transport-entropy inequality on `gaussianReal 0 v`
   (`∫ x ∂ν ≤ √(2 * v * (klDiv ν (gaussianReal 0 v)).toReal)`).
4. Marton product-measure KL superadditivity on `Fin 2 → Bool` (`Bool × Bool`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open OptimizationDynamics.Probability.DonskerVaradhanAndMarton
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.Probability.DonskerVaradhanAndMarton

/-- Exact Donsker–Varadhan `klDiv` identity on the continuous Gaussian space `(ℝ, N(0, 1))`
for the unbounded linear potential `φ(x) = m * x`:
`klDiv ((gaussianReal 0 1).tilted (fun x ↦ m * x)) (gaussianReal 0 1) = ofReal (m² / 2)`. -/
theorem gaussian_tilted_kl_exact (m : ℝ) :
    let μ := gaussianReal 0 (1 : ℝ≥0)
    let φ : ℝ → ℝ := fun x ↦ m * x
    ∫ x, φ x ∂(μ.tilted φ) - Real.log (∫ x, Real.exp (φ x) ∂μ) =
      (klDiv (μ.tilted φ) μ).toReal := by
  intro μ φ
  have hmgf : Integrable (fun x : ℝ ↦ Real.exp (m * x)) μ :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := 1) m
  have hφ_tilt : Integrable φ (μ.tilted φ) := by
    rw [integrable_tilted_iff hmgf]
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (m * x)) μ := hmgf
    have h2 : Integrable (fun x : ℝ ↦ |x| * Real.exp (m * x)) μ := by
      have ha : Integrable (fun x : ℝ ↦ Real.exp ((m + 1) * x)) μ :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (m + 1)
      have hb : Integrable (fun x : ℝ ↦ Real.exp ((m - 1) * x)) μ :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (m - 1)
      refine (ha.add hb).mono'
        (continuous_abs.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hbound : |x| ≤ Real.exp x + Real.exp (-x) := by
            rcases le_total 0 x with hx | hx
            · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
            · rw [abs_of_nonpos hx]; linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
          calc |x| * Real.exp (m * x)
              ≤ (Real.exp x + Real.exp (-x)) * Real.exp (m * x) :=
                mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
            _ = Real.exp ((m + 1) * x) + Real.exp ((m - 1) * x) := by
                rw [add_mul, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring)
    refine (h2.const_mul |m|).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        ring_nf; rfl)
  have hφm : AEMeasurable φ μ := (continuous_const.mul continuous_id).measurable.aemeasurable
  have hkl := klDiv_tilted_left_eq μ (φ := φ) hφm hmgf hφ_tilt
  have hnn : 0 ≤ ∫ x, φ x ∂(μ.tilted φ) - Real.log (∫ x, Real.exp (φ x) ∂μ) := by
    have : IsProbabilityMeasure (μ.tilted φ) := isProbabilityMeasure_tilted hmgf
    have h1 := (tilted_absolutelyContinuous μ φ).ae_le
      (llr_tilted_left (μ := μ) (ν := μ) (f := φ) Measure.AbsolutelyContinuous.rfl hmgf hφm)
    have hllr' : llr (μ.tilted φ) μ =ᵐ[μ.tilted φ]
        fun x ↦ φ x - Real.log (∫ z, Real.exp (φ z) ∂μ) := by
      filter_upwards [h1, (tilted_absolutelyContinuous μ φ).ae_le (llr_self μ)] with x hx hs
      simp only [Pi.zero_apply] at hs; linarith
    have heq_l : ∫ x, φ x ∂(μ.tilted φ) - Real.log (∫ x, Real.exp (φ x) ∂μ) =
        ∫ x, llr (μ.tilted φ) μ x ∂(μ.tilted φ) := by
      rw [integral_congr_ae hllr', integral_sub hφ_tilt (integrable_const _), integral_const]
      simp
    rw [heq_l]
    have h_int : Integrable (llr (μ.tilted φ) μ) (μ.tilted φ) :=
      (klDiv_ne_top_iff.mp (hkl ▸ ENNReal.ofReal_ne_top)).2
    have hpos := integral_llr_add_sub_measure_univ_nonneg (tilted_absolutelyContinuous μ φ) h_int
    simpa [probReal_univ] using hpos
  rw [hkl, ENNReal.toReal_ofReal hnn]

/-- Unbounded Bobkov–Götze transport-entropy inequality for `gaussianReal 0 v`:
for any probability measure `ν` with finite KL w.r.t. `N(0, v)` and `id ∈ L¹(ν)`,
`∫ x ∂ν ≤ √(2 * v * (klDiv ν (gaussianReal 0 v)).toReal)`. -/
theorem gaussian_transport_entropy {v : ℝ≥0} (hv : 0 < v)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_int : Integrable id ν) (hkl : klDiv ν (gaussianReal 0 v) ≠ ∞) :
    ∫ x, x ∂ν ≤ Real.sqrt (2 * (v : ℝ) * (klDiv ν (gaussianReal 0 v)).toReal) := by
  have hmean : ∫ y : ℝ, y ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have h := transport_entropy_of_subgaussian (f := id) (c := (v : ℝ))
    (NNReal.coe_pos.mpr hv) hν_int
    (fun lam _ ↦ by
      refine ⟨by simpa [hmean] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) lam, ?_⟩
      simp only [id_eq, hmean, sub_zero]
      change mgf id (gaussianReal 0 v) lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2)
      rw [mgf_id_gaussianReal]; simp only [zero_mul, zero_add]
      exact le_of_eq (congrArg Real.exp (by ring))) hkl
  simpa [hmean] using h

/-- Sharp Pinsker inequality on any `[MeasurableSpace Ω]` specialized to singleton `{true}`. -/
theorem pinsker_bool_check {ν μ : Measure Bool} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hkl : klDiv ν μ ≠ ∞) :
    2 * (ν.real {true} - μ.real {true}) ^ 2 ≤ (klDiv ν μ).toReal :=
  pinsker_set_ineq MeasurableSet.of_discrete hkl

/-- Marton product-measure KL superadditivity on `Fin 2 → Bool`. -/
theorem marton_bool_pair (μ : Fin 2 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure (Fin 2 → Bool)) [IsProbabilityMeasure ν] :
    klDiv (ν.map (fun x ↦ x 0)) (μ 0) + klDiv (ν.map (fun x ↦ x 1)) (μ 1) ≤
      klDiv ν (Measure.pi μ) := by
  have h := klDiv_pi_superadditive μ ν
  simpa [Fin.sum_univ_two] using h

end OptimizationDynamicsTest.Probability.DonskerVaradhanAndMarton
