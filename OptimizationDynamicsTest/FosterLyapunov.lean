/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.FosterLyapunov
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-! # Noncompact original kernels and the strict drift threshold -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace OptimizationDynamicsTest.FosterLyapunov

private lemma norm_sublevels (R : ℝ≥0) : IsCompact {x : ℝ | ‖x‖₊ ≤ R} := by
  convert isCompact_closedBall (0 : ℝ) (R : ℝ) using 1
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact NNReal.coe_le_coe

private def affineKernel : Kernel ℝ ℝ := Kernel.deterministic (fun x ↦ x / 2 + 1) (by fun_prop)

private instance : IsMarkovKernel affineKernel := by unfold affineKernel; infer_instance

private lemma affine_feller : Continuous (fun x ↦ (affineKernel x).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  simpa only [affineKernel, Kernel.deterministic_apply, Measure.coe_toProbabilityMeasure,
    integral_dirac, Function.comp_def] using
    g.continuous.comp (show Continuous (fun x : ℝ ↦ x / 2 + 1) by fun_prop)

private lemma affine_drift (x : ℝ) :
    ∫⁻ y, (‖y‖₊ : ℝ≥0∞) ∂affineKernel x ≤ (1 / 2 : ℝ≥0) * (‖x‖₊ : ℝ≥0∞) + 1 := by
  simp only [affineKernel, Kernel.deterministic_apply, lintegral_dirac]
  have h : ‖x / 2 + 1‖ ≤ (1 / 2 : ℝ) * ‖x‖ + 1 := by
    calc
      _ ≤ ‖x / 2‖ + ‖(1 : ℝ)‖ := norm_add_le _ _
      _ = _ := by simp [norm_div]; ring
  exact_mod_cast h

private lemma affine_invariant_eq_dirac (μ : ProbabilityMeasure ℝ)
    (hinv : affineKernel.Invariant (μ : Measure ℝ))
    (hm : ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂(μ : Measure ℝ) ≤ 2) :
    (μ : Measure ℝ) = Measure.dirac 2 := by
  have hi : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
    ⟨measurable_id.aestronglyMeasurable,
      (lt_of_le_of_lt hm (by norm_num : (2 : ℝ≥0∞) < ∞))⟩
  have hg := (hi.sub (integrable_const (2 : ℝ))).norm
  have hp : Kernel.probabilityPush affineKernel μ = μ := Subtype.ext hinv
  have heq := Kernel.integral_probabilityPush affineKernel μ (fun x ↦ ‖x - 2‖)
    (by rwa [hp])
  rw [hp] at heq
  simp only [affineKernel, Kernel.deterministic_apply, integral_dirac] at heq
  have hf (x : ℝ) : ‖x / 2 + 1 - 2‖ = (1 / 2 : ℝ) * ‖x - 2‖ := by
    have he : x / 2 + 1 - 2 = (x - 2) / 2 := by ring
    rw [he, norm_div]
    norm_num
    ring
  simp_rw [hf] at heq
  rw [integral_const_mul] at heq
  have hz : ∫ x, ‖x - 2‖ ∂(μ : Measure ℝ) = 0 := by linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ norm_nonneg (x - 2)) hg).mp hz
  have hconst : (fun x : ℝ ↦ x) =ᵐ[(μ : Measure ℝ)] fun _ ↦ 2 := by
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp hx)
  simpa using Measure.map_congr hconst

-- The theorem constructs the law on the noncompact space ℝ. Its derived finite
-- first moment identifies the actual selected invariant law as the fixed-point mass.
example : ∃ μ : ProbabilityMeasure ℝ, affineKernel.Invariant (μ : Measure ℝ) ∧
    (∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂(μ : Measure ℝ) ≤ 2) ∧
    (μ : Measure ℝ) = Measure.dirac 2 := by
  have he := Kernel.foster_lyapunov_invariant_probability affineKernel affine_feller
    (V := fun x ↦ ‖x‖₊) (by fun_prop) norm_sublevels (1 / 2) 1 (by norm_num) affine_drift 0
  obtain ⟨μ, hi, hm⟩ : ∃ μ : ProbabilityMeasure ℝ, affineKernel.Invariant (μ : Measure ℝ) ∧
      ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂(μ : Measure ℝ) ≤ 2 := by
    have hh : 1 - (1 / 2 : ℝ≥0) = 1 / 2 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by norm_num)]
      norm_num
    norm_num [hh] at he
    exact he
  exact ⟨μ, hi, hm, affine_invariant_eq_dirac μ hi hm⟩

private def gaussianKernel : Kernel ℝ ℝ := Kernel.const ℝ (gaussianReal 0 1)

private instance : IsMarkovKernel gaussianKernel := by unfold gaussianKernel; infer_instance

private def gaussianMoment : ℝ≥0 := (∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂gaussianReal 0 1).toNNReal

private lemma gaussian_integrable : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  integrable_of_mem_interior_integrableExpSet (by simp)

private lemma gaussian_moment_eq :
    (gaussianMoment : ℝ≥0∞) = ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂gaussianReal 0 1 :=
  ENNReal.coe_toNNReal gaussian_integrable.hasFiniteIntegral.ne

-- A genuinely stochastic kernel with unbounded Gaussian support satisfies the raw
-- drift assumptions. The law constructed by the theorem is exactly the Gaussian.
example : ∃ μ : ProbabilityMeasure ℝ, gaussianKernel.Invariant (μ : Measure ℝ) ∧
    (∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂(μ : Measure ℝ) ≤ gaussianMoment) ∧
    (μ : Measure ℝ) = gaussianReal 0 1 := by
  have hd (x : ℝ) : ∫⁻ y, (‖y‖₊ : ℝ≥0∞) ∂gaussianKernel x ≤
      (0 : ℝ≥0) * (‖x‖₊ : ℝ≥0∞) + gaussianMoment := by
    simp only [gaussianKernel, Kernel.const_apply, ENNReal.coe_zero, zero_mul, zero_add]
    exact gaussian_moment_eq.ge
  obtain ⟨μ, hi, hm⟩ := Kernel.foster_lyapunov_invariant_probability gaussianKernel
    (by simpa only [gaussianKernel, Kernel.const_apply] using
      (continuous_const : Continuous (fun _x : ℝ ↦ (gaussianReal 0 1).toProbabilityMeasure)))
    (V := fun x ↦ ‖x‖₊) (by fun_prop) norm_sublevels 0 gaussianMoment
    (by norm_num) hd 0
  refine ⟨μ, hi, by simpa using hm, ?_⟩
  have hi' : (μ : Measure ℝ).bind (fun _ ↦ gaussianReal 0 1) = μ := hi
  simpa only [Measure.bind_const, measure_univ, one_smul] using hi'.symm

-- The boundary a = 1 allows a translated law to escape: even an integrable
-- invariant probability cannot exist for x ↦ x + 1.
example : ¬ ∃ μ : ProbabilityMeasure ℝ,
    (Kernel.deterministic (fun x : ℝ ↦ x + 1) (by fun_prop)).Invariant (μ : Measure ℝ) ∧
      Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) := by
  rintro ⟨μ, hμ, hi⟩
  let K := Kernel.deterministic (fun x : ℝ ↦ x + 1) (by fun_prop)
  have hp : Kernel.probabilityPush K μ = μ := Subtype.ext hμ
  have heq := Kernel.integral_probabilityPush K μ (fun x ↦ x) (by rwa [hp])
  rw [hp] at heq
  simp only [K, Kernel.deterministic_apply, integral_dirac] at heq
  rw [integral_add hi (integrable_const 1)] at heq
  have hmass : ∫ _x : ℝ, (1 : ℝ) ∂(μ : Measure ℝ) = 1 := by simp
  rw [hmass] at heq
  linarith

end OptimizationDynamicsTest.FosterLyapunov
