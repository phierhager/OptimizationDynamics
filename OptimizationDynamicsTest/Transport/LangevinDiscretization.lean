/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.LangevinDiscretization
import Mathlib.Tactic.NormNum

/-!
# Regression tests for ULA discretization bias (`23.19`)

Tests exact discrete ULA kernel step and Gaussian invariant distribution, exact `W₂` discretization
bias, strict positivity of the step-size bias (`ulaInvariant ≠ gibbs`), `O(h)` upper bound and
`h → 0⁺` convergence, and finite-horizon ULA-vs-continuous-Langevin comparison for `(m = 2, s = 1,
h = 1/2)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics OptimizationDynamics.Transport OptimizationDynamics.Transport.Langevin
open scoped NNReal

namespace OptimizationDynamicsTest.LangevinDiscretization

private lemma h_lt_two_s_sq : (((1 / 2 : ℝ≥0) : ℝ) < 2 * ((1 : ℝ≥0) : ℝ) ^ 2) := by
  norm_num

private lemma h_le_s_sq : (((1 / 2 : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) : ℝ) ^ 2) := by
  norm_num

private lemma ula_kernel_step_eval (x : ℝ) :
    ulaKernel 2 1 (1 / 2) x = gaussianReal (x / 2 + 1) 1 := by
  have h := ulaKernel_apply 2 1 (1 / 2) x
  have hmean : 2 + (1 - ((1 / 2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ) ^ 2) * (x - 2) = x / 2 + 1 := by
    norm_num [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hvar : (2 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 := by
    ext
    norm_num
  rw [h, hmean, hvar]

private lemma ula_invariant_eval :
    ulaInvariant 2 1 (1 / 2) = gaussianReal 2 (4 / 3) ∧
      ulaKernel 2 1 (1 / 2) ∘ₘ ulaInvariant 2 1 (1 / 2) = ulaInvariant 2 1 (1 / 2) := by
  have hinv := ulaKernel_invariant 2 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h_lt_two_s_sq
  have hdef : ulaInvariant 2 1 (1 / 2) = gaussianReal 2 (4 / 3) := by
    unfold ulaInvariant ulaVar
    congr 1
    ext
    norm_num
  exact ⟨hdef, hinv⟩

private lemma ula_bias_exact_and_strict_pos :
    wassersteinTwoCost (ulaInvariant 2 1 (1 / 2)) (GaussianSampling.gibbs 2 1) =
        ENNReal.ofReal ((Real.sqrt 4 / Real.sqrt 3 - 1) ^ 2) ∧
      ENNReal.ofReal (1 / 8) ≤
        wassersteinTwoEDist (ulaInvariant 2 1 (1 / 2)) (GaussianSampling.gibbs 2 1) ∧
      wassersteinTwoEDist (ulaInvariant 2 1 (1 / 2)) (GaussianSampling.gibbs 2 1) ≤
        ENNReal.ofReal (1 / (2 * Real.sqrt 2)) ∧
      ulaInvariant 2 1 (1 / 2) ≠ GaussianSampling.gibbs 2 1 := by
  have heq := ulaInvariant_gibbs_wassersteinTwoCost_eq 2 one_ne_zero h_lt_two_s_sq
  have hpos := ulaInvariant_gibbs_wassersteinTwoEDist_pos 2 one_ne_zero (by norm_num) h_lt_two_s_sq
  have hle := ulaInvariant_gibbs_wassersteinTwoEDist_le 2 one_ne_zero h_le_s_sq
  norm_num [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat] at heq hpos hle
  rw [div_div] at hle
  exact ⟨heq, hpos.1, hle, hpos.2⟩

private lemma ula_bias_vanishes :
    Tendsto (fun h : ℝ≥0 ↦ wassersteinTwoEDist (ulaInvariant 2 1 h) (GaussianSampling.gibbs 2 1))
      (𝓝 0) (𝓝 0) :=
  ulaInvariant_gibbs_wassersteinTwoEDist_tendsto_zero 2 one_ne_zero

private lemma ula_nonasymptotic_and_finite_horizon (n : ℕ) :
    wassersteinTwoEDist (ulaMarginal 2 1 (1 / 2) (Measure.dirac 6) n)
        (GaussianSampling.gibbs 2 1) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) *
          wassersteinTwoEDist (Measure.dirac 6) (ulaInvariant 2 1 (1 / 2)) +
        ENNReal.ofReal (1 / (2 * Real.sqrt 2)) ∧
    wassersteinTwoEDist (ulaMarginal 2 1 (1 / 2) (Measure.dirac 6) n)
        (langevinKernel 2 1 (n * (1 / 2)) 6) ≤
      ENNReal.ofReal (Real.sqrt 6) := by
  have h1 := ula_gibbs_wassersteinTwoEDist_le 2 one_ne_zero h_le_s_sq (Measure.dirac 6) n
  have h2 := ula_vs_langevinDiffusion_wassersteinTwoEDist_le 2 one_ne_zero h_le_s_sq 6 n
  norm_num [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat] at h1 h2
  rw [div_div, ← ENNReal.ofReal_pow (by norm_num)] at h1
  exact ⟨h1, h2⟩

end OptimizationDynamicsTest.LangevinDiscretization
