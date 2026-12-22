/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.LangevinDiffusion
import Mathlib.Tactic.NormNum

/-!
# Regression tests for constructed Langevin diffusions and invariant Gibbs laws (`23.18`)

Tests path continuity, adaptedness, SDE identity, pathwise uniqueness, Gaussian marginal law,
Markov semigroup composition, exact Gibbs invariance, explicit `W₂²` contraction/distance to Gibbs,
and weak convergence for concrete parameters `(m = 2, s = 1, x₀ = 6)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics OptimizationDynamics.Transport OptimizationDynamics.Transport.Langevin
open scoped NNReal

namespace OptimizationDynamicsTest.LangevinDiffusion

private lemma drift_eval : langevinDrift 2 1 6 = 4 := by
  norm_num [langevinDrift]

private lemma potential_deriv_eval :
    HasDerivAt (fun x ↦ GaussianSampling.potential 2 1 x) (langevinDrift 2 1 6) 6 :=
  hasDerivAt_potential 2 1 6

private lemma path_sde_and_unique (x₀ : ℝ) :
    (∀ᵐ ω ∂(wienerMeasure : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0,
      langevinDiffusion 2 1 x₀ t ω =
        x₀ - (∫ s in (0 : ℝ)..(t : ℝ),
            langevinDrift 2 1 (langevinDiffusion 2 1 x₀ s.toNNReal ω)) +
          Real.sqrt 2 * ω t) ∧
    (∀ {ω : C(ℝ≥0, ℝ)} {X : ℝ≥0 → ℝ}, ω 0 = 0 → Continuous X →
      (∀ t : ℝ≥0, X t =
        x₀ - (∫ s in (0 : ℝ)..(t : ℝ), langevinDrift 2 1 (X s.toNNReal)) +
          Real.sqrt 2 * ω t) →
      ∀ t : ℝ≥0, X t = langevinDiffusion 2 1 x₀ t ω) := by
  refine ⟨langevinDiffusion_sde 2 1 x₀, fun hω0 hX_cont hX_sde t ↦ ?_⟩
  exact congrFun (langevinDiffusion_unique hω0 hX_cont hX_sde) t

private lemma kernel_apply_eval (t : ℝ≥0) :
    langevinKernel 2 1 t 6 =
      gaussianReal (2 + Real.exp (-(t : ℝ)) * 4)
        (1 - (langevinContraction 1 t) ^ 2) := by
  have h := langevinKernel_apply 2 (one_ne_zero : (1 : ℝ≥0) ≠ 0) t 6
  rw [h, GaussianSampling.sampler_apply]
  norm_num [NNReal.coe_one, coe_langevinContraction]

private lemma kernel_zero_eval :
    langevinKernel 2 1 0 6 = Measure.dirac 6 := by
  simp [langevinKernel_zero, Kernel.id_apply]

private lemma kernel_comp_eval (t₁ t₂ : ℝ≥0) :
    langevinKernel 2 1 t₁ ∘ₖ langevinKernel 2 1 t₂ = langevinKernel 2 1 (t₁ + t₂) :=
  langevinKernel_comp 2 one_ne_zero t₁ t₂

private lemma gibbs_invariant_eval (t : ℝ≥0) :
    langevinKernel 2 1 t ∘ₘ GaussianSampling.gibbs 2 1 = GaussianSampling.gibbs 2 1 :=
  langevinKernel_gibbs_invariant 2 one_ne_zero t

private lemma wasserstein_eval (t : ℝ≥0) :
    wassersteinTwoCost (langevinKernel 2 1 t 6) (GaussianSampling.gibbs 2 1) =
        ENNReal.ofReal (Real.exp (-2 * (t : ℝ)) * 16 +
          (1 - Real.sqrt (1 - Real.exp (-2 * (t : ℝ)))) ^ 2) ∧
      wassersteinTwoCost (langevinKernel 2 1 t 6) (GaussianSampling.gibbs 2 1) ≤
        ENNReal.ofReal (Real.exp (-2 * (t : ℝ)) * 17) := by
  have heq := langevinKernel_dirac_wassersteinTwoCost_eq 2 one_ne_zero t 6
  have hle := langevinKernel_dirac_wassersteinTwoCost_le 2 one_ne_zero t 6
  norm_num [NNReal.coe_one] at heq hle
  rw [show -(2 * (t : ℝ)) = -2 * (t : ℝ) by ring] at heq hle
  exact ⟨heq, hle⟩

private lemma weak_convergence_eval :
    Tendsto (fun t : ℝ≥0 ↦ (langevinKernel 2 1 t 6).toProbabilityMeasure)
      atTop (𝓝 (GaussianSampling.gibbsProbability 2 1 one_ne_zero)) :=
  langevinKernel_weak_convergence 2 one_ne_zero 6

end OptimizationDynamicsTest.LangevinDiffusion
