/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Sampling.GaussianGibbs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Linarith

/-!
# Original Gaussian Gibbs sampling calculations

The given potential is `(x-2)²/2`, its target is `N(2,1)`, and the calibrated
sampler has coefficient `1/2` and noise variance `3/4`. Starting at `4`, the actual
first three sampled laws have independently specified means and variances.
Zero contraction, the nonmixing threshold, zero scale and wrong noise calibration
check the scope of target identification and convergence.
-/

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel OptimizationDynamics
open OptimizationDynamics.GaussianSampling Filter
open scoped ENNReal NNReal Topology

namespace OptimizationDynamicsTest.GaussianGibbsSampling

def path : Measure (ℕ → ℝ) := markovTrajectoryMeasure (sampler 2 1 (1 / 2)) (Measure.dirac 4)

def law (n : ℕ) : Measure ℝ := path.map (fun ω ↦ ω n)

example (x : ℝ) : potential 2 1 x = (x - 2) ^ 2 / 2 := by simp [potential]

example : (∫ x, Real.exp (-(x - 2) ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  simpa [potential, normalizer, neg_div] using integral_gibbs_weight 2 1 (by norm_num)

example : gibbs 2 1 = gaussianReal 2 1 := by
  simpa using gibbs_eq_gaussian 2 1 (by norm_num)

example (x : ℝ) : sampler 2 1 (1 / 2) x = gaussianReal (1 + x / 2) (3 / 4) := by
  rw [sampler_apply]
  norm_num [NNReal.sub_def]
  congr 1
  · ring
  · apply NNReal.coe_injective
    norm_num [Real.coe_toNNReal']

example : law 0 = Measure.dirac 4 := by
  exact markovTrajectoryMeasure_initial (sampler 2 1 (1 / 2)) (Measure.dirac 4)

lemma first_law : law 1 = gaussianReal 3 (3 / 4) := by
  have h := sampler_marginal_gaussian 2 4 1 (1 / 2) (by norm_num) 1
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  have hv : (3 / 4 : ℝ).toNNReal = (3 / 4 : ℝ≥0) := by
    apply NNReal.coe_injective
    norm_num [Real.coe_toNNReal']
  rw [hv] at h
  exact h

lemma second_law : law 2 = gaussianReal (5 / 2) (15 / 16) := by
  have h := sampler_marginal_gaussian 2 4 1 (1 / 2) (by norm_num) 2
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  have hv : (15 / 16 : ℝ).toNNReal = (15 / 16 : ℝ≥0) := by
    apply NNReal.coe_injective
    norm_num [Real.coe_toNNReal']
  rw [hv] at h
  exact h

lemma third_law : law 3 = gaussianReal (9 / 4) (63 / 64) := by
  have h := sampler_marginal_gaussian 2 4 1 (1 / 2) (by norm_num) 3
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  have hv : (63 / 64 : ℝ).toNNReal = (63 / 64 : ℝ≥0) := by
    apply NNReal.coe_injective
    norm_num [Real.coe_toNNReal']
  rw [hv] at h
  exact h

example : (∫ x, x ∂law 1) = 3 := by
  rw [first_law]
  exact integral_id_gaussianReal

example : Var[id; law 1] = (3 / 4 : ℝ≥0) := by
  rw [first_law]
  exact variance_id_gaussianReal

example : law 1 ≠ gibbs 2 1 := by
  rw [first_law, gibbs_eq_gaussian 2 1 (by norm_num)]
  intro h
  have hv := (gaussianReal_ext_iff.mp h).1
  norm_num at hv

example : wassersteinTwoCost (law 1) (gibbs 2 1) =
    ENNReal.ofReal (1 + (1 - Real.sqrt 3 / 2) ^ 2) := by
  have h := sampler_wasserstein_cost_eq 2 4 1 (1 / 2) (by norm_num) (by norm_num) 1
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  exact h

-- The exact displayed real cost is strictly greater than the squared mean error.
example : 1 < (1 : ℝ) + (1 - Real.sqrt 3 / 2) ^ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hne : 1 - Real.sqrt 3 / 2 ≠ 0 := by nlinarith
  nlinarith [sq_pos_of_ne_zero hne]

example : wassersteinTwoCost (law 1) (gibbs 2 1) ≤ (5 / 4 : ℝ≥0∞) := by
  have h := sampler_wasserstein_cost_le 2 4 1 (1 / 2) (by norm_num) (by norm_num) 1
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  exact h

example : Tendsto (markovMarginal (sampler 2 1 (1 / 2)) (Measure.dirac 4).toProbabilityMeasure)
    atTop (𝓝 (gibbsProbability 2 1 (by norm_num))) :=
  sampler_weak_convergence 2 4 1 (1 / 2) (by norm_num) (by norm_num)

-- Zero contraction samples the original target exactly after one step.
example (m x₀ : ℝ) (s : ℝ≥0) (hs : s ≠ 0) (n : ℕ) :
    (markovTrajectoryMeasure (sampler m s 0) (Measure.dirac x₀)).map (fun ω ↦ ω (n + 1)) =
      gibbs m s := by
  rw [gibbs_eq_gaussian m s hs, sampler_marginal_gaussian m x₀ s 0 (by norm_num)]
  simp

-- At coefficient one the target remains invariant, while point-started paths
-- retain their original Dirac law at every time.
example : (sampler 2 1 1).Invariant (gibbs 2 1) :=
  sampler_gibbs_invariant 2 1 1 (by norm_num) le_rfl

example (n : ℕ) :
    (markovTrajectoryMeasure (sampler 2 1 1) (Measure.dirac 4)).map (fun ω ↦ ω n) =
      Measure.dirac 4 := by
  rw [sampler_marginal_gaussian 2 4 1 1 le_rfl]
  norm_num [gaussianReal_zero_var]

-- A zero scale gives zero normalized density, rather than a probability target.
example (m : ℝ) : gibbs m 0 = 0 := by simp [gibbs, normalizer]

-- The wrong noise has variance one instead of the calibrated three quarters.
def wrong : Kernel ℝ ℝ := randomMap (gaussianReal 0 1).toProbabilityMeasure
  (fun p : ℝ × ℝ ↦ Transport.Gaussian.affine (1 / 2) 0 p.1 + p.2)

instance : IsMarkovKernel wrong := isMarkovKernel_randomMap _ (by
  unfold Transport.Gaussian.affine
  fun_prop)

lemma wrong_push : wrong ∘ₘ gaussianReal 0 1 = gaussianReal 0 (5 / 4) := by
  have h := gaussian_affine_noise_comp 0 (1 / 2) 0 1 1
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  have hv : (NNReal.mk (1 / 4) (by norm_num) + 1 : ℝ≥0) = 5 / 4 := by
    apply NNReal.coe_injective
    norm_num
  rw [hv] at h
  exact h

example : ¬ wrong.Invariant (gibbs 0 1) := by
  intro h
  change wrong ∘ₘ gibbs 0 1 = gibbs 0 1 at h
  rw [gibbs_eq_gaussian 0 1 (by norm_num)] at h
  norm_num [NNReal.sub_def, ENNReal.ofReal_div_of_pos] at h
  rw [wrong_push] at h
  have hv := (gaussianReal_ext_iff.mp h).2
  norm_num at hv

end OptimizationDynamicsTest.GaussianGibbsSampling
