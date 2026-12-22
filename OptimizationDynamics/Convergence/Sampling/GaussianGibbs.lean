/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Sampling.GaussianGibbs
public import OptimizationDynamics.Probability.MarkovMarginal
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoTriangle
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Actual Gaussian sampling error to the identified Gibbs target

The original quadratic potential and calibrated fresh-noise sampler are defined
in the dynamics module. Its proved Gaussian coordinate laws and target density
identify the actual measures. Native Gaussian Brenier optimality evaluates the
original W2 squared cost over every native coupling, including time zero.

The resulting nonasymptotic bound is geometric for strict contraction. Native
W1/W2 comparison and the existing weak bridge give native weak convergence of
the actual sampled probabilities. No error, optimal-plan or convergence certificate
is supplied. Continuous-time Langevin constructions and Euler bias are separate scope.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Function Set Filter
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.GaussianSampling

/-- The original quadratic Wasserstein infimum between the actual sampled coordinate
law and the potential-defined Gibbs target has this exact finite value. The proof reuses
Gaussian Brenier optimality over every original native coupling. Time zero and `q = 0`
are included without a nondegenerate sampled-law assumption. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "exact original squared W2 sampling error")]
theorem sampler_wasserstein_cost_eq (m x₀ : ℝ) (s q : ℝ≥0) (hs : s ≠ 0) (hq : q ≤ 1) (n : ℕ) :
    wassersteinTwoCost
      ((markovTrajectoryMeasure (sampler m s q) (Measure.dirac x₀)).map (fun ω ↦ ω n))
      (gibbs m s) = ENNReal.ofReal
        ((q : ℝ) ^ (2 * n) * (x₀ - m) ^ 2 +
          (s : ℝ) ^ 2 * (1 - Real.sqrt (1 - (q : ℝ) ^ (2 * n))) ^ 2) := by
  have hp : q ^ (2 * n) ≤ 1 := pow_le_one₀ (by positivity) hq
  have ht : (s * NNReal.sqrt (1 - q ^ (2 * n))) ^ 2 = s ^ 2 * (1 - q ^ (2 * n)) := by
    rw [mul_pow, NNReal.sq_sqrt]
  rw [sampler_marginal_gaussian m x₀ s q hq n, gibbs_eq_gaussian m s hs,
    wassersteinTwoCost_comm, ← ht,
    Transport.Gaussian.wassersteinTwoCost_gaussian hs]
  congr 1
  simp only [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_sub hp, NNReal.coe_one,
    NNReal.coe_pow]
  have he : (q : ℝ) ^ (2 * n) = ((q : ℝ) ^ n) ^ 2 := by
    rw [← _root_.pow_mul, mul_comm]
  rw [he]
  ring

/-- Every actual sampled coordinate has this nonasymptotic squared Wasserstein
error to the identified original Gibbs target. The factor is geometric for `q < 1`;
the bound remains valid at `q = 1` without asserting decay. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "q^(2n) times the original centered second-moment bound")]
theorem sampler_wasserstein_cost_le (m x₀ : ℝ) (s q : ℝ≥0) (hs : s ≠ 0) (hq : q ≤ 1) (n : ℕ) :
    wassersteinTwoCost
      ((markovTrajectoryMeasure (sampler m s q) (Measure.dirac x₀)).map (fun ω ↦ ω n))
      (gibbs m s) ≤ ENNReal.ofReal
        ((q : ℝ) ^ (2 * n) * ((x₀ - m) ^ 2 + (s : ℝ) ^ 2)) := by
  rw [sampler_wasserstein_cost_eq m x₀ s q hs hq n]
  apply ENNReal.ofReal_le_ofReal
  have hqR : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  have hp := pow_le_one₀ (NNReal.coe_nonneg q) hqR (n := 2 * n)
  have hd := sqrt_defect_le ((q : ℝ) ^ (2 * n)) (by positivity) hp
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (s : ℝ))]

/-- Strict original contraction gives vanishing actual quadratic transport error
to the potential-defined Gibbs law, from every deterministic original starting state. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "vanishing original squared W2 sampling error")]
theorem sampler_wasserstein_cost_tendsto_zero (m x₀ : ℝ) (s q : ℝ≥0) (hs : s ≠ 0) (hq : q < 1) :
    Tendsto (fun n ↦ wassersteinTwoCost
      ((markovTrajectoryMeasure (sampler m s q) (Measure.dirac x₀)).map (fun ω ↦ ω n))
      (gibbs m s)) atTop (𝓝 0) := by
  have hqR : (q : ℝ) < 1 := by exact_mod_cast hq
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg q) hqR
  have hp2 : Tendsto (fun n : ℕ ↦ (q : ℝ) ^ (2 * n)) atTop (𝓝 0) := by
    simpa only [← _root_.pow_mul, mul_comm, zero_pow (by decide : 2 ≠ 0)] using hp.pow 2
  have hb := (ENNReal.continuous_ofReal.tendsto 0).comp
    (by simpa using hp2.mul_const ((x₀ - m) ^ 2 + (s : ℝ) ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using hb)
    (fun _ ↦ zero_le) (sampler_wasserstein_cost_le m x₀ s q hs hq.le)

/-- The actual sampled native probabilities converge weakly to the original
normalized Gibbs probability. Actual W2 error and the existing W1 weak bridge derive
this conclusion; neither invariance nor a convergence certificate is assumed. -/
@[folklore, main_result,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "native weak convergence to the identified Gibbs probability")]
theorem sampler_weak_convergence (m x₀ : ℝ) (s q : ℝ≥0) (hs : s ≠ 0) (hq : q < 1) :
    Tendsto (markovMarginal (sampler m s q) (Measure.dirac x₀).toProbabilityMeasure)
      atTop (𝓝 (gibbsProbability m s hs)) := by
  apply ProbabilityMeasure.tendsto_of_wassersteinOneEDist
  have hcost := sampler_wasserstein_cost_tendsto_zero m x₀ s q hs hq
  have htwo : Tendsto (fun n ↦ wassersteinTwoEDist
      ((markovTrajectoryMeasure (sampler m s q) (Measure.dirac x₀)).map (fun ω ↦ ω n))
      (gibbs m s)) atTop (𝓝 0) := by
    have hr : Continuous (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
    simpa only [Function.comp_def, wassersteinTwoEDist,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using (hr.tendsto 0).comp hcost
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
    (fun _ ↦ zero_le) (fun _ ↦ wassersteinOneEDist_le_wassersteinTwoEDist)

end OptimizationDynamics.GaussianSampling
