/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MeanField.GaussianParticles
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Original interacting Gaussian particle calculations

Two particles start independently with law `N(0,1)` and use feedback `1/2`.
The actual first marginal variance is `9/8`, distinct-particle covariance is
`1/8`, and the next covariance is `5/32`. These computations distinguish the
actual interacting law from the stationary independent population limit.
Zero feedback gives exact independence, whereas unit feedback at population-size
times retains the incorrect variance two for every population size.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics Filter
open OptimizationDynamics.GaussianParticles
open scoped NNReal ENNReal Topology

namespace OptimizationDynamicsTest.GaussianParticles

def law (n : ℕ) : Measure (Fin 2 → ℝ) := particleLaw 0 1 (1 / 2) n

example : (product (I := Fin 4) 3 2).map GaussianParticles.average = gaussianReal 3 1 := by
  rw [average_law]
  norm_num

example : (particleKernel 0 1 (1 / 2) ![1, 3]).map (fun y ↦ y 0) = gaussianReal 1 1 := by
  rw [particle_coordinate_row]
  norm_num [GaussianParticles.average, Fin.sum_univ_two]

-- Nonzero centering and scale distinguish the original mean feedback and noise variance.
example : (particleKernel 2 2 (1 / 2) ![1, 5]).map (fun y ↦ y 0) =
    gaussianReal (5 / 2) 4 := by
  rw [particle_coordinate_row]
  norm_num [GaussianParticles.average, Fin.sum_univ_two]

example (i : Fin 3) : (particleLaw 2 2 (1 / 2) 1).map (fun x ↦ x i) =
    gaussianReal 2 (13 / 3) := by
  rw [particle_coordinate_gaussian]
  norm_num [errorVariance]

lemma first_coordinate (i : Fin 2) : (law 1).map (fun x ↦ x i) = gaussianReal 0 (9 / 8) := by
  rw [law, particle_coordinate_gaussian]
  norm_num [errorVariance]

example (i : Fin 2) : (law 2).map (fun x ↦ x i) = gaussianReal 0 (37 / 32) := by
  rw [law, particle_coordinate_gaussian]
  norm_num [errorVariance]

example (i : Fin 2) : (∫ x, x i ∂law 1) = 0 := by
  have h := integral_map (μ := law 1) (measurable_pi_apply i).aemeasurable
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable id ((law 1).map (fun x ↦ x i)))
  rw [first_coordinate] at h
  simpa only [integral_id_gaussianReal, id_eq] using h.symm

lemma first_covariance : cov[(fun x ↦ x 0), (fun x ↦ x 1); law 1] = 1 / 8 := by
  rw [law, particle_covariance 0 1 (1 / 2) 1 0 1 (by decide)]
  norm_num [errorVariance]

example : cov[(fun x ↦ x 0), (fun x ↦ x 1); law 2] = 5 / 32 := by
  rw [law, particle_covariance 0 1 (1 / 2) 2 0 1 (by decide)]
  norm_num [errorVariance]

-- Actual finite particles become dependent, despite independent initial and fresh noise laws.
example : ¬ IndepFun (fun x ↦ x 0) (fun x ↦ x 1) (law 1) := by
  have hL (i : Fin 2) : HasLaw (fun x ↦ x i) (gaussianReal 0 (9 / 8)) (law 1) :=
    ⟨(measurable_pi_apply i).aemeasurable, first_coordinate i⟩
  intro hi
  have hz := hi.covariance_eq_zero (hL 0).hasGaussianLaw.memLp_two (hL 1).hasGaussianLaw.memLp_two
  rw [first_covariance] at hz
  norm_num at hz

example : populationKernel 0 1 (1 / 2) (gaussianReal 2 3) ∘ₘ gaussianReal 2 3 =
    gaussianReal 1 1 := by
  rw [population_gaussian_push]
  norm_num

example (n : ℕ) : (populationStep 0 1 (1 / 2))^[n] (gaussianReal 0 1) = gaussianReal 0 1 := by
  simpa using population_iterates 0 1 (1 / 2) n

example (n : ℕ) : wassersteinOneEDist (law n) (product (I := Fin 2) 0 1) ≤
    ENNReal.ofReal (Real.sqrt (1 / 6)) := by
  have h := particle_projection_uniform_bound 0 1 (1 / 2) (by norm_num) n
    (Function.Embedding.refl (Fin 2))
  convert h using 1 <;> norm_num [law]

-- Zero feedback preserves the original independent product at every actual time.
example (m : ℝ) (s : ℝ≥0) (n : ℕ) : particleLaw (I := Fin 2) m s 0 n = product m s := by
  have hv : ∀ t, errorVariance (I := Fin 2) s 0 t = 0 := by
    intro t
    cases t <;> simp [errorVariance]
  rw [particle_law, hv, gaussianReal_zero_var]
  exact initial_projection m s

-- At critical feedback, time equal to population size retains variance two.
lemma critical_coordinate (N : ℕ) :
    (particleLaw (I := Fin (N + 1)) 0 1 1 (N + 1)).map (fun x ↦ x 0) = gaussianReal 0 2 := by
  have hv : errorVariance (I := Fin (N + 1)) 1 1 (N + 1) = 1 := by
    rw [errorVariance_critical]
    simp only [one_pow, Fintype.card_fin]
    have hcard : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
    field_simp
  rw [particle_coordinate_gaussian, hv]
  norm_num

example (N : ℕ) :
    (particleLaw (I := Fin (N + 1)) 0 1 1 (N + 1)).map (fun x ↦ x 0) ≠ gaussianReal 0 1 := by
  rw [critical_coordinate]
  intro h
  have hv := (gaussianReal_ext_iff.mp h).2
  norm_num at hv

example : Tendsto (fun N ↦ ((particleLaw (I := Fin (2 + N + 1)) 0 1 (1 / 2) (N ^ 2)).map
    (fun x j ↦ x (firstCoordinates 2 N j))).toProbabilityMeasure)
    atTop (𝓝 (product (I := Fin 2) 0 1).toProbabilityMeasure) :=
  particle_weak_chaos 0 1 (1 / 2) (by norm_num) 2 (fun N ↦ N ^ 2)

-- The fixed coordinate set is allowed to be empty.
example : Tendsto (fun N ↦ ((particleLaw (I := Fin (0 + N + 1)) 0 1 (1 / 2) N).map
    (fun x j ↦ x (firstCoordinates 0 N j))).toProbabilityMeasure)
    atTop (𝓝 (product (I := Fin 0) 0 1).toProbabilityMeasure) :=
  particle_weak_chaos 0 1 (1 / 2) (by norm_num) 0 id

end OptimizationDynamicsTest.GaussianParticles
