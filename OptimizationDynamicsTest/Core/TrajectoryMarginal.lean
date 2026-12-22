/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.TrajectoryMixing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-! # Actual sampled Gaussian and controlled coordinate laws -/

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel OptimizationDynamics Filter Function
open scoped ENNReal NNReal Topology

namespace OptimizationDynamicsTest.TrajectoryMarginal

private def noise : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure

private def update (p : ℝ × ℝ) : ℝ := p.1 / 2 + p.2

private lemma hm : Measurable update := by unfold update; fun_prop

private instance : IsMarkovKernel (randomMap noise update) := isMarkovKernel_randomMap noise hm

private lemma hLip (ξ : ℝ) : LipschitzWith (1 / 2) (fun x ↦ update (x, ξ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |x / 2 + ξ - (y / 2 + ξ)| ≤ (1 / 2 : ℝ) * |x - y|
  have he : x / 2 + ξ - (y / 2 + ξ) = (x - y) / 2 := by ring
  rw [he, abs_div]
  norm_num
  ring_nf
  exact le_rfl

-- This is the coordinate of the actual infinite Ionescu–Tulcea sampled path.
example (x : ℝ) : (markovTrajectoryMeasure (randomMap noise update) (Measure.dirac x)).map
    (fun ω ↦ ω 1) = gaussianReal (x / 2) 1 := by
  have hx := markovTrajectoryMeasure_marginal_iterate (randomMap noise update)
    (Measure.dirac x).toProbabilityMeasure 1
  simp only [Measure.coe_toProbabilityMeasure] at hx
  rw [hx]
  change (Measure.dirac x).bind (randomMap noise update) = _
  rw [Measure.dirac_bind (Kernel.measurable _) x, randomMap_apply noise hm]
  simpa only [noise, Measure.coe_toProbabilityMeasure, update, zero_add] using
    gaussianReal_map_const_add (μ := 0) (v := 1) (x / 2)

-- The geometric bound now concerns two actual sampled-coordinate laws.
example (x y : ℝ) (n : ℕ) : wassersteinOneEDist
    ((markovTrajectoryMeasure (randomMap noise update) (Measure.dirac x)).map (fun ω ↦ ω n))
    ((markovTrajectoryMeasure (randomMap noise update) (Measure.dirac y)).map (fun ω ↦ ω n)) ≤
      (1 / 2 : ℝ≥0∞) ^ n * edist x y := by
  have hx := markovTrajectoryMeasure_marginal_iterate (randomMap noise update)
    (Measure.dirac x).toProbabilityMeasure n
  have hy := markovTrajectoryMeasure_marginal_iterate (randomMap noise update)
    (Measure.dirac y).toProbabilityMeasure n
  simp only [Measure.coe_toProbabilityMeasure] at hx hy
  rw [hx, hy]
  have hb := randomMap_wasserstein_iterate_bound noise hm (1 / 2) hLip
    (Measure.dirac x).toProbabilityMeasure (Measure.dirac y).toProbabilityMeasure n
  norm_num [wassersteinOneEDist_dirac] at hb
  simpa only [one_div] using hb

private def controlled : ControlledMarkovProcess ℝ ℝ where
  transition := Kernel.deterministic (fun p ↦ p.1 / 2 + p.2) (by fun_prop)
  isMarkov_transition := inferInstance

private def policy : Kernel ℝ ℝ := Kernel.const ℝ (gaussianReal 0 1)

private instance : IsMarkovKernel policy := by unfold policy; infer_instance

private lemma induced : controlled.policyTransition policy = randomMap noise update := by
  unfold ControlledMarkovProcess.policyTransition controlled policy randomMap noise update
  simp only [Measure.coe_toProbabilityMeasure]
  rw [Kernel.deterministic_comp_eq_map (by fun_prop)]

-- The controlled process samples the actual action, then uses it as the Gaussian
-- disturbance. Its original stationary policy induces exactly the same state law.
example (x : ℝ) (n : ℕ) :
    (controlled.trajectoryMeasure (ControlledMarkovProcess.stationaryHistoryPolicy policy)
      (Measure.dirac x)).map (fun ω ↦ ω n) =
        (markovMarginal (randomMap noise update) (Measure.dirac x).toProbabilityMeasure n :
          Measure ℝ) := by
  have hx := controlled.stationary_trajectory_marginal_iterate
    (Measure.dirac x).toProbabilityMeasure policy n
  simp only [Measure.coe_toProbabilityMeasure] at hx
  rw [hx, markovMarginal_eq_iterate]
  congr 1
  have hp : probabilityPush (controlled.policyTransition policy) =
      probabilityPush (randomMap noise update) := by
    funext ρ
    apply Subtype.ext
    exact congrArg (fun κ : Kernel ℝ ℝ ↦ κ ∘ₘ (ρ : Measure ℝ)) induced
  rw [hp]

end OptimizationDynamicsTest.TrajectoryMarginal
