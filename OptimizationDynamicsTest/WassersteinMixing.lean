/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Wasserstein
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-! # Actual Gaussian autoregressive laws and contraction thresholds -/

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Function Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.WassersteinMixing

private def noise : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure

private def update (p : ℝ × ℝ) : ℝ := p.1 / 2 + p.2

private lemma measurable_update : Measurable update := by unfold update; fun_prop

private lemma update_lipschitz (ξ : ℝ) : LipschitzWith (1 / 2) (fun x ↦ update (x, ξ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |x / 2 + ξ - (y / 2 + ξ)| ≤ (1 / 2 : ℝ) * |x - y|
  have he : x / 2 + ξ - (y / 2 + ξ) = (x - y) / 2 := by ring
  rw [he, abs_div]
  norm_num
  ring_nf
  exact le_rfl

private instance : IsMarkovKernel (randomMap noise update) :=
  isMarkovKernel_randomMap noise measurable_update

-- The actual transition row has the original state-dependent Gaussian mean.
example (x : ℝ) : randomMap noise update x = gaussianReal (x / 2) 1 := by
  rw [randomMap_apply noise measurable_update]
  simpa only [noise, Measure.coe_toProbabilityMeasure, update, zero_add] using
    (gaussianReal_map_const_add (μ := 0) (v := 1) (x / 2))

-- Coupling uses the same genuinely random noise and preserves both actual rows.
example (x y : ℝ) : IsCoupling (synchronousKernel noise update (x, y))
    (randomMap noise update x) (randomMap noise update y) :=
  isCoupling_synchronousKernel noise measurable_update (x, y)

-- The bound concerns actual nonlinear kernel iteration, for every time and two
-- arbitrary starting states; the initial cost is their exact point distance.
example (x y : ℝ) (n : ℕ) :
    wassersteinOneEDist
      ((probabilityPush (randomMap noise update))^[n] (Measure.dirac x).toProbabilityMeasure :
        Measure ℝ)
      ((probabilityPush (randomMap noise update))^[n] (Measure.dirac y).toProbabilityMeasure :
        Measure ℝ) ≤ (1 / 2 : ℝ≥0∞) ^ n * edist x y := by
  have hb := randomMap_wasserstein_iterate_bound noise measurable_update (1 / 2)
    update_lipschitz (Measure.dirac x).toProbabilityMeasure
    (Measure.dirac y).toProbabilityMeasure n
  norm_num [wassersteinOneEDist_dirac] at hb
  simpa only [one_div] using hb

private lemma noise_integrable : Integrable (fun x : ℝ ↦ x) (noise : Measure ℝ) :=
  integrable_of_mem_interior_integrableExpSet (by simp [noise])

private def displacementMoment : ℝ≥0 := (∫⁻ ξ, edist ξ (0 : ℝ) ∂(noise : Measure ℝ)).toNNReal

private lemma displacement_le :
    ∫⁻ ξ, edist (update (0, ξ)) (0 : ℝ) ∂(noise : Measure ℝ) ≤ displacementMoment := by
  have hf : (∫⁻ ξ, edist ξ (0 : ℝ) ∂(noise : Measure ℝ)) ≠ ∞ := by
    simpa only [edist_zero_right] using noise_integrable.hasFiniteIntegral.ne
  simp only [update, zero_div, zero_add, displacementMoment, ENNReal.coe_toNNReal hf]
  exact le_rfl

-- The invariant law is CONSTRUCTED from the original map and Gaussian noise.
-- Every point-started actual chain converges to that same law; it is unique
-- among finite-first-moment invariant probabilities.
example : ∃ π : ProbabilityMeasure ℝ,
    (randomMap noise update).Invariant (π : Measure ℝ) ∧
      (∀ μ : ProbabilityMeasure ℝ, (randomMap noise update).Invariant (μ : Measure ℝ) →
        (∫⁻ x, edist x (0 : ℝ) ∂(μ : Measure ℝ)) < ∞ → μ = π) ∧
      ∀ x : ℝ, Tendsto (fun n ↦ (probabilityPush (randomMap noise update))^[n]
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 π) := by
  obtain ⟨π, hπ, _, huniq, hmix⟩ := randomMap_invariant_wasserstein_mixing noise
    measurable_update (1 / 2) (by norm_num) update_lipschitz 0 displacementMoment displacement_le
  refine ⟨π, hπ, huniq, fun x ↦ ?_⟩
  exact (hmix (Measure.dirac x).toProbabilityMeasure (by simp)).2

-- Zero contraction is included: state-independent sampling erases all initial
-- Wasserstein separation after the first step.
example (μ ν : ProbabilityMeasure ℝ) :
    letI := isMarkovKernel_randomMap noise (show Measurable (fun p : ℝ × ℝ ↦ p.2) by fun_prop)
    wassersteinOneEDist
      (probabilityPush (randomMap noise Prod.snd) μ : Measure ℝ)
      (probabilityPush (randomMap noise Prod.snd) ν : Measure ℝ) = 0 := by
  have hm : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have := isMarkovKernel_randomMap noise hm
  have hb := randomMap_wasserstein_iterate_bound noise hm 0
    (fun ξ ↦ by simp) μ ν 1
  simp only [ENNReal.coe_zero, pow_one, zero_mul, Function.iterate_one] at hb
  exact le_antisymm hb zero_le

-- At the non-strict threshold, the identity update preserves two distinct laws.
-- A Lipschitz bound of one therefore gives no mixing or invariant-law uniqueness.
example : let F : ℝ × Unit → ℝ := Prod.fst
    let η := (Measure.dirac ()).toProbabilityMeasure
    letI := isMarkovKernel_randomMap η
      (show Measurable F from measurable_fst)
    wassersteinOneEDist
      (probabilityPush (randomMap η F) (Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
      (probabilityPush (randomMap η F)
        (Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) = 1 := by
  dsimp
  have hK : randomMap (Measure.dirac ()).toProbabilityMeasure (Prod.fst : ℝ × Unit → ℝ) =
      Kernel.id := by
    ext1 x
    rw [randomMap_apply _ measurable_fst]
    simp [Kernel.id_apply]
  change wassersteinOneEDist _ _ = _
  simp only [probabilityPush, ProbabilityMeasure.coe_mk, hK, Measure.id_comp]
  norm_num [wassersteinOneEDist_dirac, edist_dist]

end OptimizationDynamicsTest.WassersteinMixing
