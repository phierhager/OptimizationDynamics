/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.McKeanVlasov
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-!
# Actual nonlinear mean-feedback paths on the noncompact real line

The original update is (x + mean(current law))/4 + noise, with noise equal to
one. Its law dependence is checked at the same state, and its actual sampled
Gaussian marginals and stationary Dirac law are independently computed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory OptimizationDynamics Filter Function Topology
open scoped ENNReal NNReal
namespace OptimizationDynamicsTest.McKeanVlasov

private def mean (μ : WassersteinOneProbability (0 : ℝ)) : ℝ :=
  ∫ x, x ∂(μ.toProbabilityMeasure : Measure ℝ)

private lemma integrable_id (μ : WassersteinOneProbability (0 : ℝ)) :
    Integrable (id : ℝ → ℝ) (μ.toProbabilityMeasure : Measure ℝ) :=
  ⟨aestronglyMeasurable_id, (hasFiniteIntegral_iff_edist id).mpr μ.finiteMoment⟩

private lemma mean_edist (μ ν : WassersteinOneProbability (0 : ℝ)) :
    edist (mean μ) (mean ν) ≤ edist μ ν := by
  simpa only [mean, id_eq, ENNReal.coe_one, one_mul, WassersteinOneProbability.edist_eq] using
    kantorovichRubinstein_lipschitzBound LipschitzWith.id (integrable_id μ) (integrable_id ν)

private def update (μ : WassersteinOneProbability (0 : ℝ)) (p : ℝ × ℝ) : ℝ :=
  (p.1 + mean μ) / 4 + p.2

private lemma quarter_lipschitz : LipschitzWith (1 / 4) (fun x : ℝ ↦ x / 4) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |x / 4 - y / 4| ≤ (1 / 4 : ℝ) * |x - y|
  rw [← sub_div, abs_div]
  norm_num
  ring_nf
  exact le_rfl

private def model : McKeanVlasovUpdate (0 : ℝ) ℝ where
  noise := (Measure.dirac 1).toProbabilityMeasure
  update := update
  measurable_update _ := by unfold update; fun_prop
  stateLip := 1 / 4
  lawLip := 1 / 4
  edist_update_le μ ν ξ x y := by
    change edist ((x + mean μ) / 4 + ξ) ((y + mean ν) / 4 + ξ) ≤ _
    rw [edist_add_right]
    calc
      _ ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * edist (x + mean μ) (y + mean ν) :=
        quarter_lipschitz.edist_le_mul _ _
      _ ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * (edist x y + edist μ ν) := by
        gcongr
        exact (edist_add_add_le _ _ _ _).trans (add_le_add le_rfl (mean_edist μ ν))
      _ = _ := by rw [mul_add]
  noiseMoment_lt_top := by
    norm_num [update, mean, WassersteinOneProbability.dirac, edist_dist, Real.dist_eq]

private lemma strict : model.stateLip + model.lawLip < 1 := by norm_num [model]

private lemma transition (μ : WassersteinOneProbability (0 : ℝ)) :
    model.transition μ = Kernel.deterministic (fun x : ℝ ↦ (x + mean μ) / 4 + 1)
      (by fun_prop) := by
  ext1 x
  rw [McKeanVlasovUpdate.transition, Kernel.randomMap_apply _ (model.measurable_update μ)]
  simp [model, update, Kernel.deterministic_apply]

private lemma lawUpdate (μ : WassersteinOneProbability (0 : ℝ)) :
    (model.lawUpdate μ : Measure ℝ) =
      (μ.toProbabilityMeasure : Measure ℝ).map (fun x ↦ (x + mean μ) / 4 + 1) := by
  change model.transition μ ∘ₘ (μ.toProbabilityMeasure : Measure ℝ) = _
  rw [transition, Measure.deterministic_comp_eq_map]

private lemma step_dirac (x : ℝ) :
    model.step (WassersteinOneProbability.dirac 0 x) =
      WassersteinOneProbability.dirac 0 (x / 2 + 1) := by
  apply WassersteinOneProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [model.step_toProbabilityMeasure, lawUpdate]
  simp only [WassersteinOneProbability.dirac, Measure.coe_toProbabilityMeasure,
    Measure.map_dirac]
  congr 1
  simp [mean]
  ring

private lemma stationary : model.stationary strict = WassersteinOneProbability.dirac 0 2 := by
  symm
  apply model.stationary_unique strict
  have he := congrArg WassersteinOneProbability.toProbabilityMeasure (step_dirac 2)
  simpa only [model.step_toProbabilityMeasure, show (2 : ℝ) / 2 + 1 = 2 by norm_num] using he

/-- The unique stationary law is identified independently from the original
mean-feedback update, rather than supplied to the existence theorem. -/
example : model.stationary strict = WassersteinOneProbability.dirac 0 2 := stationary

private def gaussian (a : ℝ) : WassersteinOneProbability (0 : ℝ) :=
  ⟨(gaussianReal a 1).toProbabilityMeasure, by
    have h := (memLp_id_gaussianReal (μ := a) (v := 1) 1).integrable (by norm_num)
    simpa [edist_dist, Real.dist_eq, ← Real.enorm_eq_ofReal_abs, HasFiniteIntegral] using h.2⟩

private lemma mean_gaussian (a : ℝ) : mean (gaussian a) = a := by
  simp [mean, gaussian, integral_id_gaussianReal]

private lemma gaussian_step (a : ℝ) :
    (model.lawUpdate (gaussian a) : Measure ℝ) = gaussianReal (a / 2 + 1) (1 / 16) := by
  rw [lawUpdate]
  change (gaussianReal a 1).map (fun x ↦ (x + mean (gaussian a)) / 4 + 1) = _
  rw [mean_gaussian]
  have hscale : (gaussianReal a 1).map (fun x ↦ (1 / 4 : ℝ) * x) =
      gaussianReal (a / 4) (1 / 16) := by
    have hm : (1 / 4 : ℝ) * a = a / 4 := by ring
    have hv : (⟨(1 / 4 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 / 16 := by
      apply NNReal.coe_injective
      change (1 / 4 : ℝ) ^ 2 * 1 = 1 / 16
      norm_num
    refine (gaussianReal_map_const_mul (μ := a) (v := 1) (1 / 4)).trans ?_
    rw [hm]
    exact congrArg (gaussianReal (a / 4)) hv
  calc
    _ = ((gaussianReal a 1).map (fun x ↦ (1 / 4 : ℝ) * x)).map
        (fun x ↦ (a / 4 + 1) + x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      simp only [Function.comp_def]
      ring
    _ = (gaussianReal (a / 4) (1 / 16)).map (fun x ↦ (a / 4 + 1) + x) := by rw [hscale]
    _ = _ := by
      rw [gaussianReal_map_const_add]
      congr 1
      ring

/-- At the same state, two original population laws induce different actual
transition rows. Law dependence survives the native kernel construction. -/
example : model.transition (gaussian 0) 0 ≠ model.transition (gaussian 4) 0 := by
  rw [transition, transition, Kernel.deterministic_apply, Kernel.deterministic_apply,
    mean_gaussian, mean_gaussian]
  norm_num
  intro he
  have hset := congrArg (fun μ : Measure ℝ ↦ μ {1}) he
  norm_num at hset

/-- The first coordinate law is computed from an unbounded-support original
Gaussian and its own current mean, for every mean parameter. -/
example (a : ℝ) : (model.trajectoryMeasure (gaussian a)).map (fun ω ↦ ω 1) =
    gaussianReal (a / 2 + 1) (1 / 16) := by
  rw [model.trajectoryMeasure_marginal]
  exact gaussian_step a

/-- At time two, feedback uses the new law's mean. A transition frozen at the
initial population would instead produce 5/4 from this initial point. -/
example : (model.trajectoryMeasure (WassersteinOneProbability.dirac 0 0)).map
    (fun ω ↦ ω 2) = Measure.dirac (3 / 2 : ℝ) := by
  rw [model.trajectoryMeasure_marginal]
  change ((model.step (model.step (WassersteinOneProbability.dirac 0 0))).toProbabilityMeasure :
    Measure ℝ) = _
  rw [step_dirac, step_dirac]
  norm_num [WassersteinOneProbability.dirac]

example : model.transition (WassersteinOneProbability.dirac 0 0) 1 =
    Measure.dirac (5 / 4 : ℝ) := by
  rw [transition, Kernel.deterministic_apply]
  norm_num [mean, WassersteinOneProbability.dirac]

/-- Actual sampled nonlinear Gaussian-started laws converge natively weakly to
the independently computed stationary law; no invariant law is an input. -/
example (a : ℝ) :
    Tendsto (fun n ↦ (model.trajectoryMeasure (gaussian a)).toProbabilityMeasure.map
      (fun ω ↦ ω n)) atTop (𝓝 (Measure.dirac (2 : ℝ)).toProbabilityMeasure) := by
  simpa only [stationary, WassersteinOneProbability.dirac] using
    (model.trajectory_stationary_convergence strict (gaussian a)).2

private def critical : McKeanVlasovUpdate (0 : ℝ) ℝ where
  noise := (Measure.dirac 0).toProbabilityMeasure
  update μ _ := mean μ
  measurable_update _ := measurable_const
  stateLip := 0
  lawLip := 1
  edist_update_le μ ν _ _ _ := by simpa using mean_edist μ ν
  noiseMoment_lt_top := by simp [mean, WassersteinOneProbability.dirac]

private lemma critical_dirac (x : ℝ) :
    critical.lawUpdate (WassersteinOneProbability.dirac 0 x) =
      (WassersteinOneProbability.dirac 0 x).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.dirac x).bind
    (Kernel.randomMap critical.noise (critical.update (WassersteinOneProbability.dirac 0 x))) =
      Measure.dirac x
  rw [Measure.dirac_bind (Kernel.measurable _) x,
    Kernel.randomMap_apply _ (critical.measurable_update _)]
  simp [critical, mean, WassersteinOneProbability.dirac]

/-- At combined sensitivity one, original law-dependent updates may have two
distinct stationary P1 laws. Strict contraction cannot be dropped. -/
example : critical.stateLip + critical.lawLip = 1 ∧
    ∃ μ ν : WassersteinOneProbability (0 : ℝ), μ ≠ ν ∧
      critical.lawUpdate μ = μ.toProbabilityMeasure ∧
      critical.lawUpdate ν = ν.toProbabilityMeasure := by
  refine ⟨by norm_num [critical], WassersteinOneProbability.dirac 0 0,
    WassersteinOneProbability.dirac 0 1, ?_, critical_dirac 0, critical_dirac 1⟩
  intro he
  have hd := congrArg (fun μ ↦ dist (WassersteinOneProbability.dirac (0 : ℝ) 0) μ) he
  rw [dist_self, (WassersteinOneProbability.isometry_dirac (0 : ℝ)).dist_eq] at hd
  norm_num at hd

end OptimizationDynamicsTest.McKeanVlasov
