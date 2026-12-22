/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Floor.Extended

/-! # A constructed real Wiener probability and its native natural filtration

The attributed upstream construction uses the pinned native finite-dimensional
Brownian Gaussian family, the ported Kolmogorov extension proof and the ported
Kolmogorov–Chentsov continuity proof. Its original Wiener measure is a probability
on the standard continuous-path space. Coordinate evaluation is a native
Brownian motion and a martingale in the native natural filtration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OptimizationDynamics

/-- The actual constructed continuous Brownian sample path. -/
noncomputable def brownianPath (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ brownian t ω, continuous_brownian ω⟩

/-- Native continuous-path measurability follows from the original measurable
Brownian coordinates. -/
theorem measurable_brownianPath : Measurable brownianPath :=
  ContinuousMap.measurable_iff_eval.mpr measurable_brownian

/-- The original upstream Wiener measure is the pushforward by the actual
constructed continuous Brownian path. -/
theorem wienerMeasure_eq_map_brownianPath :
    wienerMeasure = gaussianLimit.map brownianPath := by
  have hsub : Measurable (fun ω : ℝ≥0 → ℝ ↦
      (⟨fun t ↦ brownian t ω, continuous_brownian ω⟩ : {f : ℝ≥0 → ℝ // Continuous f})) :=
    (Measurable.of_eval measurable_brownian).subtype_mk
  rw [wienerMeasure, wienerMeasureAux, Measure.map_map
    (MeasurableEquiv.continuousMapToFun ℝ≥0 ℝ).symm.measurable hsub]
  rfl

/-- The constructed original Wiener measure has total mass one. -/
instance wienerMeasure_isProbabilityMeasure : IsProbabilityMeasure wienerMeasure := by
  rw [wienerMeasure_eq_map_brownianPath]
  infer_instance

/-- The full coordinate process on the original continuous-path Wiener space
has the original native Brownian projective-limit law. -/
theorem hasLaw_wiener_coordinates :
    HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ (fun t ↦ ω t)) gaussianLimit wienerMeasure where
  aemeasurable := (Measurable.of_eval ContinuousMap.measurable_eval).aemeasurable
  map_eq := by
    rw [wienerMeasure_eq_map_brownianPath, Measure.map_map
      (Measurable.of_eval ContinuousMap.measurable_eval) measurable_brownianPath]
    exact hasLaw_brownian.map_eq

/-- Coordinate evaluation on the constructed original Wiener probability is
a native real Brownian motion. Every point of the source is a continuous path. -/
theorem isBrownianReal_wienerMeasure :
    IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) wienerMeasure where
  toIsPreBrownianReal := hasLaw_wiener_coordinates.IsPreBrownianReal
  cont := .of_forall fun ω ↦ ω.continuous

/-- The original Brownian finite-dimensional laws uniquely determine the
constructed continuous-path Wiener measure, using the native evaluation sigma
algebra rather than measurability of the set of continuous functions in the
uncountable product space. -/
theorem wienerMeasure_unique (P : Measure C(ℝ≥0, ℝ))
    (hP : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) P) : P = wienerMeasure := by
  let e (ω : C(ℝ≥0, ℝ)) : ℝ≥0 → ℝ := fun t ↦ ω t
  have he : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  have hmap : P.map e = wienerMeasure.map e :=
    (hP.hasLaw_gaussianLimit he.aemeasurable).map_eq.trans hasLaw_wiener_coordinates.map_eq.symm
  have hσ : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_process_pi]
  ext A hA
  change (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)).MeasurableSet' A at hA
  rw [hσ] at hA
  obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  calc
    _ = P.map e A' := (Measure.map_apply he hA').symm
    _ = wienerMeasure.map e A' := congrArg (fun μ ↦ μ A') hmap
    _ = _ := Measure.map_apply he hA'

/-- The native natural filtration of coordinate evaluation on the original
continuous-path space. -/
noncomputable def wienerFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
  Filtration.natural (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t)
    (fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable)

/-- Original Brownian increment independence gives the native martingale
property for the actual Wiener coordinates in their natural filtration. -/
theorem wiener_coordinates_martingale :
    Martingale (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) wienerFiltration wienerMeasure := by
  let : IsFilteredPreBrownian (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) wienerFiltration wienerMeasure :=
    isBrownianReal_wienerMeasure.toIsPreBrownianReal.isFilteredPreBrownian
      ContinuousMap.measurable_eval
  exact IsPreBrownianReal.isMartingale _ _ _

/-- **Constructed unique real Brownian probability on continuous-path space.**
The actual Wiener probability gives native Brownian finite-dimensional laws
and the native natural-filtration martingale property, without a supplied
process, probability law or continuity certificate. This differs from
[brownian2026] by reusing the pinned native finite-dimensional Gaussian family
and proving the probability and filtration interfaces for the original Wiener
path measure after porting only the missing extension and continuity proofs. -/
@[main_result,
  cite brownian2026 "Constructed Brownian motion and Wiener measure" (relation := adapted)]
theorem existsUnique_wiener_measure :
    ∃! P : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) (P : Measure C(ℝ≥0, ℝ)) ∧
        Martingale (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) wienerFiltration (P : Measure C(ℝ≥0, ℝ)) := by
  refine ⟨⟨wienerMeasure, inferInstance⟩,
    ⟨isBrownianReal_wienerMeasure, wiener_coordinates_martingale⟩, ?_⟩
  intro P hP
  apply Subtype.ext
  exact wienerMeasure_unique (P : Measure C(ℝ≥0, ℝ)) hP.1

end OptimizationDynamics
