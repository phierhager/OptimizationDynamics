/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.MeasureVI
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Independent native probability VI calculations on a real interval

The original state space is the entire interval [-1,1]. Quantification retains
all native competing probabilities. Independently computed native Dirac and
symmetric laws test moment uniqueness, different full-law solutions, a failing
VI, and a nonconstant state potential.
-/

noncomputable section
open MeasureTheory Set OptimizationDynamics.MeasureVI
open scoped ENNReal

namespace OptimizationDynamicsTest.MeasureVI
abbrev X := Set.Icc (-1 : ℝ) 1
def zeroPoint : X := ⟨0, by norm_num⟩
local instance : Nonempty X := ⟨zeroPoint⟩
def leftPoint : X := ⟨-1, by norm_num⟩
def rightPoint : X := ⟨1, by norm_num⟩
def feature : Unit → C(X, ℝ) := fun _ ↦ ⟨Subtype.val, continuous_subtype_val⟩
def zeroLaw : ProbabilityMeasure X := ⟨Measure.dirac zeroPoint, inferInstance⟩
def leftLaw : ProbabilityMeasure X := ⟨Measure.dirac leftPoint, inferInstance⟩
def rightLaw : ProbabilityMeasure X := ⟨Measure.dirac rightPoint, inferInstance⟩
def symmetricLaw : ProbabilityMeasure X := mixture leftLaw rightLaw (1/2) (by norm_num)
def mean (μ : ProbabilityMeasure X) : ℝ := ∫ x, (x : ℝ) ∂(μ : Measure X)

theorem firstVariation_zero (μ : ProbabilityMeasure X) (x : X) :
    firstVariation 0 feature μ x = mean μ * (x : ℝ) := by
  simp [firstVariation, feature, mean]

theorem integral_firstVariation_zero (μ : ProbabilityMeasure X) :
    (∫ x, firstVariation 0 feature μ x ∂(μ : Measure X)) = (mean μ)^2 := by
  rw [integral_firstVariation]
  simp [feature, mean, pow_two]

theorem solution_iff_zero_mean (μ : ProbabilityMeasure X) :
    IsSolution 0 feature μ ↔ mean μ = 0 := by
  rw [isSolution_iff_pointwise]
  constructor
  · intro h
    have hl := h leftPoint
    have hr := h rightPoint
    rw [integral_firstVariation_zero, firstVariation_zero] at hl hr
    change mean μ ^ 2 ≤ mean μ * (-1) at hl
    change mean μ ^ 2 ≤ mean μ * 1 at hr
    nlinarith [sq_nonneg (mean μ)]
  · intro h x
    rw [integral_firstVariation_zero, firstVariation_zero, h]
    norm_num

theorem mean_zeroLaw : mean zeroLaw = 0 := by
  simp [mean, zeroLaw, zeroPoint]
theorem mean_leftLaw : mean leftLaw = -1 := by
  simp [mean, leftLaw, leftPoint]
theorem mean_rightLaw : mean rightLaw = 1 := by
  simp [mean, rightLaw, rightPoint]
theorem mean_symmetricLaw : mean symmetricLaw = 0 := by
  change (∫ x, feature () x ∂(mixture leftLaw rightLaw (1/2) _ : Measure X)) = _
  rw [integral_mixture]
  norm_num [feature, leftLaw, rightLaw, leftPoint, rightPoint]

example : IsSolution 0 feature zeroLaw :=
  (solution_iff_zero_mean _).mpr mean_zeroLaw
example : IsSolution 0 feature symmetricLaw :=
  (solution_iff_zero_mean _).mpr mean_symmetricLaw
example : ¬ IsSolution 0 feature rightLaw := by
  rw [solution_iff_zero_mean, mean_rightLaw]
  norm_num

def squareFeature : C(X, ℝ) := ⟨fun x ↦ (x : ℝ)^2, continuous_subtype_val.pow 2⟩
example : zeroLaw ≠ symmetricLaw := by
  intro h
  have hs : (∫ x, squareFeature x ∂(symmetricLaw : Measure X)) = 1 := by
    rw [symmetricLaw, integral_mixture]
    norm_num [squareFeature, leftLaw, rightLaw, leftPoint, rightPoint]
  have hz : (∫ x, squareFeature x ∂(zeroLaw : Measure X)) = 0 := by
    simp [squareFeature, zeroLaw, zeroPoint]
  rw [h, hs] at hz
  norm_num at hz

def doubleWell : C(X, ℝ) := -squareFeature
theorem firstVariation_doubleWell (x : X) :
    firstVariation doubleWell feature symmetricLaw x = -(x : ℝ)^2 := by
  have hm := mean_symmetricLaw
  unfold mean at hm
  simp [firstVariation, feature, doubleWell, squareFeature, hm]

theorem symmetric_doubleWell_solution : IsSolution doubleWell feature symmetricLaw := by
  apply (isSolution_iff_pointwise _ _ _).mpr
  intro x
  have hs : (∫ y, firstVariation doubleWell feature symmetricLaw y
      ∂(symmetricLaw : Measure X)) = -1 := by
    have hv : firstVariation doubleWell feature symmetricLaw = -squareFeature := by
      ext y
      exact firstVariation_doubleWell y
    rw [hv, symmetricLaw, integral_mixture]
    norm_num [leftLaw, rightLaw, squareFeature, leftPoint, rightPoint]
  rw [hs, firstVariation_doubleWell]
  nlinarith [x.property.1, x.property.2]

theorem energy_symmetricLaw_doubleWell : energy doubleWell feature symmetricLaw = -1 := by
  have hm := mean_symmetricLaw
  unfold mean at hm
  have hv : (∫ x, doubleWell x ∂(symmetricLaw : Measure X)) = -1 := by
    rw [symmetricLaw, integral_mixture]
    norm_num [doubleWell, squareFeature, leftLaw, rightLaw, leftPoint, rightPoint]
  simp [energy, feature, hv, hm]

example : ¬ IsSolution doubleWell feature zeroLaw := by
  intro h
  have hh := (isSolution_iff_minimum doubleWell feature zeroLaw).mp h symmetricLaw
  rw [energy_symmetricLaw_doubleWell] at hh
  norm_num [energy, doubleWell, squareFeature, feature, zeroLaw, zeroPoint] at hh

example : ∃ μ : ProbabilityMeasure X, IsSolution doubleWell feature μ ∧
    mean μ = 0 ∧ energy doubleWell feature μ = -1 := by
  obtain ⟨μ, hμ, hm⟩ := exists_solution doubleWell feature
  refine ⟨μ, hμ, ?_, ?_⟩
  · have h := moments_unique doubleWell feature hμ symmetric_doubleWell_solution ()
    change mean μ = mean symmetricLaw at h
    exact h.trans mean_symmetricLaw
  · calc
      energy doubleWell feature μ = energy doubleWell feature symmetricLaw :=
        le_antisymm (hm symmetricLaw)
          ((isSolution_iff_minimum doubleWell feature symmetricLaw).mp
            symmetric_doubleWell_solution μ)
      _ = -1 := energy_symmetricLaw_doubleWell

end OptimizationDynamicsTest.MeasureVI
