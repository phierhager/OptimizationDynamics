/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.MeasureFieldVI
import OptimizationDynamics.Game.Transport.FiniteMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Original continuous-kernel and discontinuous-field VI calculations

The original state interval is infinite. A nonsymmetric polynomial interaction
has two distinct native VI solutions and a negative monotonicity pairing.
A state-continuous field with discontinuous population dependence has no native
VI solution. A separate original two-state interaction derives strict native
measure monotonicity and identifies the constructed unique full probability law.
-/

noncomputable section
open MeasureTheory Set OptimizationDynamics OptimizationDynamics.MeasureVI
open scoped ENNReal
namespace OptimizationDynamicsTest.MeasureFieldVI

namespace Interval
abbrev X := Set.Icc (-1 : ℝ) 1
def zeroPoint : X := ⟨0, by norm_num⟩
def leftPoint : X := ⟨-1, by norm_num⟩
def rightPoint : X := ⟨1, by norm_num⟩
local instance : Nonempty X := ⟨zeroPoint⟩
def diracLaw (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
def idCost : C(X, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
def interaction : C(X × X, ℝ) :=
  ⟨fun p ↦ (p.1 : ℝ) * (p.2 : ℝ)^2 + 2 * (p.1 : ℝ)^2 * (p.2 : ℝ), by fun_prop⟩
def field := kernelField (0 : C(X, ℝ)) interaction

theorem field_dirac (a x : X) : field (diracLaw a) x = interaction (x, a) := by
  change kernelField (0 : C(X, ℝ)) interaction (diracLaw a) x = _
  rw [kernelField_apply (0 : C(X, ℝ)) interaction (diracLaw a) x]
  simp [diracLaw]

example : field (diracLaw rightPoint) leftPoint = 1 ∧
    field (diracLaw leftPoint) rightPoint = -1 := by
  norm_num [field_dirac, interaction, leftPoint, rightPoint]

theorem zero_solution : IsFieldSolution field (diracLaw zeroPoint) := by
  apply (isFieldSolution_iff_pointwise _ _).mpr
  intro x
  have hf : field (diracLaw zeroPoint) = 0 := by
    ext y
    rw [field_dirac]
    simp [interaction, zeroPoint]
  rw [hf]
  simp

theorem left_solution : IsFieldSolution field (diracLaw leftPoint) := by
  apply (isFieldSolution_iff_pointwise _ _).mpr
  intro x
  have hi : (∫ y, field (diracLaw leftPoint) y ∂(diracLaw leftPoint : Measure X)) = -3 := by
    change (∫ y, field (diracLaw leftPoint) y ∂Measure.dirac leftPoint) = _
    rw [integral_dirac]
    norm_num [field_dirac, interaction, leftPoint]
  rw [hi, field_dirac]
  have hx2 : (x : ℝ)^2 ≤ 1 := by nlinarith [x.property.1, x.property.2]
  norm_num [interaction, leftPoint]
  nlinarith [x.property.1]

example : diracLaw zeroPoint ≠ diracLaw leftPoint := by
  intro h
  have hh := congrArg (fun μ : ProbabilityMeasure X ↦ ∫ x, idCost x ∂(μ : Measure X)) h
  norm_num [diracLaw, idCost, zeroPoint, leftPoint] at hh

example :
    (∫ x, (field (diracLaw leftPoint) x - field (diracLaw zeroPoint) x)
      ∂(diracLaw leftPoint : Measure X)) -
    (∫ x, (field (diracLaw leftPoint) x - field (diracLaw zeroPoint) x)
      ∂(diracLaw zeroPoint : Measure X)) < 0 := by
  change (∫ x, (field (diracLaw leftPoint) x - field (diracLaw zeroPoint) x)
      ∂Measure.dirac leftPoint) -
    (∫ x, (field (diracLaw leftPoint) x - field (diracLaw zeroPoint) x)
      ∂Measure.dirac zeroPoint) < 0
  rw [integral_dirac, integral_dirac]
  norm_num [field_dirac, interaction, leftPoint, zeroPoint]

example : ∃ μ : ProbabilityMeasure X, IsFieldSolution field μ ∧
    ∃ x : X, field μ x ≤ field μ leftPoint ∧ field μ x ≤ field μ rightPoint := by
  obtain ⟨μ, hμ⟩ := exists_kernel_solution (0 : C(X, ℝ)) interaction
  obtain ⟨x, _, hx⟩ := field_solution_minimum_level field μ hμ
  exact ⟨μ, hμ, x, hx leftPoint, hx rightPoint⟩

def mean (μ : ProbabilityMeasure X) : ℝ := ∫ x, idCost x ∂(μ : Measure X)
def thresholdField (μ : ProbabilityMeasure X) : C(X, ℝ) :=
  if mean μ ≤ 0 then -idCost else idCost

theorem threshold_no_solution (μ : ProbabilityMeasure X) :
    ¬ IsFieldSolution thresholdField μ := by
  intro h
  by_cases hm : mean μ ≤ 0
  · have hf : thresholdField μ = -idCost := ite_eq_left hm
    have hh := h (diracLaw rightPoint)
    change (∫ x, thresholdField μ x ∂(μ : Measure X)) ≤
      ∫ x, thresholdField μ x ∂(diracLaw rightPoint : Measure X) at hh
    rw [hf] at hh
    change (∫ x, -idCost x ∂(μ : Measure X)) ≤
      ∫ x, -idCost x ∂(diracLaw rightPoint : Measure X) at hh
    rw [integral_neg, integral_neg] at hh
    have hc : -mean μ ≤ -1 := by
      simpa [mean, diracLaw, idCost, rightPoint] using hh
    linarith
  · have hf : thresholdField μ = idCost := ite_eq_right hm
    have hh := h (diracLaw leftPoint)
    change (∫ x, thresholdField μ x ∂(μ : Measure X)) ≤
      ∫ x, thresholdField μ x ∂(diracLaw leftPoint : Measure X) at hh
    rw [hf] at hh
    have hc : mean μ ≤ -1 := by
      simpa [mean, diracLaw, idCost, leftPoint] using hh
    have hp : 0 < mean μ := lt_of_not_ge hm
    linarith

example : ¬ Continuous thresholdField := by
  intro hc
  obtain ⟨μ, hμ⟩ := exists_field_solution thresholdField hc
  exact threshold_no_solution μ hμ

end Interval

namespace FiniteUniqueness
abbrev Two := Fin 2
def coord (i : Two) : ℝ := i.val
local instance : MetricSpace Two := Topology.IsEmbedding.comapMetricSpace coord
  ((continuous_of_discreteTopology : Continuous coord).isClosedEmbedding (by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij)).isEmbedding
local instance : MeasurableSpace Two := borel Two
local instance : BorelSpace Two := ⟨rfl⟩

def interaction : C(Two × Two, ℝ) :=
  ⟨fun p ↦ if p.1 = p.2 then 1 else 0, continuous_of_discreteTopology⟩
def field := kernelField (0 : C(Two, ℝ)) interaction
def atoms (μ : ProbabilityMeasure Two) := Transport.atomWeights (μ : Measure Two)

theorem field_eq_atoms (μ : ProbabilityMeasure Two) (i : Two) : field μ i = atoms μ i := by
  change kernelField (0 : C(Two, ℝ)) interaction μ i = _
  rw [kernelField_apply (0 : C(Two, ℝ)) interaction μ i]
  simp only [ContinuousMap.zero_apply, zero_add]
  rw [Transport.integral_eq_atomWeights]
  change (∑ j, atoms μ j * (if i = j then 1 else 0)) = atoms μ i
  simp

theorem atoms_injective : Function.Injective atoms := by
  intro μ ν h
  apply Subtype.ext
  calc
    (μ : Measure Two) = Transport.weightMeasure (atoms μ) :=
      (Transport.weightMeasure_atomWeights _).symm
    _ = Transport.weightMeasure (atoms ν) := congrArg Transport.weightMeasure h
    _ = (ν : Measure Two) := Transport.weightMeasure_atomWeights _

theorem pairing (μ ν ρ : ProbabilityMeasure Two) :
    (∫ i, (field μ i - field ν i) ∂(ρ : Measure Two)) =
      ∑ i, atoms ρ i * (atoms μ i - atoms ν i) := by
  rw [Transport.integral_eq_atomWeights]
  apply Finset.sum_congr rfl
  intro i _
  rw [field_eq_atoms, field_eq_atoms]
  rfl

theorem strict_pairing (μ ν : ProbabilityMeasure Two) (hne : μ ≠ ν) :
    (∫ i, (field μ i - field ν i) ∂(ν : Measure Two)) <
      ∫ i, (field μ i - field ν i) ∂(μ : Measure Two) := by
  have hw : atoms μ ≠ atoms ν := fun h ↦ hne (atoms_injective h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hg : (∫ i, (field μ i - field ν i) ∂(μ : Measure Two)) -
      (∫ i, (field μ i - field ν i) ∂(ν : Measure Two)) =
      ∑ i, (atoms μ i - atoms ν i)^2 := by
    rw [pairing, pairing]
    simp only [Fin.sum_univ_two]
    ring
  apply sub_pos.mp
  rw [hg]
  have hp : 0 < (atoms μ i - atoms ν i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
  exact hp.trans_le (Finset.single_le_sum (f := fun j ↦ (atoms μ j - atoms ν j)^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

def uniformWeights (_ : Two) : ℝ := 1/2
theorem uniform_simplex : uniformWeights ∈ simplex Two := by
  constructor
  · intro i
    norm_num [uniformWeights]
  · norm_num [uniformWeights, Fin.sum_univ_two]
def uniformLaw : ProbabilityMeasure Two :=
  ⟨Transport.weightMeasure uniformWeights,
    Transport.isProbabilityMeasure_weightMeasure uniform_simplex⟩
theorem uniform_atoms (i : Two) : atoms uniformLaw i = 1/2 :=
  Transport.weightMeasure_real_singleton uniformWeights uniform_simplex.1 i

theorem uniform_solution : IsFieldSolution field uniformLaw := by
  intro ν
  simp_rw [field_eq_atoms uniformLaw, uniform_atoms]
  simp

example : ∃ μ : ProbabilityMeasure Two, IsFieldSolution field μ ∧ μ = uniformLaw ∧
    (μ : Measure Two).real {0} = 1/2 ∧ (μ : Measure Two).real {1} = 1/2 := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_field_solution field
    (continuous_kernelField (0 : C(Two, ℝ)) interaction) strict_pairing
  have heq : μ = uniformLaw := (huniq uniformLaw uniform_solution).symm
  refine ⟨μ, hμ, heq, ?_, ?_⟩
  · rw [heq]
    exact uniform_atoms 0
  · rw [heq]
    exact uniform_atoms 1

end FiniteUniqueness
end OptimizationDynamicsTest.MeasureFieldVI
