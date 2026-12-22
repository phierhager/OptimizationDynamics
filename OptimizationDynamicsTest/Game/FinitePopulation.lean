/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.FinitePopulation
import OptimizationDynamics.Game.Transport.FiniteMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual finite-population mean-field approximation regressions

A weighted two-state diagonal kernel has an explicitly computed native
mean-field law. The actual self-inclusive finite game admits a strictly
profitable unilateral deviation from its homogeneous mixed profile, with
improvement exactly `1 / (3 * N)`. Thus the approximation is not exact Nash.
The actual empirical observable has a nonzero exact mean squared error.
Zero interaction gives an actual exact Nash equilibrium.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open OptimizationDynamics.MeanFieldPopulation
open scoped ENNReal
namespace OptimizationDynamicsTest.FinitePopulation

abbrev S := Fin 2
def coord (i : S) : ℝ := i.val
local instance : MetricSpace S := Topology.IsEmbedding.comapMetricSpace coord
  ((continuous_of_discreteTopology : Continuous coord).isClosedEmbedding (by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij)).isEmbedding
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

def p (i : S) : ℝ := if i = 0 then 1 / 3 else 2 / 3
theorem hp : p ∈ simplex S := by
  constructor
  · intro i; fin_cases i <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_two]

def law : ProbabilityMeasure S := ⟨Transport.weightMeasure p,
  Transport.isProbabilityMeasure_weightMeasure hp⟩
def pureOne : ProbabilityMeasure S := ⟨Measure.dirac 1, inferInstance⟩
def kernel : C(S × S, ℝ) := ⟨fun z ↦ if z.1 = z.2 then
  (if z.1 = 0 then 2 else 1) else 0, continuous_of_discreteTopology⟩
def indicator : C(S, ℝ) := ⟨fun i ↦ if i = 0 then 1 else 0,
  continuous_of_discreteTopology⟩

theorem integral_law (f : S → ℝ) :
    (∫ i, f i ∂(law : Measure S)) = (1 / 3) * f 0 + (2 / 3) * f 1 := by
  rw [Transport.integral_eq_atomWeights]
  have ha (i : S) : Transport.atomWeights (law : Measure S) i = p i :=
    Transport.weightMeasure_real_singleton p hp.1 i
  simp only [ha, Fin.sum_univ_two]
  norm_num [p]

theorem frozen_constant (i : S) : MeasureVI.kernelField 0 kernel law i = 2 / 3 := by
  rw [MeasureVI.kernelField_apply (0 : C(S, ℝ)) kernel law i]
  rw [integral_law]
  fin_cases i <;> norm_num [kernel]

theorem law_solution : MeasureVI.IsFieldSolution (MeasureVI.kernelField 0 kernel) law := by
  intro ν
  simp only [frozen_constant, integral_const, probReal_univ, smul_eq_mul, one_mul, le_refl]

theorem correction_law : selfInteractionCorrection kernel law law = 2 / 3 := by
  rw [selfInteractionCorrection, integral_law]
  norm_num [integral_law, kernel]

theorem correction_one : selfInteractionCorrection kernel law pureOne = 1 / 3 := by
  change (∫ i, (kernel (i, i) - ∫ j, kernel (i, j) ∂(law : Measure S))
    ∂Measure.dirac (1 : S)) = _
  rw [integral_dirac]
  norm_num [integral_law, kernel]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] in
theorem homogeneous_loss (i : I) :
    (mixedGame (I := I) 0 kernel).loss i (fun _ ↦ law) =
      2 / 3 + (Fintype.card I : ℝ)⁻¹ * (2 / 3) := by
  classical
  have h := loss_deviate (I := I) 0 kernel law law i
  rw [Game.deviate_self] at h
  simpa only [frozen_constant, integral_const, probReal_univ, smul_eq_mul, one_mul,
    correction_law] using h

theorem deviation_loss (i : I) :
    (mixedGame (I := I) 0 kernel).loss i (Game.deviate (fun _ ↦ law) i pureOne) =
      2 / 3 + (Fintype.card I : ℝ)⁻¹ * (1 / 3) := by
  have h := loss_deviate (I := I) 0 kernel law pureOne i
  simpa only [frozen_constant, integral_const, probReal_univ, smul_eq_mul, one_mul,
    correction_one] using h

theorem profitable_deviation (i : I) :
    (mixedGame (I := I) 0 kernel).loss i (fun _ ↦ law) -
      (mixedGame (I := I) 0 kernel).loss i (Game.deviate (fun _ ↦ law) i pureOne) =
        1 / (3 * Fintype.card I : ℝ) := by
  rw [homogeneous_loss, deviation_loss]
  ring

example : ¬ (mixedGame (I := I) 0 kernel).IsNashEquilibrium (fun _ ↦ law) := by
  intro h
  let i : I := Classical.choice inferInstance
  have hn := h.2 i pureOne (mem_univ _)
  have hd := profitable_deviation i
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hh : 0 < 1 / (3 * Fintype.card I : ℝ) := by positivity
  linarith

example : (mixedGame (I := I) 0 kernel).IsApproxNashEquilibrium
    (4 * ‖kernel‖ / Fintype.card I) (fun _ ↦ law) := approx_nash 0 kernel law law_solution

example : (mixedGame (I := Fin 1) 0 kernel).loss 0 (fun _ ↦ law) = 4 / 3 ∧
    (mixedGame (I := Fin 1) 0 kernel).loss 0 (Game.deviate (fun _ ↦ law) 0 pureOne) = 1 := by
  norm_num [homogeneous_loss, deviation_loss]

example : (mixedGame (I := Fin 2) 0 kernel).loss 0 (fun _ ↦ law) = 1 ∧
    (mixedGame (I := Fin 2) 0 kernel).loss 0 (Game.deviate (fun _ ↦ law) 0 pureOne) = 5 / 6 := by
  norm_num [homogeneous_loss, deviation_loss]

example : (mixedGame (I := Fin 3) 0 kernel).loss 0 (fun _ ↦ law) = 8 / 9 ∧
    (mixedGame (I := Fin 3) 0 kernel).loss 0 (Game.deviate (fun _ ↦ law) 0 pureOne) = 7 / 9 := by
  norm_num [homogeneous_loss, deviation_loss]

theorem indicator_variance : variance indicator (law : Measure S) = 2 / 9 := by
  rw [variance_eq_integral indicator.continuous.measurable.aemeasurable]
  norm_num [integral_law, indicator]

example : (∫ a : I → S, ((∫ x, indicator x ∂(empirical a : Measure S)) - 1 / 3) ^ 2
    ∂profileLaw (fun _ ↦ law)) = (2 / 9 : ℝ) / Fintype.card I := by
  have h := empirical_mean_sq_error (I := I) law indicator
  rw [indicator_variance] at h
  have hm : (∫ x, indicator x ∂(law : Measure S)) = 1 / 3 := by
    norm_num [integral_law, indicator]
  rw [hm] at h
  exact h

example : Filter.Tendsto (fun n : ℕ ↦ profileLaw (fun _ : Fin (n + 1) ↦ law)
    {a | (1 / 10 : ℝ) ≤ |(∫ x, indicator x ∂(empirical a : Measure S)) - 1 / 3|})
    Filter.atTop (nhds 0) := by
  have h := empirical_deviation_tendsto_zero law indicator (ε := (1 / 10 : ℝ)) (by norm_num)
  norm_num [integral_law, indicator] at h ⊢
  exact h

example : (mixedGame (I := I) 0 (0 : C(S × S, ℝ))).IsNashEquilibrium (fun _ ↦ law) := by
  apply (Game.isApproxNashEquilibrium_zero_iff).mp
  have hμ : MeasureVI.IsFieldSolution (MeasureVI.kernelField 0 (0 : C(S × S, ℝ))) law := by
    intro ν
    simp only [MeasureVI.kernelField_apply]
    simp
  simpa using approx_nash (I := I) 0 (0 : C(S × S, ℝ)) law hμ

end OptimizationDynamicsTest.FinitePopulation
