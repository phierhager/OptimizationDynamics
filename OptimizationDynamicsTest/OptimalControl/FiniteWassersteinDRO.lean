/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.Robust
import OptimizationDynamics.Game.Transport.FiniteMeasure
import OptimizationDynamics.Foundations.Probability.Wasserstein.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Original two-point Wasserstein robust calculations

Explicit native laws and transport matrices give exact distances for moving
mass on the original two-point metric space. The checks include a Dirac source
with a zero atom, a nonuniform source, original-law comparison bounds and the
radius-zero singleton ball. Applying constructed strong duality recovers the
actual worst-case value 1/4 and forces the selected multiplier to be 1.
-/

noncomputable section
open MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.Transport
open scoped ENNReal
namespace OptimizationDynamicsTest.FiniteWassersteinDRO

abbrev Two := Fin 2
def coord (i : Two) : ℝ := i.val
local instance : MetricSpace Two := MetricSpace.induced coord (by
  intro i j hij
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at hij
  exact_mod_cast hij) inferInstance
local instance : MeasurableSpace Two := borel Two
local instance : BorelSpace Two := ⟨rfl⟩

theorem dist_eq (i j : Two) : dist i j = |coord i - coord j| := rfl

def prob (t : ℝ) (i : Two) : ℝ := if i = 0 then 1 - t else t
theorem prob_mem {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : prob t ∈ simplex Two := by
  constructor
  · intro i
    fin_cases i <;> simp [prob] <;> linarith
  · simp [prob, Fin.sum_univ_two]

def law (t : ℝ) : Measure Two := Transport.weightMeasure (prob t)

theorem law_zero_dirac : law 0 = Measure.dirac 0 := by
  simp [law, Transport.weightMeasure, prob, Fin.sum_univ_two]

theorem law_probability {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : IsProbabilityMeasure (law t) :=
  isProbabilityMeasure_weightMeasure (prob_mem ht ht1)

theorem law_mean {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (∫ i, coord i ∂law t) = t := by
  have hp := prob_mem ht ht1
  let := law_probability ht ht1
  rw [integral_eq_atomWeights]
  change (∑ i, (Transport.weightMeasure (prob t)).real {i} * coord i) = t
  simp_rw [weightMeasure_real_singleton _ hp.1]
  norm_num [prob, coord, Fin.sum_univ_two]

def plan (t r : ℝ) (i j : Two) : ℝ :=
  if i = 0 then if j = 0 then 1 - t - r else r else if j = 0 then 0 else t

theorem plan_coupling {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t + r ≤ 1) :
    Transport.IsCoupling (prob t) (prob (t + r)) (plan t r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [plan] <;> linarith
  · intro i
    fin_cases i <;> simp [plan, prob, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> simp [plan, prob, Fin.sum_univ_two] <;> ring

theorem plan_cost (t r : ℝ) :
    Transport.transportCost (fun i j ↦ dist i j) (plan t r) = r := by
  simp [Transport.transportCost, Fin.sum_univ_two, dist_eq, coord, plan]

theorem law_bound {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t + r ≤ 1) :
    wassersteinOneEDist (law t) (law (t + r)) ≤ ENNReal.ofReal r := by
  have h := (plan_coupling ht hr htr).wassersteinOneEDist_le
  rwa [plan_cost] at h

theorem potential : ∀ i j : Two, coord j - 1 * dist i j ≤ coord i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [dist_eq, coord]

theorem every_law_upper {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (ht1 : t ≤ 1)
    (η : ProbabilityMeasure Two)
    (hη : wassersteinOneEDist (law t) η ≤ ENNReal.ofReal r) :
    (∫ i, coord i ∂(η : Measure Two)) ≤ t + r := by
  let := law_probability ht ht1
  have h := wasserstein_robust_weak_duality (law t) η hr (by norm_num : (0 : ℝ) ≤ 1) hη potential
  rw [law_mean ht ht1] at h
  linarith

theorem actual_distance {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t + r ≤ 1) :
    wassersteinOneEDist (law t) (law (t + r)) = ENNReal.ofReal r := by
  have ht1 : t ≤ 1 := by linarith
  have htr0 : 0 ≤ t + r := add_nonneg ht hr
  let := law_probability ht ht1
  let := law_probability htr0 htr
  let ν : ProbabilityMeasure Two := ⟨law (t + r), inferInstance⟩
  have hu := law_bound ht hr htr
  have hfinite : wassersteinOneEDist (law t) (law (t + r)) ≠ ∞ := ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top hu
  have hb : wassersteinOneEDist (law t) ν ≤
      ENNReal.ofReal (wassersteinOneEDist (law t) (law (t + r))).toReal := by
    rw [ENNReal.ofReal_toReal hfinite]
    exact le_rfl
  have h := every_law_upper ht ENNReal.toReal_nonneg ht1 ν hb
  change (∫ i, coord i ∂law (t + r)) ≤ t + _ at h
  rw [law_mean htr0 htr] at h
  apply le_antisymm hu
  calc
    ENNReal.ofReal r ≤ ENNReal.ofReal (wassersteinOneEDist (law t) (law (t + r))).toReal :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := ENNReal.ofReal_toReal hfinite

example : wassersteinOneEDist (law 0) (law (1 / 4)) = ENNReal.ofReal (1 / 4) := by
  simpa using actual_distance (t := 0) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)

example : wassersteinOneEDist (law (1 / 4)) (law (1 / 2)) = ENNReal.ofReal (1 / 4) := by
  convert actual_distance (t := 1 / 4) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

theorem selected_multiplier :
    ∃ (ν : ProbabilityMeasure Two) (ℓ : ℝ) (v : Two → ℝ),
      wassersteinOneEDist (law 0) ν ≤ ENNReal.ofReal (1 / 4) ∧
      (∫ i, coord i ∂(ν : Measure Two)) = 1 / 4 ∧ ℓ = 1 ∧
      (∀ i j, coord j - ℓ * dist i j ≤ v i) ∧
      (∫ i, coord i ∂(ν : Measure Two)) = ℓ * (1 / 4) + ∫ i, v i ∂law 0 := by
  let := law_probability (t := 0) (by norm_num) (by norm_num)
  obtain ⟨ν, ℓ, v, hb, hℓ, hv, _, he, _, hmax, _⟩ :=
    exists_wasserstein_robust_primal_dual (law 0) coord (ρ := 1 / 4) (by norm_num)
  have hu := every_law_upper (t := 0) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) ν hb
  let := law_probability (t := 1 / 4) (by norm_num) (by norm_num)
  let η : ProbabilityMeasure Two := ⟨law (1 / 4), inferInstance⟩
  have hη : wassersteinOneEDist (law 0) η ≤ ENNReal.ofReal (1 / 4) := by
    change wassersteinOneEDist (law 0) (law (1 / 4)) ≤ _
    simpa using law_bound (t := 0) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hl := hmax η hη
  change (∫ i, coord i ∂law (1 / 4)) ≤ _ at hl
  rw [law_mean (by norm_num) (by norm_num)] at hl
  have hvalue : (∫ i, coord i ∂(ν : Measure Two)) = 1 / 4 := by linarith
  have hv0 : (∫ i, v i ∂law 0) = v 0 := by
    rw [integral_eq_atomWeights]
    change (∑ i, (Transport.weightMeasure (prob 0)).real {i} * v i) = v 0
    simp_rw [weightMeasure_real_singleton _ (prob_mem (t := 0) (by norm_num) (by norm_num)).1]
    norm_num [prob, Fin.sum_univ_two]
  have h00 := hv 0 0
  have h01 := hv 0 1
  norm_num [dist_eq, coord] at h00 h01
  have hℓ1 : ℓ = 1 := by rw [hvalue, hv0] at he; linarith
  exact ⟨ν, ℓ, v, hb, hvalue, hℓ1, hv, he⟩

theorem zero_radius_unique (η : ProbabilityMeasure Two)
    (hη : wassersteinOneEDist (law 0) η ≤ ENNReal.ofReal 0) :
    (η : Measure Two) = law 0 := by
  let := law_probability (t := 0) (by norm_num) (by norm_num)
  have he : wassersteinOneEDist (law 0) η = 0 := by simpa using hη
  exact (wassersteinOneEDist_eq_zero_iff.mp he).symm

example : ∃ (ν : ProbabilityMeasure Two) (ℓ : ℝ) (v : Two → ℝ),
    (ν : Measure Two) = law 0 ∧ 1 ≤ ℓ ∧
      (∫ i, coord i ∂(ν : Measure Two)) = 0 ∧
      (∀ i j, coord j - ℓ * dist i j ≤ v i) := by
  let := law_probability (t := 0) (by norm_num) (by norm_num)
  obtain ⟨ν, ℓ, v, hb, _, hv, _, he, _⟩ :=
    exists_wasserstein_robust_primal_dual (law 0) coord (ρ := 0) le_rfl
  have hν := zero_radius_unique ν hb
  have hf : (∫ i, coord i ∂(ν : Measure Two)) = 0 := by
    rw [hν, law_mean (by norm_num) (by norm_num)]
  have hv0 : (∫ i, v i ∂law 0) = v 0 := by simp [law_zero_dirac]
  have h01 := hv 0 1
  norm_num [dist_eq, coord] at h01
  rw [hf, hv0] at he
  refine ⟨ν, ℓ, v, hν, ?_, hf, hv⟩
  linarith
end OptimizationDynamicsTest.FiniteWassersteinDRO
