/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.SchrodingerMarkov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Independent native Markov Schrödinger bridge calculations

An original positive two-state Markov reference has different prescribed initial
and final targets. Explicit Doob rows reconstruct the native optimizer, including
its interior conditional probabilities. A feasible path-law perturbation keeps
the entire endpoint joint law but strictly increases native KL. The original-data
construction is forced to produce the independently calculated native law.
-/

noncomputable section
open OptimizationDynamics OptimizationDynamics.Transport OptimizationDynamics.Transport.Schrodinger
open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal
namespace OptimizationDynamicsTest.SchrodingerBridge

abbrev S := Fin 2
abbrev Path := S × S × S
local instance : MeasurableSpace S := ⊤

def initial (_ : S) : ℝ := 1 / 2
def K (x y : S) : ℝ := if x = y then 3 / 4 else 1 / 4
def p (x : S) : ℝ := if x = 0 then 13 / 24 else 11 / 24
def q (y : S) : ℝ := if y = 0 then 2 / 3 else 1 / 3
def a (_ : S) : ℝ := 2 / 3
def b (y : S) : ℝ := if y = 0 then 2 else 1
def T (x i : S) : ℝ := if x = 0 then if i = 0 then 21 / 26 else 5 / 26
  else if i = 0 then 7 / 22 else 15 / 22
def U (i y : S) : ℝ := if i = 0 then if y = 0 then 6 / 7 else 1 / 7
  else if y = 0 then 2 / 5 else 3 / 5

theorem hInitial : initial ∈ positiveSimplex S := by
  constructor
  · intro x; norm_num [initial]
  · norm_num [initial, Fin.sum_univ_two]
theorem hK (x : S) : K x ∈ positiveSimplex S := by
  constructor
  · intro y; fin_cases x <;> fin_cases y <;> norm_num [K]
  · fin_cases x <;> norm_num [K, Fin.sum_univ_two]
theorem hp : p ∈ positiveSimplex S := by
  constructor
  · intro x; fin_cases x <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_two]
theorem hq : q ∈ positiveSimplex S := by
  constructor
  · intro y; fin_cases y <;> norm_num [q]
  · norm_num [q, Fin.sum_univ_two]
theorem hT (x : S) : T x ∈ positiveSimplex S := by
  constructor
  · intro i; fin_cases x <;> fin_cases i <;> norm_num [T]
  · fin_cases x <;> norm_num [T, Fin.sum_univ_two]
theorem hU (i : S) : U i ∈ positiveSimplex S := by
  constructor
  · intro y; fin_cases i <;> fin_cases y <;> norm_num [U]
  · fin_cases i <;> norm_num [U, Fin.sum_univ_two]

theorem computed_first : doobFirst K K b = T := by
  funext x i
  fin_cases x <;> fin_cases i <;>
    norm_num [doobFirst, backwardZero, backwardOne, K, b, T, Fin.sum_univ_two]
theorem computed_last : doobLast K b = U := by
  funext i y
  fin_cases i <;> fin_cases y <;>
    norm_num [doobLast, backwardOne, K, b, U, Fin.sum_univ_two]

def P : Measure Path := markovPathLaw (positiveSimplex_subset_simplex hInitial)
  (fun x ↦ positiveSimplex_subset_simplex (hK x))
  (fun i ↦ positiveSimplex_subset_simplex (hK i))
instance : IsProbabilityMeasure P := by unfold P; infer_instance
instance : IsProbabilityMeasure (weightMeasure p) :=
  isProbabilityMeasure_weightMeasure (positiveSimplex_subset_simplex hp)
instance : IsProbabilityMeasure (weightMeasure q) :=
  isProbabilityMeasure_weightMeasure (positiveSimplex_subset_simplex hq)
def goodWeights : Path → ℝ := pathWeights p T U
theorem good_mem : goodWeights ∈ positiveSimplex Path := pathWeights_mem_positiveSimplex hp hT hU
def R : ProbabilityMeasure Path := ⟨markovPathLaw (positiveSimplex_subset_simplex hp)
  (fun x ↦ positiveSimplex_subset_simplex (hT x))
  (fun i ↦ positiveSimplex_subset_simplex (hU i)), inferInstance⟩
theorem R_eq : (R : Measure Path) = weightMeasure goodWeights :=
  markovPathLaw_eq_weightMeasure _ _ _
theorem P_eq : P = weightMeasure (pathWeights initial K K) := markovPathLaw_eq_weightMeasure _ _ _
theorem hP (ω : Path) : 0 < atomWeights P ω := by
  rw [P_eq, atomWeights, weightMeasure_real_singleton _
    (fun v ↦ ((pathWeights_mem_positiveSimplex hInitial hK hK).1 v).le)]
  exact (pathWeights_mem_positiveSimplex hInitial hK hK).1 ω
theorem R_atom (ω : Path) : atomWeights (R : Measure Path) ω = goodWeights ω := by
  rw [R_eq, atomWeights, weightMeasure_real_singleton _ (fun v ↦ (good_mem.1 v).le)]
theorem good_tilt : goodWeights = endpointTilt a b (pathWeights initial K K) := by
  funext ω
  obtain ⟨x, i, y⟩ := ω
  fin_cases x <;> fin_cases i <;> fin_cases y <;>
    norm_num [goodWeights, endpointTilt, pathWeights, p, T, U, a, b, initial, K]
theorem good_bridge : HasEndpointWeights p q goodWeights := by
  refine ⟨positiveSimplex_subset_simplex good_mem, ?_, ?_⟩
  · intro x
    fin_cases x <;> norm_num [goodWeights, pathWeights, p, T, U, Fin.sum_univ_two]
  · intro y
    fin_cases y <;> norm_num [goodWeights, pathWeights, p, q, T, U, Fin.sum_univ_two]

theorem ends_of_weights (w : Path → ℝ) (hw : HasEndpointWeights p q w) :
    HasEndpoints (weightMeasure w) (weightMeasure p) (weightMeasure q) := by
  let := isProbabilityMeasure_weightMeasure hw.1
  apply (hasEndpoints_iff_hasEndpointWeights
    (weightMeasure w) (weightMeasure p) (weightMeasure q)).mpr
  have hwA : atomWeights (weightMeasure w) = w := funext fun v ↦
    weightMeasure_real_singleton _ hw.1.1 v
  have hpA : atomWeights (weightMeasure p) = p := funext fun x ↦
    weightMeasure_real_singleton _ (fun x ↦ (hp.1 x).le) x
  have hqA : atomWeights (weightMeasure q) = q := funext fun y ↦
    weightMeasure_real_singleton _ (fun y ↦ (hq.1 y).le) y
  simpa only [hwA, hpA, hqA] using hw
theorem R_ends : HasEndpoints (R : Measure Path) (weightMeasure p) (weightMeasure q) := by
  rw [R_eq]
  exact ends_of_weights goodWeights good_bridge
theorem R_density : (R : Measure Path) =
    P.withDensity (fun ω ↦ ENNReal.ofReal (a ω.1 * b ω.2.2)) := by
  rw [R_eq, P_eq, withDensity_endpointTilt _
    (fun ω ↦ ((pathWeights_mem_positiveSimplex hInitial hK hK).1 ω).le), good_tilt]

theorem optimality :
    (∀ Q : ProbabilityMeasure Path,
      HasEndpoints (Q : Measure Path) (weightMeasure p) (weightMeasure q) →
      klDiv (R : Measure Path) P ≤ klDiv (Q : Measure Path) P) ∧
    (∀ Q : ProbabilityMeasure Path,
      HasEndpoints (Q : Measure Path) (weightMeasure p) (weightMeasure q) →
      (klDiv (Q : Measure Path) P = klDiv (R : Measure Path) P ↔ Q = R)) := by
  have ha (x : S) : 0 < a x := by norm_num [a]
  have hb (y : S) : 0 < b y := by fin_cases y <;> norm_num [b]
  obtain ⟨_, hm, hu⟩ := endpoint_tilt_optimality P hP (weightMeasure p) (weightMeasure q)
    R a b ha hb R_ends R_density
  exact ⟨hm, hu⟩

example : atomWeights (R : Measure Path) (0, 0, 0) = 3 / 8 := by
  rw [R_atom]; norm_num [goodWeights, pathWeights, p, T, U]
example : atomWeights (R : Measure Path) (0, 1, 0) = 1 / 24 := by
  rw [R_atom]; norm_num [goodWeights, pathWeights, p, T, U]
example : atomWeights (R : Measure Path) (0, 0, 0) /
    (∑ i : S, atomWeights (R : Measure Path) (0, i, 0)) = 9 / 10 := by
  simp_rw [R_atom]
  norm_num [goodWeights, pathWeights, p, T, U, Fin.sum_univ_two]
example : atomWeights P (0, 0, 0) / (∑ i : S, atomWeights P (0, i, 0)) = 9 / 10 := by
  rw [P_eq]
  simp_rw [atomWeights, weightMeasure_real_singleton _
    (fun v ↦ ((pathWeights_mem_positiveSimplex hInitial hK hK).1 v).le)]
  norm_num [pathWeights, initial, K, Fin.sum_univ_two]

def badWeights (ω : Path) : ℝ := if ω = (0, 0, 0) then 19 / 48
  else if ω = (0, 1, 0) then 1 / 48 else goodWeights ω
theorem bad_pos (ω : Path) : 0 < badWeights ω := by
  obtain ⟨x, i, y⟩ := ω
  fin_cases x <;> fin_cases i <;> fin_cases y <;>
    norm_num [badWeights, goodWeights, pathWeights, p, T, U]
theorem bad_bridge : HasEndpointWeights p q badWeights := by
  have hl (x : S) : (∑ i, ∑ y, badWeights (x, i, y)) = p x := by
    fin_cases x <;> norm_num [badWeights, goodWeights, pathWeights, p, T, U, Fin.sum_univ_two]
  have hr (y : S) : (∑ x, ∑ i, badWeights (x, i, y)) = q y := by
    fin_cases y <;> norm_num [badWeights, goodWeights, pathWeights, p, q, T, U, Fin.sum_univ_two]
  refine ⟨⟨fun ω ↦ (bad_pos ω).le, ?_⟩, hl, hr⟩
  simp only [Fintype.sum_prod_type, hl]
  exact hp.2
def badLaw : ProbabilityMeasure Path :=
  ⟨weightMeasure badWeights, isProbabilityMeasure_weightMeasure bad_bridge.1⟩
theorem bad_ends : HasEndpoints (badLaw : Measure Path) (weightMeasure p) (weightMeasure q) :=
  ends_of_weights badWeights bad_bridge
example (x y : S) : (∑ i, badWeights (x, i, y)) = ∑ i, goodWeights (x, i, y) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [badWeights, goodWeights, pathWeights, p, T, U, Fin.sum_univ_two]

example : ¬ ∃ (ν : S → ℝ) (V W : S → S → ℝ), badWeights = pathWeights ν V W := by
  rintro ⟨ν, V, W, h⟩
  have hc : badWeights (0, 0, 0) * badWeights (1, 0, 1) =
      badWeights (0, 0, 1) * badWeights (1, 0, 0) := by
    rw [h]
    simp only [pathWeights]
    ring
  norm_num [badWeights, goodWeights, pathWeights, p, T, U] at hc

theorem bad_ne : badLaw ≠ R := by
  intro h
  have he := congrArg (fun M : ProbabilityMeasure Path ↦ atomWeights (M : Measure Path) (0, 0, 0)) h
  rw [R_atom] at he
  change (weightMeasure badWeights).real {(0, 0, 0)} = _ at he
  rw [weightMeasure_real_singleton _ (fun ω ↦ (bad_pos ω).le)] at he
  norm_num [badWeights, goodWeights, pathWeights, p, T, U] at he
example : klDiv (R : Measure Path) P < klDiv (badLaw : Measure Path) P := by
  have hm := optimality.1 badLaw bad_ends
  have hn : klDiv (badLaw : Measure Path) P ≠ klDiv (R : Measure Path) P := by
    intro h
    exact bad_ne ((optimality.2 badLaw bad_ends).mp h)
  exact lt_of_le_of_ne hm (Ne.symm hn)

def collapsedWeights (ω : Path) : ℝ := if ω.2.1 = 0 then p ω.1 * q ω.2.2 else 0

theorem collapsed_bridge : HasEndpointWeights p q collapsedWeights := by
  have hl (x : S) : (∑ i, ∑ y, collapsedWeights (x, i, y)) = p x := by
    fin_cases x <;> norm_num [collapsedWeights, p, q, Fin.sum_univ_two]
  refine ⟨⟨fun ω ↦ ?_, ?_⟩, hl, ?_⟩
  · exact ite_nonneg (mul_nonneg (hp.1 _).le (hq.1 _).le) le_rfl
  · simp only [Fintype.sum_prod_type, hl]
    exact hp.2
  · intro y
    fin_cases y <;> norm_num [collapsedWeights, p, q, Fin.sum_univ_two]

def collapsedLaw : ProbabilityMeasure Path :=
  ⟨weightMeasure collapsedWeights, isProbabilityMeasure_weightMeasure collapsed_bridge.1⟩

example : HasEndpoints (collapsedLaw : Measure Path) (weightMeasure p) (weightMeasure q) :=
  ends_of_weights collapsedWeights collapsed_bridge

example : atomWeights (collapsedLaw : Measure Path) (0, 1, 0) = 0 := by
  change (weightMeasure collapsedWeights).real {(0, 1, 0)} = 0
  rw [weightMeasure_real_singleton _ collapsed_bridge.1.1]
  norm_num [collapsedWeights]

example : klDiv (collapsedLaw : Measure Path) P ≠ ∞ := by
  rw [klDiv_eq_relativeEntropy (collapsedLaw : Measure Path) P hP]
  exact ENNReal.ofReal_ne_top

example : ∃ (b' : S → ℝ) (hF : ∀ x, doobFirst K K b' x ∈ simplex S)
    (hG : ∀ i, doobLast K b' i ∈ simplex S),
    (∀ y, 0 < b' y) ∧
      markovPathLaw (positiveSimplex_subset_simplex hp) hF hG = (R : Measure Path) := by
  obtain ⟨b', hF, hG, hb, _, _, he, _, hm, _⟩ := exists_markov_bridge hInitial hK hK hp hq
  let M : ProbabilityMeasure Path :=
    ⟨markovPathLaw (positiveSimplex_subset_simplex hp) hF hG, inferInstance⟩
  have he' : HasEndpoints (M : Measure Path) (weightMeasure p) (weightMeasure q) := he
  have hupper : klDiv (M : Measure Path) P ≤ klDiv (R : Measure Path) P := hm R R_ends
  have hlower : klDiv (R : Measure Path) P ≤ klDiv (M : Measure Path) P := optimality.1 M he'
  have heq := (optimality.2 M he').mp (le_antisymm hupper hlower)
  refine ⟨b', hF, hG, hb, ?_⟩
  exact congrArg (fun N : ProbabilityMeasure Path ↦ (N : Measure Path)) heq
end OptimizationDynamicsTest.SchrodingerBridge
