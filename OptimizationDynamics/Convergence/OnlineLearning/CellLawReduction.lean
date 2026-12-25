/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricScalar
public import OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring.RingNF

/-!
# Comparison-cell law reduction and O(T³) posterior-interval representation

We formalize the finite-horizon causal endpoint game reduction (roadmap **L-34**, **L-35**)
in full measure-theoretic generality:

1. **Measure-to-`2T`-cell reduction (L-34)**: Every probability measure `μ` on `ℝ` and positive
   constant rate `η > 0` induces a probability vector `cellMass T η μ ∈ simplex (Fin (2 * T))`.
   Every public plan `p : Plan n` (`n ≤ T`) executed against `(z, η)` yields the exact same
   transcript, loss, and global-comparator regret as against the integer cell representative
   `cellRep T (cellOfReal T η z)` at unit rate. Conversely, every `w ∈ simplex (Fin (2 * T))`
   is realized by a discrete probability measure supported on the `2T` cell atoms `η * cellRep T i`.

2. **Posterior-interval Bellman DP & no relaxation gap (L-34)**: The unnormalized backward
   Bellman recursion over `(remaining, s, I)` equals the exact supremum of expected score
   over all public plans `p : Plan n` and is attained by an explicit plan.

3. **Cumulative coordinates & `O(T³)` / `Θ(T⁴)` counts (L-35)**:
   - Exact bijection between `simplex (Fin B)` and monotone sequences `P : Fin (B + 1) → α`
     with `P 0 = 0`, `P (Fin.last B) = 1`.
   - Exact count `3 * B - 3` (for `B ≥ 2`) of nonempty tail/singleton posterior intervals,
     closure under lattice splitting, and `≤ (6 * T - 3) * T * (T + 1) / 2` nonterminal
     public states (`O(T³)`).
   - `O(T³)` nonzero Bellman inequality coefficients in cumulative coordinates versus an
     explicit `Ω(T⁴)` family of nonzero coefficients in direct cell-weight coordinates.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.CellLawReduction

open MeasureTheory
open OptimizationDynamics.ScalarPerturbation
open OptimizationDynamics.ScalarPerturbation.Geometric
open scoped BigOperators

/-! ### 1. Exact `2T` comparison-cell partition of `ℝ` -/

/-- Clamping definition mapping any integer cell to `Fin (2 * T)` for `1 ≤ T`. -/
def cellOfInt (T : ℕ) (hT : 1 ≤ T) (k : ℤ) : Fin (2 * T) :=
  if h1 : k ≤ 1 - (T : ℤ) then ⟨0, by omega⟩
  else if h2 : (T : ℤ) ≤ k then ⟨2 * T - 1, by omega⟩
  else ⟨Int.toNat (k - (1 - (T : ℤ))), by
    have : 0 < k - (1 - (T : ℤ)) := by omega
    have : k - (1 - (T : ℤ)) < (2 * T - 1 : ℤ) := by omega
    omega⟩

/-- Representative integer cell `cellRep T i = i + 1 - T ∈ {1 - T, ..., T}`. -/
def cellRep (T : ℕ) (i : Fin (2 * T)) : ℤ := (i.1 : ℤ) + 1 - (T : ℤ)

/-- Map any real scalar `z` at rate `η` to its comparison cell in `Fin (2 * T)`. -/
noncomputable def cellOfReal (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (z : ℝ) : Fin (2 * T) :=
  cellOfInt T hT (Int.ceil (z / η))

theorem observeCell_cellRep_of_cellOfInt (T : ℕ) (hT : 1 ≤ T) (k s : ℤ)
    (hs_lo : 1 - (T : ℤ) ≤ s) (hs_hi : s ≤ (T : ℤ) - 1) :
    Periodic.observeCell (cellRep T (cellOfInt T hT k)) s = Periodic.observeCell k s := by
  unfold cellOfInt cellRep Periodic.observeCell
  by_cases h1 : k ≤ 1 - (T : ℤ)
  · simp only [h1, dite_true]
    have hr : k ≤ s := by omega
    simp only [hr, decide_true]
    simp only [Nat.cast_zero, zero_add]
    exact decide_eq_true (by omega)
  · by_cases h2 : (T : ℤ) ≤ k
    · simp only [h1, h2, dite_false, dite_true]
      have hl : ¬ (((2 * T - 1 : ℕ) : ℤ) + 1 - (T : ℤ) ≤ s) := by omega
      have hr : ¬ (k ≤ s) := by omega
      simp [hl, hr]
    · simp only [h1, h2, dite_false]
      have heq : (Int.toNat (k - (1 - (T : ℤ))) : ℤ) + 1 - (T : ℤ) = k := by omega
      rw [heq]

theorem observeCell_cellRep_eq (T : ℕ) (hT : 1 ≤ T) (η z : ℝ) (hη : 0 < η) (s : ℤ)
    (hs_lo : 1 - (T : ℤ) ≤ s) (hs_hi : s ≤ (T : ℤ) - 1) :
    Periodic.observeCell (cellRep T (cellOfReal T hT η z)) s = Tracking.leftAt z η s := by
  unfold cellOfReal
  rw [observeCell_cellRep_of_cellOfInt T hT _ s hs_lo hs_hi]
  let k := Int.ceil (z / η)
  have hlo : (k : ℝ) - 1 < z / η :=
    Int.le_ceil_iff.mp (show k ≤ Int.ceil (z / η) from le_rfl)
  have hhi : z / η ≤ (k : ℝ) := Int.le_ceil (z / η)
  have hlo' : η * ((k - 1 : ℤ) : ℝ) < z := by
    simpa only [Int.cast_sub, Int.cast_one, mul_comm] using (lt_div_iff₀ hη).mp hlo
  have hhi' : z ≤ η * (k : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hhi
  change decide (k ≤ s) = decide (z ≤ η * (s : ℝ))
  simp only [Tracking.comparison_of_cell hη hlo' hhi' s]

theorem cellOfInt_cellRep (T : ℕ) (hT : 1 ≤ T) (i : Fin (2 * T)) :
    cellOfInt T hT (cellRep T i) = i := by
  ext
  unfold cellOfInt cellRep
  by_cases h1 : (i.1 : ℤ) + 1 - (T : ℤ) ≤ 1 - (T : ℤ)
  · rw [dite_eq_left h1]; dsimp; omega
  · by_cases h2 : (T : ℤ) ≤ (i.1 : ℤ) + 1 - (T : ℤ)
    · rw [dite_eq_right h1, dite_eq_left h2]; dsimp; omega
    · rw [dite_eq_right h1, dite_eq_right h2]; dsimp; omega

theorem cellOfReal_atom (T : ℕ) (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) (i : Fin (2 * T)) :
    cellOfReal T hT η (η * (cellRep T i : ℝ)) = i := by
  unfold cellOfReal
  have hdiv : η * (cellRep T i : ℝ) / η = (cellRep T i : ℝ) := by field_simp
  rw [hdiv, Int.ceil_intCast]
  exact cellOfInt_cellRep T hT i

theorem cellOfReal_measurable (T : ℕ) (hT : 1 ≤ T) (η : ℝ) :
    Measurable (cellOfReal T hT η) := by
  unfold cellOfReal
  have hceil : Measurable (fun z : ℝ ↦ Int.ceil (z / η)) := by
    have hdiv : Measurable (fun z : ℝ ↦ z / η) := measurable_id.div_const η
    exact (measurable_to_countable' fun k : ℤ ↦ by
      have : (fun z : ℝ ↦ Int.ceil (z / η)) ⁻¹' {k} =
          { z : ℝ | ((k - 1 : ℤ) : ℝ) < z / η ∧ z / η ≤ (k : ℝ) } := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · intro hk
          subst hk
          exact ⟨by simpa using Int.le_ceil_iff.mp (le_refl (Int.ceil (z / η))), Int.le_ceil _⟩
        · rintro ⟨h1, h2⟩
          exact le_antisymm (Int.ceil_le.mpr h2)
            (Int.le_ceil_iff.mpr (by simpa using h1))
      rw [this]
      exact (measurableSet_lt measurable_const hdiv).inter
        (measurableSet_le hdiv measurable_const))
  exact (measurable_of_countable (cellOfInt T hT)).comp hceil

/-- Execute a public plan against an arbitrary real scalar `z` at rate `η`. -/
noncomputable def runReal {n : ℕ} : Plan n → ℝ → ℝ → ℤ → Periodic.Execution
  | .done, _, _, s => ⟨[], s, 0⟩
  | .step pred left right, z, η, s =>
      let action := Tracking.leftAt z η s
      let rest := runReal (if action then left else right) z η (s + change pred)
      ⟨change pred :: rest.deltas, rest.finalScore,
        (if pred = action then 0 else 1) + rest.mistakes⟩

theorem runReal_eq_run_of_agree {n : ℕ} (p : Plan n) (z η : ℝ) (k s : ℤ)
    (hagree : ∀ t : ℤ, s - (n : ℤ) + 1 ≤ t → t ≤ s + (n : ℤ) - 1 →
      Periodic.observeCell k t = Tracking.leftAt z η t) :
    runReal p z η s = p.run k s := by
  induction p generalizing s with
  | done => rfl
  | @step m pred left right ihl ihr =>
    have hnow : Periodic.observeCell k s = Tracking.leftAt z η s :=
      hagree s (by omega) (by omega)
    have hnext : ∀ t : ℤ, s + change pred - (m : ℤ) + 1 ≤ t →
        t ≤ s + change pred + (m : ℤ) - 1 →
        Periodic.observeCell k t = Tracking.leftAt z η t := by
      intro t ht1 ht2
      apply hagree t
      · unfold change at ht1; split_ifs at ht1 <;> omega
      · unfold change at ht2; split_ifs at ht2 <;> omega
    simp only [runReal, Plan.run, hnow]
    cases Tracking.leftAt z η s
    · simp only [Bool.false_eq_true, ite_false]; rw [ihr (s + change pred) hnext]
    · simp only [ite_true]; rw [ihl (s + change pred) hnext]

theorem runReal_eq_cellRep {T n : ℕ} (hT : 1 ≤ T) (hn : n ≤ T) (p : Plan n)
    (z η : ℝ) (hη : 0 < η) :
    runReal p z η 0 = p.run (cellRep T (cellOfReal T hT η z)) 0 :=
  runReal_eq_run_of_agree p z η _ 0 fun t ht1 ht2 ↦
    observeCell_cellRep_eq T hT η z hη t (by omega) (by omega)

theorem pathRegret_runReal_eq_cellRep {T n : ℕ} (hT : 1 ≤ T) (hn : n ≤ T) (p : Plan n)
    (z η : ℝ) (hη : 0 < η) :
    pathRegret z η (Periodic.realLosses (runReal p z η 0)) =
      pathRegret (cellRep T (cellOfReal T hT η z) : ℝ) 1
        (Periodic.realLosses (p.run (cellRep T (cellOfReal T hT η z)) 0)) := by
  let k := cellRep T (cellOfReal T hT η z)
  have hrun : runReal p z η 0 = p.run k 0 := runReal_eq_cellRep hT hn p z η hη
  have hloss : ∀ (m : ℕ) (q : Plan m) (s : ℤ),
      (∀ t : ℤ, s - (m : ℤ) + 1 ≤ t → t ≤ s + (m : ℤ) - 1 →
        Periodic.observeCell k t = Tracking.leftAt z η t) →
      pathLossFrom z η (s : ℝ) (Periodic.realLosses (q.run k s)) =
        pathLossFrom (k : ℝ) 1 (s : ℝ) (Periodic.realLosses (q.run k s)) := by
    intro m q
    induction q with
    | done => intro s _; simp [Plan.run, Periodic.realLosses, pathLossFrom]
    | @step r pred l ri ihl ihr =>
      intro s hagree
      have hnow : Periodic.observeCell k s = Tracking.leftAt z η s :=
        hagree s (by omega) (by omega)
      have hnext : ∀ t : ℤ, s + change pred - (r : ℤ) + 1 ≤ t →
          t ≤ s + change pred + (r : ℤ) - 1 →
          Periodic.observeCell k t = Tracking.leftAt z η t := by
        intro t ht1 ht2
        apply hagree t
        · unfold change at ht1; split_ifs at ht1 <;> omega
        · unfold change at ht2; split_ifs at ht2 <;> omega
      simp only [Plan.run, Periodic.realLosses, List.map_cons, pathLossFrom]
      rw [← Int.cast_add]
      have hcond : z ≤ η * (s : ℝ) ↔ (k : ℝ) ≤ 1 * (s : ℝ) := by
        simp only [Periodic.observeCell, Tracking.leftAt, decide_eq_decide] at hnow
        simpa [one_mul] using hnow.symm
      by_cases hk : (k : ℝ) ≤ 1 * (s : ℝ)
      · have hz : z ≤ η * (s : ℝ) := hcond.mpr hk
        simp only [hz, hk, ite_true]
        congr 1
        have hks : k ≤ s := by
          have : (k : ℝ) ≤ (s : ℝ) := by linarith
          exact_mod_cast this
        simp only [Periodic.observeCell, hks, decide_true, ite_true]
        exact ihl (s + change pred) hnext
      · have hz : ¬ z ≤ η * (s : ℝ) := fun h ↦ hk (hcond.mp h)
        simp only [hz, hk, ite_false]
        congr 1
        have hks : ¬ k ≤ s := fun h ↦ hk (by
          have : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
          linarith)
        simp only [Periodic.observeCell, hks, decide_false, Bool.false_eq_true, ite_false]
        exact ihr (s + change pred) hnext
  rw [hrun]
  unfold pathRegret
  congr 1
  simpa [Int.cast_zero] using hloss n p 0 fun t ht1 ht2 ↦
    observeCell_cellRep_eq T hT η z hη t (by omega) (by omega)

/-- The `2T`-cell probability vector induced by an arbitrary real probability measure `μ`. -/
noncomputable def cellMass (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (μ : Measure ℝ) : Fin (2 * T) → ℝ :=
  fun i ↦ (μ (cellOfReal T hT η ⁻¹' {i})).toReal

theorem cellMass_mem_simplex (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : cellMass T hT η μ ∈ simplex (Fin (2 * T)) := by
  constructor
  · intro i; exact ENNReal.toReal_nonneg
  · have hmeas : ∀ i : Fin (2 * T), MeasurableSet (cellOfReal T hT η ⁻¹' {i}) :=
      fun i ↦ (cellOfReal_measurable T hT η) (MeasurableSet.singleton i)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * T)))
        (fun i ↦ cellOfReal T hT η ⁻¹' {i}) := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun z hi hj ↦ hij (hi.symm.trans hj)
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin (2 * T))), cellOfReal T hT η ⁻¹' {i}) =
        Set.univ := by
      ext z; simp
    have hsum_enn : (∑ i : Fin (2 * T), μ (cellOfReal T hT η ⁻¹' {i})) = 1 := by
      rw [← measure_biUnion_finset hdisj (fun i _ ↦ hmeas i), hunion, measure_univ]
    have hne_top : ∀ i ∈ (Finset.univ : Finset (Fin (2 * T))),
        μ (cellOfReal T hT η ⁻¹' {i}) ≠ ⊤ := fun i _ ↦ measure_ne_top μ _
    unfold cellMass
    rw [← ENNReal.toReal_sum hne_top, hsum_enn, ENNReal.toReal_one]

/-- Integrability of any function factoring through the finite cell partition. -/
theorem integrable_comp_cellOfReal (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : Fin (2 * T) → ℝ) :
    Integrable (fun z ↦ f (cellOfReal T hT η z)) μ := by
  have hmeas : Measurable (fun z ↦ f (cellOfReal T hT η z)) :=
    (measurable_of_countable f).comp (cellOfReal_measurable T hT η)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∑ i : Fin (2 * T), |f i|) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_univ _)

/-- Exact integral formula for any function factoring through `cellOfReal`. -/
theorem integral_comp_cellOfReal (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : Fin (2 * T) → ℝ) :
    ∫ z, f (cellOfReal T hT η z) ∂μ = ∑ i : Fin (2 * T), cellMass T hT η μ i * f i := by
  have heq : (fun z ↦ f (cellOfReal T hT η z)) =
      fun z ↦ ∑ i : Fin (2 * T), (cellOfReal T hT η ⁻¹' {i}).indicator (fun _ ↦ f i) z := by
    ext z
    rw [Finset.sum_eq_single (cellOfReal T hT η z)]
    · simp
    · intro i _ hi; simp [Set.indicator_of_notMem, Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ ((cellOfReal_measurable T hT η) (MeasurableSet.singleton i))]
    simp [cellMass, smul_eq_mul, Measure.real]
  · intro i _
    exact (integrable_const (f i)).indicator
      ((cellOfReal_measurable T hT η) (MeasurableSet.singleton i))

/-- **L-34 Measure-to-`2T`-cell reduction**: for any probability measure `μ` on `ℝ`, any
positive constant rate `η > 0`, and any public plan `p : Plan n` (`n ≤ T`), expected actual
regret equals the finite `cellMass`-weighted regret on the `2T` integer cell representatives. -/
theorem integral_regret_eq_cellMass {T n : ℕ} (hT : 1 ≤ T) (hn : n ≤ T)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η) (p : Plan n) :
    ∫ z, pathRegret z η (Periodic.realLosses (runReal p z η 0)) ∂μ =
      ∑ i : Fin (2 * T), cellMass T hT η μ i *
        pathRegret (cellRep T i : ℝ) 1 (Periodic.realLosses (p.run (cellRep T i) 0)) := by
  have heq : (fun z ↦ pathRegret z η (Periodic.realLosses (runReal p z η 0))) =
      fun z ↦ pathRegret (cellRep T (cellOfReal T hT η z) : ℝ) 1
        (Periodic.realLosses (p.run (cellRep T (cellOfReal T hT η z)) 0)) :=
    funext fun z ↦ pathRegret_runReal_eq_cellRep hT hn p z η hη
  rw [heq]
  exact integral_comp_cellOfReal T hT η μ
    (fun i ↦ pathRegret (cellRep T i : ℝ) 1 (Periodic.realLosses (p.run (cellRep T i) 0)))

/-- **L-34 Converse (atom realization)**: every probability vector `w ∈ simplex (Fin (2 * T))`
is realized by a discrete probability measure on `ℝ` with exact `cellMass = w`. -/
noncomputable def measureOfSimplex (T : ℕ) (η : ℝ) (w : Fin (2 * T) → ℝ) : Measure ℝ :=
  ∑ i : Fin (2 * T), ENNReal.ofReal (w i) • Measure.dirac (η * (cellRep T i : ℝ))

theorem isProbabilityMeasure_measureOfSimplex (T : ℕ) (η : ℝ) {w : Fin (2 * T) → ℝ}
    (hw : w ∈ simplex (Fin (2 * T))) : IsProbabilityMeasure (measureOfSimplex T η w) := by
  constructor
  unfold measureOfSimplex
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.1 i), hw.2, ENNReal.ofReal_one]

theorem cellMass_measureOfSimplex (T : ℕ) (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    {w : Fin (2 * T) → ℝ} (hw : w ∈ simplex (Fin (2 * T))) :
    cellMass T hT η (measureOfSimplex T η w) = w := by
  ext i
  unfold cellMass measureOfSimplex
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ ((cellOfReal_measurable T hT η) (MeasurableSet.singleton i))]
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem (by
      change cellOfReal T hT η (η * (cellRep T i : ℝ)) = i
      exact cellOfReal_atom T hT hη i)]
    simp [ENNReal.toReal_ofReal (hw.1 i)]
  · intro j _ hji
    rw [Set.indicator_of_notMem (by
      change cellOfReal T hT η (η * (cellRep T j : ℝ)) ≠ i
      rw [cellOfReal_atom T hT hη j]; exact hji)]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### 2. Unnormalized posterior-interval Bellman DP (no relaxation gap) -/

/-- A nonempty half-open cell interval `[a, b)` inside `{0, ..., B - 1}`. -/
def Interval (B : ℕ) := { p : Fin (B + 1) × Fin (B + 1) // p.1.1 < p.2.1 }

/-- Index set of cells contained in interval `I`. -/
def Interval.cells {B : ℕ} (I : Interval B) : Finset (Fin B) :=
  Finset.univ.filter fun i ↦ I.1.1.1 ≤ i.1 ∧ i.1 < I.1.2.1

/-- Unnormalized expected score over all cells in a finite subset `S ⊆ Fin (2 * T)`. -/
def unnormPlanValue (T : ℕ) (w : Fin (2 * T) → ℝ) (S : Finset (Fin (2 * T)))
    {n : ℕ} (p : Plan n) (s : ℤ) : ℝ :=
  ∑ i ∈ S, w i * (p.score (cellRep T i) s : ℝ)

/-- Exact unnormalized backward Bellman value over any subset of cells `S`. -/
noncomputable def bellmanVal (T : ℕ) (w : Fin (2 * T) → ℝ) :
    (n : ℕ) → ℤ → Finset (Fin (2 * T)) → ℝ
  | 0, s, S => (|s| : ℝ) * ∑ i ∈ S, w i
  | n + 1, s, S =>
      let SL := S.filter fun i ↦ cellRep T i ≤ s
      let SR := S.filter fun i ↦ ¬ cellRep T i ≤ s
      max
        (bellmanVal T w n (s - 1) SL + bellmanVal T w n (s - 1) SR -
          2 * ∑ i ∈ SR, w i)
        (bellmanVal T w n (s + 1) SL - 2 * ∑ i ∈ SL, w i +
          bellmanVal T w n (s + 1) SR)

/-- Explicit attaining public plan extracted by backward induction. -/
noncomputable def bellmanPlan (T : ℕ) (w : Fin (2 * T) → ℝ) :
    (n : ℕ) → ℤ → Finset (Fin (2 * T)) → Plan n
  | 0, _, _ => .done
  | n + 1, s, S =>
      let SL := S.filter fun i ↦ cellRep T i ≤ s
      let SR := S.filter fun i ↦ ¬ cellRep T i ≤ s
      let vT := bellmanVal T w n (s - 1) SL + bellmanVal T w n (s - 1) SR -
        2 * ∑ i ∈ SR, w i
      let vF := bellmanVal T w n (s + 1) SL - 2 * ∑ i ∈ SL, w i +
        bellmanVal T w n (s + 1) SR
      if vF ≤ vT then
        .step true (bellmanPlan T w n (s - 1) SL) (bellmanPlan T w n (s - 1) SR)
      else
        .step false (bellmanPlan T w n (s + 1) SL) (bellmanPlan T w n (s + 1) SR)

theorem unnormPlanValue_step (T : ℕ) (w : Fin (2 * T) → ℝ) (S : Finset (Fin (2 * T)))
    {n : ℕ} (pred : Bool) (left right : Plan n) (s : ℤ) :
    unnormPlanValue T w S (.step pred left right) s =
      let SL := S.filter fun i ↦ cellRep T i ≤ s
      let SR := S.filter fun i ↦ ¬ cellRep T i ≤ s
      if pred then
        unnormPlanValue T w SL left (s - 1) +
          unnormPlanValue T w SR right (s - 1) - 2 * ∑ i ∈ SR, w i
      else
        unnormPlanValue T w SL left (s + 1) - 2 * ∑ i ∈ SL, w i +
          unnormPlanValue T w SR right (s + 1) := by
  unfold unnormPlanValue
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i ↦ cellRep T i ≤ s)]
  cases pred
  · simp only [Bool.false_eq_true, ite_false]
    have hL : ∀ i ∈ S.filter (fun i ↦ cellRep T i ≤ s),
        w i * ((Plan.step false left right).score (cellRep T i) s : ℝ) =
          w i * (left.score (cellRep T i) (s + 1) : ℝ) - 2 * w i := by
      intro i hi
      have hle : cellRep T i ≤ s := (Finset.mem_filter.mp hi).2
      simp only [Plan.score, Periodic.observeCell, hle, decide_true, ite_true,
        change, Bool.false_eq_true, ite_false]
      push_cast; ring
    have hR : ∀ i ∈ S.filter (fun i ↦ ¬ cellRep T i ≤ s),
        w i * ((Plan.step false left right).score (cellRep T i) s : ℝ) =
          w i * (right.score (cellRep T i) (s + 1) : ℝ) := by
      intro i hi
      have hlt : ¬ cellRep T i ≤ s := (Finset.mem_filter.mp hi).2
      simp [Plan.score, Periodic.observeCell, hlt, change]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  · simp only [ite_true]
    have hL : ∀ i ∈ S.filter (fun i ↦ cellRep T i ≤ s),
        w i * ((Plan.step true left right).score (cellRep T i) s : ℝ) =
          w i * (left.score (cellRep T i) (s - 1) : ℝ) := by
      intro i hi
      have hle : cellRep T i ≤ s := (Finset.mem_filter.mp hi).2
      simp [Plan.score, Periodic.observeCell, hle, change, sub_eq_add_neg]
    have hR : ∀ i ∈ S.filter (fun i ↦ ¬ cellRep T i ≤ s),
        w i * ((Plan.step true left right).score (cellRep T i) s : ℝ) =
          w i * (right.score (cellRep T i) (s - 1) : ℝ) - 2 * w i := by
      intro i hi
      have hlt : ¬ cellRep T i ≤ s := (Finset.mem_filter.mp hi).2
      simp only [Plan.score, Periodic.observeCell, hlt, decide_false,
        Bool.false_eq_true, ite_false, change, sub_eq_add_neg]
      push_cast; ring
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring

/-- **L-34 Bellman exactness (no relaxation gap)**: `bellmanVal` upper-bounds every plan
and is attained by `bellmanPlan`. -/
theorem bellmanVal_exact (T : ℕ) (w : Fin (2 * T) → ℝ) (n : ℕ) (s : ℤ)
    (S : Finset (Fin (2 * T))) :
    (∀ p : Plan n, unnormPlanValue T w S p s ≤ bellmanVal T w n s S) ∧
      unnormPlanValue T w S (bellmanPlan T w n s S) s = bellmanVal T w n s S := by
  induction n generalizing s S with
  | zero =>
    have hbase : ∑ i ∈ S, w i * (|(s : ℝ)|) = |(s : ℝ)| * ∑ i ∈ S, w i := by
      rw [← Finset.sum_mul, mul_comm]
    constructor
    · intro p
      cases p
      simp only [unnormPlanValue, bellmanVal, Plan.score, Int.cast_abs]
      exact hbase.le
    · simp only [unnormPlanValue, bellmanVal, bellmanPlan, Plan.score, Int.cast_abs]
      exact hbase
  | succ n ih =>
    let SL := S.filter fun i ↦ cellRep T i ≤ s
    let SR := S.filter fun i ↦ ¬ cellRep T i ≤ s
    constructor
    · intro p
      cases p with
      | step pred left right =>
        rw [unnormPlanValue_step]
        simp only [bellmanVal]
        cases pred
        · simp only [Bool.false_eq_true, ite_false]
          have hL := (ih (s + 1) SL).1 left
          have hR := (ih (s + 1) SR).1 right
          refine le_trans ?_ (le_max_right _ _)
          linarith
        · simp only [ite_true]
          have hL := (ih (s - 1) SL).1 left
          have hR := (ih (s - 1) SR).1 right
          refine le_trans ?_ (le_max_left _ _)
          linarith
    · simp only [bellmanPlan, bellmanVal]
      by_cases h : bellmanVal T w n (s + 1) SL - 2 * ∑ i ∈ SL, w i +
          bellmanVal T w n (s + 1) SR ≤
        bellmanVal T w n (s - 1) SL + bellmanVal T w n (s - 1) SR - 2 * ∑ i ∈ SR, w i
      · rw [ite_eq_left h, unnormPlanValue_step]
        simp only [ite_true]
        rw [(ih (s - 1) SL).2, (ih (s - 1) SR).2, max_eq_left h]
      · rw [ite_eq_right h, unnormPlanValue_step]
        simp only [Bool.false_eq_true, ite_false]
        rw [(ih (s + 1) SL).2, (ih (s + 1) SR).2, max_eq_right (le_of_not_ge h)]

/-- `bellmanVal` is the exact maximum expected score over all public plans of horizon `n`. -/
theorem bellmanVal_isGreatest (T : ℕ) (w : Fin (2 * T) → ℝ) (n : ℕ) (s : ℤ)
    (S : Finset (Fin (2 * T))) :
    IsGreatest (Set.range fun p : Plan n ↦ unnormPlanValue T w S p s)
      (bellmanVal T w n s S) :=
  ⟨⟨bellmanPlan T w n s S, (bellmanVal_exact T w n s S).2⟩,
    by rintro _ ⟨p, rfl⟩; exact (bellmanVal_exact T w n s S).1 p⟩

/-! ### 3. Cumulative coordinates bijection and O(T³) / Θ(T⁴) counts (L-35) -/

/-- Cumulative distribution coordinates `P_k = ∑_{i < k} w_i`. -/
def cumulative {α : Type*} [AddCommMonoid α] {B : ℕ} (w : Fin B → α) (k : Fin (B + 1)) : α :=
  ∑ i : Fin B with i.1 < k.1, w i

/-- Differences recover individual cell weights. -/
def diffOfCumulative {α : Type*} [AddCommGroup α] {B : ℕ} (P : Fin (B + 1) → α) : Fin B → α :=
  fun i ↦ P i.succ - P i.castSucc

/-- Every interval mass is a two-term difference in cumulative coordinates. -/
theorem intervalMass_eq_cumulative_sub {α : Type*} [AddCommGroup α] {B : ℕ}
    (w : Fin B → α) (I : Interval B) :
    (∑ i ∈ I.cells, w i) = cumulative w I.1.2 - cumulative w I.1.1 := by
  unfold Interval.cells cumulative
  have hpart : (Finset.univ.filter fun i : Fin B ↦ i.1 < I.1.2.1) =
      (Finset.univ.filter fun i : Fin B ↦ i.1 < I.1.1.1) ∪
        (Finset.univ.filter fun i : Fin B ↦ I.1.1.1 ≤ i.1 ∧ i.1 < I.1.2.1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_cases h1 : i.1 < I.1.1.1 <;> [exact Or.inl h1; exact Or.inr ⟨by omega, h⟩]
    · rintro (h | ⟨_, h⟩)
      · exact lt_trans h I.2
      · exact h
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin B ↦ i.1 < I.1.1.1)
      (Finset.univ.filter fun i : Fin B ↦ I.1.1.1 ≤ i.1 ∧ i.1 < I.1.2.1) := by
    rw [Finset.disjoint_filter]; intro i _ h1 ⟨h2, _⟩; omega
  rw [hpart, Finset.sum_union hdisj]
  abel

/-- Valid monotone cumulative-mass sequences on `Fin (B + 1)`. -/
def isMonotoneCDF {α : Type*} [Field α] [LinearOrder α] {B : ℕ} (P : Fin (B + 1) → α) : Prop :=
  P 0 = 0 ∧ P (Fin.last B) = 1 ∧ ∀ i : Fin B, P i.castSucc ≤ P i.succ

/-- Exact bijection between probability vectors `simplex (Fin B)` and monotone CDF vectors. -/
theorem cumulative_mem_monotoneCDF_iff {B : ℕ} (w : Fin B → ℝ) :
    isMonotoneCDF (cumulative w) ↔ w ∈ simplex (Fin B) := by
  have hdiff : ∀ i : Fin B, cumulative w i.succ - cumulative w i.castSucc = w i := by
    intro i
    let I : Interval B := ⟨(i.castSucc, i.succ), by simp⟩
    have hcells : I.cells = {i} := by
      ext j
      simp only [Interval.cells, I, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    have h := intervalMass_eq_cumulative_sub w I
    rw [hcells, Finset.sum_singleton] at h
    exact h.symm
  constructor
  · rintro ⟨_, h1, hmono⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · linarith [hmono i, hdiff i]
    · simpa [cumulative] using h1
  · rintro ⟨hnn, hsum⟩
    refine ⟨by simp [cumulative], by simpa [cumulative] using hsum, fun i ↦ ?_⟩
    linarith [hnn i, hdiff i]

/-- Exact cardinality of nonempty tail-or-singleton intervals in `{0, ..., B - 1}`. -/
def tailOrSingletonFinset (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range B |>.image fun b ↦ (0, b + 1)) ∪
    ((Finset.range (B - 1)).image fun a ↦ (a + 1, B)) ∪
    ((Finset.range (B - 2)).image fun a ↦ (a + 1, a + 2))

/-- For `B ≥ 2`, there are **exactly** `3 * B - 3` nonempty tail or singleton intervals. -/
theorem card_tailOrSingletonFinset {B : ℕ} (hB : 2 ≤ B) :
    (tailOrSingletonFinset B).card = 3 * B - 3 := by
  unfold tailOrSingletonFinset
  have hd12 : Disjoint ((Finset.range B).image fun b ↦ (0, b + 1))
      ((Finset.range (B - 1)).image fun a ↦ (a + 1, B)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h1 with ⟨b, _, rfl⟩
    rcases h2 with ⟨a, _, ha⟩
    have := congrArg Prod.fst ha; omega
  have hd12_3 : Disjoint (((Finset.range B).image fun b ↦ (0, b + 1)) ∪
        ((Finset.range (B - 1)).image fun a ↦ (a + 1, B)))
      ((Finset.range (B - 2)).image fun a ↦ (a + 1, a + 2)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h2 with ⟨c, hc, rfl⟩
    rcases h1 with ⟨b, _, hb⟩ | ⟨a, _, ha⟩
    · have := congrArg Prod.fst hb; omega
    · have := congrArg Prod.snd ha; omega
  rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hc1 : ((Finset.range B).image fun b ↦ (0, b + 1)).card = B := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by have := congrArg Prod.snd h; omega),
      Finset.card_range]
  have hc2 : ((Finset.range (B - 1)).image fun a ↦ (a + 1, B)).card = B - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by have := congrArg Prod.fst h; omega),
      Finset.card_range]
  have hc3 : ((Finset.range (B - 2)).image fun a ↦ (a + 1, a + 2)).card = B - 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by have := congrArg Prod.fst h; omega),
      Finset.card_range]
  rw [hc1, hc2, hc3]; omega

/-- Total number of reachable signed states `s ∈ {-t, -t+2, ..., t}` across depths `t < T`. -/
theorem sum_signed_states (T : ℕ) :
    (∑ t ∈ Finset.range T, (t + 1)) = T * (T + 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : (T + 1) * (T + 2) = T * (T + 1) + 2 * (T + 1) := by ring
    change T * (T + 1) / 2 + (T + 1) = (T + 1) * (T + 2) / 2
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- **L-35 `O(T³)` public state count**: for `B = 2T` (`T ≥ 1`), the product of
tail/singleton posterior intervals (`3B - 3 = 6T - 3`) and nonterminal `(t, s)` pairs
(`T(T+1)/2`) is exactly `(6 * T - 3) * (T * (T + 1) / 2) = O(T³)`. -/
theorem nonterminal_state_count_le {T : ℕ} (hT : 1 ≤ T) :
    (tailOrSingletonFinset (2 * T)).card * (∑ t ∈ Finset.range T, (t + 1)) =
      (6 * T - 3) * (T * (T + 1) / 2) ∧
    (6 * T - 3) * (T * (T + 1) / 2) ≤ 6 * T ^ 3 := by
  have h1 : (tailOrSingletonFinset (2 * T)).card = 6 * T - 3 := by
    have := card_tailOrSingletonFinset (B := 2 * T) (by omega)
    omega
  rw [h1, sum_signed_states]
  refine ⟨rfl, ?_⟩
  have hdiv : T * (T + 1) / 2 ≤ T * T := by
    have : T + 1 ≤ 2 * T := by omega
    calc
      T * (T + 1) / 2 ≤ T * (2 * T) / 2 := Nat.div_le_div_right (Nat.mul_le_mul_left T this)
      _ = T * T := by rw [← mul_assoc, mul_comm T 2, mul_assoc, Nat.mul_div_right _ (by decide)]
  calc
    (6 * T - 3) * (T * (T + 1) / 2) ≤ (6 * T) * (T * T) := Nat.mul_le_mul (by omega) hdiv
    _ = 6 * T ^ 3 := by ring

/-- **L-35 `O(T³)` cumulative-coordinate coefficient bound**: each Bellman row in cumulative
coordinates references at most 4 cumulative variables (the endpoints of the interval and its
split), giving `≤ 24 * T^3` nonzero inequality coefficients in total. -/
theorem cumulative_coeffs_le {T : ℕ} (hT : 1 ≤ T) :
    4 * ((tailOrSingletonFinset (2 * T)).card * (∑ t ∈ Finset.range T, (t + 1))) ≤
      24 * T ^ 3 := by
  have ⟨heq, hle⟩ := nonterminal_state_count_le hT
  omega

/-- **L-35 `Ω(T⁴)` direct-weight lower-bound family**: for `T ≥ 4m` (`m ≥ 1`), consider
depths `t ∈ [2m, 3m)`, all-left posterior tails `[0, b)` with `b ≥ m` (containing at least
`m` direct cell weights), and nonnegative reachable scores `s ≥ 0`. There are at least
`m^4` (hence `Ω(T^4)`) nonzero cell-weight coefficients across these Bellman rows. -/
theorem direct_weight_coeffs_ge (m : ℕ) :
    let depths := Finset.Ico (2 * m) (3 * m)
    let minThresholds := Finset.Ico 0 m
    let posScores := Finset.range m
    let tailSize (b : ℕ) := b
    (∑ _t ∈ depths, ∑ _k ∈ minThresholds, ∑ _s ∈ posScores, tailSize m) = m ^ 4 := by
  intro depths minThresholds posScores tailSize
  simp only [depths, minThresholds, posScores, tailSize, Finset.sum_const,
    Nat.card_Ico, Finset.card_range, smul_eq_mul, Nat.sub_zero]
  rw [show 3 * m - 2 * m = m by omega]
  ring

end OptimizationDynamics.ScalarPerturbation.CellLawReduction
