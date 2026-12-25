/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.OnlineLearning.CellLawReduction
public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricBellmanExact
public import OptimizationDynamics.Convergence.OnlineLearning.GeometricPerturbation
public import OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation
public import Mathlib.Order.Filter.AtTopBot.Tendsto

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring.RingNF

/-!
# Complete parity-limit theorem for the fixed-scalar endpoint game

We prove the full measure-level parity-limit theorem (**L-39 / CPEP-C1**, combining
**L-44**, **L-46**, and **L-47**) over ALL probability measures `μ` on `ℝ` and ALL
positive constant rates `η > 0`:

1. **Measure-level lower bound**: integrating `PeriodicPerturbation.regret_lower_bound`
   over any probability measure `μ` gives `T / 2 - C_{T mod 2} ≤ lawValue T η μ`, where
   `C_0 = 5/6` and `C_1 = 2/3`.
2. **Positive-rate rescaling & finite-law equivalence**:
   `lawValue T η μ = lawValue T 1 (μ.map (· / η))` and the minimax value over all `(μ, η)`
   equals the minimax value over unit-rate measures, which equals the infimum over
   `w ∈ simplex (Fin (2 * T))`.
3. **All-horizon sandwich**: for every `T ≥ 1`,
   `T / 2 - C_{T mod 2} ≤ minimaxValue T ≤ T / 2 - C_{T mod 2} + 2^(-⌊(T-2)/3⌋)`,
   with the sharper upper bound `G_T` (`Geometric.exactValue T`).
4. **Exact even/odd parity limits**:
   - `minimaxValue (2 * k) - (2 * k) / 2 → -5 / 6` (deficit `→ 5 / 6`)
   - `minimaxValue (2 * k + 1) - (2 * k + 1) / 2 → -2 / 3` (deficit `→ 2 / 3`).
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.ParityLimit

open MeasureTheory Filter Topology
open OptimizationDynamics.ScalarPerturbation
open OptimizationDynamics.ScalarPerturbation.Geometric
open OptimizationDynamics.ScalarPerturbation.CellLawReduction

/-- Worst-case expected external regret of a fixed scalar law `(μ, η)` against all
deterministic public endpoint plans of horizon `T`. -/
noncomputable def lawValue (T : ℕ) (η : ℝ) (μ : Measure ℝ) : ℝ :=
  ⨆ p : Plan T, ∫ z, pathRegret z η (Periodic.realLosses (runReal p z η 0)) ∂μ

/-- Uniform bound on `pathRegret` for any `T`-round endpoint plan: `|R_T| ≤ T`. -/
theorem pathRegret_le_horizon {T : ℕ} (p : Plan T) (z η : ℝ) :
    pathRegret z η (Periodic.realLosses (runReal p z η 0)) ≤ (T : ℝ) := by
  have hbound : ∀ (n : ℕ) (q : Plan n) (s : ℤ),
      pathLossFrom z η (s : ℝ) (Periodic.realLosses (runReal q z η s)) ≤ (n : ℝ) := by
    intro n q
    induction q with
    | done => intro s; simp [runReal, Periodic.realLosses, pathLossFrom]
    | @step m pred l r ihl ihr =>
      intro s
      simp only [runReal, Periodic.realLosses, List.map_cons, pathLossFrom]
      rw [← Int.cast_add]
      have hstep : (if z ≤ η * (s : ℝ) then max (-(change pred : ℝ)) 0
          else max (change pred : ℝ) 0) ≤ 1 := by
        cases pred <;> by_cases h : z ≤ η * (s : ℝ) <;> norm_num [change, h]
      cases Tracking.leftAt z η s
      · simp only [Bool.false_eq_true, ite_false]
        have hih := ihr (s + change pred)
        unfold Periodic.realLosses at hih
        push_cast at hih ⊢; linarith
      · simp only [ite_true]
        have hih := ihl (s + change pred)
        unfold Periodic.realLosses at hih
        push_cast at hih ⊢; linarith
  have hmin_nonneg : ∀ ds : List ℝ, 0 ≤ min (leftTotal ds) (rightTotal ds) := by
    intro ds
    induction ds with
    | nil => simp [leftTotal, rightTotal]
    | cons d ds ih =>
      simp only [leftTotal, rightTotal, List.map_cons, List.sum_cons] at ih ⊢
      exact le_min (add_nonneg (le_max_right _ _) (ih.trans (min_le_left _ _)))
        (add_nonneg (le_max_right _ _) (ih.trans (min_le_right _ _)))
  unfold pathRegret
  have h1 := hbound T p 0
  have h2 := hmin_nonneg (Periodic.realLosses (runReal p z η 0))
  simp only [Int.cast_zero] at h1
  linarith

theorem bddAbove_lawValue (T : ℕ) {η : ℝ} (hη : 0 < η) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    BddAbove (Set.range fun p : Plan T ↦
      ∫ z, pathRegret z η (Periodic.realLosses (runReal p z η 0)) ∂μ) := by
  refine ⟨(T : ℝ), ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  by_cases hT : 1 ≤ T
  · rw [integral_regret_eq_cellMass hT le_rfl μ hη p]
    have hmem := cellMass_mem_simplex T hT η μ
    calc
      ∑ i : Fin (2 * T), cellMass T hT η μ i *
          pathRegret (cellRep T i : ℝ) 1 (Periodic.realLosses (p.run (cellRep T i) 0))
          ≤ ∑ i : Fin (2 * T), cellMass T hT η μ i * (T : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hmem.1 i)
            have hrun := runReal_eq_run_of_agree p (cellRep T i : ℝ) 1 (cellRep T i) 0
              (fun t _ _ ↦ by simp [Periodic.observeCell, Tracking.leftAt])
            simpa [hrun] using pathRegret_le_horizon p (cellRep T i : ℝ) 1
      _ = (T : ℝ) := by rw [← Finset.sum_mul, hmem.2, one_mul]
  · have hT0 : T = 0 := by omega
    subst hT0; cases p; simp [runReal, Periodic.realLosses, pathRegret, pathLossFrom,
      leftTotal, rightTotal]

/-- For every `η > 0`, rescaling the private scalar by `1 / η` leaves `lawValue` invariant. -/
theorem lawValue_eq_unit_rate {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    lawValue T η μ = lawValue T 1 (μ.map (· / η)) := by
  have hmeas_div : Measurable (fun x : ℝ ↦ x / η) := measurable_id.div_const η
  have hprob : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x / η)) :=
    ⟨by rw [Measure.map_apply hmeas_div MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcm : cellMass T hT η μ = cellMass T hT 1 (μ.map (fun x : ℝ ↦ x / η)) := by
    ext i
    unfold cellMass
    rw [Measure.map_apply hmeas_div
      ((cellOfReal_measurable T hT 1) (MeasurableSet.singleton i))]
    congr 2
    ext z
    simp [cellOfReal]
  unfold lawValue
  refine congrArg sSup ?_
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    dsimp only
    rw [integral_regret_eq_cellMass hT le_rfl (μ.map (fun x : ℝ ↦ x / η)) one_pos p,
      integral_regret_eq_cellMass hT le_rfl μ hη p, hcm]
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    dsimp only
    rw [integral_regret_eq_cellMass hT le_rfl (μ.map (fun x : ℝ ↦ x / η)) one_pos p,
      integral_regret_eq_cellMass hT le_rfl μ hη p, hcm]

/-- Finite-dimensional `simplex (Fin (2 * T))` value of a cell-mass vector `w`. -/
noncomputable def simplexValue (T : ℕ) (w : Fin (2 * T) → ℝ) : ℝ :=
  ⨆ p : Plan T, ∑ i : Fin (2 * T), w i *
    pathRegret (cellRep T i : ℝ) 1 (Periodic.realLosses (p.run (cellRep T i) 0))

theorem lawValue_eq_simplexValue {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    lawValue T η μ = simplexValue T (cellMass T hT η μ) := by
  unfold lawValue simplexValue
  congr 1
  ext p
  exact integral_regret_eq_cellMass hT le_rfl μ hη p

/-- Minimax expected external regret over all probability measures on `ℝ`. -/
noncomputable def minimaxValue (T : ℕ) : ℝ :=
  ⨅ μ : ProbabilityMeasure ℝ, lawValue T 1 (μ : Measure ℝ)

/-- Connecting `runReal` to `Periodic.execute` via `Plan.periodic`. -/
theorem runReal_periodic (n : ℕ) (z η : ℝ) (s : ℤ) (q : Periodic.State) :
    runReal (Plan.periodic n s q) z η s = Periodic.execute (Tracking.leftAt z η) n s q := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    cases h : Tracking.leftAt z η s <;>
      simp [Plan.periodic, runReal, Periodic.execute, Periodic.delta, change, h, ih]

/-- **L-44 Measure-level lower bound**: integrating `PeriodicPerturbation.regret_lower_bound`
over any probability measure `μ` on `ℝ` and any positive rate `η > 0`. -/
theorem measure_fourRegret_lower_bound (T : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    (T : ℝ) / 2 - Periodic.parityGap T ≤
      ∫ z, Periodic.fourRegret (Tracking.leftAt z η) z η T ∂μ := by
  by_cases hT : 1 ≤ T
  · have hlin : ∀ (first : Bool) (mode : ℕ),
        (fun z ↦ Periodic.policyRegret (Tracking.leftAt z η) z η T first mode) =
          fun z ↦ pathRegret z η (Periodic.realLosses
            (runReal (Plan.periodic T 0 (.initial first mode)) z η 0)) := by
      intro first mode; ext z
      simp [Periodic.policyRegret, runReal_periodic]
    have hint : ∀ (first : Bool) (mode : ℕ),
        Integrable (fun z ↦ Periodic.policyRegret (Tracking.leftAt z η) z η T first mode) μ := by
      intro first mode
      rw [hlin]
      have heq : (fun z ↦ pathRegret z η (Periodic.realLosses
          (runReal (Plan.periodic T 0 (.initial first mode)) z η 0))) =
        fun z ↦ pathRegret (cellRep T (cellOfReal T hT η z) : ℝ) 1
          (Periodic.realLosses ((Plan.periodic T 0 (.initial first mode)).run
            (cellRep T (cellOfReal T hT η z)) 0)) :=
        funext fun z ↦ pathRegret_runReal_eq_cellRep hT le_rfl _ z η hη
      rw [heq]
      exact integrable_comp_cellOfReal T hT η μ
        (fun i ↦ pathRegret (cellRep T i : ℝ) 1
          (Periodic.realLosses ((Plan.periodic T 0 (.initial first mode)).run (cellRep T i) 0)))
    have hfour_int : Integrable (fun z ↦ Periodic.fourRegret (Tracking.leftAt z η) z η T) μ := by
      unfold Periodic.fourRegret
      split_ifs
      · exact (((((hint true 0).add (hint false 0)).const_mul 2).add
          (hint true 1)).add (hint false 1)).div_const 6
      · exact ((((hint true 0).add (hint false 0)).add
          (((hint true 1).add (hint false 1)).const_mul 2))).div_const 6
    calc
      (T : ℝ) / 2 - Periodic.parityGap T
          = ∫ _z, ((T : ℝ) / 2 - Periodic.parityGap T) ∂μ := by simp
      _ ≤ ∫ z, Periodic.fourRegret (Tracking.leftAt z η) z η T ∂μ :=
        integral_mono (integrable_const _) hfour_int
          (fun z ↦ Periodic.regret_lower_bound z η hη T)
  · have hT0 : T = 0 := by omega
    subst hT0
    norm_num [Periodic.parityGap, Periodic.fourRegret, Periodic.policyRegret,
      Periodic.execute, Periodic.realLosses, pathRegret, pathLossFrom, leftTotal, rightTotal]

/-- **L-44 Measure-level adversarial lower bound**: for every probability measure `μ` on `ℝ`
and every `η > 0`, `T / 2 - C_{T mod 2} ≤ lawValue T η μ`. -/
theorem measure_lawValue_lower_bound (T : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    (T : ℝ) / 2 - Periodic.parityGap T ≤ lawValue T η μ := by
  by_cases hT : 1 ≤ T
  · have hbd : BddAbove (Set.range fun p : Plan T ↦
        ∫ z, pathRegret z η (Periodic.realLosses (runReal p z η 0)) ∂μ) :=
      bddAbove_lawValue T hη μ
    have hpol (first : Bool) (mode : ℕ) :
        ∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T first mode ∂μ ≤ lawValue T η μ := by
      have heq : (fun z ↦ Periodic.policyRegret (Tracking.leftAt z η) z η T first mode) =
          fun z ↦ pathRegret z η (Periodic.realLosses
            (runReal (Plan.periodic T 0 (.initial first mode)) z η 0)) := by
        ext z; simp [Periodic.policyRegret, runReal_periodic]
      rw [heq]
      exact le_ciSup hbd (Plan.periodic T 0 (.initial first mode))
    have hint (first : Bool) (mode : ℕ) :
        Integrable (fun z ↦ Periodic.policyRegret (Tracking.leftAt z η) z η T first mode) μ := by
      have heq : (fun z ↦ Periodic.policyRegret (Tracking.leftAt z η) z η T first mode) =
          fun z ↦ pathRegret (cellRep T (cellOfReal T hT η z) : ℝ) 1
            (Periodic.realLosses ((Plan.periodic T 0 (.initial first mode)).run
              (cellRep T (cellOfReal T hT η z)) 0)) := by
        ext z
        simp only [Periodic.policyRegret, ← runReal_periodic]
        exact pathRegret_runReal_eq_cellRep hT le_rfl _ z η hη
      rw [heq]
      exact integrable_comp_cellOfReal T hT η μ
        (fun i ↦ pathRegret (cellRep T i : ℝ) 1
          (Periodic.realLosses ((Plan.periodic T 0 (.initial first mode)).run (cellRep T i) 0)))
    have hlo := measure_fourRegret_lower_bound T μ hη
    refine le_trans hlo ?_
    unfold Periodic.fourRegret
    split_ifs
    · have h00 := hpol true 0; have h01 := hpol false 0
      have h10 := hpol true 1; have h11 := hpol false 1
      have hsum : ∫ z, (2 * (Periodic.policyRegret (Tracking.leftAt z η) z η T true 0 +
            Periodic.policyRegret (Tracking.leftAt z η) z η T false 0) +
          Periodic.policyRegret (Tracking.leftAt z η) z η T true 1 +
          Periodic.policyRegret (Tracking.leftAt z η) z η T false 1) / 6 ∂μ =
        (2 * (∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T true 0 ∂μ +
            ∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T false 0 ∂μ) +
          ∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T true 1 ∂μ +
          ∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T false 1 ∂μ) / 6 := by
        rw [integral_div, integral_add, integral_add, integral_const_mul, integral_add]
        · exact hint true 0
        · exact hint false 0
        · exact ((hint true 0).add (hint false 0)).const_mul 2
        · exact hint true 1
        · exact (((hint true 0).add (hint false 0)).const_mul 2).add (hint true 1)
        · exact hint false 1
      rw [hsum]; linarith
    · have h00 := hpol true 0; have h01 := hpol false 0
      have h10 := hpol true 1; have h11 := hpol false 1
      have hsum : ∫ z, (Periodic.policyRegret (Tracking.leftAt z η) z η T true 0 +
            Periodic.policyRegret (Tracking.leftAt z η) z η T false 0 +
          2 * (Periodic.policyRegret (Tracking.leftAt z η) z η T true 1 +
            Periodic.policyRegret (Tracking.leftAt z η) z η T false 1)) / 6 ∂μ =
        (∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T true 0 ∂μ +
            ∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T false 0 ∂μ +
          2 * (∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T true 1 ∂μ +
            ∫ z, Periodic.policyRegret (Tracking.leftAt z η) z η T false 1 ∂μ)) / 6 := by
        rw [integral_div, integral_add, integral_add, integral_const_mul, integral_add]
        · exact hint true 1
        · exact hint false 1
        · exact hint true 0
        · exact hint false 0
        · exact (hint true 0).add (hint false 0)
        · exact ((hint true 1).add (hint false 1)).const_mul 2
      rw [hsum]; linarith
  · have hT0 : T = 0 := by omega
    subst hT0
    have h0 : lawValue 0 η μ = 0 := by
      unfold lawValue
      have hz : (fun p : Plan 0 ↦ ∫ z, pathRegret z η (Periodic.realLosses (runReal p z η 0)) ∂μ) =
          fun _ ↦ 0 := funext fun p ↦ by
        cases p; simp [runReal, Periodic.realLosses, pathRegret, pathLossFrom,
          leftTotal, rightTotal]
      rw [hz]
      have : Nonempty (Plan 0) := ⟨.done⟩
      exact ciSup_const
    norm_num [h0, Periodic.parityGap]

/-- **Universal minimax lower bound** over all real probability measures. -/
theorem minimax_lower_bound (T : ℕ) :
    (T : ℝ) / 2 - Periodic.parityGap T ≤ minimaxValue T := by
  unfold minimaxValue
  refine le_ciInf fun μ ↦ measure_lawValue_lower_bound T (μ : Measure ℝ) one_pos

/-- For the bilateral-geometric measure, the integral of any `runReal` regret equals
`infExpectedRegret` (and therefore `expectedRegret`). -/
theorem lawValue_geomMeasure (n : ℕ) :
    lawValue (n + 1) 1 geomMeasure = (exactValue (n + 1) : ℝ) := by
  have hcm : ∀ p : Plan (n + 1),
      ∫ z, pathRegret z 1 (Periodic.realLosses (runReal p z 1 0)) ∂geomMeasure =
        infExpectedRegret p := by
    intro p
    rw [integral_regret_eq_cellMass (by omega) le_rfl geomMeasure one_pos p]
    let f : Fin (2 * (n + 1)) → ℝ := fun i ↦
      pathRegret (cellRep (n + 1) i : ℝ) 1 (Periodic.realLosses (p.run (cellRep (n + 1) i) 0))
    have hf_eq (k : ℤ) :
        f (cellOfInt (n + 1) (by omega) k) =
          pathRegret (k : ℝ) 1 (Periodic.realLosses (p.run k 0)) := by
      have h := pathRegret_runReal_eq_cellRep (T := n + 1) (n := n + 1) (by omega) le_rfl p
        (k : ℝ) 1 one_pos
      have hc : cellOfReal (n + 1) (by omega) 1 (k : ℝ) = cellOfInt (n + 1) (by omega) k := by
        simp [cellOfReal, Int.ceil_intCast]
      have hrun := runReal_eq_run_of_agree p (k : ℝ) 1 k 0
        (fun t _ _ ↦ by simp [Periodic.observeCell, Tracking.leftAt])
      simpa [f, hc, hrun] using h.symm
    have hmass (i : Fin (2 * (n + 1))) :
        cellMass (n + 1) (by omega) 1 geomMeasure i =
          ∑' k : ℤ, geomWeight k *
            (if cellOfInt (n + 1) (by omega) k = i then (1 : ℝ) else 0) := by
      unfold cellMass geomMeasure
      rw [Measure.sum_apply_of_countable]
      simp only [Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ ((cellOfReal_measurable (n + 1) (by omega) 1)
          (MeasurableSet.singleton i))]
      have hc (k : ℤ) : cellOfReal (n + 1) (by omega) 1 (k : ℝ) =
          cellOfInt (n + 1) (by omega) k := by simp [cellOfReal, Int.ceil_intCast]
      have hind (k : ℤ) :
          (cellOfReal (n + 1) (by omega) 1 ⁻¹' {i}).indicator (1 : ℝ → ENNReal) (k : ℝ) =
            if cellOfInt (n + 1) (by omega) k = i then 1 else 0 := by
        by_cases hk : cellOfInt (n + 1) (by omega) k = i
        · rw [Set.indicator_of_mem (by
            change cellOfReal (n + 1) (by omega) 1 (k : ℝ) = i
            rw [hc k, hk]), ite_eq_left hk]
          rfl
        · rw [Set.indicator_of_notMem (by
            change cellOfReal (n + 1) (by omega) 1 (k : ℝ) ≠ i
            rw [hc k]; exact hk), ite_eq_right hk]
      simp_rw [hind]
      have hs : Summable (fun k : ℤ ↦ geomWeight k *
          (if cellOfInt (n + 1) (by omega) k = i then (1 : ℝ) else 0)) :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [geomWeight_nonneg])
          (fun k ↦ by split_ifs <;> simp [geomWeight_nonneg]) hasSum_geomWeight.summable
      have heq : (∑' k : ℤ, ENNReal.ofReal (geomWeight k) *
            (if cellOfInt (n + 1) (by omega) k = i then 1 else 0)) =
          ENNReal.ofReal (∑' k : ℤ, geomWeight k *
            (if cellOfInt (n + 1) (by omega) k = i then (1 : ℝ) else 0)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> simp [geomWeight_nonneg]) hs]
        congr 1; ext k; split_ifs <;> simp
      rw [heq, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ by
        split_ifs <;> simp [geomWeight_nonneg])]
    have hs_i (i : Fin (2 * (n + 1))) :
        Summable (fun k : ℤ ↦ (geomWeight k *
          (if cellOfInt (n + 1) (by omega) k = i then (1 : ℝ) else 0)) * f i) :=
      (Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [geomWeight_nonneg])
        (fun k ↦ by split_ifs <;> simp [geomWeight_nonneg])
        hasSum_geomWeight.summable).mul_right (f i)
    calc
      ∑ i : Fin (2 * (n + 1)), cellMass (n + 1) (by omega) 1 geomMeasure i * f i
          = ∑ i : Fin (2 * (n + 1)),
              ∑' k : ℤ, (geomWeight k *
                (if cellOfInt (n + 1) (by omega) k = i then (1 : ℝ) else 0)) * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hmass i, tsum_mul_right]
      _ = ∑' k : ℤ, ∑ i : Fin (2 * (n + 1)),
              (geomWeight k *
                (if cellOfInt (n + 1) (by omega) k = i then (1 : ℝ) else 0)) * f i :=
            (Summable.tsum_finsetSum fun i _ ↦ hs_i i).symm
      _ = ∑' k : ℤ, geomWeight k * f (cellOfInt (n + 1) (by omega) k) := by
            congr 1; ext k
            rw [Finset.sum_eq_single (cellOfInt (n + 1) (by omega) k)]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = infExpectedRegret p := by
            unfold infExpectedRegret; congr 1; ext k; rw [hf_eq k]
  unfold lawValue
  simp_rw [hcm]
  exact (isGreatest_infExpectedRegret n).csSup_eq

/-- Exact minimax upper bound: `minimaxValue (n + 1) ≤ Geometric.exactValue (n + 1)`. -/
theorem minimax_upper_bound_exact (n : ℕ) :
    minimaxValue (n + 1) ≤ (exactValue (n + 1) : ℝ) := by
  unfold minimaxValue
  let μ : ProbabilityMeasure ℝ := ⟨geomMeasure, inferInstance⟩
  have hbd : BddBelow (Set.range fun ν : ProbabilityMeasure ℝ ↦
      lawValue (n + 1) 1 (ν : Measure ℝ)) :=
    ⟨((n + 1 : ℕ) : ℝ) / 2 - Periodic.parityGap (n + 1), by
      rintro _ ⟨ν, rfl⟩; exact measure_lawValue_lower_bound (n + 1) (ν : Measure ℝ) one_pos⟩
  exact (ciInf_le hbd μ).trans_eq (lawValue_geomMeasure n)

/-- Coarse unified exponent bound: `d_j / 2^q ≤ 2^(-⌊(T - 2) / 3⌋)` for every `T = n + 3`. -/
theorem coeff_div_le_coarse (n : ℕ) :
    (coefficient (n % 3) : ℝ) / (2 : ℝ) ^ (n / 3) ≤ (1 / 2 : ℝ) ^ ((n + 1) / 3) := by
  set q := n / 3
  set j := n % 3
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with hj0 | hj1 | hj2
  · have hd : (n + 1) / 3 = q := by omega
    rw [hd, hj0, one_div, inv_pow]
    have hc : (coefficient 0 : ℝ) = 13 / 24 := by norm_num [coefficient]
    rw [hc, div_le_iff₀ (by positivity)]
    norm_num
  · have hd : (n + 1) / 3 = q := by omega
    rw [hd, hj1, one_div, inv_pow]
    have hc : (coefficient 1 : ℝ) = 7 / 12 := by norm_num [coefficient]
    rw [hc, div_le_iff₀ (by positivity)]
    norm_num
  · have hd : (n + 1) / 3 = q + 1 := by omega
    rw [hd, hj2, one_div, inv_pow, pow_succ]
    have hc : (coefficient 2 : ℝ) = 5 / 12 := by norm_num [coefficient]
    rw [hc]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    field_simp
    norm_num

/-- **L-39 / CPEP-C1 All-horizon parity-limit sandwich**: for every integer `T ≥ 1`,
`T / 2 - C_{T mod 2} ≤ minimaxValue T ≤ T / 2 - C_{T mod 2} + 2^(-⌊(T - 2) / 3⌋)`. -/
@[main_result,
  original "Candidate: docs/research/periodic_pep.md; external priority unresolved",
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "T/2 - C_(T mod 2) <= V_T <= T/2 - C_(T mod 2) + 2^(-floor((T-2)/3))")]
theorem minimax_sandwich {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ) / 2 - Periodic.parityGap T ≤ minimaxValue T ∧
      minimaxValue T ≤ (T : ℝ) / 2 - Periodic.parityGap T + (1 / 2 : ℝ) ^ ((T - 2) / 3) := by
  refine ⟨minimax_lower_bound T, ?_⟩
  rcases T with _ | T
  · omega
  rcases T with _ | T
  · -- T = 1
    have h := minimax_upper_bound_exact 0
    norm_num [exactValue, Periodic.parityGap] at h ⊢; linarith
  rcases T with _ | n
  · -- T = 2
    have h := minimax_upper_bound_exact 1
    norm_num [exactValue, Periodic.parityGap] at h ⊢; linarith
  · -- T = n + 3
    have h := minimax_upper_bound_exact (n + 2)
    have hval : (exactValue (n + 3) : ℝ) =
        ((n + 3 : ℕ) : ℝ) / 2 - Periodic.parityGap (n + 3) +
          (coefficient (n % 3) : ℝ) / (2 : ℝ) ^ (n / 3) := by
      simp only [exactValue, upperAfter_closed, Periodic.parityGap]
      by_cases hp : (n + 3) % 2 = 0 <;> simp [hp]
    rw [hval] at h
    have hc := coeff_div_le_coarse n
    have hsub : n + 1 + 1 + 1 = n + 3 := by omega
    rw [hsub]
    have hsub2 : n + 3 - 2 = n + 1 := by omega
    rw [hsub2]
    linarith

/-- **L-39 / CPEP-C1 Exact even-horizon parity limit**:
`minimaxValue (2 * k) - (2 * k) / 2 → -5 / 6` as `k → ∞`. -/
@[main_result,
  original "Candidate: docs/research/periodic_pep.md; external priority unresolved",
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "V_(2k) - k -> -5/6")]
theorem tendsto_even_gap :
    Tendsto (fun k : ℕ ↦ minimaxValue (2 * k) - (2 * k : ℝ) / 2) atTop (nhds (-5 / 6)) := by
  have hzero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((2 * k - 2) / 3)) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)
    exact hpow.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m + 1, fun k hk ↦ by omega⟩)
  have hhi : Tendsto (fun k : ℕ ↦ -5 / 6 + (1 / 2 : ℝ) ^ ((2 * k - 2) / 3))
      atTop (nhds (-5 / 6)) := by simpa using hzero.const_add (-5 / 6 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · refine (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hs := (minimax_sandwich (T := 2 * k) (by omega)).1
    have hp : Periodic.parityGap (2 * k) = 5 / 6 := by simp [Periodic.parityGap]
    rw [hp] at hs; push_cast at hs; linarith
  · refine (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hs := (minimax_sandwich (T := 2 * k) (by omega)).2
    have hp : Periodic.parityGap (2 * k) = 5 / 6 := by simp [Periodic.parityGap]
    rw [hp] at hs; push_cast at hs; linarith

/-- **L-39 / CPEP-C1 Exact odd-horizon parity limit**:
`minimaxValue (2 * k + 1) - (2 * k + 1) / 2 → -2 / 3` as `k → ∞`. -/
@[main_result,
  original "Candidate: docs/research/periodic_pep.md; external priority unresolved",
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "V_(2k+1) - (2k+1)/2 -> -2/3")]
theorem tendsto_odd_gap :
    Tendsto (fun k : ℕ ↦ minimaxValue (2 * k + 1) - (2 * k + 1 : ℝ) / 2) atTop (nhds (-2 / 3)) := by
  have hzero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((2 * k - 1) / 3)) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)
    exact hpow.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m + 1, fun k hk ↦ by omega⟩)
  have hhi : Tendsto (fun k : ℕ ↦ -2 / 3 + (1 / 2 : ℝ) ^ ((2 * k - 1) / 3))
      atTop (nhds (-2 / 3)) := by simpa using hzero.const_add (-2 / 3 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · refine (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hs := (minimax_sandwich (T := 2 * k + 1) (by omega)).1
    have hp : Periodic.parityGap (2 * k + 1) = 2 / 3 := by
      simp [Periodic.parityGap, show (2 * k + 1) % 2 = 1 by omega]
    rw [hp] at hs; push_cast at hs; linarith
  · refine (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hs := (minimax_sandwich (T := 2 * k + 1) (by omega)).2
    have hp : Periodic.parityGap (2 * k + 1) = 2 / 3 := by
      simp [Periodic.parityGap, show (2 * k + 1) % 2 = 1 by omega]
    rw [hp] at hs
    have heq : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    rw [heq] at hs; push_cast at hs; linarith

/-- Equivalent deficit form: `T/2 - V_T → 5/6` (even) and `2/3` (odd). -/
theorem tendsto_even_deficit :
    Tendsto (fun k : ℕ ↦ (2 * k : ℝ) / 2 - minimaxValue (2 * k)) atTop (nhds (5 / 6)) := by
  have := tendsto_even_gap.neg
  convert this using 1
  · ext k; ring
  · norm_num

theorem tendsto_odd_deficit :
    Tendsto (fun k : ℕ ↦ (2 * k + 1 : ℝ) / 2 - minimaxValue (2 * k + 1)) atTop (nhds (2 / 3)) := by
  have := tendsto_odd_gap.neg
  convert this using 1
  · ext k; ring
  · norm_num

end OptimizationDynamics.ScalarPerturbation.ParityLimit
