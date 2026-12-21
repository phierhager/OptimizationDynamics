/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
public import OptimizationDynamics.Probability.Multidim.StepGrid
import OptimizationDynamics.Probability.Multidim.ItoFormulaCore
import OptimizationDynamics.Probability.Multidim.ItoFormulaGridError

/-! # Multidimensional Itô Formula: Error Definitions and Algebraic Decomposition

Defines the 8 grid-approximation error terms (`multiErrSpace` .. `multiErrTrace`) along
`refinedGrid` and proves the exact pointwise algebraic decomposition `multi_ito_alg_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section SimpleFormulaAlgebra

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Spatial second-order Taylor remainder along the refined grid. -/
abbrev multiErrSpace {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Ω → ℝ := fun n ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1, ∫ θ in (0 : ℝ)..1, (1 - θ) *
    ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
      θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
      (X (u k.succ) ω - X (u k.castSucc) ω))
      (X (u k.succ) ω - X (u k.castSucc) ω)

/-- Time-shift error term in the temporal Taylor expansion along the refined grid. -/
abbrev multiErrT1 {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Ω → ℝ := fun n ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1,
    ((∫ θ in (0 : ℝ)..1,
      F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
        ((u k.succ : ℝ) - (u k.castSucc : ℝ))) -
    ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))

/-- Lebesgue integral grid-discretization error for `∂_t f` along the refined grid. -/
abbrev multiErrT2 {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Ω → ℝ := fun n ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
    (F.ft (s : ℝ) (X s ω) - F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * 1 ∂timeMeasure

/-- Drift Lebesgue integral grid-discretization error along the refined grid. -/
abbrev multiErrDrift {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Fin d → Ω → ℝ := fun n a ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
    (F.fx (s : ℝ) (X s ω) (basisVec d a) -
      F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)) *
    stepCoeff (U a).val u t k ω ∂timeMeasure

/-- Stochastic integral discretization error along the refined grid. -/
abbrev multiErrIto {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) (itoTerm : Fin m → Ω → ℝ) : ℕ → Fin m → Ω → ℝ := fun n j ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1,
    (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
      stepCoeff (V a j).val u t k ω) * (W j (u k.succ) ω - W j (u k.castSucc) ω) -
    itoTerm j ω

/-- Drift-drift and drift-noise second-order cross error along the refined grid. -/
abbrev multiErrDDN {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Ω → ℝ := fun n ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
    (stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
      (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
    stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
      (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
        (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
    (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
        (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
      (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
    F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)

/-- Quadratic-variation fluctuation error along the refined grid. -/
abbrev multiErrQV {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Ω → ℝ := fun n ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
    ∑ i : Fin m, ∑ j : Fin m,
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
        stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
        ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
          (W j (u k.succ) ω - W j (u k.castSucc) ω) -
          (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))

/-- Quadratic-variation trace integrand discretization error along the refined grid. -/
abbrev multiErrTrace {T : ℝ≥0} (_hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) : ℕ → Fin m → Fin d → Fin d → Ω → ℝ := fun n j a b ω ↦
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
    (F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) -
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) *
    (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) ∂timeMeasure

private lemma sum_trace_swap {K m d : ℕ} (A : Fin K → Fin d → Fin d → ℝ)
    (c : Fin d → Fin m → Fin K → ℝ) (Δ : Fin K → ℝ) :
    ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin K,
      A k a b * c a j k * c b j k * Δ k) =
    ∑ k : Fin K, (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      A k a b * c a j k * c b j k * Δ k := by
  rw [Finset.mul_sum]
  have h_pull : ∀ x : Fin m, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin K,
      A k a b * c a x k * c b x k * Δ k =
      ∑ k : Fin K, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        A k a b * c a x k * c b x k * Δ k := fun x ↦ by
    rw [Finset.mul_sum]
    have h_in1 : ∀ a : Fin d, (1 / 2 : ℝ) * ∑ b : Fin d, ∑ k : Fin K,
        A k a b * c a x k * c b x k * Δ k =
        ∑ k : Fin K, ∑ b : Fin d, (1 / 2 : ℝ) * (A k a b * c a x k * c b x k * Δ k) := fun a ↦ by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    simp_rw [h_in1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  calc ∑ j : Fin m, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin K,
        A k a b * c a j k * c b j k * Δ k
      = ∑ j : Fin m, ∑ k : Fin K, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
          A k a b * c a j k * c b j k * Δ k := Finset.sum_congr rfl fun j _ ↦ h_pull j
    _ = ∑ k : Fin K, ∑ j : Fin m, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
          A k a b * c a j k * c b j k * Δ k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

omit [IsProbabilityMeasure μ] in
private lemma multi_ito_trace_eq_gen
    {T : ℝ≥0} (F : MultiItoSmoothData d) (X : ℝ≥0 → Ω → MultiState d)
    (V : Fin d → Fin m → TBoundedSP T ℱ) {t : ℝ≥0} (ω : Ω)
    {K : ℕ} (u : Fin (K + 1) → ℝ≥0) (hu0 : u 0 = 0) (hut : u (Fin.last K) = t)
    (hu_mono : StrictMono u)
    (hV_grid : ∀ (a : Fin d) (j : Fin m), ∀ p ∈ (V a j).val.value.support,
      (∃ k, u k = min p.1 t) ∧ ∃ k, u k = min p.2 t)
    (hX_cont : ∀ ω, Continuous fun s ↦ X s ω)
    (h_fxx_meas : ∀ a b, StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b))) :
    ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      ∑ k : Fin K, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        (F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) -
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) *
        (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) ∂timeMeasure) =
    ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) -
    ∑ k : Fin K, (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
        stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) := by
  let CV : ℝ := ∑ a : Fin d, ∑ i : Fin m, simpleCoeffBound (V a i).val
  have hCV : ∀ a j s ω, |⇑(V a j).val s ω| ≤ CV := fun a j s ω ↦
    (simple_bound (V a j).val s ω).trans
      ((Finset.single_le_sum (fun i _ ↦ simpleCoeffBound_nonneg (V a i).val)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun i _ ↦
          simpleCoeffBound_nonneg (V b i).val) (Finset.mem_univ a)))
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg (V a i).val
  have h_fxx_ioc : ∀ j a b,
      (∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) =
      ∑ k : Fin K, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω ∂timeMeasure := by
    intro j a b
    have hint : IntegrableOn (fun s : ℝ≥0 ↦
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω) (Set.Ioc 0 t) timeMeasure := by
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CV * CV)
          (Set.Ioc 0 t) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
          rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω) :=
        ((h_fxx_meas a b).comp_measurable
          ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const) |>.mul
          (((V a j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const))).mul
          (((V b j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const))
      exact hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a j s ω)
            (abs_nonneg _) F.bound_nonneg) (hCV b j s ω) (abs_nonneg _)
            (mul_nonneg F.bound_nonneg hCV0))
    rw [setIntegral_Ioc_eq_sum_grid hu_mono hu0 hut hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [simple_eq_stepCoeff_on_Ioc _ hu_mono hut (hV_grid a j) k hs ω,
      simple_eq_stepCoeff_on_Ioc _ hu_mono hut (hV_grid b j) k hs ω]
  have h_ioc_const : ∀ (k : Fin K) (c : ℝ),
      (∫ _ in Set.Ioc (u k.castSucc) (u k.succ), c ∂timeMeasure) =
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * c := fun k c ↦ by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        (hu_mono (Fin.castSucc_lt_succ (n := K))).le))]
  have h_each : ∀ j a b,
      (∑ k : Fin K, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        (F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) -
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) *
        (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) ∂timeMeasure) =
      (∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) -
      ∑ k : Fin K,
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ)) := by
    intro j a b
    rw [h_fxx_ioc j a b, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hint1 : IntegrableOn (fun (s : ℝ≥0) ↦
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω))
        (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
      have hc : ContinuousOn (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω))
          (Set.Ioc (u k.castSucc) (u k.succ)) :=
        ((Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp
          (NNReal.continuous_coe.prodMk (hX_cont ω))) continuous_const)
          continuous_const).mul continuous_const).continuousOn
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CV ^ 2)
          (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hv : ∀ a' j', |stepCoeff (V a' j').val u t k ω| ≤ CV := fun a' j' ↦
            (stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans <|
              (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V a' x).val)
                (Finset.mem_univ j')).trans (Finset.single_le_sum (fun y _ ↦
                Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                (Finset.mem_univ a'))
          calc _ ≤ F.bound * (CV * CV) := mul_le_mul (fxx_basis_abs_le F _ _ a b)
                (mul_le_mul (hv a j) (hv b j) (abs_nonneg _) hCV0)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) F.bound_nonneg
            _ = F.bound * CV ^ 2 := by ring)
    have hint2 : IntegrableOn (fun _ : ℝ≥0 ↦
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω))
        (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
      rw [IntegrableOn, integrable_const_iff]
      exact Or.inr ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have heq_const : F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)
        (basisVec d b) * stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) =
        ∫ _ in Set.Ioc (u k.castSucc) (u k.succ),
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
            (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) ∂timeMeasure := by
      rw [h_ioc_const k]; ring
    have h1_rw : (∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω ∂timeMeasure) =
        ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) ∂timeMeasure :=
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [h1_rw, heq_const, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  simp_rw [h_each, Finset.sum_sub_distrib]
  rw [mul_sub]
  congr 1
  exact sum_trace_swap (fun k a b ↦ F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
    (basisVec d a) (basisVec d b)) (fun a j k ↦ stepCoeff (V a j).val u t k ω)
    (fun k ↦ (u k.succ : ℝ) - (u k.castSucc : ℝ))

omit [IsProbabilityMeasure μ] in
private lemma multi_ito_trace_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (U : Fin d → TBoundedSP T ℱ)
    (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) (n : ℕ) (ω : Ω)
    (hX_cont : ∀ ω, Continuous fun s ↦
      stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) s ω)
    (h_fxx_meas : ∀ a b, StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      F.fxx (s : ℝ) (stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) s ω)
        (basisVec d a) (basisVec d b))) :
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      multiErrTrace hW F X U V ht_pos n j a b ω) =
    ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) -
    ∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
        stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) := by
  intro X grid u
  exact multi_ito_trace_eq_gen F X V ω u grid.2.2.2.2.1 grid.2.2.2.2.2.1 grid.2.2.2.1
    grid.2.2.2.2.2.2.2.2 hX_cont h_fxx_meas
-- Combine everything using h_tel, h_step_tay, h_fx_exp, h_fxx_exp

omit [IsProbabilityMeasure μ] in
theorem multi_ito_alg_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (U : Fin d → TBoundedSP T ℱ)
    (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht_pos : 0 < t) (itoTerm : Fin m → Ω → ℝ)
    (h_fx_meas : ∀ a, StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      F.fx (s : ℝ) (stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) s ω)
        (basisVec d a)))
    (h_fxx_meas : ∀ a b, StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      F.fxx (s : ℝ) (stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) s ω)
        (basisVec d a) (basisVec d b))) :
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    let RHS : ℝ≥0 → Ω → ℝ := fun t ω ↦ F.f 0 (X₀ ω) +
      (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
      (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) +
      (∑ j : Fin m, itoTerm j ω) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t, F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure
    ∀ n ω, F.f (t : ℝ) (X t ω) - RHS t ω =
      multiErrSpace hW F X U V ht_pos n ω + multiErrT1 hW F X U V ht_pos n ω -
      multiErrT2 hW F X U V ht_pos n ω -
      (∑ a : Fin d, multiErrDrift hW F X U V ht_pos n a ω) +
      (∑ j : Fin m, multiErrIto hW F X U V ht_pos itoTerm n j ω) +
      multiErrDDN hW F X U V ht_pos n ω + multiErrQV hW F X U V ht_pos n ω -
      ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        multiErrTrace hW F X U V ht_pos n j a b ω) := by
  intro X RHS
  have hX_cont := stepMultiProcess_continuous hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  let CU : ℝ := ∑ a : Fin d, simpleCoeffBound (U a).val
  let CV : ℝ := ∑ a : Fin d, ∑ i : Fin m, simpleCoeffBound (V a i).val
  have hCU : ∀ a s ω, |⇑(U a).val s ω| ≤ CU := fun a s ω ↦
    (simple_bound (U a).val s ω).trans
      (Finset.single_le_sum (fun b _ ↦ simpleCoeffBound_nonneg (U b).val) (Finset.mem_univ a))
  have hCV : ∀ a j s ω, |⇑(V a j).val s ω| ≤ CV := fun a j s ω ↦
    (simple_bound (V a j).val s ω).trans
      ((Finset.single_le_sum (fun i _ ↦ simpleCoeffBound_nonneg (V a i).val)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun i _ ↦
          simpleCoeffBound_nonneg (V b i).val) (Finset.mem_univ a)))
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg (V a i).val
  let errSpace := multiErrSpace hW F X U V ht_pos
  let errT1 := multiErrT1 hW F X U V ht_pos
  let errT2 := multiErrT2 hW F X U V ht_pos
  let errDrift := multiErrDrift hW F X U V ht_pos
  let errIto := multiErrIto hW F X U V ht_pos itoTerm
  let errDDN := multiErrDDN hW F X U V ht_pos
  let errQV := multiErrQV hW F X U V ht_pos
  let errTrace := multiErrTrace hW F X U V ht_pos
  intro n ω
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  have hu0 : u 0 = 0 := grid.2.2.2.2.1
  have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
  have hu_mono : StrictMono u := grid.2.2.2.1
  have hU_grid := grid.2.2.2.2.2.2.2.1
  have hV_grid := grid.2.2.2.2.2.2.2.2
  have h_tel : F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω) =
      ∑ k : Fin grid.1,
        (F.f (u k.succ : ℝ) (X (u k.succ) ω) - F.f (u k.castSucc : ℝ) (X (u k.castSucc) ω)) := by
    rw [telescope_fin (fun i ↦ F.f (u i : ℝ) (X (u i) ω)), hut, hu0, NNReal.coe_zero]
    dsimp only [X]
    rw [stepMultiProcess_zero]
  -- Expand each step with taylor2_space_time
  have h_step_tay : ∀ k : Fin grid.1,
      F.f (u k.succ : ℝ) (X (u k.succ) ω) - F.f (u k.castSucc : ℝ) (X (u k.castSucc) ω) =
        (∫ θ in (0 : ℝ)..1, F.ft ((u k.castSucc : ℝ) + θ *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
          (X (u k.succ) ω - X (u k.castSucc) ω) +
        (∫ θ in (0 : ℝ)..1, (1 - θ) *
          ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
            θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
            (X (u k.succ) ω - X (u k.castSucc) ω))
            (X (u k.succ) ω - X (u k.castSucc) ω)) +
        (1 / 2 : ℝ) * F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
          (X (u k.succ) ω - X (u k.castSucc) ω)
          (X (u k.succ) ω - X (u k.castSucc) ω) := by
    intro k
    rw [taylor2_space_time F (u k.castSucc : ℝ) (u k.succ : ℝ)
      (X (u k.castSucc) ω) (X (u k.succ) ω)]
    let dX := X (u k.succ) ω - X (u k.castSucc) ω
    have h_half : (1 / 2 : ℝ) * F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) dX dX =
        ∫ θ in (0 : ℝ)..1, (1 - θ) *
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) dX dX := by
      rw [intervalIntegral.integral_mul_const]
      have h01 : ∫ θ in (0 : ℝ)..1, (1 - θ) = (1 / 2 : ℝ) := by
        change ∫ θ in (0 : ℝ)..1, ((1 : ℝ) - id θ) = 1 / 2
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
          (continuous_id.intervalIntegrable 0 1)]
        simp
        norm_num
      rw [h01]
    have h_rem : (∫ θ in (0 : ℝ)..1, (1 - θ) *
          ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
            θ • dX) -
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)) dX) dX) +
        (∫ θ in (0 : ℝ)..1, (1 - θ) *
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) dX dX) =
        ∫ θ in (0 : ℝ)..1, (1 - θ) *
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω + θ • dX) dX dX := by
      rw [← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [sub_apply]
        ring
      · exact ((Continuous.sub continuous_const continuous_id).mul <|
        (((F.continuous_fxx.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const))) |>.sub
          continuous_const).clm_apply continuous_const).clm_apply
          continuous_const)).intervalIntegrable 0 1
      · exact ((Continuous.sub continuous_const continuous_id).mul
          continuous_const).intervalIntegrable 0 1
    dsimp only [dX] at h_half h_rem
    linarith [h_half, h_rem]
  -- Expand F.fx and F.fxx along basis vectors and grid increments
  have h_fx_exp : ∀ k : Fin grid.1,
      F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
        (X (u k.succ) ω - X (u k.castSucc) ω) =
      (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
        stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
      ∑ j : Fin m, (∑ a : Fin d,
        F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
        stepCoeff (V a j).val u t k ω) * (W j (u k.succ) ω - W j (u k.castSucc) ω) := by
    intro k
    rw [clm_eq_sum_basis]
    dsimp only [X]
    simp_rw [PiLp.sub_apply, stepMultiProcess_grid_increment hW X₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) hu_mono hut hU_grid hV_grid k ω]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h_fxx_exp : ∀ k : Fin grid.1,
      (1 / 2 : ℝ) * F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
        (X (u k.succ) ω - X (u k.castSucc) ω)
        (X (u k.succ) ω - X (u k.castSucc) ω) =
      ((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        (stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
        (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) +
      ((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m,
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
            (W j (u k.succ) ω - W j (u k.castSucc) ω) -
            (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))) +
      ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ))) := by
    intro k
    rw [bilin_eq_sum_basis]
    dsimp only [X]
    simp_rw [PiLp.sub_apply, stepMultiProcess_grid_increment hW X₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) hu_mono hut hU_grid hV_grid k ω]
    have h_split_ab : ∀ a b : Fin d,
        (stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) +
          ∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
        (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) +
          ∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) *
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) =
        ((stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
        (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) +
        (∑ i : Fin m, ∑ j : Fin m,
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
            stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
            ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
              (W j (u k.succ) ω - W j (u k.castSucc) ω) -
              (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))) +
        (∑ j : Fin m,
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
            stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) := by
      intro a b
      have h_noise :
          (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
          (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) *
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) =
          (∑ i : Fin m, ∑ j : Fin m,
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
              stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
              ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
                (W j (u k.succ) ω - W j (u k.castSucc) ω) -
                (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))) +
          (∑ j : Fin m,
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
              stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
              ((u k.succ : ℝ) - (u k.castSucc : ℝ))) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_diag : (F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)
            (basisVec d b) * stepCoeff (V a i).val u t k ω * stepCoeff (V b i).val u t k ω *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) =
            ∑ j : Fin m, F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)
              (basisVec d b) * stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
              (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [h_diag, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc _ = ((stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
            stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
                (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
            (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
                (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
              (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
              F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) +
            (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
                (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
              (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
                (W j (u k.succ) ω - W j (u k.castSucc) ω)) *
              F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) := by
            ring
        _ = _ := by rw [h_noise]; ring
    dsimp only [X] at h_split_ab
    simp_rw [h_split_ab, Finset.sum_add_distrib, mul_add]
    congr 1
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin m,
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
            stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))
        = ∑ a : Fin d, ∑ j : Fin m, ∑ b : Fin d,
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
              stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
              ((u k.succ : ℝ) - (u k.castSucc : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
              stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
              ((u k.succ : ℝ) - (u k.castSucc : ℝ)) :=
          Finset.sum_comm
  have h_ft_ioc : (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) =
      ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        F.ft (s : ℝ) (X s ω) ∂timeMeasure := by
    refine setIntegral_Ioc_eq_sum_grid hu_mono hu0 hut ?_
    have hc : ContinuousOn (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (X s ω)) (Set.Ioc 0 t) :=
      (F.continuous_ft.comp (NNReal.continuous_coe.prodMk (hX_cont ω))).continuousOn
    have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound) (Set.Ioc 0 t) timeMeasure := by
      rw [IntegrableOn, integrable_const_iff]
      exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
        simpa [Real.norm_eq_abs] using F.ft_bound (s : ℝ) (X s ω))
  have h_fx_ioc : ∀ a : Fin d,
      (∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) =
      ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        F.fx (s : ℝ) (X s ω) (basisVec d a) * stepCoeff (U a).val u t k ω ∂timeMeasure := by
    intro a
    have hint : IntegrableOn (fun s : ℝ≥0 ↦
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω) (Set.Ioc 0 t) timeMeasure := by
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CU) (Set.Ioc 0 t) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω) :=
        ((h_fx_meas a).comp_measurable
          ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const)).mul
          (((U a).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const))
      exact hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCU a s ω) (abs_nonneg _)
            F.bound_nonneg)
    rw [setIntegral_Ioc_eq_sum_grid hu_mono hu0 hut hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [simple_eq_stepCoeff_on_Ioc _ hu_mono hut (hU_grid a) k hs ω]
  have h_fxx_ioc : ∀ j a b,
      (∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) =
      ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω ∂timeMeasure := by
    intro j a b
    have hint : IntegrableOn (fun s : ℝ≥0 ↦
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω) (Set.Ioc 0 t) timeMeasure := by
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CV * CV)
          (Set.Ioc 0 t) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω) :=
        ((h_fxx_meas a b).comp_measurable
          ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const) |>.mul
          (((V a j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const))).mul
          (((V b j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            ((measurable_id : Measurable fun s : ℝ≥0 ↦ s).prodMk measurable_const))
      exact hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a j s ω)
            (abs_nonneg _) F.bound_nonneg) (hCV b j s ω) (abs_nonneg _)
            (mul_nonneg F.bound_nonneg hCV0))
    rw [setIntegral_Ioc_eq_sum_grid hu_mono hu0 hut hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [simple_eq_stepCoeff_on_Ioc _ hu_mono hut (hV_grid a j) k hs ω,
      simple_eq_stepCoeff_on_Ioc _ hu_mono hut (hV_grid b j) k hs ω]
  have h_ioc_const : ∀ (k : Fin grid.1) (c : ℝ),
      (∫ _ in Set.Ioc (u k.castSucc) (u k.succ), c ∂timeMeasure) =
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * c := fun k c ↦ by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le))]
  -- Rewrite grid sums for T2, Drift, Trace
  have h_t2_eq : errT2 n ω =
      (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) -
      ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
        F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) := by
    dsimp only [errT2, multiErrT2]; rw [h_ft_ioc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hint1 : IntegrableOn (fun (s : ℝ≥0) ↦ F.ft (s : ℝ) (X s ω))
        (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
      have hc : ContinuousOn (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (X s ω))
          (Set.Ioc (u k.castSucc) (u k.succ)) :=
        (F.continuous_ft.comp (NNReal.continuous_coe.prodMk (hX_cont ω))).continuousOn
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound)
          (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          simpa [Real.norm_eq_abs] using F.ft_bound (s : ℝ) (X s ω))
    have hint2 : IntegrableOn (fun _ : ℝ≥0 ↦ F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))
        (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
      rw [IntegrableOn, integrable_const_iff]
      exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    simp_rw [mul_one, ← h_ioc_const k (F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))]
    exact integral_sub hint1 hint2
  have h_drift_eq : (∑ a : Fin d, errDrift n a ω) =
      (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) -
      ∑ k : Fin grid.1, ∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
        (basisVec d a) * stepCoeff (U a).val u t k ω *
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) := by
    have h_each : ∀ a, errDrift n a ω =
        (∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) -
        ∑ k : Fin grid.1, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
          stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) := by
      intro a
      dsimp only [errDrift, multiErrDrift]; rw [h_fx_ioc a, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hint1 : IntegrableOn (fun (s : ℝ≥0) ↦
          F.fx (s : ℝ) (X s ω) (basisVec d a) * stepCoeff (U a).val u t k ω)
          (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
        have hc : ContinuousOn (fun s : ℝ≥0 ↦
            F.fx (s : ℝ) (X s ω) (basisVec d a) * stepCoeff (U a).val u t k ω)
            (Set.Ioc (u k.castSucc) (u k.succ)) :=
          ((Continuous.clm_apply (F.continuous_fx.comp (NNReal.continuous_coe.prodMk
            (hX_cont ω))) continuous_const).mul continuous_const).continuousOn
        have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CU)
            (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
          rw [IntegrableOn, integrable_const_iff]
          exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
        exact hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (fx_basis_abs_le F _ _ a)
              ((stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans (Finset.single_le_sum
                (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a)))
              (abs_nonneg _) F.bound_nonneg)
      have hint2 : IntegrableOn (fun _ : ℝ≥0 ↦
          F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
            stepCoeff (U a).val u t k ω)
          (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
      rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have heq_const : F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
          stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) =
          ∫ _ in Set.Ioc (u k.castSucc) (u k.succ),
            F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
              stepCoeff (U a).val u t k ω ∂timeMeasure := by
        rw [h_ioc_const k]; ring
      rw [heq_const, ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    simp_rw [h_each, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  have h_trace_eq : ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
      errTrace n j a b ω) =
      ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) -
      ∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ)) :=
    multi_ito_trace_eq hW F U V ht_pos n ω hX_cont h_fxx_meas
  have h_sum_step : F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω) =
      ∑ k : Fin grid.1,
        ((∫ θ in (0 : ℝ)..1, F.ft ((u k.castSucc : ℝ) + θ *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
          ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
          (X (u k.succ) ω - X (u k.castSucc) ω) +
        (∫ θ in (0 : ℝ)..1, (1 - θ) *
          ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
            θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
            (X (u k.succ) ω - X (u k.castSucc) ω))
            (X (u k.succ) ω - X (u k.castSucc) ω)) +
        (1 / 2 : ℝ) * F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
          (X (u k.succ) ω - X (u k.castSucc) ω)
          (X (u k.succ) ω - X (u k.castSucc) ω)) := by
    calc F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)
        = ∑ k : Fin grid.1, (F.f (u k.succ : ℝ) (X (u k.succ) ω) -
            F.f (u k.castSucc : ℝ) (X (u k.castSucc) ω)) := h_tel
      _ = ∑ k : Fin grid.1,
            ((∫ θ in (0 : ℝ)..1, F.ft ((u k.castSucc : ℝ) + θ *
              ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
              ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
            F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
              (X (u k.succ) ω - X (u k.castSucc) ω) +
            (∫ θ in (0 : ℝ)..1, (1 - θ) *
              ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
                θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                (X (u k.succ) ω - X (u k.castSucc) ω))
                (X (u k.succ) ω - X (u k.castSucc) ω)) +
            (1 / 2 : ℝ) * F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
              (X (u k.succ) ω - X (u k.castSucc) ω)
              (X (u k.succ) ω - X (u k.castSucc) ω)) :=
          Finset.sum_congr rfl fun k _ ↦ h_step_tay k
  simp_rw [h_fx_exp, h_fxx_exp, Finset.sum_add_distrib] at h_sum_step
  dsimp only [RHS, errSpace, multiErrSpace, errT1, multiErrT1, errIto, multiErrIto,
      errDDN, multiErrDDN, errQV, multiErrQV] at *
  have h_ito_sum : (∑ j : Fin m, (∑ k : Fin grid.1,
        (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
          stepCoeff (V a j).val u t k ω) * (W j (u k.succ) ω - W j (u k.castSucc) ω) -
        itoTerm j ω)) =
      (∑ k : Fin grid.1, ∑ j : Fin m,
        (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
          stepCoeff (V a j).val u t k ω) * (W j (u k.succ) ω - W j (u k.castSucc) ω)) -
      (∑ j : Fin m, itoTerm j ω) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
  dsimp only [errT2, errDrift, errTrace] at h_t2_eq h_drift_eq h_trace_eq
  rw [h_t2_eq, h_drift_eq, h_trace_eq, h_ito_sum]
  dsimp only [u, grid] at h_sum_step ⊢
  rw [Finset.sum_sub_distrib]
  linarith [h_sum_step]


end SimpleFormulaAlgebra

end OptimizationDynamics.Probability.Multidim
