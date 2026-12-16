/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/ProductSampling.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026u]).
Changes: arbitrary finite sample types and the existing infinite product measure and
ordinary function composition, without additional measure or projection definitions.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import OptimizationDynamics.Meta.Provenance

/-! # Finite-prefix integrability and exact integration on the existing product law -/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

private def finRangeEquiv (k : ℕ) : Fin k ≃ (Finset.range k) where
  toFun j := ⟨j.1, Finset.mem_range.mpr j.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every finite-prefix functional is integrable, without measurability or boundedness
assumptions on the functional. This differs from [paperlib2026u] by using arbitrary finite
sample types, the existing product measure, and ordinary composition with `Fin.val`. -/
@[cite paperlib2026u (relation := adapted)]
theorem integrable_infinitePi_finPrefix [Finite ι] {H : Type*} [NormedAddCommGroup H]
    (p : ℕ → PMF ι) (k : ℕ) (f : (Fin k → ι) → H) :
    Integrable (fun ω : ℕ → ι ↦ f (ω ∘ Fin.val))
      (Measure.infinitePi fun n ↦ (p n).toMeasure) := by
  let := Fintype.ofFinite ι
  let g : (Finset.range k → ι) → H := fun y ↦ f (y ∘ finRangeEquiv k)
  have hcomp : (fun ω : ℕ → ι ↦ f (ω ∘ Fin.val)) =
      fun ω ↦ g ((Finset.range k).restrict ω) := rfl
  rw [hcomp]
  have hmp : MeasurePreserving (Finset.range k).restrict
      (Measure.infinitePi fun n ↦ (p n).toMeasure)
      (Measure.pi fun i : Finset.range k ↦ (p i.1).toMeasure) :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  exact hmp.integrable_comp_of_integrable (Integrable.of_finite : Integrable g _)

/-- Exact finite-sum integration of every finite-prefix functional under nonidentical
independent draws. This differs from [paperlib2026u] by using arbitrary finite sample types
and existing product measures and function composition, with no new sampling object. -/
@[main_result, cite paperlib2026u (relation := adapted)]
theorem integral_infinitePi_finPrefix [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (p : ℕ → PMF ι) (k : ℕ) (f : (Fin k → ι) → H) :
    ∫ ω : ℕ → ι, f (ω ∘ Fin.val) ∂Measure.infinitePi (fun n ↦ (p n).toMeasure) =
      ∑ u : Fin k → ι, (∏ j : Fin k, (p j.1 (u j)).toReal) • f u := by
  classical
  let g : (Finset.range k → ι) → H := fun y ↦ f (y ∘ finRangeEquiv k)
  have hcomp : (fun ω : ℕ → ι ↦ f (ω ∘ Fin.val)) =
      fun ω ↦ g ((Finset.range k).restrict ω) := rfl
  rw [hcomp]
  have hfin : Integrable g (Measure.pi fun i : Finset.range k ↦ (p i.1).toMeasure) :=
    Integrable.of_finite
  have hint := integral_restrict_infinitePi (μ := fun n ↦ (p n).toMeasure)
    (s := Finset.range k) (f := g) hfin.aestronglyMeasurable
  rw [hint, integral_fintype hfin]
  let eqv : (Fin k → ι) ≃ (Finset.range k → ι) :=
    Equiv.piCongrLeft (fun _ ↦ ι) (finRangeEquiv k)
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hgu : g (eqv u) = f u := by
    dsimp [g, eqv, Equiv.piCongrLeft, finRangeEquiv]
    congr 1
  have hmeas : (Measure.pi fun i : Finset.range k ↦ (p i.1).toMeasure).real {eqv u} =
      ∏ j : Fin k, (p j.1 (u j)).toReal := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rw [← Equiv.prod_comp (finRangeEquiv k)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [eqv, Equiv.piCongrLeft, finRangeEquiv]
  rw [hgu, hmeas]

/-- Integrate a fresh finite draw after freezing the actual preceding finite history.
This differs from [paperlib2026u] by using arbitrary finite sample types and the existing
infinite product law directly, without an additional path measure or prefix definition. -/
@[main_result, cite paperlib2026u (relation := adapted)]
theorem integral_infinitePi_finPrefix_step [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (p : ℕ → PMF ι) (k : ℕ)
    (f : (Fin k → ι) → ι → H) :
    ∫ ω : ℕ → ι, f (ω ∘ Fin.val) (ω k) ∂Measure.infinitePi (fun n ↦ (p n).toMeasure) =
      ∫ ω : ℕ → ι, (∑ i, (p k i).toReal • f (ω ∘ Fin.val) i)
        ∂Measure.infinitePi (fun n ↦ (p n).toMeasure) := by
  let fNext : (Fin (k + 1) → ι) → H := fun u ↦ f (Fin.init u) (u (Fin.last k))
  have hlhs : (fun ω : ℕ → ι ↦ f (ω ∘ Fin.val) (ω k)) =
      fun ω ↦ fNext (ω ∘ Fin.val) := by
    ext ω
    have hinit : Fin.init (ω ∘ Fin.val : Fin (k + 1) → ι) = ω ∘ Fin.val := rfl
    dsimp only [fNext]
    rw [hinit]
    rfl
  let fPrev : (Fin k → ι) → H := fun u ↦ ∑ i, (p k i).toReal • f u i
  have hrhs : (fun ω : ℕ → ι ↦ ∑ i, (p k i).toReal • f (ω ∘ Fin.val) i) =
      fun ω ↦ fPrev (ω ∘ Fin.val) := rfl
  rw [hlhs, hrhs, integral_infinitePi_finPrefix, integral_infinitePi_finPrefix]
  let splitEquiv : (Fin k → ι) × ι ≃ (Fin (k + 1) → ι) :=
    { toFun := fun ⟨u, i⟩ ↦ Fin.snoc (α := fun _ ↦ ι) u i
      invFun := fun v ↦ (Fin.init v, v (Fin.last k))
      left_inv := fun ⟨u, i⟩ ↦ by ext j <;> simp
      right_inv := fun v ↦ Fin.snoc_init_self v }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfnext : fNext (splitEquiv (u, i)) = f u i := by simp [splitEquiv, fNext]
  have hprod : ∏ j : Fin (k + 1), (p j.1 (splitEquiv (u, i) j)).toReal =
      (∏ j : Fin k, (p j.1 (u j)).toReal) * (p k i).toReal := by
    change ∏ j : Fin (k + 1), (p j.1 (Fin.snoc (α := fun _ ↦ ι) u i j)).toReal =
      (∏ j : Fin k, (p j.1 (u j)).toReal) * (p k i).toReal
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hfnext, hprod, smul_smul]

end MeasureTheory
