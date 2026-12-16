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

/-- A whole fresh finite epoch can be averaged after freezing the preceding history.
This differs from [paperlib2026u] by using arbitrary finite sample types and the
existing infinite product law with ordinary shifted indices, including nonidentical
independent draws and zero-length epochs. -/
@[main_result, cite paperlib2026u (relation := adapted)]
theorem integral_infinitePi_finPrefix_block [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (p : ℕ → PMF ι) (k₀ K : ℕ) (f : (Fin k₀ → ι) → (Fin K → ι) → H) :
    ∫ ω : ℕ → ι, f (ω ∘ Fin.val) (fun j ↦ ω (k₀ + j.1))
        ∂Measure.infinitePi (fun n ↦ (p n).toMeasure) =
      ∫ ω : ℕ → ι, (∑ v : Fin K → ι,
        (∏ j : Fin K, (p (k₀ + j.1) (v j)).toReal) • f (ω ∘ Fin.val) v)
        ∂Measure.infinitePi (fun n ↦ (p n).toMeasure) := by
  classical
  let fTot : (Fin (k₀ + K) → ι) → H := fun w ↦
    f (fun j ↦ w (Fin.castAdd K j)) (fun j ↦ w (Fin.natAdd k₀ j))
  have hlhs : (fun ω : ℕ → ι ↦ f (ω ∘ Fin.val) (fun j ↦ ω (k₀ + j.1))) =
      fun ω ↦ fTot (ω ∘ Fin.val) := rfl
  let fPrev : (Fin k₀ → ι) → H := fun u ↦
    ∑ v : Fin K → ι, (∏ j : Fin K, (p (k₀ + j.1) (v j)).toReal) • f u v
  have hrhs : (fun ω : ℕ → ι ↦ ∑ v : Fin K → ι,
      (∏ j : Fin K, (p (k₀ + j.1) (v j)).toReal) • f (ω ∘ Fin.val) v) =
      fun ω ↦ fPrev (ω ∘ Fin.val) := rfl
  rw [hlhs, hrhs, integral_infinitePi_finPrefix, integral_infinitePi_finPrefix]
  let e : (Fin k₀ → ι) × (Fin K → ι) ≃ (Fin (k₀ + K) → ι) :=
    { toFun := fun ⟨u, v⟩ ↦ Fin.append u v
      invFun := fun w ↦ (fun j ↦ w (Fin.castAdd K j), fun j ↦ w (Fin.natAdd k₀ j))
      left_inv := fun ⟨u, v⟩ ↦ by
        ext j
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun w ↦ by
        funext j
        dsimp only
        by_cases hj : j.1 < k₀
        · have hcast : Fin.castAdd K ⟨j.1, hj⟩ = j := Fin.ext rfl
          rw [← hcast, Fin.append_left]
        · have hk : j.1 - k₀ < K := by omega
          have hnat : Fin.natAdd k₀ ⟨j.1 - k₀, hk⟩ = j := by ext; dsimp; omega
          rw [← hnat, Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hf : fTot (e (u, v)) = f u v := by
    dsimp [fTot, e]
    congr 1 <;> ext j <;> simp [Fin.append_left, Fin.append_right]
  have hprod : ∏ j : Fin (k₀ + K), (p j.1 (e (u, v) j)).toReal =
      (∏ j : Fin k₀, (p j.1 (u j)).toReal) *
        (∏ j : Fin K, (p (k₀ + j.1) (v j)).toReal) := by
    change (∏ j : Fin (k₀ + K), (p j.1 (Fin.append u v j)).toReal) = _
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.append_right]
  rw [hf, hprod, smul_smul]

/-- Independent identically distributed fresh epochs give an iterated-expectation
identity for arbitrary finite-history observables. This differs from [paperlib2026u]
by expressing both epochs through the existing infinite product measure and ordinary
composition, without a new path law or prefix/epoch object. -/
@[main_result, cite paperlib2026u (relation := adapted)]
theorem integral_infinitePi_finPrefix_block_iid [Finite ι] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (p : PMF ι) (k₀ K : ℕ) (f : (Fin k₀ → ι) → (Fin K → ι) → H) :
    ∫ ω : ℕ → ι, f (ω ∘ Fin.val) (fun j ↦ ω (k₀ + j.1))
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) =
      ∫ ω : ℕ → ι, (∫ η : ℕ → ι, f (ω ∘ Fin.val) (η ∘ Fin.val)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure))
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
  let := Fintype.ofFinite ι
  rw [integral_infinitePi_finPrefix_block]
  congr 1
  ext ω
  exact (integral_infinitePi_finPrefix (fun _ : ℕ ↦ p) K (f (ω ∘ Fin.val))).symm

end MeasureTheory
