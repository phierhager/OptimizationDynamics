/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Castaing

/-!
# Closure, continuous images, and products of measurable correspondences

Countable dense measurable families detect all open hit events. Castaing representations
then give binary and finite products of nonempty closed-valued Effros correspondences in
Polish Borel spaces. No topology on the parameter space is needed.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.Correspondence

variable {Ω X Y : Type*} [MeasurableSpace Ω]

/-- Taking fiberwise closures leaves every open hit event unchanged. -/
theorem IsEffrosMeasurable.closure [TopologicalSpace X] {M : Ω → Set X}
    (hM : IsEffrosMeasurable M) : IsEffrosMeasurable (fun ω ↦ _root_.closure (M ω)) := by
  intro U hU
  simpa only [closure_inter_open_nonempty_iff hU] using hM U hU

/-- A continuous image preserves measurable open hit events. -/
theorem IsEffrosMeasurable.image [TopologicalSpace X] [TopologicalSpace Y] {M : Ω → Set X}
    (hM : IsEffrosMeasurable M) {f : X → Y} (hf : Continuous f) :
    IsEffrosMeasurable (fun ω ↦ f '' M ω) := by
  intro U hU
  have heq : {ω | ((f '' M ω) ∩ U).Nonempty} =
      {ω | (M ω ∩ f ⁻¹' U).Nonempty} := by
    ext ω
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxU⟩ ↦ ⟨x, hx, hxU⟩,
      fun ⟨x, hx, hxU⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxU⟩⟩
  rw [heq]
  exact hM _ (hU.preimage hf)

/-- Any countable dense measurable family gives an Effros-measurable correspondence. -/
theorem isEffrosMeasurable_of_dense_selections [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} [Countable ι] {M : Ω → Set X} {σ : ι → Ω → X}
    (hσ : ∀ i, Measurable (σ i))
    (hdense : ∀ ω, M ω = closure (range fun i ↦ σ i ω)) : IsEffrosMeasurable M := by
  intro U hU
  have heq : {ω | (M ω ∩ U).Nonempty} = ⋃ i, (σ i) ⁻¹' U := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [hdense ω, closure_inter_open_nonempty_iff hU]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i ω, ⟨i, rfl⟩, hi⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ hσ i hU.measurableSet

/-- **Measurable binary products.** Nonempty closed-valued Effros correspondences into
Polish Borel spaces have an Effros-measurable product. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.prod [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {M : Ω → Set X} {N : Ω → Set Y} (hM : IsEffrosMeasurable M) (hN : IsEffrosMeasurable N)
    (hMc : ∀ ω, IsClosed (M ω)) (hMn : ∀ ω, (M ω).Nonempty)
    (hNc : ∀ ω, IsClosed (N ω)) (hNn : ∀ ω, (N ω).Nonempty) :
    IsEffrosMeasurable (fun ω ↦ M ω ×ˢ N ω) := by
  obtain ⟨σ, hmσ, _, hdσ⟩ := exists_castaing_seq hMn hMc hM
  obtain ⟨τ, hmτ, _, hdτ⟩ := exists_castaing_seq hNn hNc hN
  apply isEffrosMeasurable_of_dense_selections
    (σ := fun j : ℕ × ℕ ↦ fun ω ↦ (σ j.1 ω, τ j.2 ω))
    (fun j ↦ (hmσ j.1).prodMk (hmτ j.2))
  intro ω
  change M ω ×ˢ N ω = _root_.closure (range (Prod.map (fun n ↦ σ n ω) (fun n ↦ τ n ω)))
  rw [range_prodMap, closure_prod_eq, ← hdσ ω, ← hdτ ω]

/-- **Measurable finite products.** Finite products of nonempty closed-valued Effros
correspondences in a Polish Borel space are Effros measurable, including the empty product. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.pi [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : Type*} [Finite ι] {M : ι → Ω → Set X}
    (hM : ∀ i, IsEffrosMeasurable (M i)) (hc : ∀ i ω, IsClosed (M i ω))
    (hne : ∀ i ω, (M i ω).Nonempty) :
    IsEffrosMeasurable (fun ω ↦ Set.pi univ (fun i ↦ M i ω)) := by
  classical
  let := Fintype.ofFinite ι
  choose σ hm _ hd using fun i ↦ exists_castaing_seq (hne i) (hc i) (hM i)
  apply isEffrosMeasurable_of_dense_selections
    (σ := fun j : ι → ℕ ↦ fun ω i ↦ σ i (j i) ω)
    (fun j ↦ Measurable.of_eval fun i ↦ hm i (j i))
  intro ω
  change Set.pi univ (fun i ↦ M i ω) =
    _root_.closure (range (Pi.map (fun i n ↦ σ i n ω)))
  rw [range_piMap, closure_pi_set]
  congr 1
  funext i
  exact hd i ω

end OptimizationDynamics.Correspondence
