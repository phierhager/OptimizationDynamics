/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Products

/-!
# Measurable finite convex decompositions

A measurable map lying almost surely in a compact-valued correspondence's convex hull
admits measurable Caratheodory weights and feasible points. The existing measurable Berge
theorem minimizes the continuous representation error. No measurable-projection theorem,
source topology, completed measure, or supplied decomposition is required.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
  {M : Ω → Set E} {f : Ω → E}

/-- **Measurable Caratheodory decomposition.** A measurable almost-sure selection of the
convex hull of nonempty compact Effros fibers has measurable finite convex weights and
feasible points. Feasibility and the simplex conditions hold everywhere; the represented
map agrees almost everywhere. The source measure is arbitrary. -/
@[main_result, folklore]
theorem exists_measurable_convexCombination (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M) (hf : Measurable f)
    (hf_mem : ∀ᵐ ω ∂μ, f ω ∈ convexHull ℝ (M ω)) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → Ω → ℝ)
      (z : Fin (Module.finrank ℝ E + 1) → Ω → E),
      (∀ i, Measurable (w i)) ∧ (∀ i, Measurable (z i)) ∧
      (∀ i ω, w i ω ∈ Icc (0 : ℝ) 1) ∧ (∀ ω, ∑ i, w i ω = 1) ∧
      (∀ i ω, z i ω ∈ M ω) ∧ ∀ᵐ ω ∂μ, ∑ i, w i ω • z i ω = f ω := by
  classical
  let m := Module.finrank ℝ E + 1
  let W : Set (Fin m → ℝ) :=
    range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights)
  have hWc : IsCompact W := isCompact_range
    (continuous_pi fun i ↦ Convexity.StdSimplex.continuous_weights_apply ℝ i)
  have hWn : W.Nonempty := ⟨_, ⟨Convexity.StdSimplex.single ⟨0, Nat.succ_pos _⟩, rfl⟩⟩
  let K : Ω → Set ((Fin m → ℝ) × (Fin m → E)) :=
    fun ω ↦ W ×ˢ pi univ (fun _ : Fin m ↦ M ω)
  have hKc (ω : Ω) : IsCompact (K ω) :=
    hWc.prod (isCompact_univ_pi fun _ ↦ hc ω)
  have hKn (ω : Ω) : (K ω).Nonempty :=
    hWn.prod ⟨fun _ ↦ (hne ω).choose, mem_pi.mpr fun _ _ ↦ (hne ω).choose_spec⟩
  have hKm : IsEffrosMeasurable K :=
    (isEffrosMeasurable_const W).prod
      (IsEffrosMeasurable.pi (fun _ : Fin m ↦ hM) (fun _ ω ↦ (hc ω).isClosed)
        (fun _ ω ↦ hne ω))
      (fun _ ↦ hWc.isClosed) (fun _ ↦ hWn)
      (fun ω ↦ isClosed_set_pi fun _ _ ↦ (hc ω).isClosed)
      (fun ω ↦ ⟨fun _ ↦ (hne ω).choose, mem_pi.mpr fun _ _ ↦ (hne ω).choose_spec⟩)
  let F : Ω → ((Fin m → ℝ) × (Fin m → E)) → ℝ :=
    fun ω p ↦ ‖(∑ i, p.1 i • p.2 i) - f ω‖
  have hFm (p) : Measurable (fun ω ↦ F ω p) :=
    (measurable_const.sub hf).norm
  have hFc (ω) : Continuous (F ω) := by dsimp only [F]; fun_prop
  obtain ⟨σ, hσm, hσ⟩ := ParametricOptimization.exists_measurable_minimizer
    hKc hKn hKm hFm hFc
  have hσK (ω) : σ ω ∈ K ω := (hσ ω).1
  have hweights (ω) : ∃ t : Convexity.StdSimplex ℝ (Fin m), ⇑t.weights = (σ ω).1 :=
    (hσK ω).1
  refine ⟨fun i ω ↦ (σ ω).1 i, fun i ω ↦ (σ ω).2 i,
    fun i ↦ (measurable_pi_apply i).comp hσm.fst,
    fun i ↦ (measurable_pi_apply i).comp hσm.snd, ?_, ?_, ?_, ?_⟩
  · intro i ω
    obtain ⟨t, ht⟩ := hweights ω
    change (σ ω).1 i ∈ Icc (0 : ℝ) 1
    rw [← ht]
    exact ⟨t.weights_nonneg i, t.weights_apply_le_one i⟩
  · intro ω
    obtain ⟨t, ht⟩ := hweights ω
    change ∑ i, (σ ω).1 i = 1
    rw [← ht]
    exact t.total_of_fintype
  · intro i ω
    exact mem_pi.mp (hσK ω).2 i (mem_univ i)
  · filter_upwards [hf_mem] with ω hω
    obtain ⟨w, z, hw, hsum, hz, heq⟩ := exists_convexCombination_finrank_succ hω
    have hwW : w ∈ W := by
      dsimp only [W]
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      exact ⟨mem_iInter.mpr fun i ↦ (hw i).1, hsum⟩
    have hpK : (w, z) ∈ K ω := ⟨hwW, mem_pi.mpr fun i _ ↦ hz i⟩
    have hle : F ω (σ ω) ≤ F ω (w, z) := by
      have hval : F ω (σ ω) = sInf (F ω '' K ω) := (hσ ω).2
      rw [hval]
      exact csInf_le ((hKc ω).image (hFc ω)).bddBelow ⟨(w, z), hpK, rfl⟩
    have hz0 : F ω (w, z) = 0 := by
      change ‖(∑ i, w i • z i) - f ω‖ = 0
      rw [heq, sub_self, norm_zero]
    rw [hz0] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

end OptimizationDynamics.Correspondence
