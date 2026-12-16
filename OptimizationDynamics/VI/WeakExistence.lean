/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Pseudomonotone
public import OptimizationDynamics.ForMathlib.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.ForMathlib.Analysis.Convex.KKM
import OptimizationDynamics.Meta.Provenance

/-!
# Pairwise pseudomonotone VI existence on weakly compact domains

Pairwise pseudomonotonicity makes the Minty comparison halfspaces a KKM family. Each halfspace
is weakly closed because its field value is fixed. Weak compactness therefore gives a Minty
solution without continuity of the field. Hemicontinuity then gives a Stampacchia solution.
Monotone, reflexive and Hilbert-space specializations use the existing weak compactness calculus.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pairwise pseudomonotone dual field on a nonempty weakly compact convex domain has a
Minty solution. No continuity or hemicontinuity is required for this comparison formulation. -/
@[main_result, folklore]
theorem exists_isMintySolution_of_isCompact_weak_of_pseudomonotone {s : Set E} (hv : Convex ℝ s)
    (hne : s.Nonempty) (hc : IsCompact (toWeakSpace ℝ E '' s)) {F : E → StrongDual ℝ E}
    (hp : IsPseudomonotoneOn F s) : ∃ x, IsMintySolution F s x := by
  let e := toWeakSpace ℝ E
  let G (y : s) : Set (WeakSpace ℝ E) := {w | 0 ≤ F y ((y : E) - e.symm w)}
  have hvW : Convex ℝ (e '' s) := hv.linear_image e.toLinearMap
  have hKKM : KKM.IsKKMMap (fun y : s ↦ e y) G := by
    intro J w hw
    have hws : w ∈ e '' s := convexHull_min
      (by rintro _ ⟨y, -, rfl⟩; exact mem_image_of_mem e y.property) hvW hw
    obtain ⟨x, hx, rfl⟩ := hws
    by_contra hn
    let L : WeakSpace ℝ E →ₗ[ℝ] ℝ := (F x).toLinearMap.comp e.symm.toLinearMap
    have hsub : (fun y : s ↦ e y) '' (J : Set s) ⊆ L ⁻¹' Iio (F x x) := by
      rintro _ ⟨y, hy, rfl⟩
      have hnot : ¬ 0 ≤ F y ((y : E) - x) := by
        intro hpos
        apply hn
        exact mem_iUnion₂.mpr
          ⟨y, hy, by simpa only [G, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hpos⟩
      have hneg : F x ((y : E) - x) < 0 :=
        lt_of_not_ge fun hxy ↦ hnot (hp hx y.property hxy)
      rw [map_sub] at hneg
      change F x y < F x x
      linarith
    have hbad := convexHull_min hsub ((convex_Iio (F x x)).linear_preimage L) hw
    change F x x < F x x at hbad
    exact lt_irrefl _ hbad
  have hG : ∀ y, IsClosed (G y) := by
    intro y
    have heval : Continuous (fun w : WeakSpace ℝ E ↦ F y (e.symm w)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ E).flip (F y)
    have hcl : IsClosed {w : WeakSpace ℝ E | (0 : ℝ) ≤ F y y - F y (e.symm w)} :=
      isClosed_le continuous_const (continuous_const.sub heval)
    simpa only [G, map_sub] using hcl
  obtain ⟨w, hw, h⟩ := hKKM.exists_mem_forall_mem
    (fun y ↦ mem_image_of_mem e y.property) (hne.image e) hc hvW
    (fun y ↦ (hG y).preimage continuous_subtype_val)
  obtain ⟨x, hx, rfl⟩ := hw
  exact ⟨x, hx, fun y hy ↦ by
    simpa only [G, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using h ⟨y, hy⟩⟩

/-- A monotone dual field on a nonempty weakly compact convex domain has a Minty solution.
No continuity or hemicontinuity of the field is required. -/
@[main_result, folklore]
theorem exists_isMintySolution_of_isCompact_weak {s : Set E} (hv : Convex ℝ s)
    (hne : s.Nonempty) (hc : IsCompact (toWeakSpace ℝ E '' s)) {F : E → StrongDual ℝ E}
    (hm : IsMonotoneOn F s) : ∃ x, IsMintySolution F s x :=
  exists_isMintySolution_of_isCompact_weak_of_pseudomonotone hv hne hc hm.isPseudomonotoneOn

/-- Pairwise pseudomonotonicity and hemicontinuity give a VI solution on every nonempty
weakly compact convex domain in an arbitrary real normed space. -/
@[main_result, folklore]
theorem exists_isVISolution_of_isCompact_weak_of_pseudomonotone {s : Set E} (hv : Convex ℝ s)
    (hne : s.Nonempty) (hc : IsCompact (toWeakSpace ℝ E '' s)) {F : E → StrongDual ℝ E}
    (hp : IsPseudomonotoneOn F s) (hh : IsHemicontinuousOn F s) :
    ∃ x, IsVISolution F s x := by
  obtain ⟨x, hx⟩ := exists_isMintySolution_of_isCompact_weak_of_pseudomonotone hv hne hc hp
  exact ⟨x, hx.isVISolution hv hh⟩

/-- A monotone hemicontinuous field has a Stampacchia solution on every nonempty weakly
compact convex domain. Hemicontinuity is needed only to pass from Minty to Stampacchia. -/
@[main_result, folklore]
theorem exists_isVISolution_of_isCompact_weak {s : Set E} (hv : Convex ℝ s)
    (hne : s.Nonempty) (hc : IsCompact (toWeakSpace ℝ E '' s)) {F : E → StrongDual ℝ E}
    (hm : IsMonotoneOn F s) (hh : IsHemicontinuousOn F s) : ∃ x, IsVISolution F s x := by
  obtain ⟨x, hx⟩ := exists_isMintySolution_of_isCompact_weak hv hne hc hm
  exact ⟨x, hx.isVISolution hv hh⟩

/-- A pairwise pseudomonotone hemicontinuous field has a VI solution on a nonempty bounded
closed convex domain of any reflexive real normed space. -/
@[main_result, folklore]
theorem exists_isVISolution_of_reflexive_of_pseudomonotone [NormedSpace.IsReflexive ℝ E]
    {s : Set E} (hv : Convex ℝ s) (hne : s.Nonempty) (hc : IsClosed s)
    (hb : Bornology.IsBounded s) {F : E → StrongDual ℝ E}
    (hp : IsPseudomonotoneOn F s) (hh : IsHemicontinuousOn F s) : ∃ x, IsVISolution F s x :=
  exists_isVISolution_of_isCompact_weak_of_pseudomonotone hv hne
    (NormedSpace.IsReflexive.isCompact_toWeakSpace_image hb hc hv) hp hh

/-- Closed bounded convex domains in a reflexive real normed space admit VI solutions for
every monotone hemicontinuous continuous-dual field. -/
@[main_result, folklore]
theorem exists_isVISolution_of_reflexive [NormedSpace.IsReflexive ℝ E]
    {s : Set E} (hv : Convex ℝ s) (hne : s.Nonempty) (hc : IsClosed s)
    (hb : Bornology.IsBounded s) {F : E → StrongDual ℝ E}
    (hm : IsMonotoneOn F s) (hh : IsHemicontinuousOn F s) : ∃ x, IsVISolution F s x :=
  exists_isVISolution_of_isCompact_weak hv hne
    (NormedSpace.IsReflexive.isCompact_toWeakSpace_image hb hc hv) hm hh

end OptimizationDynamics.VI
