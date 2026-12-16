/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected and adapted from PaperLib/Optimization/FirstOrder/AlternatingMinimization/Basic.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026r]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: existing trajectoryLimitSet, one compact initial sublevel, first-block-only
uniqueness without supplied minima, and ordinary normed-product derivatives.
-/

module

public import OptimizationDynamics.Dynamics.LimitSet
public import OptimizationDynamics.Dynamics.BlockCoordinate
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Convergence.BlockCoordinate.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Constructed block-coordinate cluster points and critical convergence

The first coordinate's uniqueness at a cluster point suffices for both coordinate
minimum properties. No second-block uniqueness or supplied slice minimizer is needed.
Differentiability makes the whole derivative vanish. A unique critical point in the
initial sublevel then constructs whole-sequence convergence through compactness.
-/

public section

open Set Filter Topology

namespace OptimizationDynamics

section Metric

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- **Coordinatewise optimality at a cluster point.** Compact containment of the
intermediate pairs, continuity, and uniqueness of first-block minima at the cluster
point imply both full-slice minimum properties.
This differs from [paperlib2026r] by using the existing trajectory limit set, requiring
only one compact containing set and first-block uniqueness at the point in question,
without supplied minimizers or second-block uniqueness. -/
@[main_result, cite paperlib2026r (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Coordinatewise global optimality of cluster points")]
theorem blockCoordinate_cluster_minima_of_unique_first
    {Q : E × F → ℝ} {K : Set (E × F)} {x : ℕ → E × F} {p : E × F}
    (hQ : Continuous Q) (hK : IsCompact K)
    (hmid : ∀ n, ((x (n + 1)).1, (x n).2) ∈ K)
    (hu : ∀ n, IsBlockCoordinateUpdate Q (x n) (x (n + 1)))
    (hp : p ∈ trajectoryLimitSet atTop x)
    (huniq : ∀ u v, IsMinOn (fun u ↦ Q (u, p.2)) univ u →
      IsMinOn (fun u ↦ Q (u, p.2)) univ v → u = v) :
    IsMinOn (fun u ↦ Q (u, p.2)) univ p.1 ∧ IsMinOn (fun v ↦ Q (p.1, v)) univ p.2 := by
  have h₁ : ∀ n, Q ((x (n + 1)).1, (x n).2) ≤ Q (x n) :=
    fun n ↦ (hu n).1 (mem_univ (x n).1)
  have h₂ : ∀ n, Q (x (n + 1)) ≤ Q ((x (n + 1)).1, (x n).2) :=
    fun n ↦ (hu n).2 (mem_univ (x n).2)
  have hanti : Antitone (fun n ↦ Q (x n)) := antitone_nat_of_succ_le fun n ↦ (h₂ n).trans (h₁ n)
  obtain ⟨σ, hσ, hlim⟩ := (mem_trajectoryLimitSet.mp hp).tendsto_subseq
  have hvals : Tendsto (fun j ↦ Q (x (σ j))) atTop (𝓝 (Q p)) := hQ.continuousAt.tendsto.comp hlim
  have hle : ∀ n, Q p ≤ Q (x n) := fun n ↦ le_of_tendsto hvals
    ((eventually_ge_atTop n).mono fun j hj ↦ hanti (hj.trans (hσ.id_le j)))
  have hval : Tendsto (fun n ↦ Q (x n)) atTop (𝓝 (Q p)) := by
    have hb : BddBelow (range fun n ↦ Q (x n)) :=
      ⟨Q p, by rintro _ ⟨n, rfl⟩; exact hle n⟩
    have ht := tendsto_atTop_ciInf hanti hb
    have heq : (⨅ n, Q (x n)) = Q p :=
      tendsto_nhds_unique (ht.comp hσ.tendsto_atTop) hvals
    rwa [heq] at ht
  have hnext : Tendsto (fun j ↦ Q (x (σ j + 1))) atTop (𝓝 (Q p)) :=
    hval.comp ((tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop)
  have hmcost : Tendsto (fun j ↦ Q ((x (σ j + 1)).1, (x (σ j)).2)) atTop (𝓝 (Q p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hnext hvals (fun j ↦ h₂ (σ j)) (fun j ↦ h₁ (σ j))
  obtain ⟨⟨u, v⟩, _, τ, hτ, hm⟩ := hK.tendsto_subseq (fun j ↦ hmid (σ j))
  have hv : v = p.2 := tendsto_nhds_unique hm.snd_nhds (hlim.snd_nhds.comp hτ.tendsto_atTop)
  rw [hv] at hm
  have hu_min : IsMinOn (fun u ↦ Q (u, p.2)) univ u := by
    intro w _
    have hl : Tendsto (fun j ↦ Q ((x (σ (τ j) + 1)).1, (x (σ (τ j))).2)) atTop
        (𝓝 (Q (u, p.2))) := hQ.continuousAt.tendsto.comp hm
    have hr : Tendsto (fun j ↦ Q (w, (x (σ (τ j))).2)) atTop (𝓝 (Q (w, p.2))) :=
      hQ.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
        (hlim.snd_nhds.comp hτ.tendsto_atTop))
    exact le_of_tendsto_of_tendsto hl hr
      (Eventually.of_forall fun j ↦ (hu (σ (τ j))).1 (mem_univ w))
  have hlevel : Q (u, p.2) = Q p := tendsto_nhds_unique
    (hQ.continuousAt.tendsto.comp hm) (hmcost.comp hτ.tendsto_atTop)
  have hp_min : IsMinOn (fun u ↦ Q (u, p.2)) univ p.1 :=
    fun w hw ↦ hlevel.symm.trans_le (hu_min hw)
  have hueq : u = p.1 := huniq u p.1 hu_min hp_min
  rw [hueq] at hm
  refine ⟨hp_min, fun w _ ↦ ?_⟩
  have hl : Tendsto (fun j ↦ Q (x (σ (τ j) + 1))) atTop (𝓝 (Q p)) := hnext.comp hτ.tendsto_atTop
  have hr : Tendsto (fun j ↦ Q ((x (σ (τ j) + 1)).1, w)) atTop (𝓝 (Q (p.1, w))) :=
    hQ.continuousAt.tendsto.comp (hm.fst_nhds.prodMk_nhds tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall fun j ↦ (hu (σ (τ j))).2 (mem_univ w))

end Metric

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma block_derivative_zero_of_minima {Q : E × F → ℝ} {p : E × F}
    (hQ : DifferentiableAt ℝ Q p)
    (h₁ : IsMinOn (fun u ↦ Q (u, p.2)) univ p.1)
    (h₂ : IsMinOn (fun v ↦ Q (p.1, v)) univ p.2) : fderiv ℝ Q p = 0 := by
  have hi := hQ.hasFDerivAt.comp p.1
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
  have hj := hQ.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  have hzi := (show IsLocalMin (fun u ↦ Q (u, p.2)) p.1 from Eventually.of_forall
    fun u ↦ h₁ (mem_univ u)).hasFDerivAt_eq_zero hi
  have hzj := (show IsLocalMin (fun v ↦ Q (p.1, v)) p.2 from Eventually.of_forall
    fun v ↦ h₂ (mem_univ v)).hasFDerivAt_eq_zero hj
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have heq : (u, v) = (u, 0) + (0, v) := by simp
  rw [heq, map_add]
  have hA := congrArg (fun ξ : E →L[ℝ] ℝ ↦ ξ u) hzi
  have hB := congrArg (fun ξ : F →L[ℝ] ℝ ↦ ξ v) hzj
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at hA hB
  change (fderiv ℝ Q p) (u, 0) + (fderiv ℝ Q p) (0, v) = 0
  rw [hA, hB, add_zero]

/-- **Constructed block-coordinate path with critical cluster points.** A compact initial
sublevel and differentiability construct an actual path and a nonempty compact limit set.
Uniqueness of first-block minima makes every cluster point critical.
This differs from [paperlib2026r] by constructing the minima and path, requiring only
uniqueness-if-minima-exist for the first block, and using ordinary real normed products
without finite dimension, completeness, or a supplied cluster point. -/
@[main_result, cite paperlib2026r (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Constructed path and nonempty compact critical limit set")]
theorem blockCoordinate_critical_trajectory_exists
    {Q : E × F → ℝ} (p₀ : E × F) (hQ : Differentiable ℝ Q)
    (hK : IsCompact {p | Q p ≤ Q p₀})
    (huniq : ∀ y u v, IsMinOn (fun u ↦ Q (u, y)) univ u →
      IsMinOn (fun u ↦ Q (u, y)) univ v → u = v) :
    ∃ x : ℕ → E × F, x 0 = p₀ ∧ (∀ n, IsBlockCoordinateUpdate Q (x n) (x (n + 1))) ∧
      (∀ n, Q (x n) ≤ Q p₀) ∧ (trajectoryLimitSet atTop x).Nonempty ∧
      IsCompact (trajectoryLimitSet atTop x) ∧
      ∀ p ∈ trajectoryLimitSet atTop x, fderiv ℝ Q p = 0 := by
  obtain ⟨x, hx, hd⟩ := blockCoordinate_trajectory_exists p₀ hQ.continuous.lowerSemicontinuous hK
  have hmem : ∀ n, x n ∈ {p | Q p ≤ Q p₀} := fun n ↦ (hd n).2.2
  refine ⟨x, hx, fun n ↦ (hd n).1, hmem,
    trajectoryLimitSet_nonempty hK (Eventually.of_forall hmem),
    isCompact_trajectoryLimitSet hK (Eventually.of_forall hmem), fun p hp ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := blockCoordinate_cluster_minima_of_unique_first hQ.continuous hK
    (fun n ↦ (hd n).2.1) (fun n ↦ (hd n).1) hp (huniq p.2)
  exact block_derivative_zero_of_minima (hQ p) h₁ h₂

/-- **Constructed full convergence under uniqueness of critical points.** If the compact
initial sublevel has at most one critical point, the actual constructed block-coordinate
path converges to a critical point in that set.
This differs from [paperlib2026r] by constructing the point from the nonempty critical
limit set and applying existing compact unique-cluster convergence, without a supplied
critical point or convergence witness. -/
@[main_result, cite paperlib2026r (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed critical limit from a compact sublevel and critical uniqueness")]
theorem blockCoordinate_trajectory_tendsto_of_unique_critical
    {Q : E × F → ℝ} (p₀ : E × F) (hQ : Differentiable ℝ Q)
    (hK : IsCompact {p | Q p ≤ Q p₀})
    (huniq : ∀ y u v, IsMinOn (fun u ↦ Q (u, y)) univ u →
      IsMinOn (fun u ↦ Q (u, y)) univ v → u = v)
    (hcrit : ∀ p ∈ {p | Q p ≤ Q p₀}, ∀ q ∈ {p | Q p ≤ Q p₀},
      fderiv ℝ Q p = 0 → fderiv ℝ Q q = 0 → p = q) :
    ∃ x : ℕ → E × F, x 0 = p₀ ∧ (∀ n, IsBlockCoordinateUpdate Q (x n) (x (n + 1))) ∧
      ∃ p ∈ {p | Q p ≤ Q p₀}, Tendsto x atTop (𝓝 p) ∧ fderiv ℝ Q p = 0 := by
  obtain ⟨x, hx, hu, hmem, hne, _, hz⟩ := blockCoordinate_critical_trajectory_exists p₀ hQ hK huniq
  obtain ⟨p, hp⟩ := hne
  have hsub := trajectoryLimitSet_subset (l := atTop) hK.isClosed (Eventually.of_forall hmem)
  refine ⟨x, hx, hu, p, hsub hp, hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmem) ?_, hz p hp⟩
  intro q hq hc
  exact hcrit q hq p (hsub hp) (hz q (mem_trajectoryLimitSet.mpr hc)) (hz p hp)

end Normed

end OptimizationDynamics
