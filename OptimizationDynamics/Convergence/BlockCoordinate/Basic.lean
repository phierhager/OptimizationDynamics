/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected and adapted from PaperLib/Optimization/FirstOrder/AlternatingMinimization/Basic.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026r]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: construct both slice minima from one compact initial sublevel, use the existing
trajectory limit set, and require uniqueness only for the first block at a cluster point.
-/

module

public import OptimizationDynamics.Dynamics.BlockCoordinate
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Constructed exact coordinate minimization from compact sublevels

An attained minimum on a compact sublevel fiber is global on the full coordinate slice:
points outside the sublevel have larger objective value. Repeating this construction
produces the whole trajectory without supplied block minimizers or selection functions.
-/

public section

open Set Filter Topology

namespace OptimizationDynamics

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F]

omit [T2Space E] in
private lemma compact_sublevel_fst_min {Q : E × F → ℝ} {c : ℝ}
    (hlsc : LowerSemicontinuous Q) (hK : IsCompact {z | Q z ≤ c})
    (p : E × F) (hp : Q p ≤ c) :
    ∃ u, Q (u, p.2) ≤ c ∧ IsMinOn (fun u ↦ Q (u, p.2)) univ u := by
  let s := {z | Q z ≤ c} ∩ {z : E × F | z.2 = p.2}
  have hs : IsCompact s := hK.inter_right (isClosed_eq continuous_snd continuous_const)
  have hne : s.Nonempty := ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hmin⟩ := (hlsc.lowerSemicontinuousOn s).exists_isMinOn hne hs
  have hval : Q (q.1, p.2) = Q q := by rw [← hq.2]
  refine ⟨q.1, by rw [hval]; exact hq.1, fun u _ ↦ ?_⟩
  change Q (q.1, p.2) ≤ Q (u, p.2)
  rw [hval]
  by_cases hu : Q (u, p.2) ≤ c
  · exact hmin ⟨hu, rfl⟩
  · exact hq.1.trans (lt_of_not_ge hu).le

omit [T2Space F] in
private lemma compact_sublevel_snd_min {Q : E × F → ℝ} {c : ℝ}
    (hlsc : LowerSemicontinuous Q) (hK : IsCompact {z | Q z ≤ c})
    (p : E × F) (hp : Q p ≤ c) :
    ∃ v, Q (p.1, v) ≤ c ∧ IsMinOn (fun v ↦ Q (p.1, v)) univ v := by
  have hswap : {z : F × E | Q (z.2, z.1) ≤ c} = Prod.swap '' {z | Q z ≤ c} := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.2, z.1), hz, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  have hc : IsCompact {z : F × E | Q (z.2, z.1) ≤ c} := by
    rw [hswap]
    exact hK.image continuous_swap
  exact compact_sublevel_fst_min (Q := fun z : F × E ↦ Q (z.2, z.1))
    (hlsc.comp continuous_swap) hc (p.2, p.1) hp

/-- **Constructed exact coordinate update.** Joint lower semicontinuity and one compact
sublevel construct both full-slice global minima from every pair in that sublevel.
This differs from [paperlib2026r] by constructing the minimizers in Hausdorff topological
blocks, rather than assuming global slice-attainment witnesses or minimizer choices. -/
@[main_result, cite paperlib2026r (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed two-block exact minima and monotone objective values")]
theorem blockCoordinate_update_exists
    {Q : E × F → ℝ} {c : ℝ} (hlsc : LowerSemicontinuous Q)
    (hK : IsCompact {z | Q z ≤ c}) (p : E × F) (hp : Q p ≤ c) :
    ∃ q, IsBlockCoordinateUpdate Q p q ∧ Q q ≤ Q p ∧ Q (q.1, p.2) ≤ Q p := by
  obtain ⟨u, huK, hu⟩ := compact_sublevel_fst_min hlsc hK p hp
  obtain ⟨v, _, hv⟩ := compact_sublevel_snd_min hlsc hK (u, p.2) huK
  have h₁ : Q (u, p.2) ≤ Q p := hu (mem_univ p.1)
  have h₂ : Q (u, v) ≤ Q (u, p.2) := hv (mem_univ p.2)
  exact ⟨(u, v), ⟨hu, hv⟩, h₂.trans h₁, h₁⟩

/-- **Constructed infinite exact block-coordinate path.** One compact initial sublevel
and lower semicontinuity construct every update and keep both full and intermediate
pairs in that compact sublevel.
This differs from [paperlib2026r] by constructing the path on its compact sublevel without
supplied block minima, global selectors, or compactness of all other sublevels. -/
@[main_result, cite paperlib2026r (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed exact coordinate path in a compact initial sublevel")]
theorem blockCoordinate_trajectory_exists
    {Q : E × F → ℝ} (p₀ : E × F) (hlsc : LowerSemicontinuous Q)
    (hK : IsCompact {z | Q z ≤ Q p₀}) :
    ∃ x : ℕ → E × F, x 0 = p₀ ∧ ∀ n, IsBlockCoordinateUpdate Q (x n) (x (n + 1)) ∧
      Q ((x (n + 1)).1, (x n).2) ≤ Q p₀ ∧ Q (x n) ≤ Q p₀ := by
  classical
  let K := {p : E × F // Q p ≤ Q p₀}
  choose next hnext hdec hmid using fun p : K ↦
    blockCoordinate_update_exists hlsc hK p.val p.property
  let T : K → K := fun p ↦ ⟨next p, (hdec p).trans p.property⟩
  let u : ℕ → K := fun n ↦ T^[n] ⟨p₀, le_rfl⟩
  refine ⟨fun n ↦ (u n).val, rfl, fun n ↦ ?_⟩
  have hsucc : u (n + 1) = T (u n) := Function.iterate_succ_apply' T n ⟨p₀, le_rfl⟩
  change IsBlockCoordinateUpdate Q (u n).val (u (n + 1)).val ∧
    Q ((u (n + 1)).val.1, (u n).val.2) ≤ Q p₀ ∧ Q (u n).val ≤ Q p₀
  rw [hsucc]
  exact ⟨hnext (u n), (hmid (u n)).trans (u n).property, (u n).property⟩

end OptimizationDynamics
