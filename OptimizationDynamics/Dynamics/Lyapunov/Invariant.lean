/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Dynamics.OmegaLimit
import OptimizationDynamics.Dynamics.LimitSet

/-!
# LaSalle's invariance principle

On a compact forward-invariant set, a nonincreasing Lyapunov function is
constant on each omega-limit set. Every entire orbit through an omega-limit
point lies in the zero-dissipation set, giving the usual invariant-set
conclusion and eventual attraction to its open neighborhoods.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {X : Type*} [TopologicalSpace X] {ϕ : Flow ℝ X} {K : Set X}
  {V D : X → ℝ} {x : X}

/-- The largest invariant subset of a set under a flow. -/
def invariantPart {T : Type*} [TopologicalSpace T] [AddZero T]
    (ϕ : Flow T X) (s : Set X) : Set X :=
  {p | ∀ t, ϕ t p ∈ s}

theorem invariantPart_subset {T : Type*} [TopologicalSpace T] [AddZero T]
    (ϕ : Flow T X) (s : Set X) : invariantPart ϕ s ⊆ s := by
  intro p hp
  simpa using hp (0 : T)

theorem isInvariant_invariantPart {T : Type*} [TopologicalSpace T] [AddMonoid T]
    (ϕ : Flow T X) (s : Set X) : IsInvariant ϕ (invariantPart ϕ s) := by
  intro t p hp a
  simpa only [Flow.map_add] using hp (a + t)

theorem IsInvariant.subset_invariantPart {T : Type*} [TopologicalSpace T] [AddZero T]
    {ϕ : Flow T X} {s u : Set X} (hs : IsInvariant ϕ s) (hsub : s ⊆ u) : s ⊆ invariantPart ϕ u :=
  fun _ hp t ↦ hsub (hs t hp)

private theorem eventually_mem_orbit (hK : IsForwardInvariant ϕ K) (hx : x ∈ K) :
    ∀ᶠ t : ℝ in atTop, ϕ t x ∈ K :=
  (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hK ht hx

/-- A continuous nonincreasing Lyapunov function is constant on the omega-limit
set of a trajectory contained in a compact set. -/
theorem exists_tendsto_lyapunov_and_eq_on_omegaLimit [T2Space X] (hK : IsCompact K)
    (hforward : IsForwardInvariant ϕ K) (hx : x ∈ K) (hV : ContinuousOn V K)
    (hdec : AntitoneOn (fun t : ℝ ↦ V (ϕ t x)) (Ici 0)) :
    ∃ c : ℝ, Tendsto (fun t : ℝ ↦ V (ϕ t x)) atTop (𝓝 c) ∧
      ∀ p ∈ omegaLimit atTop ϕ {x}, V p = c := by
  let g (t : ℝ) := V (ϕ (max t 0) x)
  have hg : Antitone g :=
    fun a b hab ↦ hdec (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ hab)
  have hb : BddBelow (range g) :=
    (hK.bddBelow_image hV).mono (by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, hforward (le_max_right _ _) hx, rfl⟩)
  have htend : Tendsto (fun t : ℝ ↦ V (ϕ t x)) atTop (𝓝 (⨅ t, g t)) := by
    refine (tendsto_atTop_ciInf hg hb).congr' ?_
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [g, max_eq_left ht]
  refine ⟨_, htend, ?_⟩
  intro p hp
  have hp' := (mem_omegaLimit_singleton_iff_mapClusterPt atTop ϕ x p).mp hp
  have htail := eventually_mem_orbit hforward hx
  have hmem := hK.isClosed.mem_of_mapClusterPt hp' htail
  have hcomp := hp'.tendsto_comp' ((hV p hmem).mono_left
    (inf_le_inf_left _ (le_principal_iff.mpr htail)))
  exact eq_of_nhds_neBot (ClusterPt.mono hcomp htend)

private theorem hasDerivAt_lyapunov_shift (hK : IsForwardInvariant ϕ K) (hx : x ∈ K)
    (hD : ∀ p ∈ K, HasDerivAt (fun t : ℝ ↦ V (ϕ t p)) (-(D p)) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ V (ϕ s x)) (-(D (ϕ t x))) t := by
  have hf : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hd : HasDerivAt (fun s : ℝ ↦ V (ϕ s (ϕ t x))) (-(D (ϕ t x))) (t - t) := by
    simpa only [sub_self] using hD (ϕ t x) (hK ht hx)
  have hcomp := hd.comp_of_eq t hf (show t - t = (fun s : ℝ ↦ s - t) t from rfl)
  simpa only [Function.comp_def, ← Flow.map_add, sub_add_cancel, mul_one] using hcomp

/-- LaSalle's invariance principle for a continuous flow on a compact forward-
invariant set. Every point in the omega-limit set belongs to the largest
invariant subset of the zero-dissipation set, as in [lasalle1960]. -/
@[main_result, cite lasalle1960 "Invariance principle for autonomous flows"
  (relation := generalizes)]
theorem omegaLimit_subset_invariantPart_zero_dissipation [T2Space X]
    (hK : IsCompact K) (hforward : IsForwardInvariant ϕ K) (hx : x ∈ K)
    (hV : ContinuousOn V K)
    (hD : ∀ p ∈ K, HasDerivAt (fun t : ℝ ↦ V (ϕ t p)) (-(D p)) 0)
    (hDnonneg : ∀ p ∈ K, 0 ≤ D p) :
    omegaLimit atTop ϕ {x} ⊆ invariantPart ϕ (K ∩ {p | D p = 0}) := by
  have hder t (ht : 0 ≤ t) := hasDerivAt_lyapunov_shift hforward hx hD ht
  have hdec : AntitoneOn (fun t : ℝ ↦ V (ϕ t x)) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hder t ht').deriv]
      exact neg_nonpos.mpr (hDnonneg _ (hforward ht' hx))
  obtain ⟨c, _, hc⟩ := exists_tendsto_lyapunov_and_eq_on_omegaLimit hK hforward hx hV hdec
  have hinv : IsInvariant ϕ (omegaLimit atTop ϕ {x}) := ϕ.isInvariant_omegaLimit atTop {x}
    (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id)
  have hsub : omegaLimit atTop ϕ {x} ⊆ K := by
    rw [← trajectoryLimitSet_flow_eq]
    exact trajectoryLimitSet_subset hK.isClosed (eventually_mem_orbit hforward hx)
  apply IsInvariant.subset_invariantPart hinv
  intro p hp
  refine ⟨hsub hp, ?_⟩
  have heq : (fun t : ℝ ↦ V (ϕ t p)) = fun _ ↦ c :=
    funext fun t ↦ hc _ (hinv t hp)
  have hzero := hD p (hsub hp)
  rw [heq] at hzero
  simpa using hzero.unique (hasDerivAt_const 0 c)

/-- A LaSalle trajectory eventually enters each open neighborhood of the
largest invariant set with zero dissipation. -/
theorem eventually_mem_of_invariantPart_zero_dissipation_subset [T2Space X]
    (hK : IsCompact K) (hforward : IsForwardInvariant ϕ K) (hx : x ∈ K)
    (hV : ContinuousOn V K)
    (hD : ∀ p ∈ K, HasDerivAt (fun t : ℝ ↦ V (ϕ t p)) (-(D p)) 0)
    (hDnonneg : ∀ p ∈ K, 0 ≤ D p) {U : Set X} (hU : IsOpen U)
    (hsub : invariantPart ϕ (K ∩ {p | D p = 0}) ⊆ U) :
    ∀ᶠ t : ℝ in atTop, ϕ t x ∈ U := by
  apply eventually_mem_of_trajectoryLimitSet_subset hK (eventually_mem_orbit hforward hx) hU
  rw [trajectoryLimitSet_flow_eq]
  exact (omegaLimit_subset_invariantPart_zero_dissipation hK hforward hx hV hD hDnonneg).trans hsub

/-- A continuous nonincreasing Lyapunov function with a strict minimum at
`p` gives stability relative to a compact forward-invariant set. Every
neighborhood of `p` contains all forward orbits from a relative
neighborhood of `p` in `K`. -/
theorem eventually_forall_forward_mem_of_strict_lyapunov_minimum
    (hK : IsCompact K) (hforward : IsForwardInvariant ϕ K) {p : X} (hp : p ∈ K)
    (hV : ContinuousOn V K) (hmin : ∀ q ∈ K, q ≠ p → V p < V q)
    (hdec : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → V (ϕ t q) ≤ V q)
    {U : Set X} (hU : IsOpen U) (hpU : p ∈ U) :
    ∀ᶠ q in 𝓝[K] p, ∀ t : ℝ, 0 ≤ t → ϕ t q ∈ U := by
  have hcompact : IsCompact (K \ U) := hK.diff hU
  by_cases h : (K \ U).Nonempty
  · obtain ⟨r, hr, hVr⟩ := hcompact.exists_isMinOn h (hV.mono sdiff_subset)
    have hstrict : V p < V r := hmin r hr.1 fun heq ↦ hr.2 (heq ▸ hpU)
    have hnear := (hV p hp).tendsto.eventually_lt_const hstrict
    filter_upwards [self_mem_nhdsWithin, hnear] with q hq hqV
    intro t ht
    by_contra htU
    exact (hVr ⟨hforward ht hq, htU⟩).not_gt ((hdec q hq t ht).trans_lt hqV)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact fun t ht ↦ not_not.mp fun htU ↦ h ⟨_, hforward ht hq, htU⟩

alias lasalleInvariancePrinciple :=
  omegaLimit_subset_invariantPart_zero_dissipation

end OptimizationDynamics
