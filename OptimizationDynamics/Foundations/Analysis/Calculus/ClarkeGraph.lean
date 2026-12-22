/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/Optimization/VariationalAnalysis/ClarkeJacobian.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026h]).
The upstream project is distributed under Apache 2.0.
Changes: selected scalar graph proof, arbitrary nontrivial filters and pointwise dual
convergence, weak-star graph closedness, shared limiting-subgradient bridge,
Lean/mathlib v4.34.1 imports, namespace, provenance, and statement pins.
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import OptimizationDynamics.Meta.Provenance

/-!
# Weak-star closed graphs of Clarke gradients and limiting subgradients

Clarke gradient membership passes to limits of points and pointwise limits of continuous
dual functionals along any nontrivial filter. Retaining the extended-real directional
bounds gives a closed graph for every real function, without local Lipschitz continuity,
in the product of the point topology and the existing `WeakDual` topology. The shared
norm-limiting subdifferential of every real function is included in its Clarke gradient.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace OptimizationDynamics.VariationalAnalysis

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ereal_limsup_le {α : Type*} {l : Filter α} [l.NeBot] {u : α → EReal} {b : EReal}
    (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  rw [← Filter.limsup_const (f := l) b, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-- **Pointwise dual graph stability.** Clarke gradients are stable under point and pointwise
continuous-dual convergence along any nontrivial filter, for every real function.
This differs from [paperlib2026h] by retaining extended-real directional bounds, removing
local Lipschitz continuity, allowing eventual membership and arbitrary nets, and using
real seminormed spaces. -/
@[main_result, cite paperlib2026h (relation := adapted)]
theorem mem_clarkeSubdiff_of_tendsto_apply {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : E → ℝ} {z : ι → E} {x : E} {ξs : ι → StrongDual ℝ E} {ξ : StrongDual ℝ E}
    (hz : Tendsto z l (𝓝 x)) (hξs : ∀ᶠ i in l, ξs i ∈ clarkeSubdiff f (z i))
    (hξ : ∀ v, Tendsto (fun i ↦ ξs i v) l (𝓝 (ξ v))) : ξ ∈ clarkeSubdiff f x := by
  intro v
  by_contra h
  obtain ⟨a, ha, haξ⟩ := EReal.exists_between_coe_real (lt_of_not_ge h)
  have hlt : Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) < (a : EReal) := ha
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 (eventually_lt_of_limsup_lt hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hle : ∀ p ∈ Metric.ball x r ×ˢ V,
      (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) ≤ (a : EReal) :=
    fun p hp ↦ le_of_lt (hUV ⟨hball hp.1, hp.2⟩)
  have hbound : ∀ᶠ i in l, ξs i v ≤ a := by
    filter_upwards [hξs, hz.eventually (Metric.ball_mem_nhds x hr)] with i hmem hi
    exact EReal.coe_le_coe_iff.1 ((hmem v).trans (clarkeDirDeriv_def f (z i) v ▸
      ereal_limsup_le (Filter.mem_of_superset
        (Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hi) hV) fun _ hp ↦ hle _ hp)))
  exact (EReal.coe_lt_coe_iff.mp haξ).not_ge (le_of_tendsto (hξ v) hbound)

/-- Norm-convergent dual nets are a special case of pointwise graph stability. -/
theorem mem_clarkeSubdiff_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : E → ℝ} {z : ι → E} {x : E} {ξs : ι → StrongDual ℝ E} {ξ : StrongDual ℝ E}
    (hz : Tendsto z l (𝓝 x))
    (hξs : ∀ i, ξs i ∈ clarkeSubdiff f (z i)) (hξ : Tendsto ξs l (𝓝 ξ)) :
    ξ ∈ clarkeSubdiff f x :=
  mem_clarkeSubdiff_of_tendsto_apply hz (Eventually.of_forall hξs) fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ).comp hξ

/-- Weak-star convergent dual nets preserve Clarke membership for every real function. -/
theorem mem_clarkeSubdiff_of_tendsto_weakDual {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : E → ℝ} {z : ι → E} {x : E} {ξs : ι → WeakDual ℝ E} {ξ : WeakDual ℝ E}
    (hz : Tendsto z l (𝓝 x))
    (hξs : ∀ᶠ i in l, WeakDual.toStrongDual (ξs i) ∈ clarkeSubdiff f (z i))
    (hξ : Tendsto ξs l (𝓝 ξ)) : WeakDual.toStrongDual ξ ∈ clarkeSubdiff f x :=
  mem_clarkeSubdiff_of_tendsto_apply hz hξs fun v ↦
    ((WeakDual.eval_continuous v).tendsto ξ).comp hξ

/-- **Weak-star closed Clarke graph.** Every real function has a Clarke graph closed in the
product of the point topology and the existing weak dual. No local Lipschitz continuity,
finite dimensionality, completeness, reflexivity, or dual norm convergence is needed. -/
@[main_result, folklore]
theorem isClosed_graph_weakDual_clarkeSubdiff (f : E → ℝ) :
    IsClosed {p : E × WeakDual ℝ E | WeakDual.toStrongDual p.2 ∈ clarkeSubdiff f p.1} := by
  rw [isClosed_iff_forall_filter]
  intro p l hl hset hp
  let : l.NeBot := hl
  exact mem_clarkeSubdiff_of_tendsto_weakDual
    ((continuous_fst.tendsto p).mono_left hp) (le_principal_iff.mp hset)
    ((continuous_snd.tendsto p).mono_left hp)

/-- **Limiting-to-Clarke inclusion.** Norm-limiting subgradients of every real function belong
to its existing Clarke generalized gradient, without local Lipschitz continuity. The limiting
subdifferential still uses norm-sequential convergence and finite energy values. -/
@[main_result, folklore]
theorem limitingSubdiff_coe_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    limitingSubdiff (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdiff f x := by
  rintro ξ ⟨_, _, u, η, hmem, hu, _, hη⟩
  exact mem_clarkeSubdiff_of_tendsto hu
    (fun n ↦ frechetSubdiff_coe_subset_clarkeSubdiff f (u n) (hmem n)) hη

/-- The local Lipschitz constant bounds every norm-limiting subgradient. -/
theorem IsLocallyLipschitzWithAt.norm_le_of_mem_limitingSubdiff {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x) : ‖ξ‖ ≤ K :=
  hf.norm_le_of_mem_clarkeSubdiff
    (limitingSubdiff_coe_subset_clarkeSubdiff f x hξ)

/-- **Limiting subdifferential of the norm.** At zero, the norm-limiting subdifferential
of the norm is exactly the closed dual unit ball, on any real seminormed space. -/
@[main_result, folklore]
theorem limitingSubdiff_norm_zero :
    limitingSubdiff (fun y : E ↦ (‖y‖ : EReal)) 0 = {ξ : StrongDual ℝ E | ‖ξ‖ ≤ 1} := by
  apply Set.Subset.antisymm
  · exact fun _ hξ ↦ (isLocallyLipschitzWithAt_norm (0 : E)).norm_le_of_mem_limitingSubdiff hξ
  · intro ξ hξ
    apply frechetSubdiff_subset_limitingSubdiff
    apply mem_frechetSubdiff_of_subgradient (by simp) (by simp)
    intro y
    simp only [norm_zero, EReal.toReal_coe, zero_add, sub_zero, EReal.coe_le_coe_iff]
    exact ((Real.le_norm_self _).trans (ξ.le_opNorm y)).trans
      ((mul_le_mul_of_nonneg_right hξ (norm_nonneg y)).trans_eq (one_mul _))

end OptimizationDynamics.VariationalAnalysis
