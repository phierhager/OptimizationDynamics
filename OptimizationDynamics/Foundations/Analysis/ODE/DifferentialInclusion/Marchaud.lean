/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Topology.SetValued
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.LinearGrowth

/-! # Classical Marchaud maps and actual forward solutions

The original correspondence conditions use native upper hemicontinuity and compact
convex values, together with a global linear velocity bound. The existence engine
is proved before selecting an actual trajectory. A closed-graph factory derives
upper hemicontinuity using the existing compact-tube theorem.
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.Correspondence
open scoped Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical Marchaud correspondence data. This differs from [paperlib2026af] by
using native upper hemicontinuity and compact fibers and requiring a global linear
growth bound, rather than only local boundedness and a closed graph. -/
@[cite paperlib2026af "MarchaudMaps" (relation := adapted)]
structure IsMarchaudMap (F : E → Set E) : Prop where
  nonempty : ∀ x, (F x).Nonempty
  convex : ∀ x, Convex ℝ (F x)
  isCompact : ∀ x, IsCompact (F x)
  upperHemicontinuous : UpperHemicontinuous F
  linearGrowth : ∃ C : NNReal, ∀ x v, v ∈ F x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖)

/-- Every Marchaud fiber is closed. -/
theorem IsMarchaudMap.isClosed {F : E → Set E} (hf : IsMarchaudMap F) (x : E) :
    IsClosed (F x) := (hf.isCompact x).isClosed

/-- A growth coefficient selected from the original regularity data. -/
@[expose, folklore]
noncomputable def IsMarchaudMap.growthCoefficient {F : E → Set E} (hf : IsMarchaudMap F) : NNReal :=
  hf.linearGrowth.choose

/-- The selected coefficient bounds all original graph velocities. -/
theorem IsMarchaudMap.norm_le_growthCoefficient {F : E → Set E} (hf : IsMarchaudMap F)
    (x v : E) (hv : v ∈ F x) : ‖v‖ ≤ (hf.growthCoefficient : ℝ) * (1 + ‖x‖) :=
  hf.linearGrowth.choose_spec x v hv

/-- **Marchaud data from an original closed graph and linear growth.** On finite-dimensional
spaces the velocity bound gives compact fibers and compact local image bounds. This differs from
[paperlib2026af] by deriving native upper hemicontinuity through the existing compact
tube criterion and retaining the original global linear-growth condition. -/
@[main_result, cite paperlib2026af "MarchaudMaps" (relation := adapted)]
theorem isMarchaudMap_of_isClosed_graph [FiniteDimensional ℝ E] {F : E → Set E}
    (hne : ∀ x, (F x).Nonempty) (hconv : ∀ x, Convex ℝ (F x))
    (hgraph : IsClosed {p : E × E | p.2 ∈ F p.1})
    {C : NNReal} (hbound : ∀ x v, v ∈ F x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖)) :
    IsMarchaudMap F := by
  have hclosed (x : E) : IsClosed (F x) :=
    hgraph.preimage (continuous_const.prodMk continuous_id)
  have hcompact (x : E) : IsCompact (F x) :=
    (isCompact_closedBall (0 : E) ((C : ℝ) * (1 + ‖x‖))).of_isClosed_subset (hclosed x)
      fun v hv ↦ by simpa only [mem_closedBall, dist_zero_right] using hbound x v hv
  refine ⟨hne, hconv, hcompact, ?_, ⟨C, hbound⟩⟩
  rw [upperHemicontinuous_iff]
  intro x
  apply upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact hgraph
      (isCompact_closedBall (0 : E) ((C : ℝ) * (2 + ‖x‖)))
  filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
  intro v hv
  have hdist : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy
  have hnorm : ‖y‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le y x]
  have hvel := (hbound y v hv).trans (mul_le_mul_of_nonneg_left
    (show 1 + ‖y‖ ≤ 2 + ‖x‖ by linarith) C.coe_nonneg)
  simpa only [mem_closedBall, dist_zero_right] using hvel

/-- The original Marchaud-map data construct a global forward solution and a quantitative
growth envelope. This differs from [paperlib2026af] by applying a proved raw existence
engine, rather than exposing only the correspondence and solution interfaces. -/
@[cite paperlib2026af "MarchaudMaps and Solutions" (relation := adapted)]
theorem IsMarchaudMap.exists_global_solution [FiniteDimensional ℝ E] {F : E → Set E}
    (hf : IsMarchaudMap F) (s : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      (∀ t ≥ s, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp ((hf.growthCoefficient : ℝ) * (t - s))) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) :=
  exists_marchaud_differential_inclusion_solution hf.upperHemicontinuous hf.nonempty
    hf.isClosed hf.convex hf.norm_le_growthCoefficient s x₀

/-- An actual Marchaud trajectory selected from public proved global existence. This differs from
[paperlib2026af] by constructing the native curve from the original correspondence
conditions; a trajectory or solution family is not supplied. -/
@[expose, cite paperlib2026af "MarchaudMaps and Solutions" (relation := adapted)]
noncomputable def IsMarchaudMap.solution [FiniteDimensional ℝ E] {F : E → Set E}
    (hf : IsMarchaudMap F) (s : ℝ) (x₀ : E) : ℝ → E :=
  (hf.exists_global_solution s x₀).choose

/-- The actual selected path has its initial value, local native absolute continuity and
Lipschitz regularity, derived norm envelope and the original a.e. forward inclusion. -/
theorem IsMarchaudMap.solution_spec [FiniteDimensional ℝ E] {F : E → Set E}
    (hf : IsMarchaudMap F) (s : ℝ) (x₀ : E) :
    hf.solution s x₀ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval (hf.solution s x₀) s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K (hf.solution s x₀) (Icc s T)) ∧
      (∀ t ≥ s, ‖hf.solution s x₀ t‖ + 1 ≤
        (‖x₀‖ + 1) * Real.exp ((hf.growthCoefficient : ℝ) * (t - s))) ∧
      ∀ᵐ t ∂volume.restrict (Ici s),
        ∃ v, HasDerivAt (hf.solution s x₀) v t ∧ v ∈ F (hf.solution s x₀ t) :=
  (hf.exists_global_solution s x₀).choose_spec

end ODE
