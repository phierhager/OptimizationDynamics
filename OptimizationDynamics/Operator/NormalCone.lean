/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent
public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Meta.Provenance

/-!
# Normal cone operators and metric projections

The Hilbert normal cone operator is the existing dual normal cone pulled back by `innerSL`, with
empty values outside the feasible set. Its resolvent is the metric projection at every positive
parameter. This identifies the library's variational inequality with a zero of a sum of graphs.

## References

* [bauschke2017], normal cones and resolvents.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Set H}
  {P F : H → H} {γ : ℝ} {x : H}

/-- The normal cone operator of `s`, identified with the Hilbert space via Riesz. -/
def normalCone (s : Set H) : SetValuedOperator H :=
  fun x ↦ {u | x ∈ s ∧ innerSL ℝ u ∈ OptimizationDynamics.normalCone s x}

theorem isMonotone_normalCone (s : Set H) : (normalCone s).IsMonotone := by
  intro x y u v hu hv
  have h := sub_apply_sub_nonneg_of_mem_normalCone hu.1 hv.1 hu.2 hv.2
  simpa only [← map_sub, innerSL_apply_apply] using h

/-- The metric projection is the resolvent of a normal cone at every positive parameter.
See [bauschke2017] for the projection–resolvent identity. -/
@[main_result, cite bauschke2017 "Resolvent of a normal cone" (relation := exact)]
theorem isResolvent_normalCone (hP : IsMetricProjection s P) (hγ : 0 < γ) :
    (normalCone s).IsResolvent γ P := by
  intro x
  refine (mem_resolvent_iff hγ.ne').mpr ⟨hP.mem x, ?_⟩
  rw [map_smul]
  exact smul_mem_normalCone (hP.innerSL_sub_mem_normalCone x) (inv_nonneg.mpr hγ.le)

/-- A nonempty closed convex set in a Hilbert space has a maximal monotone normal cone.
See [bauschke2017] for maximality of normal cones. -/
@[main_result, cite bauschke2017 "Maximal monotonicity of normal cones" (relation := exact)]
theorem isMaximallyMonotone_normalCone [CompleteSpace H] (hne : s.Nonempty)
    (hc : IsClosed s) (hs : Convex ℝ s) : (normalCone s).IsMaximallyMonotone :=
  (isMonotone_normalCone s).isMaximallyMonotone_of_isResolvent one_pos
    (isResolvent_normalCone (isMetricProjection_metricProjection hne hc.isComplete hs) one_pos)

/-- A variational inequality is the zero inclusion for the sum of the field and the normal cone. -/
theorem isVISolution_iff_mem_zeros_add_normalCone :
    IsVISolution (fun y ↦ innerSL ℝ (F y)) s x ↔
      x ∈ ((ofFunction F).add (normalCone s)).zeros := by
  rw [isVISolution_iff_neg_mem_normalCone]
  constructor
  · intro ⟨hx, h⟩
    exact ⟨F x, rfl, -F x, ⟨hx, by rwa [map_neg]⟩, add_neg_cancel _⟩
  · rintro ⟨u, hu, v, ⟨hx, hv⟩, e⟩
    change u = F x at hu
    subst u
    have hv' : v = -F x := eq_neg_of_add_eq_zero_right e
    rw [hv', map_neg] at hv
    exact ⟨hx, hv⟩

end OptimizationDynamics.SetValuedOperator

namespace OptimizationDynamics

alias SetValuedOperator.projection_isResolvent_normalCone :=
  OptimizationDynamics.SetValuedOperator.isResolvent_normalCone

end OptimizationDynamics
