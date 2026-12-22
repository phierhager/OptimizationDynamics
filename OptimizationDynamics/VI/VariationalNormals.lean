/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.NormalConeCharacterization
public import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Meta.Provenance

/-!
# Variational normal cones agree with the existing convex normal cone

On a convex set at a feasible point, regular, norm-limiting, and dual Clarke normals are
the existing continuous-dual normal cone. Feasibility is explicit: the existing polar cone
is defined outside the set as well, whereas regular normals are empty there.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}

/-- **Convex normal agreement.** At a feasible point of a convex set, regular and
norm-limiting normal cones both agree with the existing dual normal cone. Closedness and
completeness are unnecessary; feasibility is retained explicitly. -/
@[main_result, folklore]
theorem variationalNormalCones_eq_normalCone (hs : Convex ℝ s) (hx : x ∈ s) :
    VariationalAnalysis.frechetNormalCone s x = normalCone s x ∧
      VariationalAnalysis.limitingNormalCone s x = normalCone s x := by
  have heq : VariationalAnalysis.frechetNormalCone s x = normalCone s x := by
    ext ξ
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hs hx]
    exact ⟨fun h _ hy ↦ h _ hy, fun h y hy ↦ h hy⟩
  exact ⟨heq, (VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hs hx).trans
    heq⟩

/-- **Clarke normal agreement.** At a feasible point of a convex set, the guarded
continuous-dual Clarke normal is exactly the existing global-polar normal cone. -/
@[main_result, folklore]
theorem dualClarkeNormalCone_eq_normalCone (hs : Convex ℝ s) (hx : x ∈ s) :
    VariationalAnalysis.dualClarkeNormalCone s x = normalCone s x := by
  ext ξ
  rw [VariationalAnalysis.mem_dualClarkeNormalCone_iff_of_convex hs hx]
  exact ⟨fun h _ hy ↦ h _ hy, fun h y hy ↦ h hy⟩

end OptimizationDynamics.VI
