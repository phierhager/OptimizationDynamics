/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.VI.TopologicalExistence
import OptimizationDynamics.Meta.Provenance

/-!
# Existence of continuous variational inequalities

On a nonempty compact convex domain in an arbitrary real normed space, every continuous
dual-valued field has a Stampacchia solution. Ky Fan's inequality applies to the affine
displacement pairing. Neither monotonicity nor finite-dimensionality is required.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous variational inequality on a nonempty compact convex domain of any real normed
space has a solution. Ky Fan's inequality supplies the solution without monotonicity. -/
@[main_result, folklore]
theorem exists_isVISolution_of_continuousOn {s : Set E} (hconv : Convex ℝ s)
    (hcomp : IsCompact s) (hne : s.Nonempty) {F : E → StrongDual ℝ E}
    (hf : ContinuousOn F s) : ∃ x, IsVISolution F s x := by
  obtain ⟨x, hx, h⟩ := exists_linearPairing_vi hconv hcomp hne
    (F := fun x ↦ (F x).toLinearMap)
    (fun y _ ↦ ContinuousOn.lowerSemicontinuousOn
      (hf.clm_apply (continuous_id.sub continuous_const).continuousOn))
  exact ⟨x, hx, fun y hy ↦ h y hy⟩

end OptimizationDynamics.VI
