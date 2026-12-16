/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Operator.Basic
import OptimizationDynamics.VI.StrongMonotone

/-! # Constructed zeros of continuous strongly monotone Hilbert-space fields -/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {F : H → H} {μ : ℝ}

/-- A continuous positively strongly monotone field on a real Hilbert space has
an actual unique zero. Hilbert reflexivity and the existing coercive VI existence
theorem construct the point; no global Lipschitz estimate or supplied zero is needed. -/
@[main_result, folklore]
theorem exists_unique_zero_of_continuous_of_isStronglyMonotoneOn
    (hcont : Continuous F) (hμ : 0 < μ)
    (hstrong : IsStronglyMonotoneOn μ (fun x ↦ innerSL ℝ (F x)) univ) :
    ∃! p : H, F p = 0 := by
  have hdual : Continuous (fun x ↦ innerSL ℝ (F x)) :=
    (innerSL ℝ).continuous.comp hcont
  obtain ⟨p, hp, huniq⟩ := existsUnique_isVISolution_of_isStronglyMonotoneOn
    convex_univ isClosed_univ Set.univ_nonempty hμ hstrong
    (ContinuousOn.isHemicontinuousOn convex_univ hdual.continuousOn)
  have hpzero : F p = 0 := by
    have hh := congrArg norm (isVISolution_univ_iff.mp hp)
    have hn : ‖F p‖ = 0 := by simpa only [innerSL_apply_norm, norm_zero] using hh
    exact norm_eq_zero.mp hn
  refine ⟨p, hpzero, ?_⟩
  intro y hy
  apply huniq y
  apply isVISolution_univ_iff.mpr
  simp only [hy, map_zero]

end OptimizationDynamics.VI
