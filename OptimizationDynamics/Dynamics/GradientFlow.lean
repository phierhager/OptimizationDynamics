/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient-flow energy identities
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A forward solution of `ẋ = -F(x)` on `[0, ∞)`; for a gradient field this
is a gradient flow. The equation at the initial time uses the right derivative. -/
def IsGradientFlow (F : H → H) (x : ℝ → H) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (-F (x t)) (Ici 0) t

namespace IsGradientFlow

variable {F : H → H} {x : ℝ → H} {f : H → ℝ} {p : H} {t μ : ℝ}

/-- **Objective dissipation.** Along the gradient flow of `f`, the derivative of
the objective is minus the squared norm of the gradient.
See [ambrosio2008] for the Hilbert-space energy identity. -/
@[main_result, cite ambrosio2008 "Chapter 1, gradient flows in Hilbert spaces" (relation := exact)]
theorem energy_dissipation (h : IsGradientFlow F x)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ f (x s)) (-‖F (x t)‖ ^ 2) (Ici 0) t := by
  have hcomp := (hF (x t)).comp_hasDerivWithinAt t (h t ht)
  have hderiv : HasDerivWithinAt (fun s ↦ f (x s))
      (innerSL ℝ (F (x t)) (-F (x t))) (Ici 0) t := hcomp
  simpa only [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq] using hderiv

/-- The derivative of half the squared distance to a fixed comparator. -/
theorem hasDerivWithinAt_half_norm_sub_sq (h : IsGradientFlow F x) (p : H) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ‖x s - p‖ ^ 2 / 2) (-⟪F (x t), x t - p⟫_ℝ) (Ici 0) t := by
  have hd : HasDerivWithinAt (fun s ↦ x s - p) (-F (x t)) (Ici 0) t := (h t ht).sub_const p
  convert hd.norm_sq.div_const 2 using 1
  rw [inner_neg_right, real_inner_comm (F (x t)) (x t - p)]
  ring

end IsGradientFlow
@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.hasDerivWithinAt_objective :=
  IsGradientFlow.energy_dissipation

@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.energyDissipation := OptimizationDynamics.IsGradientFlow.energy_dissipation

end OptimizationDynamics
