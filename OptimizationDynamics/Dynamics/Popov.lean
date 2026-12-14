/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.Module.Defs

/-!
# Popov's method and optimistic gradient

The Popov state stores the anchor and the previous field value. The optimistic
gradient state stores the current and previous query points. At equal steps the
two recursions agree after the change of state described below.
-/

@[expose] public section

namespace OptimizationDynamics

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Popov's past-extragradient step on the whole space, with separate update
and extrapolation steps. The new field value is evaluated once at the query.
See [popov1980] for the original method. -/
def popovStep (γ η : ℝ) (F : H → H) (p : H × H) : H × H :=
  let g := F (p.1 - η • p.2)
  (p.1 - γ • g, g)

/-- The unconstrained optimistic gradient step on the current and previous
query points. -/
def optimisticGradientStep (γ : ℝ) (F : H → H) (w : H × H) : H × H :=
  (w.1 - (2 * γ) • F w.1 + γ • F w.2, w.1)

/-- At equal step sizes, the change of state
`(wₙ, wₙ₋₁) ↦ (wₙ + γ F(wₙ₋₁), F(wₙ₋₁))` intertwines the optimistic gradient
step and the unconstrained Popov step. The initial register follows from this
change of state.
See [hsieh2019] for the relationship with past extragradient. -/
@[main_result, cite hsieh2019 "Past extragradient and optimistic gradient" (relation := exact)]
theorem semiconj_optimisticGradientStep_popovStep (γ : ℝ) (F : H → H) :
    Function.Semiconj (fun w : H × H ↦ (w.1 + γ • F w.2, F w.2))
      (optimisticGradientStep γ F) (popovStep γ γ F) := by
  intro w
  simp only [optimisticGradientStep, popovStep, add_sub_cancel_right, Prod.mk.injEq, and_true]
  module

/-- With the corresponding initialization, the Popov query points are exactly
the optimistic-gradient iterates. -/
theorem popov_query_eq_optimistic_iterate (γ : ℝ) (F : H → H) (w₀ : H) (n : ℕ) :
    let p := (popovStep γ γ F)^[n] (w₀ + γ • F w₀, F w₀)
    p.1 - γ • p.2 = ((optimisticGradientStep γ F)^[n] (w₀, w₀)).1 := by
  have h := (semiconj_optimisticGradientStep_popovStep γ F).iterate_right n (w₀, w₀)
  dsimp only at h ⊢
  rw [← h, add_sub_cancel_right]

alias ogdaStep := optimisticGradientStep

alias pastExtragradientStep := popovStep

alias semiconj_ogdaStep_pastExtragradientStep := semiconj_optimisticGradientStep_popovStep

alias pastExtragradient_query_eq_ogdaIterate := popov_query_eq_optimistic_iterate

end OptimizationDynamics
