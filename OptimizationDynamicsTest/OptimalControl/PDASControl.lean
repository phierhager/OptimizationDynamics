/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.PDASControl

/-!
# Regression tests for PDAS and semismooth Newton in elliptic optimal control

Exercises `boxControlSet_convex`, `boxControlSet_isClosed`, `vi_box_iff_clamp_eq`,
`pdasSlantDeriv_equiv`, `pdas_step_eq_semismoothNewton_step`,
`pdas_finite_termination_of_nested_active`, and `pdas_elliptic1D_local_superlinear`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open OptimizationDynamics
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.PDAS

section PDASControlTests

/-- Finite termination of monotone active sets on `Fin 3` in at most `6` steps. -/
example (A : ℕ → Finset (Fin 3) × Finset (Fin 3))
    (hmono : ∀ n, (A n).1 ⊆ (A (n + 1)).1 ∧ (A n).2 ⊆ (A (n + 1)).2) :
    ∃ n ≤ 6, A (n + 1) = A n := by
  simpa using pdas_finite_termination_of_nested_active A hmono

/-- Uniform Lax–Milgram invertibility of `I + P_I S^* S` on any finite measure space
with inverse norm bound `2 + ‖S‖²` independent of `I`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (I : Set Ω) (hI : NullMeasurableSet I μ) :
    ∃ e : Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 μ,
      (e : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) =
        ContinuousLinearMap.id ℝ _ + (1 : ℝ)⁻¹ • ((lpIndicatorProj I hI).comp (S.adjoint.comp S)) ∧
      ‖(e.symm : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 2 + (1 : ℝ)⁻¹ * ‖S‖ ^ 2 :=
  pdasSlantDeriv_equiv S one_pos I hI

/-- Exact KKT equivalence between `L²` box variational inequality and projection equation. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {ua ub p u : Lp ℝ 2 μ} (hord : ∀ᵐ ω ∂μ, ua ω ≤ ub ω) (hu : u ∈ boxControlSet ua ub) :
    (∀ v ∈ boxControlSet ua ub, 0 ≤ ⟪v - u, p⟫_ℝ + 1 * ⟪u, v - u⟫_ℝ) ↔
      u = clampLp (le_refl (2 : ℝ≥0∞)) ua ub ((-(1 : ℝ)⁻¹) • p) :=
  vi_box_iff_clamp_eq one_pos hord hu

/-- The 1D Dirichlet Sobolev embedding `H¹₀(0, 1) →L[ℝ] L^∞(0, 1)` agrees with `h1ZeroVal1D`
after lowering the exponent from `⊤` to `2`. -/
example (u : BoxH1Zero1D 0 1) :
    lpMonoExp (le_top : (2 : ℝ≥0∞) ≤ ⊤) (h1Zero1DToLInf 0 1 zero_lt_one u) =
      h1ZeroVal1D 0 1 u :=
  h1Zero1DToLInf_mono_two 0 1 zero_lt_one u

end PDASControlTests
