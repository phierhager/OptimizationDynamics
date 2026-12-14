/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import OptimizationDynamics.Sequences.Recurrence
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Contraction toward a point

A sequence that contracts toward a point `a` at every step,
`dist (x (k + 1)) a ≤ q dist (x k) a`, converges to `a` geometrically
(`le_pow_mul_of_le_mul` gives `dist (x k) a ≤ q ^ k dist (x 0) a`). Unlike mathlib's
`ContractingWith`, which asks the update map to be a global contraction and then produces its
fixed point (`ContractingWith.tendsto_iterate_fixedPoint`), only contraction toward the given
point is required. This is what a forward step `z ↦ z - γ T z` provides for an operator that is
strongly monotone and Lipschitz *at the solution `a`*.

## Main results

* `tendsto_of_dist_succ_le_mul`: one-step contraction toward `a` with factor `q < 1` implies
  convergence to `a`.
* `norm_sub_smul_sub_sq_le`: the one-step estimate of a forward step in a real inner product
  space, `‖z - γ T z - a‖² ≤ (1 - 2γμ + γ²L²) ‖z - a‖²`.
* `one_sub_two_mul_mul_add_sq_mul_lt_one`: the factor is `< 1` for `0 < γ < 2μ / L²`.
* `tendsto_of_forall_eq_sub_smul`: forward-step iterates converge to `a`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

/-- **One-step contraction toward a point**: if `dist (x (k + 1)) a ≤ q dist (x k) a` with
`0 ≤ q < 1`, then `x k → a`; the rate is geometric, `dist (x k) a ≤ q ^ k dist (x 0) a`
(`le_pow_mul_of_le_mul`). -/
theorem tendsto_of_dist_succ_le_mul {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {a : X}
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (h : ∀ k, dist (x (k + 1)) a ≤ q * dist (x k) a) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (le_pow_mul_of_le_mul (u := fun k ↦ dist (x k) a) hq h) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (dist (x 0) a)

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {z a : H}
  {γ μ L q : ℝ}

/-- **One-step estimate of a forward step.** If `T` is `μ`-strongly monotone toward `a` at `z`,
`μ ‖z - a‖² ≤ ⟪T z, z - a⟫`, and `‖T z‖² ≤ L² ‖z - a‖²`, then for `γ ≥ 0`
`‖z - γ T z - a‖² ≤ (1 - 2γμ + γ²L²) ‖z - a‖²`. -/
theorem norm_sub_smul_sub_sq_le (hγ : 0 ≤ γ) (hmono : μ * ‖z - a‖ ^ 2 ≤ ⟪T z, z - a⟫_ℝ)
    (hlip : ‖T z‖ ^ 2 ≤ L ^ 2 * ‖z - a‖ ^ 2) :
    ‖z - γ • T z - a‖ ^ 2 ≤ (1 - 2 * γ * μ + γ ^ 2 * L ^ 2) * ‖z - a‖ ^ 2 := by
  have h : z - γ • T z - a = (z - a) - γ • T z := by abel
  rw [h, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  nlinarith [mul_le_mul_of_nonneg_left hmono hγ, mul_le_mul_of_nonneg_left hlip (sq_nonneg γ)]

/-- The forward-step factor is a contraction for small steps: if `γ > 0`, `L > 0` and
`γ < 2μ / L²`, then `1 - 2γμ + γ²L² < 1`. -/
theorem one_sub_two_mul_mul_add_sq_mul_lt_one (hγ : 0 < γ) (hL : 0 < L)
    (hγμ : γ < 2 * μ / L ^ 2) : 1 - 2 * γ * μ + γ ^ 2 * L ^ 2 < 1 := by
  have hL2 : 0 < L ^ 2 := by positivity
  have : γ * L ^ 2 < 2 * μ := (lt_div_iff₀ hL2).mp hγμ
  nlinarith

/-- **Forward-step contraction in norm form**: under the assumptions of `norm_sub_smul_sub_sq_le`,
with `q ≥ 0` and `q² = 1 - 2γμ + γ²L²`, `‖z - γ T z - a‖ ≤ q ‖z - a‖`. -/
theorem norm_sub_smul_sub_le (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hqsq : q ^ 2 = 1 - 2 * γ * μ + γ ^ 2 * L ^ 2) (hmono : μ * ‖z - a‖ ^ 2 ≤ ⟪T z, z - a⟫_ℝ)
    (hlip : ‖T z‖ ^ 2 ≤ L ^ 2 * ‖z - a‖ ^ 2) : ‖z - γ • T z - a‖ ≤ q * ‖z - a‖ := by
  have h := norm_sub_smul_sub_sq_le hγ hmono hlip
  rw [← hqsq, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _))).mp h

/-- **Convergence of forward-step iterates.** If `x (k + 1) = x k - γ T (x k)` where `T` is
`μ`-strongly monotone toward `a` and `‖T z‖² ≤ L² ‖z - a‖²` everywhere, and the factor
`q = √(1 - 2γμ + γ²L²)` satisfies `q < 1`, then `x k → a` (geometrically). -/
theorem tendsto_of_forall_eq_sub_smul {x : ℕ → H} (hx : ∀ k, x (k + 1) = x k - γ • T (x k))
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hq1 : q < 1) (hqsq : q ^ 2 = 1 - 2 * γ * μ + γ ^ 2 * L ^ 2)
    (hmono : ∀ z, μ * ‖z - a‖ ^ 2 ≤ ⟪T z, z - a⟫_ℝ) (hlip : ∀ z, ‖T z‖ ^ 2 ≤ L ^ 2 * ‖z - a‖ ^ 2) :
    Tendsto x atTop (𝓝 a) :=
  tendsto_of_dist_succ_le_mul hq hq1 fun k ↦ by
    simpa only [dist_eq_norm, hx k] using norm_sub_smul_sub_le hγ hq hqsq (hmono _) (hlip _)

end InnerProductSpace

end OptimizationDynamics
