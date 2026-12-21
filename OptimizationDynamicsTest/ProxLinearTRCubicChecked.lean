/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.AdaptiveCubicNewton
import OptimizationDynamics.Convergence.Nonconvex.ProxLinearAdvanced
import OptimizationDynamics.Convergence.Nonconvex.TrustRegionComplexity

/-!
# Verification tests for `6.14`–`6.16` (Prox-Linear, Trust-Region, Adaptive Cubic Newton)

Concrete instantiations and `#print axioms` checks for all `@[main_result]` theorems in:
- `OptimizationDynamics.Convergence.Nonconvex.ProxLinearAdvanced` (`6.14`)
- `OptimizationDynamics.Convergence.Nonconvex.TrustRegionComplexity` (`6.15`)
- `OptimizationDynamics.Convergence.Nonconvex.AdaptiveCubicNewton` (`6.16`)
-/

open Finset Set
open OptimizationDynamics OptimizationDynamics.Nonconvex
open scoped InnerProductSpace

section ConcreteChecks

private lemma convexOn_abs_univ : ConvexOn ℝ (univ : Set ℝ) (fun u : ℝ ↦ |u|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Concrete check of `proxLinear_exists_unique_min` for `f(u) = |u|`, `c(x) = x`, `r(x) = 0`. -/
example : ∃! xStar : ℝ, xStar ∈ (univ : Set ℝ) ∧
    IsMinOn (proxLinearModel (fun u : ℝ ↦ |u|) id (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ ↦ (0 : ℝ)) 1 (1 : ℝ)) univ xStar := by
  refine proxLinear_exists_unique_min ⟨0, Set.mem_univ 0⟩ isClosed_univ convex_univ
    convexOn_abs_univ zero_le_one (Lf := 1) (fun u v ↦ ?_) (convexOn_const 0 convex_univ)
    continuousOn_const one_pos 1
  simpa [Real.norm_eq_abs, one_mul] using abs_abs_sub_abs_le_abs_sub u v

/-- Concrete check of `accel_prox_linear_affine_rate` for constant sequence at the minimizer `0`
of `f(x) = |x|` (`c₀ = 0`, `A = id`, `r = 0`). -/
example (N : ℕ) (hN : 1 ≤ N) :
    (|(0 : ℝ) + (ContinuousLinearMap.id ℝ ℝ) 0| + 0) -
      (|(0 : ℝ) + (ContinuousLinearMap.id ℝ ℝ) 0| + 0) ≤
      2 * (1 : ℝ) * ‖(0 : ℝ) - 0‖ ^ 2 / ((N : ℝ) + 1) ^ 2 := by
  let t : ℕ → ℝ := Nat.rec 1 fun _ tk ↦ (1 + Real.sqrt (1 + 4 * tk ^ 2)) / 2
  have ht_ge : ∀ k : ℕ, 1 ≤ t k := by
    intro k; induction k with
    | zero => simp [t]
    | succ n ih =>
      dsimp only [t]
      have hsq : (1 : ℝ) ≤ Real.sqrt (1 + 4 * t n ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 4 * t n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith
  have ht_rec : ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2 := by
    intro k
    dsimp only [t]
    have hnn : 0 ≤ 1 + 4 * t k ^ 2 := by positivity
    have hs : Real.sqrt (1 + 4 * t k ^ 2) ^ 2 = 1 + 4 * t k ^ 2 := Real.sq_sqrt hnn
    nlinarith
  exact accel_prox_linear_affine_rate (f := fun u : ℝ ↦ |u|) (c₀ := 0)
    (A := ContinuousLinearMap.id ℝ ℝ) (r := fun _ ↦ 0) (s := univ)
    (Lf := 1) (μ := 1) (x := fun _ ↦ 0) (y := fun _ ↦ 0) (t := t) (xStar := 0)
    convex_univ convexOn_abs_univ zero_le_one
    (fun u v ↦ by simpa [Real.norm_eq_abs, one_mul] using abs_abs_sub_abs_le_abs_sub u v)
    (convexOn_const 0 convex_univ) one_pos
    (fun z _ ↦ by simp [abs_nonneg])
    rfl ht_ge ht_rec
    (fun k ↦ by simp)
    (fun _ ↦ trivial) (fun _ ↦ trivial) trivial
    (fun k z _ ↦ by
      simp only [proxLinearModel, zero_add, ContinuousLinearMap.id_apply, sub_zero, abs_zero,
        add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact add_nonneg (abs_nonneg z) (by positivity))
    N hN

/-- Concrete check of `arc_sigma_upper_bound` with `N = 0`. -/
example : ∀ k ≤ 0, (1 : ℝ) ≤ max (1 : ℝ) (2 * 1) :=
  arc_sigma_upper_bound (σ := fun _ ↦ 1) (succ := fun _ ↦ true) (σ_crit := 1) (γ_inc := 2) (N := 0)
    zero_le_one (by norm_num) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _))

/-- Concrete check of `arc_unsuccessful_steps_bound` with `N = 0`. -/
example :
    (((((range 0).filter fun _ ↦ (true : Bool) = false).card : ℕ) : ℝ)) ≤
      (Real.log ((2 : ℝ) / 1) +
        ((((range 0).filter fun _ ↦ (true : Bool) = true).card : ℕ) : ℝ) *
          Real.log ((1 / 2 : ℝ)⁻¹)) / Real.log 2 :=
  arc_unsuccessful_steps_bound (σ := fun _ ↦ 1) (succ := fun _ ↦ true)
    (σ_max := 2) (γ_dec := 1 / 2) (γ_inc := 2) (N := 0)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k hk ↦ by have := Nat.eq_zero_of_le_zero hk; subst this; norm_num)
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _))

/-- Concrete check of `trustRegion_exact_step_second_order_bound` on `f(x) = x² / 2` at `x = 1`
with exact step `s = -1`, `lam = 0`, `L₂ = 0`, `Δ = 1`. -/
example :
    ‖id ((1 : ℝ) + (-1))‖ ≤ ((0 : ℝ) / 2) * 1 ^ 2 + 0 * 1 ∧
      ∀ d : ℝ, -((0 : ℝ) * 1 + 0) * ‖d‖ ^ 2 ≤ ⟪(ContinuousLinearMap.id ℝ ℝ) d, d⟫_ℝ :=
  trustRegion_exact_step_second_order_bound (g := id) (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (L₂ := 0) (Δ := 1) (lam := 0) (x := 1) (s := -1)
    (fun z ↦ hasFDerivAt_id z) le_rfl (fun _ _ ↦ by simp)
    (by norm_num) le_rfl (by simp)
    (fun d ↦ by simp [sq_nonneg])

/-- Concrete check of `inexact_cubic_step_stationarity` on `g = id`, `B = id`, `Bhat = id`. -/
example :
    ‖id ((0 : ℝ) + 0)‖ ≤ (((0 : ℝ) + 1) / 2 + 0 + 0) * ‖(0 : ℝ)‖ ^ 2 ∧
      ∀ d : ℝ, -((0 : ℝ) + 1 / 2 + 0 + 0) * ‖(0 : ℝ)‖ * ‖d‖ ^ 2 ≤
        ⟪(ContinuousLinearMap.id ℝ ℝ) d, d⟫_ℝ :=
  inexact_cubic_step_stationarity (g := id) (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (Bhat := ContinuousLinearMap.id ℝ ℝ) (L₂ := 0) (σ := 1) (κ_H := 0) (κ_θ := 0) (κ_c := 0)
    (x := 0) (s := 0)
    (fun z ↦ hasFDerivAt_id z) (fun _ _ ↦ by simp) one_pos (by simp) (by simp)
    (fun d ↦ by simp [sq_nonneg])

end ConcreteChecks

-- Axiom audit for all `@[main_result]` theorems in `6.14`–`6.16`:
#print axioms OptimizationDynamics.Nonconvex.proxLinear_exists_unique_min
#print axioms OptimizationDynamics.Nonconvex.inexact_prox_linear_sufficient_decrease
#print axioms OptimizationDynamics.Nonconvex.inexact_prox_linear_step_mapping_rate
#print axioms OptimizationDynamics.Nonconvex.inexact_prox_linear_eps_complexity
#print axioms OptimizationDynamics.Nonconvex.proxLinear_near_stationary
#print axioms OptimizationDynamics.Nonconvex.accel_prox_linear_safeguarded_rate
#print axioms OptimizationDynamics.Nonconvex.accel_prox_linear_convex_rate
#print axioms OptimizationDynamics.Nonconvex.accel_prox_linear_affine_rate
#print axioms OptimizationDynamics.Nonconvex.trustRegion_first_order_complexity
#print axioms OptimizationDynamics.Nonconvex.trustRegion_second_order_complexity
#print axioms OptimizationDynamics.Nonconvex.trustRegion_exact_step_second_order_bound
#print axioms OptimizationDynamics.Nonconvex.arc_sigma_upper_bound
#print axioms OptimizationDynamics.Nonconvex.arc_unsuccessful_steps_bound
#print axioms OptimizationDynamics.Nonconvex.inexact_cubic_step_stationarity
#print axioms OptimizationDynamics.Nonconvex.arc_first_order_complexity
#print axioms OptimizationDynamics.Nonconvex.arc_second_order_complexity
#print axioms OptimizationDynamics.Nonconvex.inexact_cubic_second_order_complexity
