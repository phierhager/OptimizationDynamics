/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorDescent.On
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Mirror descent bounds with bounded subgradients

Quadratic coercivity of the Bregman divergence bounds the cost of replacing the next iterate by
the current iterate in the three-point prox inequality. Summing this inequality bounds weighted
linearized regret for changing dual observations and the best objective value for convex
minimization. The objective analysis uses the subgradient inequality on the feasible set.

## References

* [beck2003] for the convergence analysis of nonlinear projected subgradient methods.
-/

public section

open Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracleOn E}
  {g : ℕ → E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ u : E} {c : ℝ}

/-- **Weighted linearized regret of mirror descent.** For any horizon `T`, the sum of the
linearized errors against `u`, weighted by the step sizes, is at most
`D(u, x₀) + ∑_{t<T} η t ^ 2 * ‖g t (x t)‖ ^ 2 / (4 * c)`. This is the telescoping bound in the
analysis of [beck2003], expressed for arbitrary dual observations and a set-relative oracle. -/
@[cite beck2003 "convergence analysis of nonlinear projected subgradient methods"
    (relation := generalizes),
  convergence (problem := general) (algorithm := mirrorDescent) (mode := regret)]
theorem mirrorDescentOn_weighted_regret_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hu : u ∈ P.feasible) (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) (T : ℕ) :
    (∑ t ∈ range T, η t * g t (mirrorDescentOn P g η x₀ t) (mirrorDescentOn P g η x₀ t - u)) ≤
      P.regularizer.divergence u x₀ +
        ∑ t ∈ range T, η t ^ 2 * ‖g t (mirrorDescentOn P g η x₀ t)‖ ^ 2 / (4 * c) := by
  simpa only [mirrorDescentOn_zero] using sum_range_le_add_sum_of_add_le_add
    (V := fun t ↦ P.regularizer.divergence u (mirrorDescentOn P g η x₀ t))
    (fun t ↦ P.regularizer.divergence_nonneg hu (mirrorDescentOn_mem hx₀ t))
    (fun t ↦ by linarith [mirrorDescentOn_step_le hP hx₀ hu hc hD (g := g) (η := η) t]) T

/-- **Best objective value of subgradient mirror descent.** If `g t x` is a subgradient of `f` at
each admissible `x`, the smallest objective error over the first `T` iterates is at most the
weighted regret bound divided by the total step size. With bounded subgradients and constant
steps of order `T⁻¹ᐟ²`, this gives the classical `O(T⁻¹ᐟ²)` rate of [beck2003] against a minimizer.
The bound differs from the uniform-rate statement by retaining the individual step sizes and
the observed subgradient norms. -/
@[main_result, cite beck2003 "convergence rate of the nonlinear projected subgradient method"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := bestIterate)]
theorem mirrorDescent_weighted_best_iterate_objective_gap_bound {f : E → ℝ}
    (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible) (hc : 0 < c)
    (hD : P.regularizer.CoercivePowerOn c 2) (hη : ∀ t, 0 ≤ η t)
    (hsub : ∀ t ⦃x⦄, x ∈ P.domain → f x - f u ≤ g t x (x - u))
    {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t) :
    ∃ t < T, f (mirrorDescentOn P g η x₀ t) - f u ≤
      (P.regularizer.divergence u x₀ +
        ∑ t ∈ range T, η t ^ 2 * ‖g t (mirrorDescentOn P g η x₀ t)‖ ^ 2 / (4 * c)) /
        ∑ t ∈ range T, η t := by
  let x := mirrorDescentOn P g η x₀
  let B := P.regularizer.divergence u x₀ +
    ∑ t ∈ range T, η t ^ 2 * ‖g t (x t)‖ ^ 2 / (4 * c)
  have hsum : ∑ t ∈ range T, η t * (f (x t) - f u) ≤ B :=
    (sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hsub t (mirrorDescentOn_mem hx₀ t))
      (hη t)).trans (mirrorDescentOn_weighted_regret_le hP hx₀ hu hc hD T)
  by_contra! hbad
  obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ range T, 0 < η j := by
    by_contra! h
    exact (not_lt_of_ge (sum_nonpos h)) hT
  have hconst : ∑ t ∈ range T, η t * (B / ∑ t ∈ range T, η t) = B := by
    rw [← sum_mul, mul_div_cancel₀ _ hT.ne']
  have hlt : ∑ t ∈ range T, η t * (B / ∑ t ∈ range T, η t) <
      ∑ t ∈ range T, η t * (f (x t) - f u) :=
    sum_lt_sum (fun t ht ↦ mul_le_mul_of_nonneg_left (hbad t (mem_range.mp ht)).le (hη t))
      ⟨j, hj, mul_lt_mul_of_pos_left (hbad j (mem_range.mp hj)) hjpos⟩
  rw [hconst] at hlt
  exact (not_lt_of_ge hsum) hlt

/-- **The `O(1/√T)` subgradient rate.** With subgradients bounded by `G` and a constant step
`1 / √T` for a positive horizon `T`, some iterate within that horizon has objective error at most
`(D(u, x₀) + G² / (4c)) / √T`. The step choice differs from the horizon tuning of [beck2003]
by absorbing the scale factors into the error constant and fixing the step to `1 / √T`. -/
@[main_result, cite beck2003 "convergence rate of the nonlinear projected subgradient method"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := bestIterate)
    (rate := "O(1/√T)")]
theorem mirrorDescent_subgradient_rate {f : E → ℝ} {G : ℝ} (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible) (hc : 0 < c)
    (hD : P.regularizer.CoercivePowerOn c 2)
    (hsub : ∀ t ⦃x⦄, x ∈ P.domain → f x - f u ≤ g t x (x - u))
    (hG : ∀ t ⦃x⦄, x ∈ P.domain → ‖g t x‖ ≤ G) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, f (mirrorDescentOn P g (fun _ ↦ (Real.sqrt T)⁻¹) x₀ t) - f u ≤
      (P.regularizer.divergence u x₀ + G ^ 2 / (4 * c)) / Real.sqrt T := by
  let r := Real.sqrt (T : ℝ)
  let γ := r⁻¹
  let x := mirrorDescentOn P g (fun _ ↦ γ) x₀
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hr2 : r ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hγ : (T : ℝ) * γ = r := by
    rw [← hr2]
    dsimp only [γ]
    field_simp
  have hsum : ∑ t ∈ range T, γ = r := by simp only [sum_const, card_range, nsmul_eq_mul, hγ]
  have hpos : 0 < ∑ t ∈ range T, γ := hsum ▸ hr
  obtain ⟨t, ht, h⟩ := mirrorDescent_weighted_best_iterate_objective_gap_bound hP hx₀ hu hc hD
    (fun _ ↦ inv_nonneg.mpr hr.le) hsub hpos
  have hcost : (∑ t ∈ range T, γ ^ 2 * ‖g t (x t)‖ ^ 2 / (4 * c)) ≤ G ^ 2 / (4 * c) := by
    calc
      _ ≤ ∑ _t ∈ range T, γ ^ 2 * G ^ 2 / (4 * c) := sum_le_sum fun t _ ↦
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hG t (mirrorDescentOn_mem hx₀ t)) 2) (sq_nonneg _))
          (by positivity)
      _ = G ^ 2 / (4 * c) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← hr2]
        dsimp only [γ]
        field_simp
  refine ⟨t, ht, h.trans ?_⟩
  rw [hsum]
  exact div_le_div_of_nonneg_right (add_le_add (le_refl _) hcost) hr.le

@[deprecated (since := "2026-12-13")]
alias exists_lt_sub_le_mirrorDescentOn_sqrt := mirrorDescent_subgradient_rate

@[deprecated (since := "2026-12-13")]
alias exists_lt_sub_le_mirrorDescentOn :=
  OptimizationDynamics.mirrorDescent_weighted_best_iterate_objective_gap_bound

@[deprecated (since := "2026-12-13")]
alias mirrorDescentOn_sum_regret_le := OptimizationDynamics.mirrorDescentOn_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias mirrorDescentOn_weightedRegret_le := OptimizationDynamics.mirrorDescentOn_weighted_regret_le

@[deprecated (since := "2026-12-13")]
alias mirrorDescent_subgradientRate := OptimizationDynamics.mirrorDescent_subgradient_rate

@[deprecated (since := "2026-12-13")]
alias mirrorDescent_weightedBestIterate_objectiveGapBound :=
  OptimizationDynamics.mirrorDescent_weighted_best_iterate_objective_gap_bound

end OptimizationDynamics
