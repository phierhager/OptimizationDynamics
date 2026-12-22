/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.NonsmoothSubgradient
import OptimizationDynamics.Nonconvex.GeneralCriticality
import OptimizationDynamics.Nonconvex.NonsmoothSecondOrder

/-!
# Verification tests for `6.01`, `6.02`, and `6.13`

Concrete instantiations and `#print axioms` checks for all `@[main_result]` theorems in:
- `OptimizationDynamics.Nonconvex.GeneralCriticality` (`6.01`)
- `OptimizationDynamics.Nonconvex.NonsmoothSecondOrder` (`6.02`)
- `OptimizationDynamics.Convergence.Nonconvex.NonsmoothSubgradient` (`6.13`)
-/

open Filter Set Topology
open OptimizationDynamics.Nonconvex OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

section ConcreteChecks

/-- Concrete check of `criticality_hierarchy_frechet_limiting_clarke` on `f(x) = |x|` at `0`. -/
example :
    frechetSubdiff (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 0 ⊆
      limitingSubdiff (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 0 ∧
    limitingSubdiff (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 0 ⊆
      clarkeSubdiff (fun y : ℝ ↦ |y|) 0 :=
  criticality_hierarchy_frechet_limiting_clarke (fun y : ℝ ↦ |y|) 0

/-- Concrete check of `limiting_constrained_fermat_of_smooth` for `f(x) = x` on `Ici 0` at `0`. -/
example :
    -(ContinuousLinearMap.id ℝ ℝ) ∈ frechetNormalCone (Ici (0 : ℝ)) 0 ∧
      -(ContinuousLinearMap.id ℝ ℝ) ∈ limitingNormalCone (Ici (0 : ℝ)) 0 :=
  limiting_constrained_fermat_of_smooth (by simp : (0 : ℝ) ∈ Ici 0) (hasFDerivAt_id (0 : ℝ))
    (Filter.eventually_of_mem (self_mem_nhdsWithin) fun _ hy ↦ hy)

/-- Concrete check of `ekeland_clarke_eps_stationary` on `f(x) = |x|` at `x₀ = 0`. -/
example : ∃ v : ℝ, ∃ ξ ∈ clarkeSubdiff (fun y : ℝ ↦ |y|) v,
    ‖v - 0‖ ≤ 1 ∧ |v| ≤ |(0 : ℝ)| ∧ ‖ξ‖ ≤ 1 / 1 :=
  ekeland_clarke_eps_stationary one_pos one_pos
    (fun _ ↦ ⟨1, zero_le_one, univ, univ_mem, fun u _ v _ ↦ by
      simpa [Real.norm_eq_abs, one_mul] using abs_abs_sub_abs_le_abs_sub u v⟩)
    (fun y ↦ by simp; linarith [abs_nonneg y])

/-- Concrete check of `set_constrained_strict_saddle_not_min` for `f(x) = -x²` on `univ` at `0`. -/
example : ¬ IsLocalMinOn (fun x : ℝ ↦ -x ^ 2) univ 0 := by
  have hg : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ -x ^ 2) (innerSL ℝ (-2 * z)) z := fun z ↦ by
    have h1 := ((hasDerivAt_pow 2 z).neg).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext; simp [innerSL_apply_apply]
  have hB : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ -2 * x)
      (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ) z :=
    fun z ↦ by
      have h1 := ((hasDerivAt_id z).const_mul (-2 : ℝ)).hasFDerivAt
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul]; ring)
  refine set_constrained_strict_saddle_not_min hg hB continuousAt_const (d := 1) (w := 0)
    (by simp) ⟨mem_univ 0, fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ 0,
      fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_const_nhds, fun _ ↦ mem_univ _⟩ ?_
  simp

/-- Concrete check of `convex_set_second_order_sufficient` for `f(x) = x²` on `Ici 0` at `0`. -/
example : ∃ α > 0, ∃ δ > 0, ∀ y ∈ Ici (0 : ℝ), ‖y - 0‖ < δ →
    (0 : ℝ) ^ 2 + (α / 2) * ‖y - 0‖ ^ 2 ≤ y ^ 2 := by
  have hg : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ x ^ 2) (innerSL ℝ (2 * z)) z := fun z ↦ by
    have h1 := (hasDerivAt_pow 2 z).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext; simp [innerSL_apply_apply]
  have hB : ∀ z : ℝ, HasFDerivAt (fun x : ℝ ↦ 2 * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) z :=
    fun z ↦ ((hasDerivAt_id z).const_mul (2 : ℝ)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul]; ring)
  exact convex_set_second_order_sufficient hg hB continuousAt_const
    (by simp : (0 : ℝ) ∈ Ici 0)
    (fun _ _ ↦ by simp) (fun d _ hd _ ↦ by
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      nlinarith [mul_self_pos.mpr hd])

/-- Concrete check of `polyak_subgradient_rate` for `f(x) = |x|` on `univ` at `x k = 0`. -/
example : (∀ k < 1, ‖(0 : ℝ) - 0‖ ≤ ‖(0 : ℝ) - 0‖) ∧
    ∃ k < 1, |(0 : ℝ)| - |(0 : ℝ)| ≤ 1 * ‖(0 : ℝ) - 0‖ / Real.sqrt ((1 : ℕ) : ℝ) :=
  polyak_subgradient_rate (f := fun x : ℝ ↦ |x|) (s := univ) (P := id)
    (x := fun _ ↦ 0) (g := fun _ ↦ 0) (α := fun _ ↦ 0) (xStar := 0) (M := 1) (N := 1)
    OptimizationDynamics.isMetricProjection_univ (mem_univ 0) one_pos one_pos
    (fun _ _ ↦ ⟨mem_univ 0, fun y _ ↦ by simp [abs_nonneg y]⟩)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ ↦ rfl)
    (fun _ _ h ↦ absurd rfl h) (fun _ _ ↦ by simp)

/-- Concrete check of `zhang_goldstein_outer_complexity` for `f(x) = |x|` at `x0 = 0`. -/
example : ∃ (K m : ℕ) (x : ℝ),
    (K : ℝ) ≤ 4 * (|(0 : ℝ)| - 0) / (1 * 1) ∧
    (m : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (64 * (1 : ℝ) ^ 2 / (9 * (1 : ℝ) ^ 2)) ∧
    (m : ℝ) ≤ 256 * (|(0 : ℝ)| - 0) * (1 : ℝ) ^ 2 / (9 * 1 * (1 : ℝ) ^ 3) +
      64 * (1 : ℝ) ^ 2 / (9 * (1 : ℝ) ^ 2) ∧
    IsGoldsteinStationary (fun y : ℝ ↦ |y|) 1 1 x :=
  zhang_goldstein_outer_complexity (f := fun y : ℝ ↦ |y|) (L := 1) (δ := 1) (ε := 1) (lb := 0)
    (0 : ℝ) one_pos one_pos one_pos
    (fun u v ↦ by simpa [Real.norm_eq_abs, one_mul] using abs_abs_sub_abs_le_abs_sub u v)
    (fun x ↦ abs_nonneg x)

end ConcreteChecks

-- Axiom audit for all `@[main_result]` theorems in `6.01`, `6.02`, `6.13`:
#print axioms OptimizationDynamics.Nonconvex.criticality_hierarchy_frechet_limiting_clarke
#print axioms OptimizationDynamics.Nonconvex.limiting_constrained_fermat_of_smooth
#print axioms OptimizationDynamics.Nonconvex.limiting_fuzzy_sum_hilbert
#print axioms OptimizationDynamics.Nonconvex.limiting_constrained_fermat_hilbert
#print axioms OptimizationDynamics.Nonconvex.ekeland_frechet_eps_stationary_hilbert
#print axioms OptimizationDynamics.Nonconvex.ekeland_variational_principle
#print axioms OptimizationDynamics.Nonconvex.ekeland_clarke_eps_stationary
#print axioms OptimizationDynamics.Nonconvex.nonsmooth_second_order_necessary_directional
#print axioms OptimizationDynamics.Nonconvex.set_constrained_second_order_necessary
#print axioms OptimizationDynamics.Nonconvex.finite_max_second_order_necessary
#print axioms OptimizationDynamics.Nonconvex.set_constrained_strict_saddle_not_min
#print axioms OptimizationDynamics.Nonconvex.convex_set_second_order_sufficient
#print axioms OptimizationDynamics.Nonconvex.polyak_subgradient_rate
#print axioms OptimizationDynamics.Nonconvex.polyak_subgradient_sharp_linear
#print axioms OptimizationDynamics.Nonconvex.diminishing_subgradient_rate
#print axioms OptimizationDynamics.Nonconvex.diminishing_subgradient_ergodic_rate
#print axioms OptimizationDynamics.Nonconvex.stoch_convex_subgradient_rate
#print axioms OptimizationDynamics.Nonconvex.goldstein_limit_clarke_stationary
#print axioms OptimizationDynamics.Nonconvex.zhang_goldstein_inner_loop_step
#print axioms OptimizationDynamics.Nonconvex.zhang_goldstein_outer_complexity
