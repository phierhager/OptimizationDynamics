/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.AugmentedLagrangian
public import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Convergence of the Method of Multipliers (Augmented Lagrangian Method)

This module proves global non-asymptotic and asymptotic convergence guarantees for the Method of
Multipliers (`IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1))`) on linearly
constrained convex programs `min { f x | x ∈ s, A x = b }` in real Hilbert spaces:

* **One-step energy / saddle bound** (`methodOfMultipliers_oneStep_saddle_bound`)
* **Dual Fejér monotonicity** (`methodOfMultipliers_dual_fejer_monotone`)
* **Monotonicity and `O(1/√N)` last-iterate rate for the primal residual**
  (`methodOfMultipliers_residual_antitone`, `methodOfMultipliers_lastIterate_residual_rate`)
* **Objective convergence and two-sided last-iterate bounds**
  (`methodOfMultipliers_objective_tendsto`)
* **`O(1/N)` ergodic feasibility, saddle-gap, and objective bounds**
  (`methodOfMultipliers_ergodic_rates`)
* **Weak (Hilbert) and strong (finite-dimensional) dual convergence**
  via `FejerMonotone.weak_convergence`
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section AugmentedLagrangianConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **One-step saddle-point descent inequality** for the Method of Multipliers.
At every step `n`, for any saddle point `xStar` (with `xStar ∈ s`, `A xStar = b`) and any dual
probe `yHat : Y`,
`f (x n) - f xStar + ⟪yHat, A (x n) - b⟫ + (2ρ)⁻¹ ‖y (n + 1) - yHat‖² + (2ρ)⁻¹ ‖y (n + 1) - y n‖²
≤ (2ρ)⁻¹ ‖y n - yHat‖²`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem methodOfMultipliers_one_step_saddle_bound
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) (hfeas : A xStar = b) (yHat : Y) (n : ℕ) :
    f (x n) - f xStar + ⟪yHat, A (x n) - b⟫_ℝ +
        (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 + (2 * ρ)⁻¹ * ‖y (n + 1) - y n‖ ^ 2 ≤
      (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 := by
  obtain ⟨_, hsub, hy'⟩ :=
    (isMethodOfMultipliersStep_iff_subdifferential hρ hf A b (y n) (x n) (y (n + 1))).mp
      (hstep n)
  have h1 := hsub.2 xStar hxStar
  have hadj : ⟪-(A.adjoint (y (n + 1))), xStar - x n⟫_ℝ =
      -⟪y (n + 1), A xStar - A (x n)⟫_ℝ := by
    rw [inner_neg_left, A.adjoint_inner_left, map_sub]
  have hsub_ineq : f (x n) - f xStar + ⟪y (n + 1), A (x n) - b⟫_ℝ ≤ 0 := by
    have hAx : A xStar - A (x n) = -(A (x n) - b) := by rw [hfeas]; abel
    rw [hAx, inner_neg_right, neg_neg] at hadj
    linarith
  have hy_step : y (n + 1) - y n = ρ • (A (x n) - b) := by rw [hy']; abel
  have hid : 2 * ρ * ⟪y (n + 1) - yHat, A (x n) - b⟫_ℝ =
      ‖y (n + 1) - yHat‖ ^ 2 + ‖y (n + 1) - y n‖ ^ 2 - ‖y n - yHat‖ ^ 2 := by
    have h0 : ‖y n - yHat‖ ^ 2 =
        ‖y (n + 1) - yHat‖ ^ 2 - 2 * ⟪y (n + 1) - yHat, y (n + 1) - y n⟫_ℝ +
          ‖y (n + 1) - y n‖ ^ 2 := by
      have hsub3 : y n - yHat = (y (n + 1) - yHat) - (y (n + 1) - y n) := by abel
      rw [hsub3, norm_sub_sq_real]
    rw [hy_step, inner_smul_right, ← hy_step] at h0
    linarith
  have hdiv : ⟪y (n + 1) - yHat, A (x n) - b⟫_ℝ =
      (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 + (2 * ρ)⁻¹ * ‖y (n + 1) - y n‖ ^ 2 -
        (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 := by
    have h2ρ : 2 * ρ ≠ 0 := by positivity
    calc ⟪y (n + 1) - yHat, A (x n) - b⟫_ℝ
        = (2 * ρ)⁻¹ * (2 * ρ * ⟪y (n + 1) - yHat, A (x n) - b⟫_ℝ) := by field_simp [h2ρ]
      _ = (2 * ρ)⁻¹ * (‖y (n + 1) - yHat‖ ^ 2 + ‖y (n + 1) - y n‖ ^ 2 -
            ‖y n - yHat‖ ^ 2) := by rw [hid]
      _ = (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 + (2 * ρ)⁻¹ * ‖y (n + 1) - y n‖ ^ 2 -
            (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 := by ring
  have hsplit : ⟪yHat, A (x n) - b⟫_ℝ =
      ⟪y (n + 1), A (x n) - b⟫_ℝ - ⟪y (n + 1) - yHat, A (x n) - b⟫_ℝ := by
    rw [inner_sub_left]; abel
  linarith

/-- Search alias for `methodOfMultipliers_one_step_saddle_bound`. -/
alias methodOfMultipliers_oneStep_saddle_bound := methodOfMultipliers_one_step_saddle_bound

/-- **Dual Fejér monotonicity for the Method of Multipliers.**
At every step `n`, against any Lagrangian saddle multiplier `yHat` for `xStar`,
`‖y (n + 1) - yHat‖ ^ 2 + ρ ^ 2 * ‖A (x n) - b‖ ^ 2 ≤ ‖y n - yHat‖ ^ 2`,
and in particular `(y n)` is `FejerMonotone` with respect to the set of dual saddle multipliers
`{yHat | IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yHat}`.

This statement differs from [rockafellar1976] Section 4 by tracking the exact one-step residual
drop `ρ ^ 2 * ‖A (x n) - b‖ ^ 2` at an arbitrary saddle point `(xStar, yHat)`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, dual Fejér monotonicity for Method of Multipliers"
    (relation := adapted)]
theorem methodOfMultipliers_dual_fejer_monotone
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar) :
    (∀ n, ‖y (n + 1) - yStar‖ ^ 2 + ρ ^ 2 * ‖A (x n) - b‖ ^ 2 ≤ ‖y n - yStar‖ ^ 2) ∧
      FejerMonotone y {yHat | IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yHat} := by
  have hstep_ineq : ∀ {yHat : Y},
      IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yHat → ∀ n,
      ‖y (n + 1) - yHat‖ ^ 2 + ρ ^ 2 * ‖A (x n) - b‖ ^ 2 ≤ ‖y n - yHat‖ ^ 2 := by
    intro yHat hyHat n
    obtain ⟨hfeas, hsub⟩ := (isSaddlePointOn_lagrangian_iff f s A b hxStar yHat).mp hyHat
    obtain ⟨hxn, _, hy'⟩ :=
      (isMethodOfMultipliersStep_iff_subdifferential hρ hf A b (y n) (x n) (y (n + 1))).mp
        (hstep n)
    have hlow : -⟪yHat, A (x n) - b⟫_ℝ ≤ f (x n) - f xStar := by
      have h1 := hsub.2 (x n) hxn
      have hadj : ⟪-(A.adjoint yHat), x n - xStar⟫_ℝ = -⟪yHat, A (x n) - b⟫_ℝ := by
        rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
      linarith
    have hone := methodOfMultipliers_oneStep_saddle_bound hρ hf hstep hxStar hfeas yHat n
    have hy_step : ‖y (n + 1) - y n‖ ^ 2 = ρ ^ 2 * ‖A (x n) - b‖ ^ 2 := by
      rw [show y (n + 1) - y n = ρ • (A (x n) - b) from by rw [hy']; abel,
        norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    have hmul : (2 * ρ) * ((2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 +
        (2 * ρ)⁻¹ * ‖y (n + 1) - y n‖ ^ 2) ≤ (2 * ρ) * ((2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2ρ : 2 * ρ ≠ 0 := by positivity
    calc ‖y (n + 1) - yHat‖ ^ 2 + ρ ^ 2 * ‖A (x n) - b‖ ^ 2
        = 2 * ρ * ((2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 +
            (2 * ρ)⁻¹ * ‖y (n + 1) - y n‖ ^ 2) := by
          rw [hy_step]; field_simp [h2ρ]
      _ ≤ 2 * ρ * ((2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2) := hmul
      _ = ‖y n - yHat‖ ^ 2 := by field_simp [h2ρ]
  refine ⟨hstep_ineq hsad, fun yHat hyHat n ↦ ?_⟩
  have hsq : ‖y (n + 1) - yHat‖ ^ 2 ≤ ‖y n - yHat‖ ^ 2 := by
    linarith [hstep_ineq hyHat n, show 0 ≤ ρ ^ 2 * ‖A (x n) - b‖ ^ 2 from by positivity]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Monotonicity of primal feasibility residuals** in the Method of Multipliers:
`‖A (x (n + 1)) - b‖ ≤ ‖A (x n) - b‖` for every `n`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem methodOfMultipliers_residual_antitone
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1))) (n : ℕ) :
    ‖A (x (n + 1)) - b‖ ≤ ‖A (x n) - b‖ := by
  obtain ⟨_, hsub0, hy0⟩ :=
    (isMethodOfMultipliersStep_iff_subdifferential hρ hf A b (y n) (x n) (y (n + 1))).mp
      (hstep n)
  obtain ⟨_, hsub1, hy1⟩ :=
    (isMethodOfMultipliersStep_iff_subdifferential hρ hf A b (y (n + 1)) (x (n + 1))
      (y (n + 2))).mp (hstep (n + 1))
  have hmono := isMonotone_subdifferentialOn f s hsub1 hsub0
  have hadj : ⟪-(A.adjoint (y (n + 2))) - -(A.adjoint (y (n + 1))), x (n + 1) - x n⟫_ℝ =
      -⟪y (n + 2) - y (n + 1), (A (x (n + 1)) - b) - (A (x n) - b)⟫_ℝ := by
    rw [show -(A.adjoint (y (n + 2))) - -(A.adjoint (y (n + 1))) =
        -(A.adjoint (y (n + 2) - y (n + 1))) from by rw [map_sub]; abel,
      inner_neg_left, A.adjoint_inner_left, map_sub]
    congr 2
    abel
  rw [hadj] at hmono
  have hy_diff : y (n + 2) - y (n + 1) = ρ • (A (x (n + 1)) - b) := by rw [hy1]; abel
  rw [hy_diff, inner_smul_left, RCLike.conj_to_real, inner_sub_right] at hmono
  have hip : ‖A (x (n + 1)) - b‖ ^ 2 ≤ ⟪A (x (n + 1)) - b, A (x n) - b⟫_ℝ := by
    have h0 : 0 ≤ ρ * (⟪A (x (n + 1)) - b, A (x n) - b⟫_ℝ - ‖A (x (n + 1)) - b‖ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    have := nonneg_of_mul_nonneg_right h0 hρ
    linarith
  have hcs : ⟪A (x (n + 1)) - b, A (x n) - b⟫_ℝ ≤ ‖A (x (n + 1)) - b‖ * ‖A (x n) - b‖ :=
    real_inner_le_norm _ _
  by_cases hzero : ‖A (x (n + 1)) - b‖ = 0
  · rw [hzero]; exact norm_nonneg _
  · have hpos : 0 < ‖A (x (n + 1)) - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hmul : ‖A (x (n + 1)) - b‖ * ‖A (x (n + 1)) - b‖ ≤
        ‖A (x (n + 1)) - b‖ * ‖A (x n) - b‖ := by
      rw [← sq]
      exact hip.trans hcs
    exact le_of_mul_le_mul_left hmul hpos

/-- **Summability and vanishing of primal residuals** in the Method of Multipliers. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem methodOfMultipliers_residual_sq_summable
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar) :
    (∀ N : ℕ, ∑ n ∈ range N, ρ ^ 2 * ‖A (x n) - b‖ ^ 2 ≤ ‖y 0 - yStar‖ ^ 2) ∧
      Summable (fun n ↦ ‖A (x n) - b‖ ^ 2) ∧
      Tendsto (fun n ↦ A (x n) - b) atTop (𝓝 0) := by
  have hfejer := (methodOfMultipliers_dual_fejer_monotone hρ hf hstep hxStar hsad).1
  have hsum_le (N : ℕ) : ∑ n ∈ range N, ρ ^ 2 * ‖A (x n) - b‖ ^ 2 ≤
      ‖y 0 - yStar‖ ^ 2 - ‖y N - yStar‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hfejer k]
  have hbd (N : ℕ) : ∑ n ∈ range N, ρ ^ 2 * ‖A (x n) - b‖ ^ 2 ≤ ‖y 0 - yStar‖ ^ 2 := by
    linarith [hsum_le N, sq_nonneg ‖y N - yStar‖]
  have hsumm_rho : Summable (fun n ↦ ρ ^ 2 * ‖A (x n) - b‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hbd
  have hsumm : Summable (fun n ↦ ‖A (x n) - b‖ ^ 2) := by
    have hρ2 : ρ ^ 2 ≠ 0 := by positivity
    have hEq : (fun n ↦ ‖A (x n) - b‖ ^ 2) = fun n ↦ (ρ ^ 2)⁻¹ * (ρ ^ 2 * ‖A (x n) - b‖ ^ 2) :=
      funext fun n ↦ by field_simp [hρ2]
    rw [hEq]
    exact hsumm_rho.mul_left (ρ ^ 2)⁻¹
  have hsq_tend : Tendsto (fun n ↦ ‖A (x n) - b‖ ^ 2) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hnorm_tend : Tendsto (fun n ↦ ‖A (x n) - b‖) atTop (𝓝 0) := by
    have hsqrt := hsq_tend.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact ⟨hbd, hsumm, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend⟩

/-- **`O(1/√N)` last-iterate primal residual rate** for the Method of Multipliers.
For `N ≥ 1`, `‖A (x (N - 1)) - b‖ ≤ ‖y 0 - yStar‖ / (ρ * √N)`.

This theorem differs from [he2012] Section 4 by deriving the `O(1/√N)` last-iterate residual rate
directly from the monotonicity of `‖A (x n) - b‖` and dual Fejér telescoping for ALM. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite he2012 "Section 4, O(1/√N) non-ergodic residual rate via monotone residual drop"
    (relation := adapted)]
theorem methodOfMultipliers_last_iterate_residual_rate
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖A (x (N - 1)) - b‖ ≤ ‖y 0 - yStar‖ / (ρ * Real.sqrt N) := by
  have hanti : Antitone (fun n ↦ ‖A (x n) - b‖) :=
    antitone_nat_of_succ_le (methodOfMultipliers_residual_antitone hρ hf hstep)
  have hsum_bd := (methodOfMultipliers_residual_sq_summable hρ hf hstep hxStar hsad).1 N
  have hterm : (N : ℝ) * (ρ ^ 2 * ‖A (x (N - 1)) - b‖ ^ 2) ≤
      ∑ n ∈ range N, ρ ^ 2 * ‖A (x n) - b‖ ^ 2 := by
    have hle : ∀ n ∈ range N, ρ ^ 2 * ‖A (x (N - 1)) - b‖ ^ 2 ≤ ρ ^ 2 * ‖A (x n) - b‖ ^ 2 := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hmn : n ≤ N - 1 := Nat.le_pred_of_lt hn
      have hnorm : ‖A (x (N - 1)) - b‖ ≤ ‖A (x n) - b‖ := hanti hmn
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hle
  have hsq : (‖A (x (N - 1)) - b‖) ^ 2 ≤ (‖y 0 - yStar‖ / (ρ * Real.sqrt N)) ^ 2 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le, le_div_iff₀ (by positivity)]
    linarith [hterm.trans hsum_bd]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Search alias for `methodOfMultipliers_last_iterate_residual_rate`. -/
alias methodOfMultipliers_lastIterate_residual_rate :=
  methodOfMultipliers_last_iterate_residual_rate

/-- **Two-sided objective error bounds and objective convergence** for the Method of Multipliers:
`-‖yStar‖ * ‖A (x n) - b‖ ≤ f (x n) - f xStar ≤ (‖yStar‖ + ‖y 0 - yStar‖) * ‖A (x n) - b‖`,
and consequently `f (x n) → f xStar` ([rockafellar1976], Section 4). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, primal objective convergence of Method of Multipliers"
    (relation := exact)]
theorem methodOfMultipliers_objective_tendsto
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar) :
    (∀ n, -‖yStar‖ * ‖A (x n) - b‖ ≤ f (x n) - f xStar ∧
        f (x n) - f xStar ≤ (‖yStar‖ + ‖y 0 - yStar‖) * ‖A (x n) - b‖) ∧
      Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xStar)) := by
  obtain ⟨hfeas, hsub⟩ := (isSaddlePointOn_lagrangian_iff f s A b hxStar yStar).mp hsad
  have hfejer := (methodOfMultipliers_dual_fejer_monotone hρ hf hstep hxStar hsad).2
  have hbounds (n : ℕ) : -‖yStar‖ * ‖A (x n) - b‖ ≤ f (x n) - f xStar ∧
      f (x n) - f xStar ≤ (‖yStar‖ + ‖y 0 - yStar‖) * ‖A (x n) - b‖ := by
    obtain ⟨hxn, hsubn, hy'⟩ :=
      (isMethodOfMultipliersStep_iff_subdifferential hρ hf A b (y n) (x n) (y (n + 1))).mp
        (hstep n)
    have hlow_inner : -⟪yStar, A (x n) - b⟫_ℝ ≤ f (x n) - f xStar := by
      have h1 := hsub.2 (x n) hxn
      have hadj : ⟪-(A.adjoint yStar), x n - xStar⟫_ℝ = -⟪yStar, A (x n) - b⟫_ℝ := by
        rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
      linarith
    have hcs_low : -‖yStar‖ * ‖A (x n) - b‖ ≤ -⟪yStar, A (x n) - b⟫_ℝ := by
      have := real_inner_le_norm yStar (A (x n) - b)
      linarith
    have hup_inner : f (x n) - f xStar ≤ -⟪y (n + 1), A (x n) - b⟫_ℝ := by
      have h1 := hsubn.2 xStar hxStar
      have hadj : ⟪-(A.adjoint (y (n + 1))), xStar - x n⟫_ℝ =
          ⟪y (n + 1), A (x n) - b⟫_ℝ := by
        rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
        rw [← neg_sub (A (x n)) b, inner_neg_right, neg_neg]
      linarith
    have hy_norm : ‖y (n + 1)‖ ≤ ‖yStar‖ + ‖y 0 - yStar‖ := by
      have hle : ‖y (n + 1) - yStar‖ ≤ ‖y 0 - yStar‖ :=
        hfejer.antitone_norm_sub hsad (Nat.zero_le (n + 1))
      calc ‖y (n + 1)‖ = ‖(y (n + 1) - yStar) + yStar‖ := by abel_nf
        _ ≤ ‖y (n + 1) - yStar‖ + ‖yStar‖ := norm_add_le _ _
        _ ≤ ‖y 0 - yStar‖ + ‖yStar‖ := add_le_add_left hle _
        _ = ‖yStar‖ + ‖y 0 - yStar‖ := add_comm _ _
    have hcs_up : -⟪y (n + 1), A (x n) - b⟫_ℝ ≤ (‖yStar‖ + ‖y 0 - yStar‖) * ‖A (x n) - b‖ := by
      have h1 : -⟪y (n + 1), A (x n) - b⟫_ℝ ≤ ‖y (n + 1)‖ * ‖A (x n) - b‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-y (n + 1)) (A (x n) - b)
      exact h1.trans (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
    exact ⟨hcs_low.trans hlow_inner, hup_inner.trans hcs_up⟩
  refine ⟨hbounds, ?_⟩
  have hr_tend : Tendsto (fun n ↦ ‖A (x n) - b‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (methodOfMultipliers_residual_sq_summable hρ hf hstep hxStar hsad).2.2
  have hlow_t : Tendsto (fun n ↦ f xStar + (-‖yStar‖) * ‖A (x n) - b‖) atTop (𝓝 (f xStar)) := by
    simpa using (tendsto_const_nhds (x := -‖yStar‖)).mul hr_tend |>.const_add (f xStar)
  have hup_t : Tendsto (fun n ↦ f xStar + (‖yStar‖ + ‖y 0 - yStar‖) * ‖A (x n) - b‖)
      atTop (𝓝 (f xStar)) := by
    simpa using
      (tendsto_const_nhds (x := ‖yStar‖ + ‖y 0 - yStar‖)).mul hr_tend |>.const_add (f xStar)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hup_t
    (fun n ↦ by linarith [(hbounds n).1]) (fun n ↦ by linarith [(hbounds n).2])

/-- **`O(1/N)` ergodic convergence rates for the Method of Multipliers.**
For `N ≥ 1`, let `xBar N := (N : ℝ)⁻¹ • ∑ n ∈ range N, x n` be the Cesàro primal average. Then:
1. Feasibility residual: `‖A (xBar N) - b‖ ≤ 2 * ‖y 0 - yStar‖ / (ρ * N)`.
2. Saddle-point gap:
   `f (xBar N) - f xStar + ⟪yHat, A (xBar N) - b⟫ ≤ ‖y 0 - yHat‖ ^ 2 / (2 * ρ * N)`
   for every dual probe `yHat : Y`.
3. Two-sided objective error:
   `-2 * ‖yStar‖ * ‖y 0 - yStar‖ / (ρ * N) ≤ f (xBar N) - f xStar ≤ ‖y 0‖ ^ 2 / (2 * ρ * N)`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian) (mode := ergodic),
  folklore]
theorem methodOfMultipliers_ergodic_rates
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar)
    {N : ℕ} (hN : 1 ≤ N) :
    let xBar : X := (N : ℝ)⁻¹ • ∑ n ∈ range N, x n
    xBar ∈ s ∧
      ‖A xBar - b‖ ≤ 2 * ‖y 0 - yStar‖ / (ρ * N) ∧
      (∀ yHat : Y, f xBar - f xStar + ⟪yHat, A xBar - b⟫_ℝ ≤
        ‖y 0 - yHat‖ ^ 2 / (2 * ρ * N)) ∧
      (-(2 * ‖yStar‖ * ‖y 0 - yStar‖ / (ρ * N)) ≤ f xBar - f xStar ∧
        f xBar - f xStar ≤ ‖y 0‖ ^ 2 / (2 * ρ * N)) := by
  intro xBar
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hmem (n : ℕ) : x n ∈ s := (hstep n).1
  have hw_nonneg : ∀ n ∈ range N, (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hN_pos.le
  have hw_sum : ∑ _ ∈ range N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have hxBar_mem : xBar ∈ s := by
    dsimp [xBar]
    rw [Finset.smul_sum]
    exact hf.1.sum_mem hw_nonneg hw_sum (fun n _ ↦ hmem n)
  have hf_jens : f xBar ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, f (x n) := by
    simpa [xBar, Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using
      hf.map_sum_le hw_nonneg hw_sum (fun n _ ↦ hmem n)
  have hAxBar : A xBar - b = (N : ℝ)⁻¹ • ∑ n ∈ range N, (A (x n) - b) := by
    dsimp [xBar]
    rw [map_smul, map_sum]
    calc (N : ℝ)⁻¹ • ∑ n ∈ range N, A (x n) - b
        = (N : ℝ)⁻¹ • (∑ n ∈ range N, A (x n) - (N : ℝ) • b) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
      _ = (N : ℝ)⁻¹ • ∑ n ∈ range N, (A (x n) - b) := by
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hy_tele : ∑ n ∈ range N, (A (x n) - b) = ρ⁻¹ • (y N - y 0) := by
    have hterm (n : ℕ) : A (x n) - b = ρ⁻¹ • (y (n + 1) - y n) := by
      have hy' := (hstep n).2.2
      rw [hy']
      calc A (x n) - b = (ρ⁻¹ * ρ) • (A (x n) - b) := by
            rw [inv_mul_cancel₀ hρ.ne', one_smul]
        _ = ρ⁻¹ • (y n + ρ • (A (x n) - b) - y n) := by
            rw [← smul_smul]; congr 1; abel
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.smul_sum, Finset.sum_range_sub y N]
  have hfeas := (isSaddlePointOn_lagrangian_iff f s A b hxStar yStar).mp hsad |>.1
  have hfeas_norm : ‖A xBar - b‖ ≤ 2 * ‖y 0 - yStar‖ / (ρ * N) := by
    rw [hAxBar, hy_tele, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    have hfejer := (methodOfMultipliers_dual_fejer_monotone hρ hf hstep hxStar hsad).2
    have hYN : ‖y N - yStar‖ ≤ ‖y 0 - yStar‖ :=
      hfejer.antitone_norm_sub hsad (Nat.zero_le N)
    have hdiff : ‖y N - y 0‖ ≤ 2 * ‖y 0 - yStar‖ := by
      calc ‖y N - y 0‖ = ‖(y N - yStar) - (y 0 - yStar)‖ := by abel_nf
        _ ≤ ‖y N - yStar‖ + ‖y 0 - yStar‖ := norm_sub_le _ _
        _ ≤ ‖y 0 - yStar‖ + ‖y 0 - yStar‖ := add_le_add_left hYN _
        _ = 2 * ‖y 0 - yStar‖ := by ring
    calc (N : ℝ)⁻¹ * (ρ⁻¹ * ‖y N - y 0‖)
        ≤ (N : ℝ)⁻¹ * (ρ⁻¹ * (2 * ‖y 0 - yStar‖)) := by
          gcongr
      _ = 2 * ‖y 0 - yStar‖ / (ρ * N) := by ring
  have hsad_gap (yHat : Y) :
      f xBar - f xStar + ⟪yHat, A xBar - b⟫_ℝ ≤ ‖y 0 - yHat‖ ^ 2 / (2 * ρ * N) := by
    have hone (n : ℕ) :=
      methodOfMultipliers_oneStep_saddle_bound hρ hf hstep hxStar hfeas yHat n
    have hsum_le : ∑ n ∈ range N, (f (x n) - f xStar + ⟪yHat, A (x n) - b⟫_ℝ) ≤
        (2 * ρ)⁻¹ * ‖y 0 - yHat‖ ^ 2 := by
      have htele : ∑ n ∈ range N, ((2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 -
          (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2) =
          (2 * ρ)⁻¹ * ‖y 0 - yHat‖ ^ 2 - (2 * ρ)⁻¹ * ‖y N - yHat‖ ^ 2 :=
        Finset.sum_range_sub' (fun n ↦ (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2) N
      have hle_term : ∀ n ∈ range N,
          f (x n) - f xStar + ⟪yHat, A (x n) - b⟫_ℝ ≤
            (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 - (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 := by
        intro n _
        linarith [hone n, show (0 : ℝ) ≤ (2 * ρ)⁻¹ * ‖y (n + 1) - y n‖ ^ 2 from by positivity]
      have hsum_tele := (Finset.sum_le_sum hle_term).trans_eq htele
      linarith [show (0 : ℝ) ≤ (2 * ρ)⁻¹ * ‖y N - yHat‖ ^ 2 from by positivity]
    have havg : (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (x n) - f xStar + ⟪yHat, A (x n) - b⟫_ℝ) =
        ((N : ℝ)⁻¹ * ∑ n ∈ range N, f (x n)) - f xStar + ⟪yHat, A xBar - b⟫_ℝ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← inner_sum, hAxBar, inner_smul_right, mul_add, mul_sub,
        show (N : ℝ)⁻¹ * ((N : ℝ) * f xStar) = f xStar from by field_simp [hN_ne]]
    calc f xBar - f xStar + ⟪yHat, A xBar - b⟫_ℝ
        ≤ ((N : ℝ)⁻¹ * ∑ n ∈ range N, f (x n)) - f xStar + ⟪yHat, A xBar - b⟫_ℝ := by
          linarith
      _ = (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (x n) - f xStar + ⟪yHat, A (x n) - b⟫_ℝ) := havg.symm
      _ ≤ (N : ℝ)⁻¹ * ((2 * ρ)⁻¹ * ‖y 0 - yHat‖ ^ 2) := by
          gcongr
      _ = ‖y 0 - yHat‖ ^ 2 / (2 * ρ * N) := by ring
  have hobj_low : -(2 * ‖yStar‖ * ‖y 0 - yStar‖ / (ρ * N)) ≤ f xBar - f xStar := by
    have hsub := (isSaddlePointOn_lagrangian_iff f s A b hxStar yStar).mp hsad |>.2
    have h1 := hsub.2 xBar hxBar_mem
    have hadj : ⟪-(A.adjoint yStar), xBar - xStar⟫_ℝ = -⟪yStar, A xBar - b⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
    have hcs : -⟪yStar, A xBar - b⟫_ℝ ≥ -(‖yStar‖ * ‖A xBar - b‖) := by
      linarith [real_inner_le_norm yStar (A xBar - b)]
    have hmul : ‖yStar‖ * ‖A xBar - b‖ ≤ 2 * ‖yStar‖ * ‖y 0 - yStar‖ / (ρ * N) :=
      (mul_le_mul_of_nonneg_left hfeas_norm (norm_nonneg _)).trans_eq (by ring)
    linarith
  have hobj_up : f xBar - f xStar ≤ ‖y 0‖ ^ 2 / (2 * ρ * N) := by
    simpa using hsad_gap 0
  exact ⟨hxBar_mem, hfeas_norm, hsad_gap, hobj_low, hobj_up⟩

/-- **Weak dual convergence (Hilbert space) for the Method of Multipliers** ([rockafellar1976],
Section 4). Every sequence generated by `IsMethodOfMultipliersStep` converges weakly in `Y` to a
dual Lagrangian saddle multiplier `yLim` for `xStar`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, weak dual convergence of Method of Multipliers"
    (relation := exact)]
theorem methodOfMultipliers_dual_weak_convergence
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar) :
    ∃ yLim : Y, IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yLim ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y yLim)) := by
  let S : Set Y := {yHat | IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yHat}
  have hfejer := (methodOfMultipliers_dual_fejer_monotone hρ hf hstep hxStar hsad).2
  have hS_ne : S.Nonempty := ⟨yStar, hsad⟩
  have hfeas := (isSaddlePointOn_lagrangian_iff f s A b hxStar yStar).mp hsad |>.1
  have hr_tend : Tendsto (fun n ↦ A (x n) - b) atTop (𝓝 0) :=
    (methodOfMultipliers_residual_sq_summable hρ hf hstep hxStar hsad).2.2
  have hf_tend : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xStar)) :=
    (methodOfMultipliers_objective_tendsto hρ hf hstep hxStar hsad).2
  refine hfejer.weak_convergence hS_ne fun φ hφ yLim hyLim ↦ ?_
  rw [Set.mem_ofPred_eq, isSaddlePointOn_lagrangian_iff f s A b hxStar yLim]
  refine ⟨hfeas, hxStar, fun u hu ↦ ?_⟩
  have hsub_n (k : ℕ) : f (x (φ k)) - f u ≤
      ⟪y (φ k + 1), A u - b⟫_ℝ - ⟪y (φ k + 1), A (x (φ k)) - b⟫_ℝ := by
    obtain ⟨_, hsubk, _⟩ :=
      (isMethodOfMultipliersStep_iff_subdifferential hρ hf A b (y (φ k)) (x (φ k))
        (y (φ k + 1))).mp (hstep (φ k))
    have h1 := hsubk.2 u hu
    have hsplit : A u - A (x (φ k)) = (A u - b) - (A (x (φ k)) - b) := by abel
    have hadj : ⟪-(A.adjoint (y (φ k + 1))), u - x (φ k)⟫_ℝ =
        -(⟪y (φ k + 1), A u - b⟫_ℝ - ⟪y (φ k + 1), A (x (φ k)) - b⟫_ℝ) := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hsplit, inner_sub_right]
    linarith
  have hy_step_tend : Tendsto (fun k ↦ toWeakSpace ℝ Y (y (φ k + 1))) atTop
      (𝓝 (toWeakSpace ℝ Y yLim)) := by
    have hdiff_tend : Tendsto (fun k ↦ toWeakSpace ℝ Y (y (φ k + 1) - y (φ k))) atTop
        (𝓝 (0 : WeakSpace ℝ Y)) := by
      have hnorm : Tendsto (fun k ↦ y (φ k + 1) - y (φ k)) atTop (𝓝 0) := by
        have hEq (k : ℕ) : y (φ k + 1) - y (φ k) = ρ • (A (x (φ k)) - b) := by
          rw [(hstep (φ k)).2.2]; abel
        simp_rw [hEq]
        simpa using (tendsto_const_nhds (x := ρ)).smul (hr_tend.comp hφ.tendsto_atTop)
      exact hnorm.toWeakSpace
    have hsum := hyLim.add hdiff_tend
    simpa only [← map_add, add_sub_cancel, add_zero] using hsum
  have h_inner_u : Tendsto (fun k ↦ ⟪y (φ k + 1), A u - b⟫_ℝ) atTop
      (𝓝 ⟪yLim, A u - b⟫_ℝ) :=
    tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy_step_tend (A u - b)
  have h_bd : ∃ R : ℝ, ∀ n, ‖y n‖ ≤ R := by
    obtain ⟨R, hR⟩ := (hfejer.isBounded_range hS_ne).subset_closedBall 0
    refine ⟨R, fun n ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self n)
  obtain ⟨R, hR⟩ := h_bd
  have h_cross_tend : Tendsto (fun k ↦ ⟪y (φ k + 1), A (x (φ k)) - b⟫_ℝ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hr_norm : Tendsto (fun k ↦ R * ‖A (x (φ k)) - b‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := R)).mul
        ((tendsto_zero_iff_norm_tendsto_zero.mp hr_tend).comp hφ.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_norm
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hR (φ k + 1)) (norm_nonneg _))
  have h_rhs_tend : Tendsto (fun k ↦ ⟪y (φ k + 1), A u - b⟫_ℝ -
      ⟪y (φ k + 1), A (x (φ k)) - b⟫_ℝ) atTop (𝓝 ⟪yLim, A u - b⟫_ℝ) := by
    simpa using h_inner_u.sub h_cross_tend
  have h_lhs_tend : Tendsto (fun k ↦ f (x (φ k)) - f u) atTop (𝓝 (f xStar - f u)) :=
    (hf_tend.comp hφ.tendsto_atTop).sub_const (f u)
  have hlim_le : f xStar - f u ≤ ⟪yLim, A u - b⟫_ℝ :=
    le_of_tendsto_of_tendsto' h_lhs_tend h_rhs_tend hsub_n
  have hadj : ⟪-(A.adjoint yLim), u - xStar⟫_ℝ = -⟪yLim, A u - b⟫_ℝ := by
    rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
  linarith

/-- **Strong dual convergence in finite dimensions** for the Method of Multipliers. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem methodOfMultipliers_dual_tendsto_finite_dimensional [FiniteDimensional ℝ Y]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    {A : X →L[ℝ] Y} {b : Y} {x : ℕ → X} {y : ℕ → Y}
    (hstep : ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {yStar : Y}
    (hsad : IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar) :
    ∃ yLim : Y, IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yLim ∧
      Tendsto y atTop (𝓝 yLim) := by
  obtain ⟨yLim, hyLim, hweak⟩ :=
    methodOfMultipliers_dual_weak_convergence hρ hf hstep hxStar hsad
  exact ⟨yLim, hyLim, (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hweak⟩

/-- Search alias for `methodOfMultipliers_dual_tendsto_finite_dimensional`. -/
alias methodOfMultipliers_dual_tendsto_finiteDimensional :=
  methodOfMultipliers_dual_tendsto_finite_dimensional

end AugmentedLagrangianConvergence

end OptimizationDynamics
