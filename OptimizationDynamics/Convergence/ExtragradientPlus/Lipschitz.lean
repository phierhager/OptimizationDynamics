/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Hilbert.Extragradient.TwoStep
import OptimizationDynamics.Dynamics.Hilbert.ZeroSet
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Residual convergence of extragradient on weak Minty operators

For a Lipschitz operator admitting a weak Minty solution, the two-step extragradient estimate
gives square-summable residuals at the iterates. In a proper space the distance to the zero
set also tends to zero.

## Main results

* `extragradientPlus_residual_sum_sq_le`: a finite-horizon squared-residual budget.
* `extragradientPlus_residual_convergence`: the residual tends to zero.
* `extragradientPlus_distance_to_zero_set_vanishes`: convergence of the distance to the zero set.

## References

* [gorbunov2023], arXiv 2210.13831v3, Theorem 4.2, inequality (10).
-/

public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {L : ℝ≥0}
  {γ₁ γ₂ ρ : ℝ} {z : H}

private theorem extragradientPlus_descent_iterate (hT : LipschitzWith L T) (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hρ : γ₂ ≤ γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) (t : ℕ) :
    ‖extragradientPlus γ₁ γ₂ T z₀ (t + 1) - z‖ ^ 2 ≤ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2 -
      γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) * ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2 := by
  have h := extragradientPlus_descent hT hγ₁.le hγ₂.le hwm z₀ t
  have : 0 ≤ γ₂ * (γ₁ - γ₂ - ρ) *
      ‖T (extragradientPlus γ₁ γ₂ T z₀ t - γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγ₂.le (by linarith)) (sq_nonneg _)
  linarith

/-- **Summability of the residuals of the extragradient method on weak Minty operators.** For
`L`-Lipschitz `T` with a weak Minty solution `z` with parameter `ρ`, step sizes `0 < γ₁`,
`γ₁ L < 1` and `0 < γ₂ ≤ γ₁ - ρ`, the extragradient iterates satisfy
`∑_{t < N} ‖T z_t‖² ≤ ‖z_0 - z‖² / (γ₁ γ₂ (1 - L² γ₁²))`. This is [gorbunov2023], Theorem 4.2,
inequality (10) (stated there on `ℝ^d` for star-negatively comonotone operators with parameter
`ρ' = ρ / 2 ≥ 0`), in any real inner product space and for every real `ρ`. -/
@[main_result, cite gorbunov2023 "Theorem 4.2, (10) (arXiv v3)" (relation := generalizes),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/T) for the best squared residual")]
theorem extragradientPlus_residual_sum_sq_le (hT : LipschitzWith L T) (hγ₁ : 0 < γ₁)
    (hγ₁L : γ₁ * L < 1) (hγ₂ : 0 < γ₂) (hρ : γ₂ ≤ γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) (N : ℕ) :
    ∑ t ∈ range N, ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2 ≤
      ‖z₀ - z‖ ^ 2 / (γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2)) := by
  have hc : 0 < γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) := by
    have h0 : 0 ≤ γ₁ * L := mul_nonneg hγ₁.le L.coe_nonneg
    exact mul_pos (mul_pos hγ₁ hγ₂) (by nlinarith)
  exact sum_range_le_div_of_le_sub_mul (V := fun t ↦ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2)
    (a := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2) hc (fun _ ↦ sq_nonneg _)
    (extragradientPlus_descent_iterate hT hγ₁ hγ₂ hρ hwm z₀) N

/-- **Convergence of the residual of the extragradient method on weak Minty operators.** Under
the hypotheses of `extragradientPlus_residual_sum_sq_le`, `‖T z_t‖ → 0`. This is the consequence of
[gorbunov2023], Theorem 4.2, inequality (10), for the last iterate; it differs from the source in
being qualitative, and it holds in any real inner product space and for every real `ρ`. -/
@[cite gorbunov2023 "Theorem 4.2, (10) (arXiv v3)" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := lastIterate)]
theorem extragradientPlus_residual_convergence (hT : LipschitzWith L T) (hγ₁ : 0 < γ₁)
    (hγ₁L : γ₁ * L < 1) (hγ₂ : 0 < γ₂) (hρ : γ₂ ≤ γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) :
    Tendsto (fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖) atTop (𝓝 0) := by
  have hc : 0 < γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) := by
    have h0 : 0 ≤ γ₁ * L := mul_nonneg hγ₁.le L.coe_nonneg
    exact mul_pos (mul_pos hγ₁ hγ₂) (by nlinarith)
  have h := (tendsto_zero_of_le_sub_mul (V := fun t ↦ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2)
    (a := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2) hc (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_nonneg _) (extragradientPlus_descent_iterate hT hγ₁ hγ₂ hρ hwm z₀)).sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

/-- **Distance to the zero set for the extragradient method on weak Minty operators.** Under the
hypotheses of `extragradientPlus_residual_sum_sq_le` and in a proper space,
`dist(z_t, zer T) → 0`. This is the finite-dimensional consequence of [gorbunov2023],
Theorem 4.2, inequality (10); it differs from the source in being a statement about the distance
to the zero set, and it holds for every real `ρ`. -/
@[cite gorbunov2023 "Theorem 4.2, (10) (arXiv v3)" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := lastIterate)]
theorem extragradientPlus_distance_to_zero_set_vanishes [ProperSpace H] (hT : LipschitzWith L T)
    (hγ₁ : 0 < γ₁) (hγ₁L : γ₁ * L < 1) (hγ₂ : 0 < γ₂) (hρ : γ₂ ≤ γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) :
    Tendsto (fun t ↦ Metric.infDist (extragradientPlus γ₁ γ₂ T z₀ t) {x | T x = 0}) atTop
      (𝓝 0) := by
  have hc : 0 ≤ γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) := by
    have h0 : 0 ≤ γ₁ * L := mul_nonneg hγ₁.le L.coe_nonneg
    exact mul_nonneg (mul_pos hγ₁ hγ₂).le (by nlinarith)
  have hanti : Antitone fun t ↦ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2 :=
    antitone_of_le_sub_mul (a := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2) hc
      (fun _ ↦ sq_nonneg _) (extragradientPlus_descent_iterate hT hγ₁ hγ₂ hρ hwm z₀)
  refine tendsto_infDist_setOfPred_apply_eq_zero hT.continuous
    (extragradientPlus_residual_convergence hT hγ₁ hγ₁L hγ₂ hρ hwm z₀)
    (w := z) (R := ‖z₀ - z‖) fun t ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hanti (Nat.zero_le t))

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_sum_sq_le := OptimizationDynamics.extragradientPlus_residual_sum_sq_le

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_tendsto := OptimizationDynamics.extragradientPlus_residual_convergence

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_tendsto_infDist :=
  OptimizationDynamics.extragradientPlus_distance_to_zero_set_vanishes

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_distanceToZeroSet_vanishes :=
  OptimizationDynamics.extragradientPlus_distance_to_zero_set_vanishes

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_residualConvergence :=
  OptimizationDynamics.extragradientPlus_residual_convergence

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_residualSumSq_le :=
  OptimizationDynamics.extragradientPlus_residual_sum_sq_le

end OptimizationDynamics
