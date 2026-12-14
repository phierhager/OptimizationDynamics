/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Hilbert.Extragradient.TwoStep
public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.Convergence.ExtragradientPlus.Lipschitz
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Convergence of the extragradient method on operators with a Minty solution

Korpelevich's extragradient method `z_{t+1} = z_t - γ T (z_t - γ T z_t)` is the extragradient
method with equal step sizes. For `L`-Lipschitz `T` with a solution `z` of the Minty variational
inequality (e.g. a zero of a monotone `T`) and `γ L < 1`, its residuals are square-summable,
`∑_{t < N} ‖T z_t‖² ≤ ‖z_0 - z‖² / (γ² (1 - γ² L²))`, and `T z_t → 0`.

## Main results

* `extragradient_residual_sum_sq_le_of_minty`
* `extragradient_residual_convergence_of_minty`

## References

* [korpelevich1976] for the extragradient method.
* [gorbunov2023], Theorem 4.2, of which these are the case `ρ = 0`, `γ₁ = γ₂`.
-/

public section

open Filter Finset Topology
open Set (univ)
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {L : ℝ≥0}
  {γ : ℝ} {z : H}

/-- **Square-summable residuals of the extragradient method.** For `L`-Lipschitz `T` with a Minty
solution `z` and `0 < γ`, `γ L < 1`, the extragradient iterates satisfy
`∑_{t < N} ‖T z_t‖² ≤ ‖z_0 - z‖² / (γ² (1 - L² γ²))`. This is [gorbunov2023], Theorem 4.2,
inequality (10), with `ρ = 0` and `γ₁ = γ₂ = γ`; it differs from the source in that a Minty
solution replaces monotonicity (star-monotonicity), and the space is any real inner product
space. -/
@[cite gorbunov2023 "Theorem 4.2, (10) (arXiv v3)" (relation := adapted),
  convergence (problem := minty) (algorithm := extragradient) (mode := bestIterate)
    (rate := "O(1/T) for the best squared residual")]
theorem extragradient_residual_sum_sq_le_of_minty (hT : LipschitzWith L T) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hz : IsMintySolution (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H)
    (N : ℕ) :
    ∑ t ∈ range N, ‖T (extragradientPlus γ γ T z₀ t)‖ ^ 2 ≤
      ‖z₀ - z‖ ^ 2 / (γ * γ * (1 - L ^ 2 * γ ^ 2)) :=
  extragradientPlus_residual_sum_sq_le hT hγ hγL hγ (by simp)
    (isMintySolution_iff_isWeakMintySolution_zero.mp hz) z₀ N

/-- **Residual convergence of the extragradient method.** For `L`-Lipschitz `T` with a Minty
solution `z` and `0 < γ`, `γ L < 1`, the extragradient iterates satisfy `T z_t → 0`. This is the
qualitative consequence of [gorbunov2023], Theorem 4.2, inequality (10), with `ρ = 0` and
`γ₁ = γ₂`; it differs from the source as described in
`extragradient_residual_sum_sq_le_of_minty`. -/
@[cite gorbunov2023 "Theorem 4.2, (10) (arXiv v3)" (relation := adapted),
  convergence (problem := minty) (algorithm := extragradient) (mode := lastIterate)]
theorem extragradient_residual_convergence_of_minty (hT : LipschitzWith L T) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hz : IsMintySolution (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) :
    Tendsto (fun t ↦ ‖T (extragradientPlus γ γ T z₀ t)‖) atTop (𝓝 0) :=
  extragradientPlus_residual_convergence hT hγ hγL hγ (by simp)
    (isMintySolution_iff_isWeakMintySolution_zero.mp hz) z₀

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_sum_sq_le_of_isMintySolution :=
  OptimizationDynamics.extragradient_residual_sum_sq_le_of_minty

@[deprecated (since := "2026-12-13")]
alias extragradientPlus_tendsto_of_isMintySolution :=
  OptimizationDynamics.extragradient_residual_convergence_of_minty

@[deprecated (since := "2026-12-13")]
alias extragradient_residualConvergence_of_minty :=
  OptimizationDynamics.extragradient_residual_convergence_of_minty

@[deprecated (since := "2026-12-13")]
alias extragradient_residualSumSq_le_of_minty :=
  OptimizationDynamics.extragradient_residual_sum_sq_le_of_minty

end OptimizationDynamics
