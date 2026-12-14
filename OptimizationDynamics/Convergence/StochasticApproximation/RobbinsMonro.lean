/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# The Robbins–Monro theorem

Stochastic approximation seeks a zero `x⋆` of a vector field `g : E → E` on a real Hilbert space
from noisy evaluations: `x (n + 1) = x n - γ n • (g (x n) + ξ n)`. If `g` is coercive at `x⋆`
(`κ ‖v - x⋆‖² ≤ ⟪g v, v - x⋆⟫` with `κ > 0`) and grows at most linearly there
(`‖g v‖ ≤ L ‖v - x⋆‖`), the noise is centered given the past with conditional second moments
`μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - x⋆‖²`, and the steps satisfy `∑ γ n = ∞`, `∑ γ n² < ∞`, then
`x n → x⋆` almost surely. For gradient fields `g = ∇f` of strongly convex functions this is
stochastic gradient descent; for the game operator of a strongly monotone game it is stochastic
gradient play.

## Main results

* `robbinsMonro_almost_sure_convergence`: almost-sure convergence of stochastic approximation.

## References

* [robbins1951] for the method and convergence in `L²`, [blum1954] for almost-sure convergence,
  [robbins1971] for the almost-supermartingale argument used here.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {g : E → E} {xStar : E} {γ : ℕ → ℝ} {κ L A B : ℝ} {x ξ : ℕ → Ω → E}

/-- **The Robbins–Monro theorem.** On a real Hilbert space, let `g` be `κ`-coercive at `x⋆`,
`κ ‖v - x⋆‖² ≤ ⟪g v, v - x⋆⟫` with `κ > 0`, with linear growth `‖g v‖ ≤ L ‖v - x⋆‖` (so
`g x⋆ = 0`). Let `x` be adapted to `ℱ` with `x 0` square integrable and
`x (n + 1) = x n - γ n • (g (x n) + ξ n)`, where the noise `ξ n` is square integrable, centered
given `ℱ n`, `μ[ξ n | ℱ n] = 0`, with conditional second moment
`μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - x⋆‖²` (`A, B ≥ 0`). If `γ n ≥ 0`, `∑ γ n = ∞` and `∑ γ n² < ∞`,
then `x n → x⋆` almost surely.

The recursion comes from [robbins1951], Theorem 1. This almost-sure result differs from the
finite-dimensional theory of [blum1954] by using a real Hilbert space, one-point coercivity,
and a conditional second-moment bound. The proof uses [robbins1971]. -/
@[main_result, cite blum1954 "Almost-sure convergence" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro)
    (mode := almostSure)]
theorem robbinsMonro_almost_sure_convergence [IsFiniteMeasure μ] (hκ : 0 < κ)
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪g v, v - xStar⟫_ℝ) (hlip : ∀ v, ‖g v‖ ≤ L * ‖v - xStar‖)
    (hγ : ∀ n, 0 ≤ γ n) (hγs : ¬ Summable γ) (hγ2 : Summable fun n ↦ γ n ^ 2)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ)
    (hupdate : ∀ n ω, x (n + 1) ω = x n ω - γ n • (g (x n ω) + ξ n ω))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) := by
  -- all iterates are square integrable
  have hL2 : ∀ n, MemLp (x n) 2 μ := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      exact memLp_two_of_eq_sub_smul hlip
        ((hx (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (hupdate n) ih (hξ n)
  refine ae_tendsto_of_condExp_norm_sub_sq_le (ℱ := ℱ) (a := fun n ↦ 2 * (L ^ 2 + B) * γ n ^ 2)
    (b := fun n ↦ 2 * A * γ n ^ 2) (γ := fun n ↦ 2 * κ * γ n) hx
    (fun n ↦ ((hL2 n).sub (memLp_const xStar)).norm.integrable_sq)
    (fun n ↦ by positivity) (hγ2.mul_left _) (fun n ↦ by positivity) (hγ2.mul_left _)
    (fun n ↦ mul_nonneg (by positivity) (hγ n)) (fun h ↦ hγs ?_) fun n ↦ ?_
  · exact (h.mul_left (2 * κ)⁻¹).congr fun n ↦ by field_simp
  · filter_upwards [condExp_norm_sub_sq_le_of_eq_sub_smul (ℱ.le n) (hγ n) hmono hlip (hx n)
      (hL2 n) (hξ n) ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq (hupdate n)
      (hmean n) (hvar n)] with ω hω
    exact hω.trans_eq (by ring)

@[deprecated (since := "2026-12-13")]
alias robbinsMonro_ae_tendsto := robbinsMonro_almost_sure_convergence

@[deprecated (since := "2026-12-13")]
alias robbinsMonro_almostSureConvergence :=
  OptimizationDynamics.robbinsMonro_almost_sure_convergence

end OptimizationDynamics
