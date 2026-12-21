/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.TwoTimescaleSA

/-!
# Two-timescale Actor–Critic convergence (`15.21`)

This module specializes the general Hilbert-space two-timescale stochastic approximation theory of
`OptimizationDynamics/Convergence/StochasticOptimization/TwoTimescaleSA.lean` (`twoTimescaleSA`,
`two_timescale_const_step_mean_square_le`, `two_timescale_diminishing_mean_square_le`,
`two_timescale_almost_sure_convergence`) to coupled **two-timescale Actor–Critic** algorithms on
**arbitrary complete real Hilbert spaces `(E₁, E₂)`** and **arbitrary filtered probability spaces
`(Ω, mΩ, μ, ℱ)`**:

* **Slow actor** `θ_{n+1} = θ_n - α_n • (F₁(θ_n, w_n) + ξ₁_n)` driven by the critic estimate `w_n`.
* **Fast critic** `w_{n+1} = w_n - β_n • (F₂(θ_n, w_n) + ξ₂_n)` tracking the optimal value-function
  parameter `w*(θ)` for the current policy `θ` (e.g., linear TD critic `F₂(θ, w) = A(θ) w - b(θ)`
  with strongly monotone `A(θ)` and unique equilibrium `w*(θ) = A(θ)⁻¹ b(θ)`).
* **Main theorems (`15.21`):**
  1. `two_timescale_ac_const_step_rate`: constant-step `(α₀, β₀)` finite-time coupled mean-square
     error bound (geometric decay plus `O(α₀ + β₀)` noise floor).
  2. `two_timescale_ac_diminishing_rate`: diminishing-step `(α_n, β_n)` finite-time coupled
     mean-square convergence bound with `α_n / β_n → 0`.
  3. `two_timescale_ac_almost_sure_convergence`: Konda–Tsitsiklis / Borkar almost-sure convergence
     `θ_n → θ*` and `w_n → w*(θ*)` a.s. via Robbins–Siegmund.

## References

* [konda2003] for two-timescale Actor–Critic algorithms and almost-sure convergence.
* [borkar1997] for general two-timescale stochastic approximation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.RL

open OptimizationDynamics.StochasticOptimization

section TwoTimescaleAC

variable {E₁ E₂ Ω : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- Two-timescale linear critic operator `F₂(θ, w) = A(θ)(w - w*(θ))` with strong monotonicity
modulus `κ_c` and operator norm bound `L_c`. -/
def linearCriticOp (A : E₁ → E₂ →L[ℝ] E₂) (wStar : E₁ → E₂) (θ : E₁) (w : E₂) : E₂ :=
  A θ (w - wStar θ)

/-- **Constant-step two-timescale Actor–Critic finite-time mean-square bound (`15.21`).** On
arbitrary complete real Hilbert spaces `E₁` (actor) and `E₂` (critic) and filtered probability
space `(Ω, mΩ, μ, ℱ)`, couples a strongly monotone actor `F₁` with a strongly monotone linear critic
`linearCriticOp A wStar` under constant step sizes `(α₀, β₀)`, proving geometric decay plus an
`O(α₀ + β₀)` noise floor directly from `two_timescale_const_step_mean_square_le`.

Adapted from [konda2003] and [borkar1997]: differs from the sources by establishing an explicit
non-asymptotic mean-square bound on arbitrary complete real Hilbert spaces. -/
@[main_result, cite borkar1997 "Theorem 2, constant-step two-timescale AC" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Geometric decay (1 - ρ)^n plus O(α₀ + β₀) noise floor")]
theorem two_timescale_ac_const_step_rate
    {F₁ : E₁ → E₂ → E₁} {A : E₁ → E₂ →L[ℝ] E₂} {θStar : E₁} {wStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_w κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_w : 0 ≤ L_w)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hA_cont : Continuous A)
    (hwStar_lip : ∀ u v, ‖wStar u - wStar v‖ ≤ L_w * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - θStar‖ ^ 2 ≤ ⟪F₁ u (wStar u), u - θStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (wStar u)‖ ≤ L₁ * ‖u - θStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (wStar u)‖ ≤ L₁₂ * ‖v - wStar u‖)
    (hA_mono : ∀ u d, κ₂ * ‖d‖ ^ 2 ≤ ⟪A u d, d⟫_ℝ)
    (hA_bound : ∀ u, ‖A u‖ ≤ L₂)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hβL : β₀ * L₂ ^ 2 ≤ κ₂) (hβκ : β₀ * κ₂ ≤ 1)
    (hα_stab : 2 * α₀ * L₁ ^ 2 +
      24 * (2 * L₁₂ ^ 2 / κ₁ + 2 * α₀ * L₁₂ ^ 2) * L_w ^ 2 * L₁ ^ 2 *
        (α₀ / β₀) ^ 2 / κ₂ ^ 2 ≤ κ₁ / 4)
    (hαβ_stab : 6 * L_w ^ 2 * L₁₂ ^ 2 * α₀ ^ 2 ≤ β₀ ^ 2 * κ₂ ^ 2 / 8)
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (θ₀ : E₁) (w₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_sq : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_sq : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) (n : ℕ) :
    let x := fun m ω ↦ (twoTimescaleSA F₁ (linearCriticOp A wStar)
      (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ θ₀ w₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ (linearCriticOp A wStar)
      (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ θ₀ w₀ m ω).2
    let C₁₂ := 2 * L₁₂ ^ 2 / κ₁ + 2 * α₀ * L₁₂ ^ 2
    let w := 4 * C₁₂ * α₀ / (β₀ * κ₂)
    let ρ := min (κ₁ * α₀ / 4) (β₀ * κ₂ / 8)
    let η_noise := (α₀ ^ 2 + 12 * C₁₂ * L_w ^ 2 * α₀ ^ 3 / (β₀ ^ 2 * κ₂ ^ 2)) * σ₁ ^ 2 +
      8 * C₁₂ * α₀ * β₀ / κ₂ * σ₂ ^ 2
    ∫ ω, ‖x n ω - θStar‖ ^ 2 ∂μ + w * ∫ ω, ‖y n ω - wStar (x n ω)‖ ^ 2 ∂μ ≤
      (1 - ρ) ^ n * (‖θ₀ - θStar‖ ^ 2 + w * ‖w₀ - wStar θ₀‖ ^ 2) + η_noise / ρ := by
  have hwStar_cont : Continuous wStar :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_w, hL_w⟩) fun u v ↦ by
      change dist (wStar u) (wStar v) ≤ L_w * dist u v
      simpa only [dist_eq_norm] using hwStar_lip u v).continuous
  have hF₂_cont : Continuous fun p : E₁ × E₂ ↦ linearCriticOp A wStar p.1 p.2 :=
    (hA_cont.comp continuous_fst).clm_apply (continuous_snd.sub (hwStar_cont.comp continuous_fst))
  exact two_timescale_const_step_mean_square_le hL₁ hL₁₂ hL₂ hL_w hκ₁ hκ₂
    hF₁_cont hF₂_cont hwStar_lip hF₁_bar_mono hF₁_bar_lip hF₁_coup
    (fun u v ↦ hA_mono u (v - wStar u))
    (fun u v ↦ (ContinuousLinearMap.le_opNorm (A u) (v - wStar u)).trans
      (mul_le_mul_of_nonneg_right (hA_bound u) (norm_nonneg _)))
    hα₀ hβ₀ hβL hβκ hα_stab hαβ_stab ξ₁ ξ₂ θ₀ w₀
    hξ₁_m hξ₂_m hξ₁_sq hξ₂_sq hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var n

/-- **Diminishing-step two-timescale Actor–Critic mean-square bound (`15.21`).** Specializes
`two_timescale_diminishing_mean_square_le` to a strongly monotone actor `F₁` coupled with a
strongly monotone linear TD critic `linearCriticOp A wStar` on arbitrary complete real Hilbert
spaces `(E₁, E₂)` and filtered probability spaces `(Ω, mΩ, μ, ℱ)`.

Adapted from [konda2003] and [borkar1997]: differs from the sources by deriving the exact
finite-time coupled diminishing-step inequality directly from `two_timescale_diminishing_mean_
square_le`. -/
@[main_result, cite borkar1997 "Theorem 2, diminishing-step two-timescale AC" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O((n + γ)^(-2/3)) slow and fast mean-square decay")]
theorem two_timescale_ac_diminishing_rate
    {F₁ : E₁ → E₂ → E₁} {A : E₁ → E₂ →L[ℝ] E₂} {θStar : E₁} {wStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_w κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_w : 0 ≤ L_w)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hA_cont : Continuous A)
    (hwStar_lip : ∀ u v, ‖wStar u - wStar v‖ ≤ L_w * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - θStar‖ ^ 2 ≤ ⟪F₁ u (wStar u), u - θStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (wStar u)‖ ≤ L₁ * ‖u - θStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (wStar u)‖ ≤ L₁₂ * ‖v - wStar u‖)
    (hA_mono : ∀ u d, κ₂ * ‖d‖ ^ 2 ≤ ⟪A u d, d⟫_ℝ)
    (hA_bound : ∀ u, ‖A u‖ ≤ L₂)
    {c_α c_β γ : ℝ} (hc_α : 0 < c_α) (hc_β : 0 < c_β) (hγ : 3 ≤ γ)
    (hκ_α : 8 ≤ κ₁ * c_α) (hκ_β : 16 ≤ c_β * κ₂)
    (hβL : (c_β / γ ^ (2 / 3 : ℝ)) * L₂ ^ 2 ≤ κ₂)
    (hβκ : (c_β / γ ^ (2 / 3 : ℝ)) * κ₂ ≤ 1)
    (hα_stab : 2 * (c_α / γ) * L₁ ^ 2 +
      24 * (2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2) * L_w ^ 2 * L₁ ^ 2 *
        ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 / κ₂ ^ 2 ≤ κ₁ / 4)
    (hαβ_stab : 6 * L_w ^ 2 * L₁₂ ^ 2 * ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 ≤ κ₂ ^ 2 / 8)
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (θ₀ : E₁) (w₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_sq : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_sq : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let α := fun k : ℕ ↦ c_α / ((k : ℝ) + γ)
    let β := fun k : ℕ ↦ c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
    let x := fun m ω ↦ (twoTimescaleSA F₁ (linearCriticOp A wStar) α β ξ₁ ξ₂ θ₀ w₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ (linearCriticOp A wStar) α β ξ₁ ξ₂ θ₀ w₀ m ω).2
    let C₁₂ := 2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2
    let w0 := 4 * C₁₂ * (c_α / γ) / ((c_β / γ ^ (2 / 3 : ℝ)) * κ₂)
    let C_noise_V :=
      (c_α ^ 2 / γ ^ (1 / 3 : ℝ) +
        12 * C₁₂ * L_w ^ 2 * c_α ^ 3 / (c_β ^ 2 * κ₂ ^ 2)) * σ₁ ^ 2 +
        (8 * C₁₂ * c_α * c_β / κ₂) * σ₂ ^ 2
    let C_x := max (γ ^ (2 / 3 : ℝ) * (‖θ₀ - θStar‖ ^ 2 + w0 * ‖w₀ - wStar θ₀‖ ^ 2))
      (2 * C_noise_V)
    let C_noise_y :=
      6 * L_w ^ 2 * L₁ ^ 2 * c_α ^ 2 / (c_β * κ₂) * C_x / γ ^ (2 / 3 : ℝ) +
        3 * L_w ^ 2 * c_α ^ 2 / (c_β * κ₂) * σ₁ ^ 2 + 2 * c_β ^ 2 * σ₂ ^ 2
    let C_y := max (γ ^ (2 / 3 : ℝ) * ‖w₀ - wStar θ₀‖ ^ 2) (2 * C_noise_y)
    ∀ n,
      (∫ ω, ‖x n ω - θStar‖ ^ 2 ∂μ ≤ C_x / ((n : ℝ) + γ) ^ (2 / 3 : ℝ)) ∧
      (∫ ω, ‖y n ω - wStar (x n ω)‖ ^ 2 ∂μ ≤ C_y / ((n : ℝ) + γ) ^ (2 / 3 : ℝ)) := by
  have hwStar_cont : Continuous wStar :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_w, hL_w⟩) fun u v ↦ by
      change dist (wStar u) (wStar v) ≤ L_w * dist u v
      simpa only [dist_eq_norm] using hwStar_lip u v).continuous
  have hF₂_cont : Continuous fun p : E₁ × E₂ ↦ linearCriticOp A wStar p.1 p.2 :=
    (hA_cont.comp continuous_fst).clm_apply (continuous_snd.sub (hwStar_cont.comp continuous_fst))
  exact two_timescale_diminishing_mean_square_le hL₁ hL₁₂ hL₂ hL_w hκ₁ hκ₂
    hF₁_cont hF₂_cont hwStar_lip hF₁_bar_mono hF₁_bar_lip hF₁_coup
    (fun u v ↦ hA_mono u (v - wStar u))
    (fun u v ↦ (ContinuousLinearMap.le_opNorm (A u) (v - wStar u)).trans
      (mul_le_mul_of_nonneg_right (hA_bound u) (norm_nonneg _)))
    hc_α hc_β hγ hκ_α hκ_β hβL hβκ hα_stab hαβ_stab ξ₁ ξ₂ θ₀ w₀
    hξ₁_m hξ₂_m hξ₁_sq hξ₂_sq hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var

/-- **Konda–Tsitsiklis / Borkar almost-sure convergence of two-timescale Actor–Critic (`15.21`).**
Under Robbins–Monro step sizes with timescale separation `α_k / β_k → 0` and
`∑ α_k² / β_k < ∞`, the coupled actor–critic iterates `(θ_n, w_n)` converge almost surely to
`(θ*, w*(θ*))` on arbitrary complete real Hilbert spaces `(E₁, E₂)` and filtered probability
spaces `(Ω, mΩ, μ, ℱ)` via `two_timescale_almost_sure_convergence` (Robbins–Siegmund).

Adapted from [konda2003] and [borkar1997]: differs from the sources by reusing the Hilbert-space
Robbins–Siegmund two-timescale theorem directly for linear TD critics. -/
@[main_result, cite konda2003 "Theorem 4.1, two-timescale AC almost-sure convergence"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure convergence to (θStar, wStar θStar)")]
theorem two_timescale_ac_almost_sure_convergence
    {F₁ : E₁ → E₂ → E₁} {A : E₁ → E₂ →L[ℝ] E₂} {θStar : E₁} {wStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_w κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_w : 0 ≤ L_w)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hA_cont : Continuous A)
    (hwStar_lip : ∀ u v, ‖wStar u - wStar v‖ ≤ L_w * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - θStar‖ ^ 2 ≤ ⟪F₁ u (wStar u), u - θStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (wStar u)‖ ≤ L₁ * ‖u - θStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (wStar u)‖ ≤ L₁₂ * ‖v - wStar u‖)
    (hA_mono : ∀ u d, κ₂ * ‖d‖ ^ 2 ≤ ⟪A u d, d⟫_ℝ)
    (hA_bound : ∀ u, ‖A u‖ ≤ L₂)
    (α β : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hβL : ∀ k, β k * L₂ ^ 2 ≤ κ₂) (hβκ : ∀ k, β k * κ₂ ≤ 1)
    (hα_div : ¬ Summable α)
    (hα_sq : Summable fun k ↦ α k ^ 2)
    (hβ_sq : Summable fun k ↦ β k ^ 2)
    (hα2_β : Summable fun k ↦ α k ^ 2 / β k)
    (hα_β_tend : Tendsto (fun k ↦ α k / β k) atTop (𝓝 0))
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (θ₀ : E₁) (w₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_sq : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_sq : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let z := twoTimescaleSA F₁ (linearCriticOp A wStar) α β ξ₁ ξ₂ θ₀ w₀
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (z n ω).1) atTop (𝓝 θStar) ∧
        Tendsto (fun n ↦ (z n ω).2) atTop (𝓝 (wStar θStar)) := by
  have hwStar_cont : Continuous wStar :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_w, hL_w⟩) fun u v ↦ by
      change dist (wStar u) (wStar v) ≤ L_w * dist u v
      simpa only [dist_eq_norm] using hwStar_lip u v).continuous
  have hF₂_cont : Continuous fun p : E₁ × E₂ ↦ linearCriticOp A wStar p.1 p.2 :=
    (hA_cont.comp continuous_fst).clm_apply (continuous_snd.sub (hwStar_cont.comp continuous_fst))
  exact two_timescale_almost_sure_convergence hL₁ hL₁₂ hL₂ hL_w hκ₁ hκ₂
    hF₁_cont hF₂_cont hwStar_lip hF₁_bar_mono hF₁_bar_lip hF₁_coup
    (fun u v ↦ hA_mono u (v - wStar u))
    (fun u v ↦ (ContinuousLinearMap.le_opNorm (A u) (v - wStar u)).trans
      (mul_le_mul_of_nonneg_right (hA_bound u) (norm_nonneg _)))
    α β hα_pos hβ_pos hβL hβκ hα_div hα_sq hβ_sq hα2_β hα_β_tend ξ₁ ξ₂ θ₀ w₀
    hξ₁_m hξ₂_m hξ₁_sq hξ₂_sq hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var

end TwoTimescaleAC

end OptimizationDynamics.RL
