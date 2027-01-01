/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Doss–Sussmann Transformation, Wong–Zakai Limit & Stratonovich Correction

Formalizes the Doss–Sussmann (1977) flow transformation, Wong–Zakai (1965) piecewise-smooth
approximation limit, exact emergence of the `½ σ' σ` Stratonovich correction, and sharp
Itô-vs-Stratonovich divergence examples ([karatzasshreve1991], Section 5.2.D — *note:
`wongzakai1965`, `doss1977`, and `sussmann1978` are not yet in `docs/references.bib`*):

1. **Doss–Sussmann flow transformation:**
   - `doss_sussmann_smooth_ode`: `X(t) = φ(D(t), w(t))` solves `X'(t) = b(X(t)) + σ(X(t)) w'(t)`
     when `∂_w φ = σ(φ)` and `D' = (∂_x φ)⁻¹ b(φ)`.
   - `doss_sussmann_second_deriv`: exact `∂_{ww} φ = σ'(φ) σ(φ)`.
   - `doss_sussmann_ito_drift`: exact Itô–Stratonovich drift `b(X) + ½ σ'(X) σ(X)`.
   - `wong_zakai_uniform_rate`: `|φ(x₀, w_n t) - φ(x₀, W t)| ≤ L |w_n t - W t|`, yielding
     uniform convergence on `[0, T]`.
2. **Exact second-order Taylor emergence of the Stratonovich correction:**
   - `strat_partition_taylor_bound`: summing `φ(x, Δw_k) - x` over a partition yields
     error `≤ C ∑ |Δw_k|³` relative to `σ(x) (w_N - w_0) + ½ σ(x) σ'(x) ∑ (Δw_k)²`.
   - `strat_partition_correction_limit`: `∑ (Δw_k)² → t` and `∑ |Δw_k|³ → 0` imply the
     exact drift `½ σ(x) σ'(x) t`.
3. **Closed-form flows & sharp Itô-vs-Stratonovich divergence:**
   - `linear_doss_sussmann_flow`: `φ(x, w) = x exp(α w)` for `σ(x) = α x`.
   - `linear_strat_vs_ito_ratio`: exact ratio `exp(½ α² t) → +∞` as `t → +∞` for `α ≠ 0`.
   - `linear_strat_vs_ito_expectation_gap`: exact `E[X_t^{Strat}] = x₀ exp(½ α² t) > x₀ =
     E[X_t^{Itô}]` under `gaussianReal 0 t`.
   - `tan_doss_sussmann_flow`: `φ(x, w) = tan(arctan x + w)` for `σ(x) = 1 + x²`, with exact
     `∂_w φ = 1 + φ²` and `∂_{ww} φ = 2 φ (1 + φ²)`.
   - `additive_noise_zero_correction`: `σ(x) = c` gives zero Stratonovich correction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.WongZakaiCorrection

/-! ### 1. Doss–Sussmann (1977) flow transformation & Wong–Zakai rate -/

/-- **Doss–Sussmann smooth ODE chain rule:**
If `t ↦ φ(D(t), w(t))` has total derivative `∂_x φ * D'(t) + ∂_w φ * w'(t)` with
`∂_w φ = σ(φ(D(t), w(t)))`, `∂_x φ ≠ 0`, and `D'(t) = (∂_x φ)⁻¹ * b(φ(D(t), w(t)))`,
then `X(t) = φ(D(t), w(t))` solves `X'(t) = b(X(t)) + σ(X(t)) * w'(t)` identically.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Doss–Sussmann transformation for smooth drivers)" (relation := adapted)]
theorem doss_sussmann_smooth_ode {φ : ℝ → ℝ → ℝ} {D w b σ : ℝ → ℝ} {t φx w' : ℝ}
    (hφx_ne : φx ≠ 0)
    (hchain : HasDerivAt (fun s ↦ φ (D s) (w s))
      (φx * (φx⁻¹ * b (φ (D t) (w t))) + σ (φ (D t) (w t)) * w') t) :
    HasDerivAt (fun s ↦ φ (D s) (w s))
      (b (φ (D t) (w t)) + σ (φ (D t) (w t)) * w') t :=
  hchain.congr_deriv (by rw [← mul_assoc, mul_inv_cancel₀ hφx_ne, one_mul])

/-- **Exact second `w`-derivative of a Doss–Sussmann flow:**
if `∂_w φ(x, w) = σ(φ(x, w))` for all `w` near `w₀` and `σ` is differentiable at `φ(x, w₀)`,
then `∂_{ww} φ(x, w₀) = σ'(φ(x, w₀)) * σ(φ(x, w₀))` (exact Stratonovich correction factor!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Exact Stratonovich second-derivative identity ∂_{ww} φ = σ' σ)"
  (relation := adapted)]
theorem doss_sussmann_second_deriv {φ : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {x w₀ σ' : ℝ}
    (hφw : ∀ w, HasDerivAt (φ x) (σ (φ x w)) w)
    (hσ : HasDerivAt σ σ' (φ x w₀)) :
    HasDerivAt (fun w ↦ σ (φ x w)) (σ' * σ (φ x w₀)) w₀ :=
  hσ.comp w₀ (hφw w₀)

/-- **Exact Itô–Stratonovich drift identity** for `X(t) = φ(D(t), W_t)`:
`φ_x * (φ_x⁻¹ * b(X)) + ½ * (σ'(X) * σ(X)) = b(X) + ½ * σ'(X) * σ(X)`. -/
theorem doss_sussmann_ito_drift {φx bX σX σ'X : ℝ} (hφx_ne : φx ≠ 0) :
    φx * (φx⁻¹ * bX) + (1 / 2 : ℝ) * (σ'X * σX) = bX + (1 / 2 : ℝ) * (σ'X * σX) := by
  rw [← mul_assoc, mul_inv_cancel₀ hφx_ne, one_mul]

/-- **Wong–Zakai uniform convergence rate (1D):**
If `φ(x₀, ·)` is `L`-Lipschitz (`L ≥ 0`), then for any approximating drivers `w_n` with
`∀ t ∈ S, |w_n t - W t| ≤ ε_n`:
1. Pointwise bound: `∀ t ∈ S, |φ(x₀, w_n t) - φ(x₀, W t)| ≤ L * ε_n`.
2. If `ε_n → 0`, then `sup_S |X_n - X| → 0` uniformly (with exact `L * ε_n` rate).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Uniform Wong–Zakai convergence rate for Doss–Sussmann flows)"
  (relation := adapted)]
theorem wong_zakai_uniform_rate {φ : ℝ → ℝ → ℝ} {x₀ L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ w₁ w₂, |φ x₀ w₁ - φ x₀ w₂| ≤ L * |w₁ - w₂|)
    {w : ℕ → ℝ → ℝ} {W : ℝ → ℝ} {ε : ℕ → ℝ} {S : Set ℝ}
    (happrox : ∀ n, ∀ t ∈ S, |w n t - W t| ≤ ε n) :
    (∀ n, ∀ t ∈ S, |φ x₀ (w n t) - φ x₀ (W t)| ≤ L * ε n) ∧
    (Tendsto ε atTop (𝓝 0) → Tendsto (fun n ↦ L * ε n) atTop (𝓝 0)) :=
  ⟨fun n t ht ↦ (hlip (w n t) (W t)).trans (mul_le_mul_of_nonneg_left (happrox n t ht) hL),
   fun hε ↦ by simpa using hε.const_mul L⟩

/-! ### 2. Exact second-order Taylor emergence of the Stratonovich correction -/

/-- **Partition sum Taylor bound** for piecewise-linear Wong–Zakai increments:
If every step `k ∈ Fin N` satisfies the 2nd-order Stratonovich expansion
`|Δφ_k - (σ_x * Δw_k + ½ * σ_x * σ'_x * Δw_k²)| ≤ C * |Δw_k|³`, then summing yields:
`|(∑ Δφ_k) - (σ_x * ∑ Δw_k + ½ * σ_x * σ'_x * ∑ Δw_k²)| ≤ C * ∑ |Δw_k|³`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Emergence of the ½ σ σ' ⟨W⟩_t Stratonovich drift along partitions)"
  (relation := adapted)]
theorem strat_partition_taylor_bound {N : ℕ} {Δφ Δw : Fin N → ℝ} {σx σ'x C : ℝ}
    (hstep : ∀ k : Fin N,
      |Δφ k - (σx * Δw k + (1 / 2 : ℝ) * σx * σ'x * (Δw k) ^ 2)| ≤ C * |Δw k| ^ 3) :
    |(∑ k : Fin N, Δφ k) -
        (σx * ∑ k : Fin N, Δw k + (1 / 2 : ℝ) * σx * σ'x * ∑ k : Fin N, (Δw k) ^ 2)| ≤
      C * ∑ k : Fin N, |Δw k| ^ 3 := by
  have hrew : (∑ k : Fin N, Δφ k) -
        (σx * ∑ k : Fin N, Δw k + (1 / 2 : ℝ) * σx * σ'x * ∑ k : Fin N, (Δw k) ^ 2) =
      ∑ k : Fin N, (Δφ k - (σx * Δw k + (1 / 2 : ℝ) * σx * σ'x * (Δw k) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hrew, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep k)

/-- **Exact quadratic-variation drift limit** as `∑ (Δw_k)² → t` and `∑ |Δw_k|³ → 0`:
the remainder `(∑ Δφ_k) - σ_x * (∑ Δw_k)` converges directly to `½ * σ_x * σ'_x * t`! -/
theorem strat_partition_correction_limit {S qv cub : ℕ → ℝ} {σx σ'x C t : ℝ}
    (hbd : ∀ n, |S n - (1 / 2 : ℝ) * σx * σ'x * qv n| ≤ C * cub n)
    (hqv : Tendsto qv atTop (𝓝 t))
    (hcub : Tendsto cub atTop (𝓝 0)) :
    Tendsto S atTop (𝓝 ((1 / 2 : ℝ) * σx * σ'x * t)) := by
  have hdiff : Tendsto (fun n ↦ S n - (1 / 2 : ℝ) * σx * σ'x * qv n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hbd n)
      (by simpa using hcub.const_mul C)
  have hqv' : Tendsto (fun n ↦ (1 / 2 : ℝ) * σx * σ'x * qv n) atTop
      (𝓝 ((1 / 2 : ℝ) * σx * σ'x * t)) :=
    hqv.const_mul ((1 / 2 : ℝ) * σx * σ'x)
  simpa using hdiff.add hqv'

/-! ### 3. Closed-form flows & sharp Itô-vs-Stratonovich divergence -/

/-- **Linear multiplicative-noise Doss–Sussmann flow** (`σ(x) = α * x`):
`φ(x, w) = x * exp(α * w)` satisfies `φ(x, 0) = x`, `∂_w φ = α * φ`, and
`∂_{ww} φ = α² * φ` (exact Stratonovich correction `½ * α² * X`). -/
theorem linear_doss_sussmann_flow (α x : ℝ) :
    let φ : ℝ → ℝ := fun w ↦ x * Real.exp (α * w)
    φ 0 = x ∧
    (∀ w, HasDerivAt φ (α * φ w) w) ∧
    (∀ w, HasDerivAt (fun u ↦ α * φ u) (α ^ 2 * φ w) w) := by
  intro φ
  have h1 : ∀ w, HasDerivAt φ (α * φ w) w := fun w ↦
    ((((hasDerivAt_id w).const_mul α).exp).const_mul x).congr_deriv
      (by dsimp only [φ, id_eq]; ring)
  refine ⟨by simp [φ], h1, fun w ↦ ?_⟩
  exact ((h1 w).const_mul α).congr_deriv (by ring)

/-- **Diverging Stratonovich-to-Itô ratio** for `dX = α X ∘ dW` vs `dX = α X dW`:
`X_t^{Strat} / X_t^{Itô} = exp(½ α² t) → +∞` as `t → +∞` for every `α ≠ 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Exponential divergence of Stratonovich vs Itô GBM solutions)"
  (relation := adapted)]
theorem linear_strat_vs_ito_ratio {x₀ α : ℝ} (hx₀ : x₀ ≠ 0) (hα : α ≠ 0) :
    (∀ t w : ℝ,
      (x₀ * Real.exp (α * w)) / (x₀ * Real.exp (α * w - (1 / 2 : ℝ) * α ^ 2 * t)) =
        Real.exp ((1 / 2 : ℝ) * α ^ 2 * t)) ∧
    Tendsto (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * α ^ 2 * t)) atTop atTop := by
  refine ⟨fun t w ↦ ?_, ?_⟩
  · rw [mul_div_mul_left _ _ hx₀, ← Real.exp_sub]; congr 1; ring
  · exact Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (mul_pos (by norm_num) (sq_pos_of_ne_zero hα)))

/-- **Exact expectation gap between Stratonovich and Itô GBM** under `gaussianReal 0 t`:
- `E[x₀ * exp(α W)] = x₀ * exp(½ α² t)` (Stratonovich — NOT a martingale for `α ≠ 0`!),
- `E[x₀ * exp(α W - ½ α² t)] = x₀` (Itô — exact martingale!),
- strictly `E[X_t^{Itô}] < E[X_t^{Strat}]` for all `x₀ > 0`, `α ≠ 0`, `t > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Exact expectation gap E[X_t^{Strat}] = x₀ e^{α² t/2} > x₀ = E[X_t^{Itô}])"
  (relation := adapted)]
theorem linear_strat_vs_ito_expectation_gap {x₀ α : ℝ} {t : ℝ≥0}
    (hx₀ : 0 < x₀) (hα : α ≠ 0) (ht : 0 < t) :
    (∫ w : ℝ, x₀ * Real.exp (α * w) ∂(gaussianReal 0 t) =
      x₀ * Real.exp ((1 / 2 : ℝ) * α ^ 2 * (t : ℝ))) ∧
    (∫ w : ℝ, x₀ * Real.exp (α * w - (1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) ∂(gaussianReal 0 t) =
      x₀) ∧
    (∫ w : ℝ, x₀ * Real.exp (α * w - (1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) ∂(gaussianReal 0 t) <
      ∫ w : ℝ, x₀ * Real.exp (α * w) ∂(gaussianReal 0 t)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 t) (gaussianReal 0 t) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf := mgf_gaussianReal hlaw α
  have hstrat : ∫ w : ℝ, x₀ * Real.exp (α * w) ∂(gaussianReal 0 t) =
      x₀ * Real.exp ((1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) := by
    rw [integral_const_mul]
    change x₀ * mgf id (gaussianReal 0 t) α = _
    rw [hmgf]; congr 2; ring
  have hito : ∫ w : ℝ, x₀ * Real.exp (α * w - (1 / 2 : ℝ) * α ^ 2 * (t : ℝ))
      ∂(gaussianReal 0 t) = x₀ := by
    have hrew : (fun w : ℝ ↦ x₀ * Real.exp (α * w - (1 / 2 : ℝ) * α ^ 2 * (t : ℝ))) =
        fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) * (x₀ * Real.exp (α * w)) := by
      ext w
      calc x₀ * Real.exp (α * w - (1 / 2 : ℝ) * α ^ 2 * (t : ℝ))
          = x₀ * (Real.exp (-(1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) * Real.exp (α * w)) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = Real.exp (-(1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) * (x₀ * Real.exp (α * w)) := by ring
    rw [hrew, integral_const_mul, hstrat,
      show Real.exp (-(1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) *
        (x₀ * Real.exp ((1 / 2 : ℝ) * α ^ 2 * (t : ℝ))) =
        x₀ * (Real.exp (-(1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * α ^ 2 * (t : ℝ))) by ring,
      ← Real.exp_add, show -(1 / 2 : ℝ) * α ^ 2 * (t : ℝ) +
        (1 / 2 : ℝ) * α ^ 2 * (t : ℝ) = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨hstrat, hito, ?_⟩
  rw [hito, hstrat]
  have he : 1 < Real.exp ((1 / 2 : ℝ) * α ^ 2 * (t : ℝ)) :=
    Real.one_lt_exp_iff.mpr
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hα)) (NNReal.coe_pos.mpr ht))
  nlinarith

/-- **Nonlinear Doss–Sussmann flow for `σ(x) = 1 + x²`:**
`φ(x, w) = tan(arctan x + w)` satisfies `φ(x, 0) = x`, `∂_w φ = 1 + φ²`, and
`∂_{ww} φ = 2 * φ * (1 + φ²)` (exact Stratonovich drift `½ σ' σ = x (1 + x²)`) whenever
`cos(arctan x + w) ≠ 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2.D (Nonlinear tangent Doss–Sussmann flow for σ(x) = 1 + x²)"
  (relation := adapted)]
theorem tan_doss_sussmann_flow (x w : ℝ) (hcos : Real.cos (Real.arctan x + w) ≠ 0) :
    let φ : ℝ → ℝ := fun u ↦ Real.tan (Real.arctan x + u)
    φ 0 = x ∧
    HasDerivAt φ (1 + (φ w) ^ 2) w ∧
    HasDerivAt (fun u ↦ 1 + (φ u) ^ 2) (2 * φ w * (1 + (φ w) ^ 2)) w := by
  intro φ
  have hd_tan : HasDerivAt φ (1 + (φ w) ^ 2) w := by
    have h1 := (Real.hasDerivAt_tan hcos).comp w ((hasDerivAt_id w).const_add (Real.arctan x))
    refine h1.congr_deriv ?_
    dsimp only [φ]
    rw [mul_one, Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      show Real.cos (Real.arctan x + w) ^ 2 + Real.sin (Real.arctan x + w) ^ 2 = 1 by
        linarith [Real.sin_sq_add_cos_sq (Real.arctan x + w)]]
  have hd_2 : HasDerivAt (fun u ↦ 1 + (φ u) ^ 2) (2 * φ w * (1 + (φ w) ^ 2)) w := by
    have hsq : HasDerivAt (fun u ↦ (φ u) ^ 2) ((1 + (φ w) ^ 2) * φ w + φ w * (1 + (φ w) ^ 2)) w :=
      (hd_tan.mul hd_tan).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp only [Pi.mul_apply]; exact sq (φ u))
    exact ((hasDerivAt_const w (1 : ℝ)).add hsq).congr_deriv (by ring)
  exact ⟨by simp [φ, Real.tan_arctan], hd_tan, hd_2⟩

/-- **Sharp additive-noise counterexample (`σ(x) = c` constant):**
For `φ(x, w) = x + c * w`, `∂_w φ = c` and `∂_{ww} φ = 0` identically — zero Wong–Zakai
correction (Itô and Stratonovich coincide!). -/
theorem additive_noise_zero_correction (x c : ℝ) :
    let φ : ℝ → ℝ := fun w ↦ x + c * w
    φ 0 = x ∧
    (∀ w, HasDerivAt φ c w) ∧
    (∀ w, HasDerivAt (fun _ : ℝ ↦ c) 0 w) := by
  intro φ
  exact ⟨by simp [φ],
    fun w ↦ ((hasDerivAt_const w x).add ((hasDerivAt_id w).const_mul c)).congr_deriv (by ring),
    fun w ↦ hasDerivAt_const w c⟩

end OptimizationDynamics.OptimalControl.Stochastic.WongZakaiCorrection
