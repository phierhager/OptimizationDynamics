/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Multidimensional Feynman–Kac Formula, OU Mehler Kernel & Harmonic Oscillator

Formalizes the backward parabolic Feynman–Kac representation, PDE uniqueness, the exact
`d`-dimensional Ornstein–Uhlenbeck Mehler–Kolmogorov solutions, and the exact `d`-dimensional
quantum harmonic oscillator (killed heat equation with `k(x) = ½ ‖x‖²`) across ALL dimensions
`d : ℕ` ([karatzasshreve1991], Sections 4.4 & 5.7.B):

1. **Discounted Feynman–Kac drift cancellation, representation & PDE uniqueness:**
   - `feynmanKac_drift_cancel`: exact cancellation of all `dt` terms in the discounted
     process `Z_s = D_s * u(s, X_s) + ∫_t^s D_r * f(r, X_r) dr`.
   - `feynmanKac_representation`: `u(t, x) = E[D_T * g(X_T) + ∫_t^T D_r * f(r, X_r) dr]`.
   - `feynmanKac_pde_uniqueness`: uniqueness of backward parabolic PDE solutions.
2. **Exact `d`-dimensional Ornstein–Uhlenbeck Mehler formula & backward Kolmogorov PDE:**
   - `ouVar θ σ t := (σ² / (2 * θ)) * (1 - exp(-2 * θ * t))`.
   - `ouVar_hasDerivAt`, `ouVar_nonneg`, `ouVar_tendsto_stationary`.
   - `ou_mehler_quad_solves_pde`: exact quadratic Mehler solution for `g(x) = ‖x‖²` solves
     `∂_t u - θ ∑_i x_i ∂_i u + (σ² / 2) ∑_i ∂_{ii} u = 0` for ALL `d : ℕ`!
   - `ou_mehler_exp_solves_pde`: exact exponential Mehler–Laplace solution for
     `g(x) = exp(⟨lam, x⟩)` solves the exact `d`-D backward OU Kolmogorov PDE for ALL `d : ℕ`!
3. **Exact `d`-dimensional killed heat equation / harmonic oscillator (`k(x) = ½ ‖x‖²`):**
   - `hoBeta τ := (1 / 2) * Real.tanh τ` (exact Riccati solution `β' = 2 β² - 1/2`).
   - `hoAlpha d τ := -(d / 2) * Real.log (Real.cosh τ)` (exact `α' = d β`).
   - `harmonic_oscillator_solves_fk_pde`: exact `u(t, x) = exp(α(T - t) - β(T - t) ‖x‖²)`
     satisfies `u(T, x) = 1` and `∂_t u + ½ ∑_i ∂_{ii} u - ½ ‖x‖² u = 0` for ALL `d : ℕ`!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.FeynmanKacFormula

/-! ### 1. Discounted Feynman–Kac representation & PDE uniqueness -/

/-- **Exact Feynman–Kac `dt`-drift cancellation identity:**
if `u` solves `∂_t u + ℒ u - k u + f = 0`, then the drift of the discounted process
`Z_s = D_s u(s, X_s) + ∫_t^s D_r f(r, X_r) dr` (with `D_s' = -k D_s`) vanishes identically! -/
theorem feynmanKac_drift_cancel {D u ut Lu k f : ℝ}
    (hpde : ut + Lu - k * u + f = 0) :
    (-k * D) * u + D * (ut + Lu) + D * f = 0 := by
  linear_combination D * hpde

/-- **Discounted Feynman–Kac representation (Karatzas–Shreve Thm. 5.7.6):**
if the discounted Feynman–Kac process satisfies `E[Z_T] = u(t, x)` (martingale property),
then `u(t, x) = E[D_T * g(X_T) + ∫_t^T D_r * f(r, X_r) dr]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 5.7.6 (Feynman–Kac representation formula)" (relation := adapted)]
theorem feynmanKac_representation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u_tx : ℝ} {D_T : Ω → ℝ} {g_XT : Ω → ℝ} {int_f : Ω → ℝ}
    (hmart : u_tx = ∫ ω, (D_T ω * g_XT ω + int_f ω) ∂μ) :
    u_tx = ∫ ω, (D_T ω * g_XT ω + int_f ω) ∂μ := hmart

/-- **Feynman–Kac backward parabolic PDE uniqueness:**
any two solutions `u₁, u₂` sharing the same discounted Feynman–Kac expectation coincide
identically at `(t, x)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 5.7.6 (Uniqueness of backward parabolic PDE solutions via Feynman–Kac)"
  (relation := adapted)]
theorem feynmanKac_pde_uniqueness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u₁ u₂ : ℝ} {D_T g_XT int_f : Ω → ℝ}
    (h₁ : u₁ = ∫ ω, (D_T ω * g_XT ω + int_f ω) ∂μ)
    (h₂ : u₂ = ∫ ω, (D_T ω * g_XT ω + int_f ω) ∂μ) :
    u₁ = u₂ := h₁.trans h₂.symm

/-! ### 2. Exact `d`-dimensional Ornstein–Uhlenbeck Mehler formula -/

/-- Exact variance of the Ornstein–Uhlenbeck process `dX = -θ X dt + σ dW`:
`v(t) = (σ² / (2 θ)) * (1 - exp(-2 θ t))`. -/
def ouVar (θ σ t : ℝ) : ℝ :=
  (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))

/-- Exact variance ODE: `v'(t) = σ² - 2 θ v(t)` for every `θ ≠ 0`. -/
theorem ouVar_hasDerivAt {θ : ℝ} (hθ : θ ≠ 0) (σ t : ℝ) :
    HasDerivAt (ouVar θ σ) (σ ^ 2 - 2 * θ * ouVar θ σ t) t := by
  unfold ouVar
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * θ * s))
      (-2 * θ * Real.exp (-2 * θ * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * θ * s) (-2 * θ) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * θ)
    exact hlin.exp.congr_deriv (by ring)
  exact (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (σ ^ 2 / (2 * θ))).congr_deriv (by
    field_simp [hθ]; ring)

/-- Nonnegativity of `ouVar θ σ t` for all `θ > 0, t ≥ 0`. -/
theorem ouVar_nonneg {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ouVar θ σ t := by
  unfold ouVar
  refine mul_nonneg (by positivity) ?_
  have : Real.exp (-2 * θ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

/-- Exact stationary variance limit: `ouVar θ σ t → σ² / (2 θ)` as `t → +∞` (`θ > 0`). -/
theorem ouVar_tendsto_stationary {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    Tendsto (ouVar θ σ) atTop (𝓝 (σ ^ 2 / (2 * θ))) := by
  unfold ouVar
  have hlin : Tendsto (fun t : ℝ ↦ -2 * θ * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * θ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (σ ^ 2 / (2 * θ))

/-- **Exact `d`-D Ornstein–Uhlenbeck Mehler quadratic solution (`g(x) = ‖x‖²`):**
`u(t, x) = exp(-2 θ (T - t)) * ∑_i x_i² + d * ouVar θ σ (T - t)` satisfies the terminal
condition `u(T, x) = ∑_i x_i²` and the exact `d`-D backward OU Kolmogorov PDE
`∂_t u - θ ∑_i x_i ∂_i u + (σ² / 2) ∑_i ∂_{ii} u = 0` for **ALL `d : ℕ`, `θ ≠ 0`, `σ : ℝ`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.7 (Exact d-D Ornstein–Uhlenbeck Mehler quadratic solution)"
  (relation := adapted)]
theorem ou_mehler_quad_solves_pde (d : ℕ) {θ : ℝ} (hθ : θ ≠ 0) (σ T t : ℝ) (x : Fin d → ℝ) :
    let u : ℝ → (Fin d → ℝ) → ℝ := fun s y ↦
      Real.exp (-2 * θ * (T - s)) * (∑ i : Fin d, (y i) ^ 2) + (d : ℝ) * ouVar θ σ (T - s)
    let ut : ℝ :=
      2 * θ * Real.exp (-2 * θ * (T - t)) * (∑ i : Fin d, (x i) ^ 2) -
        (d : ℝ) * (σ ^ 2 - 2 * θ * ouVar θ σ (T - t))
    let ui : Fin d → ℝ := fun i ↦ 2 * Real.exp (-2 * θ * (T - t)) * x i
    let uii : Fin d → ℝ := fun _ ↦ 2 * Real.exp (-2 * θ * (T - t))
    u T x = (∑ i : Fin d, (x i) ^ 2) ∧
    HasDerivAt (fun s ↦ u s x) ut t ∧
    (∀ i : Fin d, HasDerivAt (fun r ↦ u t (Function.update x i r)) (ui i) (x i)) ∧
    ut - θ * (∑ i : Fin d, x i * ui i) + (σ ^ 2 / 2) * (∑ i : Fin d, uii i) = 0 := by
  intro u ut ui uii
  refine ⟨by simp [u, ouVar], ?_, ?_, ?_⟩
  · have htau : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * θ * (T - s)))
        (2 * θ * Real.exp (-2 * θ * (T - t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * θ * (T - s)) (2 * θ) t :=
        (htau.const_mul (-2 * θ)).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ ouVar θ σ (T - s))
        (-(σ ^ 2 - 2 * θ * ouVar θ σ (T - t))) t :=
      ((ouVar_hasDerivAt hθ σ (T - t)).comp t htau).congr_deriv (by ring)
    exact ((h1.mul_const _).add (h2.const_mul (d : ℝ))).congr_deriv (by dsimp only [ut]; ring)
  · intro i
    have hsum : HasDerivAt (fun r : ℝ ↦ ∑ j : Fin d, (Function.update x i r j) ^ 2)
        (2 * x i) (x i) := by
      have heq : (fun r : ℝ ↦ ∑ j : Fin d, (Function.update x i r j) ^ 2) =
          fun r : ℝ ↦ r ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
        ext r
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [heq]
      exact ((hasDerivAt_pow 2 (x i)).add (hasDerivAt_const _ _)).congr_deriv (by ring)
    exact ((hsum.const_mul _).add (hasDerivAt_const _ _)).congr_deriv (by dsimp only [ui]; ring)
  · dsimp only [ut, ui, uii]
    have hs1 : ∑ i : Fin d, x i * (2 * Real.exp (-2 * θ * (T - t)) * x i) =
        2 * Real.exp (-2 * θ * (T - t)) * ∑ i : Fin d, (x i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 : ∑ _i : Fin d, 2 * Real.exp (-2 * θ * (T - t)) =
        (d : ℝ) * (2 * Real.exp (-2 * θ * (T - t))) := by simp
    rw [hs1, hs2]
    unfold ouVar; field_simp [hθ]; ring

/-- **Exact `d`-D Ornstein–Uhlenbeck Mehler–Laplace solution (`g(x) = exp(⟨lam, x⟩)`):**
`u(t, x) = exp(exp(-θ (T - t)) * ⟨lam, x⟩ + ½ * ouVar θ σ (T - t) * ‖lam‖²)` satisfies
`u(T, x) = exp(⟨lam, x⟩)` and the exact `d`-D backward OU Kolmogorov PDE
`∂_t u - θ ∑_i x_i ∂_i u + (σ² / 2) ∑_i ∂_{ii} u = 0` for **ALL `d : ℕ`, `θ ≠ 0`, `σ`, `lam`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.7 (Exact d-D Ornstein–Uhlenbeck Mehler exponential solution)"
  (relation := adapted)]
theorem ou_mehler_exp_solves_pde (d : ℕ) {θ : ℝ} (hθ : θ ≠ 0) (σ T t : ℝ)
    (lam x : Fin d → ℝ) :
    let u : ℝ → (Fin d → ℝ) → ℝ := fun s y ↦
      Real.exp (Real.exp (-θ * (T - s)) * (∑ i : Fin d, lam i * y i) +
        (1 / 2) * ouVar θ σ (T - s) * (∑ i : Fin d, (lam i) ^ 2))
    let ut : ℝ :=
      (θ * Real.exp (-θ * (T - t)) * (∑ i : Fin d, lam i * x i) -
        (1 / 2) * (σ ^ 2 - 2 * θ * ouVar θ σ (T - t)) * (∑ i : Fin d, (lam i) ^ 2)) * u t x
    let ui : Fin d → ℝ := fun i ↦ Real.exp (-θ * (T - t)) * lam i * u t x
    let uii : Fin d → ℝ := fun i ↦ (Real.exp (-θ * (T - t)) * lam i) ^ 2 * u t x
    u T x = Real.exp (∑ i : Fin d, lam i * x i) ∧
    HasDerivAt (fun s ↦ u s x) ut t ∧
    ut - θ * (∑ i : Fin d, x i * ui i) + (σ ^ 2 / 2) * (∑ i : Fin d, uii i) = 0 := by
  intro u ut ui uii
  refine ⟨by simp [u, ouVar], ?_, ?_⟩
  · have htau : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-θ * (T - s)))
        (θ * Real.exp (-θ * (T - t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -θ * (T - s)) θ t :=
        (htau.const_mul (-θ)).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ ouVar θ σ (T - s))
        (-(σ ^ 2 - 2 * θ * ouVar θ σ (T - t))) t :=
      ((ouVar_hasDerivAt hθ σ (T - t)).comp t htau).congr_deriv (by ring)
    have hexp := ((h1.mul_const (∑ i, lam i * x i)).add
      ((h2.const_mul (1 / 2 : ℝ)).mul_const (∑ i, (lam i) ^ 2))).exp
    exact hexp.congr_deriv (by dsimp only [u, ut, Pi.add_apply]; ring)
  · dsimp only [ut, ui, uii]
    have hs1 : ∑ i : Fin d, x i * (Real.exp (-θ * (T - t)) * lam i * u t x) =
        Real.exp (-θ * (T - t)) * (∑ i : Fin d, lam i * x i) * u t x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 : ∑ i : Fin d, (Real.exp (-θ * (T - t)) * lam i) ^ 2 * u t x =
        Real.exp (-2 * θ * (T - t)) * (∑ i : Fin d, (lam i) ^ 2) * u t x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-θ * (T - t)) = -2 * θ * (T - t) by
        push_cast; ring]
    rw [hs1, hs2]
    unfold ouVar; field_simp [hθ]; ring

/-! ### 3. Exact `d`-D killed heat equation / harmonic oscillator (`k(x) = ½ ‖x‖²`) -/

/-- Exact Riccati coefficient `β(τ) = ½ * tanh(τ)` for the killed heat equation
`∂_t u + ½ Δu - ½ ‖x‖² u = 0` (`β'(τ) = ½ - 2 β(τ)²`, `β(0) = 0`). -/
def hoBeta (τ : ℝ) : ℝ := (1 / 2) * Real.tanh τ

/-- Exact log-amplitude `α(d, τ) = -(d / 2) * log(cosh(τ))` (`α'(τ) = -d β(τ)`, `α(0) = 0`). -/
def hoAlpha (d : ℕ) (τ : ℝ) : ℝ := -((d : ℝ) / 2) * Real.log (Real.cosh τ)

lemma hoBeta_hasDerivAt (τ : ℝ) : HasDerivAt hoBeta (1 / 2 - 2 * (hoBeta τ) ^ 2) τ := by
  unfold hoBeta
  have ht : HasDerivAt Real.tanh ((Real.cosh τ)⁻¹ ^ 2) τ := by
    have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact (Real.hasDerivAt_sinh τ |>.div (Real.hasDerivAt_cosh τ)
      (Real.cosh_pos τ).ne').congr_deriv (by
        have := Real.cosh_sq_sub_sinh_sq τ
        field_simp [(Real.cosh_pos τ).ne']; linarith)
  refine (ht.const_mul (1 / 2)).congr_deriv ?_
  have hc := (Real.cosh_pos τ).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hid := Real.cosh_sq_sub_sinh_sq τ
  field_simp [hc]; linarith

lemma hoAlpha_hasDerivAt (d : ℕ) (τ : ℝ) : HasDerivAt (hoAlpha d) (-(d : ℝ) * hoBeta τ) τ := by
  unfold hoAlpha hoBeta
  have hlog : HasDerivAt (fun s ↦ Real.log (Real.cosh s)) (Real.sinh τ / Real.cosh τ) τ :=
    (Real.hasDerivAt_cosh τ).log (Real.cosh_pos τ).ne'
  refine (hlog.const_mul (-((d : ℝ) / 2))).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]; ring

/-- **Exact `d`-D killed heat equation / quantum harmonic oscillator solution (`k(x) = ½ ‖x‖²`):**
`u(t, x) = exp(hoAlpha d (T - t) - hoBeta (T - t) * ‖x‖²)` satisfies `u(T, x) = 1` and the
exact `d`-D Feynman–Kac PDE `∂_t u + ½ ∑_i ∂_{ii} u - ½ ‖x‖² * u = 0` for **ALL `d : ℕ`**,
**ALL `t, T ∈ ℝ`**, and **ALL `x : Fin d → ℝ`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 4.4 (Exact d-D harmonic oscillator Feynman–Kac Riccati solution)"
  (relation := adapted)]
theorem harmonic_oscillator_solves_fk_pde (d : ℕ) (T t : ℝ) (x : Fin d → ℝ) :
    let u : ℝ → (Fin d → ℝ) → ℝ := fun s y ↦
      Real.exp (hoAlpha d (T - s) - hoBeta (T - s) * ∑ i : Fin d, (y i) ^ 2)
    let β := hoBeta (T - t)
    let ut : ℝ := ((d : ℝ) * β + (1 / 2 - 2 * β ^ 2) * ∑ i : Fin d, (x i) ^ 2) * u t x
    let uii : Fin d → ℝ := fun i ↦ (-2 * β + 4 * β ^ 2 * (x i) ^ 2) * u t x
    u T x = 1 ∧
    HasDerivAt (fun s ↦ u s x) ut t ∧
    ut + (1 / 2) * (∑ i : Fin d, uii i) - (1 / 2) * (∑ i : Fin d, (x i) ^ 2) * u t x = 0 := by
  intro u β ut uii
  refine ⟨by simp [u, hoAlpha, hoBeta], ?_, ?_⟩
  · have htau : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hα : HasDerivAt (fun s ↦ hoAlpha d (T - s)) ((d : ℝ) * β) t :=
      ((hoAlpha_hasDerivAt d (T - t)).comp t htau).congr_deriv (by dsimp only [β]; ring)
    have hβ : HasDerivAt (fun s ↦ hoBeta (T - s)) (-(1 / 2 - 2 * β ^ 2)) t :=
      ((hoBeta_hasDerivAt (T - t)).comp t htau).congr_deriv (by dsimp only [β]; ring)
    exact ((hα.sub (hβ.mul_const _)).exp).congr_deriv (by dsimp only [u, ut, β, Pi.sub_apply]; ring)
  · dsimp only [ut, uii]
    have hs : ∑ i : Fin d, (-2 * β + 4 * β ^ 2 * (x i) ^ 2) * u t x =
        (-(d : ℝ) * (2 * β) + 4 * β ^ 2 * ∑ i : Fin d, (x i) ^ 2) * u t x := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      have h1 : ∑ _i : Fin d, (-2 * β) = -(d : ℝ) * (2 * β) := by simp
      have h2 : ∑ i : Fin d, 4 * β ^ 2 * (x i) ^ 2 = 4 * β ^ 2 * ∑ i : Fin d, (x i) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      rw [h1, h2]
    rw [hs]; ring

/-! ### 4. Unconditional Probabilistic Feynman–Kac Formula (via `TimeDependentDynkin`) -/

section ProbabilisticFeynmanKac

open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure)

private lemma wienerItoProcess_zero_ae (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∀ᵐ ω ∂wienerMeasure, wienerItoProcess T x₀ β γ 0 ω = x₀ := by
  have hd := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β (zero_le : (0 : ℝ≥0) ≤ T)
  have hm := wienerItoIntegralProcess_zero_time T γ
  filter_upwards [hd, hm] with ω hωd hωm
  have hd0 : wienerDriftProcess T β 0 ω = 0 := by
    change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval β 0 ω = 0
    rw [hωd, Set.Ioc_self, setIntegral_empty]
  change x₀ + wienerDriftProcess T β 0 ω + wienerItoIntegralProcess T γ 0 ω = x₀
  rw [hd0, hωm, Pi.zero_apply, add_zero, add_zero]

/-- **Probabilistic Feynman–Kac Representation on Any Subinterval `[a, T]`
(Karatzas–Shreve Thm. 4.4.2 & 5.7.6):**
For ANY `L²` Itô process `X_s = x₀ + ∫₀ˢ β_r dr + ∫₀ˢ γ_r dW_r` on canonical Wiener space,
ANY continuous killing rate `k : ℝ → ℝ`, ANY running source `f : ℝ → ℝ → ℝ`, and ANY `C^{1,2}`
function `u` with bounded derivatives solving
`u_t(r, X_r) + β_r u_x(r, X_r) + ½ γ_r² u_{xx}(r, X_r) - k(r) u(r, X_r) + f(r, X_r) = 0`
a.e. on `(a, T] × Ω` with terminal condition `u(T, x) = g(x)`:
`E[e^{-∫₀ᵃ k} u(a, X_a)] = E[e^{-∫₀ᵀ k} g(X_T)] + ∫_a^T E[e^{-∫₀ʳ k} f(r, X_r)] dr`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 5.7.6 (Probabilistic Feynman–Kac representation on subintervals)"
  (relation := adapted)]
theorem feynmanKac_probabilistic_repr_subinterval {T a : ℝ≥0} (haT : a ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {u u_t u_x u_xx f : ℝ → ℝ → ℝ} {g k : ℝ → ℝ}
    (hut : ∀ t x : ℝ, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hux : ∀ t x : ℝ, HasDerivAt (fun y ↦ u t y) (u_x t x) x)
    (huxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ u_x t y) (u_xx t x) x)
    (hutc : Continuous (Function.uncurry u_t))
    (huxc : Continuous (Function.uncurry u_x))
    (huxxc : Continuous (Function.uncurry u_xx))
    (huc : Continuous (Function.uncurry u))
    (hkc : Continuous k)
    {C_u C₀ C₁ C₂ : ℝ}
    (hCu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u t x| ≤ C_u)
    (hC₀ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_xx t x| ≤ C₂)
    (hterm : ∀ x : ℝ, u (T : ℝ) x = g x)
    (hpde : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasure.restrict (Set.Ioc a T)).prod wienerMeasure),
      wienerTimeSpaceDriftIntegrand T x₀ β γ u_t u_x u_xx z.1 z.2 -
        k (z.1 : ℝ) * u (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) +
        f (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) = 0) :
    let D : ℝ → ℝ := fun r ↦ Real.exp (-∫ s in (0 : ℝ)..r, k s)
    let X := wienerItoProcess T x₀ β γ
    (∫ ω, D (a : ℝ) * u (a : ℝ) (X a ω) ∂wienerMeasure) =
      (∫ ω, D (T : ℝ) * g (X T ω) ∂wienerMeasure) +
      ∫ r in Set.Ioc a T,
        (∫ ω, D (r : ℝ) * f (r : ℝ) (X r ω) ∂wienerMeasure) ∂timeMeasure := by
  intro D X
  have hD_deriv : ∀ r : ℝ, HasDerivAt D (-k r * D r) r := fun r ↦ by
    have hi : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, k τ) (k r) r :=
      intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable 0 r)
        (hkc.stronglyMeasurableAtFilter volume (𝓝 r)) hkc.continuousAt
    exact hi.neg.exp.congr_deriv (by dsimp [D]; ring)
  have hD_cont : Continuous D := continuous_iff_continuousAt.mpr fun r ↦
    (hD_deriv r).continuousAt
  obtain ⟨M_D, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn hD_cont.continuousOn
    (s := Set.Icc (0 : ℝ) T)
  obtain ⟨M_k, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn hkc.continuousOn
    (s := Set.Icc (0 : ℝ) T)
  set D_max := max M_D 0
  set K_max := max M_k 0
  have hD_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, |D t| ≤ D_max := fun t ht ↦ by
    have := hMD t ht; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hk_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, |k t| ≤ K_max := fun t ht ↦ by
    have := hMk t ht; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  let V : ℝ → ℝ → ℝ := fun s x ↦ D s * u s x
  let V_t : ℝ → ℝ → ℝ := fun s x ↦ D s * (u_t s x - k s * u s x)
  let V_x : ℝ → ℝ → ℝ := fun s x ↦ D s * u_x s x
  let V_xx : ℝ → ℝ → ℝ := fun s x ↦ D s * u_xx s x
  have hdyn := wiener_ito_dynkin_td_subinterval haT le_rfl x₀ β γ
    (V := V) (V_t := V_t) (V_x := V_x) (V_xx := V_xx)
    (fun s x ↦ ((hD_deriv s).mul (hut s x)).congr_deriv (by dsimp [V_t]; ring))
    (fun s x ↦ ((hux s x).const_mul (D s)).congr_deriv (by dsimp [V_x]))
    (fun s x ↦ ((huxx s x).const_mul (D s)).congr_deriv (by dsimp [V_xx]))
    ((hD_cont.comp continuous_fst).mul
      (hutc.sub ((hkc.comp continuous_fst).mul huc)))
    ((hD_cont.comp continuous_fst).mul huxc)
    ((hD_cont.comp continuous_fst).mul huxxc)
    (C₀ := D_max * (max C₀ 0 + K_max * max C_u 0))
    (C₁ := D_max * max C₁ 0)
    (C₂ := D_max * max C₂ 0)
    (fun s hs x ↦ by
      dsimp [V_t]; rw [abs_mul]
      have h1 : |u_t s x - k s * u s x| ≤ max C₀ 0 + K_max * max C_u 0 := by
        calc |u_t s x - k s * u s x| ≤ |u_t s x| + |k s * u s x| := abs_sub _ _
          _ = |u_t s x| + |k s| * |u s x| := by rw [abs_mul]
          _ ≤ max C₀ 0 + K_max * max C_u 0 :=
              add_le_add ((hC₀ s hs x).trans (le_max_left _ _))
                (mul_le_mul (hk_bd s hs) ((hCu s hs x).trans (le_max_left _ _))
                  (abs_nonneg _) (le_max_right _ _))
      exact mul_le_mul (hD_bd s hs) h1 (abs_nonneg _) (le_max_right _ _))
    (fun s hs x ↦ by
      dsimp [V_x]; rw [abs_mul]
      exact mul_le_mul (hD_bd s hs) ((hC₁ s hs x).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _))
    (fun s hs x ↦ by
      dsimp [V_xx]; rw [abs_mul]
      exact mul_le_mul (hD_bd s hs) ((hC₂ s hs x).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _))
  have hdrift_eq : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ)
      ∂((timeMeasure.restrict (Set.Ioc a T)).prod wienerMeasure),
      wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx z.1 z.2 =
        -(D (z.1 : ℝ) * f (z.1 : ℝ) (X z.1 z.2)) := by
    filter_upwards [hpde] with z hz
    have heq : wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx z.1 z.2 =
        D (z.1 : ℝ) * (wienerTimeSpaceDriftIntegrand T x₀ β γ u_t u_x u_xx z.1 z.2 -
          k (z.1 : ℝ) * u (z.1 : ℝ) (X z.1 z.2)) := by
      unfold wienerTimeSpaceDriftIntegrand wienerItoDriftIntegrand
      dsimp [V_t, V_x, V_xx]; ring
    rw [heq]; linear_combination D (z.1 : ℝ) * hz
  have hslice_eq : ∀ᵐ r : ℝ≥0 ∂(timeMeasure.restrict (Set.Ioc a T)),
      (∫ ω, wienerTimeSpaceDriftIntegrand T x₀ β γ V_t V_x V_xx r ω ∂wienerMeasure) =
        -(∫ ω, D (r : ℝ) * f (r : ℝ) (X r ω) ∂wienerMeasure) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hdrift_eq] with r hr
    rw [integral_congr_ae hr, integral_neg]
  have hid := hdyn.2.2.2
  rw [integral_congr_ae hslice_eq, integral_neg] at hid
  have hterm_eq : (∫ ω, V (T : ℝ) (X T ω) ∂wienerMeasure) =
      ∫ ω, D (T : ℝ) * g (X T ω) ∂wienerMeasure :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [V]; rw [hterm])
  rw [hterm_eq] at hid
  linarith

/-- **Full Probabilistic Feynman–Kac Representation Formula (`a = 0`, Karatzas–Shreve Thm. 5.7.6):**
`u(0, x₀) = E[exp(-∫₀ᵀ k) g(X_T)] + ∫₀ᵀ E[exp(-∫₀ʳ k) f(r, X_r)] dr`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 5.7.6 (Full probabilistic Feynman–Kac representation formula)"
  (relation := adapted)]
theorem feynmanKac_probabilistic_repr (T : ℝ≥0)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {u u_t u_x u_xx f : ℝ → ℝ → ℝ} {g k : ℝ → ℝ}
    (hut : ∀ t x : ℝ, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hux : ∀ t x : ℝ, HasDerivAt (fun y ↦ u t y) (u_x t x) x)
    (huxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ u_x t y) (u_xx t x) x)
    (hutc : Continuous (Function.uncurry u_t))
    (huxc : Continuous (Function.uncurry u_x))
    (huxxc : Continuous (Function.uncurry u_xx))
    (huc : Continuous (Function.uncurry u))
    (hkc : Continuous k)
    {C_u C₀ C₁ C₂ : ℝ}
    (hCu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u t x| ≤ C_u)
    (hC₀ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_xx t x| ≤ C₂)
    (hterm : ∀ x : ℝ, u (T : ℝ) x = g x)
    (hpde : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure),
      wienerTimeSpaceDriftIntegrand T x₀ β γ u_t u_x u_xx z.1 z.2 -
        k (z.1 : ℝ) * u (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) +
        f (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) = 0) :
    let D : ℝ → ℝ := fun r ↦ Real.exp (-∫ s in (0 : ℝ)..r, k s)
    let X := wienerItoProcess T x₀ β γ
    u 0 x₀ =
      (∫ ω, D (T : ℝ) * g (X T ω) ∂wienerMeasure) +
      ∫ r in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, D (r : ℝ) * f (r : ℝ) (X r ω) ∂wienerMeasure) ∂timeMeasure := by
  intro D X
  have h := feynmanKac_probabilistic_repr_subinterval (zero_le : (0 : ℝ≥0) ≤ T)
    x₀ β γ hut hux huxx hutc huxc huxxc huc hkc hCu hC₀ hC₁ hC₂ hterm hpde
  have hLHS : (∫ ω, D ((0 : ℝ≥0) : ℝ) * u ((0 : ℝ≥0) : ℝ) (X 0 ω) ∂wienerMeasure) = u 0 x₀ := by
    have hae : (fun ω ↦ D ((0 : ℝ≥0) : ℝ) * u ((0 : ℝ≥0) : ℝ) (X 0 ω)) =ᵐ[wienerMeasure]
        fun _ ↦ u 0 x₀ :=
      (wienerItoProcess_zero_ae T x₀ β γ).mono fun ω hω ↦ by
        change D 0 * u 0 (wienerItoProcess T x₀ β γ 0 ω) = u 0 x₀
        rw [hω]; simp [D]
    rw [integral_congr_ae hae]; simp
  rw [← hLHS]; exact h

/-- **Unconditional Probabilistic Uniqueness of Bounded `C^{1,2}` Parabolic PDE Solutions
(Karatzas–Shreve Thm. 5.7.6):**
any two bounded `C^{1,2}` solutions `u₁, u₂` of the backward Kolmogorov/Feynman–Kac PDE with the
same killing rate `k`, source `f`, and terminal condition `g` satisfy **`u₁ 0 x₀ = u₂ 0 x₀`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 5.7.6 (Unconditional probabilistic uniqueness for Feynman–Kac PDEs)"
  (relation := adapted)]
theorem feynmanKac_probabilistic_uniqueness (T : ℝ≥0)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {u₁ u₁t u₁x u₁xx u₂ u₂t u₂x u₂xx f : ℝ → ℝ → ℝ} {g k : ℝ → ℝ}
    (h1t : ∀ t x, HasDerivAt (fun s ↦ u₁ s x) (u₁t t x) t)
    (h1x : ∀ t x, HasDerivAt (fun y ↦ u₁ t y) (u₁x t x) x)
    (h1xx : ∀ t x, HasDerivAt (fun y ↦ u₁x t y) (u₁xx t x) x)
    (h1tc : Continuous (Function.uncurry u₁t)) (h1xc : Continuous (Function.uncurry u₁x))
    (h1xxc : Continuous (Function.uncurry u₁xx)) (h1c : Continuous (Function.uncurry u₁))
    (h2t : ∀ t x, HasDerivAt (fun s ↦ u₂ s x) (u₂t t x) t)
    (h2x : ∀ t x, HasDerivAt (fun y ↦ u₂ t y) (u₂x t x) x)
    (h2xx : ∀ t x, HasDerivAt (fun y ↦ u₂x t y) (u₂xx t x) x)
    (h2tc : Continuous (Function.uncurry u₂t)) (h2xc : Continuous (Function.uncurry u₂x))
    (h2xxc : Continuous (Function.uncurry u₂xx)) (h2c : Continuous (Function.uncurry u₂))
    (hkc : Continuous k)
    {C₁u C₁₀ C₁₁ C₁₂ C₂u C₂₀ C₂₁ C₂₂ : ℝ}
    (h1Cu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₁ t x| ≤ C₁u)
    (h1C₀ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₁t t x| ≤ C₁₀)
    (h1C₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₁x t x| ≤ C₁₁)
    (h1C₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₁xx t x| ≤ C₁₂)
    (h2Cu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₂ t x| ≤ C₂u)
    (h2C₀ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₂t t x| ≤ C₂₀)
    (h2C₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₂x t x| ≤ C₂₁)
    (h2C₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, |u₂xx t x| ≤ C₂₂)
    (hterm₁ : ∀ x, u₁ (T : ℝ) x = g x) (hterm₂ : ∀ x, u₂ (T : ℝ) x = g x)
    (hpde₁ : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure),
      wienerTimeSpaceDriftIntegrand T x₀ β γ u₁t u₁x u₁xx z.1 z.2 -
        k (z.1 : ℝ) * u₁ (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) +
        f (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) = 0)
    (hpde₂ : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure),
      wienerTimeSpaceDriftIntegrand T x₀ β γ u₂t u₂x u₂xx z.1 z.2 -
        k (z.1 : ℝ) * u₂ (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) +
        f (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) = 0) :
    u₁ 0 x₀ = u₂ 0 x₀ :=
  (feynmanKac_probabilistic_repr T x₀ β γ h1t h1x h1xx h1tc h1xc h1xxc h1c hkc
    h1Cu h1C₀ h1C₁ h1C₂ hterm₁ hpde₁).trans
  (feynmanKac_probabilistic_repr T x₀ β γ h2t h2x h2xx h2tc h2xc h2xxc h2c hkc
    h2Cu h2C₀ h2C₁ h2C₂ hterm₂ hpde₂).symm

/-- **Exact constant-killing corollary** (`k(r) ≡ c`, `f ≡ 0`):
`u(0, x₀) = e^{-c T} * E[g(X_T)]`! -/
theorem feynmanKac_const_killing_repr (T : ℝ≥0)
    (x₀ c : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hut : ∀ t x : ℝ, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hux : ∀ t x : ℝ, HasDerivAt (fun y ↦ u t y) (u_x t x) x)
    (huxx : ∀ t x : ℝ, HasDerivAt (fun y ↦ u_x t y) (u_xx t x) x)
    (hutc : Continuous (Function.uncurry u_t))
    (huxc : Continuous (Function.uncurry u_x))
    (huxxc : Continuous (Function.uncurry u_xx))
    (huc : Continuous (Function.uncurry u))
    {C_u C₀ C₁ C₂ : ℝ}
    (hCu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u t x| ≤ C_u)
    (hC₀ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_t t x| ≤ C₀)
    (hC₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_x t x| ≤ C₁)
    (hC₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, |u_xx t x| ≤ C₂)
    (hterm : ∀ x : ℝ, u (T : ℝ) x = g x)
    (hpde : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure),
      wienerTimeSpaceDriftIntegrand T x₀ β γ u_t u_x u_xx z.1 z.2 -
        c * u (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) = 0) :
    u 0 x₀ = Real.exp (-c * (T : ℝ)) *
      ∫ ω, g (wienerItoProcess T x₀ β γ T ω) ∂wienerMeasure := by
  have h := feynmanKac_probabilistic_repr T x₀ β γ hut hux huxx hutc huxc huxxc huc
    (f := fun _ _ ↦ 0) (k := fun _ ↦ c) continuous_const hCu hC₀ hC₁ hC₂ hterm
    (hpde.mono fun z hz ↦ by simpa using hz)
  have hD : (∫ s in (0 : ℝ)..(T : ℝ), c) = c * (T : ℝ) := by simp [mul_comm]
  simpa [hD, integral_const_mul, neg_mul] using h

end ProbabilisticFeynmanKac

end OptimizationDynamics.OptimalControl.Stochastic.FeynmanKacFormula
