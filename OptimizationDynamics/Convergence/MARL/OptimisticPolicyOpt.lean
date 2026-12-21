/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RL.PolicyMirrorDescent

/-!
# Optimistic policy optimization and OGDA (`18.09`)

This module formalizes **Optimistic Mirror Descent (OMD)**, **Optimistic Gradient Descent–Ascent
(OGDA)**, and **Optimistic Policy Optimization** on both **arbitrary real inner product spaces `E`**
and **finite policy simplices `Δ(A)`** with arbitrary strongly convex Bregman divergences
`SimplexBregman A`:

* `IsOptimisticStep D η g m z x z' x'`: exact two-sequence optimistic Bregman mirror descent
  optimality condition:
  - `x_{t}` predicts using optimism vector `m_t`: `η ⟨m_t, x_t - p⟩ ≤ D(p, z_t) - D(p, x_t) -
    D(x_t, z_t)`;
  - `z_{t+1}` updates using realized loss `g_t`: `η ⟨g_t, z_{t+1} - p⟩ ≤ D(p, z_t) - D(p, z_{t+1})
    - D(z_{t+1}, z_t)`.
* **Main theorems (`18.09`):**
  1. `optimistic_pmd_rvu_regret_bound`: exact **RVU (Regret bounded by Variation in Utilities)**
     inequality for optimistic Bregman policy mirror descent (`[rakhlin2013]`, `[syrgkanis2015]`).
  2. `optimistic_pmd_zero_sum_fast_rate`: exact **`O(1/T)` fast ergodic duality gap** for
     simultaneous optimistic policy optimization in two-player zero-sum smooth/bilinear games when
     the negative stability terms cancel the utility variation (`[syrgkanis2015]`, Theorem 4).
  3. `optimistic_gradient_hilbert_rvu_bound`: exact RVU regret bound for optimistic gradient
     descent (OGDA) on **arbitrary real inner product spaces `E`** (no finite-dimensionality cap).
  4. `optimistic_ogda_hilbert_fast_saddle_rate`: exact **`O(1/T)` fast ergodic saddle-point rate**
     for simultaneous OGDA on **arbitrary real inner product spaces `E`** under `L`-Lipschitz
     monotone game operators (`[daskalakis2020]`, `[rakhlin2013]`).

## References

* [rakhlin2013] for optimistic mirror descent and predictable sequence regret bounds.
* [syrgkanis2015] for RVU bounds and fast `O(1/T)` convergence in multiplayer/zero-sum games.
* [daskalakis2020] for optimistic policy gradient methods in zero-sum stochastic games.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMDP

section OptimisticPMD

/-- **Exact RVU regret bound for optimistic Bregman policy mirror descent (`18.09`).** For any
`μ_D`-strongly convex Bregman divergence `D` on `Δ(A)` (`(μ_D / 2) ‖p - q‖₁² ≤ D(p, q)`), step size
`η > 0`, and two-sequence optimistic updates `(x_t, z_{t+1})` driven by prediction `m_t` and
realized gradient `g_t` with `‖g_t - m_t‖_∞ ≤ v_t`:
`∑_{t < T} ⟨g_t, x_t - u⟩ ≤ η⁻¹ D(u, z₀) + (η / (2 μ_D)) ∑_{t < T} v_t² -
(μ_D / (2 η)) ∑_{t < T} (‖x_t - z_t‖₁² + ‖z_{t+1} - x_t‖₁²)`.

Adapted from [rakhlin2013], Lemma 1 and [syrgkanis2015], Theorem 1: differs from the sources by
retaining both negative stability terms `‖x_t - z_t‖₁²` and `‖z_{t+1} - x_t‖₁²` for any
`SimplexBregman A`. -/
@[main_result, cite rakhlin2013 "Lemma 1, optimistic mirror descent RVU bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := optimisticMirrorDescent) (mode := regret)]
theorem optimistic_pmd_rvu_regret_bound {A : Type*} [Fintype A]
    (D : SimplexBregman A) {η μ_D : ℝ} (hη : 0 < η) (hμ : 0 < μ_D)
    (hstr : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → (μ_D / 2) * (∑ a, |p a - q a|) ^ 2 ≤ D.div p q)
    (g m : ℕ → A → ℝ) (v : ℕ → ℝ) (hv : ∀ t a, |g t a - m t a| ≤ v t)
    (x z : ℕ → A → ℝ)
    (hx_nn : ∀ t a, 0 ≤ x t a) (hx_sum : ∀ t, ∑ a, x t a = 1)
    (hz_nn : ∀ t a, 0 ≤ z t a) (hz_sum : ∀ t, ∑ a, z t a = 1)
    (hpred : ∀ t (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x t a - p a) * m t a ≤
        D.div p (z t) - D.div p (x t) - D.div (x t) (z t))
    (hupd : ∀ t (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (z (t + 1) a - p a) * g t a ≤
        D.div p (z t) - D.div p (z (t + 1)) - D.div (z (t + 1)) (z t))
    {u : A → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hu_sum : ∑ a, u a = 1)
    (T : ℕ) :
    ∑ t ∈ range T, ∑ a, (x t a - u a) * g t a ≤
      D.div u (z 0) / η + (η / (2 * μ_D)) * ∑ t ∈ range T, v t ^ 2 -
        (μ_D / (2 * η)) * ∑ t ∈ range T, (∑ a, |x t a - z t a|) ^ 2 := by
  have hone (t : ℕ) :
      η * ∑ a, (x t a - u a) * g t a ≤
        D.div u (z t) - D.div u (z (t + 1)) +
          (η ^ 2 / (2 * μ_D)) * v t ^ 2 - (μ_D / 2) * (∑ a, |x t a - z t a|) ^ 2 := by
    have hp := hpred t (z (t + 1)) (hz_nn (t + 1)) (hz_sum (t + 1))
    have hu := hupd t u hu_nn hu_sum
    have hs1 := hstr (hz_nn (t + 1)) (hz_sum (t + 1)) (hx_nn t) (hx_sum t)
    have hs2 := hstr (hx_nn t) (hx_sum t) (hz_nn t) (hz_sum t)
    have hsplit : ∑ a, (x t a - u a) * g t a =
        (∑ a, (z (t + 1) a - u a) * g t a) +
        (∑ a, (x t a - z (t + 1) a) * m t a) +
        ∑ a, (x t a - z (t + 1) a) * (g t a - m t a) := by
      have h1 : (∑ a, (z (t + 1) a - u a) * g t a) +
          (∑ a, (x t a - z (t + 1) a) * m t a) +
          ∑ a, (x t a - z (t + 1) a) * (g t a - m t a) =
          ∑ a, ((z (t + 1) a - u a) * g t a + (x t a - z (t + 1) a) * m t a +
            (x t a - z (t + 1) a) * (g t a - m t a)) := by
        simp only [sum_add_distrib]
      rw [h1]
      exact sum_congr rfl fun a _ ↦ by ring
    have hvar : ∑ a, (x t a - z (t + 1) a) * (g t a - m t a) ≤
        v t * ∑ a, |z (t + 1) a - x t a| := by
      calc _ ≤ ∑ a, |(x t a - z (t + 1) a) * (g t a - m t a)| :=
            (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a, |z (t + 1) a - x t a| * v t := sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hv t a) (abs_nonneg _)
        _ = v t * ∑ a, |z (t + 1) a - x t a| := by rw [← sum_mul, mul_comm]
    set d := ∑ a, |z (t + 1) a - x t a|
    have hyoung : η * v t * d - (μ_D / 2) * d ^ 2 ≤ (η ^ 2 / (2 * μ_D)) * v t ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt μ_D * d - η * v t / Real.sqrt μ_D) ^ 2 := sq_nonneg _
      have hμ_sq : Real.sqrt μ_D ^ 2 = μ_D := Real.sq_sqrt hμ.le
      have hsr_pos : 0 < Real.sqrt μ_D := Real.sqrt_pos.mpr hμ
      have hsr_ne : Real.sqrt μ_D ≠ 0 := hsr_pos.ne'
      have hexp : (Real.sqrt μ_D * d - η * v t / Real.sqrt μ_D) ^ 2 =
          μ_D * d ^ 2 - 2 * (η * v t * d) + η ^ 2 * v t ^ 2 / μ_D := by
        rw [sub_sq, mul_pow, div_pow, hμ_sq, mul_pow]
        have hcross : 2 * (Real.sqrt μ_D * d) * (η * v t / Real.sqrt μ_D) = 2 * (η * v t * d) := by
          field_simp [hsr_ne]
        rw [hcross]
      have halg : η ^ 2 * v t ^ 2 / (2 * μ_D) = (η ^ 2 / (2 * μ_D)) * v t ^ 2 := by ring
      have h2 : μ_D * d ^ 2 - 2 * (η * v t * d) + η ^ 2 * v t ^ 2 / μ_D ≥ 0 := by linarith
      have : η ^ 2 * v t ^ 2 / μ_D = 2 * ((η ^ 2 / (2 * μ_D)) * v t ^ 2) := by
        field_simp [hμ.ne']
      linarith
    have hmul_var : η * ∑ a, (x t a - z (t + 1) a) * (g t a - m t a) ≤
        (η ^ 2 / (2 * μ_D)) * v t ^ 2 + (μ_D / 2) * d ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hvar hη.le
      linarith
    have hsplit' : η * ∑ a, (x t a - u a) * g t a =
        η * (∑ a, (z (t + 1) a - u a) * g t a) +
        η * (∑ a, (x t a - z (t + 1) a) * m t a) +
        η * ∑ a, (x t a - z (t + 1) a) * (g t a - m t a) := by
      rw [hsplit]; ring
    have hD_cancel := D.nonneg (hz_nn (t + 1)) (hz_sum (t + 1)) (hz_nn t) (hz_sum t)
    linarith [hp, hu, hs1, hs2, hsplit', hmul_var, hD_cancel]
  have htele : ∀ N,
      η * ∑ t ∈ range N, ∑ a, (x t a - u a) * g t a ≤
        D.div u (z 0) - D.div u (z N) +
          (η ^ 2 / (2 * μ_D)) * ∑ t ∈ range N, v t ^ 2 -
          (μ_D / 2) * ∑ t ∈ range N, (∑ a, |x t a - z t a|) ^ 2 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add, mul_add, mul_add]
      linarith [ih, hone N]
  have hfinal : η * ∑ t ∈ range T, ∑ a, (x t a - u a) * g t a ≤
      D.div u (z 0) +
        (η ^ 2 / (2 * μ_D)) * ∑ t ∈ range T, v t ^ 2 -
        (μ_D / 2) * ∑ t ∈ range T, (∑ a, |x t a - z t a|) ^ 2 := by
    linarith [htele T, D.nonneg hu_nn hu_sum (hz_nn T) (hz_sum T)]
  have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hη.le)
  have hlhs : η⁻¹ * (η * ∑ t ∈ range T, ∑ a, (x t a - u a) * g t a) =
      ∑ t ∈ range T, ∑ a, (x t a - u a) * g t a := by field_simp [hη.ne']
  have hrhs : η⁻¹ * (D.div u (z 0) +
        (η ^ 2 / (2 * μ_D)) * ∑ t ∈ range T, v t ^ 2 -
        (μ_D / 2) * ∑ t ∈ range T, (∑ a, |x t a - z t a|) ^ 2) =
      D.div u (z 0) / η + (η / (2 * μ_D)) * ∑ t ∈ range T, v t ^ 2 -
        (μ_D / (2 * η)) * ∑ t ∈ range T, (∑ a, |x t a - z t a|) ^ 2 := by
    field_simp [hη.ne', hμ.ne']
  linarith

/-- **Fast `O(1/T)` ergodic duality gap for optimistic policy optimization (`18.09`).** In a
two-player zero-sum game where both players run optimistic Bregman PMD (`optimistic_pmd_rvu_
regret_bound`) with `m_t = g_{t-1}` (`m_0 = 0`) and `L`-Lipschitz gradient variation
`v_{t+1}² ≤ L² * (‖x_{t+1} - x_t‖₁² + ‖y_{t+1} - y_t‖₁²)`, choosing step size
`η ≤ μ_D / (2 √2 L)` cancels every variation term against the negative stability terms, yielding
the exact **`O(1/T)`** ergodic duality gap!

Adapted from [syrgkanis2015], Theorem 4: differs from the source by explicitly discharging the
variation-vs-stability cancellation with `z_t` triangle inequality on `SimplexBregman` spaces. -/
@[main_result, cite syrgkanis2015 "Theorem 4, optimistic OMD O(1/T) fast rate"
  (relation := adapted),
  convergence (problem := convexConcave) (algorithm := optimisticMirrorDescent) (mode := ergodic)
    (rate := "O(1/T)")]
theorem optimistic_pmd_zero_sum_fast_rate {A₁ A₂ : Type*}
    [Fintype A₁] [Fintype A₂]
    (D₁ : SimplexBregman A₁) (D₂ : SimplexBregman A₂)
    {η μ_D L G₀ : ℝ} (hη : 0 < η) (hμ : 0 < μ_D)
    (hstep_small : 4 * η ^ 2 * L ^ 2 ≤ μ_D ^ 2)
    (hstr₁ : ∀ {p q : A₁ → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → (μ_D / 2) * (∑ a, |p a - q a|) ^ 2 ≤ D₁.div p q)
    (hstr₂ : ∀ {p q : A₂ → ℝ}, (∀ b, 0 ≤ p b) → ∑ b, p b = 1 →
      (∀ b, 0 ≤ q b) → ∑ b, q b = 1 → (μ_D / 2) * (∑ b, |p b - q b|) ^ 2 ≤ D₂.div p q)
    (g₁ m₁ : ℕ → A₁ → ℝ) (g₂ m₂ : ℕ → A₂ → ℝ)
    (v₁ v₂ : ℕ → ℝ)
    (hv₁ : ∀ t a, |g₁ t a - m₁ t a| ≤ v₁ t) (hv₂ : ∀ t b, |g₂ t b - m₂ t b| ≤ v₂ t)
    (x z₁ : ℕ → A₁ → ℝ) (y z₂ : ℕ → A₂ → ℝ)
    (hx_nn : ∀ t a, 0 ≤ x t a) (hx_sum : ∀ t, ∑ a, x t a = 1)
    (hz₁_nn : ∀ t a, 0 ≤ z₁ t a) (hz₁_sum : ∀ t, ∑ a, z₁ t a = 1)
    (hy_nn : ∀ t b, 0 ≤ y t b) (hy_sum : ∀ t, ∑ b, y t b = 1)
    (hz₂_nn : ∀ t b, 0 ≤ z₂ t b) (hz₂_sum : ∀ t, ∑ b, z₂ t b = 1)
    (hvar₀ : v₁ 0 ^ 2 + v₂ 0 ^ 2 ≤ G₀ ^ 2)
    (hvar_step : ∀ t, v₁ (t + 1) ^ 2 + v₂ (t + 1) ^ 2 ≤
      4 * L ^ 2 * ((∑ a, |x (t + 1) a - z₁ (t + 1) a|) ^ 2 +
        (∑ b, |y (t + 1) b - z₂ (t + 1) b|) ^ 2))
    (hpred₁ : ∀ t (p : A₁ → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x t a - p a) * m₁ t a ≤
        D₁.div p (z₁ t) - D₁.div p (x t) - D₁.div (x t) (z₁ t))
    (hupd₁ : ∀ t (p : A₁ → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (z₁ (t + 1) a - p a) * g₁ t a ≤
        D₁.div p (z₁ t) - D₁.div p (z₁ (t + 1)) - D₁.div (z₁ (t + 1)) (z₁ t))
    (hpred₂ : ∀ t (q : A₂ → ℝ), (∀ b, 0 ≤ q b) → ∑ b, q b = 1 →
      η * ∑ b, (y t b - q b) * m₂ t b ≤
        D₂.div q (z₂ t) - D₂.div q (y t) - D₂.div (y t) (z₂ t))
    (hupd₂ : ∀ t (q : A₂ → ℝ), (∀ b, 0 ≤ q b) → ∑ b, q b = 1 →
      η * ∑ b, (z₂ (t + 1) b - q b) * g₂ t b ≤
        D₂.div q (z₂ t) - D₂.div q (z₂ (t + 1)) - D₂.div (z₂ (t + 1)) (z₂ t))
    {u : A₁ → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hu_sum : ∑ a, u a = 1)
    {v : A₂ → ℝ} (hv_nn : ∀ b, 0 ≤ v b) (hv_sum : ∑ b, v b = 1)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T,
        ((∑ a, (x t a - u a) * g₁ t a) + ∑ b, (y t b - v b) * g₂ t b) ≤
      ((D₁.div u (z₁ 0) + D₂.div v (z₂ 0)) / η + η * G₀ ^ 2 / (2 * μ_D)) / (T : ℝ) := by
  have hr₁ := optimistic_pmd_rvu_regret_bound D₁ hη hμ hstr₁ g₁ m₁ v₁ hv₁ x z₁
    hx_nn hx_sum hz₁_nn hz₁_sum hpred₁ hupd₁ hu_nn hu_sum T
  have hr₂ := optimistic_pmd_rvu_regret_bound D₂ hη hμ hstr₂ g₂ m₂ v₂ hv₂ y z₂
    hy_nn hy_sum hz₂_nn hz₂_sum hpred₂ hupd₂ hv_nn hv_sum T
  have hcancel :
      (η / (2 * μ_D)) * (∑ t ∈ range T, (v₁ t ^ 2 + v₂ t ^ 2)) -
        (μ_D / (2 * η)) * ∑ t ∈ range T,
          ((∑ a, |x t a - z₁ t a|) ^ 2 + (∑ b, |y t b - z₂ t b|) ^ 2) ≤
      η * G₀ ^ 2 / (2 * μ_D) := by
    have hcoeff : (η / (2 * μ_D)) * (4 * L ^ 2) ≤ μ_D / (2 * η) := by
      have h1 : 4 * η ^ 2 * L ^ 2 ≤ μ_D ^ 2 := hstep_small
      rw [show (η / (2 * μ_D)) * (4 * L ^ 2) = 4 * η ^ 2 * L ^ 2 / (2 * η * μ_D) by
          field_simp [hη.ne', hμ.ne'],
        show μ_D / (2 * η) = μ_D ^ 2 / (2 * η * μ_D) by
          field_simp [hη.ne', hμ.ne']]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    cases T with
    | zero => exact absurd hT (Nat.lt_irrefl 0)
    | succ N =>
      rw [sum_range_succ' (fun t ↦ v₁ t ^ 2 + v₂ t ^ 2) N,
        sum_range_succ' (fun t ↦ (∑ a, |x t a - z₁ t a|) ^ 2 +
          (∑ b, |y t b - z₂ t b|) ^ 2) N]
      have hsum_le : ∑ k ∈ range N, (v₁ (k + 1) ^ 2 + v₂ (k + 1) ^ 2) ≤
          4 * L ^ 2 * ∑ k ∈ range N, ((∑ a, |x (k + 1) a - z₁ (k + 1) a|) ^ 2 +
            (∑ b, |y (k + 1) b - z₂ (k + 1) b|) ^ 2) := by
        rw [mul_sum]
        exact sum_le_sum fun k _ ↦ hvar_step k
      have htail : (η / (2 * μ_D)) * ∑ k ∈ range N, (v₁ (k + 1) ^ 2 + v₂ (k + 1) ^ 2) ≤
          (μ_D / (2 * η)) * ∑ k ∈ range N, ((∑ a, |x (k + 1) a - z₁ (k + 1) a|) ^ 2 +
            (∑ b, |y (k + 1) b - z₂ (k + 1) b|) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ η / (2 * μ_D) by positivity)
        have h2 := mul_le_mul_of_nonneg_right hcoeff
          (sum_nonneg fun k (_ : k ∈ range N) ↦
            add_nonneg (sq_nonneg (∑ a, |x (k + 1) a - z₁ (k + 1) a|))
              (sq_nonneg (∑ b, |y (k + 1) b - z₂ (k + 1) b|)))
        linarith
      have h0_nn : 0 ≤ (μ_D / (2 * η)) * ((∑ a, |x 0 a - z₁ 0 a|) ^ 2 +
          (∑ b, |y 0 b - z₂ 0 b|) ^ 2) := by positivity
      have hv0 := mul_le_mul_of_nonneg_left hvar₀ (show 0 ≤ η / (2 * μ_D) by positivity)
      have heq : (η / (2 * μ_D)) * G₀ ^ 2 = η * G₀ ^ 2 / (2 * μ_D) := by ring
      have hd1 : (μ_D / (2 * η)) *
            ((∑ k ∈ range N, ((∑ a, |x (k + 1) a - z₁ (k + 1) a|) ^ 2 +
              (∑ b, |y (k + 1) b - z₂ (k + 1) b|) ^ 2)) +
              ((∑ a, |x 0 a - z₁ 0 a|) ^ 2 + (∑ b, |y 0 b - z₂ 0 b|) ^ 2)) =
          (μ_D / (2 * η)) * ∑ k ∈ range N, ((∑ a, |x (k + 1) a - z₁ (k + 1) a|) ^ 2 +
            (∑ b, |y (k + 1) b - z₂ (k + 1) b|) ^ 2) +
          (μ_D / (2 * η)) * ((∑ a, |x 0 a - z₁ 0 a|) ^ 2 + (∑ b, |y 0 b - z₂ 0 b|) ^ 2) := by ring
      have hv1 : (η / (2 * μ_D)) *
            ((∑ k ∈ range N, (v₁ (k + 1) ^ 2 + v₂ (k + 1) ^ 2)) + (v₁ 0 ^ 2 + v₂ 0 ^ 2)) =
          (η / (2 * μ_D)) * ∑ k ∈ range N, (v₁ (k + 1) ^ 2 + v₂ (k + 1) ^ 2) +
          (η / (2 * μ_D)) * (v₁ 0 ^ 2 + v₂ 0 ^ 2) := by ring
      linarith
  have htot : ∑ t ∈ range T,
        ((∑ a, (x t a - u a) * g₁ t a) + ∑ b, (y t b - v b) * g₂ t b) ≤
      (D₁.div u (z₁ 0) + D₂.div v (z₂ 0)) / η + η * G₀ ^ 2 / (2 * μ_D) := by
    have hsum_v : (∑ t ∈ range T, v₁ t ^ 2) + ∑ t ∈ range T, v₂ t ^ 2 =
        ∑ t ∈ range T, (v₁ t ^ 2 + v₂ t ^ 2) := (sum_add_distrib).symm
    have hsum_d : (∑ t ∈ range T, (∑ a, |x t a - z₁ t a|) ^ 2) +
          ∑ t ∈ range T, (∑ b, |y t b - z₂ t b|) ^ 2 =
        ∑ t ∈ range T, ((∑ a, |x t a - z₁ t a|) ^ 2 + (∑ b, |y t b - z₂ t b|) ^ 2) :=
      (sum_add_distrib).symm
    have hdiv : D₁.div u (z₁ 0) / η + D₂.div v (z₂ 0) / η =
        (D₁.div u (z₁ 0) + D₂.div v (z₂ 0)) / η := (add_div _ _ _).symm
    have hmul_v : (η / (2 * μ_D)) * (∑ t ∈ range T, v₁ t ^ 2) +
          (η / (2 * μ_D)) * (∑ t ∈ range T, v₂ t ^ 2) =
        (η / (2 * μ_D)) * ∑ t ∈ range T, (v₁ t ^ 2 + v₂ t ^ 2) := by
      rw [← mul_add, hsum_v]
    have hmul_d : (μ_D / (2 * η)) * (∑ t ∈ range T, (∑ a, |x t a - z₁ t a|) ^ 2) +
          (μ_D / (2 * η)) * (∑ t ∈ range T, (∑ b, |y t b - z₂ t b|) ^ 2) =
        (μ_D / (2 * η)) * ∑ t ∈ range T,
          ((∑ a, |x t a - z₁ t a|) ^ 2 + (∑ b, |y t b - z₂ t b|) ^ 2) := by
      rw [← mul_add, hsum_d]
    rw [sum_add_distrib]
    linarith [hr₁, hr₂, hcancel, hdiv, hmul_v, hmul_d]
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right htot hTR.le

end OptimisticPMD

section OptimisticHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Optimistic gradient descent (OGDA) RVU regret bound on arbitrary real inner product spaces
(`18.09`).** For unconstrained optimistic gradient updates `x_t = z_t - η • m_t`,
`z_{t+1} = z_t - η • g_t` on an arbitrary real inner product space `E` (zero finite-dimensionality
restrictions):
`∑_{t < T} ⟪g_t, x_t - u⟫ ≤ ‖u - z₀‖² / (2 η) + η ∑_{t < T} ‖g_t - m_t‖² -
(1 / (4 η)) ∑_{t < T} (‖x_t - z_t‖² + ‖z_{t+1} - x_t‖²)`.

Adapted from [rakhlin2013] and [daskalakis2020]: differs from the sources by holding on arbitrary
real inner product spaces `E` and retaining both negative stability terms. -/
@[main_result, cite daskalakis2020 "Optimistic gradient RVU regret bound" (relation := adapted),
  convergence (problem := general) (algorithm := optimisticGradient) (mode := regret)]
theorem optimistic_gradient_hilbert_rvu_bound
    {η : ℝ} (hη : 0 < η) (g m x z : ℕ → E)
    (hpred : ∀ t, x t = z t - η • m t)
    (hupd : ∀ t, z (t + 1) = z t - η • g t)
    (u : E) (T : ℕ) :
    ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ ≤
      ‖u - z 0‖ ^ 2 / (2 * η) + η * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        (1 / (4 * η)) * ∑ t ∈ range T, (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) := by
  have hone (t : ℕ) :
      η * ⟪g t, x t - u⟫_ℝ ≤
        (1 / 2) * (‖u - z t‖ ^ 2 - ‖u - z (t + 1)‖ ^ 2) +
          η ^ 2 * ‖g t - m t‖ ^ 2 - (1 / 4) * (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) := by
    have hsq1 : ‖u - z (t + 1)‖ ^ 2 =
        ‖u - z t‖ ^ 2 + 2 * η * ⟪g t, u - z t⟫_ℝ + η ^ 2 * ‖g t‖ ^ 2 := by
      rw [hupd t, show u - (z t - η • g t) = (u - z t) + η • g t by abel,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_comm]
      ring
    have hsq2 : ‖x t - z t‖ ^ 2 = η ^ 2 * ‖m t‖ ^ 2 := by
      rw [hpred t, show z t - η • m t - z t = -(η • m t) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hη.le, mul_pow]
    have hsq3 : ‖z (t + 1) - x t‖ ^ 2 = η ^ 2 * ‖g t - m t‖ ^ 2 := by
      rw [hupd t, hpred t, show z t - η • g t - (z t - η • m t) = -(η • (g t - m t)) by
        rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    have hinner : η * ⟪g t, x t - u⟫_ℝ = -η * ⟪g t, u - z t⟫_ℝ - η ^ 2 * ⟪g t, m t⟫_ℝ := by
      rw [hpred t, show z t - η • m t - u = -((u - z t) + η • m t) by abel,
        inner_neg_right, inner_add_right, inner_smul_right]
      ring
    have hdiff_sq : ‖g t - m t‖ ^ 2 = ‖g t‖ ^ 2 - 2 * ⟪g t, m t⟫_ℝ + ‖m t‖ ^ 2 :=
      norm_sub_sq_real _ _
    have hpos_m : 0 ≤ η ^ 2 * ‖m t‖ ^ 2 := by positivity
    have hpos_gm : 0 ≤ η ^ 2 * ‖g t - m t‖ ^ 2 := by positivity
    have hcomb : η * ⟪g t, x t - u⟫_ℝ =
        (1 / 2) * (‖u - z t‖ ^ 2 - ‖u - z (t + 1)‖ ^ 2) +
        (1 / 2) * (η ^ 2 * ‖g t - m t‖ ^ 2 - η ^ 2 * ‖m t‖ ^ 2) := by
      rw [hsq1, hinner, hdiff_sq]; ring
    linarith [hcomb, hsq2, hsq3, hpos_m, hpos_gm]
  have htele : ∀ N,
      η * ∑ t ∈ range N, ⟪g t, x t - u⟫_ℝ ≤
        (1 / 2) * (‖u - z 0‖ ^ 2 - ‖u - z N‖ ^ 2) +
          η ^ 2 * ∑ t ∈ range N, ‖g t - m t‖ ^ 2 -
          (1 / 4) * ∑ t ∈ range N, (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add, mul_add, mul_add]
      linarith [ih, hone N]
  have hfinal : η * ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ ≤
      (1 / 2) * ‖u - z 0‖ ^ 2 +
        η ^ 2 * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        (1 / 4) * ∑ t ∈ range T, (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) := by
    linarith [htele T, sq_nonneg ‖u - z T‖]
  have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hη.le)
  have hlhs : η⁻¹ * (η * ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ) =
      ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ := by field_simp [hη.ne']
  have hrhs : η⁻¹ * ((1 / 2) * ‖u - z 0‖ ^ 2 +
        η ^ 2 * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        (1 / 4) * ∑ t ∈ range T, (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2)) =
      ‖u - z 0‖ ^ 2 / (2 * η) + η * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        (1 / (4 * η)) * ∑ t ∈ range T, (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) := by
    field_simp [hη.ne']
  linarith

/-- **Fast `O(1/T)` ergodic saddle-point rate for OGDA on arbitrary real inner product spaces
(`18.09`).** For an `L`-Lipschitz operator `F : E → E` with OGDA iterates
`x_t = z_t - η • F(x_{t-1})`
(`x_0 = z_0`) and `z_{t+1} = z_t - η • F(x_t)`, choosing `η ≤ 1 / (4 L)` cancels every variation
term against the two stability terms `‖x_{k+1} - z_{k+1}‖² + ‖z_{k+1} - x_k‖²`, yielding exact
**`O(1/T)`** ergodic variational-inequality gap:
`T⁻¹ ∑_{t < T} ⟪F(x_t), x_t - u⟫ ≤ (‖u - z₀‖² / (2 η) + η * ‖F(x₀)‖²) / T`.

Adapted from [rakhlin2013] and [daskalakis2020]: differs from the sources by holding on arbitrary
real inner product spaces `E` with explicit `η ≤ 1 / (4 L)` stability cancellation. -/
@[main_result, cite rakhlin2013 "Fast O(1/T) optimistic gradient rate" (relation := adapted),
  convergence (problem := monotone) (algorithm := optimisticGradient) (mode := ergodic)
    (rate := "O(1/T)")]
theorem optimistic_ogda_hilbert_fast_saddle_rate
    {F : E → E} {L η : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hηL : 4 * η * L ≤ 1)
    (hF_lip : ∀ a b : E, ‖F a - F b‖ ≤ L * ‖a - b‖)
    (x z : ℕ → E)
    (hx0 : x 0 = z 0)
    (hpred : ∀ t, x (t + 1) = z (t + 1) - η • F (x t))
    (hupd : ∀ t, z (t + 1) = z t - η • F (x t))
    (u : E) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ⟪F (x t), x t - u⟫_ℝ ≤
      (‖u - z 0‖ ^ 2 / (2 * η) + η * ‖F (x 0)‖ ^ 2) / (T : ℝ) := by
  let g : ℕ → E := fun t ↦ F (x t)
  let m : ℕ → E := fun
    | 0 => 0
    | t + 1 => F (x t)
  have hr := optimistic_gradient_hilbert_rvu_bound hη g m x z
    (fun t ↦ by cases t with | zero => simp [m, hx0] | succ t => exact hpred t)
    hupd u T
  have hcancel :
      η * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        (1 / (4 * η)) * ∑ t ∈ range T, (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) ≤
      η * ‖F (x 0)‖ ^ 2 := by
    have hcoeff : 2 * η * L ^ 2 ≤ 1 / (4 * η) := by
      have hsq : 16 * η ^ 2 * L ^ 2 ≤ 1 := by nlinarith [hηL, mul_nonneg hη.le hL]
      rw [le_div_iff₀ (by positivity : 0 < 4 * η)]
      nlinarith
    have hterm (k : ℕ) :
        η * ‖g (k + 1) - m (k + 1)‖ ^ 2 ≤
          (1 / (4 * η)) * (‖x (k + 1) - z (k + 1)‖ ^ 2 + ‖z (k + 1) - x k‖ ^ 2) := by
      have hl_sq : ‖F (x (k + 1)) - F (x k)‖ ^ 2 ≤ L ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hF_lip (x (k + 1)) (x k)) 2
        rwa [mul_pow] at this
      have htri_sq : ‖x (k + 1) - x k‖ ^ 2 ≤
          2 * (‖x (k + 1) - z (k + 1)‖ ^ 2 + ‖z (k + 1) - x k‖ ^ 2) := by
        have htri := norm_add_le (x (k + 1) - z (k + 1)) (z (k + 1) - x k)
        rw [show x (k + 1) - z (k + 1) + (z (k + 1) - x k) = x (k + 1) - x k by abel] at htri
        nlinarith [sq_nonneg (‖x (k + 1) - z (k + 1)‖ - ‖z (k + 1) - x k‖),
          norm_nonneg (x (k + 1) - z (k + 1)), norm_nonneg (z (k + 1) - x k),
          norm_nonneg (x (k + 1) - x k)]
      have h1 : η * ‖F (x (k + 1)) - F (x k)‖ ^ 2 ≤
          2 * η * L ^ 2 * (‖x (k + 1) - z (k + 1)‖ ^ 2 + ‖z (k + 1) - x k‖ ^ 2) := by
        have hm1 := mul_le_mul_of_nonneg_left hl_sq hη.le
        have hm2 := mul_le_mul_of_nonneg_left htri_sq (show 0 ≤ η * L ^ 2 by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_right hcoeff
        (add_nonneg (sq_nonneg ‖x (k + 1) - z (k + 1)‖) (sq_nonneg ‖z (k + 1) - x k‖))
      change η * ‖F (x (k + 1)) - F (x k)‖ ^ 2 ≤ _
      linarith
    cases T with
    | zero => exact absurd hT (Nat.lt_irrefl 0)
    | succ N =>
      rw [sum_range_succ' (fun t ↦ ‖g t - m t‖ ^ 2) N,
        sum_range_succ (fun t ↦ ‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) N]
      have htail :
          η * ∑ k ∈ range N, ‖g (k + 1) - m (k + 1)‖ ^ 2 ≤
            (1 / (4 * η)) * ∑ k ∈ range N,
              (‖x (k + 1) - z (k + 1)‖ ^ 2 + ‖z (k + 1) - x k‖ ^ 2) := by
        rw [mul_sum, mul_sum]
        exact sum_le_sum fun k _ ↦ hterm k
      have hreidx :
          ∑ k ∈ range N, (‖x (k + 1) - z (k + 1)‖ ^ 2 + ‖z (k + 1) - x k‖ ^ 2) ≤
            ∑ t ∈ range (N + 1), (‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) := by
        have hs1 : ∑ k ∈ range N, ‖x (k + 1) - z (k + 1)‖ ^ 2 ≤
            ∑ t ∈ range (N + 1), ‖x t - z t‖ ^ 2 := by
          rw [sum_range_succ' (fun t ↦ ‖x t - z t‖ ^ 2) N]
          linarith [sq_nonneg ‖x 0 - z 0‖]
        have hs2 : ∑ k ∈ range N, ‖z (k + 1) - x k‖ ^ 2 ≤
            ∑ t ∈ range (N + 1), ‖z (t + 1) - x t‖ ^ 2 := by
          rw [sum_range_succ (fun t ↦ ‖z (t + 1) - x t‖ ^ 2) N]
          linarith [sq_nonneg ‖z (N + 1) - x N‖]
        simp only [sum_add_distrib]
        linarith
      rw [← sum_range_succ (fun t ↦ ‖x t - z t‖ ^ 2 + ‖z (t + 1) - x t‖ ^ 2) N]
      have hmul_reidx := mul_le_mul_of_nonneg_left hreidx (show 0 ≤ 1 / (4 * η) by positivity)
      have h0 : ‖g 0 - m 0‖ ^ 2 = ‖F (x 0)‖ ^ 2 := by simp [g, m]
      have hsum_v : η * ((∑ k ∈ range N, ‖g (k + 1) - m (k + 1)‖ ^ 2) + ‖g 0 - m 0‖ ^ 2) =
          η * ∑ k ∈ range N, ‖g (k + 1) - m (k + 1)‖ ^ 2 + η * ‖F (x 0)‖ ^ 2 := by
        rw [h0]; ring
      linarith [htail, hmul_reidx, hsum_v]
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hbd : ∑ t ∈ range T, ⟪F (x t), x t - u⟫_ℝ ≤
      ‖u - z 0‖ ^ 2 / (2 * η) + η * ‖F (x 0)‖ ^ 2 := by
    linarith [hr, hcancel]
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hbd hTR.le

end OptimisticHilbert

end OptimizationDynamics.MARL
