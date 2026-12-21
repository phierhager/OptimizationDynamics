/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RL.PolicyMirrorDescent

/-!
# Extragradient and Mirror-Prox policy optimization (`18.10`)

This module formalizes **Korpelevich extragradient** and **Nemirovski Mirror-Prox** policy
optimization for multi-agent and zero-sum games on both **arbitrary real inner product spaces `E`**
and **finite policy simplices `Δ(A)`** with arbitrary strongly convex Bregman divergences
`SimplexBregman A`:

* **Main theorems (`18.10`):**
  1. `mirror_prox_policy_one_step_descent`: exact Nemirovski (2004) Mirror-Prox one-step
     variational-inequality descent bound for any `μ_D`-strongly convex `SimplexBregman A` and
     `L`-Lipschitz policy operator `g`.
  2. `mirror_prox_policy_saddle_rate`: exact **`O(1/T)` ergodic saddle-point / Nash gap rate**
     for Mirror-Prox policy optimization when `η * L ≤ μ_D` (`[nemirovski2004]`).
  3. `extragradient_hilbert_saddle_rate`: exact **`O(1/T)` ergodic variational-inequality gap**
     for Korpelevich extragradient on **arbitrary real inner product spaces `E`** under any
     `L`-Lipschitz monotone operator `F : E → E` with `η * L ≤ 1` (`[korpelevich1976]`).
  4. `extragradient_hilbert_last_iterate_contract`: **exact geometric last-iterate convergence**
     `‖x_T - x*‖² ≤ (1 - ρ)^T * ‖x₀ - x*‖²` for extragradient on **arbitrary real inner product
     spaces `E`** under any `κ`-strongly monotone `L`-Lipschitz operator `F` (covering
     entropy-regularized zero-sum Markov games; `[korpelevich1976]`, `[cen2021]`).

## References

* [korpelevich1976] for the extragradient method on variational inequalities and saddle problems.
* [nemirovski2004] for Mirror-Prox and its `O(1/T)` ergodic convergence rate.
* [cen2021] for fast extragradient convergence in regularized zero-sum Markov games.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMDP

section MirrorProxPolicy

/-- **One-step Mirror-Prox Bregman descent inequality (`18.10`).** For any `μ_D`-strongly convex
Bregman divergence `D` on `Δ(A)` (`(μ_D / 2) ‖p - q‖₁² ≤ D(p, q)`), step size `η > 0`, and
Mirror-Prox step pair:
- predictor: `η ⟨g_cur, x_mid - p⟩ ≤ D(p, x) - D(p, x_mid) - D(x_mid, x)`
- corrector: `η ⟨g_mid, x_nxt - p⟩ ≤ D(p, x) - D(p, x_nxt) - D(x_nxt, x)`
with `‖g_mid - g_cur‖_∞ ≤ L * ‖x_mid - x‖₁` and `η * L ≤ μ_D`:
`η ⟨g_mid, x_mid - u⟩ ≤ D(u, x) - D(u, x_nxt)`.

Adapted from [nemirovski2004], Lemma 3.1: differs from the source by stating the exact one-step
inequality for arbitrary `SimplexBregman A` divergences. -/
@[main_result, cite nemirovski2004 "Lemma 3.1, Mirror-Prox one-step descent"
  (relation := adapted),
  convergence (problem := convexConcave) (algorithm := mirrorProx) (mode := ergodic)]
theorem mirror_prox_policy_one_step_descent {A : Type*} [Fintype A]
    (D : SimplexBregman A) {η μ_D L : ℝ} (hη : 0 < η) (hμ : 0 < μ_D) (hηL : η * L ≤ μ_D)
    (hstr : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → (μ_D / 2) * (∑ a, |p a - q a|) ^ 2 ≤ D.div p q)
    {x x_mid x_nxt u g_cur g_mid : A → ℝ}
    (hx_nn : ∀ a, 0 ≤ x a) (hx_sum : ∑ a, x a = 1)
    (hm_nn : ∀ a, 0 ≤ x_mid a) (hm_sum : ∑ a, x_mid a = 1)
    (hn_nn : ∀ a, 0 ≤ x_nxt a) (hn_sum : ∑ a, x_nxt a = 1)
    (hu_nn : ∀ a, 0 ≤ u a) (hu_sum : ∑ a, u a = 1)
    (hlip : ∀ a, |g_mid a - g_cur a| ≤ L * ∑ b, |x_mid b - x b|)
    (hpred : ∀ (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x_mid a - p a) * g_cur a ≤
        D.div p x - D.div p x_mid - D.div x_mid x)
    (hcorr : ∀ (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x_nxt a - p a) * g_mid a ≤
        D.div p x - D.div p x_nxt - D.div x_nxt x) :
    η * ∑ a, (x_mid a - u a) * g_mid a ≤ D.div u x - D.div u x_nxt := by
  have hp := hpred x_nxt hn_nn hn_sum
  have hc := hcorr u hu_nn hu_sum
  have hs1 := hstr hn_nn hn_sum hm_nn hm_sum
  have hs2 := hstr hm_nn hm_sum hx_nn hx_sum
  have hsplit : ∑ a, (x_mid a - u a) * g_mid a =
      (∑ a, (x_nxt a - u a) * g_mid a) +
      (∑ a, (x_mid a - x_nxt a) * g_cur a) +
      ∑ a, (x_mid a - x_nxt a) * (g_mid a - g_cur a) := by
    have h1 : (∑ a, (x_nxt a - u a) * g_mid a) +
        (∑ a, (x_mid a - x_nxt a) * g_cur a) +
        ∑ a, (x_mid a - x_nxt a) * (g_mid a - g_cur a) =
        ∑ a, ((x_nxt a - u a) * g_mid a + (x_mid a - x_nxt a) * g_cur a +
          (x_mid a - x_nxt a) * (g_mid a - g_cur a)) := by
      simp only [sum_add_distrib]
    rw [h1]
    exact sum_congr rfl fun a _ ↦ by ring
  set d1 := ∑ a, |x_mid a - x a|
  set d2 := ∑ a, |x_nxt a - x_mid a|
  have hvar : ∑ a, (x_mid a - x_nxt a) * (g_mid a - g_cur a) ≤ L * d1 * d2 := by
    calc _ ≤ ∑ a, |(x_mid a - x_nxt a) * (g_mid a - g_cur a)| :=
          (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, |x_nxt a - x_mid a| * (L * d1) := sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hlip a) (abs_nonneg _)
      _ = L * d1 * d2 := by rw [← sum_mul]; ring
  have hmul_var : η * ∑ a, (x_mid a - x_nxt a) * (g_mid a - g_cur a) ≤
      (μ_D / 2) * (d1 ^ 2 + d2 ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hvar hη.le
    have h2 : η * L * d1 * d2 ≤ μ_D * d1 * d2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hηL (sum_nonneg fun _ _ ↦ abs_nonneg _))
        (sum_nonneg fun _ _ ↦ abs_nonneg _)
    nlinarith [sq_nonneg (d1 - d2), hμ.le]
  have hsplit' : η * ∑ a, (x_mid a - u a) * g_mid a =
      η * (∑ a, (x_nxt a - u a) * g_mid a) +
      η * (∑ a, (x_mid a - x_nxt a) * g_cur a) +
      η * ∑ a, (x_mid a - x_nxt a) * (g_mid a - g_cur a) := by
    rw [hsplit]; ring
  have hD_cancel := D.nonneg hn_nn hn_sum hx_nn hx_sum
  linarith [hp, hc, hs1, hs2, hsplit', hmul_var, hD_cancel]

/-- **Exact `O(1/T)` ergodic saddle-point rate for Mirror-Prox policy optimization (`18.10`).**
Iterating `mirror_prox_policy_one_step_descent` over `T` steps with `η * L ≤ μ_D` yields the exact
`O(1/T)` ergodic variational-inequality gap `T⁻¹ ∑_{t < T} ⟨g_mid t, x_mid t - u⟩ ≤
D(u, x₀) / (η T)`.

Adapted from [nemirovski2004], Theorem 3.1: differs from the source by supporting arbitrary
`SimplexBregman A` divergences via `mirror_prox_policy_one_step_descent`. -/
@[main_result, cite nemirovski2004 "Theorem 3.1, Mirror-Prox O(1/T) ergodic rate"
  (relation := adapted),
  convergence (problem := convexConcave) (algorithm := mirrorProx) (mode := ergodic)
    (rate := "O(1/T)")]
theorem mirror_prox_policy_saddle_rate {A : Type*} [Fintype A]
    (D : SimplexBregman A) {η μ_D L : ℝ} (hη : 0 < η) (hμ : 0 < μ_D) (hηL : η * L ≤ μ_D)
    (hstr : ∀ {p q : A → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → (μ_D / 2) * (∑ a, |p a - q a|) ^ 2 ≤ D.div p q)
    (x x_mid g_cur g_mid : ℕ → A → ℝ)
    (hx_nn : ∀ t a, 0 ≤ x t a) (hx_sum : ∀ t, ∑ a, x t a = 1)
    (hm_nn : ∀ t a, 0 ≤ x_mid t a) (hm_sum : ∀ t, ∑ a, x_mid t a = 1)
    (hlip : ∀ t a, |g_mid t a - g_cur t a| ≤ L * ∑ b, |x_mid t b - x t b|)
    (hpred : ∀ t (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x_mid t a - p a) * g_cur t a ≤
        D.div p (x t) - D.div p (x_mid t) - D.div (x_mid t) (x t))
    (hcorr : ∀ t (p : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x (t + 1) a - p a) * g_mid t a ≤
        D.div p (x t) - D.div p (x (t + 1)) - D.div (x (t + 1)) (x t))
    {u : A → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hu_sum : ∑ a, u a = 1)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ a, (x_mid t a - u a) * g_mid t a ≤
      D.div u (x 0) / (η * (T : ℝ)) := by
  have htele : ∀ N, η * ∑ t ∈ range N, ∑ a, (x_mid t a - u a) * g_mid t a ≤
      D.div u (x 0) - D.div u (x N) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      have h1 := mirror_prox_policy_one_step_descent D hη hμ hηL hstr
        (hx_nn N) (hx_sum N) (hm_nn N) (hm_sum N) (hx_nn (N + 1)) (hx_sum (N + 1))
        hu_nn hu_sum (hlip N) (hpred N) (hcorr N)
      linarith
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hfinal : η * ∑ t ∈ range T, ∑ a, (x_mid t a - u a) * g_mid t a ≤ D.div u (x 0) := by
    linarith [htele T, D.nonneg hu_nn hu_sum (hx_nn T) (hx_sum T)]
  have hden : 0 < η * (T : ℝ) := mul_pos hη hTR
  have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hden.le)
  have hlhs : (η * (T : ℝ))⁻¹ * (η * ∑ t ∈ range T, ∑ a, (x_mid t a - u a) * g_mid t a) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ a, (x_mid t a - u a) * g_mid t a := by
    field_simp [hη.ne', hTR.ne']
  rw [hlhs, show (η * (T : ℝ))⁻¹ * D.div u (x 0) = D.div u (x 0) / (η * (T : ℝ)) by ring] at hmul
  exact hmul

end MirrorProxPolicy

section ExtragradientHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact `O(1/T)` ergodic variational-inequality rate for extragradient on arbitrary real
inner product spaces (`18.10`).** For any `L`-Lipschitz operator `F : E → E`, step size
`0 < η ≤ 1 / L`, and Korpelevich extragradient iterates `x_mid t = x t - η • F (x t)`,
`x (t + 1) = x t - η • F (x_mid t)`:
`T⁻¹ ∑_{t < T} ⟪F (x_mid t), x_mid t - u⟫ ≤ ‖u - x₀‖² / (2 η T)`.

Adapted from [korpelevich1976] and [nemirovski2004]: differs from the sources by holding on
arbitrary real inner product spaces `E` via exact Euclidean extragradient identities. -/
@[main_result, cite korpelevich1976 "Extragradient O(1/T) ergodic saddle rate"
  (relation := adapted),
  convergence (problem := monotone) (algorithm := extragradient) (mode := ergodic)
    (rate := "O(1/T)")]
theorem extragradient_hilbert_saddle_rate
    {F : E → E} {L η : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hηL : η * L ≤ 1)
    (hF_lip : ∀ a b : E, ‖F a - F b‖ ≤ L * ‖a - b‖)
    (x x_mid : ℕ → E)
    (hpred : ∀ t, x_mid t = x t - η • F (x t))
    (hcorr : ∀ t, x (t + 1) = x t - η • F (x_mid t))
    (u : E) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ⟪F (x_mid t), x_mid t - u⟫_ℝ ≤
      ‖u - x 0‖ ^ 2 / (2 * η * (T : ℝ)) := by
  have hone (t : ℕ) :
      2 * η * ⟪F (x_mid t), x_mid t - u⟫_ℝ ≤
        ‖u - x t‖ ^ 2 - ‖u - x (t + 1)‖ ^ 2 := by
    have hsq1 : ‖u - x (t + 1)‖ ^ 2 =
        ‖u - x t‖ ^ 2 + 2 * η * ⟪F (x_mid t), u - x t⟫_ℝ + η ^ 2 * ‖F (x_mid t)‖ ^ 2 := by
      rw [hcorr t, show u - (x t - η • F (x_mid t)) = (u - x t) + η • F (x_mid t) by abel,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_comm]
      ring
    have hsplit : 2 * η * ⟪F (x_mid t), x_mid t - u⟫_ℝ =
        -2 * η * ⟪F (x_mid t), u - x t⟫_ℝ + 2 * η * ⟪F (x_mid t), x_mid t - x t⟫_ℝ := by
      rw [show x_mid t - u = -(u - x t) + (x_mid t - x t) by abel, inner_add_right,
        inner_neg_right]
      ring
    have hmid_diff : x_mid t - x (t + 1) = η • (F (x_mid t) - F (x t)) := by
      rw [hcorr t, hpred t, smul_sub]; abel
    have hmid_norm : ‖x_mid t - x (t + 1)‖ ^ 2 ≤ ‖x_mid t - x t‖ ^ 2 := by
      rw [hmid_diff, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
      have hl := pow_le_pow_left₀ (norm_nonneg _) (hF_lip (x_mid t) (x t)) 2
      rw [mul_pow] at hl
      have hsq_ηL : η ^ 2 * L ^ 2 ≤ 1 := by nlinarith [hηL, mul_nonneg hη.le hL]
      calc η ^ 2 * ‖F (x_mid t) - F (x t)‖ ^ 2
          ≤ η ^ 2 * (L ^ 2 * ‖x_mid t - x t‖ ^ 2) := mul_le_mul_of_nonneg_left hl (sq_nonneg η)
        _ = (η ^ 2 * L ^ 2) * ‖x_mid t - x t‖ ^ 2 := by ring
        _ ≤ 1 * ‖x_mid t - x t‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_ηL (sq_nonneg _)
        _ = _ := one_mul _
    have hpyth : ‖x_mid t - x (t + 1)‖ ^ 2 =
        ‖x_mid t - x t‖ ^ 2 + 2 * η * ⟪F (x_mid t), x_mid t - x t⟫_ℝ +
          η ^ 2 * ‖F (x_mid t)‖ ^ 2 := by
      rw [show x_mid t - x (t + 1) = (x_mid t - x t) + η • F (x_mid t) by
          rw [hcorr t]; abel,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_comm (x_mid t - x t) (F (x_mid t))]
      ring
    linarith
  have htele : ∀ N, 2 * η * ∑ t ∈ range N, ⟪F (x_mid t), x_mid t - u⟫_ℝ ≤
      ‖u - x 0‖ ^ 2 - ‖u - x N‖ ^ 2 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add]
      linarith [ih, hone N]
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hfinal : 2 * η * ∑ t ∈ range T, ⟪F (x_mid t), x_mid t - u⟫_ℝ ≤ ‖u - x 0‖ ^ 2 := by
    linarith [htele T, sq_nonneg ‖u - x T‖]
  have hden : 0 < 2 * η * (T : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hden.le)
  have hlhs : (2 * η * (T : ℝ))⁻¹ * (2 * η * ∑ t ∈ range T, ⟪F (x_mid t), x_mid t - u⟫_ℝ) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ⟪F (x_mid t), x_mid t - u⟫_ℝ := by
    field_simp [hη.ne', hTR.ne']
  rw [hlhs, show (2 * η * (T : ℝ))⁻¹ * ‖u - x 0‖ ^ 2 = ‖u - x 0‖ ^ 2 / (2 * η * (T : ℝ)) by ring]
    at hmul
  exact hmul

/-- **Linear last-iterate convergence of extragradient on arbitrary real inner product spaces
(`18.10`).** For any `κ`-strongly monotone, `L`-Lipschitz operator `F : E → E` with equilibrium
`x*` (`F x* = 0`), step size `0 < η ≤ 1 / (2 L)`, and Korpelevich extragradient iterates
`x_mid t = x t - η • F (x t)`, `x (t + 1) = x t - η • F (x_mid t)`:
`‖x T - x*‖² ≤ (1 - η * κ / 2)^T * ‖x₀ - x*‖²`.

Adapted from [korpelevich1976] and [cen2021]: differs from the sources by establishing exact
geometric last-iterate contraction on arbitrary real inner product spaces `E`. -/
@[main_result, cite cen2021 "Linear last-iterate convergence of strongly monotone extragradient"
  (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := extragradient) (mode := lastIterate)]
theorem extragradient_hilbert_last_iterate_contract
    {F : E → E} {xStar : E} {κ L η : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hη : 0 < η) (hηL : 2 * η * L ≤ 1)
    (hF_zero : F xStar = 0)
    (hF_mono : ∀ a : E, κ * ‖a - xStar‖ ^ 2 ≤ ⟪F a, a - xStar⟫_ℝ)
    (hF_lip : ∀ a b : E, ‖F a - F b‖ ≤ L * ‖a - b‖)
    (x x_mid : ℕ → E)
    (hpred : ∀ t, x_mid t = x t - η • F (x t))
    (hcorr : ∀ t, x (t + 1) = x t - η • F (x_mid t))
    (T : ℕ) :
    ‖x T - xStar‖ ^ 2 ≤ (1 - η * κ / 2) ^ T * ‖x 0 - xStar‖ ^ 2 := by
  have hone (t : ℕ) :
      ‖x (t + 1) - xStar‖ ^ 2 ≤ (1 - η * κ / 2) * ‖x t - xStar‖ ^ 2 := by
    by_cases hx : x t = xStar
    · have hm : x_mid t = xStar := by rw [hpred t, hx, hF_zero, smul_zero, sub_zero]
      have hn : x (t + 1) = xStar := by rw [hcorr t, hx, hm, hF_zero, smul_zero, sub_zero]
      simp [hx, hn]
    have hsq1 : ‖xStar - x (t + 1)‖ ^ 2 =
        ‖xStar - x t‖ ^ 2 + 2 * η * ⟪F (x_mid t), xStar - x t⟫_ℝ +
          η ^ 2 * ‖F (x_mid t)‖ ^ 2 := by
      rw [hcorr t, show xStar - (x t - η • F (x_mid t)) = (xStar - x t) + η • F (x_mid t) by abel,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_comm]
      ring
    have hsplit : 2 * η * ⟪F (x_mid t), x_mid t - xStar⟫_ℝ =
        -2 * η * ⟪F (x_mid t), xStar - x t⟫_ℝ + 2 * η * ⟪F (x_mid t), x_mid t - x t⟫_ℝ := by
      rw [show x_mid t - xStar = -(xStar - x t) + (x_mid t - x t) by abel, inner_add_right,
        inner_neg_right]
      ring
    have hmid_diff : x_mid t - x (t + 1) = η • (F (x_mid t) - F (x t)) := by
      rw [hcorr t, hpred t, smul_sub]; abel
    have hmid_norm : ‖x_mid t - x (t + 1)‖ ^ 2 ≤ (1 / 4) * ‖x_mid t - x t‖ ^ 2 := by
      rw [hmid_diff, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
      have hl := pow_le_pow_left₀ (norm_nonneg _) (hF_lip (x_mid t) (x t)) 2
      rw [mul_pow] at hl
      have hsq_ηL : η ^ 2 * L ^ 2 ≤ 1 / 4 := by nlinarith [hηL, mul_nonneg hη.le hL]
      calc η ^ 2 * ‖F (x_mid t) - F (x t)‖ ^ 2
          ≤ η ^ 2 * (L ^ 2 * ‖x_mid t - x t‖ ^ 2) := mul_le_mul_of_nonneg_left hl (sq_nonneg η)
        _ = (η ^ 2 * L ^ 2) * ‖x_mid t - x t‖ ^ 2 := by ring
        _ ≤ (1 / 4) * ‖x_mid t - x t‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_ηL (sq_nonneg _)
    have hpyth : ‖x_mid t - x (t + 1)‖ ^ 2 =
        ‖x_mid t - x t‖ ^ 2 + 2 * η * ⟪F (x_mid t), x_mid t - x t⟫_ℝ +
          η ^ 2 * ‖F (x_mid t)‖ ^ 2 := by
      rw [show x_mid t - x (t + 1) = (x_mid t - x t) + η • F (x_mid t) by
          rw [hcorr t]; abel,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_comm (x_mid t - x t) (F (x_mid t))]
      ring
    have hdesc : ‖x (t + 1) - xStar‖ ^ 2 ≤
        ‖x t - xStar‖ ^ 2 - 2 * η * ⟪F (x_mid t), x_mid t - xStar⟫_ℝ -
          (3 / 4) * ‖x_mid t - x t‖ ^ 2 := by
      rw [norm_sub_rev (x (t + 1)) xStar, norm_sub_rev (x t) xStar]
      linarith
    have hmono := hF_mono (x_mid t)
    have htri_sq : ‖x t - xStar‖ ^ 2 ≤
        2 * ‖x_mid t - xStar‖ ^ 2 + 2 * ‖x_mid t - x t‖ ^ 2 := by
      have htri := norm_add_le (x t - x_mid t) (x_mid t - xStar)
      rw [show x t - x_mid t + (x_mid t - xStar) = x t - xStar by abel,
        norm_sub_rev (x t) (x_mid t)] at htri
      nlinarith [sq_nonneg (‖x_mid t - x t‖ - ‖x_mid t - xStar‖),
        norm_nonneg (x_mid t - x t), norm_nonneg (x_mid t - xStar),
        norm_nonneg (x t - xStar)]
    have hpos : 0 < ‖x t - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hcs := abs_real_inner_le_norm (F (x t)) (x t - xStar)
    have hl : ‖F (x t)‖ ≤ L * ‖x t - xStar‖ := by
      simpa [hF_zero] using hF_lip (x t) xStar
    have hκL : κ ≤ L := by
      have := (le_abs_self _).trans hcs
      have h1 : κ * ‖x t - xStar‖ ^ 2 ≤ L * ‖x t - xStar‖ ^ 2 := by
        nlinarith [hF_mono (x t), mul_le_mul_of_nonneg_right hl (norm_nonneg (x t - xStar))]
      nlinarith [sq_pos_of_pos hpos]
    have hηκ_le : η * κ ≤ 1 / 2 := by nlinarith [hηL, hκL]
    have hη_mono : 2 * η * κ * ‖x_mid t - xStar‖ ^ 2 ≤
        2 * η * ⟪F (x_mid t), x_mid t - xStar⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ 2 * η)
      linarith
    have hηκ_tri : (η * κ / 2) * ‖x t - xStar‖ ^ 2 ≤
        2 * η * κ * ‖x_mid t - xStar‖ ^ 2 + (3 / 4) * ‖x_mid t - x t‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left htri_sq (show 0 ≤ η * κ / 2 by positivity)
      have h2 : η * κ * ‖x_mid t - x t‖ ^ 2 ≤ (3 / 4) * ‖x_mid t - x t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h3 : η * κ * ‖x_mid t - xStar‖ ^ 2 ≤ 2 * η * κ * ‖x_mid t - xStar‖ ^ 2 := by
        nlinarith [sq_nonneg ‖x_mid t - xStar‖, mul_nonneg hη.le hκ.le]
      linarith
    linarith [hdesc, hη_mono, hηκ_tri]
  by_cases h0 : x 0 = xStar
  · have hall : ∀ n, x n = xStar := fun n ↦ by
      induction n with
      | zero => exact h0
      | succ n ih =>
        have hm : x_mid n = xStar := by rw [hpred n, ih, hF_zero, smul_zero, sub_zero]
        rw [hcorr n, ih, hm, hF_zero, smul_zero, sub_zero]
    simp [h0, hall T]
  · have hηκ_nn : 0 ≤ 1 - η * κ / 2 := by
      have hpos : 0 < ‖x 0 - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
      have hcs := abs_real_inner_le_norm (F (x 0)) (x 0 - xStar)
      have hl : ‖F (x 0)‖ ≤ L * ‖x 0 - xStar‖ := by
        simpa [hF_zero] using hF_lip (x 0) xStar
      have hκL : κ ≤ L := by
        have := (le_abs_self _).trans hcs
        have h1 : κ * ‖x 0 - xStar‖ ^ 2 ≤ L * ‖x 0 - xStar‖ ^ 2 := by
          nlinarith [hF_mono (x 0), mul_le_mul_of_nonneg_right hl (norm_nonneg (x 0 - xStar))]
        nlinarith [sq_pos_of_pos hpos]
      nlinarith [hηL, hκL]
    induction T with
    | zero => simp
    | succ T ih =>
      rw [pow_succ' (1 - η * κ / 2) T, mul_assoc]
      exact (hone T).trans (mul_le_mul_of_nonneg_left ih hηκ_nn)

end ExtragradientHilbert

end OptimizationDynamics.MARL
