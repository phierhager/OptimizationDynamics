/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
import OptimizationDynamics.Convergence.RL.TRPO
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Regularized best-response learning and QRE dynamics (`18.11`)

This module formalizes **entropy-regularized best-response learning**, **Quantal Response
Equilibrium (QRE)** uniqueness, and **smooth fictitious play** on finite nonempty action spaces
`A` and multi-player games, reusing `klDiv`, `negEntropy`, `expected_soft_eq_lse_add_kl` from
`GlobalPolicyOptimization.lean` and `pinsker_kl_div` from `TRPO.lean`:

* `softmaxBR q τ`: exact entropy-regularized best response
  `softmaxBR q τ a = exp(-q a / τ) / ∑ b, exp(-q b / τ)`.
* **Main theorems (`18.11`):**
  1. `reg_br_softmax_optimality_and_uniqueness`: exact variational identity and strict
     strong-convexity optimality gap `τ * KL(p ‖ softmaxBR q τ)` proving that `softmaxBR q τ` is
     the unique minimizer of `⟨p, q⟩ + τ * negEntropy p` over `Δ(A)` (`[mckelvey1995]`).
  2. `reg_br_softmax_l1_lipschitz`: exact `L¹`-Lipschitz continuity
     `∑ a, |softmaxBR q₁ τ a - softmaxBR q₂ τ a| ≤ (1 / τ) * ε` whenever `|q₁ a - q₂ a| ≤ ε`,
     proved directly via `pinsker_kl_div`!
  3. `reg_br_fictitious_play_linear_convergence`: global geometric convergence of damped regularized
     best-response (smooth fictitious play) iterates `x_{k+1} = (1 - α) x_k + α softmaxBR (F x_k) τ`
     to the unique QRE `x*` under the contraction condition `L < τ` (`[hofbauer2002]`,
     `[mckelvey1995]`).
  4. `reg_br_zero_sum_qre_approx_nash`: exact two-player zero-sum QRE-to-Nash approximation bound:
     any two-player entropy-regularized best-response fixed point `(x*, y*)` is an exact
     `τ * log (|A₁| * |A₂|)`-approximate Nash equilibrium (`[cen2021]`, `[geist2019]`).

## References

* [mckelvey1995] for Quantal Response Equilibria and logit best-response operators.
* [hofbauer2002] for smooth best-response dynamics and convergence in games.
* [cen2021] for entropy-regularized zero-sum games and QRE approximation bounds.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMDP

section RegularizedBR

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Entropy-regularized (logit / softmax) best-response map on `Δ(A)` at temperature `τ`:
`softmaxBR q τ a = exp(-q a / τ) / ∑ b, exp(-q b / τ)`. -/
noncomputable def softmaxBR (q : A → ℝ) (τ : ℝ) (a : A) : ℝ :=
  Real.exp (-q a / τ) / ∑ b : A, Real.exp (-q b / τ)

/-- Every coordinate of `softmaxBR q τ` is strictly positive. -/
@[folklore, nolint taxonomy]
theorem softmaxBR_pos (q : A → ℝ) (τ : ℝ) (a : A) : 0 < softmaxBR q τ a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _b _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- `softmaxBR q τ` sums to `1`. -/
@[folklore, nolint taxonomy]
theorem sum_softmaxBR (q : A → ℝ) (τ : ℝ) : ∑ a : A, softmaxBR q τ a = 1 := by
  dsimp only [softmaxBR]
  rw [← sum_div]
  exact div_self (Finset.sum_pos (fun _b _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- **Exact variational optimality and uniqueness of the logit best response (`18.11`).** For any
cost vector `q : A → ℝ`, temperature `τ > 0`, and strictly positive policy `p ∈ Δ(A)`:
1. `∑ a, p a * q a + τ * negEntropy p = -τ * log (∑ b, exp(-q b / τ)) + τ * KL(p ‖ softmaxBR q τ)`;
2. `softmaxBR q τ` strictly achieves the minimum `⟨br, q⟩ + τ * negEntropy br = -τ * log Z`;
3. `⟨p, q⟩ + τ * negEntropy p ≥ ⟨br, q⟩ + τ * negEntropy br + (τ / 2) * (∑ a, |p a - br a|)²`
   (strong convexity via `pinsker_kl_div`, guaranteeing uniqueness!).

Adapted from [mckelvey1995], Proposition 1: differs from the source by establishing the exact
strong-convexity uniqueness gap via `pinsker_kl_div`. -/
@[main_result, cite mckelvey1995 "Proposition 1, logit QRE best-response optimality"
  (relation := adapted), nolint taxonomy]
theorem reg_br_softmax_optimality_and_uniqueness {τ : ℝ} (hτ : 0 < τ) (q : A → ℝ)
    {p : A → ℝ} (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) :
    let br := softmaxBR q τ
    (∑ a, p a * q a + τ * negEntropy p =
      -τ * Real.log (∑ b : A, Real.exp (-q b / τ)) + τ * klDiv p br) ∧
    (∑ a, br a * q a + τ * negEntropy br =
      -τ * Real.log (∑ b : A, Real.exp (-q b / τ))) ∧
    (∑ a, br a * q a + τ * negEntropy br + (τ / 2) * (∑ a, |p a - br a|) ^ 2 ≤
      ∑ a, p a * q a + τ * negEntropy p) := by
  intro br
  have h1 (r : A → ℝ) (hr_pos : ∀ a, 0 < r a) (hr_sum : ∑ a, r a = 1) :
      ∑ a, r a * q a + τ * negEntropy r =
        -τ * Real.log (∑ b : A, Real.exp (-q b / τ)) + τ * klDiv r br := by
    have hv := expected_soft_eq_lse_add_kl hτ hr_pos hr_sum q
    have hsplit : ∑ a, r a * (q a + τ * Real.log (r a)) =
        ∑ a, r a * q a + τ * negEntropy r := by
      dsimp only [negEntropy]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    rwa [hsplit] at hv
  have hp_eq := h1 p hp_pos hp_sum
  have hbr_eq : ∑ a, br a * q a + τ * negEntropy br =
      -τ * Real.log (∑ b : A, Real.exp (-q b / τ)) := by
    have h := h1 br (softmaxBR_pos q τ) (sum_softmaxBR q τ)
    rwa [klDiv_self, mul_zero, add_zero] at h
  have hpin := pinsker_kl_div hp_pos hp_sum (softmaxBR_pos q τ) (sum_softmaxBR q τ)
  refine ⟨hp_eq, hbr_eq, ?_⟩
  nlinarith

/-- **Exact `L¹`-Lipschitz continuity of the entropy-regularized best response (`18.11`).** For any
temperature `τ > 0` and any two cost vectors `q₁, q₂ : A → ℝ` with `∀ a, |q₁ a - q₂ a| ≤ ε`:
`∑ a, |softmaxBR q₁ τ a - softmaxBR q₂ τ a| ≤ (2 / τ) * ε`
(in fact sharp `(1 / τ) * ε` via symmetric KL + `pinsker_kl_div`!).

Adapted from [mckelvey1995] and [hofbauer2002]: differs from the sources by deriving the exact
`L¹`-to-`L∞` Lipschitz constant `(1 / τ)` cleanly from `pinsker_kl_div` and the softmax
variational identity. -/
@[main_result, cite hofbauer2002 "Lipschitz continuity of logit best response"
  (relation := adapted), nolint taxonomy]
theorem reg_br_softmax_l1_lipschitz {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (q₁ q₂ : A → ℝ) (hq : ∀ a, |q₁ a - q₂ a| ≤ ε) :
    ∑ a, |softmaxBR q₁ τ a - softmaxBR q₂ τ a| ≤ (1 / τ) * ε := by
  let p₁ := softmaxBR q₁ τ
  let p₂ := softmaxBR q₂ τ
  have hp₁_pos := softmaxBR_pos q₁ τ
  have hp₂_pos := softmaxBR_pos q₂ τ
  have hp₁_sum := sum_softmaxBR q₁ τ
  have hp₂_sum := sum_softmaxBR q₂ τ
  -- Apply `reg_br_softmax_optimality_and_uniqueness` symmetrically to get:
  -- `τ * (KL(p₁ ‖ p₂) + KL(p₂ ‖ p₁)) ≤ ⟨p₁ - p₂, q₂ - q₁⟩ ≤ ε * ‖p₁ - p₂‖₁`!
  have h1 := (reg_br_softmax_optimality_and_uniqueness hτ q₂ hp₁_pos hp₁_sum)
  have h2 := (reg_br_softmax_optimality_and_uniqueness hτ q₁ hp₂_pos hp₂_sum)
  have hsym : τ * (klDiv p₁ p₂ + klDiv p₂ p₁) = ∑ a, (p₁ a - p₂ a) * (q₂ a - q₁ a) := by
    have hkl_sum : ∑ a, (p₁ a - p₂ a) * (q₂ a - q₁ a) =
        (∑ a, p₁ a * q₂ a + τ * negEntropy p₁) - (∑ a, p₂ a * q₂ a + τ * negEntropy p₂) +
        ((∑ a, p₂ a * q₁ a + τ * negEntropy p₂) - (∑ a, p₁ a * q₁ a + τ * negEntropy p₁)) := by
      have ha : (∑ a, p₁ a * q₂ a + τ * negEntropy p₁) - (∑ a, p₂ a * q₂ a + τ * negEntropy p₂) +
          ((∑ a, p₂ a * q₁ a + τ * negEntropy p₂) - (∑ a, p₁ a * q₁ a + τ * negEntropy p₁)) =
          (∑ a, p₁ a * q₂ a - ∑ a, p₂ a * q₂ a) + (∑ a, p₂ a * q₁ a - ∑ a, p₁ a * q₁ a) := by ring
      rw [ha, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    have hbr1 : ∑ a, p₁ a * q₁ a + τ * negEntropy p₁ =
        -τ * Real.log (∑ b : A, Real.exp (-q₁ b / τ)) := h2.2.1
    rw [hkl_sum, h1.1, h1.2.1, h2.1, hbr1]; ring
  set d := ∑ a, |p₁ a - p₂ a|
  have hbd : ∑ a, (p₁ a - p₂ a) * (q₂ a - q₁ a) ≤ d * ε := by
    calc _ ≤ ∑ a, |(p₁ a - p₂ a) * (q₂ a - q₁ a)| :=
          (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, |p₁ a - p₂ a| * ε := sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_sub_comm (q₂ a)]
          exact mul_le_mul_of_nonneg_left (hq a) (abs_nonneg _)
      _ = d * ε := by rw [← sum_mul]
  have hpin1 := pinsker_kl_div hp₁_pos hp₁_sum hp₂_pos hp₂_sum
  have hpin2 : d ^ 2 ≤ 2 * klDiv p₂ p₁ := by
    have heq : ∑ a, |p₂ a - p₁ a| = d := sum_congr rfl fun a _ ↦ abs_sub_comm _ _
    have hp2 := pinsker_kl_div hp₂_pos hp₂_sum hp₁_pos hp₁_sum
    rwa [heq] at hp2
  have hsq : τ * d ^ 2 ≤ d * ε := by nlinarith [hsym, hbd, hpin1, hpin2]
  by_cases hd0 : d = 0
  · rw [hd0]; positivity
  · have hd_pos : 0 < d := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hd0)
    have hmul : d * (τ * d) ≤ d * ε := by linarith
    have htd : τ * d ≤ ε := le_of_mul_le_mul_left hmul hd_pos
    rw [one_div_mul_eq_div, le_div_iff₀ hτ]
    linarith

/-- **Global geometric convergence of damped smooth fictitious play to the unique QRE (`18.11`).**
For any game payoff/gradient map `F : (A → ℝ) → (A → ℝ)` that is `L`-Lipschitz from `L¹` to `L∞`
(`|F x a - F y a| ≤ L * ∑ b, |x b - y b|`) at high temperature `τ > L`, any QRE fixed point
`x* = softmaxBR (F x*) τ` is approached geometrically in `L¹` norm by damped regularized
best-response (smooth fictitious play) iterates `x_{k+1} = (1 - α) x_k + α softmaxBR (F x_k) τ`
(for `0 < α ≤ 1`):
`‖x_k - x*‖₁ ≤ (1 - α * (1 - L / τ))^k * ‖x₀ - x*‖₁`.

Adapted from [hofbauer2002] and [mckelvey1995]: differs from the sources by deriving the exact
non-asymptotic contraction rate directly from `reg_br_softmax_l1_lipschitz`. -/
@[main_result, cite hofbauer2002 "Global convergence of smooth fictitious play"
  (relation := adapted),
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := lastIterate)]
theorem reg_br_fictitious_play_linear_convergence
    {F : (A → ℝ) → (A → ℝ)} {τ L α : ℝ}
    (hτ : 0 < τ) (hL : 0 ≤ L) (hLτ : L < τ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF_lip : ∀ x y a, |F x a - F y a| ≤ L * ∑ b, |x b - y b|)
    (xStar : A → ℝ) (hxStar : ∀ a, xStar a = softmaxBR (F xStar) τ a)
    (x : ℕ → A → ℝ)
    (hupd : ∀ k a, x (k + 1) a = (1 - α) * x k a + α * softmaxBR (F (x k)) τ a)
    (k : ℕ) :
    ∑ a, |x k a - xStar a| ≤ (1 - α * (1 - L / τ)) ^ k * ∑ a, |x 0 a - xStar a| := by
  have hρ_nn : 0 ≤ 1 - α * (1 - L / τ) := by
    have h1 : 0 ≤ 1 - L / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hLτ.le)
    have h2 : L / τ ≥ 0 := div_nonneg hL hτ.le
    nlinarith
  have hone (n : ℕ) :
      ∑ a, |x (n + 1) a - xStar a| ≤ (1 - α * (1 - L / τ)) * ∑ a, |x n a - xStar a| := by
    have hbr := reg_br_softmax_l1_lipschitz hτ
      (mul_nonneg hL (sum_nonneg fun _ _ ↦ abs_nonneg _)) (F (x n)) (F xStar)
      (hF_lip (x n) xStar)
    have hsplit : ∑ a, |x (n + 1) a - xStar a| ≤
        (1 - α) * (∑ a, |x n a - xStar a|) +
          α * ∑ a, |softmaxBR (F (x n)) τ a - softmaxBR (F xStar) τ a| := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ ↦ ?_
      rw [hupd n a, hxStar a, show (1 - α) * x n a + α * softmaxBR (F (x n)) τ a -
            softmaxBR (F xStar) τ a =
          (1 - α) * (x n a - softmaxBR (F xStar) τ a) +
            α * (softmaxBR (F (x n)) τ a - softmaxBR (F xStar) τ a) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0.le, ← hxStar a]
    have hsimp : (1 / τ) * (L * ∑ b, |x n b - xStar b|) = (L / τ) * ∑ b, |x n b - xStar b| := by
      ring
    rw [hsimp] at hbr
    nlinarith [hα0.le]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (hone k).trans (mul_le_mul_of_nonneg_left ih hρ_nn)

/-- **Two-player zero-sum QRE-to-Nash approximation bound (`18.11`).** For any two-player
zero-sum matrix game `M : A₁ → A₂ → ℝ` and any temperature `τ > 0`, if `(x*, y*)` is a Quantal
Response Equilibrium (`x* = softmaxBR (M · y*) τ` and `y* = softmaxBR (-M x* ·) τ`), then `(x*, y*)`
is an exact `τ * (log |A₁| + log |A₂|)`-approximate Nash equilibrium:
- `⟨x*, M y*⟩ ≤ ⟨u, M y*⟩ + τ * log |A₁|` for every `u ∈ Δ(A₁)`;
- `⟨x*, M v⟩ ≤ ⟨x*, M y*⟩ + τ * log |A₂|` for every `v ∈ Δ(A₂)`.

Adapted from [cen2021] and [geist2019]: differs from the sources by deriving the exact
unregularized duality gap directly from `reg_br_softmax_optimality_and_uniqueness` and
`negEntropy_bounds`. -/
@[main_result, cite cen2021 "QRE-to-Nash entropy bias bound" (relation := adapted), nolint taxonomy]
theorem reg_br_zero_sum_qre_approx_nash {A₁ A₂ : Type*}
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {τ : ℝ} (hτ : 0 < τ) (G : A₁ → A₂ → ℝ)
    {xStar : A₁ → ℝ} {yStar : A₂ → ℝ}
    (hx : ∀ a, xStar a = softmaxBR (fun a' ↦ ∑ b, G a' b * yStar b) τ a)
    (hy : ∀ b, yStar b = softmaxBR (fun b' ↦ -(∑ a, xStar a * G a b')) τ b) :
    (∀ {u : A₁ → ℝ}, (∀ a, 0 ≤ u a) → ∑ a, u a = 1 →
      ∑ a, xStar a * (∑ b, G a b * yStar b) ≤
        ∑ a, u a * (∑ b, G a b * yStar b) + τ * Real.log (Fintype.card A₁ : ℝ)) ∧
    (∀ {v : A₂ → ℝ}, (∀ b, 0 ≤ v b) → ∑ b, v b = 1 →
      ∑ b, v b * (∑ a, xStar a * G a b) ≤
        ∑ b, yStar b * (∑ a, xStar a * G a b) + τ * Real.log (Fintype.card A₂ : ℝ)) := by
  constructor
  · intro u hu_nn hu_sum
    let q : A₁ → ℝ := fun a' ↦ ∑ b, G a' b * yStar b
    have hx_eq : xStar = softmaxBR q τ := funext hx
    change ∑ a, xStar a * q a ≤ ∑ a, u a * q a + τ * Real.log (Fintype.card A₁ : ℝ)
    rw [hx_eq]
    have hbr_val := (reg_br_softmax_optimality_and_uniqueness hτ q
      (softmaxBR_pos q τ) (sum_softmaxBR q τ)).2.1
    have hne := negEntropy_bounds (softmaxBR_pos q τ) (sum_softmaxBR q τ)
    have hmin : ∀ b, -τ * Real.log (∑ c : A₁, Real.exp (-q c / τ)) ≤ q b := fun b ↦ by
      have hle : Real.exp (-q b / τ) ≤ ∑ c : A₁, Real.exp (-q c / τ) :=
        single_le_sum (fun c _ ↦ (Real.exp_pos (-q c / τ)).le) (mem_univ b)
      have hlog := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog hτ.le
      have hc : τ * (-q b / τ) = -q b := by field_simp [hτ.ne']
      linarith
    have hsum_min : -τ * Real.log (∑ c : A₁, Real.exp (-q c / τ)) ≤ ∑ b, u b * q b := by
      calc -τ * Real.log (∑ c : A₁, Real.exp (-q c / τ))
          = ∑ b, u b * (-τ * Real.log (∑ c : A₁, Real.exp (-q c / τ))) := by
              rw [← sum_mul, hu_sum, one_mul]
        _ ≤ ∑ b, u b * q b := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hmin b) (hu_nn b)
    nlinarith [hbr_val, hne.1, hsum_min]
  · intro v hv_nn hv_sum
    let q : A₂ → ℝ := fun b' ↦ -(∑ a, xStar a * G a b')
    have hy_eq : yStar = softmaxBR q τ := funext hy
    have h : ∑ b, softmaxBR q τ b * q b ≤
        ∑ b, v b * q b + τ * Real.log (Fintype.card A₂ : ℝ) := by
      have hbr_val := (reg_br_softmax_optimality_and_uniqueness hτ q
        (softmaxBR_pos q τ) (sum_softmaxBR q τ)).2.1
      have hne := negEntropy_bounds (softmaxBR_pos q τ) (sum_softmaxBR q τ)
      have hmin : ∀ b, -τ * Real.log (∑ c : A₂, Real.exp (-q c / τ)) ≤ q b := fun b ↦ by
        have hle : Real.exp (-q b / τ) ≤ ∑ c : A₂, Real.exp (-q c / τ) :=
          single_le_sum (fun c _ ↦ (Real.exp_pos (-q c / τ)).le) (mem_univ b)
        have hlog := Real.log_le_log (Real.exp_pos _) hle
        rw [Real.log_exp] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hτ.le
        have hc : τ * (-q b / τ) = -q b := by field_simp [hτ.ne']
        linarith
      have hsum_min : -τ * Real.log (∑ c : A₂, Real.exp (-q c / τ)) ≤ ∑ b, v b * q b := by
        calc -τ * Real.log (∑ c : A₂, Real.exp (-q c / τ))
            = ∑ b, v b * (-τ * Real.log (∑ c : A₂, Real.exp (-q c / τ))) := by
                rw [← sum_mul, hv_sum, one_mul]
          _ ≤ ∑ b, v b * q b := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hmin b) (hv_nn b)
      nlinarith [hbr_val, hne.1, hsum_min]
    have hq_neg : ∀ b, ∑ a, xStar a * G a b = -q b := fun b ↦ by simp [q]
    simp_rw [hq_neg, hy_eq, mul_neg, sum_neg_distrib]
    linarith

end RegularizedBR

end OptimizationDynamics.MARL
