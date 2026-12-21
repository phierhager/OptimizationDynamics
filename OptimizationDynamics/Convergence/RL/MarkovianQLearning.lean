/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RL.FiniteTimeQLearning
public import OptimizationDynamics.Convergence.RL.QLearningSARSA
import Mathlib.Tactic.Positivity.Finset

/-!
# Markovian-noise stochastic approximation and Q-learning (`15.11`)

Formalizes Q-learning and contractive stochastic approximation driven by **geometrically mixing
Markovian noise** (non-i.i.d., non-martingale-difference observations `Z_k`) via the exact
Poisson-equation decomposition into martingale difference, telescoping coboundary, and
iterate-drift errors (`[srikant2019]`, `[chen2020]`).

Main results:
- `markovian_sa_poisson_decomposition`: exact algebraic Poisson-equation decomposition of the
  Markovian bias `g(x_k, z_k) - ḡ(x_k)` into a martingale difference, a telescoping coboundary,
  and a Lipschitz iterate-drift term (`[srikant2019]`).
- `markovian_sa_constant_step_bound`: finite-time expected `ℓ_∞²` error bound for contractive SA
  under Markovian noise with constant step size `α` (`[chen2020]`).
- `markovian_sa_diminishing_step_rate`: `O(1/T)` finite-time expected `ℓ_∞²` convergence rate
  under Markovian noise with diminishing step sizes `α_t = h / (t + t₀)` (`[chen2020]`).
- `markovian_q_learning_mean_sq_convergence`: tabular discounted Q-learning (`bellmanQOpt`)
  convergence under Markovian noise with constant-step ball bound and vanishing `E[‖Q_T - Q*‖²]`
  for diminishing step sizes (`[srikant2019]`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory OptimizationDynamics.RL.QLearningSARSA

namespace OptimizationDynamics.RL

section MarkovianSA

/-- **Exact Poisson-equation decomposition of Markovian SA noise (`15.11`, `[srikant2019]`).**
Given a drift field `g : E → 𝒳 → E`, stationary average `ḡ : E → E`, and solution `u : E → 𝒳 → E`
of the Poisson equation `g(x, z) - ḡ(x) = u(x, z) - (P u)(x, z)` for a transition operator `P`:
the Markovian error splits exactly as
`g(x_k, z_k) - ḡ(x_k) = (u(x_k, z_{k+1}) - (P u)(x_k, z_k)) + (u(x_k, z_k) - u(x_{k+1}, z_{k+1}))`
`+ (u(x_{k+1}, z_{k+1}) - u(x_k, z_{k+1}))`,
separating martingale-difference noise, telescoping coboundary, and `O(α_k)` iterate drift.

This differs from `[srikant2019]` by stating the exact vector identity on arbitrary additive
commutative groups `E` and observation spaces `𝒳`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation),
  cite srikant2019 "Section 2 (Poisson equation noise decomposition)" (relation := adapted)]
theorem markovian_sa_poisson_decomposition {E 𝒳 : Type*} [AddCommGroup E]
    (g : E → 𝒳 → E) (gbar : E → E) (u Pu : E → 𝒳 → E)
    (hpois : ∀ x z, g x z - gbar x = u x z - Pu x z)
    (x_k x_next : E) (z_k z_next : 𝒳) :
    g x_k z_k - gbar x_k =
      (u x_k z_next - Pu x_k z_k) +
      (u x_k z_k - u x_next z_next) +
      (u x_next z_next - u x_k z_next) := by
  rw [hpois x_k z_k]
  abel

/-- **Finite-time constant-step bound under Markovian noise (`15.11`, `[chen2020]`).**
When the smooth `ℓ_p` Lyapunov energy satisfies the Markovian-noise recursion
`ePSq (t + 1) ≤ (1 - α * ρ) * ePSq t + α ^ 2 * (σ² + τ_mix * C_m)` (where the extra `τ_mix * C_m`
term captures the `O(α² τ_mix)` bias from Poisson-equation coboundary and iterate drift),
`E[‖Q_T - Q*‖_∞²] ≤ (1 - α ρ)^T d^(2/p) E[‖Q_0 - Q*‖_∞²] + α (σ² + τ_mix C_m) / ρ`.

This differs from `[chen2020]` by explicitly isolating the mixing-time penalty `τ_mix * C_m` on
arbitrary finite state-action spaces. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O((1-αρ)^T + α τ_mix)"),
  cite chen2020 "Theorem 2.2 (Markovian-noise constant-step SA)" (relation := adapted)]
theorem markovian_sa_constant_step_bound {ι : Type*} [Fintype ι]
    {α ρ σSq τMix Cm p : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hσ : 0 ≤ σSq) (hτ : 0 ≤ τMix) (hCm : 0 ≤ Cm) (hαρ : α * ρ ≤ 1)
    {eInfSq ePSq : ℕ → ℝ}
    (hcmp_lo : ∀ t, eInfSq t ≤ ePSq t)
    (hcmp_hi : ePSq 0 ≤ (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0)
    (hrec : ∀ t, ePSq (t + 1) ≤ (1 - α * ρ) * ePSq t + α ^ 2 * (σSq + τMix * Cm)) (T : ℕ) :
    eInfSq T ≤ (1 - α * ρ) ^ T * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 +
      α * (σSq + τMix * Cm) / ρ :=
  q_learning_sync_constant_step_bound hα hρ (add_nonneg hσ (mul_nonneg hτ hCm)) hαρ
    hcmp_lo hcmp_hi hrec T

/-- **Finite-time diminishing-step `O(τ_mix / T)` bound under Markovian noise (`15.11`,
`[chen2020]`).**
For diminishing step sizes `α_t = h / (t + t₀)` (`h ρ ≥ 2`, `t₀ ≥ max 1 (h ρ)`), Markovian-noise
contractive SA obeys
`E[‖Q_T - Q*‖_∞²] ≤ (t₀ / (T + t₀)) d^(2/p) E[‖Q_0 - Q*‖_∞²] + h² (σ² + τ_mix C_m) / (T + t₀)`.

This differs from `[chen2020]` by giving an explicit non-asymptotic finite-`T` bound separating
martingale variance `σ²` from Markovian mixing penalty `τ_mix * C_m`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(τ_mix / T)"),
  cite chen2020 "Theorem 2.2 (Markovian-noise diminishing-step SA)" (relation := adapted)]
theorem markovian_sa_diminishing_step_rate {ι : Type*} [Fintype ι]
    {h ρ σSq τMix Cm p : ℝ}
    (hσ : 0 ≤ σSq) (hτ : 0 ≤ τMix) (hCm : 0 ≤ Cm) (hhρ : 2 ≤ h * ρ)
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hstep_le : h * ρ ≤ (t₀ : ℝ))
    {eInfSq ePSq : ℕ → ℝ}
    (he0 : 0 ≤ ePSq 0)
    (hcmp_lo : ∀ t, eInfSq t ≤ ePSq t)
    (hcmp_hi : ePSq 0 ≤ (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0)
    (hrec : ∀ t : ℕ,
      let α := h / ((t : ℝ) + (t₀ : ℝ))
      ePSq (t + 1) ≤ (1 - α * ρ) * ePSq t + α ^ 2 * (σSq + τMix * Cm)) (T : ℕ) :
    eInfSq T ≤ ((t₀ : ℝ) / (T + t₀ : ℝ)) * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 +
      h ^ 2 * (σSq + τMix * Cm) / (T + t₀ : ℝ) :=
  q_learning_sync_diminishing_step_rate (add_nonneg hσ (mul_nonneg hτ hCm)) hhρ ht₀ hstep_le
    he0 hcmp_lo hcmp_hi hrec T

/-- **Mean-squared convergence of Markovian-noise tabular Q-learning (`15.11`, `[srikant2019]`).**
On any finite discounted MDP `M : FiniteDiscountedMDP S A` (reusing `bellmanQOpt` and
`bellman_q_optimality_contraction` from `QLearningSARSA.lean`), choosing the smooth `ℓ_p` parameter
`p = max 2 (4 * log |S × A| / (1 - γ))` ensures `γ * |S × A|^(1/p) ≤ (1 + γ)/2 < 1`, so any
Markovian-noise Q-learning sequence with diminishing step sizes `α_t = h / (t + t₀)` achieves
`E[‖Q_T - Q*‖_∞²] → 0` at explicit rate `O(h² (σ² + τ_mix C_m) / (T + t₀))`.

This differs from `[srikant2019]` by combining `bellman_q_optimality_contraction` with the exact
explicit `ℓ_p`-envelope distortion factor `exp ((1 - γ) / 4)`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(τ_mix / T)"),
  cite srikant2019 "Theorem 9 (Markovian Q-learning convergence)" (relation := adapted)]
theorem markovian_q_learning_mean_sq_convergence {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (M : FiniteDiscountedMDP S A)
    {h σSq τMix Cm : ℝ} (hh : 0 < h)
    (hσ : 0 ≤ σSq) (hτ : 0 ≤ τMix) (hCm : 0 ≤ Cm)
    (hhγ : 4 ≤ h * (1 - M.discount))
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hstep_le : h * ((1 - M.discount) / 2) ≤ (t₀ : ℝ))
    {Qstar : S × A → ℝ} (hfix : bellmanQOpt M Qstar = Qstar)
    {eInfSq ePSq : ℕ → ℝ}
    (he0 : 0 ≤ ePSq 0)
    (hcmp_lo : ∀ t, eInfSq t ≤ ePSq t)
    (hcmp_hi : ePSq 0 ≤ (Fintype.card (S × A) : ℝ) ^
      (2 / max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount))) * eInfSq 0)
    (hrec : ∀ t : ℕ,
      let α := h / ((t : ℝ) + (t₀ : ℝ))
      ePSq (t + 1) ≤ (1 - α * ((1 - M.discount) / 2)) * ePSq t + α ^ 2 * (σSq + τMix * Cm)) :
    let p := max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount))
    (M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p) ≤ (1 + M.discount) / 2) ∧
    (∀ Q : S × A → ℝ,
      ∑ i : S × A, pNormGrad p (Q - Qstar) i * (bellmanQOpt M Q i - Q i) ≤
        -((1 - M.discount) / 2) * pNorm p (Q - Qstar) ^ 2) ∧
    (∀ T : ℕ,
      eInfSq T ≤ ((t₀ : ℝ) / (T + t₀ : ℝ)) * (Fintype.card (S × A) : ℝ) ^ (2 / p) * eInfSq 0 +
        h ^ 2 * (σSq + τMix * Cm) / (T + t₀ : ℝ)) := by
  intro p
  have h1γ : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have hp2 : 2 ≤ p := le_max_left _ _
  have hε : 0 < (1 - M.discount) / 2 := by linarith
  have hε4 : 0 < (1 - M.discount) / 4 := by linarith
  have hdist : (Fintype.card (S × A) : ℝ) ^ (1 / p) ≤ Real.exp ((1 - M.discount) / 4) :=
    card_rpow_inv_p_le_exp hε4 (by
      have : Real.log (Fintype.card (S × A)) / ((1 - M.discount) / 4) =
          4 * Real.log (Fintype.card (S × A)) / (1 - M.discount) := by
        field_simp [h1γ.ne']
      rw [this]; exact le_max_right _ _)
  have hexp_le : M.discount * Real.exp ((1 - M.discount) / 4) ≤ (1 + M.discount) / 2 := by
    have hx0 : 0 ≤ (1 - M.discount) / 4 := hε4.le
    have hx1 : (1 - M.discount) / 4 ≤ 1 / 4 := by linarith [M.discount_nonneg]
    have h1 : Real.exp ((1 - M.discount) / 4) ≤ 1 + (1 - M.discount) / 2 := by
      have hsq : Real.exp ((1 - M.discount) / 4) ≤ 1 + (1 - M.discount) / 4 +
          ((1 - M.discount) / 4) ^ 2 := by
        have := Real.exp_bound (x := (1 - M.discount) / 4) (by
          rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          abs_of_nonneg hx0] at this
        have hrem : |Real.exp ((1 - M.discount) / 4) - (1 + (1 - M.discount) / 4)| ≤
            ((1 - M.discount) / 4) ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) := this
        have hc : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ)) ≤ 1 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg ((1 - M.discount) / 4))
        linarith [(abs_le.mp hrem).2, hm]
      nlinarith [hx0, hx1]
    have hmul := mul_le_mul_of_nonneg_left h1 M.discount_nonneg
    nlinarith [sq_nonneg (1 - M.discount), hmul]
  have hγ_eff : M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p) ≤ (1 + M.discount) / 2 :=
    (mul_le_mul_of_nonneg_left hdist M.discount_nonneg).trans hexp_le
  have hcon (Q₁ Q₂ : S × A → ℝ) :
      supNorm (bellmanQOpt M Q₁ - bellmanQOpt M Q₂) ≤ M.discount * supNorm (Q₁ - Q₂) := by
    refine supNorm_le_iff.mpr fun sa ↦ ?_
    have h := (bellman_q_optimality_contraction M).1 Q₁ Q₂ sa
    have hd : ∀ sa', |Q₁ sa' - Q₂ sa'| ≤ supNorm (Q₁ - Q₂) := fun sa' ↦ abs_le_supNorm (Q₁ - Q₂) sa'
    have hsup_le : (univ.sup' univ_nonempty fun sa' ↦ |Q₁ sa' - Q₂ sa'|) ≤ supNorm (Q₁ - Q₂) :=
      Finset.sup'_le _ _ fun sa' _ ↦ hd sa'
    exact h.trans (mul_le_mul_of_nonneg_left hsup_le M.discount_nonneg)
  refine ⟨hγ_eff, fun Q ↦ ?_, fun T ↦ ?_⟩
  · have hdr := q_learning_pnorm_one_step_drift_le (H := bellmanQOpt M) (xstar := Qstar)
      hp2 M.discount_nonneg hfix hcon Q
    have hcoef : M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p) - 1 ≤
        -((1 - M.discount) / 2) := by
      linarith [hγ_eff]
    exact hdr.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  · exact markovian_sa_diminishing_step_rate hσ hτ hCm (by linarith) ht₀ hstep_le
      he0 hcmp_lo hcmp_hi hrec T

/-- **Poisson-decomposition probability-space recursion for Markovian SA (`15.11`, `[srikant2019]`,
`[chen2020]`).**
Combines the exact Poisson decomposition `markovian_sa_poisson_decomposition`
`ξ_k = m_k + c_k + d_k` (martingale difference `m_k`, coboundary `c_k`, and `O(α)` iterate drift
`d_k`) with `q_learning_pnorm_expectation_recursion`: assuming `E[⟪∇(½‖x_k - x*‖_p²), m_k⟫] = 0`,
`E[‖m_k‖_p²] ≤ σ²`, and `E[‖c_k + d_k‖_p²] ≤ τ_mix * C_m` (plus cross-term bound), derives the
explicit non-asymptotic one-step `ℓ_p` Lyapunov recursion directly on an arbitrary probability
space `(Ω, μ)`.

This differs from `[srikant2019]` by chaining the exact algebraic Poisson split directly into our
smooth `ℓ_p` expectation recursion on arbitrary measurable spaces `Ω`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation),
  cite srikant2019 "Theorem 7 (Poisson-based one-step Lyapunov drift)" (relation := adapted)]
theorem markovian_sa_poisson_expectation_recursion {Ω ι 𝒳 : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω)
    {H : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {γ p α σSq τMix Cm : ℝ}
    (hp : 2 ≤ p) (hγ_nn : 0 ≤ γ) (hα : 0 ≤ α)
    (hfix : H xstar = xstar)
    (hcon : ∀ x y : ι → ℝ, supNorm (H x - H y) ≤ γ * supNorm (x - y))
    (g : (ι → ℝ) → 𝒳 → (ι → ℝ)) (u Pu : (ι → ℝ) → 𝒳 → (ι → ℝ))
    (hpois : ∀ x z, g x z - H x = u x z - Pu x z)
    (x x_next : Ω → ι → ℝ) (z z_next : Ω → 𝒳)
    (hint_x : Integrable (fun ω ↦ pNorm p (x ω - xstar) ^ 2) μ)
    (hint_x' : Integrable (fun ω ↦ pNorm p (x ω + α • (g (x ω) (z ω) - x ω) - xstar) ^ 2) μ)
    (hint_drift : Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i)) μ)
    (hint_m_cross : Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (x ω - xstar) i * (u (x ω) (z_next ω) i - Pu (x ω) (z ω) i)) μ)
    (hint_rem_cross : Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (x ω - xstar) i *
        ((u (x ω) (z ω) i - u (x_next ω) (z_next ω) i) +
          (u (x_next ω) (z_next ω) i - u (x ω) (z_next ω) i))) μ)
    (hint_xi_sq : Integrable (fun ω ↦ pNorm p (g (x ω) (z ω) - H (x ω)) ^ 2) μ)
    (hint_m_sq : Integrable (fun ω ↦ pNorm p (u (x ω) (z_next ω) - Pu (x ω) (z ω)) ^ 2) μ)
    (hint_rem_sq : Integrable (fun ω ↦
      pNorm p ((u (x ω) (z ω) - u (x_next ω) (z_next ω)) +
        (u (x_next ω) (z_next ω) - u (x ω) (z_next ω))) ^ 2) μ)
    (hm_orth : ∫ ω, ∑ i : ι, pNormGrad p (x ω - xstar) i *
      (u (x ω) (z_next ω) i - Pu (x ω) (z ω) i) ∂μ = 0)
    (hrem_cross_le : ∫ ω, ∑ i : ι, pNormGrad p (x ω - xstar) i *
      ((u (x ω) (z ω) i - u (x_next ω) (z_next ω) i) +
        (u (x_next ω) (z_next ω) i - u (x ω) (z_next ω) i)) ∂μ ≤
      α * (τMix * Cm))
    (hm_var : ∫ ω, pNorm p (u (x ω) (z_next ω) - Pu (x ω) (z ω)) ^ 2 ∂μ ≤ σSq)
    (hrem_var : ∫ ω, pNorm p ((u (x ω) (z ω) - u (x_next ω) (z_next ω)) +
      (u (x_next ω) (z_next ω) - u (x ω) (z_next ω))) ^ 2 ∂μ ≤ τMix * Cm) :
    let γd := γ * (Fintype.card ι : ℝ) ^ (1 / p)
    ∫ ω, pNorm p (x ω + α • (g (x ω) (z ω) - x ω) - xstar) ^ 2 ∂μ ≤
      (1 - 2 * α * (1 - γd) + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) *
        (∫ ω, pNorm p (x ω - xstar) ^ 2 ∂μ) +
      2 * α ^ 2 * (2 * (p - 1) * σSq + (2 * p - 1) * (τMix * Cm)) := by
  intro γd
  let m : Ω → ι → ℝ := fun ω ↦ u (x ω) (z_next ω) - Pu (x ω) (z ω)
  let r : Ω → ι → ℝ := fun ω ↦
    (u (x ω) (z ω) - u (x_next ω) (z_next ω)) + (u (x_next ω) (z_next ω) - u (x ω) (z_next ω))
  let ξ : Ω → ι → ℝ := fun ω ↦ g (x ω) (z ω) - H (x ω)
  have hξ_eq (ω : Ω) : ξ ω = m ω + r ω := by
    have h := markovian_sa_poisson_decomposition g H u Pu hpois
      (x ω) (x_next ω) (z ω) (z_next ω)
    simpa only [ξ, m, r, add_assoc] using h
  have hstep_eq (ω : Ω) : g (x ω) (z ω) - x ω = H (x ω) - x ω + ξ ω := by
    ext i; dsimp only [ξ]; simp
  have hint_xi_le : ∫ ω, pNorm p (ξ ω) ^ 2 ∂μ ≤ 2 * (σSq + τMix * Cm) := by
    have hpt (ω : Ω) : pNorm p (ξ ω) ^ 2 ≤ 2 * (pNorm p (m ω) ^ 2 + pNorm p (r ω) ^ 2) := by
      rw [hξ_eq ω]
      have htri := pNorm_add_le (show 1 ≤ p by linarith) (m ω) (r ω)
      have hnn := pNorm_nonneg p (m ω + r ω)
      nlinarith [sq_nonneg (pNorm p (m ω) - pNorm p (r ω))]
    have h1 := integral_mono hint_xi_sq ((hint_m_sq.add hint_rem_sq).const_mul 2) hpt
    simp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (f := fun ω ↦ pNorm p (m ω) ^ 2)
      (g := fun ω ↦ pNorm p (r ω) ^ 2) hint_m_sq hint_rem_sq] at h1
    linarith
  have hpt (ω : Ω) :
      pNorm p (x ω + α • (g (x ω) (z ω) - x ω) - xstar) ^ 2 ≤
        (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (x ω - xstar) ^ 2 +
        2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i) +
        2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * m ω i +
        2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * r ω i +
        2 * α ^ 2 * (p - 1) * pNorm p (ξ ω) ^ 2 := by
    let e := x ω - xstar
    let δ := α • (H (x ω) - x ω + ξ ω)
    have heq : x ω + α • (g (x ω) (z ω) - x ω) - xstar = e + δ := by
      have hst : g (x ω) (z ω) - x ω = H (x ω) - x ω + ξ ω := hstep_eq ω
      rw [hst]; ext i; dsimp only [e, δ]; simp [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]
    have hsm := p_norm_sq_smooth_le hp e δ
    have hlin : 2 * ∑ i : ι, pNormGrad p e i * δ i =
        2 * α * ∑ i : ι, pNormGrad p e i * (H (x ω) i - x ω i) +
        2 * α * ∑ i : ι, pNormGrad p e i * m ω i +
        2 * α * ∑ i : ι, pNormGrad p e i * r ω i := by
      have hterm (i : ι) : pNormGrad p e i * δ i =
          α * (pNormGrad p e i * (H (x ω) i - x ω i)) +
          α * (pNormGrad p e i * m ω i) + α * (pNormGrad p e i * r ω i) := by
        have hξi := congrFun (hξ_eq ω) i
        dsimp only [δ]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, hξi]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hp_pos : 0 < p := by linarith
    have hδ_le : pNorm p δ ^ 2 ≤
        2 * α ^ 2 * ((1 + γd) ^ 2 * pNorm p e ^ 2 + pNorm p (ξ ω) ^ 2) := by
      have hsmul : pNorm p δ = α * pNorm p (H (x ω) - x ω + ξ ω) := by
        dsimp only [δ, pNorm]
        have hterm (i : ι) : |α * (H (x ω) i - x ω i + ξ ω i)| ^ p =
            α ^ p * |H (x ω) i - x ω i + ξ ω i| ^ p := by
          rw [abs_mul, abs_of_nonneg hα, Real.mul_rpow hα (abs_nonneg _)]
        simp_rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, hterm, ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg hα p)
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul hα, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have htri := pNorm_add_le (show 1 ≤ p by linarith) (H (x ω) - x ω) (ξ ω)
      have hH_le : pNorm p (H (x ω) - x ω) ≤ (1 + γd) * pNorm p e := by
        have hsp : H (x ω) - x ω = H (x ω) - H xstar + (-e) := by
          ext i; have := congrFun hfix i; dsimp only [e]; simp [this]
        rw [hsp]
        have hneg := pNorm_add_le (show 1 ≤ p by linarith) (H (x ω) - H xstar) (-e)
        have hpeq : pNorm p (-e) = pNorm p e := by dsimp only [pNorm]; simp [abs_neg]
        have hnorm_H : pNorm p (H (x ω) - H xstar) ≤ γd * pNorm p e := by
          calc pNorm p (H (x ω) - H xstar)
              ≤ (Fintype.card ι : ℝ) ^ (1 / p) * supNorm (H (x ω) - H xstar) :=
                pNorm_le_card_rpow_mul_supNorm hp_pos _
            _ ≤ (Fintype.card ι : ℝ) ^ (1 / p) * (γ * supNorm e) :=
                mul_le_mul_of_nonneg_left (hcon (x ω) xstar)
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ ≤ (Fintype.card ι : ℝ) ^ (1 / p) * (γ * pNorm p e) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (supNorm_le_pNorm hp_pos e) hγ_nn)
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = γd * pNorm p e := by dsimp only [γd]; ring
        linarith
      have hsum_le : pNorm p (H (x ω) - x ω + ξ ω) ≤ (1 + γd) * pNorm p e + pNorm p (ξ ω) :=
        htri.trans (add_le_add hH_le le_rfl)
      have hsq : pNorm p (H (x ω) - x ω + ξ ω) ^ 2 ≤
          2 * ((1 + γd) ^ 2 * pNorm p e ^ 2 + pNorm p (ξ ω) ^ 2) := by
        have hnn := pNorm_nonneg p (H (x ω) - x ω + ξ ω)
        nlinarith [sq_nonneg ((1 + γd) * pNorm p e - pNorm p (ξ ω))]
      rw [hsmul, mul_pow]
      nlinarith [sq_nonneg α]
    have hp1 : 0 ≤ p - 1 := by linarith
    nlinarith
  have hint_m_cross' : Integrable (fun ω ↦
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * m ω i) μ := hint_m_cross.const_mul _
  have hint_r_cross' : Integrable (fun ω ↦
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * r ω i) μ := hint_rem_cross.const_mul _
  have hint_xi' : Integrable (fun ω ↦ 2 * α ^ 2 * (p - 1) * pNorm p (ξ ω) ^ 2) μ :=
    hint_xi_sq.const_mul _
  have hint_x1 : Integrable (fun ω ↦
      (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (x ω - xstar) ^ 2) μ :=
    hint_x.const_mul _
  have hint_d1 : Integrable (fun ω ↦
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i)) μ :=
    hint_drift.const_mul _
  have h1 : ∫ ω, pNorm p (x ω + α • (g (x ω) (z ω) - x ω) - xstar) ^ 2 ∂μ ≤
      ∫ ω, ((1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (x ω - xstar) ^ 2 +
        2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i) +
        2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * m ω i +
        2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * r ω i) +
        2 * α ^ 2 * (p - 1) * pNorm p (ξ ω) ^ 2 ∂μ :=
    integral_mono hint_x' ((((hint_x1.add hint_d1).add hint_m_cross').add hint_r_cross').add
      hint_xi') hpt
  have hint_xd : Integrable (fun ω ↦
      (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (x ω - xstar) ^ 2 +
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i)) μ :=
    hint_x1.add hint_d1
  have hint_xdm : Integrable (fun ω ↦
      (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (x ω - xstar) ^ 2 +
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i) +
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * m ω i) μ :=
    hint_xd.add hint_m_cross'
  have hint_xdmr : Integrable (fun ω ↦
      (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (x ω - xstar) ^ 2 +
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i) +
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * m ω i +
      2 * α * ∑ i : ι, pNormGrad p (x ω - xstar) i * r ω i) μ :=
    hint_xdm.add hint_r_cross'
  rw [integral_add hint_xdmr hint_xi',
    integral_add hint_xdm hint_r_cross',
    integral_add hint_xd hint_m_cross',
    integral_add hint_x1 hint_d1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at h1
  have hm_orth' : ∫ a, ∑ i : ι, pNormGrad p (x a - xstar) i * m a i ∂μ = 0 := hm_orth
  rw [hm_orth', mul_zero, add_zero] at h1
  have hdrift_int : ∫ ω, ∑ i : ι, pNormGrad p (x ω - xstar) i * (H (x ω) i - x ω i) ∂μ ≤
      (γd - 1) * ∫ ω, pNorm p (x ω - xstar) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hint_drift (hint_x.const_mul _) fun ω ↦
      q_learning_pnorm_one_step_drift_le hp hγ_nn hfix hcon (x ω)
  have hmul_drift := mul_le_mul_of_nonneg_left hdrift_int (show 0 ≤ 2 * α by linarith)
  have hmul_rem : 2 * α * ∫ a, ∑ i : ι, pNormGrad p (x a - xstar) i * r a i ∂μ ≤
      2 * α * (α * (τMix * Cm)) :=
    mul_le_mul_of_nonneg_left hrem_cross_le (show 0 ≤ 2 * α by linarith)
  have hmul_var := mul_le_mul_of_nonneg_left hint_xi_le
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg α)) (by linarith : 0 ≤ p - 1))
  linarith

end MarkovianSA

end OptimizationDynamics.RL
