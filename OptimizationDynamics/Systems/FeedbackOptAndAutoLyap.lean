/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Feedback interconnections, automated Lyapunov checks, and feedback optimization

Formalizes the final three Section 25 entries (`25.19`–`25.21`, closing Section 25) on arbitrary
complete real Hilbert spaces `H, H₁, H₂, U` (zero avoidable finite-dimensionality caps):

- **`25.19` Feedback interconnection of optimization algorithms (`[khalil2002]`, `[lessard2016]`)**:
  - `opt_algorithm_cascade_small_gain_stability`: small-gain condition
    `‖B₁‖ * ‖B₂‖ < (1 - γ₁) * (1 - γ₂)` yields an explicit Lyapunov weight `w > 0` and contraction
    rate `ρ ∈ (0, 1)` certifying global linear convergence of coupled optimization algorithms.
  - `primal_dual_saddle_feedback_dissipation`: continuous-time primal-dual flow as a passive
    negative feedback interconnection with exact energy dissipation and uniform exponential decay.
  - `opt_algorithm_dissipative_loop_stability`: discrete-time additive storage stability for
    dissipative optimization blocks coupled with passive oracles.
- **`25.20` Automated Lyapunov certificate verification (`[boyd2004]`, `[rantzer1996]`)**:
  - `auto_lyapunov_discrete_certificate_check`: soundness of residual-tolerant discrete-time
    Lyapunov certificates (`ρ² + δ / c < 1`).
  - `auto_lyapunov_continuous_perturbation_cert`: soundness of perturbed continuous-time Lyapunov
    certificates under operator errors `‖A - Â‖ ≤ Δ_A`, `‖P - P̂‖ ≤ Δ_P`.
  - `auto_lyapunov_symmetric_diag_dom_cert`: Gershgorin / strict diagonal dominance positive-
    definiteness and spectral-bound checker for finite symmetric matrices
    `Matrix (Fin n) (Fin n) ℝ`.
- **`25.21` Feedback optimization of physical systems (`[khalil2002]`, `[lessard2016]`)**:
  - `feedback_opt_plant_controller_exponential_stability`: composite-Lyapunov singular-perturbation
    stability for an exponentially stable physical plant coupled with online gradient feedback.
  - `feedback_opt_steady_state_tracking_bound`: explicit `O(D²)` steady-state tracking envelope
    under bounded exogenous drift.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace BigOperators Matrix

namespace OptimizationDynamics.Systems

variable {H H₁ H₂ U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma selfAdjoint_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsSelfAdjoint P) (x y : E) :
    ⟪x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
  have := ContinuousLinearMap.adjoint_inner_right P x y
  rw [show P.adjoint = P from hP] at this
  exact this

private lemma hasDerivAt_quad_form_fb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsSelfAdjoint P)
    {x : ℝ → E} {v : E} {s : ℝ} (hxd : HasDerivAt x v s) :
    HasDerivAt (fun r ↦ ⟪x r, P (x r)⟫_ℝ) (2 * ⟪P (x s), v⟫_ℝ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hxd ⊢
  have hcont : Tendsto (fun t : ℝ ↦ P (x (s + t))) (𝓝[≠] 0) (𝓝 (P (x s))) := by
    have hx_cont : ContinuousAt x s := (hasDerivAt_iff_tendsto_slope_zero.mpr hxd).continuousAt
    have hadd : Tendsto (fun t : ℝ ↦ s + t) (𝓝[≠] 0) (𝓝 s) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := s)).add hid
    exact (P.continuous.continuousAt.comp hx_cont).tendsto.comp hadd
  have hrew : (fun t : ℝ ↦ t⁻¹ • (⟪x (s + t), P (x (s + t))⟫_ℝ - ⟪x s, P (x s)⟫_ℝ)) =
      fun t : ℝ ↦ ⟪t⁻¹ • (x (s + t) - x s), P (x (s + t))⟫_ℝ +
        ⟪P (x s), t⁻¹ • (x (s + t) - x s)⟫_ℝ := by
    funext t
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      selfAdjoint_inner_swap hP (x s) (x (s + t)), selfAdjoint_inner_swap hP (x s) (x s),
      smul_eq_mul]
    ring
  rw [hrew]
  have hlim : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (x (s + t) - x s), P (x (s + t))⟫_ℝ +
        ⟪P (x s), t⁻¹ • (x (s + t) - x s)⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (⟪v, P (x s)⟫_ℝ + ⟪P (x s), v⟫_ℝ)) :=
    (hxd.inner hcont).add (tendsto_const_nhds.inner hxd)
  rwa [real_inner_comm (P (x s)) v, ← two_mul] at hlim

private lemma hasDerivAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ℝ → E} {z₀ v : E} {s : ℝ} (hz : HasDerivAt z v s) :
    HasDerivAt (fun r ↦ ‖z r - z₀‖ ^ 2) (2 * ⟪z s - z₀, v⟫_ℝ) s := by
  have hsub : HasDerivAt (fun r ↦ z r - z₀) v s := hz.sub_const z₀
  have hcont : Tendsto (fun h : ℝ ↦ z (s + h) - z₀) (𝓝[≠] 0) (𝓝 (z s - z₀)) := by
    have hc : ContinuousAt (fun r ↦ z r - z₀) s := hsub.continuousAt
    have hadd : Tendsto (fun h : ℝ ↦ s + h) (𝓝[≠] 0) (𝓝 s) := by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := s)).add hid
    exact hc.tendsto.comp hadd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hsub ⊢
  have hrew : (fun h : ℝ ↦ h⁻¹ • (‖z (s + h) - z₀‖ ^ 2 - ‖z s - z₀‖ ^ 2)) =
      fun h : ℝ ↦ ⟪h⁻¹ • ((z (s + h) - z₀) - (z s - z₀)), z (s + h) - z₀⟫_ℝ +
        ⟪z s - z₀, h⁻¹ • ((z (s + h) - z₀) - (z s - z₀))⟫_ℝ := by
    funext h
    have halg (a b : E) : ⟪a - b, a⟫_ℝ + ⟪b, a - b⟫_ℝ = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm a b]
      ring
    rw [real_inner_smul_left, real_inner_smul_right, smul_eq_mul, ← mul_add, halg]
  rw [hrew]
  have hlim : Tendsto (fun h : ℝ ↦
        ⟪h⁻¹ • ((z (s + h) - z₀) - (z s - z₀)), z (s + h) - z₀⟫_ℝ +
          ⟪z s - z₀, h⁻¹ • ((z (s + h) - z₀) - (z s - z₀))⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (⟪v, z s - z₀⟫_ℝ + ⟪z s - z₀, v⟫_ℝ)) :=
    (hsub.inner hcont).add (tendsto_const_nhds.inner hsub)
  rwa [real_inner_comm (z s - z₀) v, ← two_mul] at hlim

/-! ### `25.19` Feedback interconnection of optimization algorithms -/

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Small-gain feedback interconnection of optimization algorithms (`25.19`,
`[lessard2016]`).**
Consider two coupled iterative optimization algorithms on arbitrary real normed spaces `H₁, H₂`:
`x_{k+1} = T₁ (x_k) + B₁ (y_k - y*)`, `y_{k+1} = T₂ (y_k) + B₂ (x_k - x*)`,
where `T₁` is a `γ₁`-contraction around `x*`, `T₂` is a `γ₂`-contraction around `y*`
(`0 ≤ γ₁ < 1`, `0 ≤ γ₂ < 1`), and the coupling operators satisfy the small-gain condition
`‖B₁‖ * ‖B₂‖ < (1 - γ₁) * (1 - γ₂)`.
Then there exist an explicit positive weight `w > 0` and contraction rate `ρ ∈ (0, 1)` such that
`‖x_k - x*‖ + w * ‖y_k - y*‖ ≤ ρ^k * (‖x_0 - x*‖ + w * ‖y_0 - y*‖)` for all `k : ℕ`.
This differs from `[lessard2016]` by operating on arbitrary real normed spaces `H₁, H₂`. -/
@[main_result, cite lessard2016 "Section 2 (Feedback interconnection of optimization algorithms)"
    (relation := adapted)]
theorem opt_algorithm_cascade_small_gain_stability
    {T₁ : H₁ → H₁} {T₂ : H₂ → H₂} (B₁ : H₂ →L[ℝ] H₁) (B₂ : H₁ →L[ℝ] H₂)
    {xStar : H₁} {yStar : H₂} {γ₁ γ₂ : ℝ}
    (_hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ < 1) (_hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ < 1)
    (hT₁ : ∀ x : H₁, ‖T₁ x - xStar‖ ≤ γ₁ * ‖x - xStar‖)
    (hT₂ : ∀ y : H₂, ‖T₂ y - yStar‖ ≤ γ₂ * ‖y - yStar‖)
    (hsmall : ‖B₁‖ * ‖B₂‖ < (1 - γ₁) * (1 - γ₂))
    {x : ℕ → H₁} {y : ℕ → H₂}
    (hx : ∀ k : ℕ, x (k + 1) = T₁ (x k) + B₁ (y k - yStar))
    (hy : ∀ k : ℕ, y (k + 1) = T₂ (y k) + B₂ (x k - xStar)) :
    ∃ (ρ w : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < w ∧
      ∀ k : ℕ, ‖x k - xStar‖ + w * ‖y k - yStar‖ ≤
        ρ ^ k * (‖x 0 - xStar‖ + w * ‖y 0 - yStar‖) := by
  have hg1 : 0 < 1 - γ₁ := by linarith
  have hg2 : 0 < 1 - γ₂ := by linarith
  have hB1 : 0 ≤ ‖B₁‖ := norm_nonneg B₁
  have hB2 : 0 ≤ ‖B₂‖ := norm_nonneg B₂
  have hw_ex : ∃ w : ℝ, 0 < w ∧ γ₁ + w * ‖B₂‖ < 1 ∧ γ₂ + ‖B₁‖ / w < 1 := by
    by_cases hB20 : ‖B₂‖ = 0
    · let w : ℝ := ‖B₁‖ / (1 - γ₂) + 1
      have hw0 : 0 < w := by positivity
      refine ⟨w, hw0, by rw [hB20]; linarith, ?_⟩
      have h1 : ‖B₁‖ / w < 1 - γ₂ := by
        rw [div_lt_iff₀ hw0]
        dsimp only [w]
        rw [mul_add, mul_one, mul_div_cancel₀ _ hg2.ne']
        linarith
      linarith
    · have hB2_pos : 0 < ‖B₂‖ := lt_of_le_of_ne hB2 (Ne.symm hB20)
      have hlt_int : ‖B₁‖ / (1 - γ₂) < (1 - γ₁) / ‖B₂‖ := by
        rw [div_lt_div_iff₀ hg2 hB2_pos]; exact hsmall
      let w : ℝ := (‖B₁‖ / (1 - γ₂) + (1 - γ₁) / ‖B₂‖) / 2
      have hw0 : 0 < w := by
        have : 0 ≤ ‖B₁‖ / (1 - γ₂) := div_nonneg hB1 hg2.le
        have : 0 < (1 - γ₁) / ‖B₂‖ := div_pos hg1 hB2_pos
        dsimp only [w]; linarith
      have hlo : ‖B₁‖ / (1 - γ₂) < w := by dsimp [w]; linarith
      have hhi : w < (1 - γ₁) / ‖B₂‖ := by dsimp [w]; linarith
      refine ⟨w, hw0, ?_, ?_⟩
      · have := (lt_div_iff₀ hB2_pos).mp hhi; linarith
      · have := (div_lt_iff₀ hg2).mp hlo
        have : ‖B₁‖ / w < 1 - γ₂ := (div_lt_iff₀ hw0).mpr (by linarith)
        linarith
  obtain ⟨w, hw0, hr₁_lt, hr₂_lt⟩ := hw_ex
  let r₁ : ℝ := γ₁ + w * ‖B₂‖
  let r₂ : ℝ := γ₂ + ‖B₁‖ / w
  let ρ : ℝ := max (max r₁ r₂) (1 / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (max_lt hr₁_lt hr₂_lt) (by norm_num)
  refine ⟨ρ, w, hρ0, hρ1, hw0, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_bd : ‖x (k + 1) - xStar‖ ≤ γ₁ * ‖x k - xStar‖ + ‖B₁‖ * ‖y k - yStar‖ := by
      rw [hx k, show T₁ (x k) + B₁ (y k - yStar) - xStar =
        (T₁ (x k) - xStar) + B₁ (y k - yStar) by abel]
      exact (norm_add_le _ _).trans (add_le_add (hT₁ _) (B₁.le_opNorm _))
    have hy_bd : ‖y (k + 1) - yStar‖ ≤ γ₂ * ‖y k - yStar‖ + ‖B₂‖ * ‖x k - xStar‖ := by
      rw [hy k, show T₂ (y k) + B₂ (x k - xStar) - yStar =
        (T₂ (y k) - yStar) + B₂ (x k - xStar) by abel]
      exact (norm_add_le _ _).trans (add_le_add (hT₂ _) (B₂.le_opNorm _))
    have hstep : ‖x (k + 1) - xStar‖ + w * ‖y (k + 1) - yStar‖ ≤
        ρ * (‖x k - xStar‖ + w * ‖y k - yStar‖) := by
      have hc1 : r₁ ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
      have hc2 : r₂ ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
      have hc2' : w * γ₂ + ‖B₁‖ ≤ ρ * w := by
        have := mul_le_mul_of_nonneg_right hc2 hw0.le
        dsimp only [r₂] at this
        rw [add_mul, div_mul_cancel₀ _ hw0.ne'] at this
        linarith
      nlinarith [norm_nonneg (x k - xStar), norm_nonneg (y k - yStar)]
    calc ‖x (k + 1) - xStar‖ + w * ‖y (k + 1) - yStar‖
        ≤ ρ * (‖x k - xStar‖ + w * ‖y k - yStar‖) := hstep
      _ ≤ ρ * (ρ ^ k * (‖x 0 - xStar‖ + w * ‖y 0 - yStar‖)) :=
          mul_le_mul_of_nonneg_left ih hρ0.le
      _ = ρ ^ (k + 1) * (‖x 0 - xStar‖ + w * ‖y 0 - yStar‖) := by rw [pow_succ']; ring

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Primal-dual saddle flow as a passive negative feedback interconnection (`25.19`,
`[khalil2002]`).**
Consider the continuous-time primal-dual gradient flow
`x'(t) = -(g₁(x t) + M (y t - y*))`, `y'(t) = -(g₂(y t) - M† (x t - x*))`
on arbitrary complete real Hilbert spaces `H₁, H₂`, where `g₁, g₂` are `μ₁, μ₂`-strongly monotone
(`μ₁, μ₂ ≥ 0`, `g₁ x* = 0`, `g₂ y* = 0`) and `M : H₂ →L[ℝ] H₁` is any bounded coupling operator.
The skew-symmetric coupling cancels identically in the composite energy
`E(t) = ‖x t - x*‖² + ‖y t - y*‖²`, yielding exact dissipation
`E'(t) ≤ -2 * min μ₁ μ₂ * E(t)` and uniform exponential decay
`‖x t - x*‖² + ‖y t - y*‖² ≤ exp (-2 * min μ₁ μ₂ * t) * (‖x 0 - x*‖² + ‖y 0 - y*‖²)` for `t ≥ 0`.
This differs from `[khalil2002]` by operating on arbitrary complete real Hilbert spaces `H₁, H₂`. -/
@[main_result, cite khalil2002 "Theorem 6.1 (Feedback interconnection of passive systems)"
    (relation := adapted)]
theorem primal_dual_saddle_feedback_dissipation
    {g₁ : H₁ → H₁} {g₂ : H₂ → H₂} (M : H₂ →L[ℝ] H₁) (Mt : H₁ →L[ℝ] H₂)
    (hskew : ∀ (x : H₁) (y : H₂), ⟪x, M y⟫_ℝ = ⟪Mt x, y⟫_ℝ)
    {xStar : H₁} {yStar : H₂} {μ₁ μ₂ : ℝ}
    (_hμ₁ : 0 ≤ μ₁) (_hμ₂ : 0 ≤ μ₂)
    (hm₁ : ∀ x : H₁, μ₁ * ‖x - xStar‖ ^ 2 ≤ ⟪x - xStar, g₁ x⟫_ℝ)
    (hm₂ : ∀ y : H₂, μ₂ * ‖y - yStar‖ ^ 2 ≤ ⟪y - yStar, g₂ y⟫_ℝ)
    {x : ℝ → H₁} {y : ℝ → H₂}
    (hxd : ∀ t : ℝ, HasDerivAt x (-(g₁ (x t) + M (y t - yStar))) t)
    (hyd : ∀ t : ℝ, HasDerivAt y (-(g₂ (y t) - Mt (x t - xStar))) t) :
    let α : ℝ := min μ₁ μ₂
    ∀ t ≥ 0,
      ‖x t - xStar‖ ^ 2 + ‖y t - yStar‖ ^ 2 ≤
        Real.exp (-2 * α * t) * (‖x 0 - xStar‖ ^ 2 + ‖y 0 - yStar‖ ^ 2) := by
  intro α t ht
  let E : ℝ → ℝ := fun s ↦ ‖x s - xStar‖ ^ 2 + ‖y s - yStar‖ ^ 2
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * E s
  have hEd (s : ℝ) : HasDerivAt E
      (2 * ⟪x s - xStar, -(g₁ (x s) + M (y s - yStar))⟫_ℝ +
        2 * ⟪y s - yStar, -(g₂ (y s) - Mt (x s - xStar))⟫_ℝ) s :=
    (hasDerivAt_norm_sub_sq (hxd s)).add (hasDerivAt_norm_sub_sq (hyd s))
  have hEle (s : ℝ) :
      2 * ⟪x s - xStar, -(g₁ (x s) + M (y s - yStar))⟫_ℝ +
        2 * ⟪y s - yStar, -(g₂ (y s) - Mt (x s - xStar))⟫_ℝ ≤ -2 * α * E s := by
    have hcanc : ⟪x s - xStar, M (y s - yStar)⟫_ℝ = ⟪y s - yStar, Mt (x s - xStar)⟫_ℝ := by
      rw [hskew, real_inner_comm]
    rw [inner_neg_right, inner_neg_right, inner_add_right, inner_sub_right, hcanc]
    have h1 := hm₁ (x s)
    have h2 := hm₂ (y s)
    have ha1 : α ≤ μ₁ := min_le_left _ _
    have ha2 : α ≤ μ₂ := min_le_right _ _
    dsimp only [E]
    nlinarith [sq_nonneg ‖x s - xStar‖, sq_nonneg ‖y s - yStar‖]
  have hgd (s : ℝ) : deriv g s ≤ 0 := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * α * r))
        (2 * α * Real.exp (2 * α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * α)).exp
    have hd : HasDerivAt g
        (2 * α * Real.exp (2 * α * s) * E s +
          Real.exp (2 * α * s) * (2 * ⟪x s - xStar, -(g₁ (x s) + M (y s - yStar))⟫_ℝ +
            2 * ⟪y s - yStar, -(g₂ (y s) - Mt (x s - xStar))⟫_ℝ)) s :=
      he.mul (hEd s)
    rw [hd.deriv]
    nlinarith [hEle s, Real.exp_pos (2 * α * s)]
  have hg_diff : Differentiable ℝ g := fun s ↦ by
    have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * α * r)) s := by fun_prop
    exact he.mul (hEd s).differentiableAt
  have hg_le : g t ≤ g 0 := antitone_of_deriv_nonpos hg_diff hgd ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-2 * α * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -2 * α * t + 2 * α * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul

omit [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] in
/-- **Discrete-time dissipative feedback loop stability (`25.19`, `[khalil2002]`).**
Consider a discrete-time optimization algorithm block with nonnegative storage `V₁ : H₁ → ℝ`
(`c₁ ‖x‖² ≤ V₁ x`) coupled in negative feedback (`u_k = -y_k`, `v_k = x_k`) with a strictly passive
oracle block having nonnegative storage `V₂ : H₂ → ℝ` (`c₂ ‖ξ‖² ≤ V₂ ξ`).
If `V₁(x_{k+1}) - V₁(x_k) ≤ ⟪u_k, y_k⟫ - ε₁ ‖x_k‖²` and
`V₂(ξ_{k+1}) - V₂(ξ_k) ≤ ⟪v_k, w_k⟫ - ε₂ ‖ξ_k‖²`
with `w_k = -u_k` and `v_k = y_k` (so `⟪u_k, y_k⟫ + ⟪v_k, w_k⟫ = 0`), then the composite storage
`V₁ + V₂` satisfies exact finite-horizon dissipation, uniform boundedness, and summability:
`ε₁ ∑_{k < N} ‖x_k‖² + ε₂ ∑_{k < N} ‖ξ_k‖² ≤ V₁(x_0) + V₂(ξ_0)`.
This differs from `[khalil2002]` by operating on arbitrary real inner product spaces `H₁, H₂`. -/
@[main_result, cite khalil2002 "Theorem 6.1 (Discrete dissipative feedback loop)"
    (relation := adapted)]
theorem opt_algorithm_dissipative_loop_stability
    {V₁ : H₁ → ℝ} {V₂ : H₂ → ℝ} {U₀ : Type*} [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀]
    {x : ℕ → H₁} {ξ : ℕ → H₂} {u y : ℕ → U₀} {c₁ c₂ ε₁ ε₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hcoer₁ : ∀ v : H₁, c₁ * ‖v‖ ^ 2 ≤ V₁ v)
    (hcoer₂ : ∀ v : H₂, c₂ * ‖v‖ ^ 2 ≤ V₂ v)
    (hd₁ : ∀ k : ℕ, V₁ (x (k + 1)) - V₁ (x k) ≤ ⟪u k, y k⟫_ℝ - ε₁ * ‖x k‖ ^ 2)
    (hd₂ : ∀ k : ℕ, V₂ (ξ (k + 1)) - V₂ (ξ k) ≤ ⟪y k, -u k⟫_ℝ - ε₂ * ‖ξ k‖ ^ 2) :
    ∀ N : ℕ,
      ε₁ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 + ε₂ * ∑ k ∈ Finset.range N, ‖ξ k‖ ^ 2 ≤
        V₁ (x 0) + V₂ (ξ 0) ∧
      c₁ * ‖x N‖ ^ 2 + c₂ * ‖ξ N‖ ^ 2 ≤ V₁ (x 0) + V₂ (ξ 0) := by
  have hsum (N : ℕ) :
      V₁ (x N) + V₂ (ξ N) +
        (ε₁ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 + ε₂ * ∑ k ∈ Finset.range N, ‖ξ k‖ ^ 2) ≤
      V₁ (x 0) + V₂ (ξ 0) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      have h1 := hd₁ N
      have h2 := hd₂ N
      have hcanc : ⟪u N, y N⟫_ℝ + ⟪y N, -u N⟫_ℝ = 0 := by
        rw [inner_neg_right, real_inner_comm (u N) (y N)]; ring
      linarith
  intro N
  have hV1 : 0 ≤ V₁ (x N) := (by positivity : 0 ≤ c₁ * ‖x N‖ ^ 2).trans (hcoer₁ _)
  have hV2 : 0 ≤ V₂ (ξ N) := (by positivity : 0 ≤ c₂ * ‖ξ N‖ ^ 2).trans (hcoer₂ _)
  have hs1 : 0 ≤ ε₁ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 :=
    mul_nonneg hε₁.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hs2 : 0 ≤ ε₂ * ∑ k ∈ Finset.range N, ‖ξ k‖ ^ 2 :=
    mul_nonneg hε₂.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨by linarith [hsum N], by linarith [hsum N, hcoer₁ (x N), hcoer₂ (ξ N)]⟩

/-! ### `25.20` Automated Lyapunov certificate verification -/

omit [CompleteSpace H] in
/-- **Residual-tolerant discrete-time Lyapunov certificate soundness (`25.20`, `[boyd2004]`).**
Suppose a numerical solver returns a candidate operator `P : H →L[ℝ] H` on an arbitrary real
inner product space `H` satisfying `c ‖x‖² ≤ ⟪x, P x⟫ ≤ M ‖x‖²` (`0 < c`, `0 ≤ M`) and the
approximate contraction inequality `⟪A x, P (A x)⟫ - ρ² ⟪x, P x⟫ ≤ δ ‖x‖²` with residual `δ ≥ 0`.
If `ρ² + δ / c < 1`, then the true discrete-time system `x_{k+1} = A x_k` is rigorously certified
exponentially stable at rate `r = √(ρ² + δ / c) < 1`:
`‖x k‖ ≤ √(M / c) * r^k * ‖x 0‖` for all `k : ℕ`.
This differs from `[boyd2004]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite boyd2004 "Section 4.6 (Automated Lyapunov certificate verification)"
    (relation := adapted)]
theorem auto_lyapunov_discrete_certificate_check (A P : H →L[ℝ] H)
    {c M ρ δ : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (_hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hmargin : ρ ^ 2 + δ / c < 1)
    (hlo : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ)
    (hhi : ∀ x : H, ⟪x, P x⟫_ℝ ≤ M * ‖x‖ ^ 2)
    (hres : ∀ x : H, ⟪A x, P (A x)⟫_ℝ - ρ ^ 2 * ⟪x, P x⟫_ℝ ≤ δ * ‖x‖ ^ 2)
    {x : ℕ → H} (hstep : ∀ k : ℕ, x (k + 1) = A (x k)) :
    let r : ℝ := Real.sqrt (ρ ^ 2 + δ / c)
    0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ‖x k‖ ≤ Real.sqrt (M / c) * r ^ k * ‖x 0‖ := by
  intro r
  have hr2_nn : 0 ≤ ρ ^ 2 + δ / c := by positivity
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hmargin)
  have hr2_eq : r ^ 2 = ρ ^ 2 + δ / c := Real.sq_sqrt hr2_nn
  have hiter (k : ℕ) : ⟪x k, P (x k)⟫_ℝ ≤ (ρ ^ 2 + δ / c) ^ k * ⟪x 0, P (x 0)⟫_ℝ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      have h1 := hres (x k)
      have h2 : δ * ‖x k‖ ^ 2 ≤ (δ / c) * ⟪x k, P (x k)⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left (hlo (x k)) (div_nonneg hδ hc.le)
        have heq : δ / c * (c * ‖x k‖ ^ 2) = δ * ‖x k‖ ^ 2 := by field_simp [hc.ne']
        linarith
      have hdec : ⟪A (x k), P (A (x k))⟫_ℝ ≤ (ρ ^ 2 + δ / c) * ⟪x k, P (x k)⟫_ℝ := by linarith
      calc ⟪A (x k), P (A (x k))⟫_ℝ
          ≤ (ρ ^ 2 + δ / c) * ⟪x k, P (x k)⟫_ℝ := hdec
        _ ≤ (ρ ^ 2 + δ / c) * ((ρ ^ 2 + δ / c) ^ k * ⟪x 0, P (x 0)⟫_ℝ) :=
            mul_le_mul_of_nonneg_left ih hr2_nn
        _ = (ρ ^ 2 + δ / c) ^ (k + 1) * ⟪x 0, P (x 0)⟫_ℝ := by rw [pow_succ']; ring
  refine ⟨hr0, hr1, fun k ↦ ?_⟩
  have hsq : ‖x k‖ ^ 2 ≤ (M / c) * (r ^ k) ^ 2 * ‖x 0‖ ^ 2 := by
    have hpow : (r ^ k) ^ 2 = (ρ ^ 2 + δ / c) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, hr2_eq]
    rw [hpow]
    have h1 : c * ‖x k‖ ^ 2 ≤ (ρ ^ 2 + δ / c) ^ k * (M * ‖x 0‖ ^ 2) :=
      (hlo _).trans ((hiter k).trans (mul_le_mul_of_nonneg_left (hhi _) (pow_nonneg hr2_nn k)))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    linarith [show c⁻¹ * ((ρ ^ 2 + δ / c) ^ k * (M * ‖x 0‖ ^ 2)) =
      (M / c) * (ρ ^ 2 + δ / c) ^ k * ‖x 0‖ ^ 2 by ring]
  have hrhs : (Real.sqrt (M / c) * r ^ k * ‖x 0‖) ^ 2 =
      (M / c) * (r ^ k) ^ 2 * ‖x 0‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM hc.le)]
  exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)

/-- **Perturbed continuous-time Lyapunov certificate verification (`25.20`, `[rantzer1996]`).**
Suppose a numerical solver computes approximate operators `Â, P̂ : H →L[ℝ] H` on an arbitrary
complete real Hilbert space `H` with `P, P̂` self-adjoint and operator errors `‖A - Â‖ ≤ Δ_A`,
`‖P - P̂‖ ≤ Δ_P`. If `P̂` satisfies `ĉ ‖x‖² ≤ ⟪x, P̂ x⟫` and `2 ⟪P̂ x, Â x⟫ ≤ -ε̂ ‖x‖²` with
strict margins `c := ĉ - Δ_P > 0` and `ε := ε̂ - 2 * Δ_A * ‖P̂‖ - 2 * Δ_P * ‖A‖ > 0`, then the
**exact** operator `P` certifies exponential stability of the **true** system `x' = A x`:
`‖x t‖ ≤ √(‖P‖ / c) * exp (-(ε / (2 * ‖P‖)) * t) * ‖x 0‖` for all `t ≥ 0`.
This differs from `[rantzer1996]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite rantzer1996 "Theorem 1 (Perturbed Lyapunov certificate soundness)"
    (relation := adapted)]
theorem auto_lyapunov_continuous_perturbation_cert (A Ahat P Phat : H →L[ℝ] H)
    (hP_sa : IsSelfAdjoint P)
    {chat epsHat dA dP : ℝ}
    (hA_err : ‖A - Ahat‖ ≤ dA) (hP_err : ‖P - Phat‖ ≤ dP)
    (hc_pos : 0 < chat - dP) (he_pos : 0 < epsHat - 2 * dA * ‖Phat‖ - 2 * dP * ‖A‖)
    (hcoer_hat : ∀ x : H, chat * ‖x‖ ^ 2 ≤ ⟪x, Phat x⟫_ℝ)
    (hlyap_hat : ∀ x : H, 2 * ⟪Phat x, Ahat x⟫_ℝ ≤ -epsHat * ‖x‖ ^ 2)
    {x : ℝ → H} (hxd : ∀ t : ℝ, HasDerivAt x (A (x t)) t) :
    let c : ℝ := chat - dP
    let ε : ℝ := epsHat - 2 * dA * ‖Phat‖ - 2 * dP * ‖A‖
    ∀ t ≥ 0, ‖x t‖ ≤ Real.sqrt (‖P‖ / c) * Real.exp (-(ε / (2 * ‖P‖)) * t) * ‖x 0‖ := by
  intro c ε t ht
  have hcoer : ∀ v : H, c * ‖v‖ ^ 2 ≤ ⟪v, P v⟫_ℝ := fun v ↦ by
    have hdiff : |⟪v, (P - Phat) v⟫_ℝ| ≤ dP * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        have h1 := ((P - Phat).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hP_err (norm_nonneg v))
        nlinarith [norm_nonneg v])
    have hsub : ⟪v, P v⟫_ℝ - ⟪v, Phat v⟫_ℝ = ⟪v, (P - Phat) v⟫_ℝ := by
      simp [sub_apply, inner_sub_right]
    dsimp only [c]; linarith [(abs_le.mp hdiff).1, hcoer_hat v]
  have hlyap : ∀ v : H, 2 * ⟪P v, A v⟫_ℝ ≤ -ε * ‖v‖ ^ 2 := fun v ↦ by
    have h1 : |⟪Phat v, (A - Ahat) v⟫_ℝ| ≤ dA * ‖Phat‖ * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        have ha := ((A - Ahat).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hA_err (norm_nonneg v))
        have hp := Phat.le_opNorm v
        have hP_nn : 0 ≤ ‖Phat‖ := norm_nonneg Phat
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith [mul_le_mul hp ha (norm_nonneg _) (by positivity)])
    have h2 : |⟪(P - Phat) v, A v⟫_ℝ| ≤ dP * ‖A‖ * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        have hp := ((P - Phat).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hP_err (norm_nonneg v))
        have ha := A.le_opNorm v
        have hA_nn : 0 ≤ ‖A‖ := norm_nonneg A
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        have hdP_nn : 0 ≤ dP := (norm_nonneg _).trans hP_err
        nlinarith [mul_le_mul hp ha (norm_nonneg _) (mul_nonneg hdP_nn hv_nn)])
    have hdecomp : ⟪P v, A v⟫_ℝ =
        ⟪Phat v, Ahat v⟫_ℝ + ⟪Phat v, (A - Ahat) v⟫_ℝ + ⟪(P - Phat) v, A v⟫_ℝ := by
      simp only [sub_apply, inner_sub_left, inner_sub_right]; ring
    dsimp only [ε]
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, hlyap_hat v]
  by_cases hsub : Subsingleton H
  · have : x t = 0 := Subsingleton.elim _ _
    simp [this]
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  have hP_pos : 0 < ‖P‖ := by
    by_contra hle; push Not at hle
    have hP0 : P = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg P))
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h1 := hcoer v
    rw [hP0, zero_apply, inner_zero_right] at h1
    exact not_lt_of_ge h1 (mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  let α : ℝ := ε / (2 * ‖P‖)
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ
  have hV_deriv (s : ℝ) : HasDerivAt (fun r ↦ ⟪x r, P (x r)⟫_ℝ) (2 * ⟪P (x s), A (x s)⟫_ℝ) s :=
    hasDerivAt_quad_form_fb hP_sa (hxd s)
  have hgd (s : ℝ) : deriv g s ≤ 0 := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * α * r))
        (2 * α * Real.exp (2 * α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * α)).exp
    have hd : HasDerivAt g
        (2 * α * Real.exp (2 * α * s) * ⟪x s, P (x s)⟫_ℝ +
          Real.exp (2 * α * s) * (2 * ⟪P (x s), A (x s)⟫_ℝ)) s := he.mul (hV_deriv s)
    rw [hd.deriv]
    have hP_bd : ⟪x s, P (x s)⟫_ℝ ≤ ‖P‖ * ‖x s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        have := mul_le_mul_of_nonneg_left (P.le_opNorm (x s)) (norm_nonneg (x s))
        linarith)
    have hrate : 2 * α * ⟪x s, P (x s)⟫_ℝ ≤ ε * ‖x s‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ 2 * α)
      have heq : 2 * α * (‖P‖ * ‖x s‖ ^ 2) = ε * ‖x s‖ ^ 2 := by dsimp [α]; field_simp [hP_pos.ne']
      linarith
    nlinarith [hlyap (x s), Real.exp_pos (2 * α * s)]
  have hg_diff : Differentiable ℝ g := fun s ↦ by
    have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (2 * α * r)) s := by fun_prop
    exact he.mul (hV_deriv s).differentiableAt
  have hg_le : g t ≤ g 0 := antitone_of_deriv_nonpos hg_diff hgd ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
  have hP0_bd : ⟪x 0, P (x 0)⟫_ℝ ≤ ‖P‖ * ‖x 0‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm (x 0)) (norm_nonneg (x 0))
      linarith)
  have hsq : ‖x t‖ ^ 2 ≤ (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x 0‖ ^ 2 := by
    have h1 : c * ‖x t‖ ^ 2 ≤ Real.exp (-2 * α * t) * (‖P‖ * ‖x 0‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left (hg_le.trans hP0_bd) (Real.exp_pos (-2 * α * t)).le
      rw [← mul_assoc, ← Real.exp_add, show -2 * α * t + 2 * α * t = 0 by ring,
        Real.exp_zero, one_mul] at hmul
      exact (hcoer (x t)).trans hmul
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h2
    linarith [show c⁻¹ * (Real.exp (-2 * α * t) * (‖P‖ * ‖x 0‖ ^ 2)) =
      (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x 0‖ ^ 2 by dsimp only [c]; ring]
  have hrhs : (Real.sqrt (‖P‖ / c) * Real.exp (-α * t) * ‖x 0‖) ^ 2 =
      (‖P‖ / c) * Real.exp (-2 * α * t) * ‖x 0‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc_pos.le), ← Real.exp_nat_mul]
    simp only [c, show (2 : ℕ) * (-α * t) = -2 * α * t by push_cast; ring]
  exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)

omit [CompleteSpace H] in
/-- **Gershgorin / diagonal-dominance automated PSD checker (`25.20`, `[boyd2004]`).**
For any finite real symmetric matrix `P : Matrix (Fin n) (Fin n) ℝ` (`P i j = P j i`), if every
row satisfies the decidable diagonal-dominance margin
`c + ∑ j ∈ Finset.univ.erase i, |P i j| ≤ P i i`, then the quadratic form is uniformly bounded
below by `c * ∑ i, (x i)²` and above by `M * ∑ i, (x i)²` where
`M = max_i (P i i + ∑ j ≠ i, |P i j|)` (assuming `∀ i, P i i + ∑ j ≠ i, |P i j| ≤ M`).
This differs from `[boyd2004]` by giving an elementary AM-GM quadratic verification bound. -/
@[main_result, cite boyd2004 "Section 4.6 (Diagonal dominance certificate check)"
    (relation := adapted)]
theorem auto_lyapunov_symmetric_diag_dom_cert {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j : Fin n, P i j = P j i) {c M : ℝ}
    (hlo : ∀ i : Fin n, c + ∑ j ∈ Finset.univ.erase i, |P i j| ≤ P i i)
    (hhi : ∀ i : Fin n, P i i + ∑ j ∈ Finset.univ.erase i, |P i j| ≤ M)
    (x : Fin n → ℝ) :
    c * ∑ i : Fin n, x i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, P i j * x i * x j ∧
    ∑ i : Fin n, ∑ j : Fin n, P i j * x i * x j ≤ M * ∑ i : Fin n, x i ^ 2 := by
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, P i j * x i * x j =
      (∑ i : Fin n, P i i * x i ^ 2) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, P i j * x i * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring_nf
  have hoff_bd : |∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, P i j * x i * x j| ≤
      ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |P i j|) * x i ^ 2 := by
    have htri : |∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, P i j * x i * x j| ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |P i j| * (x i ^ 2 + x j ^ 2) / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hamgm : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith [abs_nonneg (P i j)]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |P i j| * (x i ^ 2 + x j ^ 2) / 2 =
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |P i j|) * x i ^ 2 := by
      have h1 : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, |P i j| * (x i ^ 2 + x j ^ 2) / 2 =
          (∑ j ∈ Finset.univ.erase i, |P i j| * x i ^ 2 / 2) +
            (∑ j ∈ Finset.univ.erase i, |P i j| * x j ^ 2 / 2) := fun i ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hsym_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |P i j| * x j ^ 2 / 2 =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |P i j| * x i ^ 2 / 2 := by
        have hfill (f : Fin n → Fin n → ℝ) :
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin n, ∑ j : Fin n, (if j = i then 0 else f i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase _ (fun j ↦ if j = i then 0 else f i j) (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ by
            simp [(Finset.ne_of_mem_erase hj)]
        rw [hfill, hfill, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij, hsym j i]
      rw [hsym_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact htri.trans hswap.le
  rw [hsplit]
  have hlo_sum : c * ∑ i : Fin n, x i ^ 2 ≤
      (∑ i : Fin n, P i i * x i ^ 2) -
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |P i j|) * x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [hlo i, sq_nonneg (x i)]
  have hhi_sum :
      (∑ i : Fin n, P i i * x i ^ 2) +
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |P i j|) * x i ^ 2 ≤
      M * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [hhi i, sq_nonneg (x i)]
  exact ⟨by linarith [(abs_le.mp hoff_bd).1], by linarith [(abs_le.mp hoff_bd).2]⟩

/-! ### `25.21` Feedback optimization of physical systems -/

omit [CompleteSpace U] in
/-- **Online feedback optimization of physical systems (`25.21`, `[khalil2002]`).**
Consider an exponentially stable physical plant on an arbitrary complete real Hilbert space `H`
coupled with an online gradient-feedback controller on an arbitrary complete real Hilbert space `U`:
- Plant dynamics: `x'(t) = A (x(t) - x_eq(u(t)))`, where `P : H →L[ℝ] H` is self-adjoint and
  coercive (`c ‖e‖² ≤ ⟪e, P e⟫`) and satisfies `2 ⟪P e, A e⟫ ≤ -ε_p ‖e‖²`.
- Steady-state map `x_eq : U → H` with Lipschitz derivative `‖x_eq'(t)‖ ≤ L_x ‖u'(t)‖`.
- Controller: `u'(t) = -η • g(u(t), x(t))`, where `∇Φ(u) = g(u, x_eq(u))` is `μ`-strongly monotone
  and `L`-Lipschitz (`0 < μ`, `∇Φ(u*) = 0`), and measurement error obeys
  `‖g(u, x) - g(u, x_eq(u))‖ ≤ L_e ‖x - x_eq(u)‖`.
For any small enough controller gain `η > 0` satisfying the explicit singular-perturbation
condition `η * ((2 * ‖P‖ * Lx * L + 2 * Le) ^ 2 + 4 * ‖P‖ * Lx * Le * μ) < 2 * εp * μ`,
the composite Lyapunov function `W(t) = ⟪e_p(t), P e_p(t)⟫ + ‖u(t) - u*‖²` decays exponentially,
certifying **joint** convergence of both plant state `x(t) → x_eq(u*)` and control input
`u(t) → u*`.
This differs from `[khalil2002]` by operating on arbitrary complete real Hilbert spaces `H, U`. -/
@[main_result, cite khalil2002 "Theorem 11.4 (Singular perturbation composite stability)"
    (relation := adapted)]
theorem feedback_opt_plant_controller_exponential_stability
    (A P : H →L[ℝ] H) (hP_sa : IsSelfAdjoint P)
    {c εp μ L Lx Le η : ℝ}
    (_hc : 0 < c) (_hεp : 0 < εp) (hμ : 0 < μ) (_hL : 0 < L)
    (hLx : 0 ≤ Lx) (hLe : 0 ≤ Le) (hη : 0 < η)
    (_hcoer : ∀ e : H, c * ‖e‖ ^ 2 ≤ ⟪e, P e⟫_ℝ)
    (hplant : ∀ e : H, 2 * ⟪P e, A e⟫_ℝ ≤ -εp * ‖e‖ ^ 2)
    {x_eq : U → H} {g : U → H → U} {uStar : U}
    (hmono : ∀ u : U, μ * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, g u (x_eq u)⟫_ℝ)
    (hlip_g : ∀ u : U, ‖g u (x_eq u)‖ ≤ L * ‖u - uStar‖)
    (hmeas : ∀ (u : U) (x : H), ‖g u x - g u (x_eq u)‖ ≤ Le * ‖x - x_eq u‖)
    (hgain : η * ((2 * ‖P‖ * Lx * L + 2 * Le) ^ 2 + 4 * ‖P‖ * Lx * Le * μ) < 2 * εp * μ)
    {x : ℝ → H} {u : ℝ → U} {dx_eq : ℝ → H}
    (hxd : ∀ t : ℝ, HasDerivAt x (A (x t - x_eq (u t))) t)
    (hud : ∀ t : ℝ, HasDerivAt u ((-η) • g (u t) (x t)) t)
    (hxeq_d : ∀ t : ℝ, HasDerivAt (fun s ↦ x_eq (u s)) (dx_eq t) t)
    (hxeq_bd : ∀ t : ℝ, ‖dx_eq t‖ ≤ Lx * ‖(-η) • g (u t) (x t)‖) :
    ∃ (w α : ℝ), 0 < w ∧ 0 < α ∧
      ∀ t ≥ 0,
        ⟪x t - x_eq (u t), P (x t - x_eq (u t))⟫_ℝ + w * ‖u t - uStar‖ ^ 2 ≤
          Real.exp (-α * t) *
            (⟪x 0 - x_eq (u 0), P (x 0 - x_eq (u 0))⟫_ℝ + w * ‖u 0 - uStar‖ ^ 2) := by
  let a11 : ℝ := εp - η * (2 * ‖P‖ * Lx * Le)
  have ha11_pos : 0 < a11 := by
    dsimp only [a11]
    have hsq_nn : 0 ≤ η * (2 * ‖P‖ * Lx * L + 2 * Le) ^ 2 := by positivity
    have hmul : 2 * μ * (η * (2 * ‖P‖ * Lx * Le)) < 2 * μ * εp := by linarith
    have := lt_of_mul_lt_mul_left hmul (by positivity : 0 ≤ 2 * μ)
    linarith
  let c12 : ℝ := η * (2 * ‖P‖ * Lx * L)
  let w : ℝ := 1
  have hw0 : 0 < w := one_pos
  let W : ℝ → ℝ := fun s ↦ ⟪x s - x_eq (u s), P (x s - x_eq (u s))⟫_ℝ + w * ‖u s - uStar‖ ^ 2
  have hP_bd (e : H) : ⟪e, P e⟫_ℝ ≤ ‖P‖ * ‖e‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm e) (norm_nonneg e); linarith)
  let d1 : ℝ := a11 / 2
  let d2 : ℝ := w * η * μ
  have hd1_pos : 0 < d1 := by positivity
  have hd2_pos : 0 < d2 := by positivity
  have hcross_amgm (ep eu : ℝ) :
      (c12 + 2 * w * η * Le) * ep * eu ≤ d1 * ep ^ 2 + d2 * eu ^ 2 := by
    have hdisc : (c12 + 2 * w * η * Le) ^ 2 ≤ 4 * d1 * d2 := by
      have h1 : η * (2 * ‖P‖ * Lx * L + 2 * Le) ^ 2 < 2 * a11 * μ := by
        dsimp only [a11]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1.le hη.le
      have hl : η * (η * (2 * ‖P‖ * Lx * L + 2 * Le) ^ 2) = (c12 + 2 * w * η * Le) ^ 2 := by
        dsimp only [c12, w]; ring
      have hr : η * (2 * a11 * μ) = 4 * d1 * d2 := by
        dsimp only [d1, d2, w]; ring
      linarith
    have hsq1 : (c12 + 2 * w * η * Le) ^ 2 ≤ (2 * Real.sqrt d1 * Real.sqrt d2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd1_pos.le, Real.sq_sqrt hd2_pos.le]
      linarith
    have habs_c : c12 + 2 * w * η * Le ≤ 2 * Real.sqrt d1 * Real.sqrt d2 :=
      le_of_sq_le_sq hsq1 (by positivity)
    have ham := sq_nonneg (Real.sqrt d1 * ep - Real.sqrt d2 * eu)
    have hsq_eq : (Real.sqrt d1 * ep - Real.sqrt d2 * eu) ^ 2 =
        d1 * ep ^ 2 - 2 * Real.sqrt d1 * Real.sqrt d2 * ep * eu + d2 * eu ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hd1_pos.le, Real.sq_sqrt hd2_pos.le]; ring
    have hc_nn : 0 ≤ c12 + 2 * w * η * Le := by positivity
    by_cases hprod : 0 ≤ ep * eu
    · nlinarith [mul_le_mul_of_nonneg_right habs_c hprod]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc_nn (le_of_not_ge hprod)]
  let α : ℝ := min (d1 / (‖P‖ + 1)) (η * μ)
  have hα0 : 0 < α := lt_min (div_pos hd1_pos (by positivity)) (mul_pos hη hμ)
  refine ⟨w, α, hw0, hα0, fun t ht ↦ ?_⟩
  let gfn : ℝ → ℝ := fun s ↦ Real.exp (α * s) * W s
  have hWd (s : ℝ) : HasDerivAt W
      (2 * ⟪P (x s - x_eq (u s)), A (x s - x_eq (u s)) - dx_eq s⟫_ℝ +
        w * (2 * ⟪u s - uStar, (-η) • g (u s) (x s)⟫_ℝ)) s :=
    (hasDerivAt_quad_form_fb hP_sa ((hxd s).sub (hxeq_d s))).add
      ((hasDerivAt_norm_sub_sq (hud s)).const_mul w)
  have hWle (s : ℝ) :
      2 * ⟪P (x s - x_eq (u s)), A (x s - x_eq (u s)) - dx_eq s⟫_ℝ +
        w * (2 * ⟪u s - uStar, (-η) • g (u s) (x s)⟫_ℝ) ≤ -α * W s := by
    let ep : H := x s - x_eq (u s)
    let eu : U := u s - uStar
    have hgn : ‖g (u s) (x s)‖ ≤ Le * ‖ep‖ + L * ‖eu‖ := by
      have h1 : ‖g (u s) (x s)‖ ≤ ‖g (u s) (x s) - g (u s) (x_eq (u s))‖ +
          ‖g (u s) (x_eq (u s))‖ := by
        simpa using norm_add_le (g (u s) (x s) - g (u s) (x_eq (u s))) (g (u s) (x_eq (u s)))
      exact h1.trans (add_le_add (hmeas (u s) (x s)) (hlip_g (u s)))
    have hdx_bd : ‖dx_eq s‖ ≤ η * Lx * (Le * ‖ep‖ + L * ‖eu‖) := by
      have h1 := hxeq_bd s
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη] at h1
      have h2 := mul_le_mul_of_nonneg_left hgn (mul_nonneg hη.le hLx)
      linarith
    have hplant_term : 2 * ⟪P ep, A ep - dx_eq s⟫_ℝ ≤
        -a11 * ‖ep‖ ^ 2 + c12 * ‖ep‖ * ‖eu‖ := by
      rw [inner_sub_right]
      have h1 := hplant ep
      have h2 : -⟪P ep, dx_eq s⟫_ℝ ≤ ‖P‖ * ‖ep‖ * ‖dx_eq s‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (P.le_opNorm ep) (norm_nonneg _)))
      have h3 := mul_le_mul_of_nonneg_left hdx_bd (mul_nonneg (norm_nonneg P) (norm_nonneg ep))
      dsimp only [a11, c12]
      linarith
    have hctrl_term : 2 * ⟪eu, (-η) • g (u s) (x s)⟫_ℝ ≤
        -2 * η * μ * ‖eu‖ ^ 2 + 2 * η * Le * ‖ep‖ * ‖eu‖ := by
      rw [real_inner_smul_right, show g (u s) (x s) =
        g (u s) (x_eq (u s)) + (g (u s) (x s) - g (u s) (x_eq (u s))) by abel,
        inner_add_right]
      have h1 := hmono (u s)
      have h2 : -⟪eu, g (u s) (x s) - g (u s) (x_eq (u s))⟫_ℝ ≤ Le * ‖ep‖ * ‖eu‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (by nlinarith [hmeas (u s) (x s), norm_nonneg eu]))
      nlinarith
    have ham := hcross_amgm ‖ep‖ ‖eu‖
    have hrate1 : α * ⟪ep, P ep⟫_ℝ ≤ d1 * ‖ep‖ ^ 2 := by
      have h1 : α ≤ d1 / (‖P‖ + 1) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖P‖ * ‖ep‖ ^ 2)
      have h3 : d1 / (‖P‖ + 1) * (‖P‖ * ‖ep‖ ^ 2) ≤ d1 * ‖ep‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖ep‖]
      have h4 := mul_le_mul_of_nonneg_left (hP_bd ep) hα0.le
      linarith
    have hrate2 : α * (w * ‖eu‖ ^ 2) ≤ d2 * ‖eu‖ ^ 2 := by
      have h1 : α ≤ η * μ := min_le_right _ _
      dsimp only [d2]
      nlinarith [sq_nonneg ‖eu‖]
    dsimp only [W, d1, d2] at *
    nlinarith
  have hgd (s : ℝ) : deriv gfn s ≤ 0 := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
    have hd : HasDerivAt gfn
        (α * Real.exp (α * s) * W s + Real.exp (α * s) *
          (2 * ⟪P (x s - x_eq (u s)), A (x s - x_eq (u s)) - dx_eq s⟫_ℝ +
            w * (2 * ⟪u s - uStar, (-η) • g (u s) (x s)⟫_ℝ))) s :=
      he.mul (hWd s)
    rw [hd.deriv]
    nlinarith [hWle s, Real.exp_pos (α * s)]
  have hg_diff : Differentiable ℝ gfn := fun s ↦ by
    have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (α * r)) s := by fun_prop
    exact he.mul (hWd s).differentiableAt
  have hg_le : gfn t ≤ gfn 0 := antitone_of_deriv_nonpos hg_diff hgd ht
  simp only [gfn, mul_zero, Real.exp_zero, one_mul] at hg_le
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-α * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul

omit [CompleteSpace H] [CompleteSpace U] in
/-- **Steady-state tracking error bound under bounded drift (`25.21`, `[khalil2002]`).**
Let `W : ℝ → ℝ` be a nonnegative composite Lyapunov function for a feedback-optimized physical
system satisfying `W'(t) ≤ -α W(t) + β D²` with decay rate `α > 0`, gain `β ≥ 0`, and exogenous
drift bound `D`. Then for every `t ≥ 0`:
`W(t) ≤ exp (-α t) * W(0) + (β / α) * D²`,
so initial transients vanish exponentially and the tracking error enters the `O(D²)` invariant ball.
This differs from `[khalil2002]` by giving the explicit closed-form `exp(-α t)` tracking bound. -/
@[main_result, cite khalil2002 "Lemma 9.2 (Ultimate boundedness under persistent drift)"
    (relation := adapted)]
theorem feedback_opt_steady_state_tracking_bound {W : ℝ → ℝ} {dW : ℝ → ℝ}
    {α β D : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hWd : ∀ t : ℝ, HasDerivAt W (dW t) t)
    (hiss : ∀ t : ℝ, dW t ≤ -α * W t + β * D ^ 2) :
    ∀ t ≥ 0, W t ≤ Real.exp (-α * t) * W 0 + (β / α) * D ^ 2 := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (W s - (β / α) * D ^ 2)
  have hgd (s : ℝ) : deriv g s ≤ 0 := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
    have hw : HasDerivAt (fun r ↦ W r - (β / α) * D ^ 2) (dW s) s :=
      (hWd s).sub_const ((β / α) * D ^ 2)
    have hd : HasDerivAt g
        (α * Real.exp (α * s) * (W s - (β / α) * D ^ 2) + Real.exp (α * s) * dW s) s :=
      he.mul hw
    rw [hd.deriv]
    have h1 : α * (W s - (β / α) * D ^ 2) + dW s ≤ 0 := by
      have hdiv : α * (β / α * D ^ 2) = β * D ^ 2 := by field_simp [hα.ne']
      linarith [hiss s]
    nlinarith [Real.exp_pos (α * s)]
  have hg_diff : Differentiable ℝ g := fun s ↦ by
    have he : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (α * r)) s := by fun_prop
    have hw : DifferentiableAt ℝ (fun r ↦ W r - (β / α) * D ^ 2) s :=
      (hWd s).differentiableAt.sub (differentiableAt_const _)
    exact he.mul hw
  have hg_le : g t ≤ g 0 := antitone_of_deriv_nonpos hg_diff hgd ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-α * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul
  have hnn : 0 ≤ (β / α) * D ^ 2 := by positivity
  have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm : Real.exp (-α * t) * (-(β / α * D ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  linarith

end OptimizationDynamics.Systems
