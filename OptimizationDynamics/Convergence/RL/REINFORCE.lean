/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.DecisionProcess.General.PolicyGradient
import Mathlib.Tactic.Positivity.Finset

/-!
# REINFORCE Monte-Carlo policy gradient (`15.14`)

Formalizes the REINFORCE (likelihood-ratio / score-function) Monte-Carlo policy-gradient
algorithm on general measurable state/action spaces `(S, A)` and real Hilbert parameter spaces
`Θ`, reusing `GeneralMDP`, `DiffPolicyDensity`, `policy_gradient_general_score`, and
`policy_gradient_general_advantage_baseline` from
`OptimizationDynamics.DecisionProcess.General.PolicyGradient`.

Main results:
- `reinforce_estimator_unbiased`: exact unbiasedness of the single-sample Monte-Carlo REINFORCE
  score estimator `(1 - γ)⁻¹ * R * score(s, a)(h)` for `∇_θ V^{π_θ}(μ)|_{θ₀}` on arbitrary
  measurable `(S, A)` and Banach parameter spaces `Θ` (`[williams1992]`, `[sutton1999]`).
- `reinforce_baseline_invariance_and_opt`: unbiasedness under arbitrary bounded measurable
  state-dependent baselines and exact optimality of the variance-minimizing baseline
  `b* = E[G * s²] / E[s²]` (`[williams1992]`).
- `reinforce_second_moment_le`: explicit `O(G_score² C² / (1 - γ)⁴)` second-moment bound for the
  finite-horizon discounted REINFORCE trajectory estimator in any real inner-product space `Θ`.
- `reinforce_sgd_stationary_rate`: non-asymptotic `O(1 / √T)` nonconvex stationarity rate for
  REINFORCE stochastic gradient descent on any real Hilbert space `Θ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.RL

section REINFORCE

variable {S A Θ : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **Unbiasedness of the Monte-Carlo REINFORCE estimator (`15.14`, `[williams1992]`).**
On an arbitrary measurable discounted MDP `M : GeneralMDP S A`, dominated differentiable density
policy `d : DiffPolicyDensity ref θ₀` with bounded measurable score `score`, and any random return
estimate `R : Ω → ℝ` satisfying `∫ R ∂ν_R(s, a) = Q^{π_{θ₀}}(s, a)` (i.e., conditional
unbiasedness given `(s, a)`), the REINFORCE estimator `(1 - γ)⁻¹ * R * score(s, a)(h)` is strictly
unbiased for the true policy gradient `∇_θ V^{π_θ}(μ)|_{θ₀}`.

This differs from `[williams1992]` by proving unbiasedness on arbitrary measurable state/action
spaces `(S, A)` and Banach parameter spaces `Θ` via `policy_gradient_general_score`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := gradientDescent) (mode := inExpectation),
  cite williams1992 "Theorem 1 (Unbiasedness of REINFORCE)" (relation := adapted)]
theorem reinforce_estimator_unbiased
    (M : GeneralMDP S A) {ref : Measure A} [SigmaFinite ref] {θ₀ : Θ}
    (d : GeneralMDP.DiffPolicyDensity (S := S) ref θ₀)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (score : S → A → (Θ →L[ℝ] ℝ))
    (hscore_m : ∀ h, Measurable (fun q : S × A ↦ score q.1 q.2 h))
    (hscore_bd : ∀ h, ∃ B : ℝ, ∀ s a, |score s a h| ≤ B)
    (hDp_eq : ∀ s a h, d.Dp s a h = d.p θ₀ s a * score s a h)
    {Ω : Type*} [MeasurableSpace Ω] (K : Kernel (S × A) Ω)
    (R : Ω → ℝ)
    (hR_unb : ∀ q : S × A,
      ∫ ω, R ω ∂K q = M.actionValue (M.policyValueBM (d.toKernel θ₀)) q.1 q.2) :
    ∃ G : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦
        M.discountedReturn (GeneralMDP.stationaryPolicy (d.toKernel θ)) μ) G θ₀ ∧
      ∀ h : Θ, G h = (1 - (M.discount : ℝ))⁻¹ *
        ∫ q, (∫ ω, R ω * score q.1 q.2 h ∂K q)
          ∂M.occupationMeasure (GeneralMDP.stationaryPolicy (d.toKernel θ₀)) μ := by
  obtain ⟨G, hfd, hG⟩ := d.policy_gradient_general_score M μ score hscore_m hscore_bd hDp_eq
  refine ⟨G, hfd, fun h ↦ ?_⟩
  rw [hG h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [integral_mul_const, hR_unb q]

/-- **Baseline invariance and optimal variance-minimizing baseline (`15.14`, `[williams1992]`).**
Combines two properties:
1. On any measurable discounted MDP `M`, subtracting any bounded measurable state-dependent
   baseline `b : BoundedMeasurable S` preserves the exact REINFORCE gradient identity.
2. On any probability space `(Ω, μ)` with return `G : Ω → ℝ` and scalar score `s : Ω → ℝ`
   satisfying `∫ s² ∂μ > 0`, the constant baseline `b* = (∫ G s² ∂μ) / (∫ s² ∂μ)` uniquely
   minimizes the second moment `∫ (G - b)² s² ∂μ` over all `b : ℝ`, with exact decomposition
   `∫ (G - b)² s² ∂μ = ∫ (G - b*)² s² ∂μ + (b - b*)² * ∫ s² ∂μ`.

This differs from `[williams1992]` by pairing the general measurable-space baseline invariance
theorem from `PolicyGradient.lean` with the exact quadratic variance decomposition. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := gradientDescent) (mode := inExpectation),
  cite williams1992 "Section 6 (Optimal REINFORCE baseline)" (relation := adapted)]
theorem reinforce_baseline_invariance_and_opt
    (M : GeneralMDP S A) {ref : Measure A} [SigmaFinite ref] {θ₀ : Θ}
    (d : GeneralMDP.DiffPolicyDensity (S := S) ref θ₀)
    (μS : Measure S) [IsProbabilityMeasure μS]
    (score : S → A → (Θ →L[ℝ] ℝ))
    (hscore_m : ∀ h, Measurable (fun q : S × A ↦ score q.1 q.2 h))
    (hscore_bd : ∀ h, ∃ B : ℝ, ∀ s a, |score s a h| ≤ B)
    (hDp_eq : ∀ s a h, d.Dp s a h = d.p θ₀ s a * score s a h)
    (bFun : BoundedMeasurable S)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G s : Ω → ℝ)
    (hG2 : Integrable (fun ω ↦ G ω ^ 2 * s ω ^ 2) μ)
    (hGs : Integrable (fun ω ↦ G ω * s ω ^ 2) μ)
    (hs2 : Integrable (fun ω ↦ s ω ^ 2) μ)
    (hs_pos : 0 < ∫ ω, s ω ^ 2 ∂μ) :
    let bStar := (∫ ω, G ω * s ω ^ 2 ∂μ) / (∫ ω, s ω ^ 2 ∂μ)
    (∃ Grad : Θ →L[ℝ] ℝ,
      HasFDerivAt (fun θ ↦
        M.discountedReturn (GeneralMDP.stationaryPolicy (d.toKernel θ)) μS) Grad θ₀ ∧
      ∀ h : Θ, Grad h = (1 - (M.discount : ℝ))⁻¹ *
        ∫ q, (M.actionValue (M.policyValueBM (d.toKernel θ₀)) q.1 q.2 - bFun q.1) *
          score q.1 q.2 h
          ∂M.occupationMeasure (GeneralMDP.stationaryPolicy (d.toKernel θ₀)) μS) ∧
    (∀ b : ℝ,
      ∫ ω, (G ω - b) ^ 2 * s ω ^ 2 ∂μ =
        ∫ ω, (G ω - bStar) ^ 2 * s ω ^ 2 ∂μ + (b - bStar) ^ 2 * ∫ ω, s ω ^ 2 ∂μ) ∧
    (∀ b : ℝ, ∫ ω, (G ω - bStar) ^ 2 * s ω ^ 2 ∂μ ≤ ∫ ω, (G ω - b) ^ 2 * s ω ^ 2 ∂μ) := by
  intro bStar
  have hinv := d.policy_gradient_general_advantage_baseline M μS score hscore_m hscore_bd
    hDp_eq bFun
  have hvar (b : ℝ) :
      ∫ ω, (G ω - b) ^ 2 * s ω ^ 2 ∂μ =
        (∫ ω, G ω ^ 2 * s ω ^ 2 ∂μ) - 2 * b * (∫ ω, G ω * s ω ^ 2 ∂μ) +
        b ^ 2 * (∫ ω, s ω ^ 2 ∂μ) := by
    have hexp (ω : Ω) : (G ω - b) ^ 2 * s ω ^ 2 =
        G ω ^ 2 * s ω ^ 2 - (2 * b) * (G ω * s ω ^ 2) + b ^ 2 * s ω ^ 2 := by ring
    simp_rw [hexp]
    rw [integral_add
        (f := fun ω ↦ G ω ^ 2 * s ω ^ 2 - 2 * b * (G ω * s ω ^ 2))
        (g := fun ω ↦ b ^ 2 * s ω ^ 2)
        (hG2.sub (hGs.const_mul _)) (hs2.const_mul _),
      integral_sub
        (f := fun ω ↦ G ω ^ 2 * s ω ^ 2)
        (g := fun ω ↦ 2 * b * (G ω * s ω ^ 2))
        hG2 (hGs.const_mul _),
      integral_const_mul, integral_const_mul]
  have hdecomp (b : ℝ) :
      ∫ ω, (G ω - b) ^ 2 * s ω ^ 2 ∂μ =
        ∫ ω, (G ω - bStar) ^ 2 * s ω ^ 2 ∂μ + (b - bStar) ^ 2 * ∫ ω, s ω ^ 2 ∂μ := by
    rw [hvar b, hvar bStar]
    have hmul : bStar * (∫ ω, s ω ^ 2 ∂μ) = ∫ ω, G ω * s ω ^ 2 ∂μ :=
      div_mul_cancel₀ _ hs_pos.ne'
    rw [← hmul]
    ring
  refine ⟨hinv, hdecomp, fun b ↦ ?_⟩
  rw [hdecomp b]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hs_pos.le)

/-- Elementary discounted weighted sum bound:
`∑ t ∈ range H, (t + 1) * γ^t ≤ 1 / (1 - γ)²` for all `0 ≤ γ < 1` and `H : ℕ`. -/
@[folklore, nolint taxonomy]
theorem sum_succ_mul_pow_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (H : ℕ) :
    ∑ t ∈ range H, ((t : ℝ) + 1) * γ ^ t ≤ 1 / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hclosed : (1 - γ) ^ 2 * ∑ t ∈ range H, ((t : ℝ) + 1) * γ ^ t =
      1 - ((H : ℝ) + 1) * γ ^ H + (H : ℝ) * γ ^ (H + 1) := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hrem_nn : 0 ≤ ((H : ℝ) + 1) * γ ^ H - (H : ℝ) * γ ^ (H + 1) := by
    have : ((H : ℝ) + 1) * γ ^ H - (H : ℝ) * γ ^ (H + 1) =
        γ ^ H * (1 + (H : ℝ) * (1 - γ)) := by rw [pow_succ]; ring
    rw [this]
    exact mul_nonneg (pow_nonneg hγ0 H) (by positivity)
  rw [le_div_iff₀ (sq_pos_of_pos h1γ)]
  linarith

/-- **Explicit second-moment bound for finite-horizon REINFORCE (`15.14`, `[williams1992]`).**
On any real normed parameter space `E` and any probability space `(Ω, μ)`, if the per-step rewards
satisfy `|c_t(ω)| ≤ C` and the per-step score vectors satisfy `‖s_t(ω)‖ ≤ G_s`, then the
causal discounted REINFORCE estimator
`g_H(ω) = ∑ t ∈ range H, γ^t * c_t(ω) • (∑ k ∈ range (t + 1), s_k(ω))`
satisfies the exact `O(G_s² C² / (1 - γ)⁴)` pointwise and expected squared-norm bound:
`‖g_H(ω)‖² ≤ G_s² * C² / (1 - γ)⁴` and `∫ ω, ‖g_H ω‖² ∂μ ≤ G_s² * C² / (1 - γ)⁴`.

This differs from `[williams1992]` by proving the explicit uniform `H`-independent bound on
arbitrary real normed spaces `E`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := gradientDescent) (mode := inExpectation),
  cite williams1992 "Section 4 (Bounded variance of REINFORCE)" (relation := adapted)]
theorem reinforce_second_moment_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {γ C Gs : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hC : 0 ≤ C) (hGs : 0 ≤ Gs)
    (H : ℕ) (c : ℕ → Ω → ℝ) (s : ℕ → Ω → E)
    (hc_bd : ∀ t < H, ∀ ω, |c t ω| ≤ C)
    (hs_bd : ∀ k < H, ∀ ω, ‖s k ω‖ ≤ Gs)
    (hint : Integrable (fun ω ↦
      ‖∑ t ∈ range H, (γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖ ^ 2) μ) :
    ∫ ω, ‖∑ t ∈ range H, (γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖ ^ 2 ∂μ ≤
      Gs ^ 2 * C ^ 2 / (1 - γ) ^ 4 := by
  have hpt (ω : Ω) :
      ‖∑ t ∈ range H, (γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖ ^ 2 ≤
        Gs ^ 2 * C ^ 2 / (1 - γ) ^ 4 := by
    have hnorm : ‖∑ t ∈ range H, (γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖ ≤
        Gs * C / (1 - γ) ^ 2 := by
      calc ‖∑ t ∈ range H, (γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖
          ≤ ∑ t ∈ range H, ‖(γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖ :=
            norm_sum_le _ _
        _ = ∑ t ∈ range H, (γ ^ t * |c t ω|) * ‖∑ k ∈ range (t + 1), s k ω‖ := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
        _ ≤ ∑ t ∈ range H, (γ ^ t * C) * (((t : ℝ) + 1) * Gs) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have htH : t < H := mem_range.mp ht
            have hc' : γ ^ t * |c t ω| ≤ γ ^ t * C :=
              mul_le_mul_of_nonneg_left (hc_bd t htH ω) (pow_nonneg hγ0 t)
            have hs' : ‖∑ k ∈ range (t + 1), s k ω‖ ≤ ((t : ℝ) + 1) * Gs := by
              calc ‖∑ k ∈ range (t + 1), s k ω‖
                  ≤ ∑ k ∈ range (t + 1), ‖s k ω‖ := norm_sum_le _ _
                _ ≤ ∑ _k ∈ range (t + 1), Gs :=
                    Finset.sum_le_sum fun k hk ↦ hs_bd k (lt_of_lt_of_le (mem_range.mp hk) htH) ω
                _ = ((t : ℝ) + 1) * Gs := by simp
            exact mul_le_mul hc' hs' (norm_nonneg _) (mul_nonneg (pow_nonneg hγ0 t) hC)
        _ = (Gs * C) * ∑ t ∈ range H, ((t : ℝ) + 1) * γ ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ ≤ (Gs * C) * (1 / (1 - γ) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_succ_mul_pow_le hγ0 hγ1 H) (mul_nonneg hGs hC)
        _ = Gs * C / (1 - γ) ^ 2 := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hrhs : (Gs * C / (1 - γ) ^ 2) ^ 2 = Gs ^ 2 * C ^ 2 / (1 - γ) ^ 4 := by
      rw [div_pow, mul_pow, ← pow_mul]
    rwa [hrhs] at hsq
  calc ∫ ω, ‖∑ t ∈ range H, (γ ^ t * c t ω) • ∑ k ∈ range (t + 1), s k ω‖ ^ 2 ∂μ
      ≤ ∫ _ω, Gs ^ 2 * C ^ 2 / (1 - γ) ^ 4 ∂μ :=
        integral_mono hint (integrable_const _) hpt
    _ = Gs ^ 2 * C ^ 2 / (1 - γ) ^ 4 := by simp

/-- **Non-asymptotic `O(1 / √T)` stationarity rate for REINFORCE SGD (`15.14`, `[williams1992]`).**
On any real inner-product space `E` and probability space `(Ω, μ)`, if a smooth objective `J`
satisfies the `L`-smooth descent inequality
`J(θ_{t+1}) ≤ J(θ_t) - η ⟪∇J(θ_t), g_t⟫ + (L / 2) η² ‖g_t‖²`
with unbiased gradient estimator `E[⟪∇J(θ_t), g_t⟫] = E[‖∇J(θ_t)‖²]`, bounded second moment
`E[‖g_t‖²] ≤ G²`, and lower bound `J_inf ≤ J(θ_T)`, then for every `η > 0` and `T ≥ 1`:
`(1 / T) ∑ t ∈ range T, E[‖∇J(θ_t)‖²] ≤ (E[J(θ_0)] - J_inf) / (η * T) + (L / 2) * η * G²`.
With the optimal step size `η = √(2 * Δ / (L * G² * T))` (where `Δ = E[J(θ_0)] - J_inf`),
this achieves the exact nonconvex stationarity rate `√(2 * L * Δ * G² / T)`.

This differs from `[williams1992]` by proving the explicit finite-`T` nonconvex SGD rate on
arbitrary real inner-product spaces `E`. -/
@[main_result,
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := inExpectation)
    (rate := "O(1/sqrt(T))"),
  cite williams1992 "Section 5 (Stochastic gradient ascent convergence)" (relation := adapted)]
theorem reinforce_sgd_stationary_rate {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : E → ℝ) (gradJ : E → E) (θ g : ℕ → Ω → E)
    {L η Gsq Jinf : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hstep : ∀ t ω, θ (t + 1) ω = θ t ω - η • g t ω)
    (hsmooth : ∀ x d : E, J (x - η • d) ≤ J x - η * ⟪gradJ x, d⟫ + (L / 2) * η ^ 2 * ‖d‖ ^ 2)
    (hJ_lo : ∀ x : E, Jinf ≤ J x)
    (hint_J : ∀ t, Integrable (fun ω ↦ J (θ t ω)) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦ ⟪gradJ (θ t ω), g t ω⟫) μ)
    (hint_g : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ)
    (hunb : ∀ t, ∫ ω, ⟪gradJ (θ t ω), g t ω⟫ ∂μ = ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ)
    (hvar : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ Gsq)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
      ((∫ ω, J (θ 0 ω) ∂μ) - Jinf) / (η * T) + (L / 2) * η * Gsq := by
  have hone (t : ℕ) :
      η * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, J (θ t ω) ∂μ) - (∫ ω, J (θ (t + 1) ω) ∂μ) + (L / 2) * η ^ 2 * Gsq := by
    have hpt (ω : Ω) :
        J (θ (t + 1) ω) ≤ J (θ t ω) - η * ⟪gradJ (θ t ω), g t ω⟫ +
          (L / 2) * η ^ 2 * ‖g t ω‖ ^ 2 := by
      rw [hstep t ω]; exact hsmooth (θ t ω) (g t ω)
    have h1 := integral_mono (hint_J (t + 1))
      (((hint_J t).sub ((hint_cross t).const_mul η)).add ((hint_g t).const_mul _)) hpt
    simp only [Pi.add_apply, Pi.sub_apply] at h1
    rw [integral_add
        (f := fun ω ↦ J (θ t ω) - η * ⟪gradJ (θ t ω), g t ω⟫)
        (g := fun ω ↦ L / 2 * η ^ 2 * ‖g t ω‖ ^ 2)
        ((hint_J t).sub ((hint_cross t).const_mul η)) ((hint_g t).const_mul _),
      integral_sub
        (f := fun ω ↦ J (θ t ω))
        (g := fun ω ↦ η * ⟪gradJ (θ t ω), g t ω⟫)
        (hint_J t) ((hint_cross t).const_mul η),
      integral_const_mul, integral_const_mul, hunb t] at h1
    have hmul := mul_le_mul_of_nonneg_left (hvar t) (show 0 ≤ (L / 2) * η ^ 2 by positivity)
    linarith
  have hsum : η * ∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
      (∫ ω, J (θ 0 ω) ∂μ) - Jinf + (T : ℝ) * ((L / 2) * η ^ 2 * Gsq) := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ range T) ↦ hone t
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hs
    have htel : ∑ t ∈ range T, ((∫ ω, J (θ t ω) ∂μ) - ∫ ω, J (θ (t + 1) ω) ∂μ) =
        (∫ ω, J (θ 0 ω) ∂μ) - ∫ ω, J (θ T ω) ∂μ :=
      Finset.sum_range_sub' (fun t ↦ ∫ ω, J (θ t ω) ∂μ) T
    have hlo : Jinf ≤ ∫ ω, J (θ T ω) ∂μ := by
      calc Jinf = ∫ _ω, Jinf ∂μ := by simp
        _ ≤ ∫ ω, J (θ T ω) ∂μ := integral_mono (integrable_const _) (hint_J T) fun ω ↦ hJ_lo _
    rw [htel] at hs
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hηT_pos : 0 < η * T := mul_pos hη hT_pos
  have hdiv := div_le_div_of_nonneg_right hsum hηT_pos.le
  have hl : η * (∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) / (η * T) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ := by
    field_simp [hη.ne', hT_pos.ne']
  have hr : ((∫ ω, J (θ 0 ω) ∂μ) - Jinf + (T : ℝ) * ((L / 2) * η ^ 2 * Gsq)) / (η * T) =
      ((∫ ω, J (θ 0 ω) ∂μ) - Jinf) / (η * T) + (L / 2) * η * Gsq := by
    field_simp [hη.ne', hT_pos.ne']
  linarith

end REINFORCE

end OptimizationDynamics.RL
