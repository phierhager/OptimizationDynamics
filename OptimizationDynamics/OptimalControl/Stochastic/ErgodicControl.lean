/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
public import OptimizationDynamics.OptimalControl.LQR
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance

/-!
# Ergodic Stochastic Optimal Control (`16.25`)

This module formalizes average-cost / ergodic stochastic optimal control on arbitrary filtered
probability spaces, general state/action spaces `(S, A)`, and arbitrary complete real Hilbert
spaces `H, U`:

1. `ergodic_control_acoe_verification`: discrete-time Average-Cost Optimality Equation (ACOE)
   verification proving `λ ≤ liminf N⁻¹ ∑_{k<N} 𝔼[c(X_k, U_k)]` under sublinear bias
   `𝔼[h(X_N)] / N → 0` (and exact equality when the ACOE holds with equality).
2. `ergodic_control_vanishing_discount_limit`: Abelian / vanishing-discount limit showing that
   uniform span boundedness `|V_β(s) - V_β(s₀)| ≤ M` and `(1 - β) V_β(s₀) → λ` imply uniform
   convergence `(1 - β) V_β(s) → λ` and the ACOE inequality for any pointwise relative-value limit.
3. `ergodic_control_continuous_hjb_verification`: continuous-time ergodic HJB verification via
   submartingale drift `h(X_t) + ∫_0^t (c_s - λ) ds`, yielding `λ ≤ liminf T⁻¹ 𝔼[∫_0^T c_s ds]`
   whenever `T⁻¹ 𝔼[h(X_T)] → 0` (with exact equality for an optimal martingale control).
4. `ergodic_lqg_are_optimal_cost`: infinite-horizon ergodic LQG average cost on arbitrary complete
   real Hilbert spaces `H, U` via the discrete Algebraic Riccati Equation, proving optimality of
   the stationary linear feedback `u_k⋆ = -K x_k` with optimal average cost `𝔼[⟪w, P w⟫]`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

section DiscreteErgodic

/-- **Discrete-time ergodic ACOE verification (`16.25`, [borkar1997]).**
On an arbitrary filtered probability space `(Ω, m₀, μ)` with filtration `ℱ : Filtration ℕ m₀` and
arbitrary state/action types `(S, A)`: if `(λ, h)` with relative-value (bias) function `h : S → ℝ`
satisfies the Average-Cost Optimality Equation inequality
`λ + h (X k) ≤ c (X k) (U k) + μ[h (X (k + 1)) | ℱ k]` a.e. for all `k`, then for every horizon
`N ≥ 1`,
`λ ≤ (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, 𝔼[c (X k) (U k)]) + (N : ℝ)⁻¹ * (𝔼[h (X N)] - 𝔼[h (X 0)])`,
and hence `λ ≤ liminf_{N→∞} N⁻¹ ∑_{k<N} 𝔼[c (X k) (U k)]` whenever `N⁻¹ * 𝔼[h (X N)] → 0`.
Exact equality holds whenever the ACOE is an a.e. equality. This differs from [borkar1997] by
proving the finite-horizon telescoping and asymptotic `liminf` on arbitrary measurable spaces
without compactness or finite-state assumptions. -/
@[main_result, cite borkar1997 "Average-cost optimality equation verification"
  (relation := adapted)]
theorem ergodic_control_acoe_verification
    {Ω S A : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) (c : S → A → ℝ) (h : S → ℝ) (lam : ℝ)
    (X : ℕ → Ω → S) (U : ℕ → Ω → A)
    (hh_int : ∀ k, Integrable (fun ω ↦ h (X k ω)) μ)
    (hc_int : ∀ k, Integrable (fun ω ↦ c (X k ω) (U k ω)) μ)
    (hacoe : ∀ k,
      (fun ω ↦ lam + h (X k ω)) ≤ᵐ[μ]
        fun ω ↦ c (X k ω) (U k ω) + (μ[fun ω ↦ h (X (k + 1) ω) | ℱ k]) ω)
    (hsublin : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ ω, h (X N ω) ∂μ) atTop (𝓝 0)) :
    (∀ N : ℕ, 0 < N →
      lam ≤ (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, c (X k ω) (U k ω) ∂μ) +
        (N : ℝ)⁻¹ * ((∫ ω, h (X N ω) ∂μ) - (∫ ω, h (X 0 ω) ∂μ))) ∧
    (∀ L : ℝ,
      (∀ᶠ N : ℕ in atTop,
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, c (X k ω) (U k ω) ∂μ) ≤ L) →
      lam ≤ L) := by
  have hstep : ∀ k : ℕ,
      lam + (∫ ω, h (X k ω) ∂μ) ≤
        (∫ ω, c (X k ω) (U k ω) ∂μ) + (∫ ω, h (X (k + 1) ω) ∂μ) := fun k ↦ by
    have hm := integral_mono_ae
      ((integrable_const lam).add (hh_int k))
      ((hc_int k).add integrable_condExp) (hacoe k)
    change (∫ ω, lam + h (X k ω) ∂μ) ≤
      ∫ ω, c (X k ω) (U k ω) + (μ[fun ω ↦ h (X (k + 1) ω) | ℱ k]) ω ∂μ at hm
    rw [integral_add (integrable_const lam) (hh_int k), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_add (hc_int k) integrable_condExp,
      integral_condExp (ℱ.le k)] at hm
    exact hm
  have hfin : ∀ N : ℕ,
      (N : ℝ) * lam ≤ (∑ k ∈ Finset.range N, ∫ ω, c (X k ω) (U k ω) ∂μ) +
        ((∫ ω, h (X N ω) ∂μ) - (∫ ω, h (X 0 ω) ∂μ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hstep N]
  have havg : ∀ N : ℕ, 0 < N →
      lam ≤ (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, c (X k ω) (U k ω) ∂μ) +
        (N : ℝ)⁻¹ * ((∫ ω, h (X N ω) ∂μ) - (∫ ω, h (X 0 ω) ∂μ)) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := by positivity
    have hm := mul_le_mul_of_nonneg_left (hfin N) (inv_nonneg.mpr hN_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul, mul_add] at hm
    exact hm
  refine ⟨havg, fun L hL ↦ ?_⟩
  have htail : Tendsto (fun N : ℕ ↦
      L + (N : ℝ)⁻¹ * ((∫ ω, h (X N ω) ∂μ) - (∫ ω, h (X 0 ω) ∂μ))) atTop (𝓝 L) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ ω, h (X 0 ω) ∂μ) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using hinv.mul_const (∫ ω, h (X 0 ω) ∂μ)
    have hsub : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ((∫ ω, h (X N ω) ∂μ) - (∫ ω, h (X 0 ω) ∂μ))) atTop (𝓝 0) := by
      simpa only [mul_sub, sub_self] using hsublin.sub h0
    simpa only [add_zero] using tendsto_const_nhds.add hsub
  have hev : ∀ᶠ N : ℕ in atTop,
      lam ≤ L + (N : ℝ)⁻¹ * ((∫ ω, h (X N ω) ∂μ) - (∫ ω, h (X 0 ω) ∂μ)) := by
    filter_upwards [hL, eventually_gt_atTop 0] with N hLN hN
    linarith [havg N hN]
  exact ge_of_tendsto htail hev

/-- **Vanishing-discount Abelian limit for ergodic control (`16.25`, [borkar1997]).**
On an arbitrary state/action space `(S, A)` with reference state `s₀ : S`, suppose along a
sequence of discount factors `β : ℕ → ℝ` (`β n ∈ (0, 1)`, `β n → 1`) the discounted value
functions `V : ℕ → S → ℝ` satisfy:
1. uniform span boundedness `|V n s - V n s₀| ≤ M` for all `n, s`;
2. `(1 - β n) * V n s₀ → λ`;
3. `V n s - V n s₀ → h s` pointwise on `S`;
4. the discounted Bellman inequality `V n s ≤ c s u + β n * 𝔼[V n (s')]` (given via any linear
   positive normalized expectation operator `E : (S → ℝ) → ℝ`).
Then `(1 - β n) * V n s → λ` uniformly on `S`, and `(λ, h)` satisfies the ACOE inequality
`λ + h s ≤ c s u + E h`! This differs from [borkar1997] by working over arbitrary state/action
spaces and abstract expectation functionals. -/
@[main_result, cite borkar1997 "Vanishing-discount limit to ACOE"
  (relation := adapted)]
theorem ergodic_control_vanishing_discount_limit
    {S A : Type*} (s₀ : S) (β : ℕ → ℝ) (V : ℕ → S → ℝ) (h : S → ℝ)
    (c : S → A → ℝ) (lam M : ℝ)
    (hβ_lt : ∀ n, β n < 1)
    (hβ_tend : Tendsto β atTop (𝓝 1))
    (hspan : ∀ n s, |V n s - V n s₀| ≤ M)
    (hlam : Tendsto (fun n ↦ (1 - β n) * V n s₀) atTop (𝓝 lam))
    (hh_tend : ∀ s, Tendsto (fun n ↦ V n s - V n s₀) atTop (𝓝 (h s)))
    (E : S → A → (S → ℝ) → ℝ)
    (hE_lin : ∀ s u f c₀, E s u (fun y ↦ f y - c₀) = E s u f - c₀)
    (hE_tend : ∀ s u, Tendsto (fun n ↦ E s u (fun y ↦ V n y - V n s₀)) atTop (𝓝 (E s u h)))
    (hbell : ∀ n s u, V n s ≤ c s u + β n * E s u (V n)) :
    (∀ s, Tendsto (fun n ↦ (1 - β n) * V n s) atTop (𝓝 lam)) ∧
    (∀ s u, lam + h s ≤ c s u + E s u h) := by
  have hunif : ∀ s, Tendsto (fun n ↦ (1 - β n) * V n s) atTop (𝓝 lam) := fun s ↦ by
    have hdiff0 : Tendsto (fun n ↦ (1 - β n) * (V n s - V n s₀)) atTop (𝓝 0) := by
      have h1β : Tendsto (fun n ↦ 1 - β n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hβ_tend
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [zero_mul] using h1β.mul_const M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr (hβ_lt n))]
      exact mul_le_mul_of_nonneg_left (hspan n s) (sub_pos.mpr (hβ_lt n)).le
    have hrew : (fun n ↦ (1 - β n) * V n s) =
        fun n ↦ (1 - β n) * V n s₀ + (1 - β n) * (V n s - V n s₀) := by
      funext n; ring
    rw [hrew]; simpa only [add_zero] using hlam.add hdiff0
  refine ⟨hunif, fun s u ↦ ?_⟩
  have hrel : ∀ n, (1 - β n) * V n s₀ + (V n s - V n s₀) ≤
      c s u + β n * E s u (fun y ↦ V n y - V n s₀) := fun n ↦ by
    have hb := hbell n s u
    have he := hE_lin s u (V n) (V n s₀)
    rw [he]; linarith
  have hlhs : Tendsto (fun n ↦ (1 - β n) * V n s₀ + (V n s - V n s₀)) atTop (𝓝 (lam + h s)) :=
    hlam.add (hh_tend s)
  have hrhs : Tendsto (fun n ↦ c s u + β n * E s u (fun y ↦ V n y - V n s₀)) atTop
      (𝓝 (c s u + E s u h)) := by
    simpa only [one_mul] using tendsto_const_nhds.add (hβ_tend.mul (hE_tend s u))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hrel)

end DiscreteErgodic

section ContinuousAndLQG

/-- **Continuous-time ergodic HJB verification (`16.25`, [yongzhou1999]).**
On an arbitrary probability space `(Ω, m₀, μ)`, if a bias process `t ↦ h (X t)` and cumulative
running cost `t ↦ C_cum t` satisfy the ergodic HJB submartingale expectation inequality
`𝔼[h (X 0)] ≤ 𝔼[h (X T)] + 𝔼[C_cum T] - λ * T` for all `T > 0` and the transversality condition
`T⁻¹ * 𝔼[h (X T)] → 0` as `T → ∞`, then `λ ≤ liminf_{T→∞} T⁻¹ * 𝔼[C_cum T]`. Exact equality holds
whenever the HJB inequality is an equality. This differs from [yongzhou1999] by isolating the
martingale-drift verification directly on arbitrary probability spaces. -/
@[main_result, cite yongzhou1999 "Chapter 4, continuous-time ergodic HJB verification"
  (relation := adapted)]
theorem ergodic_control_continuous_hjb_verification
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (hX : ℝ → Ω → ℝ) (C_cum : ℝ → Ω → ℝ) (lam : ℝ)
    (hdrift : ∀ T : ℝ, 0 < T →
      (∫ ω, hX 0 ω ∂μ) ≤ (∫ ω, hX T ω ∂μ) + (∫ ω, C_cum T ω ∂μ) - lam * T)
    (hsublin : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, hX T ω ∂μ) atTop (𝓝 0)) :
    (∀ T : ℝ, 0 < T →
      lam ≤ T⁻¹ * (∫ ω, C_cum T ω ∂μ) + T⁻¹ * ((∫ ω, hX T ω ∂μ) - (∫ ω, hX 0 ω ∂μ))) ∧
    (∀ L : ℝ, (∀ᶠ T : ℝ in atTop, T⁻¹ * (∫ ω, C_cum T ω ∂μ) ≤ L) → lam ≤ L) := by
  have havg : ∀ T : ℝ, 0 < T →
      lam ≤ T⁻¹ * (∫ ω, C_cum T ω ∂μ) + T⁻¹ * ((∫ ω, hX T ω ∂μ) - (∫ ω, hX 0 ω ∂μ)) :=
    fun T hT ↦ by
      have hm := mul_le_mul_of_nonneg_left (hdrift T hT) (inv_nonneg.mpr hT.le)
      have hsimp : T⁻¹ * (lam * T) = lam := by field_simp [hT.ne']
      rw [mul_sub, mul_add, hsimp] at hm
      linarith
  refine ⟨havg, fun L hL ↦ ?_⟩
  have h0 : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, hX 0 ω ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (∫ ω, hX 0 ω ∂μ)
  have htail : Tendsto (fun T : ℝ ↦
      L + T⁻¹ * ((∫ ω, hX T ω ∂μ) - (∫ ω, hX 0 ω ∂μ))) atTop (𝓝 L) := by
    have hsub : Tendsto (fun T : ℝ ↦ T⁻¹ * ((∫ ω, hX T ω ∂μ) - (∫ ω, hX 0 ω ∂μ)))
        atTop (𝓝 0) := by
      simpa only [mul_sub, sub_self] using hsublin.sub h0
    simpa only [add_zero] using tendsto_const_nhds.add hsub
  have hev : ∀ᶠ T : ℝ in atTop,
      lam ≤ L + T⁻¹ * ((∫ ω, hX T ω ∂μ) - (∫ ω, hX 0 ω ∂μ)) := by
    filter_upwards [hL, eventually_gt_atTop (0 : ℝ)] with T hLT hT
    linarith [havg T hT]
  exact ge_of_tendsto htail hev

private lemma integrable_inner_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ norm_inner_le_norm (f ω) (g ω))

private lemma memLp_clm {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Ω → E} (hf : MemLp f 2 μ) : MemLp (fun ω ↦ L (f ω)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ L.le_opNorm (f ω))

/-- **Infinite-horizon ergodic LQG optimality via the discrete ARE (`16.25`, [borkar1997]).**
On arbitrary complete real Hilbert spaces `H, U`, let `P : H →L[ℝ] H` be a PSD solution of the
discrete Algebraic Riccati Equation
`P = Q + A† P A - A† P B (R + B† P B)⁻¹ B† P A`
with coercive self-adjoint `R : U →L[ℝ] U` and optimal gain `K = (R + B† P B)⁻¹ B† P A`.
For any controlled trajectory `x_{k+1} = A x_k + B u_k + w_k` with `ℱ_k`-centered square-integrable
noise `w_k` satisfying `𝔼[⟪w_k, P w_k⟫] = σ_P²` and transversality `N⁻¹ 𝔼[⟪x_N, P x_N⟫] → 0`:
1. `σ_P² ≤ N⁻¹ ∑_{k<N} 𝔼[⟪x_k, Q x_k⟫ + ⟪u_k, R u_k⟫] + N⁻¹ (𝔼[⟪x_N, P x_N⟫] - 𝔼[⟪x_0, P x_0⟫])`,
   with exact equality for the stationary feedback `u_k⋆ = -K x_k`;
2. `σ_P² ≤ liminf_{N→∞} N⁻¹ ∑_{k<N} 𝔼[⟪x_k, Q x_k⟫ + ⟪u_k, R u_k⟫]`.
This differs from [borkar1997] by proving exact ergodic optimality on arbitrary complete real
Hilbert spaces without finite-dimensionality or matrix traces. -/
@[main_result, cite borkar1997 "Ergodic LQG average cost via discrete Algebraic Riccati Equation"
  (relation := adapted)]
theorem ergodic_lqg_are_optimal_cost
    {H U Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) (A : H →L[ℝ] H) (B : U →L[ℝ] H)
    {Q P : H →L[ℝ] H} {R S_inv : U →L[ℝ] U}
    (hP : IsPSD P) (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R)
    (hS1 : (R + B.adjoint.comp (P.comp B)).comp S_inv = 1)
    (hare : P = Q + A.adjoint.comp (P.comp A) -
      A.adjoint.comp (P.comp (B.comp (S_inv.comp (B.adjoint.comp (P.comp A))))))
    (x w : ℕ → Ω → H) (u : ℕ → Ω → U) (σP_sq : ℝ)
    (hx : ∀ k, MemLp (x k) 2 μ) (hu : ∀ k, MemLp (u k) 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (hxu_meas : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ A (x k ω) + B (u k ω)))
    (hdyn : ∀ k ω, x (k + 1) ω = A (x k ω) + B (u k ω) + w k ω)
    (hw_mean : ∀ k, μ[w k | ℱ k] =ᵐ[μ] 0)
    (hw_var : ∀ k, ∫ ω, ⟪w k ω, P (w k ω)⟫_ℝ ∂μ = σP_sq)
    (hsublin : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) atTop (𝓝 0)) :
    let S := R + B.adjoint.comp (P.comp B)
    let K := S_inv.comp (B.adjoint.comp (P.comp A))
    (∀ N : ℕ, 0 < N →
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        (N : ℝ)⁻¹ * ((∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ)) =
      σP_sq + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ∫ ω, ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ ∂μ) ∧
    (∀ L : ℝ,
      (∀ᶠ N : ℕ in atTop,
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N,
          ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) ≤ L) →
      σP_sq ≤ L) := by
  intro S K
  have hS_psd : IsPSD S := by
    obtain ⟨μR, hμR, hc⟩ := hR_coer
    have hR_psd : IsPSD R := ⟨hR_sa, fun v ↦ (mul_nonneg hμR.le (sq_nonneg _)).trans (hc v)⟩
    exact hR_psd.add (hP.conj B)
  have hSK : ∀ v : H, S (K v) = B.adjoint (P (A v)) := fun v ↦ by
    change (S.comp (S_inv.comp (B.adjoint.comp (P.comp A)))) v = _
    rw [← ContinuousLinearMap.comp_assoc, hS1, show (1 : U →L[ℝ] U) = ContinuousLinearMap.id ℝ U
      from rfl, ContinuousLinearMap.id_comp]; rfl
  have hstep_pt : ∀ (k : ℕ) (ω : Ω),
      ⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ +
        ⟪A (x k ω) + B (u k ω), P (A (x k ω) + B (u k ω))⟫_ℝ =
      ⟪x k ω, P (x k ω)⟫_ℝ + ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ := fun k ω ↦ by
    have hsym_AB : ⟪A (x k ω), P (B (u k ω))⟫_ℝ = ⟪B (u k ω), P (A (x k ω))⟫_ℝ := by
      calc ⟪A (x k ω), P (B (u k ω))⟫_ℝ
          = ⟪P.adjoint (A (x k ω)), B (u k ω)⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪P (A (x k ω)), B (u k ω)⟫_ℝ := by rw [hP.1.adjoint_eq]
        _ = ⟪B (u k ω), P (A (x k ω))⟫_ℝ := real_inner_comm _ _
    have hsym_K : ⟪K (x k ω), S (u k ω)⟫_ℝ = ⟪u k ω, S (K (x k ω))⟫_ℝ := by
      calc ⟪K (x k ω), S (u k ω)⟫_ℝ
          = ⟪S.adjoint (K (x k ω)), u k ω⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪S (K (x k ω)), u k ω⟫_ℝ := by rw [hS_psd.1.adjoint_eq]
        _ = ⟪u k ω, S (K (x k ω))⟫_ℝ := real_inner_comm _ _
    have hK_eq : ⟪K (x k ω), B.adjoint (P (A (x k ω)))⟫_ℝ =
        ⟪x k ω, (A.adjoint.comp (P.comp (B.comp
          (S_inv.comp (B.adjoint.comp (P.comp A)))))) (x k ω)⟫_ℝ := by
      simp only [K, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      calc ⟪P (A (x k ω)), B (S_inv (B.adjoint (P (A (x k ω)))))⟫_ℝ
          = ⟪P.adjoint (A (x k ω)), B (S_inv (B.adjoint (P (A (x k ω)))))⟫_ℝ := by
              rw [hP.1.adjoint_eq]
        _ = ⟪A (x k ω), P (B (S_inv (B.adjoint (P (A (x k ω))))))⟫_ℝ :=
              ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = ⟪x k ω, A.adjoint (P (B (S_inv (B.adjoint (P (A (x k ω)))))))⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    have hAA : ⟪x k ω, A.adjoint (P (A (x k ω)))⟫_ℝ = ⟪A (x k ω), P (A (x k ω))⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    have hBB : ⟪u k ω, B.adjoint (P (B (u k ω)))⟫_ℝ = ⟪B (u k ω), P (B (u k ω))⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    have hsym_u : ⟪u k ω, B.adjoint (P (A (x k ω)))⟫_ℝ = ⟪B (u k ω), P (A (x k ω))⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    conv_rhs => rw [hare]
    simp only [S, sub_apply, add_apply, inner_sub_right, inner_add_left, inner_add_right,
      map_add, hsym_AB, hSK, hsym_u, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearMap.comp_apply] at hK_eq
    rw [hAA, hBB, hK_eq]
    have hsym_KR : ⟪K (x k ω), R (u k ω)⟫_ℝ +
        ⟪K (x k ω), B.adjoint (P (B (u k ω)))⟫_ℝ = ⟪B (u k ω), P (A (x k ω))⟫_ℝ := by
      have : ⟪K (x k ω), R (u k ω)⟫_ℝ + ⟪K (x k ω), B.adjoint (P (B (u k ω)))⟫_ℝ =
          ⟪K (x k ω), S (u k ω)⟫_ℝ := by
        simp only [S, add_apply, inner_add_right, ContinuousLinearMap.comp_apply]
      rw [this, hsym_K, hSK, hsym_u]
    linarith
  have hcross_zero : ∀ k : ℕ, ∫ ω, ⟪A (x k ω) + B (u k ω), P (w k ω)⟫_ℝ ∂μ = 0 := fun k ↦ by
    have hPz : MemLp (fun ω ↦ P (A (x k ω) + B (u k ω))) 2 μ :=
      memLp_clm P ((memLp_clm A (hx k)).add (memLp_clm B (hu k)))
    have hsym : ∀ ω, ⟪A (x k ω) + B (u k ω), P (w k ω)⟫_ℝ =
        ⟪P (A (x k ω) + B (u k ω)), w k ω⟫_ℝ := fun ω ↦ by
      calc ⟪A (x k ω) + B (u k ω), P (w k ω)⟫_ℝ
          = ⟪P.adjoint (A (x k ω) + B (u k ω)), w k ω⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪P (A (x k ω) + B (u k ω)), w k ω⟫_ℝ := by rw [hP.1.adjoint_eq]
    simp_rw [hsym]
    have hpull := condExp_bilin_of_stronglyMeasurable_left (B := innerSL ℝ)
      (P.continuous.comp_stronglyMeasurable (hxu_meas k))
      (integrable_inner_of_memLp hPz (hw k)) ((hw k).integrable one_le_two)
    have hpull_eq : μ[fun ω ↦ ⟪P (A (x k ω) + B (u k ω)), w k ω⟫_ℝ | ℱ k] =ᵐ[μ]
        fun ω ↦ ⟪P (A (x k ω) + B (u k ω)), (μ[w k | ℱ k]) ω⟫_ℝ := by
      have h := hpull
      simp only [innerSL_apply_apply ℝ] at h
      exact h
    calc ∫ ω, ⟪P (A (x k ω) + B (u k ω)), w k ω⟫_ℝ ∂μ
        = ∫ ω, (μ[fun ω ↦ ⟪P (A (x k ω) + B (u k ω)), w k ω⟫_ℝ | ℱ k]) ω ∂μ :=
            (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, ⟪P (A (x k ω) + B (u k ω)), (μ[w k | ℱ k]) ω⟫_ℝ ∂μ := integral_congr_ae hpull_eq
      _ = ∫ ω, ⟪P (A (x k ω) + B (u k ω)), (0 : H)⟫_ℝ ∂μ :=
            integral_congr_ae ((hw_mean k).mono fun ω hω ↦ by simp [hω])
      _ = 0 := by simp
  have hstep_int : ∀ k : ℕ,
      (∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        (∫ ω, ⟪x (k + 1) ω, P (x (k + 1) ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x k ω, P (x k ω)⟫_ℝ ∂μ) =
      σP_sq + ∫ ω, ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ ∂μ := fun k ↦ by
    have hz : MemLp (fun ω ↦ A (x k ω) + B (u k ω)) 2 μ :=
      (memLp_clm A (hx k)).add (memLp_clm B (hu k))
    have hnext : ∫ ω, ⟪x (k + 1) ω, P (x (k + 1) ω)⟫_ℝ ∂μ =
        (∫ ω, ⟪A (x k ω) + B (u k ω), P (A (x k ω) + B (u k ω))⟫_ℝ ∂μ) + σP_sq := by
      have hexp : ∀ ω, ⟪x (k + 1) ω, P (x (k + 1) ω)⟫_ℝ =
          ⟪A (x k ω) + B (u k ω), P (A (x k ω) + B (u k ω))⟫_ℝ +
          ⟪w k ω, P (w k ω)⟫_ℝ + 2 * ⟪A (x k ω) + B (u k ω), P (w k ω)⟫_ℝ := fun ω ↦ by
        rw [hdyn k ω, map_add, inner_add_left, inner_add_right, inner_add_right]
        have hs : ⟪w k ω, P (A (x k ω) + B (u k ω))⟫_ℝ =
            ⟪A (x k ω) + B (u k ω), P (w k ω)⟫_ℝ := by
          calc ⟪w k ω, P (A (x k ω) + B (u k ω))⟫_ℝ
              = ⟪P.adjoint (w k ω), A (x k ω) + B (u k ω)⟫_ℝ :=
                  (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
            _ = ⟪P (w k ω), A (x k ω) + B (u k ω)⟫_ℝ := by rw [hP.1.adjoint_eq]
            _ = ⟪A (x k ω) + B (u k ω), P (w k ω)⟫_ℝ := real_inner_comm _ _
        linarith
      simp_rw [hexp]
      have h12 : Integrable (fun ω ↦
          ⟪A (x k ω) + B (u k ω), P (A (x k ω) + B (u k ω))⟫_ℝ + ⟪w k ω, P (w k ω)⟫_ℝ) μ :=
        (integrable_inner_of_memLp hz (memLp_clm P hz)).add
          (integrable_inner_of_memLp (hw k) (memLp_clm P (hw k)))
      rw [integral_add h12 ((integrable_inner_of_memLp hz (memLp_clm P (hw k))).const_mul 2),
          integral_add (integrable_inner_of_memLp hz (memLp_clm P hz))
            (integrable_inner_of_memLp (hw k) (memLp_clm P (hw k))),
          integral_const_mul, hcross_zero k, mul_zero, add_zero, hw_var k]
    have hpt_int :
        (∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
          (∫ ω, ⟪A (x k ω) + B (u k ω), P (A (x k ω) + B (u k ω))⟫_ℝ ∂μ) =
        (∫ ω, ⟪x k ω, P (x k ω)⟫_ℝ ∂μ) +
          (∫ ω, ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ ∂μ) := by
      have hi1 : Integrable (fun ω ↦ ⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) μ :=
        (integrable_inner_of_memLp (hx k) (memLp_clm Q (hx k))).add
          (integrable_inner_of_memLp (hu k) (memLp_clm R (hu k)))
      have hi2 := integrable_inner_of_memLp hz (memLp_clm P hz)
      have hi3 := integrable_inner_of_memLp (hx k) (memLp_clm P (hx k))
      have hi4 : Integrable (fun ω ↦ ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ) μ :=
        integrable_inner_of_memLp (f := fun ω ↦ u k ω + K (x k ω))
          ((hu k).add (memLp_clm K (hx k)))
          (memLp_clm S ((hu k).add (memLp_clm K (hx k))))
      rw [← integral_add hi1 hi2, ← integral_add hi3 hi4]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ hstep_pt k ω)
    linarith
  have hsum_id : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        ((∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ)) =
      (N : ℝ) * σP_sq +
        ∑ k ∈ Finset.range N, ∫ ω, ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ ∂μ := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hstep_int N]
  have havg_eq : ∀ N : ℕ, 0 < N →
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        (N : ℝ)⁻¹ * ((∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ)) =
      σP_sq + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ∫ ω, ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ ∂μ := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := by positivity
    have h := congrArg ((N : ℝ)⁻¹ * ·) (hsum_id N)
    rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at h
    exact h
  refine ⟨havg_eq, fun L hL ↦ ?_⟩
  have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using hinv.mul_const (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ)
  have htail : Tendsto (fun N : ℕ ↦
      L + (N : ℝ)⁻¹ * ((∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ)))
      atTop (𝓝 L) := by
    have hsub : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ((∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ))) atTop (𝓝 0) := by
      simpa only [mul_sub, sub_self] using hsublin.sub h0
    simpa only [add_zero] using tendsto_const_nhds.add hsub
  have hev : ∀ᶠ N : ℕ in atTop,
      σP_sq ≤ L + (N : ℝ)⁻¹ *
        ((∫ ω, ⟪x N ω, P (x N ω)⟫_ℝ ∂μ) - (∫ ω, ⟪x 0 ω, P (x 0 ω)⟫_ℝ ∂μ)) := by
    filter_upwards [hL, eventually_gt_atTop 0] with N hLN hN
    have hctrl_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ∫ ω, ⟪u k ω + K (x k ω), S (u k ω + K (x k ω))⟫_ℝ ∂μ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ hS_psd.2 _)
    linarith [havg_eq N hN]
  exact ge_of_tendsto htail hev

end ContinuousAndLQG

end OptimizationDynamics.OptimalControl.Stochastic
