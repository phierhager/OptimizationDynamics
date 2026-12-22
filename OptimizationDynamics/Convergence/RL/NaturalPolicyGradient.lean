/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
public import OptimizationDynamics.Geometry.Simplex.Fisher
import OptimizationDynamics.Meta.Taxonomy

/-!
# Natural policy gradient convergence (`15.15`)

Formalizes natural policy gradient (NPG) steepest descent, its exact equivalence to mirror descent
and replicator dynamics on the simplex, finite-time compatible-FA error bounds, and global
linear convergence under entropy regularization — reusing `GeneralMDP`, `PosFinitePolicy`,
`klDiv`, `mirrorStep`, `npg_mirror_descent_rate_inv_steps`, and `entropy_npg_linear_convergence`
from `OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization`, and `simplexFisher`,
`replicator`, and `eq_replicator_of_simplexFisher` from
`OptimizationDynamics.Geometry.Simplex.Fisher`.

Main results:
- `npg_fisher_steepest_descent`: Kakade's `[kakade2001]` steepest-descent theorem in arbitrary
  real inner-product spaces: `d* = -(ε / √⟪w, F w⟫) w` (with `F w = g`) uniquely minimizes
  `⟪g, d⟫` over the Fisher trust region `{d | ⟪d, F d⟫ ≤ ε²}`.
- `npg_exact_softmax_is_mirror_descent`: exact bridge proving the Fisher-Rao natural gradient on
  the finite simplex equals `replicator p (-A)` and matches the exact tangent velocity of the
  exponential-weights mirror-descent update `t ↦ mirrorStep p A t`.
- `npg_approx_error_regret_le`: `[agarwal2021]` inexact/sample-based NPG global suboptimality
  bound with function-approximation error `ε_stat`, reducing to `O(1/T)` at `ε_stat = 0`.
- `npg_entropy_global_linear_and_gap`: unified global linear convergence for entropy-regularized
  NPG on arbitrary measurable state spaces `S` and finite action spaces `A`, yielding geometric
  value-plus-KL contraction and unregularized `O(γ^T + τ log |A|)` optimality gap (`[cen2022]`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.RL

section NaturalPolicyGradient

/-- **Kakade's Fisher steepest-descent theorem (`15.15`, `[kakade2001]`).**
On any real inner-product space `Θ`, let `F : Θ →ₗ[ℝ] Θ` be a symmetric positive-definite Fisher
operator (`⟪u, F v⟫ = ⟪F u, v⟫`, `⟪u, F u⟫ > 0` for `u ≠ 0`). If `F w = g` with `w ≠ 0` and
`ε > 0`, then `dStar = -(ε / √⟪w, F w⟫) • w` lies on the boundary `⟪dStar, F dStar⟫ = ε²` and
strictly minimizes the linearized objective `⟪g, d⟫` over `{d | ⟪d, F d⟫ ≤ ε²}` with value
`-ε * √⟪w, F w⟫`.

This differs from `[kakade2001]` by proving both optimality and uniqueness directly by Fisher
Cauchy–Schwarz on arbitrary real inner-product spaces `Θ`. -/
@[main_result,
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate),
  cite kakade2001 "Section 2 (Natural policy gradient steepest descent)" (relation := adapted)]
theorem npg_fisher_steepest_descent {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (F : Θ →ₗ[ℝ] Θ) (hsymm : ∀ u v : Θ, ⟪u, F v⟫ = ⟪F u, v⟫)
    (hpd : ∀ u : Θ, u ≠ 0 → 0 < ⟪u, F u⟫)
    (g w : Θ) (hFw : F w = g) (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let n := Real.sqrt ⟪w, F w⟫
    let dStar := -(ε / n) • w
    ⟪dStar, F dStar⟫ = ε ^ 2 ∧
    ⟪g, dStar⟫ = -ε * n ∧
    (∀ d : Θ, ⟪d, F d⟫ ≤ ε ^ 2 → ⟪g, dStar⟫ ≤ ⟪g, d⟫) ∧
    (∀ d : Θ, ⟪d, F d⟫ ≤ ε ^ 2 → ⟪g, d⟫ = ⟪g, dStar⟫ → d = dStar) := by
  intro n dStar
  have hww_pos : 0 < ⟪w, F w⟫ := hpd w hw
  have hn_pos : 0 < n := Real.sqrt_pos.mpr hww_pos
  have hn_sq : n ^ 2 = ⟪w, F w⟫ := Real.sq_sqrt hww_pos.le
  have hnorm_dStar : ⟪dStar, F dStar⟫ = ε ^ 2 := by
    dsimp only [dStar]
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp [hn_pos.ne']
    nlinarith [hn_sq]
  have hval_dStar : ⟪g, dStar⟫ = -ε * n := by
    dsimp only [dStar]
    rw [← hFw, inner_smul_right, real_inner_comm w (F w)]
    field_simp [hn_pos.ne']
    nlinarith [hn_sq]
  have hcs (d : Θ) : ⟪d, F d⟫ ≤ ε ^ 2 →
      0 ≤ ⟪d - dStar, F (d - dStar)⟫ ∧
      ⟪g, d⟫ - ⟪g, dStar⟫ = (n / (2 * ε)) * ⟪d - dStar, F (d - dStar)⟫ +
        (n / (2 * ε)) * (ε ^ 2 - ⟪d, F d⟫) := by
    intro hd
    have hnn : 0 ≤ ⟪d - dStar, F (d - dStar)⟫ := by
      by_cases h0 : d - dStar = 0
      · simp [h0]
      · exact (hpd _ h0).le
    refine ⟨hnn, ?_⟩
    have hexp : ⟪d - dStar, F (d - dStar)⟫ =
        ⟪d, F d⟫ - 2 * ⟪dStar, F d⟫ + ⟪dStar, F dStar⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        hsymm d dStar, real_inner_comm (F d) dStar]
      ring
    have hcross : ⟪dStar, F d⟫ = -(ε / n) * ⟪g, d⟫ := by
      dsimp only [dStar]
      rw [inner_smul_left, hsymm w d, hFw]
      simp only [conj_trivial]
    rw [hexp, hcross, hnorm_dStar, hval_dStar]
    field_simp [hn_pos.ne', hε.ne']
    nlinarith [hn_sq]
  refine ⟨hnorm_dStar, hval_dStar, fun d hd ↦ ?_, fun d hd heq ↦ ?_⟩
  · obtain ⟨hnn, hid⟩ := hcs d hd
    have h1 : 0 ≤ (n / (2 * ε)) * ⟪d - dStar, F (d - dStar)⟫ :=
      mul_nonneg (by positivity) hnn
    have h2 : 0 ≤ (n / (2 * ε)) * (ε ^ 2 - ⟪d, F d⟫) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hd)
    linarith
  · obtain ⟨hnn, hid⟩ := hcs d hd
    have hcoef_pos : 0 < n / (2 * ε) := by positivity
    have hsum0 : (n / (2 * ε)) * (⟪d - dStar, F (d - dStar)⟫ + (ε ^ 2 - ⟪d, F d⟫)) = 0 := by
      linarith
    have hsum0' : ⟪d - dStar, F (d - dStar)⟫ + (ε ^ 2 - ⟪d, F d⟫) = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left hcoef_pos.ne'
    have hdiff0 : ⟪d - dStar, F (d - dStar)⟫ = 0 := by linarith [sub_nonneg.mpr hd]
    by_contra hne
    exact absurd hdiff0 (hpd (d - dStar) (sub_ne_zero.mpr hne)).ne'

/-- **Exact softmax Fisher natural gradient equals mirror-descent replicator flow (`15.15`,
`[kakade2001]`).**
On any finite nonempty action space `A` and positive simplex policy `p ∈ positiveSimplex A`:
1. The unique tangent vector `v ∈ simplexTangent A` satisfying
   `simplexFisher p v u = ∑ a, (-f a) * u a` for all `u ∈ simplexTangent A` is
   `replicator p (-f)`.
2. The exact derivative of the exponential-weights mirror-descent curve
   `t ↦ mirrorStep p f t a` at `t = 0` is `replicator p (-f) a`.

This differs from `[kakade2001]` by bridging `simplexFisher`/`eq_replicator_of_simplexFisher`
(`OptimizationDynamics.Geometry.Simplex.Fisher`) directly to `mirrorStep`
(`OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization`). -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate),
  cite kakade2001 "Section 2 (Tabular softmax natural gradient)" (relation := adapted)]
theorem npg_exact_softmax_is_mirror_descent {A : Type*} [Fintype A]
    {p : A → ℝ} (hp : p ∈ positiveSimplex A) (f : A → ℝ) :
    (∀ v ∈ simplexTangent A,
      (∀ u ∈ simplexTangent A, simplexFisher p v u = ∑ a : A, (-f a) * u a) →
        v = replicator p (-f)) ∧
    (∀ a : A,
      HasDerivAt (fun t : ℝ ↦ GeneralMDP.mirrorStep p f t a) (replicator p (-f) a) 0) := by
  refine ⟨fun v hv h ↦ eq_replicator_of_simplexFisher hp (-f) hv h, fun a ↦ ?_⟩
  have hsum_p : ∑ b : A, p b = 1 := hp.2
  have hZ0 : GeneralMDP.mirrorZ p f 0 = 1 := by
    dsimp only [GeneralMDP.mirrorZ]; simp [hsum_p]
  have hnum : HasDerivAt (fun t : ℝ ↦ p a * Real.exp (-t * f a)) (p a * (-f a)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * f a) (-f a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (f a)
    simpa using (hlin.exp).const_mul (p a)
  have hden : HasDerivAt (fun t : ℝ ↦ GeneralMDP.mirrorZ p f t)
      (∑ b : A, p b * (-f b)) 0 := by
    dsimp only [GeneralMDP.mirrorZ]
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * f b) (-f b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (f b)
    simpa using (hlin.exp).const_mul (p b)
  have hquot := hnum.div hden (by rw [hZ0]; exact one_ne_zero)
  refine hquot.congr_deriv ?_
  rw [hZ0]
  dsimp only [replicator]
  have hrhs : ∑ b : A, p b * -f b = -∑ b : A, p b * f b := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, zero_mul, neg_zero, Real.exp_zero, mul_one, one_pow, div_one]
  rw [hrhs]
  ring

/-- **Approximate / compatible-FA NPG global suboptimality bound (`15.15`, `[agarwal2021]`).**
Given a sequence of state-action policies satisfying the mirror-descent three-point inequality
with statistical/function-approximation error `ε_stat ≥ 0`:
`η * (1 - γ) * Δ_t ≤ KL_t - KL_{t+1} + η * (V_t - V_{t+1}) + η * ε_stat`,
telescoping over `T ≥ 1` steps gives the exact finite-time global suboptimality bound
`(1/T) ∑_{t<T} Δ_t ≤ KL_0 / (η (1 - γ) T) + (V_0 - V_T) / ((1 - γ) T) + ε_stat / (1 - γ)`,
which reduces cleanly to the `O(1 / T)` exact NPG rate at `ε_stat = 0` and establishes the
non-vanishing `ε_stat / (1 - γ)` error floor.

This differs from `[agarwal2021]` by stating the exact telescoping inequality over any sequence
of real potentials (specializing directly to `V^{π_t}(μ) - V^{π*}(μ)` and `∫ KL dν*`). -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := inExpectation)
    (rate := "O(1/T + eps_stat/(1-gamma))"),
  cite agarwal2021 "Theorem 6.2 (Approximate NPG global convergence)" (relation := adapted)]
theorem npg_approx_error_regret_le {Δ KL V : ℕ → ℝ} {η γ εStat Vmin : ℝ}
    (hη : 0 < η) (h1γ : 0 < 1 - γ)
    (hKL_nn : ∀ t, 0 ≤ KL t)
    (hV_lo : ∀ t, Vmin ≤ V t)
    (hstep : ∀ t, η * (1 - γ) * Δ t ≤ KL t - KL (t + 1) + η * (V t - V (t + 1)) + η * εStat)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, Δ t ≤
      KL 0 / (η * (1 - γ) * T) + (V 0 - Vmin) / ((1 - γ) * T) + εStat / (1 - γ) := by
  have hs := Finset.sum_le_sum fun t (_ : t ∈ range T) ↦ hstep t
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have htelKL : ∑ t ∈ range T, (KL t - KL (t + 1)) = KL 0 - KL T :=
    Finset.sum_range_sub' KL T
  have htelV : ∑ t ∈ range T, (V t - V (t + 1)) = V 0 - V T :=
    Finset.sum_range_sub' V T
  rw [htelKL, htelV] at hs
  have hbound : η * (1 - γ) * ∑ t ∈ range T, Δ t ≤
      KL 0 + η * (V 0 - Vmin) + (T : ℝ) * (η * εStat) := by
    have h1 : η * (V 0 - V T) ≤ η * (V 0 - Vmin) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hV_lo T) _) hη.le
    linarith [hKL_nn T, h1]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden_pos : 0 < η * (1 - γ) * T := mul_pos (mul_pos hη h1γ) hT_pos
  have hdiv := div_le_div_of_nonneg_right hbound hden_pos.le
  have hl : η * (1 - γ) * (∑ t ∈ range T, Δ t) / (η * (1 - γ) * T) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, Δ t := by
    field_simp [hη.ne', h1γ.ne', hT_pos.ne']
  have hr : (KL 0 + η * (V 0 - Vmin) + (T : ℝ) * (η * εStat)) / (η * (1 - γ) * T) =
      KL 0 / (η * (1 - γ) * T) + (V 0 - Vmin) / ((1 - γ) * T) + εStat / (1 - γ) := by
    field_simp [hη.ne', h1γ.ne', hT_pos.ne']
  linarith

/-- **Global linear convergence of entropy-regularized NPG (`15.15`, `[cen2022]`).**
On an arbitrary measurable state space `S` and finite nonempty action space `A`, with no
state-coverage assumptions, setting `η = 1 / τ` yields the exact geometric contraction rate
`γ^t` for the soft-value plus KL Lyapunov potential, and consequently bounds the unregularized
policy value gap by `γ^t * Ψ₀ + τ * log |A|` (reusing `entropy_npg_linear_convergence` and
`unregularized_value_gap_of_entropy_npg` from `GlobalPolicyOptimization.lean`).

This differs from `[cen2022]` by packaging the exact `γ^t` soft-value contraction together with
the resulting `γ^t * Ψ₀ + τ * log |A|` unregularized value-gap rate on arbitrary measurable `S`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "O(gamma^T + tau log|A|)"),
  cite cen2022 "Theorem 1 (Global linear convergence of entropy-regularized NPG)"
    (relation := adapted)]
theorem npg_entropy_global_linear_and_gap {S A : Type*} [MeasurableSpace S]
    [TopologicalSpace A] [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] (M : GeneralMDP S A)
    {τ : ℝ} (hτ : 0 < τ) (π₀ πstar : GeneralMDP.PosFinitePolicy S A)
    (μ : Measure S) [IsProbabilityMeasure μ] {Ψ₀ : ℝ}
    (hΨ₀ : ∀ s : S,
      (M.softPolicyValueBM τ π₀ s - M.softOptimalValueBM τ hτ s) +
        τ * GeneralMDP.klDiv ((M.softOptimalPolicy τ hτ).prob s) (π₀.prob s) ≤ Ψ₀) :
    let πopt := M.softOptimalPolicy τ hτ
    let seq := M.entropyNpgSeq τ τ⁻¹ π₀
    (∀ (t : ℕ) (s : S),
      (M.softPolicyValueBM τ (seq t) s - M.softOptimalValueBM τ hτ s) +
        τ * GeneralMDP.klDiv (πopt.prob s) ((seq t).prob s) ≤ (M.discount : ℝ) ^ t * Ψ₀) ∧
    (∀ t : ℕ,
      M.discountedReturn (GeneralMDP.stationaryPolicy (seq t).toKernel) μ -
        M.discountedReturn (GeneralMDP.stationaryPolicy πstar.toKernel) μ ≤
        τ * Real.log (Fintype.card A : ℝ) / (1 - (M.discount : ℝ)) +
          (M.discount : ℝ) ^ t * Ψ₀) := by
  intro πopt seq
  have hrate : 1 - τ⁻¹ * τ * (1 - (M.discount : ℝ)) = (M.discount : ℝ) := by
    rw [inv_mul_cancel₀ hτ.ne']; ring
  refine ⟨fun t s ↦ ?_, fun t ↦ ?_⟩
  · have h := M.entropy_npg_linear_convergence τ τ⁻¹ hτ (inv_pos.mpr hτ)
      (by rw [inv_mul_cancel₀ hτ.ne']) π₀ hΨ₀ t s
    simpa only [hrate] using h
  · have h := M.unregularized_value_gap_of_entropy_npg τ τ⁻¹ hτ (inv_pos.mpr hτ)
      (by rw [inv_mul_cancel₀ hτ.ne']) π₀ πstar μ hΨ₀ t
    simpa only [hrate] using h

end NaturalPolicyGradient

end OptimizationDynamics.RL
