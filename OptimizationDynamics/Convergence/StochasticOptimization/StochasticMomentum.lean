/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Stochastic momentum and accelerated SGD bounds (`8.16`)

Finite-time convergence bounds in arbitrary Hilbert spaces `E` for stochastic heavy-ball
momentum and stochastic Nesterov acceleration (`[yan2018]`, `[polyak1964]`, `[lan2012]`):

1. **Nonconvex smooth stochastic heavy ball
   (`stochastic_heavy_ball_nonconvex_expected_gradient_sq_le`)**: Under `L`-smoothness and
   bounded conditional noise variance `E[‖ξ_t‖² | ℱ_t] ≤ σ²`, a momentum-shifted Lyapunov
   analysis yields `(1 / T) ∑_{t < T} E[‖∇f(x_t)‖²] = O((1 - β) / (η T) + η σ² / (1 - β)²)`
   (`[yan2018]`).
2. **Convex smooth stochastic heavy ball
   (`stochastic_heavy_ball_convex_ergodic_expected_objective_gap_le`)**: On convex `L`-smooth
   objectives, the ergodic objective gap satisfies
   `E[f(x̄_T) - f(x*)] = O((1 - β) / (η T) + β / ((1 - β) T) + η σ² / (1 - β))` (`[yan2018]`).
3. **Strongly convex stochastic heavy ball
   (`stochastic_heavy_ball_strongly_convex_const_step_mean_square_le`)**: Under `μ_s`-strong
   convexity and `L`-smoothness with small constant step size `η`, `E[‖x_T - x*‖²]` contracts
   geometrically to an `O(η σ²)` stationary neighborhood (`[polyak1964]`).
4. **Accelerated stochastic Nesterov (`stochastic_nesterov_convex_expected_objective_gap_le`)**:
   On convex `L`-smooth objectives with step size `0 < η ≤ 1 / (2 L)`, the stochastic Nesterov
   averaging scheme achieves the optimal `O(‖x₀ - x*‖² / (η T²) + η T σ²)` rate (`[lan2012]`).
-/

noncomputable section

set_option linter.style.longFile 2100

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section Helpers

private lemma shb_condExp_inner_zero {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (_hm : m ≤ mΩ)
    {u ξ : Ω → E} (hu_m : StronglyMeasurable[m] u)
    (hu : MemLp u 2 μ) (hξ : MemLp ξ 2 μ)
    (hξ₀ : μ[ξ | m] =ᵐ[μ] 0) : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | m] =ᵐ[μ] fun _ ↦ 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hξ.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hξ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪u ω, ξ ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ ω‖ ^ 2
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ ω‖)])
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := m) (innerSL ℝ)
    hu_m hint (hξ.integrable one_le_two)
  filter_upwards [h1, hξ₀] with ω hω h0
  change μ[fun ω' ↦ ⟪u ω', ξ ω'⟫_ℝ | m] ω = ⟪u ω, μ[ξ | m] ω⟫_ℝ at hω
  change μ[ξ | m] ω = 0 at h0
  rw [hω, h0, inner_zero_right]

private lemma shb_smooth_grad_sq_le_gap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {L : ℝ} (hL : 0 < L)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (xStar : E) (hf_min : ∀ u, f xStar ≤ f u) (u : E) :
    ‖grad u‖ ^ 2 ≤ 2 * L * (f u - f xStar) := by
  have h1 := hf_smooth u (u - (1 / L) • grad u)
  have hdiff : (u - (1 / L) • grad u) - u = -(1 / L) • grad u := by
    rw [sub_sub_cancel_left, neg_smul]
  rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L)] at h1
  have hfx := hf_min (u - (1 / L) • grad u)
  have heq : (1 / L) * ‖grad u‖ ^ 2 - (L / 2) * ((1 / L * ‖grad u‖) ^ 2) =
      (1 / (2 * L)) * ‖grad u‖ ^ 2 := by
    field_simp [hL.ne']; ring
  have hneg : -(1 / L) * ‖grad u‖ ^ 2 + (L / 2) * ((1 / L * ‖grad u‖) ^ 2) =
      -(1 / (2 * L)) * ‖grad u‖ ^ 2 := by
    field_simp [hL.ne']; ring
  have h2 : (1 / (2 * L)) * ‖grad u‖ ^ 2 ≤ f u - f xStar := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * L)
  calc ‖grad u‖ ^ 2 = (2 * L) * ((1 / (2 * L)) * ‖grad u‖ ^ 2) := by
        field_simp [hL.ne']
    _ ≤ 2 * L * (f u - f xStar) := h3

private lemma shb_lp2_sub {E Ω : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : MemLp (fun ω ↦ f ω - g ω) 2 μ :=
  hf.sub hg

private lemma shb_integrable_inner {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {u ξ : Ω → E} (hu : MemLp u 2 μ) (hξ : MemLp ξ 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ := by
  refine (hu.norm.integrable_sq.add hξ.norm.integrable_sq).mono'
    (hu.aestronglyMeasurable.inner hξ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ ω‖)])

private lemma shb_int_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ :=
  hf.add hg

private lemma shb_int_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω - g ω) μ :=
  hf.sub hg

end Helpers

section HeavyBall

/-- Stochastic heavy-ball momentum recursion in a normed space `E`:
`v (t + 1) ω = β • v t ω + G t (x t ω) ω` with `v 0 ω = 0`,
`x (t + 1) ω = x t ω - η • v (t + 1) ω`. -/
def stochasticHeavyBallIter {E Ω : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (η β : ℝ) (G : ℕ → E → Ω → E) (x₀ : E) : ℕ → Ω → E × E :=
  fun t ω ↦ Nat.rec (x₀, 0) (fun k prev ↦
    let vnext := β • prev.2 + G k prev.1 ω
    (prev.1 - η • vnext, vnext)) t

private lemma shb_lp2_setup {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {grad : E → E} {L fInf : ℝ} (η β : ℝ)
    (hL : 0 ≤ L)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (hf_inf : ∀ u, fInf ≤ f u)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ)
    (x₀ : E) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
    let v : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).2
    let z : ℕ → Ω → E := fun t ω ↦ x t ω - (η * β / (1 - β)) • v t ω
    (∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (z t)) ∧
    (∀ t, MemLp (x t) 2 μ ∧ MemLp (v t) 2 μ ∧ MemLp (z t) 2 μ ∧
      MemLp (grad ∘ x t) 2 μ ∧ Integrable (fun ω ↦ f (z t ω)) μ ∧
      Integrable (fun ω ↦ f (x t ω)) μ) := by
  dsimp only
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun v hv ↦ ?_⟩
    calc dist (grad v) (grad u) = ‖grad v - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖v - u‖ := hgrad_lip v u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm v u]
          exact mul_lt_mul' (by linarith) hv dist_nonneg (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
  let v : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).2
  let z : ℕ → Ω → E := fun t ω ↦ x t ω - (η * β / (1 - β)) • v t ω
  have hsm : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (z t) := fun t ↦ by
    have hxv : ∀ k, StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (v k) := fun k ↦ by
      induction k with
      | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
      | succ n ih =>
        have hx_m : StronglyMeasurable[ℱ (n + 1)] (x n) := ih.1.mono (ℱ.mono (Nat.le_succ n))
        have hv_m : StronglyMeasurable[ℱ (n + 1)] (v n) := ih.2.mono (ℱ.mono (Nat.le_succ n))
        have hg_m : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ G n (x n ω) ω) :=
          (hgrad_cont.comp_stronglyMeasurable hx_m).add (hξ_m n)
        have hvn : StronglyMeasurable[ℱ (n + 1)] (v (n + 1)) := (hv_m.const_smul β).add hg_m
        have hxn : StronglyMeasurable[ℱ (n + 1)] (x (n + 1)) := hx_m.sub (hvn.const_smul η)
        exact ⟨hxn, hvn⟩
    exact ⟨(hxv t).1, (hxv t).2, (hxv t).1.sub ((hxv t).2.const_smul (η * β / (1 - β)))⟩
  have hlp : ∀ t, MemLp (x t) 2 μ ∧ MemLp (v t) 2 μ ∧ MemLp (z t) 2 μ ∧
      MemLp (grad ∘ x t) 2 μ := fun t ↦ by
    induction t with
    | zero =>
      refine ⟨memLp_const x₀, memLp_const (0 : E),
        memLp_const (x₀ - (η * β / (1 - β)) • (0 : E)), memLp_const (grad x₀)⟩
    | succ k ih =>
      have hx_eq : x (k + 1) = fun ω ↦ x k ω - η • v (k + 1) ω := rfl
      have hv_eq : v (k + 1) = fun ω ↦ β • v k ω + (grad (x k ω) + ξ k ω) := rfl
      have hvn : MemLp (v (k + 1)) 2 μ := by
        rw [hv_eq]
        exact (ih.2.1.const_smul β).add (ih.2.2.2.add (hξ_lp2 k))
      have hxn : MemLp (x (k + 1)) 2 μ := by
        rw [hx_eq]
        exact ih.1.sub (hvn.const_smul η)
      have hzn : MemLp (z (k + 1)) 2 μ := hxn.sub (hvn.const_smul (η * β / (1 - β)))
      have hgn : MemLp (grad ∘ x (k + 1)) 2 μ := by
        have h1 : MemLp (fun ω ↦ ‖grad x₀‖ + L * ‖x (k + 1) ω - x₀‖) 2 μ :=
          (memLp_const ‖grad x₀‖).add ((hxn.sub (memLp_const x₀)).norm.const_mul L)
        refine h1.of_le
          (hgrad_cont.comp_stronglyMeasurable ((hsm (k + 1)).1.mono (ℱ.le _))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖grad (x (k + 1) ω)‖ ≤ ‖grad x₀‖ + ‖grad (x (k + 1) ω) - grad x₀‖ := by
              simpa only [add_sub_cancel] using norm_add_le (grad x₀) (grad (x (k + 1) ω) - grad x₀)
          _ ≤ ‖grad x₀‖ + L * ‖x (k + 1) ω - x₀‖ := add_le_add le_rfl (hgrad_lip _ _)
      exact ⟨hxn, hvn, hzn, hgn⟩
  have hf_int_gen : ∀ (y : ℕ → Ω → E), (∀ t, StronglyMeasurable[ℱ t] (y t)) →
      (∀ t, MemLp (y t) 2 μ) → ∀ t, Integrable (fun ω ↦ f (y t ω)) μ := fun y hysm hylp t ↦ by
    have hf_ub : ∀ ω, |f (y t ω)| ≤ |fInf| + |f x₀| + ‖grad x₀‖ * ‖y t ω - x₀‖ +
        (L / 2) * ‖y t ω - x₀‖ ^ 2 := fun ω ↦ by
      have hsm_f := hf_smooth x₀ (y t ω)
      have hcs : ⟪grad x₀, y t ω - x₀⟫_ℝ ≤ ‖grad x₀‖ * ‖y t ω - x₀‖ :=
        real_inner_le_norm _ _
      have hlo : -(|fInf| + |f x₀| + ‖grad x₀‖ * ‖y t ω - x₀‖ +
          (L / 2) * ‖y t ω - x₀‖ ^ 2) ≤ f (y t ω) := by
        have h1 : -|fInf| ≤ fInf := neg_abs_le fInf
        have h2 := hf_inf (y t ω)
        have h3 : 0 ≤ |f x₀| + ‖grad x₀‖ * ‖y t ω - x₀‖ + (L / 2) * ‖y t ω - x₀‖ ^ 2 := by
          positivity
        linarith
      have hhi : f (y t ω) ≤ |fInf| + |f x₀| + ‖grad x₀‖ * ‖y t ω - x₀‖ +
          (L / 2) * ‖y t ω - x₀‖ ^ 2 := by
        linarith [le_abs_self (f x₀), abs_nonneg fInf]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hydiff : MemLp (fun ω ↦ y t ω - x₀) 2 μ := (hylp t).sub (memLp_const x₀)
    have hdom : Integrable (fun ω ↦ |fInf| + |f x₀| + ‖grad x₀‖ * ‖y t ω - x₀‖ +
        (L / 2) * ‖y t ω - x₀‖ ^ 2) μ :=
      ((integrable_const (|fInf| + |f x₀|)).add
          ((hydiff.norm.integrable one_le_two).const_mul ‖grad x₀‖)).add
        (hydiff.norm.integrable_sq.const_mul (L / 2))
    refine hdom.mono'
      (hf_cont.comp_stronglyMeasurable ((hysm t).mono (ℱ.le t))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact hf_ub ω
  refine ⟨hsm, fun t ↦ ⟨(hlp t).1, (hlp t).2.1, (hlp t).2.2.1, (hlp t).2.2.2,
    hf_int_gen z (fun s ↦ (hsm s).2.2) (fun s ↦ (hlp s).2.2.1) t,
    hf_int_gen x (fun s ↦ (hsm s).1) (fun s ↦ (hlp s).1) t⟩⟩

private lemma shb_z_pt_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {L η β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη_nn : 0 ≤ η)
    (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    {xt zt znext vt ξt : E}
    (hz_diff : znext - zt = -(η / (1 - β)) • (grad xt + ξt))
    (hz_x_diff : zt - xt = -(η * β / (1 - β)) • vt) :
    let η_eff := η / (1 - β)
    f znext ≤
      f zt - (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ‖grad xt‖ ^ 2 +
        η_eff * (L * η * β / (1 - β)) ^ 2 * ‖vt‖ ^ 2 +
        (L / 2) * η_eff ^ 2 * ‖ξt‖ ^ 2 +
        ⟪(-η_eff) • grad xt, ξt⟫_ℝ +
        ⟪(-η_eff) • (grad zt - grad xt), ξt⟫_ℝ +
        ⟪((L / 2) * η_eff ^ 2 * 2) • grad xt, ξt⟫_ℝ := by
  intro η_eff
  have h1m : 0 < 1 - β := by linarith
  have hη_eff_nn : 0 ≤ η_eff := div_nonneg hη_nn h1m.le
  have hsm_f := hf_smooth zt znext
  rw [hz_diff] at hsm_f
  have hnorm2 : ‖-η_eff • (grad xt + ξt)‖ ^ 2 =
      η_eff ^ 2 * (‖grad xt‖ ^ 2 + 2 * ⟪grad xt, ξt⟫_ℝ + ‖ξt‖ ^ 2) := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hη_eff_nn, mul_pow, norm_add_sq_real]
  have hinner_split : ⟪grad zt, -η_eff • (grad xt + ξt)⟫_ℝ =
      -η_eff * ‖grad xt‖ ^ 2 + ⟪(-η_eff) • grad xt, ξt⟫_ℝ +
        ⟪(-η_eff) • (grad zt - grad xt), ξt⟫_ℝ +
        η_eff * ⟪grad zt - grad xt, -grad xt⟫_ℝ := by
    have h1 : grad zt = grad xt + (grad zt - grad xt) := by abel
    nth_rw 1 [h1]
    rw [inner_add_left, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left]
    rw [inner_neg_right]
    ring
  have hlip_term : η_eff * ⟪grad zt - grad xt, -grad xt⟫_ℝ ≤
      (η_eff / 4) * ‖grad xt‖ ^ 2 + η_eff * (L * η * β / (1 - β)) ^ 2 * ‖vt‖ ^ 2 := by
    have hcs : ⟪grad zt - grad xt, -grad xt⟫_ℝ ≤ (L * η * β / (1 - β) * ‖vt‖) * ‖grad xt‖ := by
      calc ⟪grad zt - grad xt, -grad xt⟫_ℝ
          ≤ ‖grad zt - grad xt‖ * ‖-grad xt‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖zt - xt‖) * ‖grad xt‖ := by
            rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hgrad_lip _ _) (norm_nonneg _)
        _ = (L * η * β / (1 - β) * ‖vt‖) * ‖grad xt‖ := by
            rw [hz_x_diff, norm_smul, norm_neg,
              Real.norm_of_nonneg (by positivity : 0 ≤ η * β / (1 - β))]
            ring
    have hy : (L * η * β / (1 - β) * ‖vt‖) * ‖grad xt‖ ≤
        (1 / 4) * ‖grad xt‖ ^ 2 + (L * η * β / (1 - β)) ^ 2 * ‖vt‖ ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖grad xt‖ - L * η * β / (1 - β) * ‖vt‖)]
    have h3 := mul_le_mul_of_nonneg_left (hcs.trans hy) hη_eff_nn
    linarith only [h3]
  have hL2 : (L / 2) * (η_eff ^ 2 * (‖grad xt‖ ^ 2 + 2 * ⟪grad xt, ξt⟫_ℝ + ‖ξt‖ ^ 2)) =
      ((L / 2) * η_eff ^ 2) * ‖grad xt‖ ^ 2 + ((L / 2) * η_eff ^ 2) * ‖ξt‖ ^ 2 +
        (L / 2) * (η_eff ^ 2 * (2 * ⟪grad xt, ξt⟫_ℝ)) := by ring
  have hquad_cross : (L / 2) * (η_eff ^ 2 * (2 * ⟪grad xt, ξt⟫_ℝ)) =
      ⟪((L / 2) * η_eff ^ 2 * 2) • grad xt, ξt⟫_ℝ := by
    rw [real_inner_smul_left]; ring
  calc f znext
      ≤ f zt + ⟪grad zt, -η_eff • (grad xt + ξt)⟫_ℝ +
          (L / 2) * ‖-η_eff • (grad xt + ξt)‖ ^ 2 := hsm_f
    _ = f zt + (-η_eff * ‖grad xt‖ ^ 2 + ⟪(-η_eff) • grad xt, ξt⟫_ℝ +
            ⟪(-η_eff) • (grad zt - grad xt), ξt⟫_ℝ +
            η_eff * ⟪grad zt - grad xt, -grad xt⟫_ℝ) +
          (((L / 2) * η_eff ^ 2) * ‖grad xt‖ ^ 2 + ((L / 2) * η_eff ^ 2) * ‖ξt‖ ^ 2 +
            ⟪((L / 2) * η_eff ^ 2 * 2) • grad xt, ξt⟫_ℝ) := by
        rw [hinner_split, hnorm2, hL2, hquad_cross]
    _ ≤ f zt + (-η_eff * ‖grad xt‖ ^ 2 + ⟪(-η_eff) • grad xt, ξt⟫_ℝ +
            ⟪(-η_eff) • (grad zt - grad xt), ξt⟫_ℝ +
            ((η_eff / 4) * ‖grad xt‖ ^ 2 + η_eff * (L * η * β / (1 - β)) ^ 2 * ‖vt‖ ^ 2)) +
          (((L / 2) * η_eff ^ 2) * ‖grad xt‖ ^ 2 + ((L / 2) * η_eff ^ 2) * ‖ξt‖ ^ 2 +
            ⟪((L / 2) * η_eff ^ 2 * 2) • grad xt, ξt⟫_ℝ) := by
        gcongr
    _ = _ := by ring

/-- **Stochastic heavy-ball smooth nonconvex stationarity bound (`8.16`).**
For stochastic heavy ball `v_{t+1} = β v_t + (∇f(x_t) + ξ_t)`, `x_{t+1} = x_t - η v_{t+1}` on an
`L`-smooth objective `f : E → ℝ` bounded below by `fInf`, with `0 ≤ β < 1`, martingale-difference
noise `ξ_t` satisfying `E[‖ξ_t‖² | ℱ_t] ≤ σ²`, and step size satisfying
`2 * L * (η / (1 - β)) + 4 * L² * η² * β² / (1 - β)⁴ ≤ 1`, the expected average gradient squared
norm obeys:
`(1 / T) ∑_{t < T} E[‖∇f(x_t)‖²] ≤ 2 (1 - β) (f x₀ - fInf) / (η T)`
plus `(L η / (1 - β) + 2 L² η² β² / (1 - β)³) σ²` (`[yan2018]`).

This differs from [yan2018] Theorem 1 by proving the bound in an arbitrary Hilbert space `E` using
conditional noise variance `E[‖ξ_t‖² | ℱ_t] ≤ σ²` directly via the momentum-shifted iterate
`z_t = x_t - (η β / (1 - β)) v_t`. -/
@[main_result,
  cite yan2018 "Theorem 1, nonconvex convergence of stochastic heavy-ball momentum"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := acceleratedGradient)
    (mode := inExpectation)
    (rate := "O((1 - β)/(η T) + η σ² / (1 - β)²) expected gradient norm squared")]
theorem stochastic_heavy_ball_nonconvex_expected_gradient_sq_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {grad : E → E} {L fInf η β σ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (_hσ : 0 ≤ σ)
    (hstep : 2 * L * (η / (1 - β)) + 4 * L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4 ≤ 1)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (hf_inf : ∀ u, fInf ≤ f u)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_var : ∀ t, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ t ω'‖ ^ 2 | ℱ t] ω ≤ σ ^ 2)
    (x₀ : E) (T : ℕ) (hT : 1 ≤ T) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
    ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
      2 * (1 - β) * (f x₀ - fInf) / (η * (T : ℝ)) +
        (L * η / (1 - β) + 2 * L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 3) * σ ^ 2 := by
  dsimp only
  let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
  let v : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).2
  let z : ℕ → Ω → E := fun t ω ↦ x t ω - (η * β / (1 - β)) • v t ω
  let η_eff : ℝ := η / (1 - β)
  have h1m : 0 < 1 - β := by linarith
  have hη_eff_pos : 0 < η_eff := div_pos hη h1m
  have hsetup := shb_lp2_setup η β hL hf_cont hgrad_lip hf_smooth hf_inf
    hξ_m hξ_lp2 x₀
  have hsm := hsetup.1
  have hlp := hsetup.2
  have hEξ2 : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun t ↦ by
    have h1 := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hξ_var t)
    rw [integral_condExp (ℱ.le t)] at h1
    simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul] using h1
  have hcross_zero : ∀ t (u : Ω → E), StronglyMeasurable[ℱ t] u → MemLp u 2 μ →
      Integrable (fun ω ↦ ⟪u ω, ξ t ω⟫_ℝ) μ ∧ ∫ ω, ⟪u ω, ξ t ω⟫_ℝ ∂μ = 0 := fun t u hum hulp ↦ by
    have hint : Integrable (fun ω ↦ ⟪u ω, ξ t ω⟫_ℝ) μ := by
      refine (hulp.norm.integrable_sq.add (hξ_lp2 t).norm.integrable_sq).mono'
        (hulp.aestronglyMeasurable.inner (hξ_lp2 t).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; change |⟪u ω, ξ t ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ t ω‖ ^ 2
      exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ t ω‖)])
    have hce := shb_condExp_inner_zero (ℱ.le t) hum hulp (hξ_lp2 t) (hξ_zero t)
    exact ⟨hint, by rw [← integral_condExp (ℱ.le t), integral_congr_ae hce, integral_zero]⟩
  have hv_recur : ∀ t, ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂μ ≤
      β * ∫ ω, ‖v t ω‖ ^ 2 ∂μ + (1 - β)⁻¹ * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ + σ ^ 2 := fun t ↦ by
    have hpt : ∀ ω, ‖v (t + 1) ω‖ ^ 2 =
        ‖β • v t ω + grad (x t ω)‖ ^ 2 + 2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ +
          ‖ξ t ω‖ ^ 2 := fun ω ↦ by
      have hv1 : v (t + 1) ω = (β • v t ω + grad (x t ω)) + ξ t ω := by
        change β • v t ω + (grad (x t ω) + ξ t ω) = _
        abel
      rw [hv1, norm_add_sq_real]
    have hconv_j : ∀ ω, ‖β • v t ω + grad (x t ω)‖ ^ 2 ≤
        β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 := fun ω ↦ by
      have heq : β • v t ω + grad (x t ω) =
          β • v t ω + (1 - β) • ((1 - β)⁻¹ • grad (x t ω)) := by
        rw [smul_smul, mul_inv_cancel₀ h1m.ne', one_smul]
      have hconv_n : ∀ (a b : E), ‖β • a + (1 - β) • b‖ ^ 2 ≤ β * ‖a‖ ^ 2 + (1 - β) * ‖b‖ ^ 2 :=
        fun a b ↦ by
          have h1 : ‖β • a + (1 - β) • b‖ ≤ β * ‖a‖ + (1 - β) * ‖b‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0,
              Real.norm_of_nonneg h1m.le])
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hβ0 h1m.le]
      have h3 := hconv_n (v t ω) ((1 - β)⁻¹ • grad (x t ω))
      rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), mul_pow] at h3
      have hinv : (1 - β) * ((1 - β)⁻¹ ^ 2 * ‖grad (x t ω)‖ ^ 2) =
          (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 := by
        field_simp [h1m.ne']
      linarith
    have hu_sm : StronglyMeasurable[ℱ t] (fun ω ↦ β • v t ω + grad (x t ω)) := by
      have hg_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
        refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
        calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
          _ ≤ L * ‖w - u‖ := hgrad_lip w u
          _ < (L + 1) * (δ / (L + 1)) := by
              rw [← dist_eq_norm w u]
              exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
          _ = δ := mul_div_cancel₀ δ (by positivity)
      exact ((hsm t).2.1.const_smul β).add (hg_cont.comp_stronglyMeasurable (hsm t).1)
    have hu_lp : MemLp (fun ω ↦ β • v t ω + grad (x t ω)) 2 μ :=
      ((hlp t).2.1.const_smul β).add (hlp t).2.2.2.1
    have hc := hcross_zero t _ hu_sm hu_lp
    have hi_lhs : Integrable (fun ω ↦ ‖v (t + 1) ω‖ ^ 2) μ := (hlp (t + 1)).2.1.norm.integrable_sq
    have hi_v : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2) μ := (hlp t).2.1.norm.integrable_sq.const_mul β
    have hi_g : Integrable (fun ω ↦ (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2) μ :=
      (hlp t).2.2.2.1.norm.integrable_sq.const_mul (1 - β)⁻¹
    have hi_vg : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2) μ :=
      shb_int_add hi_v hi_g
    have hi_c : Integrable (fun ω ↦ 2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ) μ :=
      hc.1.const_mul 2
    have hi_vgc : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 +
        2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ) μ := shb_int_add hi_vg hi_c
    have hi_xi : Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ := (hξ_lp2 t).norm.integrable_sq
    have hi_rhs : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 +
        2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2) μ := shb_int_add hi_vgc hi_xi
    have hpt2 : ∀ ω, ‖v (t + 1) ω‖ ^ 2 ≤ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 +
        2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2 := fun ω ↦ by
      linarith [hpt ω, hconv_j ω]
    have hint := integral_mono_ae hi_lhs hi_rhs (ae_of_all _ hpt2)
    rw [integral_add hi_vgc hi_xi, integral_add hi_vg hi_c, integral_add hi_v hi_g,
      integral_const_mul, integral_const_mul, integral_const_mul, hc.2, mul_zero, add_zero] at hint
    linarith [hEξ2 t]
  have hv_sum : ∑ t ∈ range T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤
      (1 - β)⁻¹ ^ 2 * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ +
        (T : ℝ) / (1 - β) * σ ^ 2 := by
    have haux : (1 - β) * ∑ t ∈ range T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤
        (1 - β)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ + (T : ℝ) * σ ^ 2 := by
      have htele_v : ∀ n : ℕ,
          (1 - β) * ∑ t ∈ range n, ∫ ω, ‖v t ω‖ ^ 2 ∂μ + ∫ ω, ‖v n ω‖ ^ 2 ∂μ ≤
            (1 - β)⁻¹ * ∑ t ∈ range n, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ + (n : ℝ) * σ ^ 2 := by
        intro n
        induction n with
        | zero => simp [v, stochasticHeavyBallIter]
        | succ k ih =>
          rw [sum_range_succ, sum_range_succ]
          have hvk := hv_recur k
          push_cast
          linarith
      have hvT_nn : 0 ≤ ∫ ω, ‖v T ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [htele_v T]
    have h1 := div_le_div_of_nonneg_right haux h1m.le
    rw [mul_div_cancel_left₀ _ h1m.ne'] at h1
    refine h1.trans_eq ?_
    rw [add_div, div_eq_mul_inv ((1 - β)⁻¹ * _), div_eq_mul_inv ((T : ℝ) * σ ^ 2),
      div_eq_mul_inv (T : ℝ), sq]; ring
  have hz_one_step : ∀ t, ∫ ω, f (z (t + 1) ω) ∂μ ≤
      ∫ ω, f (z t ω) ∂μ - (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ +
        η_eff * (L * η * β / (1 - β)) ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
        (L / 2) * η_eff ^ 2 * σ ^ 2 := fun t ↦ by
    have hz_diff : ∀ ω, z (t + 1) ω - z t ω = -η_eff • (grad (x t ω) + ξ t ω) := fun ω ↦ by
      have hx1 : x (t + 1) ω = x t ω - η • v (t + 1) ω := rfl
      have hv1 : v (t + 1) ω = β • v t ω + (grad (x t ω) + ξ t ω) := rfl
      dsimp [z]
      rw [hx1, hv1]
      have hmod :
          (x t ω - η • (β • v t ω + (grad (x t ω) + ξ t ω)) -
              (η * β / (1 - β)) • (β • v t ω + (grad (x t ω) + ξ t ω))) -
            (x t ω - (η * β / (1 - β)) • v t ω) =
          (η * β / (1 - β) * (1 - β) - η * β) • v t ω +
            (-(η + η * β / (1 - β))) • (grad (x t ω) + ξ t ω) := by module
      have hcoef2 : -(η + η * β / (1 - β)) = -η_eff := by
        dsimp [η_eff]; field_simp [h1m.ne']; ring
      rw [hmod, div_mul_cancel₀ _ h1m.ne', sub_self, zero_smul, zero_add, hcoef2]
    have hg_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
      refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
      calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
        _ ≤ L * ‖w - u‖ := hgrad_lip w u
        _ < (L + 1) * (δ / (L + 1)) := by
            rw [← dist_eq_norm w u]; exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hc1 := hcross_zero t (fun ω ↦ (-η_eff) • grad (x t ω))
      ((hg_cont.comp_stronglyMeasurable (hsm t).1).const_smul (-η_eff))
      ((hlp t).2.2.2.1.const_smul (-η_eff))
    have hc2 := hcross_zero t (fun ω ↦ (-η_eff) • (grad (z t ω) - grad (x t ω)))
      (((hg_cont.comp_stronglyMeasurable (hsm t).2.2).sub
        (hg_cont.comp_stronglyMeasurable (hsm t).1)).const_smul (-η_eff))
      (by
        have hlip_lp : MemLp (fun ω ↦ L * ‖z t ω - x t ω‖) 2 μ :=
          ((hlp t).2.2.1.sub (hlp t).1).norm.const_mul L
        refine (hlip_lp.of_le ((hg_cont.comp_stronglyMeasurable ((hsm t).2.2.mono (ℱ.le t))).sub
          (hg_cont.comp_stronglyMeasurable ((hsm t).1.mono (ℱ.le t)))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)).const_smul (-η_eff)
        rw [Real.norm_of_nonneg (by positivity)]; exact hgrad_lip _ _)
    have hc3 := hcross_zero t (fun ω ↦ ((L / 2) * η_eff ^ 2 * 2) • grad (x t ω))
      ((hg_cont.comp_stronglyMeasurable (hsm t).1).const_smul _)
      ((hlp t).2.2.2.1.const_smul _)
    have hpt : ∀ ω, f (z (t + 1) ω) ≤
        f (z t ω) - (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ‖grad (x t ω)‖ ^ 2 +
          η_eff * (L * η * β / (1 - β)) ^ 2 * ‖v t ω‖ ^ 2 +
          (L / 2) * η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
          ⟪(-η_eff) • grad (x t ω), ξ t ω⟫_ℝ +
          ⟪(-η_eff) • (grad (z t ω) - grad (x t ω)), ξ t ω⟫_ℝ +
          ⟪((L / 2) * η_eff ^ 2 * 2) • grad (x t ω), ξ t ω⟫_ℝ := fun ω ↦
      shb_z_pt_ineq hβ0 hβ1 hη.le hgrad_lip hf_smooth (hz_diff ω)
        (by dsimp [z]; rw [sub_sub_cancel_left, neg_smul])
    have hi_g : Integrable (fun ω ↦ (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ‖grad (x t ω)‖ ^ 2) μ :=
      (hlp t).2.2.2.1.norm.integrable_sq.const_mul _
    have hi_v : Integrable (fun ω ↦ η_eff * (L * η * β / (1 - β)) ^ 2 * ‖v t ω‖ ^ 2) μ :=
      (hlp t).2.1.norm.integrable_sq.const_mul _
    have hi_xi : Integrable (fun ω ↦ (L / 2) * η_eff ^ 2 * ‖ξ t ω‖ ^ 2) μ :=
      (hξ_lp2 t).norm.integrable_sq.const_mul _
    have hi_1 := shb_int_sub (hlp t).2.2.2.2.1 hi_g
    have hi_2 := shb_int_add hi_1 hi_v
    have hi_3 := shb_int_add hi_2 hi_xi
    have hi_4 := shb_int_add hi_3 hc1.1
    have hi_5 := shb_int_add hi_4 hc2.1
    have hi_rhs : Integrable (fun ω ↦ f (z t ω) -
        (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ‖grad (x t ω)‖ ^ 2 +
        η_eff * (L * η * β / (1 - β)) ^ 2 * ‖v t ω‖ ^ 2 +
        (L / 2) * η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
        ⟪(-η_eff) • grad (x t ω), ξ t ω⟫_ℝ +
        ⟪(-η_eff) • (grad (z t ω) - grad (x t ω)), ξ t ω⟫_ℝ +
        ⟪((L / 2) * η_eff ^ 2 * 2) • grad (x t ω), ξ t ω⟫_ℝ) μ := shb_int_add hi_5 hc3.1
    have hint := integral_mono_ae (hlp (t + 1)).2.2.2.2.1 hi_rhs (ae_of_all _ hpt)
    rw [integral_add hi_5 hc3.1, integral_add hi_4 hc2.1, integral_add hi_3 hc1.1,
      integral_add hi_2 hi_xi, integral_add hi_1 hi_v, integral_sub (hlp t).2.2.2.2.1 hi_g,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hc1.2, hc2.2, hc3.2, add_zero, add_zero, add_zero] at hint
    have hxi_bd := mul_le_mul_of_nonneg_left (hEξ2 t) (by positivity : 0 ≤ (L / 2) * η_eff ^ 2)
    linarith
  have hsum_steps : ∑ t ∈ range T, (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) *
        ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
      (f x₀ - fInf) + η_eff * (L * η * β / (1 - β)) ^ 2 * ∑ t ∈ range T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
        (T : ℝ) * ((L / 2) * η_eff ^ 2 * σ ^ 2) := by
    have htele : ∑ t ∈ range T, (∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) =
        f x₀ - ∫ ω, f (z T ω) ∂μ := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n, (∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) =
          ∫ ω, f (z 0 ω) ∂μ - ∫ ω, f (z n ω) ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; ring
      have hz0 : ∀ ω, z 0 ω = x₀ := fun ω ↦ by
        dsimp [z, x, v, stochasticHeavyBallIter]
        simp only [sub_zero, smul_zero]
      have h0 : ∫ ω, f (z 0 ω) ∂μ = f x₀ := by
        rw [show (fun ω ↦ f (z 0 ω)) = fun _ ↦ f x₀ from funext fun ω ↦ congrArg f (hz0 ω)]
        simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_mul]
      rw [htele_all T, h0]
    have hfT : fInf ≤ ∫ ω, f (z T ω) ∂μ := by
      have h1 := integral_mono_ae (integrable_const fInf) (hlp T).2.2.2.2.1
        (ae_of_all _ fun ω ↦ hf_inf (z T ω))
      simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] using h1
    have hstep_rearr : ∀ t, (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) +
          η_eff * (L * η * β / (1 - β)) ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
          (L / 2) * η_eff ^ 2 * σ ^ 2 := fun t ↦ by linarith [hz_one_step t]
    calc ∑ t ∈ range T, (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ
        ≤ ∑ t ∈ range T, ((∫ ω, f (z t ω) ∂μ - ∫ ω, f (z (t + 1) ω) ∂μ) +
            (η_eff * (L * η * β / (1 - β)) ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
            (L / 2) * η_eff ^ 2 * σ ^ 2)) := sum_le_sum fun t _ ↦ by linarith only [hstep_rearr t]
      _ = (f x₀ - ∫ ω, f (z T ω) ∂μ) +
            (η_eff * (L * η * β / (1 - β)) ^ 2 * ∑ t ∈ range T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
            (T : ℝ) * ((L / 2) * η_eff ^ 2 * σ ^ 2)) := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, htele]; ring
      _ ≤ (f x₀ - fInf) +
            η_eff * (L * η * β / (1 - β)) ^ 2 * ∑ t ∈ range T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
            (T : ℝ) * ((L / 2) * η_eff ^ 2 * σ ^ 2) := by linarith only [hfT]
  have hcombine : (η_eff / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
      (f x₀ - fInf) +
        (T : ℝ) * (η_eff * (L * η_eff / 2 + L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 3) * σ ^ 2) := by
    let cᵥ := η_eff * (L * η * β / (1 - β)) ^ 2
    have h1 := mul_le_mul_of_nonneg_left hv_sum (show 0 ≤ cᵥ by positivity)
    have hc_eq : cᵥ * (1 - β)⁻¹ ^ 2 = η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) := by
      dsimp [cᵥ]; field_simp [h1m.ne']
    have hs_eq : cᵥ * ((T : ℝ) / (1 - β) * σ ^ 2) + (T : ℝ) * ((L / 2) * η_eff ^ 2 * σ ^ 2) =
        (T : ℝ) * (η_eff * (L * η_eff / 2 + L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 3) * σ ^ 2) := by
      dsimp [cᵥ, η_eff]; field_simp [h1m.ne']; ring
    have hcoef : η_eff / 2 ≤
        (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) - η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) := by
      have h2 : η_eff * (2 * L * η_eff + 4 * L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) ≤ η_eff * 1 :=
        mul_le_mul_of_nonneg_left hstep hη_eff_pos.le
      have h3 : (L / 2) * η_eff ^ 2 + η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) ≤
          η_eff / 4 := by
        have heq : (L / 2) * η_eff ^ 2 + η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) =
            (η_eff * (2 * L * η_eff + 4 * L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4)) / 4 := by ring
        have h4 : (η_eff * (2 * L * η_eff + 4 * L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4)) / 4 ≤
            η_eff * 1 / 4 := div_le_div_of_nonneg_right h2 (by norm_num)
        linarith only [heq, h4]
      linarith only [h3]
    have hsum_nn : 0 ≤ ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ :=
      sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have h3 : (η_eff / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
        ((3 * η_eff / 4 - (L / 2) * η_eff ^ 2) - η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4)) *
          ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right hcoef hsum_nn
    rw [← mul_sum] at hsum_steps
    have h1' : cᵥ * ∑ t ∈ range T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤
        η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) *
          ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ +
        cᵥ * ((T : ℝ) / (1 - β) * σ ^ 2) := by
      rw [mul_add, ← mul_assoc, hc_eq] at h1
      exact h1
    have hs1 :
        (η_eff / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
          (3 * η_eff / 4 - (L / 2) * η_eff ^ 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ -
            η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) *
              ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ := by
      linarith only [h3]
    have hs2 := sub_le_sub_right hsum_steps
      (η_eff * (L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 4) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ)
    linarith only [hs1, hs2, h1', hs_eq]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hdiv := div_le_div_of_nonneg_right hcombine (show 0 ≤ (η_eff / 2) * (T : ℝ) by positivity)
  have hlhs_eq : ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ =
      ((η_eff / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ) / ((η_eff / 2) * (T : ℝ)) := by
    field_simp [hη_eff_pos.ne', hT_pos.ne']
  have hrhs_eq : ((f x₀ - fInf) +
        (T : ℝ) * (η_eff * (L * η_eff / 2 + L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 3) * σ ^ 2)) /
        ((η_eff / 2) * (T : ℝ)) =
      2 * (1 - β) * (f x₀ - fInf) / (η * (T : ℝ)) +
        (L * η / (1 - β) + 2 * L ^ 2 * η ^ 2 * β ^ 2 / (1 - β) ^ 3) * σ ^ 2 := by
    dsimp [η_eff]; field_simp [h1m.ne', hη.ne', hT_pos.ne']
  rw [hlhs_eq, ← hrhs_eq]
  exact hdiv

/-- **Convex stochastic heavy-ball ergodic objective gap (`8.16`).**
For convex `L`-smooth `f : E → ℝ` minimized at `xStar` with step size `0 < η` satisfying
`2 * L * η ≤ 1 - β` (`0 ≤ β < 1`), the ergodic average iterate
`x̄_T = (1 / T) ∑_{t < T} x_t` satisfies:
`E[f(x̄_T) - f(xStar)]` is bounded by
`(1 - β) * ‖x₀ - xStar‖² / (η T) + 2 β * (f x₀ - f xStar) / ((1 - β) T) + η * σ² / (1 - β)`
(`[yan2018]`).

This differs from [yan2018] Theorem 2 by replacing the uniformly bounded stochastic gradient
assumption with `L`-smoothness plus conditional noise variance `E[‖ξ_t‖² | ℱ_t] ≤ σ²` in an
arbitrary Hilbert space `E`. -/
@[main_result,
  cite yan2018 "Theorem 2, convex ergodic convergence of stochastic heavy-ball momentum"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := acceleratedGradient)
    (mode := ergodic)
    (rate := "O((1 - β)/(η T) + β / ((1 - β) T) + η σ² / (1 - β)) expected objective gap")]
theorem stochastic_heavy_ball_convex_ergodic_expected_objective_gap_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {grad : E → E} {L η β σ : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (_hσ : 0 ≤ σ)
    (hstep : 2 * L * η ≤ 1 - β)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_conv : ∀ u v, f v ≥ f u + ⟪grad u, v - u⟫_ℝ)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    {xStar : E} (hf_min : ∀ u, f xStar ≤ f u)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_var : ∀ t, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ t ω'‖ ^ 2 | ℱ t] ω ≤ σ ^ 2)
    (x₀ : E) (T : ℕ) (hT : 1 ≤ T) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
    ((T : ℝ)⁻¹) * ∑ t ∈ range T, (∫ ω, f (x t ω) ∂μ - f xStar) ≤
      (1 - β) * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ)) +
        2 * β * (f x₀ - f xStar) / ((1 - β) * (T : ℝ)) + η * σ ^ 2 / (1 - β) := by
  dsimp only
  let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
  let v : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).2
  let z : ℕ → Ω → E := fun t ω ↦ x t ω - (η * β / (1 - β)) • v t ω
  let η_eff : ℝ := η / (1 - β)
  have h1m : 0 < 1 - β := by linarith
  have hη_eff_pos : 0 < η_eff := div_pos hη h1m
  have hsetup := shb_lp2_setup η β hL.le hf_cont hgrad_lip hf_smooth hf_min
    hξ_m hξ_lp2 x₀
  have hsm := hsetup.1
  have hlp := hsetup.2
  have hEξ2 : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun t ↦ by
    have h1 := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hξ_var t)
    rw [integral_condExp (ℱ.le t)] at h1
    simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul] using h1
  let Δ : ℕ → ℝ := fun t ↦ ∫ ω, f (x t ω) ∂μ - f xStar
  have hΔ_nn : ∀ t, 0 ≤ Δ t := fun t ↦ by
    have h1 : f xStar ≤ ∫ ω, f (x t ω) ∂μ := by
      have h2 := integral_mono_ae (integrable_const (f xStar)) (hlp t).2.2.2.2.2
        (ae_of_all _ fun ω ↦ hf_min (x t ω))
      simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] using h2
    linarith
  have hz_step_identity : ∀ t,
      ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ + 2 * η_eff * Δ t ≤
        ∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ +
          (if t = 0 then 0 else (2 * η_eff * β / (1 - β)) * (Δ (t - 1) - Δ t)) +
          2 * η_eff ^ 2 * L * Δ t + η_eff ^ 2 * σ ^ 2 := fun t ↦ by
    have hz_diff : ∀ ω, z (t + 1) ω - z t ω = -η_eff • (grad (x t ω) + ξ t ω) := fun ω ↦ by
      have hx1 : x (t + 1) ω = x t ω - η • v (t + 1) ω := rfl
      have hv1 : v (t + 1) ω = β • v t ω + (grad (x t ω) + ξ t ω) := rfl
      dsimp [z]; rw [hx1, hv1]
      have hmod :
          (x t ω - η • (β • v t ω + (grad (x t ω) + ξ t ω)) -
              (η * β / (1 - β)) • (β • v t ω + (grad (x t ω) + ξ t ω))) -
            (x t ω - (η * β / (1 - β)) • v t ω) =
          (η * β / (1 - β) * (1 - β) - η * β) • v t ω +
            (-(η + η * β / (1 - β))) • (grad (x t ω) + ξ t ω) := by module
      have hcoef2 : -(η + η * β / (1 - β)) = -η_eff := by
        dsimp [η_eff]; field_simp [h1m.ne']; ring
      rw [hmod, div_mul_cancel₀ _ h1m.ne', sub_self, zero_smul, zero_add, hcoef2]
    have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
      refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
      calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
        _ ≤ L * ‖w - u‖ := hgrad_lip w u
        _ < (L + 1) * (δ / (L + 1)) := by
            rw [← dist_eq_norm w u]; exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hu1_sm : StronglyMeasurable[ℱ t] (fun ω ↦ (-2 * η_eff) • (z t ω - xStar)) :=
      (((hsm t).2.2.sub stronglyMeasurable_const)).const_smul _
    have hu1_lp : MemLp (fun ω ↦ (-2 * η_eff) • (z t ω - xStar)) 2 μ :=
      ((hlp t).2.2.1.sub (memLp_const xStar)).const_smul _
    have hc1_hint : Integrable (fun ω ↦ ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ) μ :=
      shb_integrable_inner hu1_lp (hξ_lp2 t)
    have hc1_zero : ∫ ω, ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ ∂μ = 0 := by
      have hce := shb_condExp_inner_zero (ℱ.le t) hu1_sm hu1_lp (hξ_lp2 t) (hξ_zero t)
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hce, integral_zero]
    have hu2_sm : StronglyMeasurable[ℱ t] (fun ω ↦ (2 * η_eff ^ 2) • grad (x t ω)) :=
      (hgrad_cont.comp_stronglyMeasurable (hsm t).1).const_smul _
    have hu2_lp : MemLp (fun ω ↦ (2 * η_eff ^ 2) • grad (x t ω)) 2 μ :=
      (hlp t).2.2.2.1.const_smul _
    have hc2_hint : Integrable (fun ω ↦ ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ) μ :=
      shb_integrable_inner hu2_lp (hξ_lp2 t)
    have hc2_zero : ∫ ω, ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ ∂μ = 0 := by
      have hce := shb_condExp_inner_zero (ℱ.le t) hu2_sm hu2_lp (hξ_lp2 t) (hξ_zero t)
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hce, integral_zero]
    have hprev_diff : ∀ ω, z t ω - x t ω =
        if t = 0 then 0 else (β / (1 - β)) • (x t ω - x (t - 1) ω) := fun ω ↦ by
      cases t with
      | zero => simp [z, v, stochasticHeavyBallIter]
      | succ k =>
        have hxk1 : x (k + 1) ω - x k ω = -η • v (k + 1) ω := by
          change x k ω - η • v (k + 1) ω - x k ω = _; rw [sub_sub_cancel_left, neg_smul]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        change (x (k + 1) ω - (η * β / (1 - β)) • v (k + 1) ω) - x (k + 1) ω = _
        rw [sub_sub_cancel_left, hxk1, smul_smul, ← neg_smul]
        congr 1; ring
    have hpt : ∀ ω, ‖z (t + 1) ω - xStar‖ ^ 2 + 2 * η_eff * (f (x t ω) - f xStar) ≤
        ‖z t ω - xStar‖ ^ 2 +
          (if t = 0 then 0 else (2 * η_eff * β / (1 - β)) * (f (x (t - 1) ω) - f (x t ω))) +
          η_eff ^ 2 * ‖grad (x t ω)‖ ^ 2 + η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
          ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
          ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ := fun ω ↦ by
      have hsq : ‖z (t + 1) ω - xStar‖ ^ 2 =
          ‖z t ω - xStar‖ ^ 2 - 2 * η_eff * ⟪z t ω - xStar, grad (x t ω)⟫_ℝ +
            η_eff ^ 2 * ‖grad (x t ω)‖ ^ 2 + η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
            ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
            ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ := by
        have hsplit :
            z (t + 1) ω - xStar = (z t ω - xStar) + (-η_eff • (grad (x t ω) + ξ t ω)) := by
          rw [← hz_diff ω]; abel
        rw [hsplit, norm_add_sq_real, norm_smul, norm_neg, Real.norm_of_nonneg hη_eff_pos.le,
          mul_pow, norm_add_sq_real, inner_smul_right, inner_add_right]
        simp only [real_inner_smul_left]
        ring
      have hconv_x : f (x t ω) - f xStar ≤ ⟪x t ω - xStar, grad (x t ω)⟫_ℝ := by
        have h1 := hf_conv (x t ω) xStar
        have h2 : ⟪x t ω - xStar, grad (x t ω)⟫_ℝ = -⟪grad (x t ω), xStar - x t ω⟫_ℝ := by
          rw [real_inner_comm, ← neg_sub xStar (x t ω), inner_neg_right]
        linarith only [h1, h2]
      have hconv_prev : (if t = 0 then (0 : ℝ) else
          (β / (1 - β)) * (f (x t ω) - f (x (t - 1) ω))) ≤
          ⟪z t ω - x t ω, grad (x t ω)⟫_ℝ := by
        rw [hprev_diff ω]
        split_ifs with ht0
        · simp
        · have h1 := hf_conv (x t ω) (x (t - 1) ω)
          have h2 : f (x t ω) - f (x (t - 1) ω) ≤ ⟪x t ω - x (t - 1) ω, grad (x t ω)⟫_ℝ := by
            have hneg : ⟪x t ω - x (t - 1) ω, grad (x t ω)⟫_ℝ =
                -⟪grad (x t ω), x (t - 1) ω - x t ω⟫_ℝ := by
              rw [real_inner_comm, ← neg_sub (x (t - 1) ω) (x t ω), inner_neg_right]
            linarith only [h1, hneg]
          have hcoef : 0 ≤ β / (1 - β) := div_nonneg hβ0 h1m.le
          calc (β / (1 - β)) * (f (x t ω) - f (x (t - 1) ω))
              ≤ (β / (1 - β)) * ⟪x t ω - x (t - 1) ω, grad (x t ω)⟫_ℝ :=
                mul_le_mul_of_nonneg_left h2 hcoef
            _ = ⟪(β / (1 - β)) • (x t ω - x (t - 1) ω), grad (x t ω)⟫_ℝ := by
                rw [real_inner_smul_left]
      have hinner_z : ⟪z t ω - xStar, grad (x t ω)⟫_ℝ =
          ⟪x t ω - xStar, grad (x t ω)⟫_ℝ + ⟪z t ω - x t ω, grad (x t ω)⟫_ℝ := by
        rw [show z t ω - xStar = (x t ω - xStar) + (z t ω - x t ω) by abel, inner_add_left]
      have hmul_c := mul_le_mul_of_nonneg_left (add_le_add hconv_x hconv_prev)
        (show 0 ≤ 2 * η_eff by positivity)
      rw [← hinner_z] at hmul_c
      have hite : 2 * η_eff * (if t = 0 then (0 : ℝ) else
          (β / (1 - β)) * (f (x t ω) - f (x (t - 1) ω))) =
          if t = 0 then 0 else -(2 * η_eff * β / (1 - β)) * (f (x (t - 1) ω) - f (x t ω)) := by
        split_ifs <;> ring
      calc ‖z (t + 1) ω - xStar‖ ^ 2 + 2 * η_eff * (f (x t ω) - f xStar)
          = (‖z t ω - xStar‖ ^ 2 + η_eff ^ 2 * ‖grad (x t ω)‖ ^ 2 + η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
              ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
              ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ) +
              (2 * η_eff * (f (x t ω) - f xStar) -
                2 * η_eff * ⟪z t ω - xStar, grad (x t ω)⟫_ℝ) := by
            rw [hsq]; ring
        _ ≤ (‖z t ω - xStar‖ ^ 2 + η_eff ^ 2 * ‖grad (x t ω)‖ ^ 2 + η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
              ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
              ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ) +
              (-(2 * η_eff * (if t = 0 then (0 : ℝ) else
                (β / (1 - β)) * (f (x t ω) - f (x (t - 1) ω))))) := by
            gcongr; linarith only [hmul_c]
        _ = _ := by rw [hite]; split_ifs <;> ring
    have hgrad_le : η_eff ^ 2 * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤ 2 * η_eff ^ 2 * L * Δ t := by
      have h1 : ∀ ω, ‖grad (x t ω)‖ ^ 2 ≤ 2 * L * (f (x t ω) - f xStar) :=
        fun ω ↦ shb_smooth_grad_sq_le_gap hL hf_smooth xStar hf_min (x t ω)
      have hint_g := integral_mono_ae (hlp t).2.2.2.1.norm.integrable_sq
        ((shb_int_sub (hlp t).2.2.2.2.2 (integrable_const (f xStar))).const_mul (2 * L))
        (ae_of_all _ h1)
      rw [integral_const_mul, integral_sub (hlp t).2.2.2.2.2 (integrable_const (f xStar)),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] at hint_g
      calc η_eff ^ 2 * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ
          ≤ η_eff ^ 2 * (2 * L * Δ t) := mul_le_mul_of_nonneg_left hint_g (sq_nonneg _)
        _ = 2 * η_eff ^ 2 * L * Δ t := by ring
    have hi_z1 : Integrable (fun ω ↦ ‖z (t + 1) ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp (t + 1)).2.2.1 (memLp_const xStar)).norm.integrable_sq
    have hi_f0 : Integrable (fun ω ↦ 2 * η_eff * (f (x t ω) - f xStar)) μ :=
      (shb_int_sub (hlp t).2.2.2.2.2 (integrable_const (f xStar))).const_mul (2 * η_eff)
    have hi_lhs : Integrable (fun ω ↦ ‖z (t + 1) ω - xStar‖ ^ 2 +
        2 * η_eff * (f (x t ω) - f xStar)) μ := shb_int_add hi_z1 hi_f0
    have hi_prev : Integrable (fun ω ↦ if t = 0 then (0 : ℝ) else
        (2 * η_eff * β / (1 - β)) * (f (x (t - 1) ω) - f (x t ω))) μ := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp only [ht0, ↓reduceIte]
        exact (shb_int_sub (hlp (t - 1)).2.2.2.2.2 (hlp t).2.2.2.2.2).const_mul _
    have hi_z0 : Integrable (fun ω ↦ ‖z t ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp t).2.2.1 (memLp_const xStar)).norm.integrable_sq
    have hi_g2 : Integrable (fun ω ↦ η_eff ^ 2 * ‖grad (x t ω)‖ ^ 2) μ :=
      (hlp t).2.2.2.1.norm.integrable_sq.const_mul (η_eff ^ 2)
    have hi_xi2 : Integrable (fun ω ↦ η_eff ^ 2 * ‖ξ t ω‖ ^ 2) μ :=
      (hξ_lp2 t).norm.integrable_sq.const_mul (η_eff ^ 2)
    have hi_r1 := shb_int_add hi_z0 hi_prev
    have hi_r2 := shb_int_add hi_r1 hi_g2
    have hi_r3 := shb_int_add hi_r2 hi_xi2
    have hi_r4 := shb_int_add hi_r3 hc1_hint
    have hi_rhs : Integrable (fun ω ↦ ‖z t ω - xStar‖ ^ 2 +
        (if t = 0 then 0 else (2 * η_eff * β / (1 - β)) * (f (x (t - 1) ω) - f (x t ω))) +
        η_eff ^ 2 * ‖grad (x t ω)‖ ^ 2 + η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
        ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
        ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ) μ := shb_int_add hi_r4 hc2_hint
    have hint := integral_mono_ae hi_lhs hi_rhs (ae_of_all _ hpt)
    rw [integral_add hi_z1 hi_f0, integral_add hi_r4 hc2_hint, integral_add hi_r3 hc1_hint,
      integral_add hi_r2 hi_xi2, integral_add hi_r1 hi_g2, integral_add hi_z0 hi_prev,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hlp t).2.2.2.2.2 (integrable_const (f xStar)),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      hc1_zero, hc2_zero, add_zero, add_zero] at hint
    have hprev_eq : ∫ ω, (if t = 0 then (0 : ℝ) else
        (2 * η_eff * β / (1 - β)) * (f (x (t - 1) ω) - f (x t ω))) ∂μ =
        if t = 0 then 0 else (2 * η_eff * β / (1 - β)) * (Δ (t - 1) - Δ t) := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp only [ht0, ↓reduceIte]
        rw [integral_const_mul, integral_sub (hlp (t - 1)).2.2.2.2.2 (hlp t).2.2.2.2.2]
        congr 1; dsimp [Δ]; ring
    rw [hprev_eq] at hint
    have hxi_bd := mul_le_mul_of_nonneg_left (hEξ2 t) (sq_nonneg η_eff)
    linarith
  have hsum_ineq : η_eff * ∑ t ∈ range T, Δ t ≤
      ‖x₀ - xStar‖ ^ 2 + (2 * η_eff * β / (1 - β)) * Δ 0 + (T : ℝ) * (η_eff ^ 2 * σ ^ 2) := by
    have hstep_rearr : ∀ t, η_eff * Δ t ≤
        (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) +
          (if t = 0 then 0 else (2 * η_eff * β / (1 - β)) * (Δ (t - 1) - Δ t)) +
          η_eff ^ 2 * σ ^ 2 := fun t ↦ by
      have hL_bd : 2 * η_eff ^ 2 * L ≤ η_eff := by
        have h1 : 2 * L * η_eff ≤ 1 := by
          dsimp [η_eff]; rw [mul_div_assoc']; exact (div_le_one h1m).mpr (by linarith)
        calc 2 * η_eff ^ 2 * L = η_eff * (2 * L * η_eff) := by ring
          _ ≤ η_eff * 1 := mul_le_mul_of_nonneg_left h1 hη_eff_pos.le
          _ = η_eff := mul_one _
      have h2 := mul_le_mul_of_nonneg_right hL_bd (hΔ_nn t)
      have h3 := hz_step_identity t
      linarith only [h2, h3]
    have htele_z :
        ∑ t ∈ range T, (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) =
        ‖x₀ - xStar‖ ^ 2 - ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n,
          (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) =
          ∫ ω, ‖z 0 ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z n ω - xStar‖ ^ 2 ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; ring
      have hz0 : ∀ ω, z 0 ω = x₀ := fun ω ↦ by
        dsimp [z, x, v, stochasticHeavyBallIter]
        simp only [sub_zero, smul_zero]
      have h0 : ∫ ω, ‖z 0 ω - xStar‖ ^ 2 ∂μ = ‖x₀ - xStar‖ ^ 2 := by
        rw [show (fun ω ↦ ‖z 0 ω - xStar‖ ^ 2) = fun _ ↦ ‖x₀ - xStar‖ ^ 2 from
          funext fun ω ↦ by rw [hz0 ω]]
        simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_mul]
      rw [htele_all T, h0]
    have htele_Δ : ∑ t ∈ range T, (if t = 0 then (0 : ℝ) else
        (2 * η_eff * β / (1 - β)) * (Δ (t - 1) - Δ t)) =
        (2 * η_eff * β / (1 - β)) * (Δ 0 - Δ (T - 1)) := by
      have htele_Δ_all : ∀ n : ℕ, ∑ t ∈ range (n + 1), (if t = 0 then (0 : ℝ) else
          (2 * η_eff * β / (1 - β)) * (Δ (t - 1) - Δ t)) =
          (2 * η_eff * β / (1 - β)) * (Δ 0 - Δ n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, ih]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
          ring
      obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      simpa only [Nat.succ_sub_one] using htele_Δ_all N
    have hzT_nn : 0 ≤ ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hΔT_nn : 0 ≤ Δ (T - 1) := hΔ_nn (T - 1)
    have hcalc : η_eff * ∑ t ∈ range T, Δ t ≤
        (‖x₀ - xStar‖ ^ 2 - ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ) +
          (2 * η_eff * β / (1 - β)) * (Δ 0 - Δ (T - 1)) +
          (T : ℝ) * (η_eff ^ 2 * σ ^ 2) := by
      calc η_eff * ∑ t ∈ range T, Δ t
          = ∑ t ∈ range T, η_eff * Δ t := by rw [mul_sum]
        _ ≤ ∑ t ∈ range T, ((∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) +
              (if t = 0 then 0 else (2 * η_eff * β / (1 - β)) * (Δ (t - 1) - Δ t)) +
              η_eff ^ 2 * σ ^ 2) := sum_le_sum fun t _ ↦ hstep_rearr t
        _ = (‖x₀ - xStar‖ ^ 2 - ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ) +
              (2 * η_eff * β / (1 - β)) * (Δ 0 - Δ (T - 1)) + (T : ℝ) * (η_eff ^ 2 * σ ^ 2) := by
            simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
            rw [htele_z, htele_Δ]
    have hc_nn : 0 ≤ 2 * η_eff * β / (1 - β) := by positivity
    linarith [mul_le_mul_of_nonneg_left hΔT_nn hc_nn]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hx0 : Δ 0 = f x₀ - f xStar := by
    have hx_0 : x 0 = fun _ ↦ x₀ := by ext ω; rfl
    dsimp [Δ]; simp [hx_0]
  rw [hx0] at hsum_ineq
  have hdiv := div_le_div_of_nonneg_right hsum_ineq (show 0 ≤ η_eff * (T : ℝ) by positivity)
  calc ((T : ℝ)⁻¹) * ∑ t ∈ range T, (∫ ω, f (x t ω) ∂μ - f xStar)
      = (η_eff * ∑ t ∈ range T, Δ t) / (η_eff * (T : ℝ)) := by
        dsimp [Δ]; field_simp [hη_eff_pos.ne', hT_pos.ne']
    _ ≤ (‖x₀ - xStar‖ ^ 2 + (2 * η_eff * β / (1 - β)) * (f x₀ - f xStar) +
          (T : ℝ) * (η_eff ^ 2 * σ ^ 2)) / (η_eff * (T : ℝ)) := hdiv
    _ = (1 - β) * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ)) +
          2 * β * (f x₀ - f xStar) / ((1 - β) * (T : ℝ)) + η * σ ^ 2 / (1 - β) := by
        dsimp [η_eff]; field_simp [h1m.ne', hη.ne', hT_pos.ne']

end HeavyBall

section StronglyConvexHeavyBall

private lemma shb_sm_lp2 {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {grad : E → E} {L η β : ℝ}
    (hL : 0 ≤ L) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ) (x₀ : E) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
    let v : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).2
    let z : ℕ → Ω → E := fun t ω ↦ x t ω - (η * β / (1 - β)) • v t ω
    (∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
        StronglyMeasurable[ℱ t] (z t)) ∧
      (∀ t, MemLp (x t) 2 μ ∧ MemLp (v t) 2 μ ∧ MemLp (z t) 2 μ ∧
        MemLp (grad ∘ x t) 2 μ) := by
  intro G x v z
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
    calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖w - u‖ := hgrad_lip w u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm w u]; exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hsm : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (z t) := fun t ↦ by
    induction t with
    | zero =>
      have hx0 : x 0 = fun _ ↦ x₀ := rfl
      have hv0 : v 0 = fun _ ↦ (0 : E) := rfl
      have hz0 : z 0 = fun _ ↦ x₀ := by ext ω; simp [z, hx0, hv0]
      exact ⟨hx0 ▸ stronglyMeasurable_const, hv0 ▸ stronglyMeasurable_const,
        hz0 ▸ stronglyMeasurable_const⟩
    | succ k ih =>
      have hv_eq : v (k + 1) = fun ω ↦ β • v k ω + (grad (x k ω) + ξ k ω) := rfl
      have hx_eq : x (k + 1) = fun ω ↦ x k ω - η • v (k + 1) ω := rfl
      have hvn : StronglyMeasurable[ℱ (k + 1)] (v (k + 1)) := by
        rw [hv_eq]
        exact ((ih.2.1.mono (ℱ.mono (Nat.le_succ k))).const_smul β).add
          (((hgrad_cont.comp_stronglyMeasurable ih.1).mono (ℱ.mono (Nat.le_succ k))).add
            (hξ_m k))
      have hxn : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        rw [hx_eq]
        exact (ih.1.mono (ℱ.mono (Nat.le_succ k))).sub (hvn.const_smul η)
      exact ⟨hxn, hvn, hxn.sub (hvn.const_smul (η * β / (1 - β)))⟩
  have hlp : ∀ t, MemLp (x t) 2 μ ∧ MemLp (v t) 2 μ ∧ MemLp (z t) 2 μ ∧
      MemLp (grad ∘ x t) 2 μ := fun t ↦ by
    induction t with
    | zero =>
      have hx0 : x 0 = fun _ ↦ x₀ := rfl
      have hv0 : v 0 = fun _ ↦ (0 : E) := rfl
      have hz0 : z 0 = fun _ ↦ x₀ := by ext ω; simp [z, hx0, hv0]
      exact ⟨hx0 ▸ memLp_const x₀, hv0 ▸ memLp_const (0 : E), hz0 ▸ memLp_const x₀,
        (show grad ∘ x 0 = fun _ ↦ grad x₀ from rfl) ▸ memLp_const (grad x₀)⟩
    | succ k ih =>
      have hv_eq : v (k + 1) = fun ω ↦ β • v k ω + (grad (x k ω) + ξ k ω) := rfl
      have hx_eq : x (k + 1) = fun ω ↦ x k ω - η • v (k + 1) ω := rfl
      have hvn : MemLp (v (k + 1)) 2 μ := by
        rw [hv_eq]; exact (ih.2.1.const_smul β).add (ih.2.2.2.add (hξ_lp2 k))
      have hxn : MemLp (x (k + 1)) 2 μ := by
        rw [hx_eq]; exact ih.1.sub (hvn.const_smul η)
      have hgn : MemLp (grad ∘ x (k + 1)) 2 μ := by
        have h1 : MemLp (fun ω ↦ ‖grad x₀‖ + L * ‖x (k + 1) ω - x₀‖) 2 μ :=
          (memLp_const ‖grad x₀‖).add ((hxn.sub (memLp_const x₀)).norm.const_mul L)
        refine h1.of_le
          (hgrad_cont.comp_stronglyMeasurable ((hsm (k + 1)).1.mono (ℱ.le _))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖grad (x (k + 1) ω)‖ ≤ ‖grad x₀‖ + ‖grad (x (k + 1) ω) - grad x₀‖ := by
              simpa only [add_sub_cancel] using norm_add_le (grad x₀) (grad (x (k + 1) ω) - grad x₀)
          _ ≤ ‖grad x₀‖ + L * ‖x (k + 1) ω - x₀‖ := add_le_add le_rfl (hgrad_lip _ _)
      exact ⟨hxn, hvn, hxn.sub (hvn.const_smul (η * β / (1 - β))), hgn⟩
  exact ⟨hsm, hlp⟩

private lemma shb_sc_z_pt_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {grad : E → E} {L μ_s η β : ℝ}
    (_hL : 0 < L) (hμ : 0 < μ_s) (hη : 0 < η) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : 8 * L ^ 2 * η ≤ μ_s * (1 - β) ^ 2)
    (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    {xStar : E} (hxStar_zero : grad xStar = 0)
    (hstrong : ∀ u, μ_s * ‖u - xStar‖ ^ 2 ≤ ⟪grad u, u - xStar⟫_ℝ)
    {xt zt znext vt ξt : E}
    (hz_diff : znext - zt = -(η / (1 - β)) • (grad xt + ξt))
    (hz_x_diff : zt - xt = -(η * β / (1 - β)) • vt) :
    let η_eff : ℝ := η / (1 - β)
    ‖znext - xStar‖ ^ 2 ≤
      (1 - η_eff * μ_s / 4) * ‖zt - xStar‖ ^ 2 - (η_eff * μ_s / 4) * ‖xt - xStar‖ ^ 2 +
        (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) * ‖vt‖ ^ 2 +
        η_eff ^ 2 * ‖ξt‖ ^ 2 +
        ⟪(-2 * η_eff) • (zt - xStar), ξt⟫_ℝ + ⟪(2 * η_eff ^ 2) • grad xt, ξt⟫_ℝ := by
  intro η_eff
  have h1m : 0 < 1 - β := by linarith
  have hη_eff_pos : 0 < η_eff := div_pos hη h1m
  have hsq : ‖znext - xStar‖ ^ 2 =
      ‖zt - xStar‖ ^ 2 - 2 * η_eff * ⟪zt - xStar, grad xt⟫_ℝ +
        η_eff ^ 2 * ‖grad xt‖ ^ 2 + η_eff ^ 2 * ‖ξt‖ ^ 2 +
        ⟪(-2 * η_eff) • (zt - xStar), ξt⟫_ℝ + ⟪(2 * η_eff ^ 2) • grad xt, ξt⟫_ℝ := by
    have hsplit : znext - xStar = (zt - xStar) + (-η_eff • (grad xt + ξt)) := by
      rw [← hz_diff]; abel
    rw [hsplit, norm_add_sq_real, norm_smul, norm_neg, Real.norm_of_nonneg hη_eff_pos.le,
      mul_pow, norm_add_sq_real, inner_smul_right, inner_add_right]
    simp only [real_inner_smul_left]
    ring
  have hinner_split : ⟪zt - xStar, grad xt⟫_ℝ =
      ⟪xt - xStar, grad xt⟫_ℝ + ⟪zt - xt, grad xt⟫_ℝ := by
    rw [show zt - xStar = (xt - xStar) + (zt - xt) by abel, inner_add_left]
  have hmono_x : μ_s * ‖xt - xStar‖ ^ 2 ≤ ⟪xt - xStar, grad xt⟫_ℝ := by
    rw [real_inner_comm]; exact hstrong xt
  have hgrad_le : ‖grad xt‖ ≤ L * ‖xt - xStar‖ := by
    simpa only [hxStar_zero, sub_zero] using hgrad_lip xt xStar
  have hgrad_sq : ‖grad xt‖ ^ 2 ≤ L ^ 2 * ‖xt - xStar‖ ^ 2 := by
    calc ‖grad xt‖ ^ 2 ≤ (L * ‖xt - xStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
      _ = L ^ 2 * ‖xt - xStar‖ ^ 2 := by ring
  have hcross_zv : -2 * η_eff * ⟪zt - xt, grad xt⟫_ℝ ≤
      (η_eff * μ_s / 2) * ‖xt - xStar‖ ^ 2 +
        (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s) * ‖vt‖ ^ 2 := by
    have h1 : -2 * η_eff * ⟪zt - xt, grad xt⟫_ℝ =
        2 * η_eff ^ 2 * β * ⟪vt, grad xt⟫_ℝ := by
      rw [hz_x_diff, real_inner_smul_left]
      dsimp [η_eff]; field_simp [h1m.ne']
    have hcs : ⟪vt, grad xt⟫_ℝ ≤ ‖vt‖ * (L * ‖xt - xStar‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg _))
    have hy : 2 * η_eff ^ 2 * β * (‖vt‖ * (L * ‖xt - xStar‖)) ≤
        (η_eff * μ_s / 2) * ‖xt - xStar‖ ^ 2 +
          (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s) * ‖vt‖ ^ 2 := by
      have h0 : 0 ≤ (η_eff / (2 * μ_s)) * (2 * η_eff * L * β * ‖vt‖ - μ_s * ‖xt - xStar‖) ^ 2 := by
        positivity
      have hexp : (η_eff * μ_s / 2) * ‖xt - xStar‖ ^ 2 +
          (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s) * ‖vt‖ ^ 2 -
          2 * η_eff ^ 2 * β * (‖vt‖ * (L * ‖xt - xStar‖)) =
          (η_eff / (2 * μ_s)) * (2 * η_eff * L * β * ‖vt‖ - μ_s * ‖xt - xStar‖) ^ 2 := by
        field_simp [hμ.ne']; ring
      linarith only [h0, hexp]
    calc -2 * η_eff * ⟪zt - xt, grad xt⟫_ℝ
        = 2 * η_eff ^ 2 * β * ⟪vt, grad xt⟫_ℝ := h1
      _ ≤ 2 * η_eff ^ 2 * β * (‖vt‖ * (L * ‖xt - xStar‖)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ _ := hy
  have hz_norm_sq : ‖zt - xStar‖ ^ 2 ≤
      2 * ‖xt - xStar‖ ^ 2 + 2 * η_eff ^ 2 * β ^ 2 * ‖vt‖ ^ 2 := by
    have h1 : ‖zt - xStar‖ ≤ ‖xt - xStar‖ + η_eff * β * ‖vt‖ := by
      calc ‖zt - xStar‖ = ‖(xt - xStar) + (zt - xt)‖ := by
            rw [show (xt - xStar) + (zt - xt) = zt - xStar by abel]
        _ ≤ ‖xt - xStar‖ + ‖zt - xt‖ := norm_add_le _ _
        _ = ‖xt - xStar‖ + η_eff * β * ‖vt‖ := by
            rw [hz_x_diff, norm_smul, norm_neg,
              Real.norm_of_nonneg (by positivity : 0 ≤ η * β / (1 - β))]
            dsimp [η_eff]; ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖xt - xStar‖ - η_eff * β * ‖vt‖)]
  have hη_L2 : η_eff * L ^ 2 ≤ μ_s / 8 := by
    have h1m2 : 1 - β ≤ 1 := by linarith
    have h1m_sq : (1 - β) ^ 2 ≤ 1 - β := by
      nlinarith [h1m.le]
    have h8 : 8 * L ^ 2 * η_eff ≤ μ_s := by
      dsimp [η_eff]; rw [mul_div_assoc', div_le_iff₀ h1m]
      calc 8 * L ^ 2 * η ≤ μ_s * (1 - β) ^ 2 := hstep
        _ ≤ μ_s * (1 - β) := mul_le_mul_of_nonneg_left h1m_sq hμ.le
    linarith only [h8]
  have hquad_g : η_eff ^ 2 * ‖grad xt‖ ^ 2 ≤ (η_eff * μ_s / 8) * ‖xt - xStar‖ ^ 2 := by
    calc η_eff ^ 2 * ‖grad xt‖ ^ 2
        ≤ η_eff ^ 2 * (L ^ 2 * ‖xt - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg _)
      _ = η_eff * (η_eff * L ^ 2) * ‖xt - xStar‖ ^ 2 := by ring
      _ ≤ η_eff * (μ_s / 8) * ‖xt - xStar‖ ^ 2 := by gcongr
      _ = (η_eff * μ_s / 8) * ‖xt - xStar‖ ^ 2 := by ring
  have hmain_x : -2 * η_eff * ⟪xt - xStar, grad xt⟫_ℝ + η_eff ^ 2 * ‖grad xt‖ ^ 2 +
      (-2 * η_eff * ⟪zt - xt, grad xt⟫_ℝ) ≤
      -(η_eff * μ_s / 4) * ‖zt - xStar‖ ^ 2 - (η_eff * μ_s / 4) * ‖xt - xStar‖ ^ 2 +
        (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) * ‖vt‖ ^ 2 := by
    have hmono_neg :
        -2 * η_eff * ⟪xt - xStar, grad xt⟫_ℝ ≤ -2 * η_eff * μ_s * ‖xt - xStar‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hmono_x (by positivity : 0 ≤ 2 * η_eff)
      linarith only [h1]
    have hz_neg : -(η_eff * μ_s / 4) * ‖zt - xStar‖ ^ 2 ≥
        -(η_eff * μ_s / 2) * ‖xt - xStar‖ ^ 2 - (η_eff ^ 3 * μ_s * β ^ 2 / 2) * ‖vt‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hz_norm_sq (by positivity : 0 ≤ η_eff * μ_s / 4)
      linarith only [h1]
    have hv_nn : 0 ≤ (η_eff ^ 3 * μ_s * β ^ 2 / 2) * ‖vt‖ ^ 2 := by positivity
    have hx_nn : 0 ≤ (η_eff * μ_s / 8) * ‖xt - xStar‖ ^ 2 := by positivity
    linarith only [hmono_neg, hquad_g, hcross_zv, hz_neg, hv_nn, hx_nn]
  rw [hsq, hinner_split]
  linarith only [hmain_x]

private lemma shb_x_sq_le_two_V_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v xStar : E) {L μ_s η β : ℝ}
    (hL : 0 < L) (hμ : 0 < μ_s) (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : 8 * L ^ 2 * η ≤ μ_s * (1 - β) ^ 2) :
    let z := x - (η * β / (1 - β)) • v
    let η_eff := η / (1 - β)
    let c := η_eff * μ_s * (1 - β) / (4 * L ^ 2)
    ‖x - xStar‖ ^ 2 ≤ 2 * ‖z - xStar‖ ^ 2 + 2 * c * ‖v‖ ^ 2 := by
  intro z η_eff c
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  have hη_eff_pos : 0 < η_eff := div_pos hη h1m
  have hx_eq : x - xStar = (z - xStar) + (η_eff * β) • v := by
    have hcoef : (η * β / (1 - β)) • v = (η_eff * β) • v := by congr 1; dsimp [η_eff]; ring
    dsimp [z]; rw [hcoef, sub_right_comm, sub_add_cancel]
  have h1 : ‖x - xStar‖ ≤ ‖z - xStar‖ + (η_eff * β) * ‖v‖ := by
    calc ‖x - xStar‖ = ‖(z - xStar) + (η_eff * β) • v‖ := by rw [hx_eq]
      _ ≤ ‖z - xStar‖ + ‖(η_eff * β) • v‖ := norm_add_le _ _
      _ = ‖z - xStar‖ + (η_eff * β) * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hη_eff_pos.le hβ0)]
  have h2 : ‖x - xStar‖ ^ 2 ≤ (‖z - xStar‖ + (η_eff * β) * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hη_le : η_eff ≤ μ_s * (1 - β) / (8 * L ^ 2) := by
    dsimp [η_eff]; rw [div_le_div_iff₀ h1m (by positivity)]; linarith only [hstep]
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos hη_eff_pos hμ) h1m) (by positivity)
  have hcoef_c : (η_eff * β) ^ 2 ≤ c := by
    calc (η_eff * β) ^ 2 = η_eff * η_eff * β ^ 2 := by ring
      _ ≤ η_eff * (μ_s * (1 - β) / (8 * L ^ 2)) * 1 := by gcongr
      _ = c / 2 := by dsimp [c]; ring
      _ ≤ c := by linarith only [hc_pos]
  have h3 : 2 * (η_eff * β) ^ 2 * ‖v‖ ^ 2 ≤ 2 * c * ‖v‖ ^ 2 := by gcongr
  linarith only [h2, h3, sq_nonneg (‖z - xStar‖ - (η_eff * β) * ‖v‖)]

/-- **Strongly convex stochastic heavy-ball mean-square convergence (`8.16`).**
For stochastic heavy ball `v_{t+1} = β v_t + (∇f(x_t) + ξ_t)`, `x_{t+1} = x_t - η v_{t+1}` with
`0 ≤ β < 1` on a `μ_s`-strongly monotone `L`-Lipschitz operator `grad : E → E` with
`grad xStar = 0`,
centered conditional noise variance `E[‖ξ_t‖² | ℱ_t] ≤ σ²`, and step size `0 < η` satisfying
`8 * L² * η ≤ μ_s * (1 - β)²`, let `η_eff := η / (1 - β)` and `ρ := η_eff * μ_s / 4`. Then
`E[‖x_T - xStar‖²]` decays geometrically at rate `(1 - ρ)^T` to
`2 * (4 * η / ((1 - β) * μ_s) + (1 - β) / L²) * σ²` (`[polyak1964]`).

This differs from [polyak1964] Theorem 4 by analyzing stochastic heavy-ball momentum with
conditional martingale-difference noise variance in an arbitrary Hilbert space `E`. -/
@[main_result,
  cite polyak1964 "Theorem 4, heavy-ball method for strongly convex smooth optimization"
    (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := acceleratedGradient)
    (mode := lastIterate)
    (rate := "Geometric decay (1 - ρ)^T plus O(η σ² / ((1 - β) μ_s)) variance floor")]
theorem stochastic_heavy_ball_strongly_convex_const_step_mean_square_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {grad : E → E} {L μ_s η β σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ_s) (hμL : μ_s ≤ L) (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (_hσ : 0 ≤ σ) (hstep : 8 * L ^ 2 * η ≤ μ_s * (1 - β) ^ 2)
    (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    {xStar : E} (hxStar_zero : grad xStar = 0)
    (hstrong : ∀ u, μ_s * ‖u - xStar‖ ^ 2 ≤ ⟪grad u, u - xStar⟫_ℝ)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_var : ∀ t, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ t ω'‖ ^ 2 | ℱ t] ω ≤ σ ^ 2)
    (x₀ : E) (T : ℕ) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
    let ρ : ℝ := (η / (1 - β)) * μ_s / 4
    ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤
      2 * (1 - ρ) ^ T * ‖x₀ - xStar‖ ^ 2 +
        2 * (4 * η / ((1 - β) * μ_s) + (1 - β) / L ^ 2) * σ ^ 2 := by
  dsimp only
  let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).1
  let v : ℕ → Ω → E := fun t ω ↦ (stochasticHeavyBallIter η β G x₀ t ω).2
  let z : ℕ → Ω → E := fun t ω ↦ x t ω - (η * β / (1 - β)) • v t ω
  let η_eff : ℝ := η / (1 - β)
  let ρ : ℝ := η_eff * μ_s / 4
  let c : ℝ := η_eff * μ_s * (1 - β) / (4 * L ^ 2)
  have h1m : 0 < 1 - β := by linarith
  have hη_eff_pos : 0 < η_eff := div_pos hη h1m
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_half : ρ ≤ (1 - β) / 2 := by
    have h1 : η_eff * μ_s ≤ (1 - β) * μ_s ^ 2 / (8 * L ^ 2) := by
      dsimp [η_eff]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1m (by positivity)]
      nlinarith [hstep]
    have hμL2 : μ_s ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
    have h2 : (1 - β) * μ_s ^ 2 / (8 * L ^ 2) ≤ (1 - β) / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [h1m.le]
    have h3 : η_eff * μ_s ≤ (1 - β) / 8 := h1.trans h2
    dsimp [ρ]; linarith only [h3, h1m]
  have hρ_lt_one : ρ < 1 := lt_of_le_of_lt hρ_le_half (by linarith)
  have hc_pos : 0 < c := by positivity
  have hsetup := shb_sm_lp2 (η := η) (β := β) hL.le hgrad_lip hξ_m hξ_lp2 x₀
  have hsm := hsetup.1
  have hlp := hsetup.2
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
    calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖w - u‖ := hgrad_lip w u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm w u]; exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hEξ2 : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun t ↦ by
    have h1 := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hξ_var t)
    rw [integral_condExp (ℱ.le t)] at h1
    simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul] using h1
  have hcross_zero : ∀ t (u : Ω → E), StronglyMeasurable[ℱ t] u → MemLp u 2 μ →
      Integrable (fun ω ↦ ⟪u ω, ξ t ω⟫_ℝ) μ ∧ ∫ ω, ⟪u ω, ξ t ω⟫_ℝ ∂μ = 0 := fun t u hum hulp ↦ by
    have hint := shb_integrable_inner hulp (hξ_lp2 t)
    have hce := shb_condExp_inner_zero (ℱ.le t) hum hulp (hξ_lp2 t) (hξ_zero t)
    exact ⟨hint, by rw [← integral_condExp (ℱ.le t), integral_congr_ae hce, integral_zero]⟩
  have hv_recur : ∀ t, ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂μ ≤
      β * ∫ ω, ‖v t ω‖ ^ 2 ∂μ + (1 - β)⁻¹ * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ + σ ^ 2 := fun t ↦ by
    have hpt : ∀ ω, ‖v (t + 1) ω‖ ^ 2 =
        ‖β • v t ω + grad (x t ω)‖ ^ 2 + 2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ +
          ‖ξ t ω‖ ^ 2 := fun ω ↦ by
      have hv1 : v (t + 1) ω = (β • v t ω + grad (x t ω)) + ξ t ω := by
        change β • v t ω + (grad (x t ω) + ξ t ω) = _
        abel
      rw [hv1, norm_add_sq_real]
    have hconv_j : ∀ ω, ‖β • v t ω + grad (x t ω)‖ ^ 2 ≤
        β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 := fun ω ↦ by
      have heq : β • v t ω + grad (x t ω) =
          β • v t ω + (1 - β) • ((1 - β)⁻¹ • grad (x t ω)) := by
        rw [smul_smul, mul_inv_cancel₀ h1m.ne', one_smul]
      have hconv_n : ∀ (a b : E), ‖β • a + (1 - β) • b‖ ^ 2 ≤ β * ‖a‖ ^ 2 + (1 - β) * ‖b‖ ^ 2 :=
        fun a b ↦ by
          have h1 : ‖β • a + (1 - β) • b‖ ≤ β * ‖a‖ + (1 - β) * ‖b‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0,
              Real.norm_of_nonneg h1m.le])
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hβ0 h1m.le]
      have h3 := hconv_n (v t ω) ((1 - β)⁻¹ • grad (x t ω))
      rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), mul_pow] at h3
      have hinv : (1 - β) * ((1 - β)⁻¹ ^ 2 * ‖grad (x t ω)‖ ^ 2) =
          (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 := by field_simp [h1m.ne']
      linarith
    have hu_sm : StronglyMeasurable[ℱ t] (fun ω ↦ β • v t ω + grad (x t ω)) :=
      ((hsm t).2.1.const_smul β).add (hgrad_cont.comp_stronglyMeasurable (hsm t).1)
    have hu_lp : MemLp (fun ω ↦ β • v t ω + grad (x t ω)) 2 μ :=
      ((hlp t).2.1.const_smul β).add (hlp t).2.2.2
    have hc := hcross_zero t _ hu_sm hu_lp
    have hi_lhs : Integrable (fun ω ↦ ‖v (t + 1) ω‖ ^ 2) μ := (hlp (t + 1)).2.1.norm.integrable_sq
    have hi_v : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2) μ := (hlp t).2.1.norm.integrable_sq.const_mul β
    have hi_g : Integrable (fun ω ↦ (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2) μ :=
      (hlp t).2.2.2.norm.integrable_sq.const_mul (1 - β)⁻¹
    have hi_vg : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2) μ :=
      shb_int_add hi_v hi_g
    have hi_c : Integrable (fun ω ↦ 2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ) μ :=
      hc.1.const_mul 2
    have hi_vgc : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 +
        2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ) μ := shb_int_add hi_vg hi_c
    have hi_xi : Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ := (hξ_lp2 t).norm.integrable_sq
    have hi_rhs : Integrable (fun ω ↦ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 +
        2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2) μ := shb_int_add hi_vgc hi_xi
    have hpt2 : ∀ ω, ‖v (t + 1) ω‖ ^ 2 ≤ β * ‖v t ω‖ ^ 2 + (1 - β)⁻¹ * ‖grad (x t ω)‖ ^ 2 +
        2 * ⟪β • v t ω + grad (x t ω), ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2 := fun ω ↦ by
      linarith [hpt ω, hconv_j ω]
    have hint := integral_mono_ae hi_lhs hi_rhs (ae_of_all _ hpt2)
    rw [integral_add hi_vgc hi_xi, integral_add hi_vg hi_c, integral_add hi_v hi_g,
      integral_const_mul, integral_const_mul, integral_const_mul, hc.2, mul_zero, add_zero] at hint
    linarith [hEξ2 t]
  have hz_recur : ∀ t, ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - ρ) * ∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ρ * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ +
        (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) *
          ∫ ω, ‖v t ω‖ ^ 2 ∂μ +
        η_eff ^ 2 * σ ^ 2 := fun t ↦ by
    have hz_diff : ∀ ω, z (t + 1) ω - z t ω = -η_eff • (grad (x t ω) + ξ t ω) := fun ω ↦ by
      have hx1 : x (t + 1) ω = x t ω - η • v (t + 1) ω := rfl
      have hv1 : v (t + 1) ω = β • v t ω + (grad (x t ω) + ξ t ω) := rfl
      dsimp [z]
      rw [hx1, hv1]
      have hmod :
          (x t ω - η • (β • v t ω + (grad (x t ω) + ξ t ω)) -
              (η * β / (1 - β)) • (β • v t ω + (grad (x t ω) + ξ t ω))) -
            (x t ω - (η * β / (1 - β)) • v t ω) =
          (η * β / (1 - β) * (1 - β) - η * β) • v t ω +
            (-(η + η * β / (1 - β))) • (grad (x t ω) + ξ t ω) := by module
      have hcoef2 : -(η + η * β / (1 - β)) = -η_eff := by
        dsimp [η_eff]; field_simp [h1m.ne']; ring
      rw [hmod, div_mul_cancel₀ _ h1m.ne', sub_self, zero_smul, zero_add, hcoef2]
    have hpt : ∀ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ≤
        (1 - ρ) * ‖z t ω - xStar‖ ^ 2 - ρ * ‖x t ω - xStar‖ ^ 2 +
          (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) * ‖v t ω‖ ^ 2 +
          η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
          ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
          ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ := fun ω ↦
      shb_sc_z_pt_ineq hL hμ hη hβ0 hβ1 hstep hgrad_lip hxStar_zero hstrong (hz_diff ω)
        (by dsimp [z]; rw [sub_sub_cancel_left, neg_smul])
    have hc1 := hcross_zero t (fun ω ↦ (-2 * η_eff) • (z t ω - xStar))
      (((hsm t).2.2.sub stronglyMeasurable_const).const_smul _)
      ((shb_lp2_sub (hlp t).2.2.1 (memLp_const xStar)).const_smul _)
    have hc2 := hcross_zero t (fun ω ↦ (2 * η_eff ^ 2) • grad (x t ω))
      ((hgrad_cont.comp_stronglyMeasurable (hsm t).1).const_smul _)
      ((hlp t).2.2.2.const_smul _)
    have hi_z1 : Integrable (fun ω ↦ ‖z (t + 1) ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp (t + 1)).2.2.1 (memLp_const xStar)).norm.integrable_sq
    have hi_z0 : Integrable (fun ω ↦ (1 - ρ) * ‖z t ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp t).2.2.1 (memLp_const xStar)).norm.integrable_sq.const_mul _
    have hi_x0 : Integrable (fun ω ↦ ρ * ‖x t ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp t).1 (memLp_const xStar)).norm.integrable_sq.const_mul _
    have hi_v0 : Integrable (fun ω ↦
        (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) * ‖v t ω‖ ^ 2) μ :=
      (hlp t).2.1.norm.integrable_sq.const_mul _
    have hi_xi : Integrable (fun ω ↦ η_eff ^ 2 * ‖ξ t ω‖ ^ 2) μ :=
      (hξ_lp2 t).norm.integrable_sq.const_mul _
    have hi_1 := shb_int_sub hi_z0 hi_x0
    have hi_2 := shb_int_add hi_1 hi_v0
    have hi_3 := shb_int_add hi_2 hi_xi
    have hi_4 := shb_int_add hi_3 hc1.1
    have hi_rhs : Integrable (fun ω ↦
        (1 - ρ) * ‖z t ω - xStar‖ ^ 2 - ρ * ‖x t ω - xStar‖ ^ 2 +
          (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) * ‖v t ω‖ ^ 2 +
          η_eff ^ 2 * ‖ξ t ω‖ ^ 2 +
          ⟪(-2 * η_eff) • (z t ω - xStar), ξ t ω⟫_ℝ +
          ⟪(2 * η_eff ^ 2) • grad (x t ω), ξ t ω⟫_ℝ) μ := shb_int_add hi_4 hc2.1
    have hint := integral_mono_ae hi_z1 hi_rhs (ae_of_all _ hpt)
    rw [integral_add hi_4 hc2.1, integral_add hi_3 hc1.1, integral_add hi_2 hi_xi,
      integral_add hi_1 hi_v0, integral_sub hi_z0 hi_x0, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hc1.2, hc2.2, add_zero, add_zero] at hint
    have hxi_bd := mul_le_mul_of_nonneg_left (hEξ2 t) (sq_nonneg η_eff)
    linarith only [hint, hxi_bd]
  let V : ℕ → ℝ := fun t ↦ (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ) + c * ∫ ω, ‖v t ω‖ ^ 2 ∂μ
  have hV_recur : ∀ t, V (t + 1) ≤ (1 - ρ) * V t + (η_eff ^ 2 + c) * σ ^ 2 := fun t ↦ by
    have h1 := hz_recur t
    have h2 := mul_le_mul_of_nonneg_left (hv_recur t) hc_pos.le
    have hg_bd : c * (1 - β)⁻¹ * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤ ρ * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ := by
      have hint_g : ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ := by
        have hpt : ∀ ω, ‖grad (x t ω)‖ ^ 2 ≤ L ^ 2 * ‖x t ω - xStar‖ ^ 2 := fun ω ↦ by
          have hg1 : ‖grad (x t ω)‖ ≤ L * ‖x t ω - xStar‖ := by
            simpa only [hxStar_zero, sub_zero] using hgrad_lip (x t ω) xStar
          calc ‖grad (x t ω)‖ ^ 2 ≤ (L * ‖x t ω - xStar‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hg1 2
            _ = L ^ 2 * ‖x t ω - xStar‖ ^ 2 := by ring
        have hi_r : Integrable (fun ω ↦ L ^ 2 * ‖x t ω - xStar‖ ^ 2) μ :=
          (shb_lp2_sub (hlp t).1 (memLp_const xStar)).norm.integrable_sq.const_mul _
        have hm := integral_mono_ae (hlp t).2.2.2.norm.integrable_sq hi_r (ae_of_all _ hpt)
        rwa [integral_const_mul] at hm
      have hc_eq : c * (1 - β)⁻¹ * L ^ 2 = ρ := by
        dsimp [c, ρ]; field_simp [h1m.ne', hL.ne']
      calc c * (1 - β)⁻¹ * ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ
          ≤ c * (1 - β)⁻¹ * (L ^ 2 * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hint_g (by positivity)
        _ = ρ * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ := by rw [← mul_assoc, hc_eq]
    have hv_coef :
        (2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2) + c * β ≤ (1 - ρ) * c := by
      have h_need : 2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2 ≤
          c * (1 - β) / 2 := by
        have hη_sq : η_eff ^ 2 ≤ μ_s ^ 2 * (1 - β) ^ 2 / (64 * L ^ 4) := by
          have hη1 : η_eff ≤ μ_s * (1 - β) / (8 * L ^ 2) := by
            dsimp [η_eff]
            rw [div_le_div_iff₀ h1m (by positivity)]
            linarith only [hstep]
          calc η_eff ^ 2 ≤ (μ_s * (1 - β) / (8 * L ^ 2)) ^ 2 :=
                pow_le_pow_left₀ hη_eff_pos.le hη1 2
            _ = μ_s ^ 2 * (1 - β) ^ 2 / (64 * L ^ 4) := by ring
        have hsum_coef : 2 * L ^ 2 / μ_s + μ_s ≤ 3 * L ^ 2 / μ_s := by
          have hμ_le_div : μ_s ≤ L ^ 2 / μ_s := by
            rw [le_div_iff₀ hμ]
            simpa only [← sq] using pow_le_pow_left₀ hμ.le hμL 2
          have h3eq : 2 * L ^ 2 / μ_s + L ^ 2 / μ_s = 3 * L ^ 2 / μ_s := by ring
          linarith only [hμ_le_div, h3eq]
        have hβ_sq1 : β ^ 2 ≤ 1 := by nlinarith
        calc 2 * η_eff ^ 3 * L ^ 2 * β ^ 2 / μ_s + η_eff ^ 3 * μ_s * β ^ 2
            = η_eff * η_eff ^ 2 * β ^ 2 * (2 * L ^ 2 / μ_s + μ_s) := by
              field_simp [hμ.ne']
          _ ≤ η_eff * (μ_s ^ 2 * (1 - β) ^ 2 / (64 * L ^ 4)) * 1 * (3 * L ^ 2 / μ_s) := by
              gcongr
          _ = 3 / 64 * (η_eff * μ_s * (1 - β) ^ 2 / L ^ 2) := by
              field_simp [hμ.ne', hL.ne']
          _ ≤ 1 / 8 * (η_eff * μ_s * (1 - β) ^ 2 / L ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = c * (1 - β) / 2 := by dsimp [c]; ring
      have hc_bd : c * (1 - β) / 2 ≤ c * (1 - β - ρ) := by
        have h1 : (1 - β) / 2 ≤ 1 - β - ρ := by linarith only [hρ_le_half]
        have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        linarith only [h2]
      linarith only [h_need, hc_bd]
    have hv_int_nn : 0 ≤ ∫ ω, ‖v t ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hv_mul := mul_le_mul_of_nonneg_right hv_coef hv_int_nn
    dsimp [V]
    rw [mul_add, mul_add] at h2
    linarith only [h1, h2, hg_bd, hv_mul]
  have hV0 : V 0 = ‖x₀ - xStar‖ ^ 2 := by
    have hz0 : ∀ ω, z 0 ω = x₀ := fun ω ↦ by
      dsimp [z, x, v, stochasticHeavyBallIter]; simp only [sub_zero, smul_zero]
    have hv0 : ∀ ω, v 0 ω = 0 := fun _ ↦ rfl
    have iz : ∫ ω, ‖z 0 ω - xStar‖ ^ 2 ∂μ = ‖x₀ - xStar‖ ^ 2 := by
      rw [show (fun ω ↦ ‖z 0 ω - xStar‖ ^ 2) = fun _ ↦ ‖x₀ - xStar‖ ^ 2 from
        funext fun ω ↦ by rw [hz0 ω]]
      simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    have iv : ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ = 0 := by
      simp [hv0]
    dsimp [V]; rw [iz, iv, mul_zero, add_zero]
  have hV_bound : V T ≤ (1 - ρ) ^ T * ‖x₀ - xStar‖ ^ 2 + (η_eff ^ 2 + c) * σ ^ 2 / ρ := by
    have h1mr : 0 ≤ 1 - ρ := by linarith only [hρ_lt_one]
    have hind : ∀ n, V n ≤ (1 - ρ) ^ n * V 0 + (η_eff ^ 2 + c) * σ ^ 2 / ρ * (1 - (1 - ρ) ^ n) :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih =>
          have hstep_k := hV_recur k
          have hmul := mul_le_mul_of_nonneg_left ih h1mr
          have heq : (1 - ρ) * ((1 - ρ) ^ k * V 0 +
              (η_eff ^ 2 + c) * σ ^ 2 / ρ * (1 - (1 - ρ) ^ k)) + (η_eff ^ 2 + c) * σ ^ 2 =
              (1 - ρ) ^ (k + 1) * V 0 + (η_eff ^ 2 + c) * σ ^ 2 / ρ * (1 - (1 - ρ) ^ (k + 1)) := by
            rw [pow_succ']; field_simp [hρ_pos.ne']; ring
          linarith only [hstep_k, hmul, heq]
    have hpow_nn : 0 ≤ (1 - ρ) ^ T := pow_nonneg h1mr T
    have h3 : (η_eff ^ 2 + c) * σ ^ 2 / ρ * (1 - (1 - ρ) ^ T) ≤
        (η_eff ^ 2 + c) * σ ^ 2 / ρ := by
      have h1 : 1 - (1 - ρ) ^ T ≤ 1 := by linarith only [hpow_nn]
      have hnn : 0 ≤ (η_eff ^ 2 + c) * σ ^ 2 / ρ :=
        div_nonneg (mul_nonneg (add_nonneg (sq_nonneg η_eff) hc_pos.le) (sq_nonneg σ)) hρ_pos.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hnn
    have hVT := hind T
    rw [hV0] at hVT
    linarith only [hVT, h3]
  have hx_le_V : ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤ 2 * V T := by
    have hpt : ∀ ω, ‖x T ω - xStar‖ ^ 2 ≤
        2 * ‖z T ω - xStar‖ ^ 2 + 2 * c * ‖v T ω‖ ^ 2 := fun ω ↦
      shb_x_sq_le_two_V_pt (x T ω) (v T ω) xStar hL hμ hη hβ0 hβ1 hstep
    have hi_x : Integrable (fun ω ↦ ‖x T ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp T).1 (memLp_const xStar)).norm.integrable_sq
    have hi_z : Integrable (fun ω ↦ 2 * ‖z T ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp T).2.2.1 (memLp_const xStar)).norm.integrable_sq.const_mul 2
    have hi_v : Integrable (fun ω ↦ 2 * c * ‖v T ω‖ ^ 2) μ :=
      (hlp T).2.1.norm.integrable_sq.const_mul _
    have hint := integral_mono_ae hi_x (shb_int_add hi_z hi_v) (ae_of_all _ hpt)
    rw [integral_add hi_z hi_v, integral_const_mul, integral_const_mul] at hint
    dsimp [V]; linarith only [hint]
  have hfloor_eq : 2 * ((η_eff ^ 2 + c) * σ ^ 2 / ρ) =
      2 * (4 * η / ((1 - β) * μ_s) + (1 - β) / L ^ 2) * σ ^ 2 := by
    dsimp [η_eff, c, ρ]; field_simp [h1m.ne', hμ.ne', hL.ne']
  linarith only [hx_le_V, hV_bound, hfloor_eq]

end StronglyConvexHeavyBall

section StochasticNesterov

/-- Stochastic Nesterov accelerated gradient (AC-SA) iteration:
starting at `x₀ = z₀`, at step `k` with extrapolation parameter `α_k = 2 / (k + 2)` and
gradient step `γ_k = (k + 1) * η`, updates
`y_k = (1 - α_k) x_k + α_k z_k`, `z_{k+1} = z_k - γ_k G_k(y_k)`,
`x_{k+1} = (1 - α_k) x_k + α_k z_{k+1}`. -/
def stochasticNesterovIter {E Ω : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (η : ℝ) (G : ℕ → E → Ω → E) (x₀ : E) : ℕ → Ω → E × E :=
  fun t ω ↦ Nat.rec (x₀, x₀) (fun k prev ↦
    let α : ℝ := 2 / ((k : ℝ) + 2)
    let y : E := (1 - α) • prev.1 + α • prev.2
    let znext : E := prev.2 - (((k : ℝ) + 1) * η) • G k y ω
    let xnext : E := (1 - α) • prev.1 + α • znext
    (xnext, znext)) t

private lemma snag_lp2_setup {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {grad : E → E} {L η : ℝ}
    (hL : 0 ≤ L) (hf_cont : Continuous f)
    (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    {xStar : E} (hf_min : ∀ u, f xStar ≤ f u)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ) (x₀ : E) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticNesterovIter η G x₀ t ω).1
    let z : ℕ → Ω → E := fun t ω ↦ (stochasticNesterovIter η G x₀ t ω).2
    let y : ℕ → Ω → E := fun t ω ↦
      (1 - 2 / ((t : ℝ) + 2)) • x t ω + (2 / ((t : ℝ) + 2)) • z t ω
    (∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (z t) ∧
        StronglyMeasurable[ℱ t] (y t)) ∧
      (∀ t, MemLp (x t) 2 μ ∧ MemLp (z t) 2 μ ∧ MemLp (y t) 2 μ ∧
        MemLp (grad ∘ y t) 2 μ ∧ Integrable (fun ω ↦ f (x t ω)) μ) := by
  intro G x z y
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
    calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖w - u‖ := hgrad_lip w u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm w u]; exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hsm : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (z t) ∧
      StronglyMeasurable[ℱ t] (y t) := fun t ↦ by
    induction t with
    | zero =>
      have hx0 : x 0 = fun _ ↦ x₀ := rfl
      have hz0 : z 0 = fun _ ↦ x₀ := rfl
      have hy0 : y 0 = fun _ ↦
          (1 - 2 / ((0 : ℝ) + 2)) • x₀ + (2 / ((0 : ℝ) + 2)) • x₀ := by
        ext ω; simp [y, x, z, stochasticNesterovIter]
      exact ⟨hx0 ▸ stronglyMeasurable_const, hz0 ▸ stronglyMeasurable_const,
        hy0 ▸ stronglyMeasurable_const⟩
    | succ k ih =>
      have hz_eq : z (k + 1) = fun ω ↦
          z k ω - (((k : ℝ) + 1) * η) • (grad (y k ω) + ξ k ω) := rfl
      have hx_eq : x (k + 1) = fun ω ↦
          (1 - 2 / ((k : ℝ) + 2)) • x k ω + (2 / ((k : ℝ) + 2)) • z (k + 1) ω := rfl
      have hzn : StronglyMeasurable[ℱ (k + 1)] (z (k + 1)) := by
        rw [hz_eq]
        exact (ih.2.1.mono (ℱ.mono (Nat.le_succ k))).sub
          ((((hgrad_cont.comp_stronglyMeasurable ih.2.2).mono (ℱ.mono (Nat.le_succ k))).add
            (hξ_m k)).const_smul _)
      have hxn : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        rw [hx_eq]
        exact ((ih.1.mono (ℱ.mono (Nat.le_succ k))).const_smul _).add (hzn.const_smul _)
      exact ⟨hxn, hzn, (hxn.const_smul _).add (hzn.const_smul _)⟩
  have hlp : ∀ t, MemLp (x t) 2 μ ∧ MemLp (z t) 2 μ ∧ MemLp (y t) 2 μ ∧
      MemLp (grad ∘ y t) 2 μ := fun t ↦ by
    induction t with
    | zero =>
      have hx0 : x 0 = fun _ ↦ x₀ := rfl
      have hz0 : z 0 = fun _ ↦ x₀ := rfl
      have hy0 : MemLp (y 0) 2 μ :=
        ((memLp_const x₀).const_smul _).add ((memLp_const x₀).const_smul _)
      have hgy0 : MemLp (grad ∘ y 0) 2 μ := by
        have h1 : MemLp (fun ω ↦ ‖grad x₀‖ + L * ‖y 0 ω - x₀‖) 2 μ :=
          (memLp_const ‖grad x₀‖).add ((hy0.sub (memLp_const x₀)).norm.const_mul L)
        refine h1.of_le
          (hgrad_cont.comp_stronglyMeasurable ((hsm 0).2.2.mono (ℱ.le 0))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖grad (y 0 ω)‖ ≤ ‖grad x₀‖ + ‖grad (y 0 ω) - grad x₀‖ := by
              simpa only [add_sub_cancel] using norm_add_le (grad x₀) (grad (y 0 ω) - grad x₀)
          _ ≤ ‖grad x₀‖ + L * ‖y 0 ω - x₀‖ := add_le_add le_rfl (hgrad_lip _ _)
      exact ⟨hx0 ▸ memLp_const x₀, hz0 ▸ memLp_const x₀, hy0, hgy0⟩
    | succ k ih =>
      have hz_eq : z (k + 1) = fun ω ↦
          z k ω - (((k : ℝ) + 1) * η) • (grad (y k ω) + ξ k ω) := rfl
      have hx_eq : x (k + 1) = fun ω ↦
          (1 - 2 / ((k : ℝ) + 2)) • x k ω + (2 / ((k : ℝ) + 2)) • z (k + 1) ω := rfl
      have hzn : MemLp (z (k + 1)) 2 μ := by
        rw [hz_eq]; exact ih.2.1.sub ((ih.2.2.2.add (hξ_lp2 k)).const_smul _)
      have hxn : MemLp (x (k + 1)) 2 μ := by
        rw [hx_eq]; exact (ih.1.const_smul _).add (hzn.const_smul _)
      have hyn : MemLp (y (k + 1)) 2 μ := (hxn.const_smul _).add (hzn.const_smul _)
      have hgn : MemLp (grad ∘ y (k + 1)) 2 μ := by
        have h1 : MemLp (fun ω ↦ ‖grad x₀‖ + L * ‖y (k + 1) ω - x₀‖) 2 μ :=
          (memLp_const ‖grad x₀‖).add ((hyn.sub (memLp_const x₀)).norm.const_mul L)
        refine h1.of_le
          (hgrad_cont.comp_stronglyMeasurable
            ((hsm (k + 1)).2.2.mono (ℱ.le _))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖grad (y (k + 1) ω)‖ ≤ ‖grad x₀‖ + ‖grad (y (k + 1) ω) - grad x₀‖ := by
              simpa only [add_sub_cancel] using norm_add_le (grad x₀) (grad (y (k + 1) ω) - grad x₀)
          _ ≤ ‖grad x₀‖ + L * ‖y (k + 1) ω - x₀‖ := add_le_add le_rfl (hgrad_lip _ _)
      exact ⟨hxn, hzn, hyn, hgn⟩
  have hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ := fun t ↦ by
    have hf_ub : ∀ ω, |f (x t ω)| ≤ |f xStar| + |f x₀| + ‖grad x₀‖ * ‖x t ω - x₀‖ +
        (L / 2) * ‖x t ω - x₀‖ ^ 2 := fun ω ↦ by
      have hsm_f := hf_smooth x₀ (x t ω)
      have hcs : ⟪grad x₀, x t ω - x₀⟫_ℝ ≤ ‖grad x₀‖ * ‖x t ω - x₀‖ := real_inner_le_norm _ _
      have hlo : -(|f xStar| + |f x₀| + ‖grad x₀‖ * ‖x t ω - x₀‖ +
          (L / 2) * ‖x t ω - x₀‖ ^ 2) ≤ f (x t ω) := by
        have h1 : -|f xStar| ≤ f xStar := neg_abs_le (f xStar)
        have h2 := hf_min (x t ω)
        have h3 : 0 ≤ |f x₀| + ‖grad x₀‖ * ‖x t ω - x₀‖ + (L / 2) * ‖x t ω - x₀‖ ^ 2 := by
          positivity
        linarith
      have hhi : f (x t ω) ≤ |f xStar| + |f x₀| + ‖grad x₀‖ * ‖x t ω - x₀‖ +
          (L / 2) * ‖x t ω - x₀‖ ^ 2 := by
        linarith [le_abs_self (f x₀), abs_nonneg (f xStar)]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hydiff : MemLp (fun ω ↦ x t ω - x₀) 2 μ := (hlp t).1.sub (memLp_const x₀)
    have hdom : Integrable (fun ω ↦ |f xStar| + |f x₀| + ‖grad x₀‖ * ‖x t ω - x₀‖ +
        (L / 2) * ‖x t ω - x₀‖ ^ 2) μ :=
      ((integrable_const (|f xStar| + |f x₀|)).add
          ((hydiff.norm.integrable one_le_two).const_mul ‖grad x₀‖)).add
        (hydiff.norm.integrable_sq.const_mul (L / 2))
    refine hdom.mono'
      (hf_cont.comp_stronglyMeasurable ((hsm t).1.mono (ℱ.le t))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact hf_ub ω
  exact ⟨hsm, fun t ↦ ⟨(hlp t).1, (hlp t).2.1, (hlp t).2.2.1, (hlp t).2.2.2, hf_int t⟩⟩

private lemma snag_pt_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {L η : ℝ} (t : ℕ)
    (hL : 0 ≤ L) (hη : 0 < η) (hstep : 2 * L * η ≤ 1)
    (hf_conv : ∀ u v, f v ≥ f u + ⟪grad u, v - u⟫_ℝ)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    {xStar xt zt ξt : E} :
    let α : ℝ := 2 / ((t : ℝ) + 2)
    let γ : ℝ := ((t : ℝ) + 1) * η
    let yt : E := (1 - α) • xt + α • zt
    let znext : E := zt - γ • (grad yt + ξt)
    let xnext : E := (1 - α) • xt + α • znext
    let W : ℝ := ((t : ℝ) + 1) * ((t : ℝ) + 2)
    W * (f xnext - f xStar) ≤
      ((t : ℝ) * ((t : ℝ) + 1)) * (f xt - f xStar) +
        (1 / η) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2) +
        2 * ((t : ℝ) + 1) ^ 2 * η * ‖ξt‖ ^ 2 +
        ⟪(2 * ((t : ℝ) + 1) ^ 2 * η) • grad yt -
          (2 * ((t : ℝ) + 1)) • (zt - xStar), ξt⟫_ℝ := by
  intro α γ yt znext xnext W
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hα_pos : 0 < α := div_pos two_pos ht2
  have h1mα : 0 ≤ 1 - α := by
    have h1 : α ≤ 1 := (div_le_one ht2).mpr (by linarith)
    linarith only [h1]
  have hγ_pos : 0 < γ := mul_pos ht1 hη
  have hW_pos : 0 < W := mul_pos ht1 ht2
  have hx_diff : xnext - yt = α • (znext - zt) := by
    dsimp [xnext, yt]; module
  have hsm_step := hf_smooth yt xnext
  rw [hx_diff, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow, inner_smul_right] at hsm_step
  have hconv_x : f yt - f xt ≤ ⟪grad yt, yt - xt⟫_ℝ := by
    have h1 := hf_conv yt xt
    have h2 : ⟪grad yt, yt - xt⟫_ℝ = -⟪grad yt, xt - yt⟫_ℝ := by
      rw [← neg_sub xt yt, inner_neg_right]
    linarith only [h1, h2]
  have hconv_star : f yt - f xStar ≤ ⟪grad yt, yt - xStar⟫_ℝ := by
    have h1 := hf_conv yt xStar
    have h2 : ⟪grad yt, yt - xStar⟫_ℝ = -⟪grad yt, xStar - yt⟫_ℝ := by
      rw [← neg_sub xStar yt, inner_neg_right]
    linarith only [h1, h2]
  have hconv_comb : f yt - f xStar ≤
      (1 - α) * (f xt - f xStar) + α * ⟪grad yt, zt - xStar⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hconv_x h1mα
    have h2 := mul_le_mul_of_nonneg_left hconv_star hα_pos.le
    have hid : (1 - α) * ⟪grad yt, yt - xt⟫_ℝ + α * ⟪grad yt, yt - xStar⟫_ℝ =
        α * ⟪grad yt, zt - xStar⟫_ℝ := by
      have hvec : (1 - α) • (yt - xt) + α • (yt - xStar) = α • (zt - xStar) := by
        dsimp [yt]; module
      calc (1 - α) * ⟪grad yt, yt - xt⟫_ℝ + α * ⟪grad yt, yt - xStar⟫_ℝ
          = ⟪grad yt, (1 - α) • (yt - xt) + α • (yt - xStar)⟫_ℝ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = ⟪grad yt, α • (zt - xStar)⟫_ℝ := by rw [hvec]
        _ = α * ⟪grad yt, zt - xStar⟫_ℝ := inner_smul_right _ _ _
    linarith only [h1, h2, hid]
  have hcomb : f xnext - f xStar ≤
      (1 - α) * (f xt - f xStar) + α * ⟪grad yt, znext - xStar⟫_ℝ +
        (L / 2) * α ^ 2 * ‖znext - zt‖ ^ 2 := by
    have hinner : α * ⟪grad yt, zt - xStar⟫_ℝ + α * ⟪grad yt, znext - zt⟫_ℝ =
        α * ⟪grad yt, znext - xStar⟫_ℝ := by
      rw [← mul_add, ← inner_add_right, show (zt - xStar) + (znext - zt) = znext - xStar by abel]
    linarith only [hsm_step, hconv_comb, hinner]
  have hprox : 2 * γ * ⟪grad yt + ξt, znext - xStar⟫_ℝ =
      ‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2 - ‖znext - zt‖ ^ 2 := by
    have hdz : γ • (grad yt + ξt) = zt - znext := by
      dsimp [znext]; abel
    have h1 : 2 * γ * ⟪grad yt + ξt, znext - xStar⟫_ℝ = 2 * ⟪zt - znext, znext - xStar⟫_ℝ := by
      rw [← hdz, real_inner_smul_left]; ring
    have h2 : ‖zt - xStar‖ ^ 2 =
        ‖znext - xStar‖ ^ 2 + 2 * ⟪zt - znext, znext - xStar⟫_ℝ + ‖znext - zt‖ ^ 2 := by
      have hvec : zt - xStar = (znext - xStar) + (zt - znext) := by abel
      rw [hvec, norm_add_sq_real, norm_sub_rev zt znext]
      rw [real_inner_comm (znext - xStar) (zt - znext)]
    linarith only [h1, h2]
  have hxi_id : -⟪ξt, znext - xStar⟫_ℝ =
      -⟪ξt, zt - xStar⟫_ℝ + γ * ⟪ξt, grad yt⟫_ℝ + γ * ‖ξt‖ ^ 2 := by
    have hvec : znext - xStar = (zt - xStar) + (-γ • grad yt + (-γ) • ξt) := by
      dsimp [znext]; rw [smul_add, neg_smul, neg_smul]; abel
    rw [hvec, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hgrad_id : α * ⟪grad yt, znext - xStar⟫_ℝ =
      (α / (2 * γ)) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2 - ‖znext - zt‖ ^ 2) +
        α * γ * ‖ξt‖ ^ 2 + α * γ * ⟪grad yt, ξt⟫_ℝ - α * ⟪zt - xStar, ξt⟫_ℝ := by
    have h1 : ⟪grad yt, znext - xStar⟫_ℝ =
        ⟪grad yt + ξt, znext - xStar⟫_ℝ - ⟪ξt, znext - xStar⟫_ℝ := by
      rw [inner_add_left]; ring
    have h2 : ⟪grad yt + ξt, znext - xStar⟫_ℝ =
        (1 / (2 * γ)) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2 - ‖znext - zt‖ ^ 2) := by
      rw [← hprox]; field_simp [hγ_pos.ne']
    rw [h1, h2, sub_eq_add_neg, hxi_id, real_inner_comm ξt (zt - xStar),
      real_inner_comm ξt (grad yt)]
    ring
  have hLαγ : (L / 2) * α ^ 2 ≤ α / (2 * γ) := by
    have hL1 : L * α * γ ≤ 1 := by
      have hratio : (2 : ℝ) * ((t : ℝ) + 1) / ((t : ℝ) + 2) ≤ 2 := by
        rw [div_le_iff₀ ht2]; linarith
      calc L * α * γ = L * η * (2 * ((t : ℝ) + 1) / ((t : ℝ) + 2)) := by
            dsimp [α, γ]; ring
        _ ≤ L * η * 2 := mul_le_mul_of_nonneg_left hratio (mul_nonneg hL hη.le)
        _ = 2 * L * η := by ring
        _ ≤ 1 := hstep
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hα_pos.le, hγ_pos.le]
  have hdrop_dz : ((L / 2) * α ^ 2 - α / (2 * γ)) * ‖znext - zt‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLαγ) (sq_nonneg _)
  have h1step : f xnext - f xStar ≤
      (1 - α) * (f xt - f xStar) +
        (α / (2 * γ)) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2) +
        α * γ * ‖ξt‖ ^ 2 + (α * γ * ⟪grad yt, ξt⟫_ℝ - α * ⟪zt - xStar, ξt⟫_ℝ) := by
    rw [hgrad_id] at hcomb
    linarith only [hcomb, hdrop_dz]
  have hmulW := mul_le_mul_of_nonneg_left h1step hW_pos.le
  have hW1 : W * (1 - α) = (t : ℝ) * ((t : ℝ) + 1) := by
    dsimp [W, α]; field_simp [ht2.ne']; ring
  have hW2 : W * (α / (2 * γ)) = 1 / η := by
    dsimp [W, α, γ]; field_simp [ht1.ne', ht2.ne', hη.ne']
  have hW3 : W * (α * γ) = 2 * ((t : ℝ) + 1) ^ 2 * η := by
    dsimp [W, α, γ]; field_simp [ht2.ne']
  have hW4 : W * α = 2 * ((t : ℝ) + 1) := by
    dsimp [W, α]; field_simp [ht2.ne']
  have hinner_eq : W * (α * γ * ⟪grad yt, ξt⟫_ℝ - α * ⟪zt - xStar, ξt⟫_ℝ) =
      ⟪(2 * ((t : ℝ) + 1) ^ 2 * η) • grad yt - (2 * ((t : ℝ) + 1)) • (zt - xStar), ξt⟫_ℝ := by
    calc W * (α * γ * ⟪grad yt, ξt⟫_ℝ - α * ⟪zt - xStar, ξt⟫_ℝ)
        = (W * (α * γ)) * ⟪grad yt, ξt⟫_ℝ - (W * α) * ⟪zt - xStar, ξt⟫_ℝ := by ring
      _ = (2 * ((t : ℝ) + 1) ^ 2 * η) * ⟪grad yt, ξt⟫_ℝ -
            (2 * ((t : ℝ) + 1)) * ⟪zt - xStar, ξt⟫_ℝ := by rw [hW3, hW4]
      _ = ⟪(2 * ((t : ℝ) + 1) ^ 2 * η) • grad yt -
            (2 * ((t : ℝ) + 1)) • (zt - xStar), ξt⟫_ℝ := by
          simp only [inner_sub_left, real_inner_smul_left]
  calc W * (f xnext - f xStar)
      ≤ W * ((1 - α) * (f xt - f xStar) +
          (α / (2 * γ)) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2) +
          α * γ * ‖ξt‖ ^ 2 + (α * γ * ⟪grad yt, ξt⟫_ℝ - α * ⟪zt - xStar, ξt⟫_ℝ)) := hmulW
    _ = (W * (1 - α)) * (f xt - f xStar) +
          (W * (α / (2 * γ))) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2) +
          (W * (α * γ)) * ‖ξt‖ ^ 2 +
          W * (α * γ * ⟪grad yt, ξt⟫_ℝ - α * ⟪zt - xStar, ξt⟫_ℝ) := by ring
    _ = ((t : ℝ) * ((t : ℝ) + 1)) * (f xt - f xStar) +
          (1 / η) * (‖zt - xStar‖ ^ 2 - ‖znext - xStar‖ ^ 2) +
          2 * ((t : ℝ) + 1) ^ 2 * η * ‖ξt‖ ^ 2 +
          ⟪(2 * ((t : ℝ) + 1) ^ 2 * η) • grad yt -
            (2 * ((t : ℝ) + 1)) • (zt - xStar), ξt⟫_ℝ := by
        rw [hW1, hW2, hW3, hinner_eq]

/-- **Accelerated stochastic Nesterov objective gap bound (`8.16`).**
For convex `L`-smooth `f : E → ℝ` minimized at `xStar` with step size `0 < η` satisfying
`2 * L * η ≤ 1`, Nesterov's accelerated stochastic approximation (`stochasticNesterovIter`) with
`α_t = 2 / (t + 2)` and `γ_t = (t + 1) η` under conditional noise variance `E[‖ξ_t‖² | ℱ_t] ≤ σ²`
satisfies:
`E[f(x_T) - f(xStar)] ≤ ‖x₀ - xStar‖² / (η T (T + 1)) + ((2 T + 1) / 3) η σ²` (`[lan2012]`).
Choosing `η ~ min(1/(2L), ‖x₀ - xStar‖ / (σ T^{3/2}))` yields the optimal `O(L / T² + σ / √T)` rate.

This differs from [lan2012] Proposition 2 by working on unconstrained Hilbert spaces `E` with
conditional martingale-difference noise variance `E[‖ξ_t‖² | ℱ_t] ≤ σ²`. -/
@[main_result,
  cite lan2012 "Proposition 2, accelerated stochastic approximation (AC-SA)" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := acceleratedGradient)
    (mode := lastIterate)
    (rate := "O(‖x₀ - x*‖² / (η T²) + η T σ²) expected objective gap")]
theorem stochastic_nesterov_convex_expected_objective_gap_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {grad : E → E} {L η σ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (_hσ : 0 ≤ σ) (hstep : 2 * L * η ≤ 1)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_conv : ∀ u v, f v ≥ f u + ⟪grad u, v - u⟫_ℝ)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    {xStar : E} (hf_min : ∀ u, f xStar ≤ f u)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_var : ∀ t, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖ξ t ω'‖ ^ 2 | ℱ t] ω ≤ σ ^ 2)
    (x₀ : E) (T : ℕ) (hT : 1 ≤ T) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (stochasticNesterovIter η G x₀ t ω).1
    (∫ ω, f (x T ω) ∂μ) - f xStar ≤
      ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) * ((T : ℝ) + 1)) +
        ((2 * (T : ℝ) + 1) / 3) * η * σ ^ 2 := by
  dsimp only
  let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → E := fun t ω ↦ (stochasticNesterovIter η G x₀ t ω).1
  let z : ℕ → Ω → E := fun t ω ↦ (stochasticNesterovIter η G x₀ t ω).2
  let y : ℕ → Ω → E := fun t ω ↦
    (1 - 2 / ((t : ℝ) + 2)) • x t ω + (2 / ((t : ℝ) + 2)) • z t ω
  let Δ : ℕ → ℝ := fun t ↦ (∫ ω, f (x t ω) ∂μ) - f xStar
  have hsetup := snag_lp2_setup (η := η) hL hf_cont hgrad_lip hf_smooth hf_min hξ_m hξ_lp2 x₀
  have hsm := hsetup.1
  have hlp := hsetup.2
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun w hw ↦ ?_⟩
    calc dist (grad w) (grad u) = ‖grad w - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖w - u‖ := hgrad_lip w u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm w u]; exact mul_lt_mul' (by linarith) hw dist_nonneg (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hEξ2 : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun t ↦ by
    have h1 := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hξ_var t)
    rw [integral_condExp (ℱ.le t)] at h1
    simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul] using h1
  have hcross_zero : ∀ t (u : Ω → E), StronglyMeasurable[ℱ t] u → MemLp u 2 μ →
      Integrable (fun ω ↦ ⟪u ω, ξ t ω⟫_ℝ) μ ∧ ∫ ω, ⟪u ω, ξ t ω⟫_ℝ ∂μ = 0 := fun t u hum hulp ↦ by
    have hint := shb_integrable_inner hulp (hξ_lp2 t)
    have hce := shb_condExp_inner_zero (ℱ.le t) hum hulp (hξ_lp2 t) (hξ_zero t)
    exact ⟨hint, by rw [← integral_condExp (ℱ.le t), integral_congr_ae hce, integral_zero]⟩
  have hone_step : ∀ t : ℕ,
      ((t : ℝ) + 1) * ((t : ℝ) + 2) * Δ (t + 1) ≤
        (t : ℝ) * ((t : ℝ) + 1) * Δ t +
          (1 / η) * (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) +
          2 * ((t : ℝ) + 1) ^ 2 * η * σ ^ 2 := fun t ↦ by
    let u : Ω → E := fun ω ↦
      (2 * ((t : ℝ) + 1) ^ 2 * η) • grad (y t ω) - (2 * ((t : ℝ) + 1)) • (z t ω - xStar)
    have hu_sm : StronglyMeasurable[ℱ t] u :=
      ((hgrad_cont.comp_stronglyMeasurable (hsm t).2.2).const_smul _).sub
        (((hsm t).2.1.sub stronglyMeasurable_const).const_smul _)
    have hu_lp : MemLp u 2 μ :=
      ((hlp t).2.2.2.1.const_smul _).sub
        ((shb_lp2_sub (hlp t).2.1 (memLp_const xStar)).const_smul _)
    have hc := hcross_zero t u hu_sm hu_lp
    have hpt : ∀ ω,
        ((t : ℝ) + 1) * ((t : ℝ) + 2) * (f (x (t + 1) ω) - f xStar) ≤
          ((t : ℝ) * ((t : ℝ) + 1)) * (f (x t ω) - f xStar) +
            (1 / η) * (‖z t ω - xStar‖ ^ 2 - ‖z (t + 1) ω - xStar‖ ^ 2) +
            2 * ((t : ℝ) + 1) ^ 2 * η * ‖ξ t ω‖ ^ 2 + ⟪u ω, ξ t ω⟫_ℝ := fun ω ↦
      snag_pt_ineq t hL hη hstep hf_conv hf_smooth (xStar := xStar) (xt := x t ω)
        (zt := z t ω) (ξt := ξ t ω)
    have hi_lhs : Integrable
        (fun ω ↦ ((t : ℝ) + 1) * ((t : ℝ) + 2) * (f (x (t + 1) ω) - f xStar)) μ :=
      (shb_int_sub (hlp (t + 1)).2.2.2.2 (integrable_const (f xStar))).const_mul _
    have hi_fx0 : Integrable (fun ω ↦ ((t : ℝ) * ((t : ℝ) + 1)) * (f (x t ω) - f xStar)) μ :=
      (shb_int_sub (hlp t).2.2.2.2 (integrable_const (f xStar))).const_mul _
    have hi_zt : Integrable (fun ω ↦ ‖z t ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp t).2.1 (memLp_const xStar)).norm.integrable_sq
    have hi_zn : Integrable (fun ω ↦ ‖z (t + 1) ω - xStar‖ ^ 2) μ :=
      (shb_lp2_sub (hlp (t + 1)).2.1 (memLp_const xStar)).norm.integrable_sq
    have hi_dz : Integrable
        (fun ω ↦ (1 / η) * (‖z t ω - xStar‖ ^ 2 - ‖z (t + 1) ω - xStar‖ ^ 2)) μ :=
      (shb_int_sub hi_zt hi_zn).const_mul (1 / η)
    have hi_xi : Integrable (fun ω ↦ 2 * ((t : ℝ) + 1) ^ 2 * η * ‖ξ t ω‖ ^ 2) μ :=
      (hξ_lp2 t).norm.integrable_sq.const_mul _
    have hi_1 := shb_int_add hi_fx0 hi_dz
    have hi_2 := shb_int_add hi_1 hi_xi
    have hi_rhs : Integrable (fun ω ↦
        ((t : ℝ) * ((t : ℝ) + 1)) * (f (x t ω) - f xStar) +
          (1 / η) * (‖z t ω - xStar‖ ^ 2 - ‖z (t + 1) ω - xStar‖ ^ 2) +
          2 * ((t : ℝ) + 1) ^ 2 * η * ‖ξ t ω‖ ^ 2 + ⟪u ω, ξ t ω⟫_ℝ) μ := shb_int_add hi_2 hc.1
    have hint := integral_mono_ae hi_lhs hi_rhs (ae_of_all _ hpt)
    rw [integral_add hi_2 hc.1, integral_add hi_1 hi_xi, integral_add hi_fx0 hi_dz,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hlp (t + 1)).2.2.2.2 (integrable_const (f xStar)),
      integral_sub (hlp t).2.2.2.2 (integrable_const (f xStar)),
      integral_sub hi_zt hi_zn, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul, hc.2, add_zero] at hint
    have hxi_bd := mul_le_mul_of_nonneg_left (hEξ2 t)
      (by positivity : 0 ≤ 2 * ((t : ℝ) + 1) ^ 2 * η)
    dsimp [Δ]; linarith only [hint, hxi_bd]
  have hsum_ineq : (T : ℝ) * ((T : ℝ) + 1) * Δ T ≤
      (1 / η) * ‖x₀ - xStar‖ ^ 2 +
        2 * η * σ ^ 2 * ∑ t ∈ range T, ((t : ℝ) + 1) ^ 2 := by
    have htele_Δ : ∑ t ∈ range T, (((t : ℝ) + 1) * ((t : ℝ) + 2) * Δ (t + 1) -
        (t : ℝ) * ((t : ℝ) + 1) * Δ t) = (T : ℝ) * ((T : ℝ) + 1) * Δ T := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n,
          (((t : ℝ) + 1) * ((t : ℝ) + 2) * Δ (t + 1) - (t : ℝ) * ((t : ℝ) + 1) * Δ t) =
          (n : ℝ) * ((n : ℝ) + 1) * Δ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
      exact htele_all T
    have htele_z : ∑ t ∈ range T,
        (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) =
        ‖x₀ - xStar‖ ^ 2 - ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n,
          (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) =
          ∫ ω, ‖z 0 ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z n ω - xStar‖ ^ 2 ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; ring
      have hz0 : ∀ ω, z 0 ω = x₀ := fun _ ↦ rfl
      have h0 : ∫ ω, ‖z 0 ω - xStar‖ ^ 2 ∂μ = ‖x₀ - xStar‖ ^ 2 := by
        simp [hz0]
      rw [htele_all T, h0]
    have hzT_nn : 0 ≤ ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hstep_rearr : ∀ t : ℕ,
        ((t : ℝ) + 1) * ((t : ℝ) + 2) * Δ (t + 1) - (t : ℝ) * ((t : ℝ) + 1) * Δ t ≤
          (1 / η) * (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) +
            2 * η * σ ^ 2 * ((t : ℝ) + 1) ^ 2 := fun t ↦ by
      linarith only [hone_step t]
    calc (T : ℝ) * ((T : ℝ) + 1) * Δ T
        = ∑ t ∈ range T, (((t : ℝ) + 1) * ((t : ℝ) + 2) * Δ (t + 1) -
            (t : ℝ) * ((t : ℝ) + 1) * Δ t) := htele_Δ.symm
      _ ≤ ∑ t ∈ range T,
            ((1 / η) * (∫ ω, ‖z t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖z (t + 1) ω - xStar‖ ^ 2 ∂μ) +
              2 * η * σ ^ 2 * ((t : ℝ) + 1) ^ 2) := sum_le_sum fun t _ ↦ hstep_rearr t
      _ = (1 / η) * (‖x₀ - xStar‖ ^ 2 - ∫ ω, ‖z T ω - xStar‖ ^ 2 ∂μ) +
            2 * η * σ ^ 2 * ∑ t ∈ range T, ((t : ℝ) + 1) ^ 2 := by
          simp only [sum_add_distrib, ← mul_sum, htele_z]
      _ ≤ (1 / η) * ‖x₀ - xStar‖ ^ 2 +
            2 * η * σ ^ 2 * ∑ t ∈ range T, ((t : ℝ) + 1) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left (sub_le_self (‖x₀ - xStar‖ ^ 2) hzT_nn)
            (by positivity : 0 ≤ 1 / η)
          linarith only [h1]
  have hsum_sq : ∑ t ∈ range T, ((t : ℝ) + 1) ^ 2 =
      (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6 := by
    have hall : ∀ n : ℕ, 6 * ∑ t ∈ range n, ((t : ℝ) + 1) ^ 2 =
        (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, mul_add, ih]
        push_cast; ring
    linarith only [hall T]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hden_pos : 0 < (T : ℝ) * ((T : ℝ) + 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum_ineq hden_pos.le
  rw [hsum_sq] at hdiv
  have hlhs_eq : Δ T = ((T : ℝ) * ((T : ℝ) + 1) * Δ T) / ((T : ℝ) * ((T : ℝ) + 1)) := by
    field_simp [hden_pos.ne']
  have hrhs_eq : ((1 / η) * ‖x₀ - xStar‖ ^ 2 +
        2 * η * σ ^ 2 * ((T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6)) /
        ((T : ℝ) * ((T : ℝ) + 1)) =
      ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) * ((T : ℝ) + 1)) +
        ((2 * (T : ℝ) + 1) / 3) * η * σ ^ 2 := by
    field_simp [hη.ne', hT_pos.ne', (show (T : ℝ) + 1 ≠ 0 by positivity)]; ring
  dsimp [Δ] at hlhs_eq hdiv
  rw [hlhs_eq, ← hrhs_eq]
  exact hdiv

end StochasticNesterov

end OptimizationDynamics.StochasticOptimization
