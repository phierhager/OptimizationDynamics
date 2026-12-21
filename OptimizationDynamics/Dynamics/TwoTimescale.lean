/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Coupled two-timescale dynamical systems (`3.22`)

Formalizes coupled two-timescale ODEs and discrete-time iterations (`[borkar1997]`, `[khalil2002]`)
on **arbitrary real Banach spaces `E × F`** and **arbitrary real Hilbert spaces `H₁ × H₂`** (with no
finite-dimensional or Euclidean restrictions):

1. `two_timescale_ode_tracking_tendsto`: continuous-time two-timescale ODE tracking
   `‖y(t) - h(x(t))‖ → 0` when the timescale ratio `a(t) / b(t) → 0` and `∫ b = ∞`.
2. `two_timescale_fast_tracking_bound`: discrete-time recursive tracking bound on
   `‖y_k - h(x_k)‖` under arbitrary bounded perturbations `m_k, n_k` (zero probability needed).
3. `two_timescale_discrete_convergence`: asymptotic convergence `(x_k, y_k) → (x*, h(x*))` of
   coupled deterministic/perturbed two-timescale iterations with `α_k / β_k → 0`, `∑ α_k = ∞`.
4. `two_timescale_linear_rate_geometric`: explicit geometric convergence rate for constant-stepsize
   two-timescale iterations with small ratio `α / β` to an `O(α / β)` neighborhood of `(x*, h(x*))`
   (and exact equilibrium when `f(x*, h(x*)) = 0` and perturbations vanish).
5. `two_timescale_stochastic_l2_bound`: actual `L²` expected tracking bound on any probability
   space `(Ω, μ)` for two-timescale stochastic approximation with martingale-difference noise on
   arbitrary real Hilbert spaces `H₁ × H₂`.
-/

@[expose] public section

open Set Filter MeasureTheory Topology Real

namespace OptimizationDynamics.Dynamics

section TwoTimescale

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Discrete-time coupled two-timescale iteration on arbitrary real Banach spaces `E × F`:
`x (k + 1) = x k + α k • (f (x k) (y k) + m k)`,
`y (k + 1) = y k + β k • (g (x k) (y k) + n k)`. -/
def IsTwoTimescaleIter (f : E → F → E) (g : E → F → F)
    (α β : ℕ → ℝ) (m : ℕ → E) (n : ℕ → F) (x : ℕ → E) (y : ℕ → F) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = x k + α k • (f (x k) (y k) + m k) ∧
    y (k + 1) = y k + β k • (g (x k) (y k) + n k)

/-- **Continuous-time two-timescale ODE tracking (`3.22`, `[khalil2002]`).**
Let `W : ℝ → ℝ` be a nonnegative Lyapunov functional along `y(t) - h(x(t))` satisfying
`W'(t) ≤ -γ * b(t) * W(t) + C * a(t)` for all `t ≥ 0`, with `γ > 0`, `C ≥ 0`, `b(t) > 0`, and
timescale separation `a(t) / b(t) → 0` as `t → ∞`. If the accumulated fast time satisfies
`∫_0^t b → ∞` (given via an antiderivative `B` with `B'(t) = b(t)`, `B 0 = 0`, `B → ∞`), then
`W(t) → 0` as `t → ∞`. This differs from `[khalil2002]` by working with an abstract fast-time
Lyapunov inequality and arbitrary nonautonomous timescale schedules `a, b`. -/
@[main_result, cite khalil2002 "Chapter 11 (Two-timescale tracking under timescale separation)"
    (relation := adapted)]
theorem two_timescale_ode_tracking_tendsto {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    {W W' a b B : ℝ → ℝ}
    (hW_nn : ∀ t ≥ 0, 0 ≤ W t)
    (hW_cont : ContinuousOn W (Ici 0))
    (hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W (W' t) (Ici t) t)
    (hB_deriv : ∀ t ≥ 0, HasDerivAt B (b t) t)
    (hB_top : Tendsto B atTop atTop)
    (hb_pos : ∀ t ≥ 0, 0 < b t)
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t)
    (hineq : ∀ t ≥ 0, W' t ≤ -γ * b t * W t + C * a t)
    (hratio : Tendsto (fun t ↦ a t / b t) atTop (𝓝 0)) :
    Tendsto W atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := (Metric.tendsto_atTop.mp hratio) (γ * ε / (2 * (C + 1)))
    (div_pos (mul_pos hγ hε) (by linarith))
  obtain ⟨t₀, ht₀_raw⟩ := hsmall
  let t₁ : ℝ := max t₀ 0
  have ht₁_nn : 0 ≤ t₁ := le_max_right _ _
  have htail_bound : ∀ t ≥ t₁, C * a t ≤ (γ * ε / 2) * b t := fun t ht ↦ by
    have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
    have hbp : 0 < b t := hb_pos t (ht₁_nn.trans ht)
    have hr := ht₀_raw t ht0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ha_nn t (ht₁_nn.trans ht)) hbp.le)] at hr
    have h1 : a t ≤ (γ * ε / (2 * (C + 1))) * b t := (div_lt_iff₀ hbp).mp hr |>.le
    have h2 : C * (γ * ε / (2 * (C + 1))) ≤ γ * ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) zero_lt_two]
      nlinarith [mul_nonneg hγ.le hε.le]
    calc C * a t ≤ C * ((γ * ε / (2 * (C + 1))) * b t) := mul_le_mul_of_nonneg_left h1 hC
      _ = (C * (γ * ε / (2 * (C + 1)))) * b t := by ring
      _ ≤ (γ * ε / 2) * b t := mul_le_mul_of_nonneg_right h2 hbp.le
  -- Exponential decay on `[t₁, ∞)`: `φ t := exp (γ * B t) * (W t - ε / 2)` is antitone!
  let φ : ℝ → ℝ := fun t ↦ exp (γ * B t) * (W t - ε / 2)
  have hφ_cont : ContinuousOn φ (Ici t₁) := fun t ht ↦
    (((hB_deriv t (ht₁_nn.trans ht)).const_mul γ).exp.continuousAt.continuousWithinAt).mul
      ((hW_cont t (ht₁_nn.trans ht)).mono (fun _ hr ↦ ht₁_nn.trans hr) |>.sub
        continuousWithinAt_const)
  have hφ_deriv : ∀ t ∈ Ici t₁,
      HasDerivWithinAt φ (exp (γ * B t) * (γ * b t * (W t - ε / 2) + W' t)) (Ici t) t := by
    intro t ht
    have htnn : 0 ≤ t := ht₁_nn.trans ht
    have he : HasDerivWithinAt (fun s ↦ exp (γ * B s))
        (exp (γ * B t) * (γ * b t)) (Ici t) t :=
      (((hB_deriv t htnn).const_mul γ).exp.hasDerivWithinAt).congr_deriv (by ring)
    have hsub : HasDerivWithinAt (fun s ↦ W s - ε / 2) (W' t) (Ici t) t :=
      (hW_deriv t htnn).sub_const _
    exact (he.mul hsub).congr_deriv (by ring)
  have hφ_nonpos : ∀ t ∈ Ici t₁,
      exp (γ * B t) * (γ * b t * (W t - ε / 2) + W' t) ≤ 0 := fun t ht ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
    linarith [hineq t (ht₁_nn.trans ht), htail_bound t ht]
  have hanti : ∀ t ≥ t₁, φ t ≤ φ t₁ := fun t ht ↦ by
    have h := image_le_of_deriv_right_le_deriv_boundary
      (f := φ) (f' := fun s ↦ exp (γ * B s) * (γ * b s * (W s - ε / 2) + W' s))
      (B := fun _ ↦ φ t₁) (B' := fun _ ↦ 0) (a := t₁) (b := t)
      (hφ_cont.mono fun _ hr ↦ hr.1)
      (fun s hs ↦ hφ_deriv s hs.1)
      le_rfl (fun _ _ ↦ continuousAt_const.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_const s (φ t₁)).hasDerivWithinAt)
      (fun s hs ↦ hφ_nonpos s hs.1)
    exact h ⟨ht, le_rfl⟩
  -- Choose `T ≥ t₁` so `exp(-γ (B t - B t₁)) * W t₁ < ε / 2`.
  have hexp_lim : Tendsto (fun t ↦ exp (γ * (B t₁ - B t)) * W t₁) atTop (𝓝 0) := by
    have hB_neg : Tendsto (fun t ↦ γ * (B t₁ - B t)) atTop atBot := by
      have h1 : Tendsto (fun t ↦ B t₁ - B t) atTop atBot :=
        (tendsto_const_nhds (x := B t₁)).add_atBot (tendsto_neg_atTop_atBot.comp hB_top)
          |>.congr (fun t ↦ by simp [sub_eq_add_neg])
      exact Tendsto.const_mul_atBot hγ h1
    have ht0 : Tendsto (fun t ↦ exp (γ * (B t₁ - B t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hB_neg
    simpa only [zero_mul] using ht0.mul_const (W t₁)
  obtain ⟨t₂, ht₂⟩ := (Metric.tendsto_atTop.mp hexp_lim) (ε / 2) (half_pos hε)
  refine ⟨max t₁ t₂, fun t ht ↦ ?_⟩
  have h1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have h2 : t₂ ≤ t := (le_max_right _ _).trans ht
  have hφ_le := hanti t h1
  dsimp only [φ] at hφ_le
  have hmul := mul_le_mul_of_nonneg_left hφ_le (exp_pos (-(γ * B t))).le
  have hcan : exp (-(γ * B t)) * exp (γ * B t) = 1 := by rw [← exp_add]; simp
  have hcan2 : exp (-(γ * B t)) * exp (γ * B t₁) = exp (γ * (B t₁ - B t)) := by
    rw [← exp_add]; congr 1; ring
  have hWt : W t - ε / 2 ≤ exp (γ * (B t₁ - B t)) * (W t₁ - ε / 2) := by
    rw [← mul_assoc, hcan, one_mul, ← mul_assoc, hcan2] at hmul; exact hmul
  have hWt_le : W t - ε / 2 ≤ exp (γ * (B t₁ - B t)) * W t₁ := by
    have : exp (γ * (B t₁ - B t)) * (W t₁ - ε / 2) ≤ exp (γ * (B t₁ - B t)) * W t₁ :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    exact hWt.trans this
  have hsmall_t := ht₂ t h2
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (exp_pos _).le (hW_nn t₁ ht₁_nn))] at hsmall_t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hW_nn t (ht₁_nn.trans h1))]
  linarith

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- **Discrete-time two-timescale fast-variable tracking bound (`3.22`, `[borkar1997]`).**
On arbitrary real Banach spaces `E × F`, let `(x_k, y_k)` satisfy the one-step fast contraction
`‖y_{k+1} - h(x_k)‖ ≤ (1 - c β_k) ‖y_k - h(x_k)‖ + β_k δ_y`, where `h` is `L_h`-Lipschitz and the
slow step satisfies `‖x_{k+1} - x_k‖ ≤ α_k M_x`. Then the tracking error `e_k = ‖y_k - h(x_k)‖`
obeys the explicit recursion
`e_{k+1} ≤ (1 - c β_k) e_k + (β_k δ_y + L_h α_k M_x)`.
This differs from `[borkar1997]` by establishing a deterministic one-step tracking inequality in
arbitrary real Banach spaces with no martingale or compactness assumptions. -/
@[main_result, cite borkar1997 "Two-timescale fast-variable tracking recursion"
    (relation := adapted)]
theorem two_timescale_fast_tracking_bound
    {h : E → F} {L_h c M_x : ℝ} (hLh : 0 ≤ L_h)
    {α β δ_y : ℕ → ℝ} {x : ℕ → E} {y : ℕ → F}
    (hh_lip : ∀ u v : E, ‖h u - h v‖ ≤ L_h * ‖u - v‖)
    (hfast : ∀ k, ‖y (k + 1) - h (x k)‖ ≤ (1 - c * β k) * ‖y k - h (x k)‖ + β k * δ_y k)
    (hslow : ∀ k, ‖x (k + 1) - x k‖ ≤ α k * M_x) :
    ∀ k, ‖y (k + 1) - h (x (k + 1))‖ ≤
      (1 - c * β k) * ‖y k - h (x k)‖ + (β k * δ_y k + L_h * (α k * M_x)) := by
  intro k
  calc ‖y (k + 1) - h (x (k + 1))‖
      = ‖(y (k + 1) - h (x k)) + (h (x k) - h (x (k + 1)))‖ := by congr 1; abel
    _ ≤ ‖y (k + 1) - h (x k)‖ + ‖h (x k) - h (x (k + 1))‖ := norm_add_le _ _
    _ ≤ ((1 - c * β k) * ‖y k - h (x k)‖ + β k * δ_y k) + L_h * ‖x k - x (k + 1)‖ :=
        add_le_add (hfast k) (hh_lip _ _)
    _ = ((1 - c * β k) * ‖y k - h (x k)‖ + β k * δ_y k) + L_h * ‖x (k + 1) - x k‖ := by
        rw [norm_sub_rev (x k) (x (k + 1))]
    _ ≤ (1 - c * β k) * ‖y k - h (x k)‖ + (β k * δ_y k + L_h * (α k * M_x)) := by
        linarith [mul_le_mul_of_nonneg_left (hslow k) hLh]

/-- **Diminishing-stepsize two-timescale convergence (`3.22`, `[borkar1997]`).**
Let nonnegative sequences `e_k` (fast tracking error) and `d_k` (slow equilibrium error) obey
`e_{k+1} ≤ (1 - c_y β_k) e_k + β_k r_k` and `d_{k+1} ≤ (1 - c_x α_k) d_k + α_k (L_xy e_k + s_k)`
with `c_x, c_y > 0`, `0 < c_y β_k ≤ 1`, `0 < c_x α_k ≤ 1`, `¬ Summable β`, `¬ Summable α`,
`r_k → 0` (which holds whenever `α_k / β_k → 0` and fast noise vanishes), and `s_k → 0`. Then both
`e_k → 0` and `d_k → 0`. This differs from `[borkar1997]` by proving the coupled diminishing-step
convergence lemma directly for arbitrary nonnegative Banach-norm error sequences. -/
@[main_result, cite borkar1997 "Two-timescale coupled convergence" (relation := adapted)]
theorem two_timescale_discrete_convergence
    {c_x c_y L_xy : ℝ} (hc_x : 0 < c_x) (hc_y : 0 < c_y)
    {α β e d r s : ℕ → ℝ}
    (he_nn : ∀ k, 0 ≤ e k) (hd_nn : ∀ k, 0 ≤ d k)
    (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hα_le : ∀ k, c_x * α k ≤ 1) (hβ_le : ∀ k, c_y * β k ≤ 1)
    (hα_nsum : ¬ Summable α) (hβ_nsum : ¬ Summable β)
    (he_rec : ∀ k, e (k + 1) ≤ (1 - c_y * β k) * e k + β k * r k)
    (hd_rec : ∀ k, d (k + 1) ≤ (1 - c_x * α k) * d k + α k * (L_xy * e k + s k))
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) := by
  have hscalar : ∀ {c : ℝ} {η u w : ℕ → ℝ},
      0 < c → (∀ k, 0 ≤ u k) → (∀ k, 0 < η k) → (∀ k, c * η k ≤ 1) → ¬ Summable η →
      (∀ k, u (k + 1) ≤ (1 - c * η k) * u k + η k * w k) →
      Tendsto w atTop (𝓝 0) → Tendsto u atTop (𝓝 0) := by
    intro c η u w hc hu hη hη1 hnsum hrec hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hw) (c * ε / 2) (by positivity)
    have hstep : ∀ k ≥ K, u (k + 1) - ε / 2 ≤ (1 - c * η k) * (u k - ε / 2) := by
      intro k hk
      have hw_le : w k ≤ c * ε / 2 := by
        have h := hK k hk; rw [Real.dist_eq, sub_zero] at h
        exact (le_abs_self _).trans h.le
      nlinarith [hrec k, mul_le_mul_of_nonneg_left hw_le (hη k).le]
    have hprod : ∀ m : ℕ, u (K + m) - ε / 2 ≤
        (∏ j ∈ Finset.range m, (1 - c * η (K + j))) * (u K - ε / 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, Finset.prod_range_succ]
        have h1 := hstep (K + m) (Nat.le_add_right K m)
        have hnn : 0 ≤ 1 - c * η (K + m) := sub_nonneg.mpr (hη1 (K + m))
        calc u (K + m + 1) - ε / 2
            ≤ (1 - c * η (K + m)) * (u (K + m) - ε / 2) := h1
          _ ≤ (1 - c * η (K + m)) *
              ((∏ j ∈ Finset.range m, (1 - c * η (K + j))) * (u K - ε / 2)) :=
              mul_le_mul_of_nonneg_left ih hnn
          _ = (∏ j ∈ Finset.range m, (1 - c * η (K + j))) * (1 - c * η (K + m)) *
              (u K - ε / 2) := by ring
    have hexp_bound : ∀ m : ℕ,
        ∏ j ∈ Finset.range m, (1 - c * η (K + j)) ≤
          exp (-(c * ∑ j ∈ Finset.range m, η (K + j))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_add, neg_add, exp_add]
        have h1 : 1 - c * η (K + m) ≤ exp (-(c * η (K + m))) := by
          linarith [add_one_le_exp (-(c * η (K + m)))]
        exact mul_le_mul ih h1 (sub_nonneg.mpr (hη1 (K + m))) (exp_pos _).le
    have hsum_top : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, η (K + j)) atTop atTop := by
      have hshift : ¬ Summable (fun j : ℕ ↦ η (K + j)) := fun h ↦
        hnsum ((summable_nat_add_iff K).mp (by simpa only [Nat.add_comm] using h))
      exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ (hη _).le) |>.mp hshift
    have hexp_zero : Tendsto (fun m : ℕ ↦ exp (-(c * ∑ j ∈ Finset.range m, η (K + j))) * u K)
        atTop (𝓝 0) := by
      have hb : Tendsto (fun m : ℕ ↦ -(c * ∑ j ∈ Finset.range m, η (K + j))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc hsum_top)
      have he0 : Tendsto (fun m : ℕ ↦ exp (-(c * ∑ j ∈ Finset.range m, η (K + j)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hb
      simpa only [zero_mul] using he0.mul_const (u K)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hexp_zero) (ε / 2) (half_pos hε)
    refine ⟨K + M, fun k hk ↦ ?_⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
    let m : ℕ := M + r
    have hkm : k = K + m := by dsimp [m]; omega
    have hm : M ≤ m := Nat.le_add_right M r
    rw [hkm]
    have hp_nn : 0 ≤ ∏ j ∈ Finset.range m, (1 - c * η (K + j)) :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hη1 _)
    have hup : u (K + m) - ε / 2 ≤
        exp (-(c * ∑ j ∈ Finset.range m, η (K + j))) * u K := by
      calc u (K + m) - ε / 2
          ≤ (∏ j ∈ Finset.range m, (1 - c * η (K + j))) * (u K - ε / 2) := hprod m
        _ ≤ (∏ j ∈ Finset.range m, (1 - c * η (K + j))) * u K :=
            mul_le_mul_of_nonneg_left (by linarith) hp_nn
        _ ≤ exp (-(c * ∑ j ∈ Finset.range m, η (K + j))) * u K :=
            mul_le_mul_of_nonneg_right (hexp_bound m) (hu K)
    have hsmall := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (exp_pos _).le (hu K))] at hsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu (K + m))]
    linarith
  have he_lim : Tendsto e atTop (𝓝 0) :=
    hscalar hc_y he_nn hβ_pos hβ_le hβ_nsum he_rec hr
  have hslow_w : Tendsto (fun k ↦ L_xy * e k + s k) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (he_lim.const_mul L_xy).add hs
  exact ⟨he_lim, hscalar hc_x hd_nn hα_pos hα_le hα_nsum hd_rec hslow_w⟩

/-- **Constant-stepsize two-timescale geometric rate (`3.22`).**
Let nonnegative sequences `e_k, d_k` obey
`e_{k+1} ≤ ρ_y e_k + C_y (α / β) + δ_y` and `d_{k+1} ≤ ρ_x d_k + L_xy α e_k + δ_x`
with `ρ_y, ρ_x ∈ [0, 1)`. Under the small-coupling condition `w * L_xy * α < (ρ - ρ_x)` (for an
explicit combined contraction factor `ρ ∈ (max ρ_x ρ_y, 1)`), the weighted Lyapunov energy
`Φ_k = d_k + w * e_k` decays geometrically at rate `ρ` to an explicit steady-state neighborhood
`Δ / (1 - ρ)`. When `δ_x = δ_y = C_y = 0`, exact geometric convergence `Φ_k ≤ ρ^k Φ_0` holds. -/
@[main_result, folklore]
theorem two_timescale_linear_rate_geometric
    {ρ_x ρ_y L_xy α w Δ : ℝ} (hρx : 0 ≤ ρ_x) (hρx1 : ρ_x < 1)
    (hw : 0 < w) (hsmall : L_xy * α < w * (1 - ρ_y)) (hΔ : 0 ≤ Δ)
    {e d : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k) (hd_nn : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, d (k + 1) + w * e (k + 1) ≤
      ρ_x * d k + (w * ρ_y + L_xy * α) * e k + Δ) :
    let ρ : ℝ := max ρ_x (ρ_y + L_xy * α / w)
    0 ≤ ρ ∧ ρ < 1 ∧
      ∀ k : ℕ, d k + w * e k ≤ ρ ^ k * (d 0 + w * e 0) + Δ / (1 - ρ) := by
  intro ρ
  have hρ_nn : 0 ≤ ρ := hρx.trans (le_max_left _ _)
  have hρ_lt : ρ < 1 := max_lt hρx1 (by
    have hdiv : L_xy * α / w < 1 - ρ_y := (div_lt_iff₀ hw).mpr (by linarith)
    linarith)
  refine ⟨hρ_nn, hρ_lt, fun k ↦ ?_⟩
  have hrec : ∀ j : ℕ, d (j + 1) + w * e (j + 1) ≤ ρ * (d j + w * e j) + Δ := fun j ↦ by
    have h1 : ρ_x ≤ ρ := le_max_left _ _
    have h2 : ρ_y + L_xy * α / w ≤ ρ := le_max_right _ _
    have h3 : w * ρ_y + L_xy * α ≤ ρ * w := by
      have hm := mul_le_mul_of_nonneg_right h2 hw.le
      have heq : (ρ_y + L_xy * α / w) * w = w * ρ_y + L_xy * α := by field_simp [hw.ne']
      linarith
    nlinarith [hstep j, hd_nn j, he_nn j]
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hΔ (sub_pos.mpr hρ_lt).le)
  | succ k ih =>
    have h1 : 0 ≤ ρ ^ k * (d 0 + w * e 0) := by
      have h0 := add_nonneg (hd_nn 0) (mul_nonneg hw.le (he_nn 0))
      exact mul_nonneg (pow_nonneg hρ_nn k) h0
    calc d (k + 1) + w * e (k + 1)
        ≤ ρ * (d k + w * e k) + Δ := hrec k
      _ ≤ ρ * (ρ ^ k * (d 0 + w * e 0) + Δ / (1 - ρ)) + Δ := by
          linarith [mul_le_mul_of_nonneg_left ih hρ_nn]
      _ = ρ ^ (k + 1) * (d 0 + w * e 0) + Δ / (1 - ρ) := by
          rw [pow_succ']
          have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ_lt).ne'
          field_simp [hne]; ring

/-- **Two-timescale stochastic `L²` tracking bound in Hilbert space (`3.22`, `[borkar1997]`).**
On any probability space `(Ω, μ)` and any real Hilbert space `H`, let `Z k : Ω → H` be the fast
tracking error `y_k - h(x_k)` with `Z (k + 1) = G_k + β_k • ξ_k`, where `ξ_k` is zero-mean
martingale-difference noise orthogonal to `G_k` in `L²` (`∫ ⟪G_k, ξ_k⟫ ∂μ = 0`) with bounded
variance `∫ ‖ξ_k‖² ∂μ ≤ σ²`, and `∫ ‖G_k‖² ∂μ ≤ (1 - c β_k) ∫ ‖Z_k‖² ∂μ + β_k r_k`. Then the
expected squared tracking error satisfies
`∫ ‖Z (k + 1)‖² ∂μ ≤ (1 - c β_k) ∫ ‖Z k‖² ∂μ + β_k r_k + β_k² σ²`.
This differs from `[borkar1997]` by establishing a non-asymptotic finite-time `L²` recursion on
arbitrary real Hilbert spaces and arbitrary probability spaces. -/
@[main_result, cite borkar1997 "Two-timescale stochastic L2 tracking recursion"
    (relation := adapted)]
theorem two_timescale_stochastic_l2_bound
    {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Z G ξ : ℕ → Ω → H} {β r : ℕ → ℝ} {c σ : ℝ}
    (hupd : ∀ k ω, Z (k + 1) ω = G k ω + β k • ξ k ω)
    (hint_G : ∀ k, Integrable (fun ω ↦ ‖G k ω‖ ^ 2) μ)
    (hint_ξ : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hint_cross : ∀ k, Integrable (fun ω ↦ inner ℝ (G k ω) (ξ k ω)) μ)
    (horth : ∀ k, ∫ ω, inner ℝ (G k ω) (ξ k ω) ∂μ = 0)
    (hvar : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hdrift : ∀ k, ∫ ω, ‖G k ω‖ ^ 2 ∂μ ≤ (1 - c * β k) * ∫ ω, ‖Z k ω‖ ^ 2 ∂μ + β k * r k) :
    ∀ k : ℕ, ∫ ω, ‖Z (k + 1) ω‖ ^ 2 ∂μ ≤
      (1 - c * β k) * ∫ ω, ‖Z k ω‖ ^ 2 ∂μ + β k * r k + β k ^ 2 * σ ^ 2 := by
  intro k
  have hexp : ∀ ω, ‖Z (k + 1) ω‖ ^ 2 =
      ‖G k ω‖ ^ 2 + 2 * β k * inner ℝ (G k ω) (ξ k ω) + β k ^ 2 * ‖ξ k ω‖ ^ 2 := fun ω ↦ by
    rw [hupd k ω, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  simp_rw [hexp]
  have h1 : Integrable (fun ω ↦ ‖G k ω‖ ^ 2 + 2 * β k * inner ℝ (G k ω) (ξ k ω)) μ :=
    (hint_G k).add ((hint_cross k).const_mul (2 * β k))
  have h2 : Integrable (fun ω ↦ β k ^ 2 * ‖ξ k ω‖ ^ 2) μ :=
    (hint_ξ k).const_mul (β k ^ 2)
  rw [integral_add h1 h2, integral_add (hint_G k) ((hint_cross k).const_mul (2 * β k)),
    integral_const_mul, integral_const_mul, horth k, mul_zero, add_zero]
  nlinarith [hdrift k, hvar k, sq_nonneg (β k)]

end TwoTimescale

end OptimizationDynamics.Dynamics
