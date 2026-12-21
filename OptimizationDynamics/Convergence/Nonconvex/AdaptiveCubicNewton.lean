/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Nonconvex.TrustRegionAndCubicNewton
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau

/-!
# Adaptive Cubic Regularization (ARC) and Inexact Cubic Newton (`6.16`)

Extends `TrustRegionAndCubicNewton` with Cartis–Gould–Toint adaptive cubic regularization (`ARC`)
and inexact Hessian / inexact subproblem cubic Newton complexity on arbitrary real Hilbert spaces
`H` (`[nesterov2006]`, `[cartis2011]`):

1. **Regularization parameter upper bound** (`arc_sigma_upper_bound`): whenever `σ k ≥ σ_crit`
   forces a successful step (which holds for `σ_crit = L₂` in exact ARC and
   `σ_crit = L₂ + 3 * κ_H` under `‖Bhat - B‖ ≤ κ_H * ‖s‖`), the adaptive parameter remains uniformly
   bounded above by `max (σ 0) (γ_inc * σ_crit)` — without knowing `L₂` in advance.
2. **Unsuccessful-step log bound** (`arc_unsuccessful_steps_bound`): relates the count `nU` of
   unsuccessful steps to the count `nS` of successful steps via
   `nU ≤ (log (σ_max / σ 0) + nS * log (γ_dec⁻¹)) / log γ_inc`.
3. **Exact ARC `O(ε_g^{-3/2})` first-order complexity** (`arc_first_order_complexity`):
   total (successful + unsuccessful) iteration bound for exact ARC without knowing `L₂`.
4. **Exact ARC `O(max (ε_g^{-3/2}) (ε_H^{-3}))` second-order complexity**
   (`arc_second_order_complexity`): total iteration bound reaching `(ε_g, ε_H)`-approximate
   second-order stationarity without knowing `L₂` (hence `O(ε^{-3})` at `ε_g = ε_H = ε`).
5. **Inexact Hessian & inexact subproblem cubic Newton**
   (`inexact_cubic_step_stationarity` and `inexact_cubic_second_order_complexity`):
   under `‖Bhat_k - B (x k)‖ ≤ κ_H * ‖s k‖`, inexact subproblem stationarity
   `‖g (x k) + Bhat_k (s k) + ((σ k / 2) * ‖s k‖) • s k‖ ≤ κ_θ * ‖s k‖ ^ 2`, approximate curvature
   `-(κ_c * ‖s k‖) * ‖d‖ ^ 2 ≤ ⟪Bhat_k d, d⟫_ℝ + (σ k / 2) * ‖s k‖ * ‖d‖ ^ 2`, and model decrease
   `c_m * σ k * ‖s k‖ ^ 3 ≤ pred k`, proves the same sharp `O(max (ε_g^{-3/2}) (ε_H^{-3}))`
   total iteration complexity on arbitrary real Hilbert spaces `H`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section AdaptiveCubicNewton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Uniform upper bound on the ARC regularization parameter** `[cartis2011]`:
if `σ k ≥ σ_crit` forces a successful step with nonincreasing regularization
(`σ (k + 1) ≤ σ k`), while unsuccessful steps multiply `σ k` by at most `γ_inc ≥ 1`
(and successful steps never increase `σ k`), then for every `k ≤ N`,
`σ k ≤ max (σ 0) (γ_inc * σ_crit)`.
This statement differs from `[cartis2011]` by abstracting the acceptance predicate `succ` so the
bound applies uniformly to exact and inexact adaptive cubic regularization. -/
@[main_result, cite cartis2011 "Lemma 2.1, uniform upper bound on regularization parameter"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := lastIterate)
    (rate := "Uniform ARC regularization upper bound")]
theorem arc_sigma_upper_bound {σ : ℕ → ℝ} {succ : ℕ → Bool} {σ_crit γ_inc : ℝ} {N : ℕ}
    (_hσ_crit : 0 ≤ σ_crit) (hγ_inc : 1 ≤ γ_inc)
    (hforce : ∀ k < N, σ_crit ≤ σ k → succ k = true)
    (hupd_succ : ∀ k < N, succ k = true → σ (k + 1) ≤ σ k)
    (hupd_fail : ∀ k < N, succ k = false → σ (k + 1) ≤ γ_inc * σ k) :
    ∀ k ≤ N, σ k ≤ max (σ 0) (γ_inc * σ_crit) := by
  intro k
  induction k with
  | zero => intro _; exact le_max_left _ _
  | succ m ih =>
    intro hm
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have ihm := ih (Nat.le_of_succ_le hm)
    cases hs : succ m
    · have hm_lt_crit : σ m < σ_crit := by
        by_contra hge
        have htrue := hforce m hm_lt (le_of_not_gt hge)
        rw [hs] at htrue
        exact Bool.false_ne_true htrue
      have h1 := hupd_fail m hm_lt hs
      have h2 : γ_inc * σ m ≤ γ_inc * σ_crit :=
        mul_le_mul_of_nonneg_left hm_lt_crit.le (by linarith)
      exact (h1.trans h2).trans (le_max_right _ _)
    · exact (hupd_succ m hm_lt hs).trans ihm

/-- **Logarithmic bound on unsuccessful ARC iterations** `[cartis2011]`:
if `0 < σ 0`, `σ k ≤ σ_max` for all `k ≤ N`, successful steps decrease `σ` by at most `γ_dec`
(`γ_dec * σ k ≤ σ (k + 1)` with `0 < γ_dec ≤ 1`), and unsuccessful steps increase `σ` by at least
`γ_inc` (`γ_inc * σ k ≤ σ (k + 1)` with `1 < γ_inc`), then
`nU ≤ (log (σ_max / σ 0) + nS * log (γ_dec⁻¹)) / log γ_inc`.
This statement differs from `[cartis2011]` by stating the exact finite-horizon counting bound
for any adaptive update schedule obeying `(γ_dec, γ_inc)`. -/
@[main_result, cite cartis2011 "Theorem 2.1, unsuccessful iteration count bound"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := lastIterate)
    (rate := "Logarithmic ARC unsuccessful step count bound")]
theorem arc_unsuccessful_steps_bound {σ : ℕ → ℝ} {succ : ℕ → Bool}
    {σ_max γ_dec γ_inc : ℝ} {N : ℕ}
    (hσ0 : 0 < σ 0) (hσ_max : 0 < σ_max)
    (hγ_dec_pos : 0 < γ_dec) (_hγ_dec_le : γ_dec ≤ 1) (hγ_inc : 1 < γ_inc)
    (hσ_le : ∀ k ≤ N, σ k ≤ σ_max)
    (hupd_succ : ∀ k < N, succ k = true → γ_dec * σ k ≤ σ (k + 1))
    (hupd_fail : ∀ k < N, succ k = false → γ_inc * σ k ≤ σ (k + 1)) :
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (nU : ℝ) ≤ (Real.log (σ_max / σ 0) + (nS : ℝ) * Real.log (γ_dec⁻¹)) / Real.log γ_inc := by
  intro nS nU
  have hlog_inc_pos : 0 < Real.log γ_inc := Real.log_pos hγ_inc
  have hγ_inc_pos : 0 < γ_inc := zero_lt_one.trans hγ_inc
  have hprod : ∀ m ≤ N,
      σ 0 * (γ_dec ^ ((range m).filter fun k ↦ succ k = true).card) *
        (γ_inc ^ ((range m).filter fun k ↦ succ k = false).card) ≤ σ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hklt : k < N := Nat.lt_of_succ_le hk
      rw [Finset.range_add_one]
      cases hs : succ k
      · simp only [Finset.filter_insert, hs, ite_false, ite_true, Bool.false_eq_true]
        rw [Finset.card_insert_of_notMem (by simp)]
        calc σ 0 * γ_dec ^ ((range k).filter fun j ↦ succ j = true).card *
              γ_inc ^ (((range k).filter fun j ↦ succ j = false).card + 1)
            = γ_inc * (σ 0 * γ_dec ^ ((range k).filter fun j ↦ succ j = true).card *
              γ_inc ^ ((range k).filter fun j ↦ succ j = false).card) := by rw [pow_succ]; ring
          _ ≤ γ_inc * σ k := mul_le_mul_of_nonneg_left ihk hγ_inc_pos.le
          _ ≤ σ (k + 1) := hupd_fail k hklt hs
      · simp only [Finset.filter_insert, hs, ite_true, ite_false, Bool.true_eq_false]
        rw [Finset.card_insert_of_notMem (by simp)]
        calc σ 0 * γ_dec ^ (((range k).filter fun j ↦ succ j = true).card + 1) *
              γ_inc ^ ((range k).filter fun j ↦ succ j = false).card
            = γ_dec * (σ 0 * γ_dec ^ ((range k).filter fun j ↦ succ j = true).card *
              γ_inc ^ ((range k).filter fun j ↦ succ j = false).card) := by rw [pow_succ]; ring
          _ ≤ γ_dec * σ k := mul_le_mul_of_nonneg_left ihk hγ_dec_pos.le
          _ ≤ σ (k + 1) := hupd_succ k hklt hs
  have hN_le := (hprod N le_rfl).trans (hσ_le N le_rfl)
  have hratio : γ_inc ^ nU ≤ (σ_max / σ 0) * (γ_dec⁻¹) ^ nS := by
    have hpos_den : 0 < σ 0 * γ_dec ^ nS := mul_pos hσ0 (pow_pos hγ_dec_pos nS)
    have h1 : γ_inc ^ nU ≤ σ_max / (σ 0 * γ_dec ^ nS) := (le_div_iff₀ hpos_den).mpr (by linarith)
    refine h1.trans_eq ?_
    rw [inv_pow]
    field_simp [hσ0.ne', (pow_pos hγ_dec_pos nS).ne']
  have hlog := Real.log_le_log (pow_pos hγ_inc_pos nU) hratio
  rw [Real.log_pow, Real.log_mul (div_pos hσ_max hσ0).ne'
      (pow_pos (inv_pos.mpr hγ_dec_pos) nS).ne', Real.log_pow] at hlog
  exact (le_div_iff₀ hlog_inc_pos).mpr hlog

/-- Helper: exact model decrease `pred k ≥ (σ / 12) * ‖s‖ ^ 3` from global optimality of the
cubic subproblem. -/
private lemma exact_cubic_model_decrease {f : H → ℝ} {g : H} {B : H →L[ℝ] H} {σ : ℝ} {x s : H}
    (hB_sym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (hσ_pos : 0 < σ)
    (hmin : ∀ y : H, cubicModel f g B σ x s ≤ cubicModel f g B σ x y) :
    (σ / 12 : ℝ) * ‖s‖ ^ 3 ≤ f x - cubicModel f g B σ x s := by
  obtain ⟨hstat, hcurv⟩ := cubicNewton_subproblem_optimality hB_sym hσ_pos hmin
  have hgs : ⟪g, s⟫_ℝ = -⟪B s, s⟫_ℝ - (σ / 2) * ‖s‖ ^ 3 := by
    have h1 := congrArg (fun v ↦ ⟪v, s⟫_ℝ) hstat
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1
    linarith [show ‖s‖ * ‖s‖ ^ 2 = ‖s‖ ^ 3 by ring]
  have hcurv_s : 0 ≤ ⟪B s, s⟫_ℝ + (σ / 2) * ‖s‖ ^ 3 := by
    have h1 := hcurv s
    linarith [show ‖s‖ * ‖s‖ ^ 2 = ‖s‖ ^ 3 by ring]
  dsimp only [cubicModel]
  linarith

/-- **Next-iterate stationarity bounds for inexact-Hessian, inexact-subproblem cubic Newton**
`[cartis2011]`: if `Bhat : H →L[ℝ] H` approximates `B x` with error `‖Bhat - B x‖ ≤ κ_H * ‖s‖` and
`s` satisfies approximate cubic subproblem optimality
`‖g x + Bhat s + ((σ / 2) * ‖s‖) • s‖ ≤ κ_θ * ‖s‖ ^ 2` and
`∀ d, -(κ_c * ‖s‖) * ‖d‖ ^ 2 ≤ ⟪Bhat d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2`, then:
1. `‖g (x + s)‖ ≤ ((L₂ + σ) / 2 + κ_H + κ_θ) * ‖s‖ ^ 2`, and
2. `∀ d, -(L₂ + σ / 2 + κ_H + κ_c) * ‖s‖ * ‖d‖ ^ 2 ≤ ⟪B (x + s) d, d⟫_ℝ`.
This statement differs from `[cartis2011]` by allowing simultaneous inexactness in both the
Hessian approximation (`κ_H`) and the subproblem first- and second-order residuals (`κ_θ`, `κ_c`)
on arbitrary real Hilbert spaces. -/
@[main_result, cite cartis2011 "Lemma 3.1, inexact cubic step stationarity bounds"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := lastIterate)
    (rate := "Inexact cubic step stationarity bounds")]
theorem inexact_cubic_step_stationarity {g : H → H} {B : H → H →L[ℝ] H} {Bhat : H →L[ℝ] H}
    {L₂ σ κ_H κ_θ κ_c : ℝ} {x s : H}
    (hg : ∀ z, HasFDerivAt g (B z) z) (hB_lip : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hσ_pos : 0 < σ)
    (hB_err : ‖Bhat - B x‖ ≤ κ_H * ‖s‖)
    (hstat : ‖g x + Bhat s + ((σ / 2) * ‖s‖) • s‖ ≤ κ_θ * ‖s‖ ^ 2)
    (hcurv : ∀ d : H, -(κ_c * ‖s‖) * ‖d‖ ^ 2 ≤ ⟪Bhat d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2) :
    ‖g (x + s)‖ ≤ ((L₂ + σ) / 2 + κ_H + κ_θ) * ‖s‖ ^ 2 ∧
      ∀ d : H, -(L₂ + σ / 2 + κ_H + κ_c) * ‖s‖ * ‖d‖ ^ 2 ≤ ⟪B (x + s) d, d⟫_ℝ := by
  have hjac := jacobian_lipschitz_taylor_bound hg hB_lip x (x + s)
  rw [add_sub_cancel_left] at hjac
  set res : H := g x + Bhat s + ((σ / 2) * ‖s‖) • s
  have hsplit : g (x + s) =
      (g (x + s) - g x - B x s) - (Bhat - B x) s - ((σ / 2) * ‖s‖) • s + res := by
    rw [_root_.sub_apply]; dsimp only [res]; abel
  have hg_bd : ‖g (x + s)‖ ≤ ((L₂ + σ) / 2 + κ_H + κ_θ) * ‖s‖ ^ 2 := by
    rw [hsplit]
    have hBs : ‖(Bhat - B x) s‖ ≤ κ_H * ‖s‖ ^ 2 := by
      calc ‖(Bhat - B x) s‖ ≤ ‖Bhat - B x‖ * ‖s‖ := (Bhat - B x).le_opNorm s
        _ ≤ (κ_H * ‖s‖) * ‖s‖ := mul_le_mul_of_nonneg_right hB_err (norm_nonneg _)
        _ = κ_H * ‖s‖ ^ 2 := by ring
    have hσs : ‖((σ / 2) * ‖s‖) • s‖ = (σ / 2) * ‖s‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; ring
    calc ‖(g (x + s) - g x - B x s) - (Bhat - B x) s - ((σ / 2) * ‖s‖) • s + res‖
        ≤ ‖(g (x + s) - g x - B x s) - (Bhat - B x) s - ((σ / 2) * ‖s‖) • s‖ + ‖res‖ :=
          norm_add_le _ _
      _ ≤ (‖(g (x + s) - g x - B x s) - (Bhat - B x) s‖ + ‖((σ / 2) * ‖s‖) • s‖) + ‖res‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖g (x + s) - g x - B x s‖ + ‖(Bhat - B x) s‖) + ‖((σ / 2) * ‖s‖) • s‖) + ‖res‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((L₂ / 2) * ‖s‖ ^ 2 + κ_H * ‖s‖ ^ 2) + (σ / 2) * ‖s‖ ^ 2) + κ_θ * ‖s‖ ^ 2 := by
          linarith
      _ = ((L₂ + σ) / 2 + κ_H + κ_θ) * ‖s‖ ^ 2 := by ring
  refine ⟨hg_bd, fun d ↦ ?_⟩
  have hB_diff : ‖B (x + s) - B x‖ ≤ L₂ * ‖s‖ := by
    simpa [add_sub_cancel_left] using hB_lip (x + s) x
  have hB_tot : ‖B (x + s) - Bhat‖ ≤ (L₂ + κ_H) * ‖s‖ := by
    calc ‖B (x + s) - Bhat‖ = ‖(B (x + s) - B x) - (Bhat - B x)‖ := by congr 1; abel
      _ ≤ ‖B (x + s) - B x‖ + ‖Bhat - B x‖ := norm_sub_le _ _
      _ ≤ L₂ * ‖s‖ + κ_H * ‖s‖ := add_le_add hB_diff hB_err
      _ = (L₂ + κ_H) * ‖s‖ := by ring
  have hcd : |⟪(B (x + s) - Bhat) d, d⟫_ℝ| ≤ (L₂ + κ_H) * ‖s‖ * ‖d‖ ^ 2 := by
    calc |⟪(B (x + s) - Bhat) d, d⟫_ℝ|
        ≤ ‖(B (x + s) - Bhat) d‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B (x + s) - Bhat‖ * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right ((B (x + s) - Bhat).le_opNorm d) (norm_nonneg _)
      _ ≤ (((L₂ + κ_H) * ‖s‖) * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_tot (norm_nonneg _))
            (norm_nonneg _)
      _ = (L₂ + κ_H) * ‖s‖ * ‖d‖ ^ 2 := by ring
  have hlo := (abs_le.mp hcd).1
  rw [_root_.sub_apply, inner_sub_left] at hlo
  linarith [hcurv d]

/-- **First-order `O(ε_g^{-3/2})` total iteration complexity for exact ARC** `[cartis2011]`:
on arbitrary real Hilbert spaces `H`, adaptive cubic regularization with unknown Hessian
Lipschitz constant `L₂ > 0`, acceptance threshold `0 < η₁ ≤ 1`, and update parameters
`0 < γ_dec ≤ 1 < γ_inc` satisfies:
1. uniform regularization upper bound `σ k ≤ σ_max := max (σ 0) (γ_inc * L₂)`,
2. successful step count `nS ≤ (f (x 0) - lb) / (η₁ * (σ_min / 12)) * (C_g / ε_g)^{3/2}`
   (`C_g = (L₂ + σ_max) / 2`), i.e. `O(ε_g^{-3/2})`, and
3. unsuccessful step count `nU ≤ (log (σ_max / σ 0) + nS * log (γ_dec⁻¹)) / log γ_inc`.
This statement differs from `[cartis2011]` by stating the exact finite-horizon successful and
unsuccessful bounds on arbitrary real Hilbert spaces without assuming finite dimension. -/
@[main_result, cite cartis2011 "Theorem 2.5, O(ε_g^{-3/2}) exact ARC first-order complexity"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := bestIterate)
    (rate := "O(eps_g^{-3/2}) exact ARC first-order complexity")]
theorem arc_first_order_complexity
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {x s : ℕ → H} {σ : ℕ → ℝ}
    {L₂ σ_min η₁ γ_dec γ_inc lb ε_g : ℝ} {N : ℕ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hL₂ : 0 < L₂) (hB_lip : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hB_sym : ∀ z u v, ⟪B z u, v⟫_ℝ = ⟪u, B z v⟫_ℝ)
    (hσ_min_pos : 0 < σ_min) (hσ_min_le : ∀ k ≤ N, σ_min ≤ σ k)
    (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_le : γ_dec ≤ 1) (hγ_inc : 1 < γ_inc)
    (hε_g : 0 < ε_g)
    (hsub : ∀ k < N, ∀ y : H,
      cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k) ≤
        cubicModel f (g (x k)) (B (x k)) (σ k) (x k) y)
    (haccept : ∀ k < N,
      (η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k) →
          x (k + 1) = x k + s k ∧ γ_dec * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
      (f (x k) - f (x k + s k) <
        η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) →
          x (k + 1) = x k ∧ γ_inc * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ_inc * σ k))
    (hbig : ∀ j, 1 ≤ j → j ≤ N → ε_g < ‖g (x j)‖)
    (hlb : lb ≤ f (x N)) :
    let σ_max := max (σ 0) (γ_inc * L₂)
    let C_g := (L₂ + σ_max) / 2
    let succ : ℕ → Bool := fun k ↦
      decide (η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k))
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (∀ k ≤ N, σ k ≤ σ_max) ∧
      (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * (σ_min / 12)) * (C_g / ε_g) ^ ((3 : ℝ) / 2) ∧
      (nU : ℝ) ≤ (Real.log (σ_max / σ 0) + (nS : ℝ) * Real.log (γ_dec⁻¹)) / Real.log γ_inc := by
  classical
  intro σ_max C_g succ nS nU
  have hσ_pos : ∀ k ≤ N, 0 < σ k := fun k hk ↦ hσ_min_pos.trans_le (hσ_min_le k hk)
  have hσ_max_pos : 0 < σ_max := (hσ_pos 0 (Nat.zero_le N)).trans_le (le_max_left _ _)
  have hforce : ∀ k < N, L₂ ≤ σ k → succ k = true := by
    intro k hk hge
    have hpred_nn : 0 ≤ f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k) :=
      (mul_nonneg (div_nonneg (hσ_pos k hk.le).le (by norm_num))
        (pow_nonneg (norm_nonneg _) 3)).trans
        (exact_cubic_model_decrease (hB_sym (x k)) (hσ_pos k hk.le) (hsub k hk))
    have hmaj := (cubicNewton_model_majorization hf hg hB_lip hge (x k) (s k)).2
    refine decide_eq_true ?_
    nlinarith
  have hσ_ub : ∀ k ≤ N, σ k ≤ σ_max :=
    arc_sigma_upper_bound hL₂.le hγ_inc.le hforce
      (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.2)
      (fun k hk hs ↦ ((haccept k hk).2 (lt_of_not_ge (of_decide_eq_false hs))).2.2)
  have hC_g_pos : 0 < C_g := by dsimp only [C_g]; linarith
  have hdec_step : ∀ k < N,
      (if succ k = true then η₁ * (σ_min / 12) * (ε_g / C_g) ^ ((3 : ℝ) / 2) else 0) ≤
        f (x k) - f (x (k + 1)) := by
    intro k hk
    by_cases hsc : η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k)
    · have htrue : succ k = true := decide_eq_true hsc
      simp only [htrue, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).1 hsc
      rw [hx1]
      have hgb := (cubicNewton_second_order_step_bound hg hB_lip hB_sym (hσ_pos k hk.le)
        (hsub k hk)).1
      rw [← hx1] at hgb
      have hgt := hbig (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
      have hσk_le : (L₂ + σ k) / 2 ≤ C_g := by
        dsimp only [C_g]; linarith [hσ_ub k hk.le]
      have hsq_ge : ε_g / C_g ≤ ‖s k‖ ^ 2 := by
        rw [div_le_iff₀ hC_g_pos]
        have := mul_le_mul_of_nonneg_right hσk_le (sq_nonneg ‖s k‖)
        linarith
      have hcube_ge : (ε_g / C_g) ^ ((3 : ℝ) / 2) ≤ ‖s k‖ ^ 3 := by
        have hr := Real.rpow_le_rpow (div_nonneg hε_g.le hC_g_pos.le) hsq_ge
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hsimpl : (‖s k‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖s k‖ ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        linarith
      have hpred := exact_cubic_model_decrease (hB_sym (x k)) (hσ_pos k hk.le) (hsub k hk)
      have h1 : (σ_min / 12) * (ε_g / C_g) ^ ((3 : ℝ) / 2) ≤ (σ k / 12) * ‖s k‖ ^ 3 :=
        mul_le_mul (div_le_div_of_nonneg_right (hσ_min_le k hk.le) (by norm_num))
          hcube_ge (Real.rpow_nonneg (div_nonneg hε_g.le hC_g_pos.le) _)
          (div_nonneg (hσ_pos k hk.le).le (by norm_num))
      linarith [mul_le_mul_of_nonneg_left (h1.trans hpred) hη₁_pos.le]
    · have hfalse : succ k = false := decide_eq_false hsc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).2 (lt_of_not_ge hsc)
      rw [hx1, sub_self]
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (f (x k) - f (x (k + 1))) = f (x 0) - f (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  set d_min : ℝ := η₁ * (σ_min / 12) * (ε_g / C_g) ^ ((3 : ℝ) / 2)
  have hsum_S : (nS : ℝ) * d_min ≤ f (x 0) - lb := by
    calc (nS : ℝ) * d_min
        = ∑ k ∈ range N, (if succ k = true then d_min else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ hdec_step k (Finset.mem_range.mp hk)
      _ = f (x 0) - f (x N) := hteles N
      _ ≤ f (x 0) - lb := by linarith
  have hpos_r : 0 < (ε_g / C_g) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (div_pos hε_g hC_g_pos) _
  have hS_bd : (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * (σ_min / 12)) * (C_g / ε_g) ^ ((3 : ℝ) / 2) := by
    have hd_pos : 0 < d_min := mul_pos (by positivity) hpos_r
    have h1 := (le_div_iff₀ hd_pos).mpr hsum_S
    refine h1.trans_eq ?_
    have hinv : ((ε_g / C_g) ^ ((3 : ℝ) / 2))⁻¹ = (C_g / ε_g) ^ ((3 : ℝ) / 2) := by
      rw [← Real.inv_rpow (div_nonneg hε_g.le hC_g_pos.le), inv_div]
    rw [← hinv, div_mul_eq_div_div, div_eq_mul_inv]
  have hU_bd := arc_unsuccessful_steps_bound (hσ_pos 0 (Nat.zero_le N)) hσ_max_pos
    hγ_dec_pos hγ_dec_le hγ_inc hσ_ub
    (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.1)
    (fun k hk hs ↦ ((haccept k hk).2 (lt_of_not_ge (of_decide_eq_false hs))).2.1)
  exact ⟨hσ_ub, hS_bd, hU_bd⟩

/-- **Second-order `O(max (ε_g^{-3/2}) (ε_H^{-3}))` total iteration complexity for exact ARC**
`[cartis2011]`: on arbitrary real Hilbert spaces `H`, adaptive cubic regularization without
knowing `L₂ > 0` satisfies:
1. uniform regularization bound `σ k ≤ σ_max := max (σ 0) (γ_inc * L₂)`,
2. successful step count
   `nS ≤ (f (x 0) - lb) / (η₁ * (σ_min / 12)) * max ((C_g / ε_g)^{3/2}) ((C_H / ε_H)³)`
   (`C_g = (L₂ + σ_max) / 2`, `C_H = L₂ + σ_max / 2`), i.e. `O(ε^{-3})` at `ε_g = ε_H = ε`, and
3. unsuccessful step count `nU ≤ (log (σ_max / σ 0) + nS * log (γ_dec⁻¹)) / log γ_inc`.
This statement differs from `[cartis2011]` by stating the exact finite-horizon successful and
unsuccessful second-order bounds on arbitrary real Hilbert spaces without finite dimension. -/
@[main_result, cite cartis2011 "Corollary 2.6, O(max(ε_g^{-3/2}, ε_H^{-3})) exact ARC complexity"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := bestIterate)
    (rate := "O(max(eps_g^{-3/2}, eps_H^{-3})) exact ARC complexity")]
theorem arc_second_order_complexity
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {x s : ℕ → H} {σ : ℕ → ℝ}
    {L₂ σ_min η₁ γ_dec γ_inc lb ε_g ε_H : ℝ} {N : ℕ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hL₂ : 0 < L₂) (hB_lip : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hB_sym : ∀ z u v, ⟪B z u, v⟫_ℝ = ⟪u, B z v⟫_ℝ)
    (hσ_min_pos : 0 < σ_min) (hσ_min_le : ∀ k ≤ N, σ_min ≤ σ k)
    (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_le : γ_dec ≤ 1) (hγ_inc : 1 < γ_inc)
    (hε_g : 0 < ε_g) (hε_H : 0 < ε_H)
    (hsub : ∀ k < N, ∀ y : H,
      cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k) ≤
        cubicModel f (g (x k)) (B (x k)) (σ k) (x k) y)
    (haccept : ∀ k < N,
      (η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k) →
          x (k + 1) = x k + s k ∧ γ_dec * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
      (f (x k) - f (x k + s k) <
        η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) →
          x (k + 1) = x k ∧ γ_inc * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ_inc * σ k))
    (hnot_sosp : ∀ j, 1 ≤ j → j ≤ N →
      ε_g < ‖g (x j)‖ ∨ ∃ v : H, ‖v‖ = 1 ∧ ⟪B (x j) v, v⟫_ℝ < -ε_H)
    (hlb : lb ≤ f (x N)) :
    let σ_max := max (σ 0) (γ_inc * L₂)
    let C_g := (L₂ + σ_max) / 2
    let C_H := L₂ + σ_max / 2
    let succ : ℕ → Bool := fun k ↦
      decide (η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k))
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (∀ k ≤ N, σ k ≤ σ_max) ∧
      (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * (σ_min / 12)) *
        max ((C_g / ε_g) ^ ((3 : ℝ) / 2)) ((C_H / ε_H) ^ 3) ∧
      (nU : ℝ) ≤ (Real.log (σ_max / σ 0) + (nS : ℝ) * Real.log (γ_dec⁻¹)) / Real.log γ_inc := by
  classical
  intro σ_max C_g C_H succ nS nU
  have hσ_pos : ∀ k ≤ N, 0 < σ k := fun k hk ↦ hσ_min_pos.trans_le (hσ_min_le k hk)
  have hσ_max_pos : 0 < σ_max := (hσ_pos 0 (Nat.zero_le N)).trans_le (le_max_left _ _)
  have hforce : ∀ k < N, L₂ ≤ σ k → succ k = true := by
    intro k hk hge
    have hpred_nn : 0 ≤ f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k) :=
      (mul_nonneg (div_nonneg (hσ_pos k hk.le).le (by norm_num))
        (pow_nonneg (norm_nonneg _) 3)).trans
        (exact_cubic_model_decrease (hB_sym (x k)) (hσ_pos k hk.le) (hsub k hk))
    have hmaj := (cubicNewton_model_majorization hf hg hB_lip hge (x k) (s k)).2
    refine decide_eq_true ?_
    nlinarith
  have hσ_ub : ∀ k ≤ N, σ k ≤ σ_max :=
    arc_sigma_upper_bound hL₂.le hγ_inc.le hforce
      (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.2)
      (fun k hk hs ↦ ((haccept k hk).2 (lt_of_not_ge (of_decide_eq_false hs))).2.2)
  have hC_g_pos : 0 < C_g := by dsimp only [C_g]; linarith
  have hC_H_pos : 0 < C_H := by dsimp only [C_H]; linarith
  set r_min : ℝ := min ((ε_g / C_g) ^ ((3 : ℝ) / 2)) ((ε_H / C_H) ^ 3)
  set d_min : ℝ := η₁ * (σ_min / 12) * r_min
  have hdec_step : ∀ k < N, (if succ k = true then d_min else 0) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    by_cases hsc : η₁ * (f (x k) - cubicModel f (g (x k)) (B (x k)) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k)
    · have htrue : succ k = true := decide_eq_true hsc
      simp only [htrue, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).1 hsc
      rw [hx1]
      have hsb := cubicNewton_second_order_step_bound hg hB_lip hB_sym (hσ_pos k hk.le) (hsub k hk)
      rw [← hx1] at hsb
      have hcube_ge : r_min ≤ ‖s k‖ ^ 3 := by
        rcases hnot_sosp (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk) with hgt | ⟨v, hv1, hcv⟩
        · refine (min_le_left _ _).trans ?_
          have hσk_le : (L₂ + σ k) / 2 ≤ C_g := by dsimp only [C_g]; linarith [hσ_ub k hk.le]
          have hsq_ge : ε_g / C_g ≤ ‖s k‖ ^ 2 := by
            rw [div_le_iff₀ hC_g_pos]
            linarith [hsb.1, mul_le_mul_of_nonneg_right hσk_le (sq_nonneg ‖s k‖)]
          have hr := Real.rpow_le_rpow (div_nonneg hε_g.le hC_g_pos.le) hsq_ge
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hsimpl : (‖s k‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖s k‖ ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          linarith
        · refine (min_le_right _ _).trans ?_
          have hcv_b := hsb.2 v
          rw [hv1, one_pow, mul_one] at hcv_b
          have hσk_le : L₂ + σ k / 2 ≤ C_H := by dsimp only [C_H]; linarith [hσ_ub k hk.le]
          have hlin_ge : ε_H / C_H ≤ ‖s k‖ := by
            rw [div_le_iff₀ hC_H_pos]
            linarith [mul_le_mul_of_nonneg_right hσk_le (norm_nonneg (s k))]
          exact pow_le_pow_left₀ (div_nonneg hε_H.le hC_H_pos.le) hlin_ge 3
      have hpred := exact_cubic_model_decrease (hB_sym (x k)) (hσ_pos k hk.le) (hsub k hk)
      have hr_nn : 0 ≤ r_min := le_min (Real.rpow_nonneg (div_nonneg hε_g.le hC_g_pos.le) _)
        (pow_nonneg (div_nonneg hε_H.le hC_H_pos.le) 3)
      have h1 : (σ_min / 12) * r_min ≤ (σ k / 12) * ‖s k‖ ^ 3 :=
        mul_le_mul (div_le_div_of_nonneg_right (hσ_min_le k hk.le) (by norm_num))
          hcube_ge hr_nn (div_nonneg (hσ_pos k hk.le).le (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hpred) hη₁_pos.le
      dsimp only [d_min]
      linarith
    · have hfalse : succ k = false := decide_eq_false hsc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).2 (lt_of_not_ge hsc)
      rw [hx1, sub_self]
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (f (x k) - f (x (k + 1))) = f (x 0) - f (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_S : (nS : ℝ) * d_min ≤ f (x 0) - lb := by
    calc (nS : ℝ) * d_min
        = ∑ k ∈ range N, (if succ k = true then d_min else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ hdec_step k (Finset.mem_range.mp hk)
      _ = f (x 0) - f (x N) := hteles N
      _ ≤ f (x 0) - lb := by linarith
  have hr_pos : 0 < r_min := lt_min (Real.rpow_pos_of_pos (div_pos hε_g hC_g_pos) _)
    (pow_pos (div_pos hε_H hC_H_pos) 3)
  have hS_bd : (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * (σ_min / 12)) *
      max ((C_g / ε_g) ^ ((3 : ℝ) / 2)) ((C_H / ε_H) ^ 3) := by
    have hd_pos : 0 < d_min := mul_pos (by positivity) hr_pos
    have h1 := (le_div_iff₀ hd_pos).mpr hsum_S
    have hinv_eq : r_min⁻¹ = max ((C_g / ε_g) ^ ((3 : ℝ) / 2)) ((C_H / ε_H) ^ 3) := by
      have ha : 0 < (ε_g / C_g) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (div_pos hε_g hC_g_pos) _
      have hb : 0 < (ε_H / C_H) ^ 3 := pow_pos (div_pos hε_H hC_H_pos) 3
      have hia : ((ε_g / C_g) ^ ((3 : ℝ) / 2))⁻¹ = (C_g / ε_g) ^ ((3 : ℝ) / 2) := by
        rw [← Real.inv_rpow (div_nonneg hε_g.le hC_g_pos.le), inv_div]
      have hib : ((ε_H / C_H) ^ 3)⁻¹ = (C_H / ε_H) ^ 3 := by rw [← inv_pow, inv_div]
      dsimp only [r_min]
      rw [← hia, ← hib]
      rcases le_total ((ε_g / C_g) ^ ((3 : ℝ) / 2)) ((ε_H / C_H) ^ 3) with hle | hle
      · rw [min_eq_left hle, max_eq_left ((inv_le_inv₀ hb ha).mpr hle)]
      · rw [min_eq_right hle, max_eq_right ((inv_le_inv₀ ha hb).mpr hle)]
    refine h1.trans_eq ?_
    rw [← hinv_eq, div_mul_eq_div_div, div_eq_mul_inv]
  have hU_bd := arc_unsuccessful_steps_bound (hσ_pos 0 (Nat.zero_le N)) hσ_max_pos
    hγ_dec_pos hγ_dec_le hγ_inc hσ_ub
    (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.1)
    (fun k hk hs ↦ ((haccept k hk).2 (lt_of_not_ge (of_decide_eq_false hs))).2.1)
  exact ⟨hσ_ub, hS_bd, hU_bd⟩

/-- **Second-order `O(max (ε_g^{-3/2}) (ε_H^{-3}))` complexity for inexact adaptive cubic Newton**
`[cartis2011]`: with inexact Hessian `‖Bhat k - B (x k)‖ ≤ κ_H * ‖s k‖`, inexact subproblem
residuals `(κ_θ, κ_c)`, and model decrease fraction `c_m > 0`, adaptive cubic regularization on
arbitrary real Hilbert spaces `H` satisfies:
1. uniform regularization bound `σ k ≤ σ_max := max (σ 0) (γ_inc * (L₂ + 3 * κ_H))`,
2. successful step count
   `nS ≤ (f (x 0) - lb) / (η₁ * c_m * σ_min) * max ((C_g / ε_g)^{3/2}) ((C_H / ε_H)³)`
   (`C_g = (L₂ + σ_max) / 2 + κ_H + κ_θ`, `C_H = L₂ + σ_max / 2 + κ_H + κ_c`), and
3. unsuccessful step count `nU ≤ (log (σ_max / σ 0) + nS * log (γ_dec⁻¹)) / log γ_inc`.
This statement differs from `[cartis2011]` by unifying inexact Hessian approximations and inexact
cubic subproblem solves in one finite-horizon bound on arbitrary real Hilbert spaces. -/
@[main_result, cite cartis2011 "Section 3, inexact adaptive cubic regularization complexity"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := bestIterate)
    (rate := "O(max(eps_g^{-3/2}, eps_H^{-3})) inexact ARC complexity")]
theorem inexact_cubic_second_order_complexity
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {Bhat : ℕ → H →L[ℝ] H}
    {x s : ℕ → H} {σ : ℕ → ℝ}
    {L₂ κ_H κ_θ κ_c c_m σ_min η₁ γ_dec γ_inc lb ε_g ε_H : ℝ} {N : ℕ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hL₂ : 0 < L₂) (hB_lip : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hκ_H : 0 ≤ κ_H) (hκ_θ : 0 ≤ κ_θ) (hκ_c : 0 ≤ κ_c) (hc_m : 0 < c_m)
    (hσ_min_pos : 0 < σ_min) (hσ_min_le : ∀ k ≤ N, σ_min ≤ σ k)
    (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_le : γ_dec ≤ 1) (hγ_inc : 1 < γ_inc)
    (hε_g : 0 < ε_g) (hε_H : 0 < ε_H)
    (hB_err : ∀ k < N, ‖Bhat k - B (x k)‖ ≤ κ_H * ‖s k‖)
    (hstat : ∀ k < N, ‖g (x k) + Bhat k (s k) + ((σ k / 2) * ‖s k‖) • s k‖ ≤ κ_θ * ‖s k‖ ^ 2)
    (hcurv : ∀ k < N, ∀ d : H,
      -(κ_c * ‖s k‖) * ‖d‖ ^ 2 ≤ ⟪Bhat k d, d⟫_ℝ + (σ k / 2) * ‖s k‖ * ‖d‖ ^ 2)
    (hpred : ∀ k < N,
      c_m * σ k * ‖s k‖ ^ 3 ≤
        f (x k) - cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k))
    (haccept : ∀ k < N,
      (η₁ * (f (x k) - cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k) →
          x (k + 1) = x k + s k ∧ γ_dec * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
      (f (x k) - f (x k + s k) <
        η₁ * (f (x k) - cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k)) →
          x (k + 1) = x k ∧ γ_inc * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ_inc * σ k))
    (hnot_sosp : ∀ j, 1 ≤ j → j ≤ N →
      ε_g < ‖g (x j)‖ ∨ ∃ v : H, ‖v‖ = 1 ∧ ⟪B (x j) v, v⟫_ℝ < -ε_H)
    (hlb : lb ≤ f (x N)) :
    let σ_crit := L₂ + 3 * κ_H
    let σ_max := max (σ 0) (γ_inc * σ_crit)
    let C_g := (L₂ + σ_max) / 2 + κ_H + κ_θ
    let C_H := L₂ + σ_max / 2 + κ_H + κ_c
    let succ : ℕ → Bool := fun k ↦
      decide (η₁ * (f (x k) - cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k))
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (∀ k ≤ N, σ k ≤ σ_max) ∧
      (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * c_m * σ_min) *
        max ((C_g / ε_g) ^ ((3 : ℝ) / 2)) ((C_H / ε_H) ^ 3) ∧
      (nU : ℝ) ≤ (Real.log (σ_max / σ 0) + (nS : ℝ) * Real.log (γ_dec⁻¹)) / Real.log γ_inc := by
  classical
  intro σ_crit σ_max C_g C_H succ nS nU
  have hσ_pos : ∀ k ≤ N, 0 < σ k := fun k hk ↦ hσ_min_pos.trans_le (hσ_min_le k hk)
  have hσ_max_pos : 0 < σ_max := (hσ_pos 0 (Nat.zero_le N)).trans_le (le_max_left _ _)
  have hforce : ∀ k < N, σ_crit ≤ σ k → succ k = true := by
    intro k hk hge
    have hpred_nn : 0 ≤ f (x k) - cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k) :=
      (mul_nonneg (mul_nonneg hc_m.le (hσ_pos k hk.le).le)
        (pow_nonneg (norm_nonneg _) 3)).trans (hpred k hk)
    have hrem := (abs_le.mp (cubicNewton_model_majorization hf hg hB_lip le_rfl (x k) (s k)).1).2
    have hB_quad : |(1 / 2 : ℝ) * ⟪(B (x k) - Bhat k) (s k), s k⟫_ℝ| ≤ (κ_H / 2) * ‖s k‖ ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪(B (x k) - Bhat k) (s k), s k⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖(B (x k) - Bhat k) (s k)‖ * ‖s k‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((‖B (x k) - Bhat k‖ * ‖s k‖) * ‖s k‖) := by
            gcongr; exact (B (x k) - Bhat k).le_opNorm (s k)
        _ ≤ (1 / 2 : ℝ) * (((κ_H * ‖s k‖) * ‖s k‖) * ‖s k‖) := by
            have := hB_err k hk; rw [norm_sub_rev] at this; gcongr
        _ = (κ_H / 2) * ‖s k‖ ^ 3 := by ring
    have hB_up := (abs_le.mp hB_quad).2
    rw [_root_.sub_apply, inner_sub_left] at hB_up
    have hmaj : f (x k + s k) ≤ cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k) := by
      dsimp only [cubicModel]
      have hterm : (L₂ / 6 + κ_H / 2) * ‖s k‖ ^ 3 ≤ (σ k / 6) * ‖s k‖ ^ 3 :=
        mul_le_mul_of_nonneg_right (by dsimp only [σ_crit] at hge; linarith)
          (pow_nonneg (norm_nonneg _) 3)
      linarith
    refine decide_eq_true ?_
    nlinarith
  have hσ_ub : ∀ k ≤ N, σ k ≤ σ_max :=
    arc_sigma_upper_bound (by dsimp only [σ_crit]; linarith) hγ_inc.le hforce
      (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.2)
      (fun k hk hs ↦ ((haccept k hk).2 (lt_of_not_ge (of_decide_eq_false hs))).2.2)
  have hC_g_pos : 0 < C_g := by dsimp only [C_g]; linarith
  have hC_H_pos : 0 < C_H := by dsimp only [C_H]; linarith
  set r_min : ℝ := min ((ε_g / C_g) ^ ((3 : ℝ) / 2)) ((ε_H / C_H) ^ 3)
  set d_min : ℝ := η₁ * c_m * σ_min * r_min
  have hdec_step : ∀ k < N, (if succ k = true then d_min else 0) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    by_cases hsc : η₁ * (f (x k) - cubicModel f (g (x k)) (Bhat k) (σ k) (x k) (s k)) ≤
        f (x k) - f (x k + s k)
    · have htrue : succ k = true := decide_eq_true hsc
      simp only [htrue, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).1 hsc
      rw [hx1]
      have hsb := inexact_cubic_step_stationarity hg hB_lip (hσ_pos k hk.le)
        (hB_err k hk) (hstat k hk) (hcurv k hk)
      rw [← hx1] at hsb
      have hcube_ge : r_min ≤ ‖s k‖ ^ 3 := by
        rcases hnot_sosp (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk) with hgt | ⟨v, hv1, hcv⟩
        · refine (min_le_left _ _).trans ?_
          have hσk_le : (L₂ + σ k) / 2 + κ_H + κ_θ ≤ C_g := by
            dsimp only [C_g]; linarith [hσ_ub k hk.le]
          have hsq_ge : ε_g / C_g ≤ ‖s k‖ ^ 2 := by
            rw [div_le_iff₀ hC_g_pos]
            linarith [hsb.1, mul_le_mul_of_nonneg_right hσk_le (sq_nonneg ‖s k‖)]
          have hr := Real.rpow_le_rpow (div_nonneg hε_g.le hC_g_pos.le) hsq_ge
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hsimpl : (‖s k‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖s k‖ ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          linarith
        · refine (min_le_right _ _).trans ?_
          have hcv_b := hsb.2 v
          rw [hv1, one_pow, mul_one] at hcv_b
          have hσk_le : L₂ + σ k / 2 + κ_H + κ_c ≤ C_H := by
            dsimp only [C_H]; linarith [hσ_ub k hk.le]
          have hlin_ge : ε_H / C_H ≤ ‖s k‖ := by
            rw [div_le_iff₀ hC_H_pos]
            linarith [mul_le_mul_of_nonneg_right hσk_le (norm_nonneg (s k))]
          exact pow_le_pow_left₀ (div_nonneg hε_H.le hC_H_pos.le) hlin_ge 3
      have hr_nn : 0 ≤ r_min := le_min (Real.rpow_nonneg (div_nonneg hε_g.le hC_g_pos.le) _)
        (pow_nonneg (div_nonneg hε_H.le hC_H_pos.le) 3)
      have h1 : c_m * σ_min * r_min ≤ c_m * σ k * ‖s k‖ ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hσ_min_le k hk.le) hc_m.le)
          hcube_ge hr_nn (mul_nonneg hc_m.le (hσ_pos k hk.le).le)
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (hpred k hk)) hη₁_pos.le
      dsimp only [d_min]
      linarith
    · have hfalse : succ k = false := decide_eq_false hsc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).2 (lt_of_not_ge hsc)
      rw [hx1, sub_self]
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (f (x k) - f (x (k + 1))) = f (x 0) - f (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_S : (nS : ℝ) * d_min ≤ f (x 0) - lb := by
    calc (nS : ℝ) * d_min
        = ∑ k ∈ range N, (if succ k = true then d_min else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ hdec_step k (Finset.mem_range.mp hk)
      _ = f (x 0) - f (x N) := hteles N
      _ ≤ f (x 0) - lb := by linarith
  have hr_pos : 0 < r_min := lt_min (Real.rpow_pos_of_pos (div_pos hε_g hC_g_pos) _)
    (pow_pos (div_pos hε_H hC_H_pos) 3)
  have hS_bd : (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * c_m * σ_min) *
      max ((C_g / ε_g) ^ ((3 : ℝ) / 2)) ((C_H / ε_H) ^ 3) := by
    have hd_pos : 0 < d_min := mul_pos (by positivity) hr_pos
    have h1 := (le_div_iff₀ hd_pos).mpr hsum_S
    have hinv_eq : r_min⁻¹ = max ((C_g / ε_g) ^ ((3 : ℝ) / 2)) ((C_H / ε_H) ^ 3) := by
      have ha : 0 < (ε_g / C_g) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (div_pos hε_g hC_g_pos) _
      have hb : 0 < (ε_H / C_H) ^ 3 := pow_pos (div_pos hε_H hC_H_pos) 3
      have hia : ((ε_g / C_g) ^ ((3 : ℝ) / 2))⁻¹ = (C_g / ε_g) ^ ((3 : ℝ) / 2) := by
        rw [← Real.inv_rpow (div_nonneg hε_g.le hC_g_pos.le), inv_div]
      have hib : ((ε_H / C_H) ^ 3)⁻¹ = (C_H / ε_H) ^ 3 := by rw [← inv_pow, inv_div]
      dsimp only [r_min]
      rw [← hia, ← hib]
      rcases le_total ((ε_g / C_g) ^ ((3 : ℝ) / 2)) ((ε_H / C_H) ^ 3) with hle | hle
      · rw [min_eq_left hle, max_eq_left ((inv_le_inv₀ hb ha).mpr hle)]
      · rw [min_eq_right hle, max_eq_right ((inv_le_inv₀ ha hb).mpr hle)]
    refine h1.trans_eq ?_
    rw [← hinv_eq, div_mul_eq_div_div, div_eq_mul_inv]
  have hU_bd := arc_unsuccessful_steps_bound (hσ_pos 0 (Nat.zero_le N)) hσ_max_pos
    hγ_dec_pos hγ_dec_le hγ_inc hσ_ub
    (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.1)
    (fun k hk hs ↦ ((haccept k hk).2 (lt_of_not_ge (of_decide_eq_false hs))).2.1)
  exact ⟨hσ_ub, hS_bd, hU_bd⟩

end AdaptiveCubicNewton

end OptimizationDynamics.Nonconvex
