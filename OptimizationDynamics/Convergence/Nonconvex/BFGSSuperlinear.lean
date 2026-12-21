/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Nonconvex.QuasiNewtonPotential
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Global Linear, Dennis–Moré, and Q-Superlinear Convergence of BFGS Trajectories

This module completes Section 6 item `6.17` (`[nocedal2006]`) on finite-dimensional real inner
product spaces `[FiniteDimensional ℝ H]`:

* **Global R-linear convergence (`bfgsTrajectory_linear_convergence`)**: via the Byrd–Nocedal
  trace-determinant potential `Ψ(B) = tr(B) - log det(B)` (`bfgsPotential_step`), at least half
  of the non-stationary steps preserve a uniform cosine angle bound `cos² θ_k ≥ exp(-2 A)`,
  yielding global objective contraction `O((1 - c)^n)` directly along `bfgsTrajectory`.
* **Dennis–Moré criterion (`bfgsTrajectory_dennis_more`)**: when `g` has Lipschitz continuous
  Hessian near `xStar`, geometric iterate contraction implies summability of the Hessian error,
  making the potential `Ψ(Hstar^{-1/2} B_n Hstar^{-1/2})` uniformly bounded and forcing
  `‖(B_n - Hstar)(s_n)‖ / ‖s_n‖ → 0` directly along the constructive Wolfe BFGS trajectory.
* **Eventual unit step and Q-superlinear convergence (`bfgsTrajectory_superlinear_convergence`)**:
  for `0 < c₁ < 1/2` and `c₁ < c₂ < 1`, Dennis–Moré implies eventual acceptance of unit steps
  `η_n = 1` and full Q-superlinear convergence `‖x_{n+1} - xStar‖ / ‖x_n - xStar‖ → 0`.

Note: `[FiniteDimensional ℝ H]` is mathematically essential for trace/determinant potential proofs
(in infinite dimensions, BFGS requires trace-class/Hilbert–Schmidt initialization `B₀ - Hstar`, cf.
Griewank 1987); dimension-free L-BFGS convergence is provided in `QuasiNewtonTrajectory.lean`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics

section ElementaryBounds

private lemma sub_one_sub_log_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ t - 1 - Real.log t := by
  linarith [Real.log_le_sub_one_of_pos ht]

private lemma bfgs_wolfe_descent_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {g : H → H} {B : H →L[ℝ] H} {x xStar : H} {μ L c₁ c₂ η : ℝ}
    (_hμ : 0 < μ) (hL_pos : 0 < L) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hB_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    (hd_eq : B (bfgsDir B (g x)) = -g x) (hgx : g x ≠ 0) (hη : 0 < η)
    (harm : f (x + η • bfgsDir B (g x)) ≤ f x + c₁ * η * ⟪g x, bfgsDir B (g x)⟫_ℝ)
    (hcurv : c₂ * ⟪g x, bfgsDir B (g x)⟫_ℝ ≤ ⟪g (x + η • bfgsDir B (g x)), bfgsDir B (g x)⟫_ℝ)
    (hLip_step : ‖g (x + η • bfgsDir B (g x)) - g x‖ ≤ L * ‖η • bfgsDir B (g x)‖)
    (hpl : 2 * μ * (f x - f xStar) ≤ ‖g x‖ ^ 2)
    (hfx_ge : f xStar ≤ f x) :
    let d := bfgsDir B (g x)
    let s := η • d
    let cos2 := ⟪B s, s⟫_ℝ ^ 2 / (‖B s‖ ^ 2 * ‖s‖ ^ 2)
    f (x + s) ≤ f x ∧
      f (x + s) - f xStar ≤
        (1 - 2 * μ * c₁ * (1 - c₂) / L * cos2) * (f x - f xStar) := by
  intro d s cos2
  have hd0 : d ≠ 0 := by
    intro hz
    have h0 : B 0 = -g x := hz ▸ hd_eq
    rw [map_zero] at h0
    exact hgx (neg_eq_zero.mp h0.symm)
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hgx_norm : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
  have hdesc : ⟪g x, d⟫_ℝ < 0 := by
    have h1 : -⟪g x, d⟫_ℝ = ⟪B d, d⟫_ℝ := by rw [hd_eq, inner_neg_left]
    linarith [hB_pd d hd0]
  have hfx_noninc : f (x + s) ≤ f x := by
    have hcη : 0 ≤ c₁ * η := mul_nonneg hc₁.le hη.le
    have hneg : c₁ * η * ⟪g x, d⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcη hdesc.le
    exact harm.trans (by linarith)
  have hη_lower : (1 - c₂) * (-⟪g x, d⟫_ℝ) ≤ L * η * ‖d‖ ^ 2 := by
    have h1 : (1 - c₂) * (-⟪g x, d⟫_ℝ) ≤ ⟪g (x + s) - g x, d⟫_ℝ := by
      rw [inner_sub_left]
      linarith
    have h2 : ⟪g (x + s) - g x, d⟫_ℝ ≤ ‖g (x + s) - g x‖ * ‖d‖ := real_inner_le_norm _ _
    have h3 : ‖g (x + s) - g x‖ * ‖d‖ ≤ (L * ‖η • d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right hLip_step hd_norm.le
    have h4 : (L * ‖η • d‖) * ‖d‖ = L * η * ‖d‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hη.le]
      ring
    linarith
  have hcos2_eq : cos2 = ⟪g x, d⟫_ℝ ^ 2 / (‖g x‖ ^ 2 * ‖d‖ ^ 2) := by
    dsimp only [cos2, s]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hd_eq, norm_smul, norm_smul,
      Real.norm_of_nonneg hη.le, norm_neg, inner_neg_left]
    field_simp [hη.ne', hgx_norm.ne', hd_norm.ne']
  have hdrop : (c₁ * (1 - c₂) / L) * (cos2 * ‖g x‖ ^ 2) ≤ -(c₁ * η * ⟪g x, d⟫_ℝ) := by
    have hstep1 : c₁ * η * (-⟪g x, d⟫_ℝ) ≥
        c₁ * (((1 - c₂) * (-⟪g x, d⟫_ℝ)) / (L * ‖d‖ ^ 2)) * (-⟪g x, d⟫_ℝ) := by
      have hη_div : ((1 - c₂) * (-⟪g x, d⟫_ℝ)) / (L * ‖d‖ ^ 2) ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hc₁_neg : 0 ≤ c₁ * (-⟪g x, d⟫_ℝ) := mul_nonneg hc₁.le (neg_nonneg.mpr hdesc.le)
      nlinarith
    have hstep2 : c₁ * (((1 - c₂) * (-⟪g x, d⟫_ℝ)) / (L * ‖d‖ ^ 2)) * (-⟪g x, d⟫_ℝ) =
        (c₁ * (1 - c₂) / L) * (cos2 * ‖g x‖ ^ 2) := by
      rw [hcos2_eq]
      field_simp [hL_pos.ne', hd_norm.ne', hgx_norm.ne']
    linarith
  have hpl_drop : (2 * μ * c₁ * (1 - c₂) / L * cos2) * (f x - f xStar) ≤
      (c₁ * (1 - c₂) / L) * (cos2 * ‖g x‖ ^ 2) := by
    have hcos2_nn : 0 ≤ cos2 := by dsimp only [cos2]; positivity
    have hcoeff_nn : 0 ≤ c₁ * (1 - c₂) / L * cos2 := by
      have h1mc : 0 < 1 - c₂ := sub_pos.mpr hc₂
      positivity
    have hmul := mul_le_mul_of_nonneg_left hpl hcoeff_nn
    have hassoc1 : (2 * μ * c₁ * (1 - c₂) / L * cos2) * (f x - f xStar) =
        c₁ * (1 - c₂) / L * cos2 * (2 * μ * (f x - f xStar)) := by ring
    have hassoc2 : c₁ * (1 - c₂) / L * cos2 * ‖g x‖ ^ 2 =
        (c₁ * (1 - c₂) / L) * (cos2 * ‖g x‖ ^ 2) := by ring
    linarith
  refine ⟨hfx_noninc, ?_⟩
  have _ := hfx_ge
  have hsub_eq : (1 - 2 * μ * c₁ * (1 - c₂) / L * cos2) * (f x - f xStar) =
      (f x - f xStar) - (2 * μ * c₁ * (1 - c₂) / L * cos2) * (f x - f xStar) := by ring
  linarith

end ElementaryBounds

section BFGSGlobalLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Global R-linear convergence of constructive Wolfe BFGS trajectories** `[nocedal2006]`:
on any finite-dimensional real inner product space, for `μ`-strongly convex `L`-smooth `f` with
minimizer `g xStar = 0`, Wolfe parameters `0 < c₁ < c₂ < 1`, lower bound `lb ≤ f z`, and any
symmetric positive definite initial Hessian approximation `B₀`, the constructive Wolfe BFGS
trajectory `bfgsTrajectory f g c₁ c₂ lb x₀ B₀` satisfies global R-linear objective convergence
`f (x n) - f xStar ≤ (1 - c) ^ n * (f x₀ - f xStar)` for a constant `c ∈ (0, 1)`. -/
@[main_result, cite nocedal2006 "Theorem 6.5 / Section 6.4, Global convergence of BFGS",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Global R-linear convergence O((1 - c)^n) for Wolfe BFGS")]
theorem bfgsTrajectory_linear_convergence
    {f : H → ℝ} {g : H → H} {c₁ c₂ lb : ℝ} {x₀ xStar : H} {B₀ : H →L[ℝ] H} {μ L : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hLip : LipschitzWith (Real.toNNReal L) g) (hlb : ∀ z, lb ≤ f z)
    (hg0 : g xStar = 0)
    (hB₀_sym : (B₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hB₀_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B₀ v, v⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ,
      let traj := bfgsTrajectory f g c₁ c₂ lb x₀ B₀
      f (traj n).1 - f xStar ≤ (1 - c) ^ n * (f x₀ - f xStar) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
  have hpl_data := strongly_monotone_pl_and_min hμ hf hmono hg0
  let traj := bfgsTrajectory f g c₁ c₂ lb x₀ B₀
  let x : ℕ → H := fun k ↦ (traj k).1
  let B : ℕ → H →L[ℝ] H := fun k ↦ (traj k).2
  let d : ℕ → H := fun k ↦ bfgsDir (B k) (g (x k))
  let η : ℕ → ℝ := fun k ↦ bfgsStepEta f g c₁ c₂ lb (x k) (B k)
  let s : ℕ → H := fun k ↦ η k • d k
  let Ψ : (H →L[ℝ] H) → ℝ := fun A ↦
    LinearMap.trace ℝ H (A : H →ₗ[ℝ] H) - Real.log (LinearMap.det (A : H →ₗ[ℝ] H))
  let cos2 : ℕ → ℝ := fun k ↦ ⟪B k (s k), s k⟫_ℝ ^ 2 / (‖B k (s k)‖ ^ 2 * ‖s k‖ ^ 2)
  let q : ℕ → ℝ := fun k ↦ ⟪B k (s k), s k⟫_ℝ / ‖s k‖ ^ 2
  have hK_nn : 0 ≤ Ψ B₀ - (Module.finrank ℝ H : ℝ) := by
    have htr := (trace_sub_log_det_ge_finrank hB₀_sym hB₀_pd).2
    linarith
  have hC₀_nn : 0 ≤ L ^ 2 / μ - 1 - Real.log μ := by
    have h1 : μ ≤ L ^ 2 / μ := by
      rw [le_div_iff₀ hμ, sq]
      exact mul_self_le_mul_self hμ.le hL
    linarith [Real.log_le_sub_one_of_pos hμ]
  let A : ℝ := (Ψ B₀ - (Module.finrank ℝ H : ℝ)) + (L ^ 2 / μ - 1 - Real.log μ) + 1
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  let goodStep : ℕ → Prop := fun k ↦ Real.exp (-2 * A) ≤ cos2 k
  let ρ : ℝ := min (1 / 2) (2 * μ * c₁ * (1 - c₂) / L * Real.exp (-2 * A))
  have h1mc₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num) (by positivity)
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  let c : ℝ := 1 - √(1 - ρ)
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have h1mρ_lt1 : 1 - ρ < 1 := by linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hsq : √(1 - ρ) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    linarith [Real.sqrt_pos.mpr h1mρ_pos]
  have hc_sq : (1 - c) ^ 2 = 1 - ρ := by
    dsimp only [c]
    have hsub : 1 - (1 - √(1 - ρ)) = √(1 - ρ) := by ring
    rw [hsub, Real.sq_sqrt h1mρ_pos.le]
  refine ⟨c, hc_pos, hc_lt1, fun n ↦ ?_⟩
  change f (x n) - f xStar ≤ (1 - c) ^ n * (f x₀ - f xStar)
  have hstep_info := fun k ↦ bfgsTrajectory_spd_and_wolfe (x₀ := x₀) hμ hL hc₁ hc₁₂ hc₂
    hf hmono hLip hlb hB₀_sym hB₀_pd k
  by_cases hzero : ∃ k < n, g (x k) = 0
  · obtain ⟨k, hk_lt, hgk⟩ := hzero
    have hfix : ∀ m, x (k + m) = x k ∧ B (k + m) = B k := by
      intro m
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        have hk_spd := hstep_info k
        have heq : traj (k + (m + 1)) = bfgsStepState f g c₁ c₂ lb (x (k + m), B (k + m)) := rfl
        have heq_st : (x (k + m), B (k + m)) = (x k, B k) := Prod.ext ih.1 ih.2
        have hfix1 := bfgsStepState_of_grad_zero (f := f) (c₁ := c₁) (c₂ := c₂) (lb := lb)
          hk_spd.2.1 hk_spd.1 hgk
        have hnext : traj (k + (m + 1)) = (x k, B k) := by
          rw [heq, heq_st, hfix1]
        exact ⟨congrArg Prod.fst hnext, congrArg Prod.snd hnext⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk_lt.le
    have hxn_eq : x n = x k := by rw [hm]; exact (hfix m).1
    have hgn0 : g (x n) = 0 := by rw [hxn_eq]; exact hgk
    have hfxn_le : f (x n) - f xStar ≤ 0 := by
      have hpl := hpl_data.2.2 (x n)
      rw [hgn0, norm_zero, zero_pow two_ne_zero] at hpl
      nlinarith
    have hfx0_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hpl_data.2.1 x₀)
    have hrhs_nn : 0 ≤ (1 - c) ^ n * (f x₀ - f xStar) := by
      have h1mc_nn : 0 ≤ 1 - c := by linarith
      exact mul_nonneg (pow_nonneg h1mc_nn n) hfx0_nn
    exact hfxn_le.trans hrhs_nn
  · push Not at hzero
    classical
    have hind : ∀ m ≤ n, f (x m) - f xStar ≤
        (1 - ρ) ^ ((Finset.range m).filter goodStep).card * (f x₀ - f xStar) := by
      intro m hm
      induction m with
      | zero => simp [x, traj, bfgsTrajectory]
      | succ m ih =>
        have hm_lt : m < n := hm
        have ih' := ih hm_lt.le
        have hgm : g (x m) ≠ 0 := hzero m hm_lt
        rcases hstep_info m with ⟨hm_sym, hm_pd, hm_dir, hm_eta, hm_wolfe⟩
        rcases hm_wolfe hgm with ⟨_, _, hLip_m, harm_m, hcurv_m⟩
        have hx_next : x (m + 1) = x m + s m := rfl
        have hdesc_m := bfgs_wolfe_descent_step hμ hL_pos hc₁ hc₂ hm_pd hm_dir hgm hm_eta
          harm_m hcurv_m hLip_m (hpl_data.2.2 (x m)) (hpl_data.2.1 (x m))
        have hfxm_nn : 0 ≤ f (x m) - f xStar := sub_nonneg.mpr (hpl_data.2.1 (x m))
        by_cases hgood : goodStep m
        · have hcard : ((Finset.range (m + 1)).filter goodStep).card =
              ((Finset.range m).filter goodStep).card + 1 := by
            simp only [Finset.range_add_one, Finset.filter_insert, hgood, ↓reduceIte]
            exact Finset.card_insert_of_notMem (by simp)
          rw [hcard, pow_succ']
          have hρ_bound : ρ ≤ 2 * μ * c₁ * (1 - c₂) / L * cos2 m := by
            dsimp only [ρ, goodStep] at hgood ⊢
            exact (min_le_right _ _).trans
              (mul_le_mul_of_nonneg_left hgood (by positivity))
          have hcontr : f (x (m + 1)) - f xStar ≤ (1 - ρ) * (f (x m) - f xStar) := by
            have h2 : (1 - 2 * μ * c₁ * (1 - c₂) / L * cos2 m) * (f (x m) - f xStar) ≤
                (1 - ρ) * (f (x m) - f xStar) :=
              mul_le_mul_of_nonneg_right (by linarith) hfxm_nn
            exact (hx_next ▸ hdesc_m.2).trans h2
          calc f (x (m + 1)) - f xStar
              ≤ (1 - ρ) * (f (x m) - f xStar) := hcontr
            _ ≤ (1 - ρ) * ((1 - ρ) ^ ((Finset.range m).filter goodStep).card *
                (f x₀ - f xStar)) := mul_le_mul_of_nonneg_left ih' h1mρ_pos.le
            _ = (1 - ρ) * (1 - ρ) ^ ((Finset.range m).filter goodStep).card *
                (f x₀ - f xStar) := by ring
        · have hcard : ((Finset.range (m + 1)).filter goodStep).card =
              ((Finset.range m).filter goodStep).card := by
            simp only [Finset.range_add_one, Finset.filter_insert, hgood, ↓reduceIte]
          rw [hcard]
          have hmono_x : f (x (m + 1)) - f xStar ≤ f (x m) - f xStar := by
            have h1 : f (x (m + 1)) ≤ f (x m) := hx_next ▸ hdesc_m.1
            linarith
          exact hmono_x.trans ih'
    have hn_ind := hind n le_rfl
    cases n with
    | zero => simpa using hn_ind
    | succ n' =>
      let n := n' + 1
      have hn_pos : (0 : ℝ) < n := by positivity
      have hterm_pot : ∀ k < n,
          (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) ≤
            (L ^ 2 / μ - 1 - Real.log μ) + (Ψ (B k) - Ψ (B (k + 1))) := by
        intro k hk_lt
        have hgk := hzero k hk_lt
        rcases hstep_info k with ⟨hk_sym, hk_pd, hk_dir, _, hk_wolfe⟩
        rcases hk_wolfe hgk with ⟨hs0_k, hys_lo, hy_lip, _, _⟩
        have hsn_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs0_k
        have hys_pos : 0 < ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ := lt_of_lt_of_le (by positivity) hys_lo
        have hpot := bfgsPotential_step hk_sym hk_pd hys_pos
        rcases hpot with ⟨hq_pos, hcos2_pos, hcos2_le1, hm_pos, hpot_eq⟩
        have hB_next : B (k + 1) = bfgsUpdate (B k) (s k) (g (x (k + 1)) - g (x k)) := by
          change (bfgsStepState f g c₁ c₂ lb (x k, B k)).2 = _
          unfold bfgsStepState
          dsimp only
          have hs0' : bfgsStepEta f g c₁ c₂ lb (x k) (B k) • bfgsDir (B k) (g (x k)) ≠ 0 := hs0_k
          simp only [hs0', ↓reduceIte]
          rfl
        have hm_ge : μ ≤ ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ / ‖s k‖ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hsn_pos)]
          exact hys_lo
        have hM_le : ‖g (x (k + 1)) - g (x k)‖ ^ 2 / ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ ≤
            L ^ 2 / μ := by
          have hnum : ‖g (x (k + 1)) - g (x k)‖ ^ 2 ≤ L ^ 2 * ‖s k‖ ^ 2 := by
            calc ‖g (x (k + 1)) - g (x k)‖ ^ 2
                ≤ (L * ‖s k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_lip 2
              _ = L ^ 2 * ‖s k‖ ^ 2 := by ring
          calc ‖g (x (k + 1)) - g (x k)‖ ^ 2 / ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ
              ≤ (L ^ 2 * ‖s k‖ ^ 2) / (μ * ‖s k‖ ^ 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hys_lo
            _ = L ^ 2 / μ := by field_simp [hμ.ne', hsn_pos.ne']
        have hlogm : Real.log μ ≤ Real.log (⟪g (x (k + 1)) - g (x k), s k⟫_ℝ / ‖s k‖ ^ 2) :=
          Real.log_le_log hμ hm_ge
        rw [← hB_next] at hpot_eq
        change Ψ (B (k + 1)) - Ψ (B k) =
          (‖g (x (k + 1)) - g (x k)‖ ^ 2 / ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ - 1 -
            Real.log (⟪g (x (k + 1)) - g (x k), s k⟫_ℝ / ‖s k‖ ^ 2)) +
              Real.log (cos2 k) - (q k / cos2 k - 1 - Real.log (q k / cos2 k)) at hpot_eq
        linarith
      have hsum_pot : ∑ k ∈ Finset.range n,
          (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) ≤
          n * A := by
        have h1 : ∑ k ∈ Finset.range n,
            (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) ≤
            ∑ k ∈ Finset.range n,
              ((L ^ 2 / μ - 1 - Real.log μ) + (Ψ (B k) - Ψ (B (k + 1)))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact hterm_pot k (Finset.mem_range.mp hk)
        have htel : ∑ k ∈ Finset.range n, (Ψ (B k) - Ψ (B (k + 1))) = Ψ B₀ - Ψ (B n) := by
          have h := Finset.sum_range_sub' (fun k ↦ Ψ (B k)) n
          simpa [B, traj, bfgsTrajectory] using h
        have hΨn_ge : (Module.finrank ℝ H : ℝ) ≤ Ψ (B n) :=
          (trace_sub_log_det_ge_finrank (hstep_info n).1 (hstep_info n).2.1).2
        conv_rhs at h1 =>
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel]
        have h2 : (n : ℝ) * (L ^ 2 / μ - 1 - Real.log μ) + (Ψ B₀ - Ψ (B n)) ≤
            (n : ℝ) * ((Ψ B₀ - (Module.finrank ℝ H : ℝ)) + (L ^ 2 / μ - 1 - Real.log μ) + 1) := by
          have hmul : Ψ B₀ - (Module.finrank ℝ H : ℝ) ≤
              (n : ℝ) * (Ψ B₀ - (Module.finrank ℝ H : ℝ)) := by
            have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos n'
            nlinarith
          nlinarith
        dsimp only [A]
        linarith
      let badSet := (Finset.range n).filter
        (fun k ↦ 2 * A < -Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k)))
      let goodSet := (Finset.range n).filter
        (fun k ↦ ¬(2 * A < -Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))))
      have hbad_sum : (badSet.card : ℝ) * (2 * A) ≤ (n : ℝ) * A := by
        have h1 : (badSet.card : ℝ) * (2 * A) ≤ ∑ k ∈ badSet,
            (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) := by
          calc (badSet.card : ℝ) * (2 * A)
              = ∑ _k ∈ badSet, (2 * A) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ k ∈ badSet,
                (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) := by
                refine Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
        have h2 : ∑ k ∈ badSet,
            (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) ≤
            ∑ k ∈ Finset.range n,
              (-Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ ↦ ?_
          have hgk := hzero k (Finset.mem_range.mp hk)
          rcases hstep_info k with ⟨hk_sym, hk_pd, _, _, hk_wolfe⟩
          rcases hk_wolfe hgk with ⟨hs0_k, hys_lo, _, _, _⟩
          have hsn_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs0_k
          have hys_pos : 0 < ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ :=
            lt_of_lt_of_le (by positivity) hys_lo
          rcases bfgsPotential_step hk_sym hk_pd hys_pos with
            ⟨hq_pos, hcos2_pos, hcos2_le1, _, _⟩
          have hlog_np : 0 ≤ -Real.log (cos2 k) :=
            neg_nonneg.mpr (Real.log_nonpos hcos2_pos.le hcos2_le1)
          have hq_np : 0 ≤ q k / cos2 k - 1 - Real.log (q k / cos2 k) :=
            sub_one_sub_log_nonneg (div_pos hq_pos hcos2_pos)
          linarith
        exact h1.trans (h2.trans hsum_pot)
      have hbad_le : 2 * badSet.card ≤ n := by
        have hreal : (2 * (badSet.card : ℝ)) * A ≤ (n : ℝ) * A := by linarith
        have hle' : 2 * (badSet.card : ℝ) ≤ (n : ℝ) := le_of_mul_le_mul_right hreal hA_pos
        exact_mod_cast hle'
      have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range n)
        (p := fun k ↦ 2 * A < -Real.log (cos2 k) + (q k / cos2 k - 1 - Real.log (q k / cos2 k)))
      rw [Finset.card_range] at hsplit
      have hgood_sub : goodSet ⊆ (Finset.range n).filter goodStep := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have hgk := hzero k (Finset.mem_range.mp hk.1)
        rcases hstep_info k with ⟨hk_sym, hk_pd, _, _, hk_wolfe⟩
        rcases hk_wolfe hgk with ⟨hs0_k, hys_lo, _, _, _⟩
        have hsn_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs0_k
        have hys_pos : 0 < ⟪g (x (k + 1)) - g (x k), s k⟫_ℝ := lt_of_lt_of_le (by positivity) hys_lo
        rcases bfgsPotential_step hk_sym hk_pd hys_pos with ⟨hq_pos, hcos2_pos, _, _, _⟩
        have hq_nn : 0 ≤ q k / cos2 k - 1 - Real.log (q k / cos2 k) :=
          sub_one_sub_log_nonneg (div_pos hq_pos hcos2_pos)
        have hnot := not_lt.mp hk.2
        have hlog_le : -2 * A ≤ Real.log (cos2 k) := by linarith
        dsimp only [goodStep]
        calc Real.exp (-2 * A) ≤ Real.exp (Real.log (cos2 k)) := Real.exp_le_exp.mpr hlog_le
          _ = cos2 k := Real.exp_log hcos2_pos
      have hcard_ge : n ≤ 2 * ((Finset.range n).filter goodStep).card := by
        have hle_good : goodSet.card ≤ ((Finset.range n).filter goodStep).card :=
          Finset.card_le_card hgood_sub
        change badSet.card + goodSet.card = n at hsplit
        omega
      have hpow_le : (1 - ρ) ^ ((Finset.range n).filter goodStep).card ≤ (1 - c) ^ n := by
        have h1mc_nn : 0 ≤ 1 - c := by linarith
        have h1mc_le1 : 1 - c ≤ 1 := by linarith
        calc (1 - ρ) ^ ((Finset.range n).filter goodStep).card
            = ((1 - c) ^ 2) ^ ((Finset.range n).filter goodStep).card := by rw [hc_sq]
          _ = (1 - c) ^ (2 * ((Finset.range n).filter goodStep).card) := by rw [pow_mul]
          _ ≤ (1 - c) ^ n := pow_le_pow_of_le_one h1mc_nn h1mc_le1 hcard_ge
      have hfx0_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hpl_data.2.1 x₀)
      exact hn_ind.trans (mul_le_mul_of_nonneg_right hpow_le hfx0_nn)

end BFGSGlobalLinear

section BFGSSuperlinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma hessian_symm_coercive_of_strongConvex
    {f : H → ℝ} {g : H → H} {Hess : H → H →L[ℝ] H} {xStar : H} {μ : ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hHess : ∀ z, HasFDerivAt g (Hess z) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ) :
    (Hess xStar : H →ₗ[ℝ] H).IsSymmetric ∧
      (∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪Hess xStar v, v⟫_ℝ) := by
  have hsym : (Hess xStar : H →ₗ[ℝ] H).IsSymmetric := by
    intro u v
    have hf' : HasFDerivAt (fun y ↦ innerSL ℝ (g y))
        ((innerSL ℝ (E := H)).comp (Hess xStar)) xStar :=
      (innerSL ℝ (E := H)).hasFDerivAt.comp xStar (hHess xStar)
    have hs := second_derivative_symmetric hf hf' u v
    change ⟪(Hess xStar) u, v⟫_ℝ = ⟪(Hess xStar) v, u⟫_ℝ at hs
    exact hs.trans (real_inner_comm u ((Hess xStar) v))
  refine ⟨hsym, fun v ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ g (xStar + t • v)) (Hess xStar v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add xStar
    have hx0 : HasFDerivAt g (Hess xStar) (xStar + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hHess xStar
    simpa only [Function.comp_def] using hx0.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (g (xStar + t • v) - g xStar), v⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪Hess xStar v, v⟫_ℝ) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    have hs' : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (xStar + t • v) - g xStar))
        (𝓝[≠] 0) (𝓝 (Hess xStar v)) := by
      refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope_def_module, zero_smul, add_zero]
    exact (hs'.inner tendsto_const_nhds)
  have hlim_gt : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (g (xStar + t • v) - g xStar), v⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪Hess xStar v, v⟫_ℝ) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ * ‖v‖ ^ 2 ≤ ⟪t⁻¹ • (g (xStar + t • v) - g xStar), v⟫_ℝ := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht
    have hm := hmono (xStar + t • v) xStar
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
      real_inner_smul_right] at hm
    have hmul : μ * ‖v‖ ^ 2 * t ^ 2 ≤ ⟪g (xStar + t • v) - g xStar, v⟫_ℝ * t := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (sq_pos_of_pos ht_pos).le
    rw [real_inner_smul_left]
    have h1 : μ * ‖v‖ ^ 2 * t ^ 2 / t ^ 2 = μ * ‖v‖ ^ 2 := by field_simp [ht_pos.ne']
    have h2 : ⟪g (xStar + t • v) - g xStar, v⟫_ℝ * t / t ^ 2 =
        t⁻¹ * ⟪g (xStar + t • v) - g xStar, v⟫_ℝ := by field_simp [ht_pos.ne']
    linarith
  exact ge_of_tendsto hlim_gt hev

omit [FiniteDimensional ℝ H] in
private lemma grad_diff_sub_hess_le_of_lipschitz
    {g : H → H} {Hess : H → H →L[ℝ] H} {xStar : H} {M_H : ℝ}
    (hM_H : 0 ≤ M_H)
    (hHess : ∀ z, HasFDerivAt g (Hess z) z)
    (hHess_lip : LipschitzWith (Real.toNNReal M_H) Hess)
    (u v : H) :
    ‖(g u - g v) - Hess xStar (u - v)‖ ≤
      M_H * max ‖u - xStar‖ ‖v - xStar‖ * ‖u - v‖ := by
  let r : H → H := fun z ↦ g z - Hess xStar z
  have hr_deriv : ∀ z, HasFDerivAt r (Hess z - Hess xStar) z := fun z ↦
    (hHess z).sub (Hess xStar).hasFDerivAt
  have hseg : ∀ z ∈ segment ℝ v u, ‖Hess z - Hess xStar‖ ≤
      M_H * max ‖u - xStar‖ ‖v - xStar‖ := by
    intro z hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hdist : ‖(1 - t) • v + t • u - xStar‖ ≤ max ‖u - xStar‖ ‖v - xStar‖ := by
      have hid : (1 - t) • v + t • u - xStar = (1 - t) • (v - xStar) + t • (u - xStar) := by
        rw [smul_sub, smul_sub]
        have h1 : (1 - t) • xStar + t • xStar = xStar := by
          rw [← add_smul, sub_add_cancel, one_smul]
        abel_nf
        have _ := h1
        module
      rw [hid]
      calc ‖(1 - t) • (v - xStar) + t • (u - xStar)‖
          ≤ ‖(1 - t) • (v - xStar)‖ + ‖t • (u - xStar)‖ := norm_add_le _ _
        _ = (1 - t) * ‖v - xStar‖ + t * ‖u - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * max ‖u - xStar‖ ‖v - xStar‖ + t * max ‖u - xStar‖ ‖v - xStar‖ := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
        _ = max ‖u - xStar‖ ‖v - xStar‖ := by ring
    have hL : ‖Hess ((1 - t) • v + t • u) - Hess xStar‖ ≤
        M_H * ‖(1 - t) • v + t • u - xStar‖ := by
      simpa [dist_eq_norm, Real.coe_toNNReal M_H hM_H] using
        hHess_lip.norm_sub_le ((1 - t) • v + t • u) xStar
    exact hL.trans (mul_le_mul_of_nonneg_left hdist hM_H)
  have hmv := (convex_segment v u).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hr_deriv z).hasFDerivWithinAt) hseg
    (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  have hru : r u - r v = (g u - g v) - Hess xStar (u - v) := by
    dsimp only [r]
    rw [map_sub]
    abel
  rw [← hru]
  exact hmv

omit [FiniteDimensional ℝ H] in
private lemma bfgs_rescaled_update_eq
    {B : H →L[ℝ] H} {S : H ≃L[ℝ] H}
    (hS_inv_sym : ∀ u v : H, ⟪S.symm u, v⟫_ℝ = ⟪u, S.symm v⟫_ℝ)
    (s y : H) :
    let Sinv : H →L[ℝ] H := S.symm
    let rescale : (H →L[ℝ] H) → (H →L[ℝ] H) := fun A ↦ Sinv.comp (A.comp Sinv)
    rescale (bfgsUpdate B s y) = bfgsUpdate (rescale B) (S s) (Sinv y) := by
  intro Sinv rescale
  ext v
  have hBs : ⟪B s, Sinv v⟫_ℝ = ⟪rescale B (S s), v⟫_ℝ := by
    dsimp only [rescale, Sinv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, S.symm_apply_apply]
    exact (hS_inv_sym (B s) v).symm
  have hBss : ⟪B s, s⟫_ℝ = ⟪rescale B (S s), S s⟫_ℝ := by
    dsimp only [rescale, Sinv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, S.symm_apply_apply]
    rw [hS_inv_sym (B s) (S s), S.symm_apply_apply]
  have hyv : ⟪y, Sinv v⟫_ℝ = ⟪Sinv y, v⟫_ℝ := (hS_inv_sym y v).symm
  have hys : ⟪y, s⟫_ℝ = ⟪Sinv y, S s⟫_ℝ := by
    dsimp only [Sinv]
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [hS_inv_sym, S.symm_apply_apply]
  have hSss : B (Sinv (S s)) = B s := by
    dsimp only [Sinv]
    simp only [ContinuousLinearEquiv.coe_coe, S.symm_apply_apply]
  dsimp only [rescale]
  simp only [bfgsUpdate, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_add, map_sub, map_smul,
    hBs, hBss, hyv, hys]
  dsimp only [rescale]
  simp only [ContinuousLinearMap.comp_apply, hSss]

/-- **Dennis–Moré condition along constructive Wolfe BFGS trajectories** `[nocedal2006]`:
for `μ`-strongly convex `L`-smooth `f` with `M_H`-Lipschitz continuous Hessian `Hess` around the
minimizer `g xStar = 0`, constructive Wolfe BFGS iterates satisfy the Dennis–Moré condition
`‖(B n - Hess xStar) (s n)‖ / ‖s n‖ → 0` directly (with no external limit assumptions). -/
@[main_result, cite nocedal2006 "Theorem 6.6 / Dennis-More along BFGS trajectories",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Dennis-More condition ||(B_n - H*)(s_n)|| / ||s_n|| -> 0")]
theorem bfgsTrajectory_dennis_more
    {f : H → ℝ} {g : H → H} {Hess : H → H →L[ℝ] H}
    {c₁ c₂ lb : ℝ} {x₀ xStar : H} {B₀ : H →L[ℝ] H} {μ L M_H : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hM_H : 0 ≤ M_H) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hHess : ∀ z, HasFDerivAt g (Hess z) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hHess_lip : LipschitzWith (Real.toNNReal M_H) Hess)
    (hlb : ∀ z, lb ≤ f z) (hg0 : g xStar = 0)
    (hB₀_sym : (B₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hB₀_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B₀ v, v⟫_ℝ) :
    let traj := bfgsTrajectory f g c₁ c₂ lb x₀ B₀
    let x := fun n ↦ (traj n).1
    let B := fun n ↦ (traj n).2
    let s := fun n ↦ bfgsStepEta f g c₁ c₂ lb (x n) (B n) • bfgsDir (B n) (g (x n))
    Tendsto (fun n ↦ ‖(B n - Hess xStar) (s n)‖ / ‖s n‖) atTop (𝓝 0) := by
  intro traj x B s
  have hstep_info := fun k ↦ bfgsTrajectory_spd_and_wolfe (x₀ := x₀) hμ hL hc₁ hc₁₂ hc₂
    hf hmono hLip hlb hB₀_sym hB₀_pd k
  by_cases hzero : ∃ k : ℕ, g (x k) = 0
  · obtain ⟨k, hgk⟩ := hzero
    have hfix : ∀ m, x (k + m) = x k ∧ B (k + m) = B k := by
      intro m
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        have hk_spd := hstep_info k
        have heq : traj (k + (m + 1)) = bfgsStepState f g c₁ c₂ lb (x (k + m), B (k + m)) := rfl
        have heq_st : (x (k + m), B (k + m)) = (x k, B k) := Prod.ext ih.1 ih.2
        have hfix1 := bfgsStepState_of_grad_zero (f := f) (c₁ := c₁) (c₂ := c₂) (lb := lb)
          hk_spd.2.1 hk_spd.1 hgk
        have hnext : traj (k + (m + 1)) = (x k, B k) := by rw [heq, heq_st, hfix1]
        exact ⟨congrArg Prod.fst hnext, congrArg Prod.snd hnext⟩
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun m hm ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hgm : g (x (k + j)) = 0 := by rw [(hfix j).1]; exact hgk
    have hspd := hstep_info (k + j)
    have hd_spec : B (k + j) (bfgsDir (B (k + j)) (g (x (k + j)))) = 0 := by
      rw [hspd.2.2.1, hgm, neg_zero]
    have hd0 : bfgsDir (B (k + j)) (g (x (k + j))) = 0 := by
      by_contra hne
      have hpos := hspd.2.1 _ hne
      rw [hd_spec, inner_zero_left] at hpos
      exact lt_irrefl _ hpos
    have hs0 : s (k + j) = 0 := by dsimp only [s]; rw [hd0, smul_zero]
    simp [hs0]
  · push Not at hzero
    obtain ⟨c, hc_pos, hc_lt1, hlin⟩ := bfgsTrajectory_linear_convergence hμ hL hc₁ hc₁₂ hc₂ hf
      hmono hLip hlb hg0 hB₀_sym hB₀_pd
    have hpl_data := strongly_monotone_pl_and_min hμ hf hmono hg0
    let r : ℝ := √(1 - c)
    let R0 : ℝ := √(2 * (f x₀ - f xStar) / μ)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hdist_le : ∀ n : ℕ, ‖x n - xStar‖ ≤ R0 * r ^ n := by
      intro n
      have h_pl_xn : (μ / 2) * ‖x n - xStar‖ ^ 2 ≤ f (x n) - f xStar := by
        linarith [hpl_data.1 (x n)]
      have h1 : (μ / 2) * ‖x n - xStar‖ ^ 2 ≤ (1 - c) ^ n * (f x₀ - f xStar) :=
        h_pl_xn.trans (hlin n)
      have hsq : ‖x n - xStar‖ ^ 2 ≤ (R0 * r ^ n) ^ 2 := by
        dsimp only [R0, r]
        rw [mul_pow, ← pow_mul]
        have hsq1 : (√(2 * (f x₀ - f xStar) / μ)) ^ 2 = 2 * (f x₀ - f xStar) / μ :=
          Real.sq_sqrt
            (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hpl_data.2.1 x₀))) hμ.le)
        rw [hsq1, mul_comm n 2, pow_mul, Real.sq_sqrt (by linarith)]
        have hdiv : ‖x n - xStar‖ ^ 2 ≤ 2 * (f x₀ - f xStar) / μ * (1 - c) ^ n := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / μ)
          have hlhs : 2 / μ * (μ / 2 * ‖x n - xStar‖ ^ 2) = ‖x n - xStar‖ ^ 2 := by
            field_simp [hμ.ne']
          have hrhs : 2 / μ * ((1 - c) ^ n * (f x₀ - f xStar)) =
              2 * (f x₀ - f xStar) / μ * (1 - c) ^ n := by ring
          linarith
        exact hdiv
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr_nn n))
    have hHess_sc := hessian_symm_coercive_of_strongConvex (xStar := xStar) hf hHess hmono
    have hHess_pd : ∀ v : H, v ≠ 0 → 0 < ⟪Hess xStar v, v⟫_ℝ := fun v hv ↦ by
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      exact lt_of_lt_of_le (by positivity) (hHess_sc.2 v)
    obtain ⟨S, _, hS_sq, hS_sym, hS_inv_sym, _⟩ := exists_symPosDefSqrt hHess_sc.1 hHess_pd
    let Sinv : H →L[ℝ] H := S.symm
    let rescale : (H →L[ℝ] H) → (H →L[ℝ] H) := fun A ↦ Sinv.comp (A.comp Sinv)
    let Bt : ℕ → H →L[ℝ] H := fun n ↦ rescale (B n)
    let st : ℕ → H := fun n ↦ S (s n)
    let yt : ℕ → H := fun n ↦ Sinv (g (x (n + 1)) - g (x n))
    let ε : ℕ → ℝ := fun n ↦ max ‖x n - xStar‖ ‖x (n + 1) - xStar‖
    let C_S : ℝ := ‖Sinv‖
    let δ : ℕ → ℝ := fun n ↦ M_H * C_S ^ 2 * ε n
    have hε_le : ∀ n : ℕ, ε n ≤ R0 * r ^ n := fun n ↦ by
      dsimp only [ε]
      exact max_le (hdist_le n)
        ((hdist_le (n + 1)).trans (by
          rw [pow_succ]
          have hR0 : 0 ≤ R0 := Real.sqrt_nonneg _
          have hrpow : r ^ n * r ≤ r ^ n := mul_le_of_le_one_right (pow_nonneg hr_nn n) hr_lt1.le
          exact mul_le_mul_of_nonneg_left hrpow hR0))
    have hδ_sum : Summable δ := by
      have hgeom : Summable (fun n : ℕ ↦ (M_H * C_S ^ 2 * R0) * r ^ n) :=
        (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
      refine hgeom.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      · have hε_nn : 0 ≤ ε n := le_max_of_le_left (norm_nonneg _)
        dsimp only [δ]
        positivity
      · dsimp only [δ]
        have hcoeff : 0 ≤ M_H * C_S ^ 2 := by positivity
        nlinarith [hε_le n]
    have hδ_lim : Tendsto δ atTop (𝓝 0) := hδ_sum.tendsto_atTop_zero
    have hev_half : ∀ᶠ n in atTop, δ n ≤ 1 / 2 :=
      hδ_lim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [eventually_atTop] at hev_half
    obtain ⟨N, hN⟩ := hev_half
    have hBt_spd : ∀ n : ℕ,
        ((Bt n : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ v : H, v ≠ 0 → 0 < ⟪Bt n v, v⟫_ℝ) := by
      intro n
      rcases hstep_info n with ⟨hn_sym, hn_pd, _⟩
      refine ⟨fun u v ↦ ?_, fun v hv ↦ ?_⟩
      · dsimp only [Bt, rescale, Sinv]
        change ⟪S.symm (B n (S.symm u)), v⟫_ℝ = ⟪u, S.symm (B n (S.symm v))⟫_ℝ
        have h1 : ⟪B n (S.symm u), S.symm v⟫_ℝ = ⟪S.symm u, B n (S.symm v)⟫_ℝ :=
          hn_sym (S.symm u) (S.symm v)
        rw [hS_inv_sym, h1]
        exact hS_inv_sym u (B n (S.symm v))
      · dsimp only [Bt, rescale, Sinv]
        change 0 < ⟪S.symm (B n (S.symm v)), v⟫_ℝ
        rw [hS_inv_sym]
        exact hn_pd (S.symm v) (fun h0 ↦ hv (S.symm.injective (h0.trans (map_zero S.symm).symm)))
    have hBt_upd : ∀ n : ℕ, Bt (n + 1) = bfgsUpdate (Bt n) (st n) (yt n) := by
      intro n
      have hB_next : B (n + 1) = bfgsUpdate (B n) (s n) (g (x (n + 1)) - g (x n)) := by
        change (bfgsStepState f g c₁ c₂ lb (x n, B n)).2 = _
        unfold bfgsStepState
        dsimp only
        have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
        have hs0' : bfgsStepEta f g c₁ c₂ lb (x n) (B n) • bfgsDir (B n) (g (x n)) ≠ 0 := hs0
        simp only [hs0', ↓reduceIte]
        rfl
      dsimp only [Bt, st, yt]
      rw [hB_next]
      exact bfgs_rescaled_update_eq hS_inv_sym (s n) (g (x (n + 1)) - g (x n))
    have hres_err : ∀ n : ℕ, ‖yt n - st n‖ ≤ δ n * ‖st n‖ := by
      intro n
      have h_id : yt n - st n = Sinv ((g (x (n + 1)) - g (x n)) - Hess xStar (s n)) := by
        dsimp only [yt, st]
        have hSst : Sinv (Hess xStar (s n)) = S (s n) := by
          have hs_eq : Hess xStar (s n) = S (S (s n)) := (hS_sq (s n)).symm
          rw [hs_eq]
          exact S.symm_apply_apply _
        conv_lhs => rw [← hSst]
        exact (map_sub Sinv _ _).symm
      have hs_norm : ‖s n‖ ≤ C_S * ‖st n‖ := by
        have hs_eq : s n = Sinv (st n) := (S.symm_apply_apply (s n)).symm
        conv_lhs => rw [hs_eq]
        exact Sinv.le_opNorm (st n)
      have herr1 : ‖(g (x (n + 1)) - g (x n)) - Hess xStar (s n)‖ ≤
          M_H * ε n * ‖s n‖ := by
        have hs_diff : x (n + 1) - x n = s n := by
          dsimp only [x, s]
          change x n + s n - x n = s n
          abel
        have hg := grad_diff_sub_hess_le_of_lipschitz (xStar := xStar) hM_H hHess hHess_lip
          (x (n + 1)) (x n)
        rw [hs_diff, max_comm] at hg
        exact hg
      calc ‖yt n - st n‖
          ≤ C_S * ‖(g (x (n + 1)) - g (x n)) - Hess xStar (s n)‖ := by
            rw [h_id]; exact Sinv.le_opNorm _
        _ ≤ C_S * (M_H * ε n * ‖s n‖) := mul_le_mul_of_nonneg_left herr1 (norm_nonneg _)
        _ ≤ C_S * (M_H * ε n * (C_S * ‖st n‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hs_norm
              (mul_nonneg hM_H (le_max_of_le_left (norm_nonneg _)))
        _ = δ n * ‖st n‖ := by dsimp only [δ]; ring
    let Ψ : (H →L[ℝ] H) → ℝ := fun A ↦
      LinearMap.trace ℝ H (A : H →ₗ[ℝ] H) - Real.log (LinearMap.det (A : H →ₗ[ℝ] H))
    let q_t : ℕ → ℝ := fun n ↦ ⟪Bt n (st n), st n⟫_ℝ / ‖st n‖ ^ 2
    let cos2_t : ℕ → ℝ := fun n ↦ ⟪Bt n (st n), st n⟫_ℝ ^ 2 / (‖Bt n (st n)‖ ^ 2 * ‖st n‖ ^ 2)
    have hpot_t : ∀ n : ℕ, N ≤ n →
        (-Real.log (cos2_t n) + (q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n))) ≤
          5 * δ n + (Ψ (Bt n) - Ψ (Bt (n + 1))) := by
      intro n hnN
      have hδn : δ n ≤ 1 / 2 := hN n hnN
      have hδ_nn : 0 ≤ δ n := by
        have hε_nn : 0 ≤ ε n := le_max_of_le_left (norm_nonneg _)
        dsimp only [δ]
        positivity
      have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
      have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
      have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
      have hyt_pos : 0 < ⟪yt n, st n⟫_ℝ := by
        have hys := ((hstep_info n).2.2.2.2 (hzero n)).2.1
        have heq : ⟪yt n, st n⟫_ℝ = ⟪g (x (n + 1)) - g (x n), s n⟫_ℝ := by
          dsimp only [yt, st, Sinv]
          simp only [ContinuousLinearEquiv.coe_coe]
          rw [hS_inv_sym, S.symm_apply_apply]
        rw [heq]
        exact lt_of_lt_of_le (by positivity) hys
      rcases bfgsPotential_step (hBt_spd n).1 (hBt_spd n).2 hyt_pos with
        ⟨hq_pos, hcos2_pos, hcos2_le1, hm_pos, hpot_eq⟩
      let et := yt n - st n
      have he_le : ‖et‖ ≤ δ n * ‖st n‖ := hres_err n
      have hin_le : |⟪et, st n⟫_ℝ| ≤ δ n * ‖st n‖ ^ 2 := by
        calc |⟪et, st n⟫_ℝ| ≤ ‖et‖ * ‖st n‖ := abs_real_inner_le_norm _ _
          _ ≤ (δ n * ‖st n‖) * ‖st n‖ := mul_le_mul_of_nonneg_right he_le hst_pos.le
          _ = δ n * ‖st n‖ ^ 2 := by ring
      have hin_lo : -(δ n * ‖st n‖ ^ 2) ≤ ⟪et, st n⟫_ℝ := (abs_le.mp hin_le).1
      have hin_hi : ⟪et, st n⟫_ℝ ≤ δ n * ‖st n‖ ^ 2 := (abs_le.mp hin_le).2
      have hm_eq : ⟪yt n, st n⟫_ℝ / ‖st n‖ ^ 2 = 1 + ⟪et, st n⟫_ℝ / ‖st n‖ ^ 2 := by
        have hy_decomp : yt n = st n + et := by dsimp only [et]; abel
        rw [hy_decomp, inner_add_left, real_inner_self_eq_norm_sq]
        field_simp [hst_pos.ne']
      have hm_lo : 1 - δ n ≤ ⟪yt n, st n⟫_ℝ / ‖st n‖ ^ 2 := by
        rw [hm_eq]
        have h1 : -δ n ≤ ⟪et, st n⟫_ℝ / ‖st n‖ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hst_pos)]
          linarith
        linarith
      have hm_half : 1 / 2 ≤ ⟪yt n, st n⟫_ℝ / ‖st n‖ ^ 2 := by linarith
      have hM_le : ‖yt n‖ ^ 2 / ⟪yt n, st n⟫_ℝ - 1 ≤ 3 * δ n := by
        have hy_decomp : yt n = st n + et := by dsimp only [et]; abel
        have hnum_le : ‖yt n‖ ^ 2 - ⟪yt n, st n⟫_ℝ ≤ (3 / 2 : ℝ) * δ n * ‖st n‖ ^ 2 := by
          have h1 : ‖yt n‖ ^ 2 - ⟪yt n, st n⟫_ℝ = ⟪et, st n⟫_ℝ + ‖et‖ ^ 2 := by
            rw [hy_decomp, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
              real_inner_comm (st n) et]
            ring
          have h2 : ‖et‖ ^ 2 ≤ δ n ^ 2 * ‖st n‖ ^ 2 := by
            calc ‖et‖ ^ 2 ≤ (δ n * ‖st n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he_le 2
              _ = δ n ^ 2 * ‖st n‖ ^ 2 := by ring
          have h3 : δ n ^ 2 ≤ (1 / 2 : ℝ) * δ n := by nlinarith
          have h4 : δ n ^ 2 * ‖st n‖ ^ 2 ≤ (1 / 2 : ℝ) * δ n * ‖st n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          linarith
        have hden_ge : (1 / 2 : ℝ) * ‖st n‖ ^ 2 ≤ ⟪yt n, st n⟫_ℝ :=
          (le_div_iff₀ (sq_pos_of_pos hst_pos)).mp hm_half
        have heq_sub : ‖yt n‖ ^ 2 / ⟪yt n, st n⟫_ℝ - 1 =
            (‖yt n‖ ^ 2 - ⟪yt n, st n⟫_ℝ) / ⟪yt n, st n⟫_ℝ := by
          field_simp [hyt_pos.ne']
        rw [heq_sub]
        calc (‖yt n‖ ^ 2 - ⟪yt n, st n⟫_ℝ) / ⟪yt n, st n⟫_ℝ
            ≤ ((3 / 2 : ℝ) * δ n * ‖st n‖ ^ 2) / ((1 / 2 : ℝ) * ‖st n‖ ^ 2) := by
              by_cases hnum_nn : 0 ≤ ‖yt n‖ ^ 2 - ⟪yt n, st n⟫_ℝ
              · exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
              · have hneg : (‖yt n‖ ^ 2 - ⟪yt n, st n⟫_ℝ) / ⟪yt n, st n⟫_ℝ ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (not_le.mp hnum_nn).le hyt_pos.le
                exact hneg.trans (by positivity)
          _ = 3 * δ n := by field_simp [hst_pos.ne']
      have hlogm_le : -Real.log (⟪yt n, st n⟫_ℝ / ‖st n‖ ^ 2) ≤ 2 * δ n := by
        let m_n := ⟪yt n, st n⟫_ℝ / ‖st n‖ ^ 2
        have hm_pos' : 0 < m_n := hm_pos
        have hinv : -Real.log m_n = Real.log m_n⁻¹ := (Real.log_inv m_n).symm
        have h1 : Real.log m_n⁻¹ ≤ m_n⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hm_pos')
        have h2 : m_n⁻¹ - 1 = (1 - m_n) / m_n := by field_simp [hm_pos'.ne']
        have h3 : (1 - m_n) / m_n ≤ δ n / (1 / 2) := by
          by_cases h1m : 0 ≤ 1 - m_n
          · exact div_le_div₀ (by linarith) (by linarith [hm_lo]) (by norm_num) hm_half
          · exact (div_nonpos_of_nonpos_of_nonneg (not_le.mp h1m).le hm_pos'.le).trans
              (by positivity)
        have h4 : δ n / (1 / 2) = 2 * δ n := by ring
        linarith
      rw [← hBt_upd n] at hpot_eq
      change Ψ (Bt (n + 1)) - Ψ (Bt n) =
        (‖yt n‖ ^ 2 / ⟪yt n, st n⟫_ℝ - 1 - Real.log (⟪yt n, st n⟫_ℝ / ‖st n‖ ^ 2)) +
          Real.log (cos2_t n) - (q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n)) at hpot_eq
      linarith
    have hsum_bd : ∀ M : ℕ, ∑ k ∈ Finset.range M,
        (-Real.log (cos2_t (N + k)) +
          (q_t (N + k) / cos2_t (N + k) - 1 - Real.log (q_t (N + k) / cos2_t (N + k)))) ≤
        5 * (∑' n : ℕ, δ n) + (Ψ (Bt N) - (Module.finrank ℝ H : ℝ)) := by
      intro M
      have h1 : ∑ k ∈ Finset.range M,
          (-Real.log (cos2_t (N + k)) +
            (q_t (N + k) / cos2_t (N + k) - 1 - Real.log (q_t (N + k) / cos2_t (N + k)))) ≤
          ∑ k ∈ Finset.range M, (5 * δ (N + k) + (Ψ (Bt (N + k)) - Ψ (Bt (N + k + 1)))) :=
        Finset.sum_le_sum fun k _ ↦ hpot_t (N + k) (Nat.le_add_right N k)
      have htel : ∑ k ∈ Finset.range M, (Ψ (Bt (N + k)) - Ψ (Bt (N + k + 1))) =
          Ψ (Bt N) - Ψ (Bt (N + M)) := by
        have h := Finset.sum_range_sub' (fun k ↦ Ψ (Bt (N + k))) M
        simpa [Nat.add_assoc] using h
      have hΨM : (Module.finrank ℝ H : ℝ) ≤ Ψ (Bt (N + M)) :=
        (trace_sub_log_det_ge_finrank (hBt_spd (N + M)).1 (hBt_spd (N + M)).2).2
      have hδ_partial : ∑ k ∈ Finset.range M, δ (N + k) ≤ ∑' n : ℕ, δ n := by
        have h_sub : ∑ k ∈ Finset.range M, δ (N + k) =
            ∑ k ∈ (Finset.range M).image (fun k ↦ N + k), δ k := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.add_left_cancel hab
        rw [h_sub]
        exact hδ_sum.sum_le_tsum _ (fun j _ ↦ by
          have hε_nn : 0 ≤ ε j := le_max_of_le_left (norm_nonneg _)
          dsimp only [δ]; positivity)
      conv_rhs at h1 => rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel]
      linarith
    let a_n : ℕ → ℝ := fun n ↦
      -Real.log (cos2_t n) + (q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n))
    have ha_nn : ∀ n : ℕ, 0 ≤ a_n n := fun n ↦ by
      have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
      have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
      have hyt_pos : 0 < ⟪yt n, st n⟫_ℝ := by
        have hys := ((hstep_info n).2.2.2.2 (hzero n)).2.1
        have heq : ⟪yt n, st n⟫_ℝ = ⟪g (x (n + 1)) - g (x n), s n⟫_ℝ := by
          dsimp only [yt, st, Sinv]
          simp only [ContinuousLinearEquiv.coe_coe]
          rw [hS_inv_sym, S.symm_apply_apply]
        rw [heq]
        exact lt_of_lt_of_le (by positivity) hys
      rcases bfgsPotential_step (hBt_spd n).1 (hBt_spd n).2 hyt_pos with
        ⟨hq_pos, hcos2_pos, hcos2_le1, _, _⟩
      have h1 : 0 ≤ -Real.log (cos2_t n) := neg_nonneg.mpr (Real.log_nonpos hcos2_pos.le hcos2_le1)
      have h2 : 0 ≤ q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n) :=
        sub_one_sub_log_nonneg (div_pos hq_pos hcos2_pos)
      linarith
    have ha_shift_sum : Summable (fun k ↦ a_n (N + k)) :=
      summable_of_sum_range_le (fun k ↦ ha_nn (N + k)) hsum_bd
    have ha_lim : Tendsto a_n atTop (𝓝 0) := by
      have hshift_eq : (fun k ↦ a_n (k + N)) = fun k ↦ a_n (N + k) :=
        funext fun k ↦ congrArg a_n (Nat.add_comm k N)
      have hlim' := ha_shift_sum.tendsto_atTop_zero
      rw [← hshift_eq] at hlim'
      exact (tendsto_add_atTop_iff_nat N).mp hlim'
    have hlog_cos_lim : Tendsto (fun n ↦ -Real.log (cos2_t n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_lim (fun n ↦ ?_)
        (fun n ↦ ?_)
      · have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
        have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
        have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
        have hBs_pos : 0 < ⟪Bt n (st n), st n⟫_ℝ := (hBt_spd n).2 _ hst0
        have hcos_pos : 0 < cos2_t n := by
          dsimp only [cos2_t]
          have hnorm_pos : 0 < ‖Bt n (st n)‖ := by
            by_contra hle
            have h0 : Bt n (st n) = 0 :=
              norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
            rw [h0, inner_zero_left] at hBs_pos
            exact lt_irrefl _ hBs_pos
          positivity
        have hcos_le1 : cos2_t n ≤ 1 := by
          dsimp only [cos2_t]
          have hnorm_pos : 0 < ‖Bt n (st n)‖ := by
            by_contra hle
            have h0 : Bt n (st n) = 0 :=
              norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
            rw [h0, inner_zero_left] at hBs_pos
            exact lt_irrefl _ hBs_pos
          rw [div_le_one (by positivity)]
          calc ⟪Bt n (st n), st n⟫_ℝ ^ 2 ≤ (‖Bt n (st n)‖ * ‖st n‖) ^ 2 :=
                pow_le_pow_left₀ hBs_pos.le (real_inner_le_norm _ _) 2
            _ = ‖Bt n (st n)‖ ^ 2 * ‖st n‖ ^ 2 := by ring
        exact neg_nonneg.mpr (Real.log_nonpos hcos_pos.le hcos_le1)
      · have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
        have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
        have hBs_pos : 0 < ⟪Bt n (st n), st n⟫_ℝ := (hBt_spd n).2 _ hst0
        have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
        have hq_pos : 0 < q_t n := div_pos hBs_pos (sq_pos_of_pos hst_pos)
        have hcos_pos : 0 < cos2_t n := by
          dsimp only [cos2_t]
          have hnorm_pos : 0 < ‖Bt n (st n)‖ := by
            by_contra hle
            have h0 : Bt n (st n) = 0 :=
              norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
            rw [h0, inner_zero_left] at hBs_pos
            exact lt_irrefl _ hBs_pos
          positivity
        have h2 : 0 ≤ q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n) :=
          sub_one_sub_log_nonneg (div_pos hq_pos hcos_pos)
        dsimp only [a_n]
        linarith
    have hcos_lim : Tendsto cos2_t atTop (𝓝 1) := by
      have hlog_lim : Tendsto (fun n ↦ Real.log (cos2_t n)) atTop (𝓝 0) := by
        simpa using hlog_cos_lim.neg
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
      rw [Real.exp_zero] at hexp
      refine hexp.congr' (Eventually.of_forall fun n ↦ ?_)
      have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
      have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
      have hBs_pos : 0 < ⟪Bt n (st n), st n⟫_ℝ := (hBt_spd n).2 _ hst0
      have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
      have hcos_pos : 0 < cos2_t n := by
        dsimp only [cos2_t]
        have hnorm_pos : 0 < ‖Bt n (st n)‖ := by
          by_contra hle
          have h0 : Bt n (st n) = 0 :=
            norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
          rw [h0, inner_zero_left] at hBs_pos
          exact lt_irrefl _ hBs_pos
        positivity
      exact Real.exp_log hcos_pos
    have hsub_t_lim : Tendsto
        (fun n ↦ q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n)) atTop (𝓝 0) := by
      have heq : (fun n ↦ q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n)) =
          fun n ↦ a_n n - (-Real.log (cos2_t n)) := by ext n; dsimp only [a_n]; ring
      rw [heq]
      simpa using ha_lim.sub hlog_cos_lim
    have ht_sq_lim : Tendsto (fun n ↦ (q_t n / cos2_t n - 1) ^ 2 / 32) atTop (𝓝 0) := by
      have hev1 : ∀ᶠ n in atTop, q_t n / cos2_t n - 1 - Real.log (q_t n / cos2_t n) ≤ 1 / 2 :=
        hsub_t_lim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub_t_lim
        (Eventually.of_forall fun n ↦ by positivity) (hev1.mono fun n hn ↦ ?_)
      have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
      have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
      have hBs_pos : 0 < ⟪Bt n (st n), st n⟫_ℝ := (hBt_spd n).2 _ hst0
      have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
      have hq_pos : 0 < q_t n := div_pos hBs_pos (sq_pos_of_pos hst_pos)
      have hcos_pos : 0 < cos2_t n := by
        dsimp only [cos2_t]
        have hnorm_pos : 0 < ‖Bt n (st n)‖ := by
          by_contra hle
          have h0 : Bt n (st n) = 0 :=
            norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
          rw [h0, inner_zero_left] at hBs_pos
          exact lt_irrefl _ hBs_pos
        positivity
      have ht_pos : 0 < q_t n / cos2_t n := div_pos hq_pos hcos_pos
      have hmin := sub_one_sub_log_ge_sq ht_pos
      have hle_half : min 1 ((1 / 32 : ℝ) * (q_t n / cos2_t n - 1) ^ 2) ≤ 1 / 2 := hmin.trans hn
      rcases le_total 1 ((1 / 32 : ℝ) * (q_t n / cos2_t n - 1) ^ 2) with hge | hlt
      · rw [min_eq_left hge] at hle_half
        linarith
      · rw [min_eq_right hlt] at hmin
        linarith
    have hratio_lim : Tendsto (fun n ↦ q_t n / cos2_t n) atTop (𝓝 1) := by
      have hsq : Tendsto (fun n ↦ (q_t n / cos2_t n - 1) ^ 2) atTop (𝓝 0) := by
        have hmul := ht_sq_lim.const_mul 32
        rw [mul_zero] at hmul
        refine hmul.congr fun n ↦ ?_
        ring
      have hdiff : Tendsto (fun n ↦ q_t n / cos2_t n - 1) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr (fun n ↦ ?_)
        dsimp only [Function.comp_def]
        rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hadd := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_add] at hadd
      refine hadd.congr fun n ↦ ?_
      ring
    have hq_lim : Tendsto q_t atTop (𝓝 1) := by
      have hmul := hratio_lim.mul hcos_lim
      rw [one_mul] at hmul
      refine hmul.congr (fun n ↦ ?_)
      have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
      have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
      have hBs_pos : 0 < ⟪Bt n (st n), st n⟫_ℝ := (hBt_spd n).2 _ hst0
      have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
      have hcos_pos : 0 < cos2_t n := by
        dsimp only [cos2_t]
        have hnorm_pos : 0 < ‖Bt n (st n)‖ := by
          by_contra hle
          have h0 : Bt n (st n) = 0 :=
            norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
          rw [h0, inner_zero_left] at hBs_pos
          exact lt_irrefl _ hBs_pos
        positivity
      exact div_mul_cancel₀ (q_t n) hcos_pos.ne'
    have hdm_tilde_sq : Tendsto (fun n ↦ (‖(Bt n - 1) (st n)‖ / ‖st n‖) ^ 2) atTop (𝓝 0) := by
      have hlim_rhs : Tendsto (fun n ↦ q_t n ^ 2 / cos2_t n - 2 * q_t n + 1) atTop (𝓝 0) := by
        have h := (((hq_lim.pow 2).div hcos_lim one_ne_zero).sub (hq_lim.const_mul 2)).add
          (tendsto_const_nhds (x := (1 : ℝ)))
        rw [show (1 : ℝ) ^ 2 / 1 - 2 * 1 + 1 = 0 by norm_num] at h
        exact h
      refine hlim_rhs.congr (fun n ↦ ?_)
      have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
      have hst0 : st n ≠ 0 := fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
      have hst_pos : 0 < ‖st n‖ := norm_pos_iff.mpr hst0
      have hBs_pos : 0 < ⟪Bt n (st n), st n⟫_ℝ := (hBt_spd n).2 _ hst0
      have hBs_norm_pos : 0 < ‖Bt n (st n)‖ := by
        by_contra hle
        have h0 : Bt n (st n) = 0 :=
          norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
        rw [h0, inner_zero_left] at hBs_pos
        exact lt_irrefl _ hBs_pos
      have hnorm_id : ‖(Bt n - 1) (st n)‖ ^ 2 =
          ‖Bt n (st n)‖ ^ 2 - 2 * ⟪Bt n (st n), st n⟫_ℝ + ‖st n‖ ^ 2 := by
        have hsub1 : (Bt n - 1) (st n) = Bt n (st n) - st n := rfl
        rw [hsub1, norm_sub_sq_real]
      conv_rhs => rw [div_pow, hnorm_id]
      dsimp only [q_t, cos2_t]
      field_simp [hst_pos.ne', hBs_pos.ne', hBs_norm_pos.ne']
    have hdm_tilde : Tendsto (fun n ↦ ‖(Bt n - 1) (st n)‖ / ‖st n‖) atTop (𝓝 0) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdm_tilde_sq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr (fun n ↦ ?_)
      dsimp only [Function.comp_def]
      rw [Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hscaled_upper : Tendsto (fun n ↦ (‖(S : H →L[ℝ] H)‖ * ‖(S : H →L[ℝ] H)‖) *
        (‖(Bt n - 1) (st n)‖ / ‖st n‖)) atTop (𝓝 0) := by
      simpa using hdm_tilde.const_mul (‖(S : H →L[ℝ] H)‖ * ‖(S : H →L[ℝ] H)‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled_upper
      (fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
    have hrel : (B n - Hess xStar) (s n) = S ((Bt n - 1) (st n)) := by
      have hsub1 : (Bt n - 1) (st n) = Bt n (st n) - st n := rfl
      rw [sub_apply, hsub1, map_sub]
      dsimp only [Bt, rescale, st, Sinv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        S.apply_symm_apply, S.symm_apply_apply, hS_sq (s n)]
    have hnum_le : ‖(B n - Hess xStar) (s n)‖ ≤ ‖(S : H →L[ℝ] H)‖ * ‖(Bt n - 1) (st n)‖ := by
      rw [hrel]
      exact (S : H →L[ℝ] H).le_opNorm _
    have hst_le : ‖st n‖ ≤ ‖(S : H →L[ℝ] H)‖ * ‖s n‖ := (S : H →L[ℝ] H).le_opNorm _
    have hs0 := ((hstep_info n).2.2.2.2 (hzero n)).1
    have hsn_pos : 0 < ‖s n‖ := norm_pos_iff.mpr hs0
    have hst_pos : 0 < ‖st n‖ :=
      norm_pos_iff.mpr fun h0 ↦ hs0 (S.injective (h0.trans (map_zero S).symm))
    have hS_pos : 0 < ‖(S : H →L[ℝ] H)‖ := by
      have hS_st : 0 < ‖S (s n)‖ := hst_pos
      by_contra hle
      have h0 : ‖(S : H →L[ℝ] H)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      have hle' := (S : H →L[ℝ] H).le_opNorm (s n)
      rw [h0, zero_mul] at hle'
      change ‖S (s n)‖ ≤ 0 at hle'
      linarith
    have hdiv : ‖st n‖ / ‖(S : H →L[ℝ] H)‖ ≤ ‖s n‖ := by
      rwa [div_le_iff₀ hS_pos, mul_comm]
    calc ‖(B n - Hess xStar) (s n)‖ / ‖s n‖
        ≤ (‖(S : H →L[ℝ] H)‖ * ‖(Bt n - 1) (st n)‖) / ‖s n‖ :=
          div_le_div_of_nonneg_right hnum_le hsn_pos.le
      _ ≤ (‖(S : H →L[ℝ] H)‖ * ‖(Bt n - 1) (st n)‖) / (‖st n‖ / ‖(S : H →L[ℝ] H)‖) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos hst_pos hS_pos) hdiv
      _ = (‖(S : H →L[ℝ] H)‖ * ‖(S : H →L[ℝ] H)‖) * (‖(Bt n - 1) (st n)‖ / ‖st n‖) := by
          field_simp [hS_pos.ne', hst_pos.ne']

/-- **Eventual unit step and Q-superlinear convergence of Wolfe BFGS** `[nocedal2006]`:
for `μ`-strongly convex `L`-smooth `f` with `M_H`-Lipschitz continuous Hessian `Hess`, Wolfe
parameters `0 < c₁ < 1 / 2` and `c₁ < c₂ < 1`, lower bound `lb ≤ f z`, and any symmetric positive
definite `B₀`, the constructive Wolfe BFGS trajectory eventually accepts the unit step `η n = 1`
and converges Q-superlinearly (`‖x (n + 1) - xStar‖ / ‖x n - xStar‖ → 0`). -/
@[main_result, cite nocedal2006 "Theorem 6.6, Q-superlinear convergence of Wolfe BFGS",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Eventual unit step + Q-superlinear convergence")]
theorem bfgsTrajectory_superlinear_convergence
    {f : H → ℝ} {g : H → H} {Hess : H → H →L[ℝ] H}
    {c₁ c₂ lb : ℝ} {x₀ xStar : H} {B₀ : H →L[ℝ] H} {μ L M_H : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hM_H : 0 ≤ M_H) (hc₁ : 0 < c₁) (hc₁_half : c₁ < 1 / 2)
    (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hHess : ∀ z, HasFDerivAt g (Hess z) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hHess_lip : LipschitzWith (Real.toNNReal M_H) Hess)
    (hlb : ∀ z, lb ≤ f z) (hg0 : g xStar = 0)
    (hB₀_sym : (B₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hB₀_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B₀ v, v⟫_ℝ) :
    let traj := bfgsTrajectory f g c₁ c₂ lb x₀ B₀
    let x := fun n ↦ (traj n).1
    let B := fun n ↦ (traj n).2
    (∀ᶠ n in atTop, bfgsStepEta f g c₁ c₂ lb (x n) (B n) = 1) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - xStar‖ / ‖x n - xStar‖) atTop (𝓝 0) := by
  intro traj x B
  have hstep_info := fun k ↦ bfgsTrajectory_spd_and_wolfe (x₀ := x₀) hμ hL hc₁ hc₁₂ hc₂
    hf hmono hLip hlb hB₀_sym hB₀_pd k
  have hpl_data := strongly_monotone_pl_and_min hμ hf hmono hg0
  by_cases hzero : ∃ k : ℕ, g (x k) = 0
  · obtain ⟨k, hgk⟩ := hzero
    have hfix : ∀ m, x (k + m) = x k ∧ B (k + m) = B k := by
      intro m
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        have hk_spd := hstep_info k
        have heq : traj (k + (m + 1)) = bfgsStepState f g c₁ c₂ lb (x (k + m), B (k + m)) := rfl
        have heq_st : (x (k + m), B (k + m)) = (x k, B k) := Prod.ext ih.1 ih.2
        have hfix1 := bfgsStepState_of_grad_zero (f := f) (c₁ := c₁) (c₂ := c₂) (lb := lb)
          hk_spd.2.1 hk_spd.1 hgk
        have hnext : traj (k + (m + 1)) = (x k, B k) := by rw [heq, heq_st, hfix1]
        exact ⟨congrArg Prod.fst hnext, congrArg Prod.snd hnext⟩
    have hxk_eq : x k = xStar := by
      have hm := hmono (x k) xStar
      rw [hgk, hg0, sub_self, inner_zero_left] at hm
      have h0 : ‖x k - xStar‖ = 0 := by
        by_contra hne
        have hp : 0 < ‖x k - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith [sq_pos_of_pos hp]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    refine ⟨eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hgm : g (x (k + j)) = 0 := by rw [(hfix j).1]; exact hgk
      unfold bfgsStepEta
      simp only [hgm, ↓reduceIte]
    · refine tendsto_atTop_of_eventually_const (i₀ := k) fun m hm ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hxm : x (k + j) = xStar := by rw [(hfix j).1, hxk_eq]
      have hxm1 : x (k + j + 1) = xStar := by
        rw [show k + j + 1 = k + (j + 1) by omega, (hfix (j + 1)).1, hxk_eq]
      simp [hxm, hxm1]
  · push Not at hzero
    obtain ⟨c, hc_pos, hc_lt1, hlin⟩ := bfgsTrajectory_linear_convergence (x₀ := x₀) hμ hL hc₁
      hc₁₂ hc₂ hf hmono hLip hlb hg0 hB₀_sym hB₀_pd
    have hdm := bfgsTrajectory_dennis_more (x₀ := x₀) hμ hL hM_H hc₁ hc₁₂ hc₂ hf hHess hmono hLip
      hHess_lip hlb hg0 hB₀_sym hB₀_pd
    let d : ℕ → H := fun n ↦ bfgsDir (B n) (g (x n))
    let η : ℕ → ℝ := fun n ↦ bfgsStepEta f g c₁ c₂ lb (x n) (B n)
    let s : ℕ → H := fun n ↦ η n • d n
    have hdm_d : Tendsto (fun n ↦ ‖(B n - Hess xStar) (d n)‖ / ‖d n‖) atTop (𝓝 0) := by
      refine hdm.congr fun n ↦ ?_
      have hη_pos : 0 < η n := (hstep_info n).2.2.2.1
      dsimp only [s, d]
      rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hη_pos.le]
      field_simp [hη_pos.ne']
      rfl
    have hx_lim : Tendsto x atTop (𝓝 xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun n ↦ √(2 / μ * (f x₀ - f xStar)) * (√(1 - c)) ^ n) atTop (𝓝 0) := by
        have hr_lt1 : √(1 - c) < 1 := by
          rw [Real.sqrt_lt' (by norm_num)]
          linarith
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr_lt1).const_mul _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      have h_pl_xn : (μ / 2) * ‖x n - xStar‖ ^ 2 ≤ f (x n) - f xStar := by
        linarith [hpl_data.1 (x n)]
      have h2 : (μ / 2) * ‖x n - xStar‖ ^ 2 ≤ (1 - c) ^ n * (f x₀ - f xStar) :=
        h_pl_xn.trans (hlin n)
      have hsq : ‖x n - xStar‖ ^ 2 ≤ (√(2 / μ * (f x₀ - f xStar)) * (√(1 - c)) ^ n) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        have hfx0 : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hpl_data.2.1 x₀)
        rw [Real.sq_sqrt (by positivity), mul_comm n 2, pow_mul, Real.sq_sqrt (by linarith)]
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / μ)
        have hlhs : 2 / μ * (μ / 2 * ‖x n - xStar‖ ^ 2) = ‖x n - xStar‖ ^ 2 := by
          field_simp [hμ.ne']
        have hrhs : 2 / μ * ((1 - c) ^ n * (f x₀ - f xStar)) =
            2 / μ * (f x₀ - f xStar) * (1 - c) ^ n := by ring
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) n))
    have hgx_lim : Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) := by
      have hlip_lim : Tendsto (fun n ↦ L * ‖x n - xStar‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).const_mul L
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hlip_lim (fun n ↦ norm_nonneg _) (fun n ↦ ?_))
      have h1 := hLip.norm_sub_le (x n) xStar
      rw [hg0, sub_zero, Real.coe_toNNReal L (lt_of_lt_of_le hμ hL).le] at h1
      exact h1
    have hHess_sc := hessian_symm_coercive_of_strongConvex (xStar := xStar) hf hHess hmono
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      have hev_half : ∀ᶠ n in atTop, ‖(B n - Hess xStar) (d n)‖ / ‖d n‖ ≤ μ / 2 :=
        hdm_d (Iic_mem_nhds (half_pos hμ))
      have hg_lim' : Tendsto (fun n ↦ (2 / μ) * ‖g (x n)‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hgx_lim).const_mul (2 / μ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hg_lim' (Eventually.of_forall fun n ↦ norm_nonneg _)
        (hev_half.mono fun n hn ↦ ?_))
      have hd0 : d n ≠ 0 := by
        intro hz
        have h0 : B n 0 = -g (x n) := hz ▸ (hstep_info n).2.2.1
        rw [map_zero] at h0
        exact hzero n (neg_eq_zero.mp h0.symm)
      have hdn_pos : 0 < ‖d n‖ := norm_pos_iff.mpr hd0
      have hdm_le : ‖(B n - Hess xStar) (d n)‖ ≤ (μ / 2) * ‖d n‖ :=
        (div_le_iff₀ hdn_pos).mp hn
      have hHess_bd : μ * ‖d n‖ ≤ ‖Hess xStar (d n)‖ := by
        have h1 : μ * ‖d n‖ ^ 2 ≤ ⟪Hess xStar (d n), d n⟫_ℝ := hHess_sc.2 (d n)
        have h2 : ⟪Hess xStar (d n), d n⟫_ℝ ≤ ‖Hess xStar (d n)‖ * ‖d n‖ :=
          real_inner_le_norm _ _
        nlinarith [mul_le_mul_of_nonneg_right (le_refl (‖d n‖)) hdn_pos.le]
      have htri : ‖Hess xStar (d n)‖ ≤ ‖g (x n)‖ + ‖(B n - Hess xStar) (d n)‖ := by
        have heq : Hess xStar (d n) = -g (x n) - (B n - Hess xStar) (d n) := by
          rw [sub_apply, (hstep_info n).2.2.1]
          abel
        calc ‖Hess xStar (d n)‖
            = ‖-g (x n) - (B n - Hess xStar) (d n)‖ := by rw [heq]
          _ ≤ ‖-g (x n)‖ + ‖(B n - Hess xStar) (d n)‖ := norm_sub_le _ _
          _ = ‖g (x n)‖ + ‖(B n - Hess xStar) (d n)‖ := by rw [norm_neg]
      have hmu_le : (μ / 2) * ‖d n‖ ≤ ‖g (x n)‖ := by linarith
      rw [mul_comm]
      have hdiv := div_le_div_of_nonneg_right hmu_le (half_pos hμ).le
      have h1 : (μ / 2) * ‖d n‖ / (μ / 2) = ‖d n‖ := by field_simp [hμ.ne']
      have h2 : ‖g (x n)‖ / (μ / 2) = ‖g (x n)‖ * (2 / μ) := by ring
      linarith
    let eps := min (μ * (1 / 2 - c₁)) (c₂ * μ)
    have heps_pos : 0 < eps :=
      lt_min (mul_pos hμ (sub_pos.mpr hc₁_half)) (mul_pos (hc₁.trans hc₁₂) hμ)
    have herr_lim : Tendsto (fun n ↦ ‖(B n - Hess xStar) (d n)‖ / ‖d n‖ +
        M_H * (‖x n - xStar‖ + ‖d n‖)) atTop (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hx_lim
      have h2 := tendsto_zero_iff_norm_tendsto_zero.mp hd_lim
      simpa using hdm_d.add ((h1.add h2).const_mul M_H)
    have hev_small : ∀ᶠ n in atTop,
        ‖(B n - Hess xStar) (d n)‖ / ‖d n‖ + M_H * (‖x n - xStar‖ + ‖d n‖) ≤ eps :=
      herr_lim (Iic_mem_nhds heps_pos)
    have hev_unit : ∀ᶠ n in atTop, η n = 1 := by
      refine hev_small.mono fun n hn ↦ ?_
      have hd0 : d n ≠ 0 := by
        intro hz
        have h0 : B n 0 = -g (x n) := hz ▸ (hstep_info n).2.2.1
        rw [map_zero] at h0
        exact hzero n (neg_eq_zero.mp h0.symm)
      have hdn_pos : 0 < ‖d n‖ := norm_pos_iff.mpr hd0
      let rem := (g (x n + d n) - g (x n)) - Hess xStar (d n)
      have hrem_bd : ‖rem‖ ≤ M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ := by
        have h1 := grad_diff_sub_hess_le_of_lipschitz (xStar := xStar) hM_H hHess hHess_lip
          (x n + d n) (x n)
        rw [add_sub_cancel_left] at h1
        have hmax : max ‖x n + d n - xStar‖ ‖x n - xStar‖ ≤ ‖x n - xStar‖ + ‖d n‖ := by
          refine max_le ?_ (le_add_of_nonneg_right (norm_nonneg _))
          calc ‖x n + d n - xStar‖ = ‖(x n - xStar) + d n‖ := by abel_nf
            _ ≤ ‖x n - xStar‖ + ‖d n‖ := norm_add_le _ _
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hM_H) hdn_pos.le)
      have hrem_in : |⟪rem, d n⟫_ℝ| ≤ M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by
        calc |⟪rem, d n⟫_ℝ| ≤ ‖rem‖ * ‖d n‖ := abs_real_inner_le_norm _ _
          _ ≤ (M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖) * ‖d n‖ :=
              mul_le_mul_of_nonneg_right hrem_bd hdn_pos.le
          _ = M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by ring
      have htaylor : f (x n + d n) - f (x n) - ⟪g (x n), d n⟫_ℝ -
          (1 / 2 : ℝ) * ⟪Hess xStar (d n), d n⟫_ℝ ≤
          M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by
        let φ : ℝ → ℝ := fun t ↦ f (x n + t • d n) - f (x n) -
          t * ⟪g (x n), d n⟫_ℝ - (t ^ 2 / 2) * ⟪Hess xStar (d n), d n⟫_ℝ
        have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt φ (⟪g (x n + t • d n) - g (x n) - t • Hess xStar (d n), d n⟫_ℝ)
              (Icc 0 1) t := by
          intro t _
          have hd_t : HasDerivAt (fun s : ℝ ↦ x n + s • d n) (d n) t := by
            simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (d n)).const_add (x n)
          have h1 : HasDerivAt (fun s : ℝ ↦ f (x n + s • d n)) ⟪g (x n + t • d n), d n⟫_ℝ t := by
            simpa only [Function.comp_def, innerSL_apply_apply] using
              (hf (x n + t • d n)).comp_hasDerivAt t hd_t
          have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g (x n), d n⟫_ℝ) ⟪g (x n), d n⟫_ℝ t := by
            simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪g (x n), d n⟫_ℝ
          have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪Hess xStar (d n), d n⟫_ℝ)
              (t * ⟪Hess xStar (d n), d n⟫_ℝ) t := by
            have hp := ((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪Hess xStar (d n), d n⟫_ℝ
            exact hp.congr_deriv (by simp)
          have hcomb := ((h1.sub (hasDerivAt_const t (f (x n)))).sub h2).sub h3
          refine (hcomb.congr_deriv ?_).hasDerivWithinAt
          rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
          ring
        have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖⟪g (x n + t • d n) - g (x n) - t • Hess xStar (d n), d n⟫_ℝ‖ ≤
              M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by
          intro t ⟨ht0, ht1⟩
          have hg_t := grad_diff_sub_hess_le_of_lipschitz (xStar := xStar) hM_H hHess hHess_lip
            (x n + t • d n) (x n)
          rw [add_sub_cancel_left, map_smul] at hg_t
          have hmax : max ‖x n + t • d n - xStar‖ ‖x n - xStar‖ ≤ ‖x n - xStar‖ + ‖d n‖ := by
            refine max_le ?_ (le_add_of_nonneg_right (norm_nonneg _))
            calc ‖x n + t • d n - xStar‖ = ‖(x n - xStar) + t • d n‖ := by abel_nf
              _ ≤ ‖x n - xStar‖ + ‖t • d n‖ := norm_add_le _ _
              _ = ‖x n - xStar‖ + t * ‖d n‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
              _ ≤ ‖x n - xStar‖ + 1 * ‖d n‖ := by gcongr
              _ = ‖x n - xStar‖ + ‖d n‖ := by ring
          have hnorm_t : ‖t • d n‖ ≤ ‖d n‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht0]
            exact mul_le_of_le_one_left hdn_pos.le ht1
          have herr_t : ‖g (x n + t • d n) - g (x n) - t • Hess xStar (d n)‖ ≤
              M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ := by
            refine hg_t.trans ?_
            refine mul_le_mul (mul_le_mul_of_nonneg_left hmax hM_H) hnorm_t (norm_nonneg _) ?_
            exact mul_nonneg hM_H (add_nonneg (norm_nonneg _) (norm_nonneg _))
          calc ‖⟪g (x n + t • d n) - g (x n) - t • Hess xStar (d n), d n⟫_ℝ‖
              = |⟪g (x n + t • d n) - g (x n) - t • Hess xStar (d n), d n⟫_ℝ| := Real.norm_eq_abs _
            _ ≤ ‖g (x n + t • d n) - g (x n) - t • Hess xStar (d n)‖ * ‖d n‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ (M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖) * ‖d n‖ :=
                mul_le_mul_of_nonneg_right herr_t hdn_pos.le
            _ = M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by ring
        have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          hφ_deriv hφ_bd (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
        have hφ0 : φ 0 = 0 := by simp [φ]
        have hφ1 : φ 1 = f (x n + d n) - f (x n) - ⟪g (x n), d n⟫_ℝ -
            (1 / 2 : ℝ) * ⟪Hess xStar (d n), d n⟫_ℝ := by
          simp [φ]
        rw [hφ0, hφ1, zero_sub, norm_neg, zero_sub, norm_neg, Real.norm_eq_abs, norm_one,
          mul_one] at hmv
        exact (le_abs_self _).trans hmv
      have hdm_in : |⟪(B n - Hess xStar) (d n), d n⟫_ℝ| ≤
          (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 := by
        calc |⟪(B n - Hess xStar) (d n), d n⟫_ℝ|
            ≤ ‖(B n - Hess xStar) (d n)‖ * ‖d n‖ := abs_real_inner_le_norm _ _
          _ = (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 := by field_simp [hdn_pos.ne']
      have hg_eq : ⟪g (x n), d n⟫_ℝ =
          -⟪Hess xStar (d n), d n⟫_ℝ - ⟪(B n - Hess xStar) (d n), d n⟫_ℝ := by
        rw [sub_apply, inner_sub_left, (hstep_info n).2.2.1, inner_neg_left]
        ring
      have hHess_coer : μ * ‖d n‖ ^ 2 ≤ ⟪Hess xStar (d n), d n⟫_ℝ := hHess_sc.2 (d n)
      have harm1 : f (x n + d n) ≤ f (x n) + c₁ * ⟪g (x n), d n⟫_ℝ := by
        have h_eq1 : -(1 / 2 - c₁) * ⟪Hess xStar (d n), d n⟫_ℝ -
            (1 - c₁) * ⟪(B n - Hess xStar) (d n), d n⟫_ℝ =
            (1 - c₁) * ⟪g (x n), d n⟫_ℝ + (1 / 2 : ℝ) * ⟪Hess xStar (d n), d n⟫_ℝ := by
          rw [hg_eq]; ring
        have hdiff : f (x n + d n) - (f (x n) + c₁ * ⟪g (x n), d n⟫_ℝ) ≤
            (-(1 / 2 - c₁) * ⟪Hess xStar (d n), d n⟫_ℝ -
              (1 - c₁) * ⟪(B n - Hess xStar) (d n), d n⟫_ℝ) +
              M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by
          linarith [htaylor, h_eq1]
        have h1 : -(1 / 2 - c₁) * ⟪Hess xStar (d n), d n⟫_ℝ ≤
            -(1 / 2 - c₁) * (μ * ‖d n‖ ^ 2) := by
          nlinarith [sub_pos.mpr hc₁_half]
        have h2 : -(1 - c₁) * ⟪(B n - Hess xStar) (d n), d n⟫_ℝ ≤
            (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 := by
          have h1mc₁ : 0 ≤ 1 - c₁ := by linarith
          have h1mc₁_le1 : 1 - c₁ ≤ 1 := by linarith
          have habs : -⟪(B n - Hess xStar) (d n), d n⟫_ℝ ≤
              (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 := by
            linarith [(abs_le.mp hdm_in).1]
          have hmul1 : (1 - c₁) * (-⟪(B n - Hess xStar) (d n), d n⟫_ℝ) ≤
              (1 - c₁) * ((‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left habs h1mc₁
          have hmul2 : (1 - c₁) * ((‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2) ≤
              (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 :=
            mul_le_of_le_one_left (by positivity) h1mc₁_le1
          linarith
        have h3 : -(1 / 2 - c₁) * (μ * ‖d n‖ ^ 2) +
            (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 +
            M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 ≤ 0 := by
          have heps1 : eps ≤ μ * (1 / 2 - c₁) := min_le_left _ _
          have hcoeff : -(1 / 2 - c₁) * μ + (‖(B n - Hess xStar) (d n)‖ / ‖d n‖ +
              M_H * (‖x n - xStar‖ + ‖d n‖)) ≤ 0 := by linarith
          have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖d n‖)
          linarith
        linarith
      have hcurv1 : c₂ * ⟪g (x n), d n⟫_ℝ ≤ ⟪g (x n + d n), d n⟫_ℝ := by
        have hid : ⟪g (x n + d n), d n⟫_ℝ - c₂ * ⟪g (x n), d n⟫_ℝ =
            c₂ * ⟪Hess xStar (d n), d n⟫_ℝ -
              (1 - c₂) * ⟪(B n - Hess xStar) (d n), d n⟫_ℝ + ⟪rem, d n⟫_ℝ := by
          have hrem_id : ⟪g (x n + d n), d n⟫_ℝ =
              ⟪g (x n), d n⟫_ℝ + ⟪Hess xStar (d n), d n⟫_ℝ + ⟪rem, d n⟫_ℝ := by
            dsimp only [rem]
            rw [inner_sub_left, inner_sub_left]
            ring
          rw [hrem_id, hg_eq]
          ring
        have h1 : c₂ * (μ * ‖d n‖ ^ 2) ≤ c₂ * ⟪Hess xStar (d n), d n⟫_ℝ := by
          nlinarith [hc₁.trans hc₁₂]
        have h2 : -(1 - c₂) * ⟪(B n - Hess xStar) (d n), d n⟫_ℝ ≥
            -(‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 := by
          have h1mc₂ : 0 ≤ 1 - c₂ := by linarith
          have h1mc₂_le1 : 1 - c₂ ≤ 1 := by linarith
          have hmul1 : (1 - c₂) * ⟪(B n - Hess xStar) (d n), d n⟫_ℝ ≤
              (1 - c₂) * ((‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_le.mp hdm_in).2 h1mc₂
          have hmul2 : (1 - c₂) * ((‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2) ≤
              (‖(B n - Hess xStar) (d n)‖ / ‖d n‖) * ‖d n‖ ^ 2 :=
            mul_le_of_le_one_left (by positivity) h1mc₂_le1
          linarith
        have h3 : ⟪rem, d n⟫_ℝ ≥ -M_H * (‖x n - xStar‖ + ‖d n‖) * ‖d n‖ ^ 2 := by
          linarith [(abs_le.mp hrem_in).1]
        have heps2 : eps ≤ c₂ * μ := min_le_right _ _
        have hcoeff : 0 ≤ c₂ * μ - (‖(B n - Hess xStar) (d n)‖ / ‖d n‖ +
            M_H * (‖x n - xStar‖ + ‖d n‖)) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖d n‖)
        linarith
      dsimp only [η, d]
      dsimp only [d] at harm1 hcurv1
      unfold bfgsStepEta wolfeStepSize
      have hgn0 : g (x n) ≠ 0 := hzero n
      split_ifs with h1 h2 _h3
      · exact absurd h1 hgn0
      · rfl
      · exact absurd ⟨harm1, hcurv1⟩ h2
      · rfl
    refine ⟨hev_unit, ?_⟩
    rw [eventually_atTop] at hev_unit
    obtain ⟨N, hN_unit⟩ := hev_unit
    let x' : ℕ → H := fun k ↦ x (k + N)
    let B' : ℕ → H →L[ℝ] H := fun k ↦ B (k + N)
    let s' : ℕ → H := fun k ↦ s (k + N)
    have hbound : ∀ v : H, μ * ‖v‖ ≤ ‖Hess xStar v‖ := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have h1 : μ * ‖v‖ ^ 2 ≤ ⟪Hess xStar v, v⟫_ℝ := hHess_sc.2 v
        have h2 : ⟪Hess xStar v, v⟫_ℝ ≤ ‖Hess xStar v‖ * ‖v‖ := real_inner_le_norm _ _
        nlinarith
    have hstep' : ∀ k : ℕ, x' (k + 1) = x' k + s' k := fun k ↦ by
      dsimp only [x', s', s, η, d, x, B]
      rw [show k + 1 + N = (k + N) + 1 by omega]
      rfl
    have hqn' : ∀ k : ℕ, B' k (s' k) = -g (x' k) := fun k ↦ by
      change (B (k + N)) (η (k + N) • d (k + N)) = -g (x (k + N))
      rw [hN_unit (k + N) (Nat.le_add_left N k), one_smul]
      exact (hstep_info (k + N)).2.2.1
    have hx_lim' : Tendsto x' atTop (𝓝 xStar) :=
      (tendsto_add_atTop_iff_nat N).mpr hx_lim
    have hdm' : Tendsto (fun k ↦ ‖(B' k - Hess xStar) (s' k)‖ / ‖s' k‖) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mpr hdm
    have hsup := dennisMore_superlinear_convergence hμ hbound hstep' hqn' hg0 (hHess xStar)
      hx_lim' hdm'
    rw [← tendsto_add_atTop_iff_nat N]
    refine hsup.congr fun k ↦ ?_
    dsimp only [x']
    rw [show k + 1 + N = k + N + 1 by omega]

end BFGSSuperlinear

end OptimizationDynamics
