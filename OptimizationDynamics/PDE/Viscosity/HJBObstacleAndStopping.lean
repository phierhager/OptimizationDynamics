/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.MultidimHomogenization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure

/-!
# Hamilton–Jacobi Obstacle Problems & Optimal Stopping

This module formalizes viscosity solutions of stationary discounted **Hamilton–Jacobi obstacle
problems** (variational inequalities) `max(u - g, λ u + H(x, Du)) = 0` on `ℝ^d` for arbitrary
`d : ℕ`, including:

* **Stability** under uniform convergence on compacts (`obstacle_stability_uniform`).
* **Free-boundary complementarity** (`obstacle_le_everywhere`, `continuation_is_viscSol`,
  `classical_isObstacleViscSol`) and the lower-obstacle negation equivalence
  (`isLowerObstacleViscSol_iff_neg`).
* **Unconditional doubling-of-variables comparison and uniqueness** (`obstacle_comparison`,
  `obstacle_uniqueness`) for arbitrary bounded continuous viscosity solutions (**zero** Lipschitz
  assumption on `u, v`), plus the penalized equation comparison (`penalized_comparison`).
* **Penalization method with sharp `O(ε)` uniform rate** (`obstacle_le_penalized`,
  `penalized_mono`, `penalized_le_obstacle_add_eps`, `obstacle_penalty_rate`,
  `obstacle_penalty_tendstoUniformly`) for `λ u_ε + H(x, Du_ε) + ε⁻¹ max(u_ε - g, 0) = 0`.
* **Optimal stopping DPP and unique obstacle verification** (`stopValue_dpp`,
  `stopValue_isObstacleViscSol`, `optimal_stopping_is_unique_obstacle_sol`).

## References

* [bardi1997], Chapter VIII, §1–2 (optimal stopping and HJ obstacle equations).
* [crandallishii1992], Section 3 (doubling of variables for degenerate elliptic equations).
* [evans2010], §10.2 (viscosity solutions and comparison).
-/

@[expose] public section

set_option linter.style.longFile 1900

namespace OptimizationDynamics.PDE.Viscosity.Obstacle

open Set Filter Topology MeasureTheory
open OptimizationDynamics.PDE.HamiltonJacobi

variable {d : ℕ}

/-! ## Section 1: Obstacle Viscosity Solutions, Stability & Free-Boundary Complementarity -/

/-- The upper-obstacle Hamilton–Jacobi operator `max(r - g x, λ r + H x q)`.
Solutions satisfy `u ≤ g` everywhere and `λ u + H(x, Du) = 0` on the continuation region
`{x | u x < g x}` (corresponding to infimum optimal stopping). -/
def obstacleOp (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (r : ℝ) (q : Fin d → ℝ) : ℝ :=
  max (r - g x) (lam * r + H x q)

/-- The lower-obstacle operator `min(r - g x, λ r + H x q)` (corresponding to supremum
optimal stopping). -/
def lowerObstacleOp (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (r : ℝ) (q : Fin d → ℝ) : ℝ :=
  min (r - g x) (lam * r + H x q)

/-- Viscosity subsolution of the upper-obstacle equation `max(u - g, λ u + H(x, Du)) = 0`. -/
def IsObstacleSubsol (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ) : Prop :=
  IsViscSub (obstacleOp lam H g) u

/-- Viscosity supersolution of the upper-obstacle equation `max(u - g, λ u + H(x, Du)) = 0`. -/
def IsObstacleSupersol (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ) : Prop :=
  IsViscSuper (obstacleOp lam H g) u

/-- Continuous viscosity solution of the upper-obstacle equation. -/
def IsObstacleViscSol (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ) : Prop :=
  IsViscSol (obstacleOp lam H g) u

/-- Continuous viscosity solution of the lower-obstacle equation
`min(u - g, λ u + H(x, Du)) = 0`. -/
def IsLowerObstacleViscSol (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ) : Prop :=
  IsViscSol (lowerObstacleOp lam H g) u

/-- **Exact negation duality** between lower-obstacle (`min`) and upper-obstacle (`max`)
viscosity solutions: `u` solves `min(u - g, λ u + H(x, Du)) = 0` iff `-u` solves
`max((-u) - (-g), λ (-u) + (-H(x, -D(-u)))) = 0`. -/
theorem isLowerObstacleViscSol_iff_neg (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (g u : (Fin d → ℝ) → ℝ) :
    IsLowerObstacleViscSol lam H g u ↔
      IsObstacleViscSol lam (fun x p ↦ -H x (-p)) (fun x ↦ -g x) (fun x ↦ -u x) := by
  have hmax_eq : ∀ a b : ℝ, -min a b = max (-a) (-b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
  constructor
  · rintro ⟨hc, hsub, hsup⟩
    refine ⟨hc.neg, fun x₀ φ q hφ hmax ↦ ?_, fun x₀ φ q hφ hmin ↦ ?_⟩
    · have hmin' : IsLocalMin (fun x ↦ u x - (-φ x)) x₀ := by
        filter_upwards [hmax] with x hx
        change -u x - φ x ≤ -u x₀ - φ x₀ at hx
        change u x₀ - -φ x₀ ≤ u x - -φ x; linarith
      have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
        hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
      have h0 := hsup x₀ (fun x ↦ -φ x) (-q) hφ' hmin'
      dsimp only [lowerObstacleOp, obstacleOp] at h0 ⊢
      have hneg := neg_le_neg h0; rw [hmax_eq, neg_zero] at hneg
      have heq1 : -(u x₀ - g x₀) = -u x₀ - -g x₀ := by ring
      have heq2 : -(lam * u x₀ + H x₀ (-q)) = lam * -u x₀ + -H x₀ (-q) := by ring
      rwa [heq1, heq2] at hneg
    · have hmax' : IsLocalMax (fun x ↦ u x - (-φ x)) x₀ := by
        filter_upwards [hmin] with x hx
        change -u x₀ - φ x₀ ≤ -u x - φ x at hx
        change u x - -φ x ≤ u x₀ - -φ x₀; linarith
      have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
        hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
      have h0 := hsub x₀ (fun x ↦ -φ x) (-q) hφ' hmax'
      dsimp only [lowerObstacleOp, obstacleOp] at h0 ⊢
      have hneg := neg_le_neg h0; rw [hmax_eq, neg_zero] at hneg
      have heq1 : -(u x₀ - g x₀) = -u x₀ - -g x₀ := by ring
      have heq2 : -(lam * u x₀ + H x₀ (-q)) = lam * -u x₀ + -H x₀ (-q) := by ring
      rwa [heq1, heq2] at hneg
  · rintro ⟨hc, hsub, hsup⟩
    have hc' : Continuous u := hc.neg.congr fun x ↦ neg_neg (u x)
    refine ⟨hc', fun x₀ φ q hφ hmax ↦ ?_, fun x₀ φ q hφ hmin ↦ ?_⟩
    · have hmin' : IsLocalMin (fun x ↦ -u x - (-φ x)) x₀ := by
        filter_upwards [hmax] with x hx
        change u x - φ x ≤ u x₀ - φ x₀ at hx
        change -u x₀ - -φ x₀ ≤ -u x - -φ x; linarith
      have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
        hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
      have h0 := hsup x₀ (fun x ↦ -φ x) (-q) hφ' hmin'
      dsimp only [lowerObstacleOp, obstacleOp] at h0 ⊢
      simp only [neg_neg] at h0
      have h1 := hmax_eq (u x₀ - g x₀) (lam * u x₀ + H x₀ q)
      have heq1 : -(u x₀ - g x₀) = -u x₀ - -g x₀ := by ring
      have heq2 : -(lam * u x₀ + H x₀ q) = lam * -u x₀ + -H x₀ q := by ring
      rw [heq1, heq2] at h1; linarith
    · have hmax' : IsLocalMax (fun x ↦ -u x - (-φ x)) x₀ := by
        filter_upwards [hmin] with x hx
        change u x₀ - φ x₀ ≤ u x - φ x at hx
        change -u x - -φ x ≤ -u x₀ - -φ x₀; linarith
      have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
        hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
      have h0 := hsub x₀ (fun x ↦ -φ x) (-q) hφ' hmax'
      dsimp only [lowerObstacleOp, obstacleOp] at h0 ⊢
      simp only [neg_neg] at h0
      have h1 := hmax_eq (u x₀ - g x₀) (lam * u x₀ + H x₀ q)
      have heq1 : -(u x₀ - g x₀) = -u x₀ - -g x₀ := by ring
      have heq2 : -(lam * u x₀ + H x₀ q) = lam * -u x₀ + -H x₀ q := by ring
      rw [heq1, heq2] at h1; linarith

/-- **Stability of Obstacle Viscosity Solutions** under uniform convergence on compact sets
(direct corollary of `viscSub_stability_uniform` and `viscSuper_stability_uniform`).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, obstacle stability"
  (relation := adapted)]
theorem obstacle_stability_uniform {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {Hk : ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {g : (Fin d → ℝ) → ℝ} {gk : ℕ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {uk : ℕ → (Fin d → ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H)) (hg_cont : Continuous g)
    (hu_cont : Continuous u) (huk_cont : ∀ k, Continuous (uk k))
    (hsol : ∀ k, IsObstacleViscSol lam (Hk k) (gk k) (uk k))
    (hu_unif : ∀ K : Set (Fin d → ℝ), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uk k x - u x| < ε)
    (hg_unif : ∀ K : Set (Fin d → ℝ), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |gk k x - g x| < ε)
    (hH_unif : ∀ K : Set ((Fin d → ℝ) × (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, |Hk k p.1 p.2 - H p.1 p.2| < ε) :
    IsObstacleViscSol lam H g u := by
  have hF_cont : Continuous
      (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ obstacleOp lam H g p.1 p.2.1 p.2.2) :=
    ((continuous_fst.comp continuous_snd).sub (hg_cont.comp continuous_fst)).max
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).add
        (hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have hF_unif : ∀ K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K,
        |obstacleOp lam (Hk k) (gk k) p.1 p.2.1 p.2.2 - obstacleOp lam H g p.1 p.2.1 p.2.2| < ε :=
    fun K hK ε hε ↦ by
      have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
      have hK2 : IsCompact ((fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ (p.1, p.2.2)) '' K) :=
        hK.image (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      filter_upwards [hg_unif _ hK1 ε hε, hH_unif _ hK2 ε hε] with k hgk hHk p hp
      have hg_d := hgk p.1 ⟨p, hp, rfl⟩
      have hH_d := hHk (p.1, p.2.2) ⟨p, hp, rfl⟩
      have hmax_lip : ∀ a₁ b₁ a₂ b₂ : ℝ, |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| :=
        fun a₁ b₁ a₂ b₂ ↦ abs_le.mpr
          ⟨by rcases le_total a₂ b₂ with h | h
              · rw [max_eq_right h]; linarith [le_max_right a₁ b₁,
                  neg_le_abs (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
              · rw [max_eq_left h]; linarith [le_max_left a₁ b₁,
                  neg_le_abs (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|],
           by rcases le_total a₁ b₁ with h | h
              · rw [max_eq_right h]; linarith [le_max_right a₂ b₂,
                  le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
              · rw [max_eq_left h]; linarith [le_max_left a₂ b₂,
                  le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]⟩
      refine (hmax_lip _ _ _ _).trans_lt (max_lt ?_ ?_)
      · rwa [show p.2.1 - gk k p.1 - (p.2.1 - g p.1) = -(gk k p.1 - g p.1) by ring, abs_neg]
      · rwa [show lam * p.2.1 + Hk k p.1 p.2.2 - (lam * p.2.1 + H p.1 p.2.2) =
          Hk k p.1 p.2.2 - H p.1 p.2.2 by ring]
  exact ⟨hu_cont,
    viscSub_stability_uniform hF_cont hu_cont huk_cont (fun k ↦ (hsol k).2.1) hu_unif hF_unif,
    viscSuper_stability_uniform hF_cont hu_cont huk_cont (fun k ↦ (hsol k).2.2) hu_unif hF_unif⟩

/-- **Pointwise Obstacle Inequality (`u ≤ g` everywhere):**
every continuous viscosity subsolution of `max(u - g, λ u + H(x, Du)) = 0` satisfies
`u x ≤ g x` for **all** `x : Fin d → ℝ` (no boundedness assumption needed).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, obstacle constraint"
  (relation := adapted)]
theorem obstacle_le_everywhere {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u : (Fin d → ℝ) → ℝ}
    (hu_cont : Continuous u) (hg_cont : Continuous g)
    (hsub : IsObstacleSubsol lam H g u) :
    ∀ x : Fin d → ℝ, u x ≤ g x := by
  intro x₀
  by_contra hlt; push Not at hlt
  set gap := (u x₀ - g x₀) / 2
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hopen : IsOpen {x : Fin d → ℝ | g x < u x - gap} :=
    isOpen_lt hg_cont (hu_cont.sub continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀
    (by change g x₀ < u x₀ - gap; dsimp [gap]; linarith)
  let K : Set (Fin d → ℝ) := {x | hjNorm (x - x₀) ≤ r / 2}
  have hK : IsCompact K := isCompact_hjClosedBall x₀ (r / 2)
  have hx₀K : x₀ ∈ K := by change hjNorm (x₀ - x₀) ≤ r / 2; rw [sub_self, hjNorm_zero]; positivity
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu_cont.continuousOn
  let M₀ := max B 0 + |u x₀| + 1
  let α := 4 * M₀ / (r / 2) ^ 2
  have hα : 0 < α := by positivity
  obtain ⟨xstar, hxstarK, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀K⟩
    (hu_cont.sub (continuous_const.mul (continuous_hjNormSq.comp
      (continuous_id.sub continuous_const)))).continuousOn
  have hlt_bdy : hjNorm (xstar - x₀) < r / 2 := by
    refine lt_of_le_of_ne hxstarK fun heq ↦ ?_
    have h1 : u x₀ - α * hjNormSq (x₀ - x₀) ≤ u xstar - α * hjNormSq (xstar - x₀) := hmax hx₀K
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
    rw [← hjNorm_sq, heq] at h1
    have h2 : u xstar ≤ max B 0 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB xstar hxstarK).trans (le_max_left _ _))
    have h3 : α * (r / 2) ^ 2 = 4 * M₀ := by
      dsimp [α]; field_simp [(by positivity : (r / 2) ^ 2 ≠ 0)]
    have h4 : -|u x₀| ≤ u x₀ := neg_abs_le _
    have hM0_nn : 0 ≤ max B 0 := le_max_right _ _
    have hux0_nn : 0 ≤ |u x₀| := abs_nonneg _
    dsimp only [M₀] at h3; linarith only [h1, h2, h3, h4, hM0_nn, hux0_nn]
  have hloc : IsLocalMax (fun x ↦ u x - α * hjNormSq (x - x₀)) xstar :=
    Filter.eventually_of_mem (hjNorm_sub_lt_of_norm_lt hlt_bdy) fun x hx ↦
      hmax (show hjNorm (x - x₀) ≤ r / 2 from le_of_lt hx)
  have hfd : HasFDerivAt (fun x ↦ α * hjNormSq (x - x₀)) (dotCLM ((2 * α) • (xstar - x₀))) xstar :=
    ((hasFDerivAt_hjNormSq_sub x₀ xstar).const_mul α).congr_fderiv
      (by ext w; simp only [smul_apply, smul_eq_mul, dotCLM_apply, Pi.smul_apply,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hres := hsub xstar _ ((2 * α) • (xstar - x₀)) hfd hloc
  have hle_g : u xstar ≤ g xstar := by
    have := (max_le_iff.mp hres).1; linarith
  have hx_in : xstar ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((norm_le_hjNorm _).trans_lt hlt_bdy).trans (by linarith)
  have hgt_g : g xstar < u xstar - gap := hball hx_in
  linarith

/-- **Free-Boundary Complementarity:**
on the open continuation region `{x | u x < g x}`, every obstacle viscosity solution is a
genuine viscosity solution of `λ u + H(x, Du) = 0`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, continuation region"
  (relation := adapted)]
theorem continuation_is_viscSol {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u : (Fin d → ℝ) → ℝ}
    (hsol : IsObstacleViscSol lam H g u) :
    (∀ x₀, u x₀ < g x₀ → ∀ φ q, HasFDerivAt φ (dotCLM q) x₀ →
      IsLocalMax (fun x ↦ u x - φ x) x₀ → lam * u x₀ + H x₀ q ≤ 0) ∧
    (∀ x₀, u x₀ < g x₀ → ∀ φ q, HasFDerivAt φ (dotCLM q) x₀ →
      IsLocalMin (fun x ↦ u x - φ x) x₀ → 0 ≤ lam * u x₀ + H x₀ q) := by
  refine ⟨fun x₀ _ φ q hφ hmax ↦ ?_, fun x₀ hx₀ φ q hφ hmin ↦ ?_⟩
  · exact (le_max_right _ _).trans (hsol.2.1 x₀ φ q hφ hmax)
  · have h0 := hsol.2.2 x₀ φ q hφ hmin
    dsimp only [obstacleOp] at h0
    rcases le_max_iff.mp h0 with h1 | h2
    · linarith
    · exact h2

/-- A `C¹` function satisfying `u ≤ g`, `λ u + H(x, Du) ≤ 0` everywhere, and
`λ u + H(x, Du) = 0` on `{x | u x < g x}` is an `IsObstacleViscSol`. -/
theorem classical_isObstacleViscSol {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u : (Fin d → ℝ) → ℝ}
    {du : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu_fd : ∀ x, HasFDerivAt u (dotCLM (du x)) x)
    (hle_g : ∀ x, u x ≤ g x)
    (hsub : ∀ x, lam * u x + H x (du x) ≤ 0)
    (hcont_eq : ∀ x, u x < g x → lam * u x + H x (du x) = 0) :
    IsObstacleViscSol lam H g u := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_fd x).continuousAt
  have hgrad_eq : ∀ {x₀ : Fin d → ℝ} {q : Fin d → ℝ},
      dotCLM (du x₀) - dotCLM q = 0 → du x₀ = q := fun hzero ↦ by
    funext i
    have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
    rw [sub_apply, zero_apply, dotCLM_apply, dotCLM_apply] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    linarith
  refine ⟨hu_cont, fun x₀ φ q hφ hmax ↦ ?_, fun x₀ φ q hφ hmin ↦ ?_⟩
  · rw [← hgrad_eq (IsLocalMax.hasFDerivAt_eq_zero hmax ((hu_fd x₀).sub hφ))]
    exact max_le (by linarith [hle_g x₀]) (hsub x₀)
  · rw [← hgrad_eq (IsLocalMin.hasFDerivAt_eq_zero hmin ((hu_fd x₀).sub hφ))]
    dsimp only [obstacleOp]
    rcases lt_or_eq_of_le (hle_g x₀) with hlt | heq
    · exact le_max_of_le_right (hcont_eq x₀ hlt).ge
    · exact le_max_of_le_left (by linarith)

/-! ## Section 2: Doubling-of-Variables Comparison & Uniqueness (Obstacle & Penalized) -/

/-- The unconstrained penalized Hamilton–Jacobi operator
`λ r + H(x, q) + ε⁻¹ * max(r - g x, 0)`. -/
noncomputable def penalizedOp (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (ε : ℝ) (x : Fin d → ℝ) (r : ℝ) (q : Fin d → ℝ) : ℝ :=
  lam * r + H x q + ε⁻¹ * max (r - g x) 0

/-- **Unified Doubling-of-Variables Comparison Principle** for any monotone obstacle-like
operator `Φ_pen : (Fin d → ℝ) → ℝ → ℝ` with uniform modulus in `x`:
if `u` is a bounded continuous subsolution and `v` is a bounded continuous supersolution
of `max(u - g, λ u + H(x, Du)) = 0` on `ℝ^d`, then **`∀ x, u x ≤ v x`** — with **zero**
Lipschitz assumption on `u` or `v`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, obstacle comparison"
  (relation := adapted)]
theorem obstacle_comparison {lam L_x L_p M_u : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u v : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hg_uc : UniformContinuous g)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_bdd : ∀ x, |u x| ≤ M_u) (hv_bdd : ∀ x, |v x| ≤ M_u)
    (hsub : IsObstacleSubsol lam H g u) (hsup : IsObstacleSupersol lam H g v) :
    ∀ x : Fin d → ℝ, u x ≤ v x := by
  intro x_eval
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  -- Choose `β > 0` small enough for the single-peak penalty `-β * hjNormSq x`.
  let C_β := 2 * L_p * Real.sqrt (4 * M_u + 1) / lam + 1
  have hCβ : 0 < C_β := by positivity
  let β := min (τ / (2 * (hjNormSq x_eval + 1))) ((τ / (4 * C_β)) ^ 2)
  have hβ : 0 < β := by have := hjNormSq_nonneg x_eval; positivity
  have hβ_x : β * hjNormSq x_eval ≤ τ / 2 := by
    have h1 : β ≤ τ / (2 * (hjNormSq x_eval + 1)) := min_le_left _ _
    have hmul := (le_div_iff₀ (by have := hjNormSq_nonneg x_eval; positivity :
      0 < 2 * (hjNormSq x_eval + 1))).mp h1
    have h2 : β * hjNormSq x_eval ≤ β * (hjNormSq x_eval + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith only [hmul, h2]
  have hβ_err : 2 * L_p * β * Real.sqrt (4 * M_u / β) / lam ≤ τ / 4 := by
    have hrt : β * Real.sqrt (4 * M_u / β) ≤ Real.sqrt β * Real.sqrt (4 * M_u + 1) := by
      have hsq : (β * Real.sqrt (4 * M_u / β)) ^ 2 ≤
          (Real.sqrt β * Real.sqrt (4 * M_u + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hβ.le,
          Real.sq_sqrt (by positivity)]
        have : β ^ 2 * (4 * M_u / β) = β * (4 * M_u) := by field_simp [hβ.ne']
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
    have hrt_β : Real.sqrt β ≤ τ / (4 * C_β) := by
      have h1 := Real.sqrt_le_sqrt
        (min_le_right (τ / (2 * (hjNormSq x_eval + 1))) ((τ / (4 * C_β)) ^ 2))
      rwa [Real.sqrt_sq (by positivity)] at h1
    have h1 : 2 * L_p * β * Real.sqrt (4 * M_u / β) / lam ≤
        (2 * L_p * Real.sqrt (4 * M_u + 1) / lam) * Real.sqrt β := by
      rw [show 2 * L_p * β * Real.sqrt (4 * M_u / β) / lam =
          (2 * L_p / lam) * (β * Real.sqrt (4 * M_u / β)) by ring,
        show 2 * L_p * Real.sqrt (4 * M_u + 1) / lam * Real.sqrt β =
          (2 * L_p / lam) * (Real.sqrt β * Real.sqrt (4 * M_u + 1)) by ring]
      exact mul_le_mul_of_nonneg_left hrt (by positivity)
    have h2 : (2 * L_p * Real.sqrt (4 * M_u + 1) / lam) * Real.sqrt β ≤ C_β * (τ / (4 * C_β)) :=
      mul_le_mul (by dsimp [C_β]; linarith) hrt_β (Real.sqrt_nonneg _) hCβ.le
    have h3 : C_β * (τ / (4 * C_β)) = τ / 4 := by field_simp [hCβ.ne']
    linarith only [h1, h2, h3]
  -- Compact ball containing all maximizers `x_ε, y_ε` for `ε ∈ (0, 1]`.
  let R := Real.sqrt (4 * M_u / β) + Real.sqrt (8 * M_u) + 2
  have hR : 0 < R := by positivity
  let K_R : Set (Fin d → ℝ) := {x | hjNorm (x - 0) ≤ R}
  have hKR : IsCompact K_R := isCompact_hjClosedBall 0 R
  -- Choose `ε > 0` small enough for uniform continuity of `v` and `g` on `K_R`.
  let δ_err := lam * τ / 8
  have hδe : 0 < δ_err := by positivity
  let s₀ := min (δ_err / (2 * (L_x + 1))) 1
  have hs₀ : 0 < s₀ := by positivity
  obtain ⟨γ_v, hγv, hv_mod⟩ := Metric.uniformContinuousOn_iff.mp
    (hKR.uniformContinuousOn_of_continuous hv_cont.continuousOn)
    (s₀ ^ 2 / 4) (by positivity)
  obtain ⟨γ_g, hγg, hg_mod⟩ := Metric.uniformContinuous_iff.mp hg_uc (τ / 2) (by positivity)
  let γ := min (min γ_v γ_g) (min 1 (δ_err / (2 * (L_x + 1))))
  have hγ : 0 < γ := by positivity
  let ε := min 1 (γ ^ 2 / (4 * M_u + 1))
  have hε : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  -- Maximize `Ψ(x, y) := u x - v y - (1/(2ε)) ‖x - y‖² - β ‖x‖²` globally on `ℝ^d × ℝ^d`.
  let Ψ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
    u p.1 - v p.2 - (1 / (2 * ε)) * hjNormSq (p.1 - p.2) - β * hjNormSq p.1
  have hΨ_cont : Continuous Ψ :=
    (((hu_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd)).sub
      (continuous_const.mul (continuous_hjNormSq.comp (continuous_fst.sub continuous_snd)))).sub
      (continuous_const.mul (continuous_hjNormSq.comp continuous_fst))
  have hKR_prod : IsCompact (K_R ×ˢ K_R) := hKR.prod hKR
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀K, hy₀K⟩, hmax_K⟩ := hKR_prod.exists_isMaxOn
    ⟨(0, 0), ⟨by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le,
              by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le⟩⟩
    hΨ_cont.continuousOn
  have hmax_Ψ : ∀ x y : Fin d → ℝ, Ψ (x, y) ≤ Ψ (x₀, y₀) := fun x y ↦ by
    by_cases hm : hjNorm (x - 0) ≤ R ∧ hjNorm (y - 0) ≤ R
    · exact hmax_K hm
    · have hbig : 4 * M_u < (1 / (2 * ε)) * hjNormSq (x - y) + β * hjNormSq x := by
        simp only [not_and_or, not_le, sub_zero] at hm
        rcases hm with hx | hy
        · have hs : Real.sqrt (4 * M_u / β) < hjNorm x := by
            dsimp [R] at hx; linarith [Real.sqrt_nonneg (8 * M_u)]
          have hsq := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
          have hmul := (div_lt_iff₀ hβ).mp hsq
          have hnn : 0 ≤ (1 / (2 * ε)) * hjNormSq (x - y) :=
            mul_nonneg (by positivity) (hjNormSq_nonneg _)
          linarith only [hmul, hnn]
        · by_cases hxs : Real.sqrt (4 * M_u / β) < hjNorm x
          · have hsq := pow_lt_pow_left₀ hxs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
            have hmul := (div_lt_iff₀ hβ).mp hsq
            have hnn : 0 ≤ (1 / (2 * ε)) * hjNormSq (x - y) :=
              mul_nonneg (by positivity) (hjNormSq_nonneg _)
            linarith only [hmul, hnn]
          · push Not at hxs
            have htri := hjNorm_add_le (y - x) x; rw [sub_add_cancel] at htri
            have hdiff : Real.sqrt (8 * M_u) < hjNorm (x - y) := by
              rw [hjNorm_sub_comm]; dsimp [R] at hy; linarith
            have hsq := pow_lt_pow_left₀ hdiff (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
            have hge : 1 / 2 ≤ 1 / (2 * ε) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            have h1 : 4 * M_u < (1 / (2 * ε)) * hjNormSq (x - y) := by
              have hm1 := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 1 / (2 * ε))
              have hm2 := mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ 8 * M_u)
              linarith only [hm1, hm2]
            linarith only [h1, mul_nonneg hβ.le (hjNormSq_nonneg x)]
      have hlt0 : Ψ (x, y) ≤ Ψ (0, 0) := by
        dsimp only [Ψ]; simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero]
        linarith [(abs_le.mp (hu_bdd x)).2, (abs_le.mp (hv_bdd y)).1,
          (abs_le.mp (hu_bdd 0)).1, (abs_le.mp (hv_bdd 0)).2]
      exact hlt0.trans (hmax_K
        ⟨by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le,
         by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le⟩)
  -- Key estimates at `(x₀, y₀)`:
  have hβ_x₀ : hjNormSq x₀ ≤ 4 * M_u / β := by
    have h1 := hmax_Ψ 0 0; dsimp only [Ψ] at h1
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
    rw [le_div_iff₀ hβ]
    linarith [(abs_le.mp (hu_bdd x₀)).2, (abs_le.mp (hv_bdd y₀)).1,
      (abs_le.mp (hu_bdd 0)).1, (abs_le.mp (hv_bdd 0)).2,
      mul_nonneg (by positivity : 0 ≤ 1 / (2 * ε)) (hjNormSq_nonneg (x₀ - y₀))]
  have hxy_sq_v : (1 / (2 * ε)) * hjNormSq (x₀ - y₀) ≤ v x₀ - v y₀ := by
    have h1 := hmax_Ψ x₀ x₀; dsimp only [Ψ] at h1
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
    linarith only [h1]
  have hxy_lt_γ : dist x₀ y₀ < γ := by
    have h1 : hjNormSq (x₀ - y₀) ≤ 4 * M_u * ε := by
      have hv_bd : v x₀ - v y₀ ≤ 2 * M_u := by
        linarith [(abs_le.mp (hv_bdd x₀)).2, (abs_le.mp (hv_bdd y₀)).1]
      have hmul := mul_le_mul_of_nonneg_left (hxy_sq_v.trans hv_bd) (by positivity : 0 ≤ 2 * ε)
      have hcan : 2 * ε * ((1 / (2 * ε)) * hjNormSq (x₀ - y₀)) = hjNormSq (x₀ - y₀) := by
        field_simp [hε.ne']
      linarith only [hmul, hcan]
    have hε_le : ε ≤ γ ^ 2 / (4 * M_u + 1) := min_le_right _ _
    have h2 : hjNormSq (x₀ - y₀) < γ ^ 2 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 4 * M_u + 1)).mp hε_le
      nlinarith only [h1, hmul, hε, hMu, sq_pos_of_pos hγ]
    rw [dist_eq_norm]
    have h3 : hjNorm (x₀ - y₀) ^ 2 < γ ^ 2 := by rwa [hjNorm_sq]
    have h4 : hjNorm (x₀ - y₀) < γ := by nlinarith [hjNorm_nonneg (x₀ - y₀), hγ]
    exact (norm_le_hjNorm _).trans_lt h4
  have hxy_sq_small : hjNormSq (x₀ - y₀) / ε < s₀ ^ 2 / 2 := by
    have hv_lt : |v x₀ - v y₀| < s₀ ^ 2 / 4 := by
      simpa only [Real.dist_eq] using
        hv_mod x₀ hx₀K y₀ hy₀K (hxy_lt_γ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 : (1 / (2 * ε)) * hjNormSq (x₀ - y₀) < s₀ ^ 2 / 4 :=
      hxy_sq_v.trans_lt (abs_lt.mp hv_lt).2
    have h2 := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 2)
    have hcan : 2 * ((1 / (2 * ε)) * hjNormSq (x₀ - y₀)) = hjNormSq (x₀ - y₀) / ε := by
      field_simp [hε.ne']
    linarith only [h2, hcan]
  -- Apply obstacle subsolution at `x₀` and supersolution at `y₀`!
  set py := (1 / ε) • (x₀ - y₀)
  set px := py + (2 * β) • x₀
  have hφ_x : HasFDerivAt
      (fun x ↦ v y₀ + (1 / (2 * ε)) * hjNormSq (x - y₀) + β * hjNormSq x) (dotCLM px) x₀ := by
    refine (((hasFDerivAt_const (𝕜 := ℝ) (v y₀) x₀).add
      ((hasFDerivAt_hjNormSq_sub y₀ x₀).const_mul (1 / (2 * ε)))).add
      ((hasFDerivAt_hjNormSq x₀).const_mul β)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, px, py,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε.ne']
  have hφ_y : HasFDerivAt
      (fun y ↦ u x₀ - (1 / (2 * ε)) * hjNormSq (x₀ - y) - β * hjNormSq x₀) (dotCLM py) y₀ := by
    have heq : (fun y : Fin d → ℝ ↦ u x₀ - (1 / (2 * ε)) * hjNormSq (x₀ - y) - β * hjNormSq x₀) =
        fun y ↦ u x₀ - (1 / (2 * ε)) * hjNormSq (y - x₀) - β * hjNormSq x₀ :=
      funext fun y ↦ by rw [hjNormSq_sub_comm x₀ y]
    rw [heq]
    refine (((hasFDerivAt_const (𝕜 := ℝ) (u x₀) y₀).sub
      ((hasFDerivAt_hjNormSq_sub x₀ y₀).const_mul (1 / (2 * ε)))).sub
      (hasFDerivAt_const (𝕜 := ℝ) (β * hjNormSq x₀) y₀)).congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, smul_eq_mul, dotCLM_apply, py,
      Pi.sub_apply, Pi.smul_apply, Finset.mul_sum]
    simp only [zero_apply, zero_sub, sub_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε.ne']; ring
  have hsub_at := hsub x₀ _ px hφ_x (Filter.Eventually.of_forall fun x ↦ by
    have h1 := hmax_Ψ x y₀; dsimp only [Ψ] at h1
    change u x - _ ≤ u x₀ - _; linarith only [h1])
  have hsup_at := hsup y₀ _ py hφ_y (Filter.Eventually.of_forall fun y ↦ by
    have h1 := hmax_Ψ x₀ y; dsimp only [Ψ] at h1
    change v y₀ - _ ≤ v y - _; linarith only [h1])
  dsimp only [obstacleOp] at hsub_at hsup_at
  have hu_le_g : u x₀ ≤ g x₀ := by linarith [(le_max_left _ _).trans hsub_at]
  have hu_pde : lam * u x₀ + H x₀ px ≤ 0 := (le_max_right _ _).trans hsub_at
  have hLHS : u x_eval - v x_eval - β * hjNormSq x_eval ≤ u x₀ - v y₀ := by
    have h1 := hmax_Ψ x_eval x_eval; dsimp only [Ψ] at h1
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
    linarith only [h1, mul_nonneg (by positivity : 0 ≤ 1 / (2 * ε)) (hjNormSq_nonneg (x₀ - y₀)),
      mul_nonneg hβ.le (hjNormSq_nonneg x₀)]
  have hmain_bd : u x₀ - v y₀ ≤ τ / 2 := by
    rcases le_max_iff.mp hsup_at with hg_ge | hv_pde
    · have hg_d : |g x₀ - g y₀| < τ / 2 := by
        simpa only [Real.dist_eq] using
          hg_mod (hxy_lt_γ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      linarith [(abs_lt.mp hg_d).2, hu_le_g, hg_ge]
    · have hdiff : lam * (u x₀ - v y₀) ≤ H y₀ py - H x₀ px := by linarith only [hu_pde, hv_pde]
      have hH_x_bd := (le_abs_self _).trans (hH_x y₀ x₀ py)
      rw [hjNorm_sub_comm y₀ x₀] at hH_x_bd
      have hH_p_bd := (le_abs_self _).trans (hH_p x₀ py px)
      have hpx_d : hjNorm (py - px) = 2 * β * hjNorm x₀ := by
        rw [show py - px = -((2 * β) • x₀) by dsimp [px]; abel,
          hjNorm_neg, hjNorm_smul, abs_of_pos (by positivity)]
      rw [hpx_d] at hH_p_bd
      have hx₀_norm : hjNorm x₀ ≤ Real.sqrt (4 * M_u / β) := by
        have h := Real.sqrt_le_sqrt (show hjNorm x₀ ^ 2 ≤ 4 * M_u / β by rwa [hjNorm_sq])
        rwa [Real.sqrt_sq (hjNorm_nonneg _)] at h
      have hpy_xy : hjNorm py * hjNorm (x₀ - y₀) ≤ s₀ ^ 2 / 2 := by
        dsimp only [py]; rw [hjNorm_smul, abs_of_pos (by positivity : 0 < 1 / ε)]
        rw [show 1 / ε * hjNorm (x₀ - y₀) * hjNorm (x₀ - y₀) = hjNormSq (x₀ - y₀) / ε by
          rw [mul_assoc, ← sq, hjNorm_sq]; field_simp [hε.ne']]
        exact hxy_sq_small.le
      have hxy_le_s₀ : hjNorm (x₀ - y₀) ≤ γ := by
        have hε_le : ε ≤ γ ^ 2 / (4 * M_u + 1) := min_le_right _ _
        have h1 : hjNormSq (x₀ - y₀) ≤ 4 * M_u * ε := by
          have hv_bd : v x₀ - v y₀ ≤ 2 * M_u := by
            linarith [(abs_le.mp (hv_bdd x₀)).2, (abs_le.mp (hv_bdd y₀)).1]
          have hmul := mul_le_mul_of_nonneg_left (hxy_sq_v.trans hv_bd) (by positivity : 0 ≤ 2 * ε)
          have hcan : 2 * ε * ((1 / (2 * ε)) * hjNormSq (x₀ - y₀)) = hjNormSq (x₀ - y₀) := by
            field_simp [hε.ne']
          linarith only [hmul, hcan]
        have hmul := (le_div_iff₀ (by positivity : 0 < 4 * M_u + 1)).mp hε_le
        have hsq : hjNorm (x₀ - y₀) ^ 2 ≤ γ ^ 2 := by
          rw [hjNorm_sq]; have h2 : 4 * M_u * ε ≤ (4 * M_u + 1) * ε := by linarith only [hε]
          linarith only [h1, h2, hmul]
        nlinarith [hjNorm_nonneg (x₀ - y₀), hγ]
      have ht1 : L_x * (hjNorm (x₀ - y₀)) ≤ lam * τ / 8 := by
        have h1 : γ ≤ δ_err / (2 * (L_x + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (L_x + 1))).mp h1
        have h2 := mul_le_mul_of_nonneg_left hxy_le_s₀ hLx
        have h3 : L_x * γ ≤ (L_x + 1) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ.le
        have heq : γ * (2 * (L_x + 1)) = 2 * ((L_x + 1) * γ) := by ring
        have hnn : 0 ≤ (L_x + 1) * γ := by positivity
        dsimp [δ_err] at hmul; linarith only [h2, h3, hmul, heq, hnn]
      have ht2 : L_x * (hjNorm py * hjNorm (x₀ - y₀)) ≤ lam * τ / 8 := by
        have hs1 : s₀ ≤ 1 := min_le_right _ _
        have hs2 : s₀ ≤ δ_err / (2 * (L_x + 1)) := min_le_left _ _
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (L_x + 1))).mp hs2
        have hsq_le : s₀ ^ 2 ≤ s₀ := by
          rw [sq]; exact mul_le_of_le_one_right hs₀.le hs1
        have h2 := mul_le_mul_of_nonneg_left
          (hpy_xy.trans (show s₀ ^ 2 / 2 ≤ s₀ by linarith only [hsq_le, hs₀])) hLx
        have h3 : L_x * s₀ ≤ (L_x + 1) * s₀ := mul_le_mul_of_nonneg_right (by linarith) hs₀.le
        have heq : s₀ * (2 * (L_x + 1)) = 2 * ((L_x + 1) * s₀) := by ring
        have hnn : 0 ≤ (L_x + 1) * s₀ := by positivity
        dsimp [δ_err] at hmul; linarith only [h2, h3, hmul, heq, hnn]
      have ht3 : 2 * L_p * β * hjNorm x₀ ≤ lam * (τ / 4) := by
        have h1 : 2 * L_p * β * hjNorm x₀ ≤ 2 * L_p * β * Real.sqrt (4 * M_u / β) :=
          mul_le_mul_of_nonneg_left hx₀_norm (by positivity)
        have h2 : 2 * L_p * β * Real.sqrt (4 * M_u / β) ≤ lam * (τ / 4) := by
          have := (div_le_iff₀ hlam).mp hβ_err; linarith only [this]
        exact h1.trans h2
      have hlam_bd : lam * (u x₀ - v y₀) ≤ lam * (τ / 2) := by
        have hdist : L_x * (1 + hjNorm py) * hjNorm (x₀ - y₀) =
            L_x * hjNorm (x₀ - y₀) + L_x * (hjNorm py * hjNorm (x₀ - y₀)) := by ring
        linarith only [hdiff, hH_x_bd, hH_p_bd, hdist, ht1, ht2, ht3]
      exact le_of_mul_le_mul_left hlam_bd hlam
  linarith only [hLHS, hmain_bd, hβ_x]

/-- **Uniqueness of Bounded Continuous Obstacle Viscosity Solutions** on `ℝ^d`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, obstacle uniqueness"
  (relation := adapted)]
theorem obstacle_uniqueness {lam L_x L_p M_u : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u v : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hg_uc : UniformContinuous g)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_bdd : ∀ x, |u x| ≤ M_u) (hv_bdd : ∀ x, |v x| ≤ M_u)
    (hu : IsObstacleViscSol lam H g u) (hv : IsObstacleViscSol lam H g v) :
    ∀ x : Fin d → ℝ, u x = v x := fun x ↦
  le_antisymm
    (obstacle_comparison hlam hLx hLp hMu hg_uc hH_x hH_p hu.1 hv.1 hu_bdd hv_bdd hu.2.1 hv.2.2 x)
    (obstacle_comparison hlam hLx hLp hMu hg_uc hH_x hH_p hv.1 hu.1 hv_bdd hu_bdd hv.2.1 hu.2.2 x)

/-- **Comparison Principle for the Penalized Equation**
`λ u_ε + H(x, Du_ε) + ε⁻¹ max(u_ε - g, 0) = 0` (`ε > 0`).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, penalized equation comparison"
  (relation := adapted)]
theorem penalized_comparison {lam L_x L_p M_u ε : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u v : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u) (hε : 0 < ε)
    (hg_uc : UniformContinuous g)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_bdd : ∀ x, |u x| ≤ M_u) (hv_bdd : ∀ x, |v x| ≤ M_u)
    (hsub : IsViscSub (penalizedOp lam H g ε) u)
    (hsup : IsViscSuper (penalizedOp lam H g ε) v) :
    ∀ x : Fin d → ℝ, u x ≤ v x := by
  intro x_eval
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  let C_β := 2 * L_p * Real.sqrt (4 * M_u + 1) / lam + 1
  have hCβ : 0 < C_β := by positivity
  let β := min (τ / (2 * (hjNormSq x_eval + 1))) ((τ / (4 * C_β)) ^ 2)
  have hβ : 0 < β := by have := hjNormSq_nonneg x_eval; positivity
  have hβ_x : β * hjNormSq x_eval ≤ τ / 2 := by
    have h1 := (le_div_iff₀ (by have := hjNormSq_nonneg x_eval; positivity :
      0 < 2 * (hjNormSq x_eval + 1))).mp
      (min_le_left (τ / (2 * (hjNormSq x_eval + 1))) ((τ / (4 * C_β)) ^ 2))
    have h2 : β * hjNormSq x_eval ≤ β * (hjNormSq x_eval + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith only [h1, h2]
  have hβ_err : 2 * L_p * β * Real.sqrt (4 * M_u / β) / lam ≤ τ / 4 := by
    have hrt : β * Real.sqrt (4 * M_u / β) ≤ Real.sqrt β * Real.sqrt (4 * M_u + 1) := by
      have hsq : (β * Real.sqrt (4 * M_u / β)) ^ 2 ≤
          (Real.sqrt β * Real.sqrt (4 * M_u + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hβ.le,
          Real.sq_sqrt (by positivity)]
        rw [show β ^ 2 * (4 * M_u / β) = β * (4 * M_u) by field_simp [hβ.ne']]
        exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
    have hrt_β : Real.sqrt β ≤ τ / (4 * C_β) := by
      have h1 := Real.sqrt_le_sqrt
        (min_le_right (τ / (2 * (hjNormSq x_eval + 1))) ((τ / (4 * C_β)) ^ 2))
      rwa [Real.sqrt_sq (by positivity)] at h1
    have h1 : 2 * L_p * β * Real.sqrt (4 * M_u / β) / lam ≤
        (2 * L_p * Real.sqrt (4 * M_u + 1) / lam) * Real.sqrt β := by
      rw [show 2 * L_p * β * Real.sqrt (4 * M_u / β) / lam =
          (2 * L_p / lam) * (β * Real.sqrt (4 * M_u / β)) by ring,
        show 2 * L_p * Real.sqrt (4 * M_u + 1) / lam * Real.sqrt β =
          (2 * L_p / lam) * (Real.sqrt β * Real.sqrt (4 * M_u + 1)) by ring]
      exact mul_le_mul_of_nonneg_left hrt (by positivity)
    have h2 : (2 * L_p * Real.sqrt (4 * M_u + 1) / lam) * Real.sqrt β ≤ C_β * (τ / (4 * C_β)) :=
      mul_le_mul (by dsimp [C_β]; linarith) hrt_β (Real.sqrt_nonneg _) hCβ.le
    have h3 : C_β * (τ / (4 * C_β)) = τ / 4 := by field_simp [hCβ.ne']
    linarith only [h1, h2, h3]
  let R := Real.sqrt (4 * M_u / β) + Real.sqrt (8 * M_u) + 2
  have hR : 0 < R := by positivity
  let K_R : Set (Fin d → ℝ) := {x | hjNorm (x - 0) ≤ R}
  have hKR : IsCompact K_R := isCompact_hjClosedBall 0 R
  let δ_err := lam * τ / 8
  have hδe : 0 < δ_err := by positivity
  let s₀ := min (δ_err / (2 * (L_x + 1))) 1
  have hs₀ : 0 < s₀ := by positivity
  obtain ⟨γ_v, hγv, hv_mod⟩ := Metric.uniformContinuousOn_iff.mp
    (hKR.uniformContinuousOn_of_continuous hv_cont.continuousOn) (s₀ ^ 2 / 4) (by positivity)
  obtain ⟨γ_g, hγg, hg_mod⟩ := Metric.uniformContinuous_iff.mp hg_uc
    (ε * (lam * τ / 8)) (by positivity)
  let γ := min (min γ_v γ_g) (min 1 (δ_err / (2 * (L_x + 1))))
  have hγ : 0 < γ := by positivity
  let η := min 1 (γ ^ 2 / (4 * M_u + 1))
  have hη : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let Ψ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
    u p.1 - v p.2 - (1 / (2 * η)) * hjNormSq (p.1 - p.2) - β * hjNormSq p.1
  have hΨ_cont : Continuous Ψ :=
    (((hu_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd)).sub
      (continuous_const.mul (continuous_hjNormSq.comp (continuous_fst.sub continuous_snd)))).sub
      (continuous_const.mul (continuous_hjNormSq.comp continuous_fst))
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀K, hy₀K⟩, hmax_K⟩ := (hKR.prod hKR).exists_isMaxOn
    ⟨(0, 0), ⟨by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le,
              by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le⟩⟩
    hΨ_cont.continuousOn
  have hmax_Ψ : ∀ x y : Fin d → ℝ, Ψ (x, y) ≤ Ψ (x₀, y₀) := fun x y ↦ by
    by_cases hm : hjNorm (x - 0) ≤ R ∧ hjNorm (y - 0) ≤ R
    · exact hmax_K hm
    · have hbig : 4 * M_u < (1 / (2 * η)) * hjNormSq (x - y) + β * hjNormSq x := by
        simp only [not_and_or, not_le, sub_zero] at hm
        rcases hm with hx | hy
        · have hs : Real.sqrt (4 * M_u / β) < hjNorm x := by
            dsimp [R] at hx; linarith [Real.sqrt_nonneg (8 * M_u)]
          have hsq := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
          have hmul := (div_lt_iff₀ hβ).mp hsq
          have hnn : 0 ≤ (1 / (2 * η)) * hjNormSq (x - y) :=
            mul_nonneg (by positivity) (hjNormSq_nonneg _)
          linarith only [hmul, hnn]
        · by_cases hxs : Real.sqrt (4 * M_u / β) < hjNorm x
          · have hsq := pow_lt_pow_left₀ hxs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
            have hmul := (div_lt_iff₀ hβ).mp hsq
            have hnn : 0 ≤ (1 / (2 * η)) * hjNormSq (x - y) :=
              mul_nonneg (by positivity) (hjNormSq_nonneg _)
            linarith only [hmul, hnn]
          · push Not at hxs
            have htri := hjNorm_add_le (y - x) x; rw [sub_add_cancel] at htri
            have hdiff : Real.sqrt (8 * M_u) < hjNorm (x - y) := by
              rw [hjNorm_sub_comm]; dsimp [R] at hy; linarith
            have hsq := pow_lt_pow_left₀ hdiff (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rw [hjNorm_sq, Real.sq_sqrt (by positivity)] at hsq
            have hge : 1 / 2 ≤ 1 / (2 * η) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            have h1 : 4 * M_u < (1 / (2 * η)) * hjNormSq (x - y) := by
              have hm1 := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 1 / (2 * η))
              have hm2 := mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ 8 * M_u)
              linarith only [hm1, hm2]
            linarith only [h1, mul_nonneg hβ.le (hjNormSq_nonneg x)]
      have hlt0 : Ψ (x, y) ≤ Ψ (0, 0) := by
        dsimp only [Ψ]; simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero]
        linarith [(abs_le.mp (hu_bdd x)).2, (abs_le.mp (hv_bdd y)).1,
          (abs_le.mp (hu_bdd 0)).1, (abs_le.mp (hv_bdd 0)).2]
      exact hlt0.trans (hmax_K
        ⟨by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le,
         by change hjNorm (0 - 0) ≤ R; rw [sub_self, hjNorm_zero]; exact hR.le⟩)
  have hβ_x₀ : hjNormSq x₀ ≤ 4 * M_u / β := by
    have h1 := hmax_Ψ 0 0; dsimp only [Ψ] at h1
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
    rw [le_div_iff₀ hβ]
    linarith [(abs_le.mp (hu_bdd x₀)).2, (abs_le.mp (hv_bdd y₀)).1,
      (abs_le.mp (hu_bdd 0)).1, (abs_le.mp (hv_bdd 0)).2,
      mul_nonneg (by positivity : 0 ≤ 1 / (2 * η)) (hjNormSq_nonneg (x₀ - y₀))]
  have hxy_sq_v : (1 / (2 * η)) * hjNormSq (x₀ - y₀) ≤ v x₀ - v y₀ := by
    have h1 := hmax_Ψ x₀ x₀; dsimp only [Ψ] at h1
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1; linarith only [h1]
  have hxy_sq_le : hjNormSq (x₀ - y₀) ≤ 4 * M_u * η := by
    have hv_bd : v x₀ - v y₀ ≤ 2 * M_u := by
      linarith [(abs_le.mp (hv_bdd x₀)).2, (abs_le.mp (hv_bdd y₀)).1]
    have hmul := mul_le_mul_of_nonneg_left (hxy_sq_v.trans hv_bd) (by positivity : 0 ≤ 2 * η)
    have hcan : 2 * η * ((1 / (2 * η)) * hjNormSq (x₀ - y₀)) = hjNormSq (x₀ - y₀) := by
      field_simp [hη.ne']
    linarith only [hmul, hcan]
  have hxy_le_γ : hjNorm (x₀ - y₀) ≤ γ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * M_u + 1)).mp
      (min_le_right 1 (γ ^ 2 / (4 * M_u + 1)))
    have hsq : hjNorm (x₀ - y₀) ^ 2 ≤ γ ^ 2 := by
      rw [hjNorm_sq]; nlinarith only [hxy_sq_le, hmul, hη, hMu]
    nlinarith [hjNorm_nonneg (x₀ - y₀), hγ]
  have hxy_lt_γ : dist x₀ y₀ < γ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * M_u + 1)).mp
      (min_le_right 1 (γ ^ 2 / (4 * M_u + 1)))
    have hsq : hjNorm (x₀ - y₀) ^ 2 < γ ^ 2 := by
      rw [hjNorm_sq]
      have h1 : 4 * M_u * η < (4 * M_u + 1) * η := by linarith only [hη]
      linarith only [hxy_sq_le, h1, hmul]
    rw [dist_eq_norm]
    exact (norm_le_hjNorm _).trans_lt (by nlinarith [hjNorm_nonneg (x₀ - y₀), hγ])
  have hxy_sq_small : hjNormSq (x₀ - y₀) / η < s₀ ^ 2 / 2 := by
    have hv_lt : |v x₀ - v y₀| < s₀ ^ 2 / 4 := by
      simpa only [Real.dist_eq] using
        hv_mod x₀ hx₀K y₀ hy₀K (hxy_lt_γ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 := hxy_sq_v.trans_lt (abs_lt.mp hv_lt).2
    have h2 := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 2)
    have hcan : 2 * ((1 / (2 * η)) * hjNormSq (x₀ - y₀)) = hjNormSq (x₀ - y₀) / η := by
      field_simp [hη.ne']
    linarith only [h2, hcan]
  set py := (1 / η) • (x₀ - y₀)
  set px := py + (2 * β) • x₀
  have hφ_x : HasFDerivAt
      (fun x ↦ v y₀ + (1 / (2 * η)) * hjNormSq (x - y₀) + β * hjNormSq x) (dotCLM px) x₀ := by
    refine (((hasFDerivAt_const (𝕜 := ℝ) (v y₀) x₀).add
      ((hasFDerivAt_hjNormSq_sub y₀ x₀).const_mul (1 / (2 * η)))).add
      ((hasFDerivAt_hjNormSq x₀).const_mul β)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, px, py,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hη.ne']
  have hφ_y : HasFDerivAt
      (fun y ↦ u x₀ - (1 / (2 * η)) * hjNormSq (x₀ - y) - β * hjNormSq x₀) (dotCLM py) y₀ := by
    have heq : (fun y : Fin d → ℝ ↦ u x₀ - (1 / (2 * η)) * hjNormSq (x₀ - y) - β * hjNormSq x₀) =
        fun y ↦ u x₀ - (1 / (2 * η)) * hjNormSq (y - x₀) - β * hjNormSq x₀ :=
      funext fun y ↦ by rw [hjNormSq_sub_comm x₀ y]
    rw [heq]
    refine (((hasFDerivAt_const (𝕜 := ℝ) (u x₀) y₀).sub
      ((hasFDerivAt_hjNormSq_sub x₀ y₀).const_mul (1 / (2 * η)))).sub
      (hasFDerivAt_const (𝕜 := ℝ) (β * hjNormSq x₀) y₀)).congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, smul_eq_mul, dotCLM_apply, py,
      Pi.sub_apply, Pi.smul_apply, Finset.mul_sum]
    simp only [zero_apply, zero_sub, sub_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hη.ne']; ring
  have hsub_at := hsub x₀ _ px hφ_x (Filter.Eventually.of_forall fun x ↦ by
    have h1 := hmax_Ψ x y₀; dsimp only [Ψ] at h1
    change u x - _ ≤ u x₀ - _; linarith only [h1])
  have hsup_at := hsup y₀ _ py hφ_y (Filter.Eventually.of_forall fun y ↦ by
    have h1 := hmax_Ψ x₀ y; dsimp only [Ψ] at h1
    change v y₀ - _ ≤ v y - _; linarith only [h1])
  dsimp only [penalizedOp] at hsub_at hsup_at
  have hLHS : u x_eval - v x_eval - β * hjNormSq x_eval ≤ u x₀ - v y₀ := by
    have h1 := hmax_Ψ x_eval x_eval; dsimp only [Ψ] at h1
    simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
    linarith only [h1, mul_nonneg (by positivity : 0 ≤ 1 / (2 * η)) (hjNormSq_nonneg (x₀ - y₀)),
      mul_nonneg hβ.le (hjNormSq_nonneg x₀)]
  have hmain : u x₀ - v y₀ ≤ τ / 2 := by
    by_cases huv : u x₀ ≤ v y₀
    · linarith only [huv, hτ]
    · push Not at huv
      have hg_d : |g x₀ - g y₀| < ε * (lam * τ / 8) := by
        simpa only [Real.dist_eq] using
          hg_mod (hxy_lt_γ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hpen_diff : max (v y₀ - g y₀) 0 - max (u x₀ - g x₀) 0 ≤ ε * (lam * τ / 8) := by
        have h1 : v y₀ - g y₀ ≤ u x₀ - g x₀ + ε * (lam * τ / 8) := by
          linarith [(abs_lt.mp hg_d).2, huv]
        have h2 : max (v y₀ - g y₀) 0 ≤ max (u x₀ - g x₀) 0 + ε * (lam * τ / 8) :=
          max_le (h1.trans (add_le_add_left (le_max_left _ _) _))
            (by linarith [le_max_right (u x₀ - g x₀) 0,
              show 0 ≤ ε * (lam * τ / 8) by positivity])
        linarith only [h2]
      have hpen_mul : ε⁻¹ * (max (v y₀ - g y₀) 0 - max (u x₀ - g x₀) 0) ≤ lam * τ / 8 := by
        have h1 := mul_le_mul_of_nonneg_left hpen_diff (inv_pos.mpr hε).le
        have hcan : ε⁻¹ * (ε * (lam * τ / 8)) = lam * τ / 8 := by field_simp [hε.ne']
        linarith only [h1, hcan]
      have hdiff : lam * (u x₀ - v y₀) ≤ H y₀ py - H x₀ px + lam * τ / 8 := by
        linarith only [hsub_at, hsup_at, hpen_mul]
      have hH_x_bd := (le_abs_self _).trans (hH_x y₀ x₀ py)
      rw [hjNorm_sub_comm y₀ x₀] at hH_x_bd
      have hH_p_bd := (le_abs_self _).trans (hH_p x₀ py px)
      have hpx_d : hjNorm (py - px) = 2 * β * hjNorm x₀ := by
        rw [show py - px = -((2 * β) • x₀) by dsimp [px]; abel,
          hjNorm_neg, hjNorm_smul, abs_of_pos (by positivity)]
      rw [hpx_d] at hH_p_bd
      have hx₀_norm : hjNorm x₀ ≤ Real.sqrt (4 * M_u / β) := by
        have h := Real.sqrt_le_sqrt (show hjNorm x₀ ^ 2 ≤ 4 * M_u / β by rwa [hjNorm_sq])
        rwa [Real.sqrt_sq (hjNorm_nonneg _)] at h
      have hpy_xy : hjNorm py * hjNorm (x₀ - y₀) ≤ s₀ ^ 2 / 2 := by
        dsimp only [py]; rw [hjNorm_smul, abs_of_pos (by positivity : 0 < 1 / η)]
        rw [show 1 / η * hjNorm (x₀ - y₀) * hjNorm (x₀ - y₀) = hjNormSq (x₀ - y₀) / η by
          rw [mul_assoc, ← sq, hjNorm_sq]; field_simp [hη.ne']]
        exact hxy_sq_small.le
      have ht1 : L_x * hjNorm (x₀ - y₀) ≤ lam * τ / 16 := by
        have h1 : γ ≤ δ_err / (2 * (L_x + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (L_x + 1))).mp h1
        have h2 := mul_le_mul_of_nonneg_left hxy_le_γ hLx
        have h3 : L_x * γ ≤ (L_x + 1) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ.le
        have heq : γ * (2 * (L_x + 1)) = 2 * ((L_x + 1) * γ) := by ring
        have hnn : 0 ≤ (L_x + 1) * γ := by positivity
        dsimp [δ_err] at hmul; linarith only [h2, h3, hmul, heq, hnn]
      have ht2 : L_x * (hjNorm py * hjNorm (x₀ - y₀)) ≤ lam * τ / 16 := by
        have hs1 : s₀ ≤ 1 := min_le_right _ _
        have hs2 : s₀ ≤ δ_err / (2 * (L_x + 1)) := min_le_left _ _
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (L_x + 1))).mp hs2
        have hsq_le : s₀ ^ 2 ≤ s₀ := by nlinarith only [hs1, hs₀]
        have h2 := mul_le_mul_of_nonneg_left
          (hpy_xy.trans (show s₀ ^ 2 / 2 ≤ s₀ by linarith only [hsq_le, hs₀])) hLx
        have h3 : L_x * s₀ ≤ (L_x + 1) * s₀ := mul_le_mul_of_nonneg_right (by linarith) hs₀.le
        have heq : s₀ * (2 * (L_x + 1)) = 2 * ((L_x + 1) * s₀) := by ring
        have hnn : 0 ≤ (L_x + 1) * s₀ := by positivity
        dsimp [δ_err] at hmul; linarith only [h2, h3, hmul, heq, hnn]
      have ht3 : 2 * L_p * β * hjNorm x₀ ≤ lam * (τ / 4) := by
        have h1 : 2 * L_p * β * hjNorm x₀ ≤ 2 * L_p * β * Real.sqrt (4 * M_u / β) :=
          mul_le_mul_of_nonneg_left hx₀_norm (by positivity)
        have h2 : 2 * L_p * β * Real.sqrt (4 * M_u / β) ≤ lam * (τ / 4) := by
          have := (div_le_iff₀ hlam).mp hβ_err; linarith only [this]
        exact h1.trans h2
      have hlam_bd : lam * (u x₀ - v y₀) ≤ lam * (τ / 2) := by
        have hdist : L_x * (1 + hjNorm py) * hjNorm (x₀ - y₀) =
            L_x * hjNorm (x₀ - y₀) + L_x * (hjNorm py * hjNorm (x₀ - y₀)) := by ring
        linarith only [hdiff, hH_x_bd, hH_p_bd, hdist, ht1, ht2, ht3]
      exact le_of_mul_le_mul_left hlam_bd hlam
  linarith only [hLHS, hmain, hβ_x]

/-! ## Section 3: Penalization Method, Monotonicity & Sharp `O(ε)` Uniform Rate -/

/-- **Obstacle Solution lies below Penalized Solution (`u ≤ u_ε`):**
for every `ε > 0`, any obstacle subsolution `u` is a subsolution of `penalizedOp lam H g ε`,
so `penalized_comparison` yields `u x ≤ u_ε x` everywhere on `ℝ^d`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, penalization lower bound"
  (relation := adapted)]
theorem obstacle_le_penalized {lam L_x L_p M_u ε : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u uε : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u) (hε : 0 < ε)
    (hg_uc : UniformContinuous g)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu_cont : Continuous u) (huε_cont : Continuous uε)
    (hu_bdd : ∀ x, |u x| ≤ M_u) (huε_bdd : ∀ x, |uε x| ≤ M_u)
    (hu_sub : IsObstacleSubsol lam H g u)
    (huε_sup : IsViscSuper (penalizedOp lam H g ε) uε) :
    ∀ x : Fin d → ℝ, u x ≤ uε x := by
  have hu_pen_sub : IsViscSub (penalizedOp lam H g ε) u := fun x₀ φ q hφ hmax ↦ by
    have h0 := hu_sub x₀ φ q hφ hmax; dsimp only [obstacleOp] at h0
    dsimp only [penalizedOp]
    rw [max_eq_right (le_max_left _ _ |>.trans h0), mul_zero, add_zero]
    exact (le_max_right _ _).trans h0
  exact penalized_comparison hlam hLx hLp hMu hε hg_uc hH_x hH_p
    hu_cont huε_cont hu_bdd huε_bdd hu_pen_sub huε_sup

/-- **Monotonicity of Penalized Solutions (`ε₁ ≤ ε₂ ⇒ u_{ε₁} ≤ u_{ε₂}`):**
decreasing the penalty parameter `ε` monotonically decreases `u_ε` toward the obstacle
solution `u`. Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, penalized monotonicity"
  (relation := adapted)]
theorem penalized_mono {lam L_x L_p M_u ε₁ ε₂ : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u₁ u₂ : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂)
    (hg_uc : UniformContinuous g)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hu₁_cont : Continuous u₁) (hu₂_cont : Continuous u₂)
    (hu₁_bdd : ∀ x, |u₁ x| ≤ M_u) (hu₂_bdd : ∀ x, |u₂ x| ≤ M_u)
    (hu₁_sub : IsViscSub (penalizedOp lam H g ε₁) u₁)
    (hu₂_sup : IsViscSuper (penalizedOp lam H g ε₂) u₂) :
    ∀ x : Fin d → ℝ, u₁ x ≤ u₂ x := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε₁₂
  have hu₁_sub2 : IsViscSub (penalizedOp lam H g ε₂) u₁ := fun x₀ φ q hφ hmax ↦ by
    have h0 := hu₁_sub x₀ φ q hφ hmax; dsimp only [penalizedOp] at h0 ⊢
    have hinv : ε₂⁻¹ ≤ ε₁⁻¹ := inv_anti₀ hε₁ hε₁₂
    have hmul := mul_le_mul_of_nonneg_right hinv (le_max_right (u₁ x₀ - g x₀) 0)
    linarith only [h0, hmul]
  exact penalized_comparison hlam hLx hLp hMu hε₂ hg_uc hH_x hH_p
    hu₁_cont hu₂_cont hu₁_bdd hu₂_bdd hu₁_sub2 hu₂_sup

/-- **Upper Obstacle Bound on Penalized Solutions (`u_ε ≤ g + ε * C_g`):**
whenever the obstacle `g` satisfies `0 ≤ λ g + H(x, Dg) + C_g` in the viscosity sense
(with `C_g ≥ 0`), the shifted function `g + ε * C_g` is a supersolution of
`penalizedOp lam H g ε`, yielding `∀ x, u_ε x ≤ g x + ε * C_g`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, penalty obstacle overshoot"
  (relation := adapted)]
theorem penalized_le_obstacle_add_eps {lam L_x L_p M_u ε C_g : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g uε : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hε : 0 < ε) (hCg : 0 ≤ C_g)
    (hg_uc : UniformContinuous g) (hg_bdd : ∀ x, |g x| ≤ M_u)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hg_sup : IsViscSuper (fun x r q ↦ lam * r + H x q + C_g) g)
    (huε_cont : Continuous uε) (huε_bdd : ∀ x, |uε x| ≤ M_u)
    (huε_sub : IsViscSub (penalizedOp lam H g ε) uε) :
    ∀ x : Fin d → ℝ, uε x ≤ g x + ε * C_g := by
  let w : (Fin d → ℝ) → ℝ := fun x ↦ g x + ε * C_g
  have hw_sup : IsViscSuper (penalizedOp lam H g ε) w := fun x₀ φ q hφ hmin ↦ by
    have hmin_g : IsLocalMin (fun x ↦ g x - (φ x - ε * C_g)) x₀ := by
      filter_upwards [hmin] with x hx
      change g x₀ + ε * C_g - φ x₀ ≤ g x + ε * C_g - φ x at hx
      change g x₀ - (φ x₀ - ε * C_g) ≤ g x - (φ x - ε * C_g); linarith
    have h0 := hg_sup x₀ (fun x ↦ φ x - ε * C_g) q (hφ.sub_const _) hmin_g
    dsimp only [penalizedOp, w]
    rw [show g x₀ + ε * C_g - g x₀ = ε * C_g by ring,
      max_eq_left (mul_nonneg hε.le hCg),
      show ε⁻¹ * (ε * C_g) = C_g by field_simp [hε.ne']]
    linarith [mul_nonneg hlam.le (mul_nonneg hε.le hCg)]
  have hw_bdd : ∀ x, |w x| ≤ M_u + ε * C_g := fun x ↦
    (abs_add_le (g x) (ε * C_g)).trans
      (by rw [abs_of_nonneg (mul_nonneg hε.le hCg)]; linarith [hg_bdd x])
  have huε_bdd' : ∀ x, |uε x| ≤ M_u + ε * C_g := fun x ↦
    (huε_bdd x).trans (by linarith [mul_nonneg hε.le hCg])
  exact penalized_comparison hlam hLx hLp (by positivity) hε hg_uc hH_x hH_p
    huε_cont (hg_uc.continuous.add continuous_const) huε_bdd' hw_bdd huε_sub hw_sup

/-- **Sharp `O(ε)` Uniform Convergence Rate for Penalization:**
for every `ε > 0`, `u x ≤ u_ε x ≤ u x + ε * C_g` (hence `|u_ε x - u x| ≤ C_g * ε`
uniformly on all of `ℝ^d`!).
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, sharp O(ε) penalty rate"
  (relation := adapted)]
theorem obstacle_penalty_rate {lam L_x L_p M_u ε C_g : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u uε : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u)
    (hε : 0 < ε) (hCg : 0 ≤ C_g)
    (hg_uc : UniformContinuous g) (hg_bdd : ∀ x, |g x| ≤ M_u)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hg_sup : IsViscSuper (fun x r q ↦ lam * r + H x q + C_g) g)
    (hu_bdd : ∀ x, |u x| ≤ M_u) (huε_bdd : ∀ x, |uε x| ≤ M_u)
    (hu : IsObstacleViscSol lam H g u)
    (huε : IsViscSol (penalizedOp lam H g ε) uε) :
    ∀ x : Fin d → ℝ, |uε x - u x| ≤ C_g * ε := by
  have hlo : ∀ x, u x ≤ uε x :=
    obstacle_le_penalized hlam hLx hLp hMu hε hg_uc hH_x hH_p hu.1 huε.1 hu_bdd huε_bdd
      hu.2.1 huε.2.2
  have hover : ∀ x, uε x ≤ g x + ε * C_g :=
    penalized_le_obstacle_add_eps hlam hLx hLp hMu hε hCg hg_uc hg_bdd hH_x hH_p
      hg_sup huε.1 huε_bdd huε.2.1
  let vε : (Fin d → ℝ) → ℝ := fun x ↦ uε x - ε * C_g
  have hvε_sub : IsObstacleSubsol lam H g vε := fun x₀ φ q hφ hmax ↦ by
    have hmax_u : IsLocalMax (fun x ↦ uε x - (φ x + ε * C_g)) x₀ := by
      filter_upwards [hmax] with x hx
      change uε x - ε * C_g - φ x ≤ uε x₀ - ε * C_g - φ x₀ at hx
      change uε x - (φ x + ε * C_g) ≤ uε x₀ - (φ x₀ + ε * C_g); linarith
    have h0 := huε.2.1 x₀ (fun x ↦ φ x + ε * C_g) q (hφ.add_const _) hmax_u
    dsimp only [penalizedOp] at h0
    dsimp only [obstacleOp, vε]
    refine max_le (by linarith [hover x₀]) ?_
    have hpen_nn : 0 ≤ ε⁻¹ * max (uε x₀ - g x₀) 0 := by positivity
    linarith [mul_nonneg hlam.le (mul_nonneg hε.le hCg)]
  have hvε_bdd : ∀ x, |vε x| ≤ M_u + ε * C_g := fun x ↦
    (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hε.le hCg)]; linarith [huε_bdd x])
  have hhi : ∀ x, vε x ≤ u x :=
    obstacle_comparison hlam hLx hLp (by positivity) hg_uc hH_x hH_p
      (huε.1.sub continuous_const) hu.1 hvε_bdd
      (fun x ↦ (hu_bdd x).trans (by linarith [mul_nonneg hε.le hCg])) hvε_sub hu.2.2
  intro x
  rw [abs_le]
  exact ⟨by linarith [hlo x, mul_nonneg hε.le hCg], by linarith [hhi x]⟩

/-- **Uniform Convergence Corollary:** `u_ε → u` uniformly on all of `ℝ^d` as `ε → 0⁺`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, uniform penalty convergence"
  (relation := adapted)]
theorem obstacle_penalty_tendstoUniformly {lam L_x L_p M_u C_g : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {g u : (Fin d → ℝ) → ℝ}
    {uε : ℝ → (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hLx : 0 ≤ L_x) (hLp : 0 ≤ L_p) (hMu : 0 ≤ M_u) (hCg : 0 ≤ C_g)
    (hg_uc : UniformContinuous g) (hg_bdd : ∀ x, |g x| ≤ M_u)
    (hH_x : ∀ x y p : Fin d → ℝ, |H x p - H y p| ≤ L_x * (1 + hjNorm p) * hjNorm (x - y))
    (hH_p : ∀ x p q : Fin d → ℝ, |H x p - H x q| ≤ L_p * hjNorm (p - q))
    (hg_sup : IsViscSuper (fun x r q ↦ lam * r + H x q + C_g) g)
    (hu_bdd : ∀ x, |u x| ≤ M_u) (huε_bdd : ∀ ε > 0, ∀ x, |uε ε x| ≤ M_u)
    (hu : IsObstacleViscSol lam H g u)
    (huε : ∀ ε > 0, IsViscSol (penalizedOp lam H g ε) (uε ε)) :
    TendstoUniformly uε u (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (δ / (C_g + 1)) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with ε hε x
  rw [Real.dist_eq, abs_sub_comm]
  have hrate := obstacle_penalty_rate hlam hLx hLp hMu hε.1 hCg hg_uc hg_bdd hH_x hH_p
    hg_sup hu_bdd (huε_bdd ε hε.1) hu (huε ε hε.1) x
  have hmul := (lt_div_iff₀ (by positivity : 0 < C_g + 1)).mp hε.2
  nlinarith only [hrate, hmul, hε.1, hCg]

/-! ## Section 4: Optimal Stopping DPP & Unique Obstacle Viscosity Solution -/

/-- Total discounted cost of stopping the deterministic flow `Φ` at time `τ ≥ 0`,
with running cost `l`, stopping payoff `g`, and discount rate `lam > 0`. -/
noncomputable def stopCost (Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (lam : ℝ) (l g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (τ : ℝ) : ℝ :=
  (∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s x) ∂volume) + Real.exp (-lam * τ) * g (Φ τ x)

/-- Optimal stopping value function `V(x) := inf_{τ ≥ 0} stopCost Φ lam l g x τ`. -/
noncomputable def stopValue (Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (lam : ℝ) (l g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  sInf (stopCost Φ lam l g x '' Ici 0)

/-- Uniform lower bound on `stopCost` for bounded running cost `l` and obstacle `g`. -/
private theorem stopCost_lower_bound {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {lam M_l M_g : ℝ} {l g : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hMl : 0 ≤ M_l) (hMg : 0 ≤ M_g)
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hl_cont : Continuous l) (hl_bdd : ∀ x, |l x| ≤ M_l) (hg_bdd : ∀ x, |g x| ≤ M_g)
    (x : Fin d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    -(M_l / lam + M_g) ≤ stopCost Φ lam l g x τ := by
  dsimp only [stopCost]
  have hint_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s)) (Ioc 0 τ) volume :=
    IntegrableOn.mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0) (fun s hs ↦ hs.1)
  have hint_l : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * l (Φ s x)) (Ioc 0 τ) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hl_cont.comp (hΦ_cont x))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint1 : ∫ s in Ioc 0 τ, Real.exp (-lam * s) * M_l ∂volume ≤ M_l / lam := by
    have h1 : ∫ s in Ioc 0 τ, Real.exp (-lam * s) ∂volume ≤
        ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) ∂volume :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun s hs ↦ hs.1)
    have h2 : ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) ∂volume = lam⁻¹ := by
      simpa [mul_zero, Real.exp_zero, neg_neg] using
        integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) (0 : ℝ)
    rw [integral_mul_const, show M_l / lam = lam⁻¹ * M_l by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans_eq h2) hMl
  have hlo1 : -(M_l / lam) ≤ ∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s x) ∂volume := by
    have hneg : ∫ s in Ioc 0 τ, Real.exp (-lam * s) * (-M_l) ∂volume ≤
        ∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s x) ∂volume :=
      integral_mono (hint_exp.mul_const (-M_l)) hint_l fun s ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (hl_bdd (Φ s x))).1 (Real.exp_pos _).le
    have hpos : ∫ s in Ioc 0 τ, Real.exp (-lam * s) * (-M_l) ∂volume =
        -(∫ s in Ioc 0 τ, Real.exp (-lam * s) * M_l ∂volume) := by
      rw [integral_mul_const, integral_mul_const]; ring
    linarith only [hneg, hpos, hint1]
  have hlo2 : -M_g ≤ Real.exp (-lam * τ) * g (Φ τ x) := by
    have he : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hτ])
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hg_bdd (Φ τ x))).1 (Real.exp_pos (-lam * τ)).le
    have h2 := mul_le_mul_of_nonneg_right he hMg
    linarith only [h1, h2]
  linarith only [hlo1, hlo2]

/-- The obstacle is always an upper bound on `stopValue` (choose `τ = 0`). -/
theorem stopValue_le_obstacle {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {lam M_l M_g : ℝ} {l g : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hMl : 0 ≤ M_l) (hMg : 0 ≤ M_g)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hl_cont : Continuous l) (hl_bdd : ∀ x, |l x| ≤ M_l) (hg_bdd : ∀ x, |g x| ≤ M_g) :
    ∀ x : Fin d → ℝ, stopValue Φ lam l g x ≤ g x := fun x ↦ by
  have hbdd : BddBelow (stopCost Φ lam l g x '' Ici 0) :=
    ⟨-(M_l / lam + M_g), by
      rintro _ ⟨τ, hτ, rfl⟩
      exact stopCost_lower_bound hlam hMl hMg hΦ_cont hl_cont hl_bdd hg_bdd x hτ⟩
  have h0 : stopCost Φ lam l g x 0 = g x := by simp [stopCost, hΦ0 x]
  exact h0 ▸ csInf_le hbdd ⟨0, le_rfl, rfl⟩

/-- **Splitting identity for `stopCost`** along the semigroup `Φ (s + h) x = Φ s (Φ h x)`. -/
theorem stopCost_add_shift {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {lam : ℝ} {l g : (Fin d → ℝ) → ℝ}
    (hsemi : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hl_cont : Continuous l) (x : Fin d → ℝ) {h τ : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) :
    stopCost Φ lam l g x (τ + h) =
      (∫ s in Ioc 0 h, Real.exp (-lam * s) * l (Φ s x) ∂volume) +
      Real.exp (-lam * h) * stopCost Φ lam l g (Φ h x) τ := by
  dsimp only [stopCost]
  have hint_c : ∀ b : ℝ, IntegrableOn (fun s ↦ Real.exp (-lam * s) * l (Φ s x)) (Ioc 0 b) volume :=
    fun b ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hl_cont.comp (hΦ_cont x))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hunion : Ioc (0 : ℝ) (τ + h) = Ioc 0 h ∪ Ioc h (τ + h) :=
    (Ioc_union_Ioc_eq_Ioc hh (by linarith)).symm
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint_c h)
    ((hint_c (τ + h)).mono_set (Ioc_subset_Ioc_left hh)), hsemi τ h x,
    show -lam * (τ + h) = -lam * h + -lam * τ by ring, Real.exp_add, mul_assoc, mul_add, add_assoc]
  congr 2; rw [← integral_const_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun s ↦ (Ioc h (τ + h)).indicator (fun u ↦ Real.exp (-lam * u) * l (Φ u x)) s) h
  have hind : (fun s : ℝ ↦ (Ioc h (τ + h)).indicator
        (fun u ↦ Real.exp (-lam * u) * l (Φ u x)) (s + h)) =
      (Ioc 0 τ).indicator (fun s ↦ Real.exp (-lam * h) *
        (Real.exp (-lam * s) * l (Φ s (Φ h x)))) := by
    ext s; by_cases hs : s ∈ Ioc 0 τ
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
        (show s + h ∈ Ioc h (τ + h) from ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        hsemi s h x, show -lam * (s + h) = -lam * h + -lam * s by ring, Real.exp_add, mul_assoc]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem
        (show s + h ∉ Ioc h (τ + h) from fun ⟨a, b⟩ ↦ hs ⟨by linarith, by linarith⟩)]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← hshift, hind]

/-- **Optimal Stopping Dynamic Programming Principle** ([bardi1997], Chapter VIII, Prop. 1.1):
for every `x` and every `h ≥ 0`,
`V(x) = min (inf_{τ ∈ [0, h]} stopCost x τ) (∫₀^h e^{-λs} l(Φ s x) ds + e^{-λh} V(Φ h x))`.
Adapted; differs from [bardi1997] in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Proposition 1.1, optimal stopping DPP"
  (relation := adapted)]
theorem stopValue_dpp {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {lam M_l M_g : ℝ} {l g : (Fin d → ℝ) → ℝ}
    (hlam : 0 < lam) (hMl : 0 ≤ M_l) (hMg : 0 ≤ M_g)
    (hsemi : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hl_cont : Continuous l) (hl_bdd : ∀ x, |l x| ≤ M_l) (hg_bdd : ∀ x, |g x| ≤ M_g)
    (x : Fin d → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    stopValue Φ lam l g x =
      min (sInf (stopCost Φ lam l g x '' Icc 0 h))
        ((∫ s in Ioc 0 h, Real.exp (-lam * s) * l (Φ s x) ∂volume) +
          Real.exp (-lam * h) * stopValue Φ lam l g (Φ h x)) := by
  have hbdd : ∀ y, BddBelow (stopCost Φ lam l g y '' Ici 0) := fun y ↦
    ⟨-(M_l / lam + M_g), by
      rintro _ ⟨τ, hτ, rfl⟩
      exact stopCost_lower_bound hlam hMl hMg hΦ_cont hl_cont hl_bdd hg_bdd y hτ⟩
  have hle_min : stopValue Φ lam l g x ≤
      min (sInf (stopCost Φ lam l g x '' Icc 0 h))
        ((∫ s in Ioc 0 h, Real.exp (-lam * s) * l (Φ s x) ∂volume) +
          Real.exp (-lam * h) * stopValue Φ lam l g (Φ h x)) := by
    refine le_min ?_ ?_
    · refine le_csInf ⟨_, 0, ⟨le_rfl, hh⟩, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact csInf_le (hbdd x) ⟨τ, hτ.1, rfl⟩
    · have h1 : stopValue Φ lam l g x -
          (∫ s in Ioc 0 h, Real.exp (-lam * s) * l (Φ s x) ∂volume) ≤
          Real.exp (-lam * h) * stopValue Φ lam l g (Φ h x) := by
        have hpos : 0 < Real.exp (-lam * h) := Real.exp_pos _
        rw [← div_le_iff₀' hpos]
        refine le_csInf ⟨stopCost Φ lam l g (Φ h x) 0, 0, le_rfl, rfl⟩ ?_
        rintro _ ⟨τ, hτ, rfl⟩
        rw [div_le_iff₀' hpos]
        have hsp := stopCost_add_shift (lam := lam) (g := g) hsemi hΦ_cont hl_cont x hh hτ
        have hle : stopValue Φ lam l g x ≤ stopCost Φ lam l g x (τ + h) :=
          csInf_le (hbdd x) ⟨τ + h, add_nonneg hτ hh, rfl⟩
        linarith only [hsp, hle]
      linarith only [h1]
  have hge_min : min (sInf (stopCost Φ lam l g x '' Icc 0 h))
      ((∫ s in Ioc 0 h, Real.exp (-lam * s) * l (Φ s x) ∂volume) +
        Real.exp (-lam * h) * stopValue Φ lam l g (Φ h x)) ≤
      stopValue Φ lam l g x := by
    refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases hτh : τ ≤ h
    · exact (min_le_left _ _).trans
        (csInf_le ((hbdd x).mono (image_mono Icc_subset_Ici_self)) ⟨τ, ⟨hτ, hτh⟩, rfl⟩)
    · push Not at hτh
      have hsp := stopCost_add_shift (lam := lam) (g := g)
        hsemi hΦ_cont hl_cont x hh (sub_nonneg.mpr hτh.le)
      rw [sub_add_cancel] at hsp
      have htail : stopValue Φ lam l g (Φ h x) ≤ stopCost Φ lam l g (Φ h x) (τ - h) :=
        csInf_le (hbdd (Φ h x)) ⟨τ - h, sub_nonneg.mpr hτh.le, rfl⟩
      exact (min_le_right _ _).trans (by
        rw [hsp]; linarith [mul_le_mul_of_nonneg_left htail (Real.exp_pos (-lam * h)).le])
  exact le_antisymm hle_min hge_min

/-- Elementary Grönwall bound for a semigroup `Φ` generated by an `L_f`-Lipschitz vector field
`f`: `hjNorm (Φ t x - Φ t y) ≤ exp (L_f * t) * hjNorm (x - y)` for all `t ≥ 0`. -/
private theorem flow_hjNorm_sub_le {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {L_f : ℝ}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hsemi : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hode : ∀ x, HasDerivAt (fun t ↦ Φ t x) (f x) 0)
    (hf_lip : ∀ x y, hjNorm (f x - f y) ≤ L_f * hjNorm (x - y))
    (x y : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hjNorm (Φ t x - Φ t y) ≤ Real.exp (L_f * t) * hjNorm (x - y) := by
  have hderiv_coord : ∀ (z : Fin d → ℝ) (s : ℝ) (i : Fin d),
      HasDerivAt (fun u : ℝ ↦ Φ u z i) (f (Φ s z) i) s := by
    intro z s i
    have hshift : (fun u : ℝ ↦ Φ u z i) = fun u ↦ Φ (u - s) (Φ s z) i :=
      funext fun u ↦ by rw [← hsemi (u - s) s z, sub_add_cancel]
    rw [hshift]
    have h0 : HasDerivAt (fun h : ℝ ↦ Φ h (Φ s z) i) (f (Φ s z) i) 0 :=
      (hasDerivAt_pi.mp (hode (Φ s z))) i
    have hsub_d : HasDerivAt (fun u : ℝ ↦ u - s) 1 s := (hasDerivAt_id s).sub_const s
    exact (h0.comp_of_eq s hsub_d (sub_self s).symm).congr_deriv (mul_one _)
  let g : ℝ → ℝ := fun s ↦ hjNormSq (Φ s x - Φ s y)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (2 * ∑ i : Fin d, (Φ s x i - Φ s y i) * (f (Φ s x) i - f (Φ s y) i)) s := by
    intro s
    have hi : ∀ i : Fin d,
        HasDerivAt (fun u : ℝ ↦ (Φ u x i - Φ u y i) ^ 2)
          (2 * ((Φ s x i - Φ s y i) * (f (Φ s x) i - f (Φ s y) i))) s := fun i ↦
      (((hderiv_coord x s i).sub (hderiv_coord y s i)).pow 2).congr_deriv (by
        dsimp only [Pi.sub_apply]; ring)
    exact (HasDerivAt.fun_sum fun i _ ↦ hi i).congr_deriv (by rw [← Finset.mul_sum])
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-2 * L_f * s) * g s
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ (Real.exp (-2 * L_f * s) *
        (2 * ∑ i : Fin d, (Φ s x i - Φ s y i) * (f (Φ s x) i - f (Φ s y) i) -
          2 * L_f * g s)) s := fun s ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * L_f * u))
        (-2 * L_f * Real.exp (-2 * L_f * s)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * L_f * u) (-2 * L_f) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * L_f)
      exact hlin.exp.congr_deriv (by ring)
    exact (he.mul (hg_deriv s)).congr_deriv (by ring)
  have hψ_anti : Antitone ψ := antitone_of_deriv_nonpos
    (fun s ↦ (hψ_deriv s).differentiableAt)
    fun s ↦ by
      rw [(hψ_deriv s).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hcs := (le_abs_self _).trans
        (abs_dotProduct_le_hjNorm (Φ s x - Φ s y) (f (Φ s x) - f (Φ s y)))
      have hlip := mul_le_mul_of_nonneg_left
        (hf_lip (Φ s x) (Φ s y)) (hjNorm_nonneg (Φ s x - Φ s y))
      have hsq : hjNorm (Φ s x - Φ s y) * (L_f * hjNorm (Φ s x - Φ s y)) = L_f * g s := by
        dsimp only [g]; rw [← hjNorm_sq]; ring
      change ∑ i : Fin d, (Φ s x i - Φ s y i) * (f (Φ s x) i - f (Φ s y) i) ≤ _ at hcs
      linarith only [hcs, hlip, hsq]
  have hψ_le : ψ t ≤ ψ 0 := hψ_anti ht
  dsimp only [ψ, g] at hψ_le
  simp only [mul_zero, Real.exp_zero, one_mul, hΦ0] at hψ_le
  have hsq : hjNormSq (Φ t x - Φ t y) ≤ Real.exp (2 * L_f * t) * hjNormSq (x - y) := by
    have hm := mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos (2 * L_f * t)).le
    have hcan : Real.exp (2 * L_f * t) * (Real.exp (-2 * L_f * t) * hjNormSq (Φ t x - Φ t y)) =
        hjNormSq (Φ t x - Φ t y) := by
      rw [← mul_assoc, ← Real.exp_add, show 2 * L_f * t + -2 * L_f * t = 0 by ring,
        Real.exp_zero, one_mul]
    linarith only [hm, hcan]
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Real.exp_pos _).le,
    show 2 * L_f * t = L_f * t + L_f * t by ring, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le] at hrt
  exact hrt

/-- **Uniform continuity of the optimal stopping value function** `stopValue Φ lam l g`
(proved directly from the flow Grönwall bound and exponential discounting, without assuming
continuity). Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, value function continuity"
  (relation := adapted)]
theorem stopValue_uniformContinuous
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {l g : (Fin d → ℝ) → ℝ} {lam M_l M_g L_f L_l : ℝ}
    (hlam : 0 < lam) (hMl : 0 ≤ M_l) (hMg : 0 ≤ M_g) (hLf : 0 ≤ L_f) (hLl : 0 ≤ L_l)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hsemi : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hode : ∀ x, HasDerivAt (fun t ↦ Φ t x) (f x) 0)
    (hf_lip : ∀ x y, hjNorm (f x - f y) ≤ L_f * hjNorm (x - y))
    (hl_cont : Continuous l) (hl_bdd : ∀ x, |l x| ≤ M_l)
    (hl_lip : ∀ x y, |l x - l y| ≤ L_l * hjNorm (x - y))
    (hg_uc : UniformContinuous g) (hg_bdd : ∀ x, |g x| ≤ M_g) :
    UniformContinuous (stopValue Φ lam l g) := by
  have hbdd : ∀ y, BddBelow (stopCost Φ lam l g y '' Ici 0) := fun y ↦
    ⟨-(M_l / lam + M_g), by
      rintro _ ⟨τ, hτ, rfl⟩
      exact stopCost_lower_bound hlam hMl hMg hΦ_cont hl_cont hl_bdd hg_bdd y hτ⟩
  have hcost_diff : ∀ (x y : Fin d → ℝ) {τ : ℝ}, 0 ≤ τ →
      |stopCost Φ lam l g x τ - stopCost Φ lam l g y τ| ≤
        (∫ s in Ioc 0 τ, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume) +
        Real.exp (-lam * τ) * |g (Φ τ x) - g (Φ τ y)| := by
    intro x y τ _
    dsimp only [stopCost]
    have hint : ∀ z, IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * l (Φ s z))
        (Ioc 0 τ) volume := fun z ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hl_cont.comp (hΦ_cont z))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hre : (∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s x) ∂volume) +
          Real.exp (-lam * τ) * g (Φ τ x) -
          ((∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s y) ∂volume) +
            Real.exp (-lam * τ) * g (Φ τ y)) =
        (∫ s in Ioc 0 τ, Real.exp (-lam * s) * (l (Φ s x) - l (Φ s y)) ∂volume) +
          Real.exp (-lam * τ) * (g (Φ τ x) - g (Φ τ y)) := by
      have hsub : (∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s x) ∂volume) -
            ∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s y) ∂volume =
          ∫ s in Ioc 0 τ, Real.exp (-lam * s) * (l (Φ s x) - l (Φ s y)) ∂volume := by
        rw [← integral_sub (hint x) (hint y)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      linarith only [hsub]
    rw [hre]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · calc |∫ s in Ioc 0 τ, Real.exp (-lam * s) * (l (Φ s x) - l (Φ s y)) ∂volume|
          = ‖∫ s in Ioc 0 τ, Real.exp (-lam * s) * (l (Φ s x) - l (Φ s y)) ∂volume‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Ioc 0 τ, ‖Real.exp (-lam * s) * (l (Φ s x) - l (Φ s y))‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ = ∫ s in Ioc 0 τ, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume :=
            integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let C_tail := 2 * M_l / lam + 2 * M_g + 1
  have hC_tail : 0 < C_tail := by positivity
  let T := max 0 (Real.log (4 * C_tail / ε) / lam)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have htail_bd : (2 * M_l / lam + 2 * M_g) * Real.exp (-lam * T) ≤ ε / 4 := by
    have hlog : Real.log (4 * C_tail / ε) ≤ lam * T := by
      have h1 : Real.log (4 * C_tail / ε) / lam ≤ T := le_max_right _ _
      linarith only [(div_le_iff₀ hlam).mp h1]
    have hexp_ge : 4 * C_tail / ε ≤ Real.exp (lam * T) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at this
    have hexp_le : Real.exp (-lam * T) ≤ ε / (4 * C_tail) := by
      rw [show -lam * T = -(lam * T) by ring, Real.exp_neg]
      have h1 := inv_anti₀ (by positivity : 0 < 4 * C_tail / ε) hexp_ge
      rwa [inv_div] at h1
    have h1 : (2 * M_l / lam + 2 * M_g) * Real.exp (-lam * T) ≤ C_tail * (ε / (4 * C_tail)) :=
      mul_le_mul (by dsimp [C_tail]; linarith) hexp_le (Real.exp_pos _).le hC_tail.le
    have h2 : C_tail * (ε / (4 * C_tail)) = ε / 4 := by field_simp [hC_tail.ne']
    linarith only [h1, h2]
  obtain ⟨γ_g, hγg, hg_mod⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / 8) (by positivity)
  let K_lip := L_l * Real.exp (L_f * T) / lam + 1
  have hKlip : 0 < K_lip := by positivity
  let S_d := Real.sqrt (d : ℝ) + 1
  have hSd : 0 < S_d := by positivity
  let δ := min (γ_g / (Real.exp (L_f * T) * S_d)) ((ε / 8) / (K_lip * S_d))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hnorm_xy : hjNorm (x - y) < S_d * δ := by
    have h1 : hjNorm (x - y) ≤ Real.sqrt (d : ℝ) * dist x y := by
      rw [dist_eq_norm]; exact hjNorm_le_sqrt_d_mul_norm _
    have h2 : Real.sqrt (d : ℝ) * dist x y < S_d * δ := by
      have hm1 : Real.sqrt (d : ℝ) * dist x y ≤ S_d * dist x y :=
        mul_le_mul_of_nonneg_right (by dsimp [S_d]; linarith) dist_nonneg
      have hm2 : S_d * dist x y < S_d * δ := mul_lt_mul_of_pos_left hxy hSd
      linarith only [hm1, hm2]
    linarith only [h1, h2]
  have hflow_g : ∀ s ∈ Icc (0 : ℝ) T, |g (Φ s x) - g (Φ s y)| < ε / 8 := fun s hs ↦ by
    have hgr := flow_hjNorm_sub_le hΦ0 hsemi hode hf_lip x y hs.1
    have hexp_mono : Real.exp (L_f * s) ≤ Real.exp (L_f * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLf)
    have hdist : dist (Φ s x) (Φ s y) < γ_g := by
      rw [dist_eq_norm]
      have h1 : hjNorm (Φ s x - Φ s y) ≤ Real.exp (L_f * T) * hjNorm (x - y) :=
        hgr.trans (mul_le_mul_of_nonneg_right hexp_mono (hjNorm_nonneg _))
      have h2 : δ ≤ γ_g / (Real.exp (L_f * T) * S_d) := min_le_left _ _
      have h3 := (le_div_iff₀ (by positivity : 0 < Real.exp (L_f * T) * S_d)).mp h2
      have h4 : Real.exp (L_f * T) * hjNorm (x - y) < Real.exp (L_f * T) * (S_d * δ) :=
        mul_lt_mul_of_pos_left hnorm_xy (Real.exp_pos _)
      exact (norm_le_hjNorm _).trans_lt (by linarith only [h1, h3, h4])
    simpa only [Real.dist_eq] using hg_mod hdist
  have hcost_bd : ∀ {τ : ℝ}, 0 ≤ τ → |stopCost Φ lam l g x τ - stopCost Φ lam l g y τ| ≤ ε / 2 := by
    intro τ hτ
    have hint_abs : ∀ b, IntegrableOn
        (fun s : ℝ ↦ Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)|) (Ioc 0 b) volume := fun b ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((hl_cont.comp (hΦ_cont x)).sub (hl_cont.comp (hΦ_cont y))).abs)).continuousOn
          |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_exp_head : ∀ b, 0 ≤ b → b ≤ T →
        ∫ s in Ioc 0 b, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume ≤ ε / 8 := by
      intro b _ hbT
      have hpt : ∀ s ∈ Ioc 0 b, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ≤
          Real.exp (-lam * s) * (L_l * Real.exp (L_f * T) * hjNorm (x - y)) := fun s hs ↦ by
        have hgr := flow_hjNorm_sub_le hΦ0 hsemi hode hf_lip x y hs.1.le
        have hexp_m : Real.exp (L_f * s) ≤ Real.exp (L_f * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hbT) hLf)
        have hl1 := (hl_lip (Φ s x) (Φ s y)).trans (mul_le_mul_of_nonneg_left
          (hgr.trans (mul_le_mul_of_nonneg_right hexp_m (hjNorm_nonneg _))) hLl)
        exact mul_le_mul_of_nonneg_left (by linarith only [hl1]) (Real.exp_pos _).le
      have hint_e : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s)) (Ioc 0 b) volume :=
        IntegrableOn.mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0)
          Ioc_subset_Ioi_self
      have h1 : ∫ s in Ioc 0 b, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume ≤
          ∫ s in Ioc 0 b, Real.exp (-lam * s) * (L_l * Real.exp (L_f * T) * hjNorm (x - y))
            ∂volume :=
        setIntegral_mono_on (hint_abs b) (hint_e.mul_const _) measurableSet_Ioc hpt
      have h2 : ∫ s in Ioc 0 b, Real.exp (-lam * s) ∂volume ≤ lam⁻¹ := by
        have hle := setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0)
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (show Ioc (0 : ℝ) b ⊆ Ioi 0 from Ioc_subset_Ioi_self).eventuallyLE
        have heq : ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) ∂volume = lam⁻¹ := by
          simpa [mul_zero, Real.exp_zero, neg_neg] using
            integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) (0 : ℝ)
        exact hle.trans_eq heq
      rw [integral_mul_const] at h1
      have hcoeff_nn : 0 ≤ L_l * Real.exp (L_f * T) * hjNorm (x - y) :=
        mul_nonneg (mul_nonneg hLl (Real.exp_pos _).le) (hjNorm_nonneg _)
      have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hcoeff_nn)
      have h4 : δ ≤ (ε / 8) / (K_lip * S_d) := min_le_right _ _
      have h5 := (le_div_iff₀ (by positivity : 0 < K_lip * S_d)).mp h4
      have h6 : (L_l * Real.exp (L_f * T) / lam) * hjNorm (x - y) ≤ K_lip * (S_d * δ) :=
        mul_le_mul (by dsimp [K_lip]; linarith) hnorm_xy.le (hjNorm_nonneg _) hKlip.le
      have h7 : lam⁻¹ * (L_l * Real.exp (L_f * T) * hjNorm (x - y)) =
          (L_l * Real.exp (L_f * T) / lam) * hjNorm (x - y) := by ring
      linarith only [h3, h5, h6, h7]
    have hmain_int : ∫ s in Ioc 0 τ, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume ≤
        ε / 8 + (2 * M_l / lam) * Real.exp (-lam * T) := by
      by_cases hτT : τ ≤ T
      · have hnn : 0 ≤ (2 * M_l / lam) * Real.exp (-lam * T) := by positivity
        linarith only [hint_exp_head τ hτ hτT, hnn]
      · push Not at hτT
        have hunion : Ioc (0 : ℝ) τ = Ioc 0 T ∪ Ioc T τ :=
          (Ioc_union_Ioc_eq_Ioc hT_nn hτT.le).symm
        rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_abs T) ((hint_abs τ).mono_set (Ioc_subset_Ioc_left hT_nn))]
        have hhd := hint_exp_head T hT_nn le_rfl
        have htl : ∫ s in Ioc T τ, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume ≤
            (2 * M_l / lam) * Real.exp (-lam * T) := by
          have hint_eT : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s)) (Ioc T τ) volume :=
            IntegrableOn.mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) T)
              Ioc_subset_Ioi_self
          have h1 : ∫ s in Ioc T τ, Real.exp (-lam * s) * |l (Φ s x) - l (Φ s y)| ∂volume ≤
              ∫ s in Ioc T τ, Real.exp (-lam * s) * (2 * M_l) ∂volume :=
            setIntegral_mono_on ((hint_abs τ).mono_set (Ioc_subset_Ioc_left hT_nn))
              (hint_eT.mul_const _) measurableSet_Ioc fun s _ ↦
                mul_le_mul_of_nonneg_left
                  ((abs_sub _ _).trans (by linarith [hl_bdd (Φ s x), hl_bdd (Φ s y)]))
                  (Real.exp_pos _).le
          have h2 : ∫ s in Ioc T τ, Real.exp (-lam * s) ∂volume ≤
              Real.exp (-lam * T) / lam := by
            have hle := setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) T)
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              (show Ioc T τ ⊆ Ioi T from Ioc_subset_Ioi_self).eventuallyLE
            have heq : ∫ s in Ioi T, Real.exp (-lam * s) ∂volume = Real.exp (-lam * T) / lam := by
              simpa [neg_div_neg_eq] using integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) T
            exact hle.trans_eq heq
          rw [integral_mul_const] at h1
          exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans_eq (by ring)
        linarith only [hhd, htl]
    have hmain_g : Real.exp (-lam * τ) * |g (Φ τ x) - g (Φ τ y)| ≤
        ε / 8 + 2 * M_g * Real.exp (-lam * T) := by
      by_cases hτT : τ ≤ T
      · have he1 : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam, hτ])
        have hg1 := hflow_g τ ⟨hτ, hτT⟩
        have h1 : Real.exp (-lam * τ) * |g (Φ τ x) - g (Φ τ y)| ≤ ε / 8 :=
          (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)).trans (by linarith only [hg1])
        linarith [show 0 ≤ 2 * M_g * Real.exp (-lam * T) by positivity]
      · push Not at hτT
        have heT : Real.exp (-lam * τ) ≤ Real.exp (-lam * T) :=
          Real.exp_le_exp.mpr (by nlinarith [hlam, hτT])
        have hg_bd : |g (Φ τ x) - g (Φ τ y)| ≤ 2 * M_g :=
          (abs_sub _ _).trans (by linarith [hg_bdd (Φ τ x), hg_bdd (Φ τ y)])
        have h1 : Real.exp (-lam * τ) * |g (Φ τ x) - g (Φ τ y)| ≤ 2 * M_g * Real.exp (-lam * T) :=
          (mul_le_mul heT hg_bd (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
        linarith only [h1, hε]
    have hsum := (hcost_diff x y hτ).trans (add_le_add hmain_int hmain_g)
    linarith only [hsum, htail_bd]
  have hlo : stopValue Φ lam l g x - ε / 2 ≤ stopValue Φ lam l g y := by
    refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 : stopValue Φ lam l g x ≤ stopCost Φ lam l g x τ :=
      csInf_le (hbdd x) ⟨τ, hτ, rfl⟩
    have h2 := (abs_le.mp (hcost_bd hτ)).2
    linarith only [h1, h2]
  have hhi : stopValue Φ lam l g y - ε / 2 ≤ stopValue Φ lam l g x := by
    refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 : stopValue Φ lam l g y ≤ stopCost Φ lam l g y τ :=
      csInf_le (hbdd y) ⟨τ, hτ, rfl⟩
    have h2 := (abs_le.mp (hcost_bd hτ)).1
    linarith only [h1, h2]
  rw [Real.dist_eq]
  have : |stopValue Φ lam l g x - stopValue Φ lam l g y| ≤ ε / 2 :=
    abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  linarith only [this, hε]

/-- **Optimal Stopping Value Function is an Obstacle Viscosity Solution**
([bardi1997], Chapter VIII, Theorem 1.1): `stopValue Φ lam l g` is unconditionally a continuous
viscosity solution of `max(V - g, λ V - ⟨f(x), DV⟩ - l(x)) = 0` on `ℝ^d`, without assuming
continuity of `V` or the dynamic programming principle.
Adapted; differs from [bardi1997] in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 1.1, value is obstacle viscosity solution"
  (relation := adapted)]
theorem stopValue_isObstacleViscSol
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {l g : (Fin d → ℝ) → ℝ} {lam M_l M_g L_f L_l : ℝ}
    (hlam : 0 < lam) (hMl : 0 ≤ M_l) (hMg : 0 ≤ M_g) (hLf : 0 ≤ L_f) (hLl : 0 ≤ L_l)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hsemi : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hode : ∀ x, HasDerivAt (fun t ↦ Φ t x) (f x) 0)
    (hf_lip : ∀ x y, hjNorm (f x - f y) ≤ L_f * hjNorm (x - y))
    (hl_cont : Continuous l) (hl_bdd : ∀ x, |l x| ≤ M_l)
    (hl_lip : ∀ x y, |l x - l y| ≤ L_l * hjNorm (x - y))
    (hg_uc : UniformContinuous g) (hg_bdd : ∀ x, |g x| ≤ M_g) :
    IsObstacleViscSol lam (fun x p ↦ -dotProduct (f x) p - l x) g (stopValue Φ lam l g) := by
  set V := stopValue Φ lam l g
  have hV_cont : Continuous V :=
    (stopValue_uniformContinuous hlam hMl hMg hLf hLl hΦ0 hsemi hΦ_cont hode hf_lip
      hl_cont hl_bdd hl_lip hg_uc hg_bdd).continuous
  have hV_sub : IsObstacleSubsol lam (fun x p ↦ -dotProduct (f x) p - l x) g V := by
    intro x₀ φ q hφ hmax
    have hle_g : V x₀ ≤ g x₀ :=
      stopValue_le_obstacle hlam hMl hMg hΦ0 hΦ_cont hl_cont hl_bdd hg_bdd x₀
    refine max_le (by linarith) ?_
    have hderiv_φ : HasDerivAt (fun t ↦ φ (Φ t x₀)) (dotProduct (f x₀) q) 0 := by
      have hc := (hΦ0 x₀ ▸ hφ).comp_hasDerivAt 0 (hode x₀)
      refine hc.congr_deriv ?_
      simp only [dotCLM_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcont_l : Continuous (fun s : ℝ ↦ Real.exp (-lam * s) * l (Φ s x₀)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hl_cont.comp (hΦ_cont x₀))
    have hderiv_int : HasDerivAt
        (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) (l x₀) 0 := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hcont_l.intervalIntegrable 0 0)
        (hcont_l.stronglyMeasurableAtFilter volume (𝓝 0))
        hcont_l.continuousAt
      simpa [mul_zero, Real.exp_zero, hΦ0 x₀] using h
    have hderiv_e : HasDerivAt (fun t ↦ Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀))
        (dotProduct (f x₀) q) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
        simpa [mul_zero, Real.exp_zero] using hlin.exp
      have hm := (h1.mul (hderiv_φ.sub_const (φ x₀))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact hm.congr_deriv (by simp [hΦ0 x₀])
    have hderiv_rhs : HasDerivAt (fun t ↦
        (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) +
        Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀) - (1 - Real.exp (-lam * t)) * V x₀)
        (l x₀ + dotProduct (f x₀) q - lam * V x₀) 0 := by
      have he : HasDerivAt (fun t ↦ (1 - Real.exp (-lam * t)) * V x₀) (lam * V x₀) 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          (by have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 0 := by
                simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
              simpa [mul_zero, Real.exp_zero] using hlin.exp :
            HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0)
        simpa [mul_zero, Real.exp_zero, zero_sub, neg_neg] using h1.mul_const (V x₀)
      exact (hderiv_int.add hderiv_e).sub he
    have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤
        ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) +
        Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀) - (1 - Real.exp (-lam * t)) * V x₀) / t := by
      have hφ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), V (Φ t x₀) - φ (Φ t x₀) ≤ V x₀ - φ x₀ := by
        have hc : Tendsto (fun t ↦ Φ t x₀) (𝓝[>] 0) (𝓝 x₀) := by
          have := (hΦ_cont x₀).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [hΦ0 x₀] at this
        exact hc.eventually hmax
      filter_upwards [self_mem_nhdsWithin, hφ_ev] with t ht hvt
      refine div_nonneg ?_ ht.le
      have hdpp := (stopValue_dpp hlam hMl hMg hsemi hΦ_cont hl_cont hl_bdd hg_bdd x₀ ht.le)
        |>.le.trans (min_le_right _ _)
      rw [intervalIntegral.integral_of_le ht.le]
      have h1 := mul_le_mul_of_nonneg_left (show V (Φ t x₀) - V x₀ ≤ φ (Φ t x₀) - φ x₀ by linarith)
        (Real.exp_pos (-lam * t)).le
      linarith
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hderiv_rhs).mono_left
      (nhdsWithin_mono 0 (fun t (ht : 0 < t) ↦ ht.ne'))
    have hlim' : Tendsto (fun t : ℝ ↦
        ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) +
        Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀) - (1 - Real.exp (-lam * t)) * V x₀) / t)
        (𝓝[>] 0) (𝓝 (l x₀ + dotProduct (f x₀) q - lam * V x₀)) := by
      refine hlim.congr fun t ↦ ?_
      simp [slope_def_field, hΦ0 x₀, sub_self, mul_zero]
    have hge := ge_of_tendsto hlim' hnonneg
    linarith
  have hV_sup : IsObstacleSupersol lam (fun x p ↦ -dotProduct (f x) p - l x) g V := by
    intro x₀ φ q hφ hmin
    dsimp only [obstacleOp]
    by_cases hge : g x₀ ≤ V x₀
    · exact le_max_of_le_left (by linarith)
    · push Not at hge
      refine le_max_of_le_right ?_
      -- On `{V < g}`, for small `h > 0`, `stopCost x₀ τ > V x₀ + gap` for all `τ ∈ [0, h]`.
      set gap := (g x₀ - V x₀) / 2
      have hgap : 0 < gap := by dsimp [gap]; linarith
      have hcont_l : Continuous (fun s : ℝ ↦ Real.exp (-lam * s) * l (Φ s x₀)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hl_cont.comp (hΦ_cont x₀))
      have hsc_cont : ContinuousOn (stopCost Φ lam l g x₀) (Ici 0) := by
        have h1 : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (-lam * s) * l (Φ s x₀)) :=
          intervalIntegral.continuous_primitive (fun a b ↦ hcont_l.intervalIntegrable a b) 0
        have h1' : ContinuousOn
            (fun τ ↦ ∫ s in Ioc 0 τ, Real.exp (-lam * s) * l (Φ s x₀) ∂volume) (Ici 0) :=
          h1.continuousOn.congr fun τ hτ ↦ (intervalIntegral.integral_of_le hτ).symm
        exact h1'.add ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hg_uc.continuous.comp (hΦ_cont x₀))).continuousOn
      have h0_gt : V x₀ + gap < stopCost Φ lam l g x₀ 0 := by
        simp [stopCost, hΦ0 x₀]; dsimp [gap]; linarith
      obtain ⟨h₀, hh₀, hfar⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hsc_cont 0 le_rfl).eventually (lt_mem_nhds h0_gt))
      have hderiv_φ : HasDerivAt (fun t ↦ φ (Φ t x₀)) (dotProduct (f x₀) q) 0 := by
        have hc := (hΦ0 x₀ ▸ hφ).comp_hasDerivAt 0 (hode x₀)
        refine hc.congr_deriv ?_
        simp only [dotCLM_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hderiv_int : HasDerivAt
          (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) (l x₀) 0 := by
        have h := intervalIntegral.integral_hasDerivAt_right
          (hcont_l.intervalIntegrable 0 0)
          (hcont_l.stronglyMeasurableAtFilter volume (𝓝 0))
          hcont_l.continuousAt
        simpa [mul_zero, Real.exp_zero, hΦ0 x₀] using h
      have hderiv_e : HasDerivAt (fun t ↦ Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀))
          (dotProduct (f x₀) q) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
          simpa [mul_zero, Real.exp_zero] using hlin.exp
        have hm := (h1.mul (hderiv_φ.sub_const (φ x₀))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        exact hm.congr_deriv (by simp [hΦ0 x₀])
      have hderiv_rhs : HasDerivAt (fun t ↦
          (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) +
          Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀) - (1 - Real.exp (-lam * t)) * V x₀)
          (l x₀ + dotProduct (f x₀) q - lam * V x₀) 0 := by
        have he : HasDerivAt (fun t ↦ (1 - Real.exp (-lam * t)) * V x₀) (lam * V x₀) 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
            (by have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 0 := by
                  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
                simpa [mul_zero, Real.exp_zero] using hlin.exp :
              HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0)
          simpa [mul_zero, Real.exp_zero, zero_sub, neg_neg] using h1.mul_const (V x₀)
        exact (hderiv_int.add hderiv_e).sub he
      have hnonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) +
          Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀) -
            (1 - Real.exp (-lam * t)) * V x₀) / t ≤ 0 := by
        have hφ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), V x₀ - φ x₀ ≤ V (Φ t x₀) - φ (Φ t x₀) := by
          have hc : Tendsto (fun t ↦ Φ t x₀) (𝓝[>] 0) (𝓝 x₀) := by
            have := (hΦ_cont x₀).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
              (nhdsWithin_le_nhds (s := Ioi 0))
            rwa [hΦ0 x₀] at this
          exact hc.eventually hmin
        filter_upwards [Ioo_mem_nhdsGT hh₀, hφ_ev] with t ht hvt
        refine div_nonpos_of_nonpos_of_nonneg ?_ ht.1.le
        have hinf_ge : V x₀ + gap ≤ sInf (stopCost Φ lam l g x₀ '' Icc 0 t) := by
          refine le_csInf ⟨_, 0, ⟨le_rfl, ht.1.le⟩, rfl⟩ ?_
          rintro _ ⟨s, hs, rfl⟩
          exact (hfar ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1];
                           exact hs.2.trans_lt ht.2, hs.1⟩).le
        have hdpp := stopValue_dpp hlam hMl hMg hsemi hΦ_cont hl_cont hl_bdd hg_bdd x₀ ht.1.le
        have hcont_eq : V x₀ = (∫ s in Ioc 0 t, Real.exp (-lam * s) * l (Φ s x₀) ∂volume) +
            Real.exp (-lam * t) * V (Φ t x₀) := by
          rcases min_cases (sInf (stopCost Φ lam l g x₀ '' Icc 0 t))
            ((∫ s in Ioc 0 t, Real.exp (-lam * s) * l (Φ s x₀) ∂volume) +
              Real.exp (-lam * t) * V (Φ t x₀)) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
          · rw [hmin_eq] at hdpp; linarith
          · rwa [hmin_eq] at hdpp
        rw [intervalIntegral.integral_of_le ht.1.le]
        have h1 := mul_le_mul_of_nonneg_left
          (show φ (Φ t x₀) - φ x₀ ≤ V (Φ t x₀) - V x₀ by linarith) (Real.exp_pos (-lam * t)).le
        linarith
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hderiv_rhs).mono_left
        (nhdsWithin_mono 0 (fun t (ht : 0 < t) ↦ ht.ne'))
      have hlim' : Tendsto (fun t : ℝ ↦
          ((∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * l (Φ s x₀)) +
          Real.exp (-lam * t) * (φ (Φ t x₀) - φ x₀) - (1 - Real.exp (-lam * t)) * V x₀) / t)
          (𝓝[>] 0) (𝓝 (l x₀ + dotProduct (f x₀) q - lam * V x₀)) := by
        refine hlim.congr fun t ↦ ?_
        simp [slope_def_field, hΦ0 x₀, sub_self, mul_zero]
      have hle := le_of_tendsto hlim' hnonpos
      linarith
  exact ⟨hV_cont, hV_sub, hV_sup⟩

/-- **Unique Obstacle Viscosity Solution Characterization of Optimal Stopping:**
`stopValue Φ lam l g` is the **unique** bounded continuous viscosity solution of
`max(V - g, λ V - ⟨f(x), DV⟩ - l(x)) = 0` on `ℝ^d` ([bardi1997], Chapter VIII, Theorem 1.1),
with **no** assumed continuity of `stopValue` or dynamic programming principle.
Adapted; differs from [bardi1997] in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 1.1, optimal stopping verification"
  (relation := adapted)]
theorem optimal_stopping_is_unique_obstacle_sol
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {l g : (Fin d → ℝ) → ℝ} {lam M_l M_g L_f L_l : ℝ}
    (hlam : 0 < lam) (hMl : 0 ≤ M_l) (hMg : 0 ≤ M_g) (hLf : 0 ≤ L_f) (hLl : 0 ≤ L_l)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hsemi : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_cont : ∀ x, Continuous (fun t ↦ Φ t x))
    (hode : ∀ x, HasDerivAt (fun t ↦ Φ t x) (f x) 0)
    (hf_bdd : ∃ M_f ≥ 0, ∀ x, hjNorm (f x) ≤ M_f)
    (hf_lip : ∀ x y, hjNorm (f x - f y) ≤ L_f * hjNorm (x - y))
    (hl_cont : Continuous l) (hl_bdd : ∀ x, |l x| ≤ M_l)
    (hl_lip : ∀ x y, |l x - l y| ≤ L_l * hjNorm (x - y))
    (hg_uc : UniformContinuous g) (hg_bdd : ∀ x, |g x| ≤ M_g)
    {W : (Fin d → ℝ) → ℝ} {M_W : ℝ} (hMW : 0 ≤ M_W) (hW_bdd : ∀ x, |W x| ≤ M_W)
    (hW_sol : IsObstacleViscSol lam (fun x p ↦ -dotProduct (f x) p - l x) g W) :
    ∀ x : Fin d → ℝ, W x = stopValue Φ lam l g x := by
  set V := stopValue Φ lam l g
  have hV_sol := stopValue_isObstacleViscSol hlam hMl hMg hLf hLl hΦ0 hsemi hΦ_cont hode hf_lip
    hl_cont hl_bdd hl_lip hg_uc hg_bdd
  have hV_bdd : ∀ x, |V x| ≤ M_l / lam + M_g := fun x ↦ by
    have hlo : -(M_l / lam + M_g) ≤ V x := by
      refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact stopCost_lower_bound hlam hMl hMg hΦ_cont hl_cont hl_bdd hg_bdd x hτ
    have hhi : V x ≤ M_l / lam + M_g := by
      have hle := stopValue_le_obstacle hlam hMl hMg hΦ0 hΦ_cont hl_cont hl_bdd hg_bdd x
      linarith [(abs_le.mp (hg_bdd x)).2, div_nonneg hMl hlam.le]
    exact abs_le.mpr ⟨hlo, hhi⟩
  obtain ⟨M_f, hMf, hf_bdd⟩ := hf_bdd
  have hH_x : ∀ x y p : Fin d → ℝ,
      |(-dotProduct (f x) p - l x) - (-dotProduct (f y) p - l y)| ≤
        max L_f L_l * (1 + hjNorm p) * hjNorm (x - y) := fun x y p ↦ by
    have h1 : (-dotProduct (f x) p - l x) - (-dotProduct (f y) p - l y) =
        dotProduct (f y - f x) p + (l y - l x) := by
      simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    rw [h1]
    have hd := (abs_add_le _ _).trans
      (add_le_add (abs_dotProduct_le_hjNorm (f y - f x) p) (hl_lip y x))
    rw [hjNorm_sub_comm y x] at hd
    have hfv := mul_le_mul_of_nonneg_right (hf_lip y x) (hjNorm_nonneg p)
    rw [hjNorm_sub_comm y x] at hfv
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left L_f L_l) (hjNorm_nonneg (x - y))) (hjNorm_nonneg p)
    have hm2 := mul_le_mul_of_nonneg_right (le_max_right L_f L_l) (hjNorm_nonneg (x - y))
    have hsum : max L_f L_l * hjNorm (x - y) * hjNorm p + max L_f L_l * hjNorm (x - y) =
        max L_f L_l * (1 + hjNorm p) * hjNorm (x - y) := by ring
    have hd' : |dotProduct (f y - f x) p + (l y - l x)| ≤
        hjNorm (f y - f x) * hjNorm p + L_l * hjNorm (x - y) := hd
    linarith only [hd', hfv, hm1, hm2, hsum]
  have hH_p : ∀ x p q : Fin d → ℝ,
      |(-dotProduct (f x) p - l x) - (-dotProduct (f x) q - l x)| ≤ M_f * hjNorm (p - q) :=
    fun x p q ↦ by
      have heq_f : (-dotProduct (f x) p - l x) - (-dotProduct (f x) q - l x) =
          dotProduct (f x) (q - p) := by
        simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq_f]
      have h1 := abs_dotProduct_le_hjNorm (f x) (q - p)
      rw [hjNorm_sub_comm q p] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hf_bdd x) (hjNorm_nonneg _))
  exact obstacle_uniqueness hlam (hLf.trans (le_max_left _ _)) hMf
    (hMW.trans (le_max_left _ _)) hg_uc hH_x hH_p
    (fun x ↦ (hW_bdd x).trans (le_max_left _ _))
    (fun x ↦ (hV_bdd x).trans (le_max_right _ _))
    hW_sol hV_sol

end OptimizationDynamics.PDE.Viscosity.Obstacle
