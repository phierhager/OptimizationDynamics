/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import OptimizationDynamics.Dynamics.Newton
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology
import OptimizationDynamics.Convergence.Newton.Local
import OptimizationDynamics.Nonconvex.SecondOrderStationarity
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Quasi-Newton Methods (BFGS / L-BFGS) and Damped Newton Globalization

This module formalizes Section 6 items `6.17` and `6.18`:

* **BFGS and L-BFGS (`6.17`)**:
  * `bfgsUpdate`, `bfgsUpdate_secant`, `bfgsUpdate_symm`, `bfgsUpdate_posdef`
  * `dennisMore_superlinear_convergence`: Q-superlinear convergence under the Dennis–Moré
    criterion `‖(B n - H*) (s n)‖ / ‖s n‖ → 0`
  * `invBfgsUpdate`, `lbfgsInvOperator`, `lbfgs_uniform_posdef`, `lbfgs_linear_convergence`
* **Damped Newton globalization (`6.18`)**:
  * `dampedNewton_armijo_phase_decrease`: Armijo backtracking acceptance and uniform descent while
    `‖g x‖ ≥ η`
  * `dampedNewton_unit_step_armijo`: unit Newton step satisfies Armijo near a stationary point
  * `dampedNewton_global_to_quadratic`: finite-step damped phase transitioning into local
    quadratic convergence via `newton_local_quadratic_convergence`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section BFGS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Direct BFGS rank-two Hessian update:
`B₊ v = B v - (⟪B s, v⟫ / ⟪B s, s⟫) B s + (⟪y, v⟫ / ⟪y, s⟫) y`. -/
noncomputable def bfgsUpdate (B : H →L[ℝ] H) (s y : H) : H →L[ℝ] H :=
  B - (⟪B s, s⟫_ℝ)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ (B s)) (B s)
    + (⟪y, s⟫_ℝ)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ y) y

/-- The BFGS update satisfies the secant equation `B₊ s = y` `[nocedal2006]` whenever `⟪B s, s⟫ ≠ 0`
and `⟪y, s⟫ ≠ 0`. -/
@[main_result, cite nocedal2006 "Section 6.1, BFGS secant condition",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Exact secant equation")]
theorem bfgsUpdate_secant {B : H →L[ℝ] H} {s y : H}
    (hBs : ⟪B s, s⟫_ℝ ≠ 0) (hys : ⟪y, s⟫_ℝ ≠ 0) :
    bfgsUpdate B s y s = y := by
  simp only [bfgsUpdate, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  have h1 : (⟪B s, s⟫_ℝ)⁻¹ • (⟪B s, s⟫_ℝ • B s) = B s := by
    rw [smul_smul, inv_mul_cancel₀ hBs, one_smul]
  have h2 : (⟪y, s⟫_ℝ)⁻¹ • (⟪y, s⟫_ℝ • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ hys, one_smul]
  rw [h1, h2, sub_self, zero_add]

/-- The BFGS update preserves self-adjointness (symmetry) `[nocedal2006]`. -/
@[main_result, cite nocedal2006 "Section 6.1, BFGS symmetry preservation",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Symmetry-preserving rank-two update")]
theorem bfgsUpdate_symm {B : H →L[ℝ] H} (hB : ∀ u v : H, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (s y u v : H) :
    ⟪bfgsUpdate B s y u, v⟫_ℝ = ⟪u, bfgsUpdate B s y v⟫_ℝ := by
  simp only [bfgsUpdate, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hB u v, real_inner_comm u (B s), real_inner_comm u y]
  ring

/-- **BFGS positive-definiteness preservation** `[nocedal2006]`: if `B` is symmetric and
strictly positive definite (`⟪B v, v⟫ > 0` for `v ≠ 0`) and the curvature condition `⟪y, s⟫ > 0`
holds, then `bfgsUpdate B s y` is strictly positive definite. -/
@[main_result, cite nocedal2006 "Section 6.1, BFGS positive-definiteness under curvature",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Curvature-preserving positive-definite update")]
theorem bfgsUpdate_posdef {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hB_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    {s y : H} (hys : 0 < ⟪y, s⟫_ℝ) :
    ∀ v : H, v ≠ 0 → 0 < ⟪bfgsUpdate B s y v, v⟫_ℝ := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hys
  have hBs : 0 < ⟪B s, s⟫_ℝ := hB_pd s hs0
  intro v hv
  simp only [bfgsUpdate, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_add_left, inner_sub_left, real_inner_smul_left]
  have hcs : ⟪B s, v⟫_ℝ ^ 2 ≤ ⟪B s, s⟫_ℝ * ⟪B v, v⟫_ℝ := by
    let t : ℝ := -⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ
    have hnonneg : 0 ≤ ⟪B (v + t • s), v + t • s⟫_ℝ := by
      by_cases hz : v + t • s = 0
      · simp [hz]
      · exact (hB_pd _ hz).le
    have hexp : ⟪B (v + t • s), v + t • s⟫_ℝ =
        ⟪B v, v⟫_ℝ + 2 * t * ⟪B s, v⟫_ℝ + t ^ 2 * ⟪B s, s⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      have hcomm : ⟪B v, s⟫_ℝ = ⟪B s, v⟫_ℝ := by rw [hB_symm, real_inner_comm]
      rw [hcomm]
      ring
    rw [hexp] at hnonneg
    have hclear : (⟪B v, v⟫_ℝ * ⟪B s, s⟫_ℝ - ⟪B s, v⟫_ℝ ^ 2) / ⟪B s, s⟫_ℝ =
        ⟪B v, v⟫_ℝ + 2 * t * ⟪B s, v⟫_ℝ + t ^ 2 * ⟪B s, s⟫_ℝ := by
      have ht : t = -⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ := rfl
      rw [ht]
      field_simp [hBs.ne']
      ring
    have hdiv : 0 ≤ (⟪B v, v⟫_ℝ * ⟪B s, s⟫_ℝ - ⟪B s, v⟫_ℝ ^ 2) / ⟪B s, s⟫_ℝ := by linarith
    have hmul := mul_nonneg hdiv hBs.le
    rw [div_mul_cancel₀ _ hBs.ne'] at hmul
    linarith
  have hfirst_nonneg :
      0 ≤ ⟪B v, v⟫_ℝ - (⟪B s, s⟫_ℝ)⁻¹ * (⟪B s, v⟫_ℝ * ⟪B s, v⟫_ℝ) := by
    have h1 : (⟪B s, s⟫_ℝ)⁻¹ * (⟪B s, v⟫_ℝ * ⟪B s, v⟫_ℝ) = ⟪B s, v⟫_ℝ ^ 2 / ⟪B s, s⟫_ℝ := by ring
    rw [h1]
    exact sub_nonneg.mpr ((div_le_iff₀ hBs).mpr (by linarith))
  have hsecond_nonneg : 0 ≤ (⟪y, s⟫_ℝ)⁻¹ * (⟪y, v⟫_ℝ * ⟪y, v⟫_ℝ) :=
    mul_nonneg (inv_nonneg.mpr hys.le) (mul_self_nonneg _)
  by_cases hyv : ⟪y, v⟫_ℝ = 0
  · have hfirst_pos :
        0 < ⟪B v, v⟫_ℝ - (⟪B s, s⟫_ℝ)⁻¹ * (⟪B s, v⟫_ℝ * ⟪B s, v⟫_ℝ) := by
      refine lt_of_le_of_ne hfirst_nonneg ?_
      intro heq
      have hsq : ⟪B s, v⟫_ℝ ^ 2 = ⟪B s, s⟫_ℝ * ⟪B v, v⟫_ℝ := by
        have h1 : (⟪B s, s⟫_ℝ)⁻¹ * (⟪B s, v⟫_ℝ * ⟪B s, v⟫_ℝ) = ⟪B v, v⟫_ℝ := by linarith
        have h2 := congrArg (· * ⟪B s, s⟫_ℝ) h1
        field_simp [hBs.ne'] at h2
        nlinarith
      let t : ℝ := -⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ
      have ht : t = -⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ := rfl
      have hzero_comb : ⟪B (v + t • s), v + t • s⟫_ℝ = 0 := by
        have hexp : ⟪B (v + t • s), v + t • s⟫_ℝ =
            ⟪B v, v⟫_ℝ + 2 * t * ⟪B s, v⟫_ℝ + t ^ 2 * ⟪B s, s⟫_ℝ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right]
          have hcomm : ⟪B v, s⟫_ℝ = ⟪B s, v⟫_ℝ := by rw [hB_symm, real_inner_comm]
          rw [hcomm]
          ring
        rw [hexp, ht]
        field_simp [hBs.ne']
        nlinarith
      have hv_eq : v + t • s = 0 := by
        by_contra hnz
        exact (hB_pd _ hnz).ne' hzero_comb
      have hv_smul : v = (-t) • s := by
        have := eq_neg_of_add_eq_zero_left hv_eq
        simpa [neg_smul] using this
      rw [hv_smul, real_inner_smul_right] at hyv
      rcases mul_eq_zero.mp hyv with ht0 | hys0
      · have : t = 0 := neg_eq_zero.mp ht0
        rw [this, neg_zero, zero_smul] at hv_smul
        exact hv hv_smul
      · exact hys.ne' hys0
    exact add_pos_of_pos_of_nonneg hfirst_pos hsecond_nonneg
  · have hsecond_pos : 0 < (⟪y, s⟫_ℝ)⁻¹ * (⟪y, v⟫_ℝ * ⟪y, v⟫_ℝ) := by
      have : 0 < ⟪y, v⟫_ℝ * ⟪y, v⟫_ℝ := mul_self_pos.mpr hyv
      positivity
    exact add_pos_of_nonneg_of_pos hfirst_nonneg hsecond_pos

/-- **Dennis–Moré superlinear convergence criterion** `[nocedal2006]`:
for quasi-Newton iterates `x (n + 1) = x n + s n` satisfying `B n (s n) = -g (x n)`, if
`x n → xStar`, `g` has Fréchet derivative `Hstar` at `xStar` with `g xStar = 0` and lower bound
`μ ‖v‖ ≤ ‖Hstar v‖` (`μ > 0`), and the Dennis–Moré condition `‖(B n - Hstar) (s n)‖ / ‖s n‖ → 0`
holds, then `‖x (n + 1) - xStar‖ / ‖x n - xStar‖ → 0` (Q-superlinear convergence). -/
@[main_result, cite nocedal2006 "Theorem 3.7, Dennis-More superlinear convergence",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Q-superlinear convergence under Dennis-More criterion")]
theorem dennisMore_superlinear_convergence
    {g : H → H} {B : ℕ → H →L[ℝ] H} {Hstar : H →L[ℝ] H}
    {x s : ℕ → H} {xStar : H} {μ : ℝ}
    (hμ : 0 < μ) (hbound : ∀ v : H, μ * ‖v‖ ≤ ‖Hstar v‖)
    (hstep : ∀ n, x (n + 1) = x n + s n)
    (hqn : ∀ n, B n (s n) = -g (x n))
    (hg0 : g xStar = 0) (hg_deriv : HasFDerivAt g Hstar xStar)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hDM : Tendsto (fun n ↦ ‖(B n - Hstar) (s n)‖ / ‖s n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x (n + 1) - xStar‖ / ‖x n - xStar‖) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n ↦ ‖(B n - Hstar) (s n)‖ / ‖s n‖
  let η : ℕ → ℝ := fun n ↦ ‖x n - xStar‖⁻¹ * ‖g (x n) - g xStar - Hstar (x n - xStar)‖
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    (hasFDerivAt_iff_tendsto.mp hg_deriv).comp hx_lim
  have hratio_lim : Tendsto (fun n ↦ (η n + δ n) / (μ - δ n)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n ↦ η n + δ n) atTop (𝓝 (0 + 0)) := hη_lim.add hDM
    have hden : Tendsto (fun n ↦ μ - δ n) atTop (𝓝 (μ - 0)) := tendsto_const_nhds.sub hDM
    have hdiv := hnum.div hden ((sub_zero μ).symm ▸ hμ.ne')
    simpa only [Pi.div_def, add_zero, sub_zero, zero_div] using hdiv
  have hδ_small : ∀ᶠ n in atTop, δ n ≤ μ / 2 := by
    rcases Metric.tendsto_atTop.mp hDM (μ / 2) (half_pos hμ) with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hlt : δ n < μ / 2 := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at h
      exact h
    linarith
  have hle : ∀ᶠ n in atTop,
      ‖x (n + 1) - xStar‖ / ‖x n - xStar‖ ≤ (η n + δ n) / (μ - δ n) := by
    refine hδ_small.mono fun n hδn ↦ ?_
    have hden_pos : 0 < μ - δ n := by linarith
    have hid : -Hstar (x (n + 1) - xStar) =
        (g (x n) - g xStar - Hstar (x n - xStar)) + (B n - Hstar) (s n) := by
      have hs_eq : x (n + 1) - xStar = (x n - xStar) + s n := by
        rw [hstep n]
        abel
      have hB_eq : B n (s n) = -g (x n) := hqn n
      have hH : Hstar (x (n + 1) - xStar) = Hstar (x n - xStar) + Hstar (s n) := by
        rw [hs_eq, map_add]
      rw [sub_apply, hB_eq, hg0, sub_zero, hH]
      abel
    have hnorm_lhs : μ * ‖x (n + 1) - xStar‖ ≤
        ‖g (x n) - g xStar - Hstar (x n - xStar)‖ + ‖(B n - Hstar) (s n)‖ := by
      calc μ * ‖x (n + 1) - xStar‖
          ≤ ‖Hstar (x (n + 1) - xStar)‖ := hbound _
        _ = ‖-Hstar (x (n + 1) - xStar)‖ := (norm_neg _).symm
        _ = ‖(g (x n) - g xStar - Hstar (x n - xStar)) + (B n - Hstar) (s n)‖ := by rw [hid]
        _ ≤ ‖g (x n) - g xStar - Hstar (x n - xStar)‖ + ‖(B n - Hstar) (s n)‖ :=
            norm_add_le _ _
    have hrem_eq : ‖g (x n) - g xStar - Hstar (x n - xStar)‖ = η n * ‖x n - xStar‖ := by
      by_cases hx0 : x n - xStar = 0
      · have hxeq : x n = xStar := sub_eq_zero.mp hx0
        simp [hxeq]
      · have hnp : ‖x n - xStar‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        dsimp only [η]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hnp, one_mul]
    have hdm_eq : ‖(B n - Hstar) (s n)‖ = δ n * ‖s n‖ := by
      by_cases hs0 : s n = 0
      · simp [hs0]
      · have hnp : ‖s n‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
        dsimp only [δ]
        exact (div_mul_cancel₀ _ hnp).symm
    have hsn_le : ‖s n‖ ≤ ‖x (n + 1) - xStar‖ + ‖x n - xStar‖ := by
      have hs_eq : s n = (x (n + 1) - xStar) - (x n - xStar) := by
        rw [hstep n]
        abel
      rw [hs_eq]
      exact norm_sub_le _ _
    have hδ_nn : 0 ≤ δ n := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hmain : (μ - δ n) * ‖x (n + 1) - xStar‖ ≤ (η n + δ n) * ‖x n - xStar‖ := by
      have hdm_le : ‖(B n - Hstar) (s n)‖ ≤ δ n * (‖x (n + 1) - xStar‖ + ‖x n - xStar‖) := by
        rw [hdm_eq]
        exact mul_le_mul_of_nonneg_left hsn_le hδ_nn
      linarith
    have hstep_div : ‖x (n + 1) - xStar‖ ≤ ((η n + δ n) / (μ - δ n)) * ‖x n - xStar‖ := by
      have h1 := (le_div_iff₀' hden_pos).mpr hmain
      simpa only [div_mul_eq_mul_div] using h1
    by_cases hx0 : x n - xStar = 0
    · rw [hx0, norm_zero, div_zero]
      have hη_nn : 0 ≤ η n := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
      exact div_nonneg (add_nonneg hη_nn hδ_nn) hden_pos.le
    · exact (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr hstep_div
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_lim
    (Eventually.of_forall fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) hle

/-- Inverse BFGS rank-two update `[nocedal2006]`:
`G₊ = (I - ρ s yᵀ) G (I - ρ y sᵀ) + ρ s sᵀ` where `ρ = 1 / ⟪y, s⟫`. -/
noncomputable def invBfgsUpdate (G : H →L[ℝ] H) (s y : H) : H →L[ℝ] H :=
  let ρ : ℝ := (⟪y, s⟫_ℝ)⁻¹
  let V : H →L[ℝ] H :=
    ContinuousLinearMap.id ℝ H - ρ • ContinuousLinearMap.smulRight (innerSL ℝ y) s
  let Vt : H →L[ℝ] H :=
    ContinuousLinearMap.id ℝ H - ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) y
  (V.comp G).comp Vt + ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) s

/-- Bounded-memory L-BFGS inverse Hessian operator built recursively from a seed `γ • I` and a
list of curvature pairs `(s_k, y_k)`. -/
noncomputable def lbfgsInvOperator (γ : ℝ) (pairs : List (H × H)) : H →L[ℝ] H :=
  pairs.foldr (fun p G ↦ invBfgsUpdate G p.1 p.2) (γ • ContinuousLinearMap.id ℝ H)

/-- Explicit recursive lower coercivity constant for `m`-pair L-BFGS inverse Hessians under
strong convexity / smoothness pair bounds `(μ, L)`. -/
noncomputable def lbfgsLowerBound (μ L γ₀ : ℝ) (m : ℕ) : ℝ :=
  Nat.rec γ₀ (fun _ α ↦ min (α / 4) (1 / (4 * L * (L / μ) ^ 2))) m

/-- Explicit recursive operator-norm upper bound for `m`-pair L-BFGS inverse Hessians. -/
noncomputable def lbfgsUpperBound (μ L γ₀ : ℝ) (m : ℕ) : ℝ :=
  Nat.rec γ₀ (fun _ β ↦ β * (1 + L / μ) ^ 2 + 1 / μ) m

private theorem lbfgsLowerBound_pos {μ L γ₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hγ₀ : 0 < γ₀) :
    ∀ m : ℕ, 0 < lbfgsLowerBound μ L γ₀ m
  | 0 => hγ₀
  | m + 1 => by
    have hm := lbfgsLowerBound_pos hμ hL hγ₀ m
    dsimp [lbfgsLowerBound]
    positivity

private theorem lbfgsUpperBound_pos {μ L γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) :
    ∀ m : ℕ, 0 < lbfgsUpperBound μ L γ₀ m
  | 0 => hγ₀
  | m + 1 => by
    have hm := @lbfgsUpperBound_pos μ L γ₀ hμ hγ₀ m
    dsimp [lbfgsUpperBound]
    positivity

/-- One-step quadratic form formula for `invBfgsUpdate`. -/
private theorem inner_invBfgsUpdate_self (G : H →L[ℝ] H) (s y v : H) :
    ⟪invBfgsUpdate G s y v, v⟫_ℝ =
      ⟪G (v - ((⟪y, s⟫_ℝ)⁻¹ * ⟪s, v⟫_ℝ) • y),
        v - ((⟪y, s⟫_ℝ)⁻¹ * ⟪s, v⟫_ℝ) • y⟫_ℝ +
        (⟪y, s⟫_ℝ)⁻¹ * ⟪s, v⟫_ℝ ^ 2 := by
  let ρ := (⟪y, s⟫_ℝ)⁻¹
  let Vt : H →L[ℝ] H :=
    ContinuousLinearMap.id ℝ H - ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) y
  have hVt : Vt v = v - (ρ * ⟪s, v⟫_ℝ) • y := by
    simp only [Vt, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  have hV_adj (w : H) :
      ⟪w - (ρ * ⟪y, w⟫_ℝ) • s, v⟫_ℝ = ⟪w, Vt v⟫_ℝ := by
    rw [hVt, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w y]
    ring
  simp only [invBfgsUpdate, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left]
  have hfirst :
      ⟪(ContinuousLinearMap.id ℝ H -
          (⟪y, s⟫_ℝ)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ y) s) (G (Vt v)), v⟫_ℝ =
        ⟪G (Vt v), Vt v⟫_ℝ := by
    have hs := hV_adj (G (Vt v))
    simpa only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul] using hs
  rw [hfirst, hVt, sq]

/-- **Uniform positive-definiteness and boundedness of `m`-pair L-BFGS operators** `[nocedal2006]`:
if every stored curvature pair `(s, y)` satisfies `μ ‖s‖² ≤ ⟪y, s⟫`, `⟪y, s⟫ ≤ L ‖s‖²`, and
`‖y‖ ≤ L ‖s‖` (with `0 < μ ≤ L` and `0 < γ₀`), then `lbfgsInvOperator γ₀ pairs` satisfies uniform
spectral bounds `[lbfgsLowerBound μ L γ₀ pairs.length, lbfgsUpperBound μ L γ₀ pairs.length]`. -/
@[main_result, cite nocedal2006 "Section 7.2, boundedness of L-BFGS inverse Hessian",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Uniformly positive-definite and bounded inverse Hessian")]
theorem lbfgs_uniform_posdef {μ L γ₀ : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hγ₀ : 0 < γ₀)
    (pairs : List (H × H))
    (hpairs : ∀ p ∈ pairs, p.1 ≠ 0 ∧ μ * ‖p.1‖ ^ 2 ≤ ⟪p.2, p.1⟫_ℝ ∧
      ⟪p.2, p.1⟫_ℝ ≤ L * ‖p.1‖ ^ 2 ∧ ‖p.2‖ ≤ L * ‖p.1‖) :
    (∀ v : H, lbfgsLowerBound μ L γ₀ pairs.length * ‖v‖ ^ 2 ≤
        ⟪lbfgsInvOperator γ₀ pairs v, v⟫_ℝ) ∧
      ‖lbfgsInvOperator γ₀ pairs‖ ≤ lbfgsUpperBound μ L γ₀ pairs.length := by
  induction pairs with
  | nil =>
    refine ⟨fun v ↦ ?_, ?_⟩
    · simp [lbfgsInvOperator, lbfgsLowerBound, real_inner_smul_left]
    · simp only [lbfgsInvOperator, List.length_nil, lbfgsUpperBound]
      calc ‖γ₀ • ContinuousLinearMap.id ℝ H‖
          ≤ ‖γ₀‖ * ‖ContinuousLinearMap.id ℝ H‖ := norm_smul_le _ _
        _ = γ₀ * ‖ContinuousLinearMap.id ℝ H‖ := by rw [Real.norm_of_nonneg hγ₀.le]
        _ ≤ γ₀ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hγ₀.le
        _ = γ₀ := mul_one _
  | cons p rest ih =>
    rcases p with ⟨s, y⟩
    have hp_mem : (s, y) ∈ (s, y) :: rest := List.mem_cons_self
    rcases hpairs (s, y) hp_mem with ⟨hs0, hμs, hLs, hyL⟩
    have hrest := ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq))
    rcases hrest with ⟨hlow_rest, hupp_rest⟩
    have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hys_pos : 0 < ⟪y, s⟫_ℝ := lt_of_lt_of_le (by positivity) hμs
    let ρ : ℝ := (⟪y, s⟫_ℝ)⁻¹
    let κ : ℝ := L / μ
    have hκ_ge : 1 ≤ κ := (one_le_div hμ).mpr hL
    have hρ_pos : 0 < ρ := inv_pos.mpr hys_pos
    have hρ_le : ρ ≤ (μ * ‖s‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) hμs
    have hρ_ge : (L * ‖s‖ ^ 2)⁻¹ ≤ ρ := inv_anti₀ hys_pos hLs
    have hρ_norm_le : ρ * ‖s‖ * ‖y‖ ≤ κ := by
      calc ρ * ‖s‖ * ‖y‖
          ≤ (μ * ‖s‖ ^ 2)⁻¹ * ‖s‖ * (L * ‖s‖) := by gcongr
        _ = L / μ := by field_simp [hs_pos.ne', hμ.ne']
    let G := lbfgsInvOperator γ₀ rest
    let V : H →L[ℝ] H :=
      ContinuousLinearMap.id ℝ H - ρ • ContinuousLinearMap.smulRight (innerSL ℝ y) s
    let Vt : H →L[ℝ] H :=
      ContinuousLinearMap.id ℝ H - ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) y
    have hV_norm : ‖V‖ ≤ 1 + κ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have h1 : V v = v - (ρ * ⟪y, v⟫_ℝ) • s := by
        simp only [V, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
      rw [h1]
      calc ‖v - (ρ * ⟪y, v⟫_ℝ) • s‖
          ≤ ‖v‖ + ‖(ρ * ⟪y, v⟫_ℝ) • s‖ := norm_sub_le _ _
        _ = ‖v‖ + |ρ * ⟪y, v⟫_ℝ| * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v‖ + ρ * (‖y‖ * ‖v‖) * ‖s‖ := by
            gcongr
            rw [abs_mul, abs_of_pos hρ_pos]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) hρ_pos.le
        _ = (1 + ρ * ‖s‖ * ‖y‖) * ‖v‖ := by ring
        _ ≤ (1 + κ) * ‖v‖ := by gcongr
    have hVt_norm : ‖Vt‖ ≤ 1 + κ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have h1 : Vt v = v - (ρ * ⟪s, v⟫_ℝ) • y := by
        simp only [Vt, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
      rw [h1]
      calc ‖v - (ρ * ⟪s, v⟫_ℝ) • y‖
          ≤ ‖v‖ + ‖(ρ * ⟪s, v⟫_ℝ) • y‖ := norm_sub_le _ _
        _ = ‖v‖ + |ρ * ⟪s, v⟫_ℝ| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v‖ + ρ * (‖s‖ * ‖v‖) * ‖y‖ := by
            gcongr
            rw [abs_mul, abs_of_pos hρ_pos]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm s v) hρ_pos.le
        _ = (1 + ρ * ‖s‖ * ‖y‖) * ‖v‖ := by ring
        _ ≤ (1 + κ) * ‖v‖ := by gcongr
    refine ⟨fun v ↦ ?_, ?_⟩
    · have hinner := inner_invBfgsUpdate_self G s y v
      change _ ≤ ⟪invBfgsUpdate G s y v, v⟫_ℝ
      rw [hinner]
      let α := lbfgsLowerBound μ L γ₀ rest.length
      have hα_pos : 0 < α := lbfgsLowerBound_pos hμ hL_pos hγ₀ rest.length
      by_cases hcase : |⟪s, v⟫_ℝ| ≤ (1 / (2 * κ)) * ‖s‖ * ‖v‖
      · have hsub_norm : (1 / 2 : ℝ) * ‖v‖ ≤ ‖v - (ρ * ⟪s, v⟫_ℝ) • y‖ := by
          have htri : ‖v‖ - ‖(ρ * ⟪s, v⟫_ℝ) • y‖ ≤ ‖v - (ρ * ⟪s, v⟫_ℝ) • y‖ :=
            norm_sub_norm_le _ _
          have hbound_term : ‖(ρ * ⟪s, v⟫_ℝ) • y‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρ_pos]
            calc ρ * |⟪s, v⟫_ℝ| * ‖y‖
                ≤ ρ * ((1 / (2 * κ)) * ‖s‖ * ‖v‖) * ‖y‖ := by gcongr
              _ = (ρ * ‖s‖ * ‖y‖) / (2 * κ) * ‖v‖ := by ring
              _ ≤ κ / (2 * κ) * ‖v‖ := by gcongr
              _ = (1 / 2 : ℝ) * ‖v‖ := by field_simp [(show κ ≠ 0 by linarith)]
          linarith
        have hG_ge : α * ((1 / 2 : ℝ) * ‖v‖) ^ 2 ≤
            ⟪G (v - (ρ * ⟪s, v⟫_ℝ) • y), v - (ρ * ⟪s, v⟫_ℝ) • y⟫_ℝ := by
          calc α * ((1 / 2 : ℝ) * ‖v‖) ^ 2
              ≤ α * ‖v - (ρ * ⟪s, v⟫_ℝ) • y‖ ^ 2 := by gcongr
            _ ≤ ⟪G (v - (ρ * ⟪s, v⟫_ℝ) • y), v - (ρ * ⟪s, v⟫_ℝ) • y⟫_ℝ := hlow_rest _
        have hmin_le : lbfgsLowerBound μ L γ₀ ((s, y) :: rest).length ≤ α / 4 := by
          dsimp [lbfgsLowerBound, List.length]
          exact min_le_left _ _
        have h2nd : 0 ≤ ρ * ⟪s, v⟫_ℝ ^ 2 := by positivity
        calc lbfgsLowerBound μ L γ₀ ((s, y) :: rest).length * ‖v‖ ^ 2
            ≤ (α / 4) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)
          _ = α * ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by ring
          _ ≤ ⟪G (v - (ρ * ⟪s, v⟫_ℝ) • y), v - (ρ * ⟪s, v⟫_ℝ) • y⟫_ℝ + ρ * ⟪s, v⟫_ℝ ^ 2 := by
              linarith
      · have hgt : (1 / (2 * κ)) * ‖s‖ * ‖v‖ < |⟪s, v⟫_ℝ| := lt_of_not_ge hcase
        have hsq_ge : ((1 / (2 * κ)) * ‖s‖ * ‖v‖) ^ 2 ≤ ⟪s, v⟫_ℝ ^ 2 := by
          rw [← sq_abs ⟪s, v⟫_ℝ]
          exact pow_le_pow_left₀ (by positivity) hgt.le 2
        have h2nd_ge : (1 / (4 * L * κ ^ 2)) * ‖v‖ ^ 2 ≤ ρ * ⟪s, v⟫_ℝ ^ 2 := by
          calc (1 / (4 * L * κ ^ 2)) * ‖v‖ ^ 2
              = (L * ‖s‖ ^ 2)⁻¹ * ((1 / (2 * κ)) * ‖s‖ * ‖v‖) ^ 2 := by
                field_simp [hL_pos.ne', hs_pos.ne', (show κ ≠ 0 by linarith)]
                ring
            _ ≤ ρ * ⟪s, v⟫_ℝ ^ 2 := mul_le_mul hρ_ge hsq_ge (by positivity) hρ_pos.le
        have h1st_nn : 0 ≤ ⟪G (v - (ρ * ⟪s, v⟫_ℝ) • y), v - (ρ * ⟪s, v⟫_ℝ) • y⟫_ℝ :=
          (mul_nonneg hα_pos.le (sq_nonneg _)).trans (hlow_rest _)
        have hmin_le :
            lbfgsLowerBound μ L γ₀ ((s, y) :: rest).length ≤ 1 / (4 * L * κ ^ 2) := by
          dsimp [lbfgsLowerBound, List.length]
          exact min_le_right _ _
        calc lbfgsLowerBound μ L γ₀ ((s, y) :: rest).length * ‖v‖ ^ 2
            ≤ (1 / (4 * L * κ ^ 2)) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)
          _ ≤ ⟪G (v - (ρ * ⟪s, v⟫_ℝ) • y), v - (ρ * ⟪s, v⟫_ℝ) • y⟫_ℝ + ρ * ⟪s, v⟫_ℝ ^ 2 := by
              linarith
    · change ‖invBfgsUpdate G s y‖ ≤ lbfgsUpperBound μ L γ₀ (rest.length + 1)
      have hss_norm : ‖ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) s‖ ≤ 1 / μ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          norm_smul, Real.norm_eq_abs]
        calc |ρ| * (|⟪s, v⟫_ℝ| * ‖s‖)
            ≤ ρ * (‖s‖ * ‖v‖ * ‖s‖) := by
              rw [abs_of_pos hρ_pos]
              gcongr
              exact abs_real_inner_le_norm s v
          _ = (ρ * ‖s‖ ^ 2) * ‖v‖ := by ring
          _ ≤ ((μ * ‖s‖ ^ 2)⁻¹ * ‖s‖ ^ 2) * ‖v‖ := by gcongr
          _ = (1 / μ) * ‖v‖ := by field_simp [hs_pos.ne', hμ.ne']
      have hVG_nn : 0 ≤ (1 + κ) * lbfgsUpperBound μ L γ₀ rest.length :=
        mul_nonneg (by positivity) (@lbfgsUpperBound_pos μ L γ₀ hμ hγ₀ rest.length).le
      calc ‖(V.comp G).comp Vt + ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) s‖
          ≤ ‖(V.comp G).comp Vt‖ + ‖ρ • ContinuousLinearMap.smulRight (innerSL ℝ s) s‖ :=
            norm_add_le _ _
        _ ≤ ‖V.comp G‖ * ‖Vt‖ + 1 / μ := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖V‖ * ‖G‖) * ‖Vt‖ + 1 / μ := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((1 + κ) * lbfgsUpperBound μ L γ₀ rest.length) * (1 + κ) + 1 / μ := by
            gcongr
        _ = lbfgsUpperBound μ L γ₀ rest.length * (1 + κ) ^ 2 + 1 / μ := by ring

/-- Helper: descent lemma for `g : H → H` with `L`-Lipschitz gradient. -/
private theorem smooth_descent_ineq {f : H → ℝ} {g : H → H} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g) (x d : H) :
    f (x + d) ≤ f x + ⟪g x, d⟫_ℝ + (L / 2) * ‖d‖ ^ 2 := by
  have hF : ∀ z ∈ (univ : Set H), HasFDerivAt f (innerSL ℝ (g z)) z := fun z _ ↦ hf z
  have hLF : LipschitzOnWith (Real.toNNReal L) (fun z ↦ innerSL ℝ (g z)) univ := by
    intro u _ v _
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL, ← map_sub]
    have hnorm : ‖innerSL ℝ (g u - g v)‖ ≤ ‖g u - g v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
    have hguv : ‖g u - g v‖ ≤ L * ‖u - v‖ := by
      have h1 := hLip.dist_le_mul u v
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at h1
    exact hnorm.trans hguv
  have hdesc := descentLemma_fderiv convex_univ (mem_univ x) (mem_univ (x + d)) hF hLF
  simp only [innerSL_apply_apply, add_sub_cancel_left] at hdesc
  rw [Real.coe_toNNReal L hL] at hdesc
  linarith

/-- **Global linear convergence of L-BFGS on strongly convex / PL smooth objectives**
`[nocedal2006]`: for any `L`-smooth function satisfying the Polyak–Łojasiewicz inequality
`2 * μ * (f x - fStar) ≤ ‖g x‖²`, any quasi-Newton sequence
`x (n + 1) = x n - η n • (Hinv n (g (x n)))` with uniformly well-conditioned inverse Hessian
operators `α ‖v‖² ≤ ⟪Hinv n v, v⟫` and `‖Hinv n‖ ≤ β`, and step sizes
`η_min ≤ η n ≤ α / (L * β ^ 2)`, converges linearly to `fStar`:
`f (x n) - fStar ≤ (1 - μ * α * η_min) ^ n * (f (x 0) - fStar)`. -/
@[main_result, cite nocedal2006 "Theorem 7.1 / Section 7.2, L-BFGS linear convergence",
  convergence (problem := polyakLojasiewicz) (algorithm := newton)
    (mode := lastIterate) (rate := "Linear convergence O((1 - c)^n)")]
theorem lbfgs_linear_convergence
    {f : H → ℝ} {g : H → H} {Hinv : ℕ → H →L[ℝ] H} {x : ℕ → H} {η : ℕ → ℝ}
    {L μ α β η_min fStar : ℝ}
    (hL : 0 < L) (_hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hη_min : 0 < η_min)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hPL : ∀ z, 2 * μ * (f z - fStar) ≤ ‖g z‖ ^ 2)
    (hlb : ∀ z, fStar ≤ f z)
    (hlow : ∀ n (v : H), α * ‖v‖ ^ 2 ≤ ⟪Hinv n v, v⟫_ℝ)
    (hupp : ∀ n, ‖Hinv n‖ ≤ β)
    (hstep : ∀ n, x (n + 1) = x n - η n • (Hinv n (g (x n))))
    (hη : ∀ n, η_min ≤ η n ∧ η n ≤ α / (L * β ^ 2))
    (n : ℕ) :
    f (x n) - fStar ≤ (1 - μ * α * η_min) ^ n * (f (x 0) - fStar) := by
  have hge_star : ∀ z, fStar ≤ f z := hlb
  have hone_step : ∀ k, f (x (k + 1)) - fStar ≤ (1 - μ * α * η_min) * (f (x k) - fStar) := by
    intro k
    let p := Hinv k (g (x k))
    have hp_norm : ‖p‖ ≤ β * ‖g (x k)‖ :=
      ((Hinv k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hupp k) (norm_nonneg _))
    have hp_inner : α * ‖g (x k)‖ ^ 2 ≤ ⟪g (x k), p⟫_ℝ := by
      rw [real_inner_comm]
      exact hlow k (g (x k))
    have hdesc := smooth_descent_ineq hL.le hf hLip (x k) (-(η k • p))
    have hstep_eq : x k + -(η k • p) = x (k + 1) := by
      rw [hstep k]
      abel
    rw [hstep_eq, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (lt_of_lt_of_le hη_min (hη k).1).le] at hdesc
    have hηk_pos : 0 < η k := lt_of_lt_of_le hη_min (hη k).1
    have hηk_le : η k ≤ α / (L * β ^ 2) := (hη k).2
    have hquad_le : (L / 2) * (η k * ‖p‖) ^ 2 ≤ (1 / 2 : ℝ) * α * η k * ‖g (x k)‖ ^ 2 := by
      have hp_sq : ‖p‖ ^ 2 ≤ β ^ 2 * ‖g (x k)‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hp_norm 2
        simpa [mul_pow] using this
      have hL_η : L * η k ≤ α / β ^ 2 := by
        calc L * η k ≤ L * (α / (L * β ^ 2)) := mul_le_mul_of_nonneg_left hηk_le hL.le
          _ = α / β ^ 2 := by field_simp [hL.ne', hβ.ne']
      calc (L / 2) * (η k * ‖p‖) ^ 2
          ≤ (L / 2) * (η k ^ 2 * (β ^ 2 * ‖g (x k)‖ ^ 2)) := by
            gcongr
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left hp_sq (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (L * η k) * β ^ 2 * η k * ‖g (x k)‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * (α / β ^ 2) * β ^ 2 * η k * ‖g (x k)‖ ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * α * η k * ‖g (x k)‖ ^ 2 := by field_simp [hβ.ne']
    have hdrop : f (x (k + 1)) ≤ f (x k) - (1 / 2 : ℝ) * α * η_min * ‖g (x k)‖ ^ 2 := by
      have h1 : η k * ⟪g (x k), p⟫_ℝ ≥ η k * (α * ‖g (x k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp_inner hηk_pos.le
      have h2 : (1 / 2 : ℝ) * α * η_min * ‖g (x k)‖ ^ 2 ≤
          (1 / 2 : ℝ) * α * η k * ‖g (x k)‖ ^ 2 := by
        have := (hη k).1
        gcongr
      linarith
    have hpl := hPL (x k)
    have hmul : (1 / 2 : ℝ) * α * η_min * (2 * μ * (f (x k) - fStar)) ≤
        (1 / 2 : ℝ) * α * η_min * ‖g (x k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl (by positivity)
    linarith
  by_cases h0 : f (x 0) - fStar = 0
  · have hzero : ∀ k, f (x k) - fStar = 0 := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        have hle := hone_step k
        rw [ih, mul_zero] at hle
        exact le_antisymm hle (sub_nonneg.mpr (hge_star (x (k + 1))))
    rw [hzero n, h0, mul_zero]
  · have hpos0 : 0 < f (x 0) - fStar :=
      lt_of_le_of_ne (sub_nonneg.mpr (hge_star (x 0))) (Ne.symm h0)
    have hc_ge0 : 0 ≤ 1 - μ * α * η_min := by
      have h1 := hone_step 0
      have hnn : 0 ≤ f (x 1) - fStar := sub_nonneg.mpr (hge_star (x 1))
      by_contra hneg
      push Not at hneg
      have hlt : (1 - μ * α * η_min) * (f (x 0) - fStar) < 0 :=
        mul_neg_of_neg_of_pos hneg hpos0
      linarith
    induction n with
    | zero => simp
    | succ k ih =>
      calc f (x (k + 1)) - fStar
          ≤ (1 - μ * α * η_min) * (f (x k) - fStar) := hone_step k
        _ ≤ (1 - μ * α * η_min) * ((1 - μ * α * η_min) ^ k * (f (x 0) - fStar)) :=
            mul_le_mul_of_nonneg_left ih hc_ge0
        _ = (1 - μ * α * η_min) ^ (k + 1) * (f (x 0) - fStar) := by rw [← mul_assoc, ← pow_succ']

end BFGS

section DampedNewton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Damped Newton Armijo step and uniform descent** `[nocedal2006]`:
for `L`-smooth `f` (`HasFDerivAt f (innerSL ℝ (g z)) z`) and uniformly coercive/bounded Hessian
`B x : H ≃L[ℝ] H` with `m ‖v‖² ≤ ⟪B x v, v⟫` and `‖B x‖ ≤ M`, the Newton direction
`d = -(B x).symm (g x)` satisfies `⟪g x, d⟫ ≤ -(m / M²) ‖g x‖²` and `m ‖d‖² ≤ -⟪g x, d⟫`. Every
step size `t ∈ (0, 2 (1 - c₁) m / L]` satisfies the Armijo condition
`f (x + t • d) ≤ f x + c₁ * t * ⟪g x, d⟫` and achieves objective decrease
`f (x + t • d) ≤ f x - c₁ * t * (m / M²) * ‖g x‖²`. -/
@[main_result, cite nocedal2006 "Section 3.3 / 9.5, damped Newton Armijo decrease",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Armijo backtracking acceptance and uniform descent")]
theorem dampedNewton_armijo_phase_decrease
    {f : H → ℝ} {g : H → H} {B : H → H ≃L[ℝ] H}
    {L m M c₁ t : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1)
    (ht_pos : 0 < t) (ht_le : t ≤ 2 * (1 - c₁) * m / L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hm_coer : ∀ x (v : H), m * ‖v‖ ^ 2 ≤ ⟪B x v, v⟫_ℝ)
    (hM_upp : ∀ x, ‖(B x : H →L[ℝ] H)‖ ≤ M)
    (x : H) :
    let d := -((B x).symm (g x))
    f (x + t • d) ≤ f x + c₁ * t * ⟪g x, d⟫_ℝ ∧
      f (x + t • d) ≤ f x - c₁ * t * (m / M ^ 2) * ‖g x‖ ^ 2 := by
  intro d
  let v := (B x).symm (g x)
  have hBv : B x v = g x := (B x).apply_symm_apply (g x)
  have hd_eq : d = -v := rfl
  have hm_d : m * ‖d‖ ^ 2 ≤ -⟪g x, d⟫_ℝ := by
    rw [hd_eq, norm_neg, inner_neg_right, neg_neg, ← hBv]
    exact hm_coer x v
  have hg_norm : ‖g x‖ ≤ M * ‖d‖ := by
    rw [hd_eq, norm_neg, ← hBv]
    exact ((B x : H →L[ℝ] H).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM_upp x) (norm_nonneg _))
  have hdir_deriv : ⟪g x, d⟫_ℝ ≤ -(m / M ^ 2) * ‖g x‖ ^ 2 := by
    have hsq : ‖g x‖ ^ 2 ≤ M ^ 2 * ‖d‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
      simpa [mul_pow] using this
    have h1 : (m / M ^ 2) * ‖g x‖ ^ 2 ≤ m * ‖d‖ ^ 2 := by
      calc (m / M ^ 2) * ‖g x‖ ^ 2
          ≤ (m / M ^ 2) * (M ^ 2 * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = m * ‖d‖ ^ 2 := by field_simp [hM.ne']
    linarith
  have hdesc := smooth_descent_ineq hL.le hf hLip x (t • d)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hdesc
  have hL_t : (L / 2) * t ≤ (1 - c₁) * m := by
    have := mul_le_mul_of_nonneg_left ht_le (div_nonneg hL.le (by norm_num : (0 : ℝ) ≤ 2))
    calc (L / 2) * t ≤ (L / 2) * (2 * (1 - c₁) * m / L) := this
      _ = (1 - c₁) * m := by field_simp [hL.ne']
  have hquad_le : (L / 2) * (t ^ 2 * ‖d‖ ^ 2) ≤ (1 - c₁) * t * (-⟪g x, d⟫_ℝ) := by
    calc (L / 2) * (t ^ 2 * ‖d‖ ^ 2)
        = t * ((L / 2) * t) * ‖d‖ ^ 2 := by ring
      _ ≤ t * ((1 - c₁) * m) * ‖d‖ ^ 2 := by gcongr
      _ = (1 - c₁) * t * (m * ‖d‖ ^ 2) := by ring
      _ ≤ (1 - c₁) * t * (-⟪g x, d⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hm_d (mul_nonneg (sub_nonneg.mpr hc₁_lt.le) ht_pos.le)
  have harmijo : f (x + t • d) ≤ f x + c₁ * t * ⟪g x, d⟫_ℝ := by linarith
  have hdrop : f (x + t • d) ≤ f x - c₁ * t * (m / M ^ 2) * ‖g x‖ ^ 2 := by
    have h1 : c₁ * t * ⟪g x, d⟫_ℝ ≤ c₁ * t * (-(m / M ^ 2) * ‖g x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdir_deriv (mul_nonneg hc₁.le ht_pos.le)
    linarith
  exact ⟨harmijo, hdrop⟩

/-- **Unit Newton step Armijo acceptance** `[nocedal2006]`:
if `c₁ < 1/2`, `g` has `L₂`-Lipschitz Hessian `B` (`∀ u v, ‖B u - B v‖ ≤ L₂ ‖u - v‖`),
and `m ‖v‖² ≤ ⟪B x v, v⟫`, then whenever `‖g x‖ ≤ 2 m² (1/2 - c₁) / L₂`, the unit step `t = 1`
satisfies the Armijo condition `f (x + d) ≤ f x + c₁ ⟪g x, d⟫`. -/
@[main_result, cite nocedal2006 "Theorem 3.5 / Section 9.5, pure Newton Armijo acceptance",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Unit step Armijo acceptance in quadratic basin")]
theorem dampedNewton_unit_step_armijo
    {f : H → ℝ} {g : H → H} {B : H → H ≃L[ℝ] H}
    {m L₂ c₁ : ℝ}
    (hm : 0 < m) (hL₂ : 0 < L₂) (hc₁ : c₁ < 1 / 2)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z : H →L[ℝ] H) z)
    (hLip_B : ∀ u v, ‖(B u : H →L[ℝ] H) - (B v : H →L[ℝ] H)‖ ≤ L₂ * ‖u - v‖)
    (hm_coer : ∀ x (v : H), m * ‖v‖ ^ 2 ≤ ⟪B x v, v⟫_ℝ)
    {x : H} (hsmall : ‖g x‖ ≤ 2 * m ^ 2 * (1 / 2 - c₁) / L₂) :
    let d := -((B x).symm (g x))
    f (x + d) ≤ f x + c₁ * ⟪g x, d⟫_ℝ := by
  intro d
  let v := (B x).symm (g x)
  have hBv : B x v = g x := (B x).apply_symm_apply (g x)
  have hd_eq : d = -v := rfl
  have hBdd : ⟪(B x : H →L[ℝ] H) d, d⟫_ℝ = -⟪g x, d⟫_ℝ := by
    rw [hd_eq, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    change ⟪(B x) v, v⟫_ℝ = -⟪g x, -v⟫_ℝ
    rw [hBv, inner_neg_right, neg_neg]
  have hm_d : m * ‖d‖ ^ 2 ≤ -⟪g x, d⟫_ℝ := by
    rw [← hBdd]
    exact hm_coer x d
  have hd_le : ‖d‖ ≤ ‖g x‖ / m := by
    have h1 : m * ‖d‖ ^ 2 ≤ ‖g x‖ * ‖d‖ := by
      calc m * ‖d‖ ^ 2 ≤ -⟪g x, d⟫_ℝ := hm_d
        _ = ⟪g x, -d⟫_ℝ := (inner_neg_right _ _).symm
        _ ≤ ‖g x‖ * ‖-d‖ := real_inner_le_norm _ _
        _ = ‖g x‖ * ‖d‖ := by rw [norm_neg]
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]
      exact div_nonneg (norm_nonneg _) hm.le
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      have hm_le : m * ‖d‖ ≤ ‖g x‖ := by nlinarith
      exact (le_div_iff₀ hm).mpr (by linarith)
  have hcurv : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪(B (x + t • d) : H →L[ℝ] H) d, d⟫_ℝ ≤ -⟪g x, d⟫_ℝ + L₂ * ‖d‖ ^ 3 := by
    intro t ht
    have hdiff : ‖(B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)‖ ≤ L₂ * ‖d‖ := by
      calc ‖(B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)‖
          ≤ L₂ * ‖(x + t • d) - x‖ := hLip_B _ _
        _ = L₂ * (|t| * ‖d‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ = L₂ * (t * ‖d‖) := by rw [abs_of_nonneg ht.1]
        _ ≤ L₂ * (1 * ‖d‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) hL₂.le
        _ = L₂ * ‖d‖ := by ring
    have hform : ⟪(B (x + t • d) : H →L[ℝ] H) d, d⟫_ℝ - ⟪(B x : H →L[ℝ] H) d, d⟫_ℝ =
        ⟪((B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)) d, d⟫_ℝ := by
      simp [inner_sub_left]
    have hbd : ⟪((B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)) d, d⟫_ℝ ≤ L₂ * ‖d‖ ^ 3 := by
      calc ⟪((B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)) d, d⟫_ℝ
          ≤ ‖((B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)) d‖ * ‖d‖ :=
            real_inner_le_norm _ _
        _ ≤ (‖(B (x + t • d) : H →L[ℝ] H) - (B x : H →L[ℝ] H)‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (L₂ * ‖d‖ * ‖d‖) * ‖d‖ := by gcongr
        _ = L₂ * ‖d‖ ^ 3 := by ring
    linarith
  have htay := taylor_second_order_upper (B := fun z ↦ (B z : H →L[ℝ] H)) zero_le_one
    (fun t _ ↦ hf (x + t • d)) (fun t _ ↦ hg (x + t • d)) hcurv
  simp only [one_smul, one_mul, one_pow, mul_one] at htay
  have hcubic : (L₂ / 2) * ‖d‖ ^ 3 ≤ (1 / 2 - c₁) * (-⟪g x, d⟫_ℝ) := by
    have h1 : (L₂ / 2) * ‖d‖ ≤ (1 / 2 - c₁) * m := by
      calc (L₂ / 2) * ‖d‖
          ≤ (L₂ / 2) * (‖g x‖ / m) := mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ ≤ (L₂ / 2) * ((2 * m ^ 2 * (1 / 2 - c₁) / L₂) / m) := by gcongr
        _ = (1 / 2 - c₁) * m := by field_simp [hm.ne', hL₂.ne']
    calc (L₂ / 2) * ‖d‖ ^ 3
        = ((L₂ / 2) * ‖d‖) * ‖d‖ ^ 2 := by ring
      _ ≤ ((1 / 2 - c₁) * m) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (1 / 2 - c₁) * (m * ‖d‖ ^ 2) := by ring
      _ ≤ (1 / 2 - c₁) * (-⟪g x, d⟫_ℝ) := mul_le_mul_of_nonneg_left hm_d (by linarith)
  linarith

/-- Helper: strong coercivity of the derivative implies `m * ‖x - y‖ ≤ ‖g x - g y‖`. -/
private theorem norm_sub_le_inv_coercive {g : H → H} {B : H → H ≃L[ℝ] H} {m : ℝ}
    (_hm : 0 < m)
    (hg : ∀ z, HasFDerivAt g (B z : H →L[ℝ] H) z)
    (hm_coer : ∀ z (v : H), m * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ)
    (x y : H) :
    m * ‖x - y‖ ≤ ‖g x - g y‖ := by
  let d := x - y
  let ψ : ℝ → ℝ := fun t ↦ ⟪g (y + t • d) - g y, d⟫_ℝ - m * ‖d‖ ^ 2 * t
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (⟪(B (y + t • d) : H →L[ℝ] H) d, d⟫_ℝ - m * ‖d‖ ^ 2) t := by
    intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add y
    have hcomp := (hg (y + t • d)).comp_hasDerivAt t hd
    have hlin : HasDerivAt (fun s : ℝ ↦ ⟪g (y + s • d) - g y, d⟫_ℝ)
        ⟪(B (y + t • d) : H →L[ℝ] H) d, d⟫_ℝ t := by
      have h := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (hcomp.sub_const (g y))
      convert h using 1
      · funext s; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm d]
      · simp only [innerSL_apply_apply, real_inner_comm d]
    have hslope := (hasDerivAt_id' t).const_mul (m * ‖d‖ ^ 2)
    convert hlin.sub hslope using 1
    ring
  have hanti : AntitoneOn (fun t ↦ -ψ t) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hψ_deriv t ht).fun_neg.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).fun_neg.differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hψ_deriv t (interior_subset ht)).fun_neg.deriv]
    have hco := hm_coer (y + t • d) d
    change m * ‖d‖ ^ 2 ≤ ⟪(B (y + t • d) : H →L[ℝ] H) d, d⟫_ℝ at hco
    linarith
  have h01 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, zero_smul, add_zero, sub_self, inner_zero_left, mul_zero,
    one_smul, mul_one] at h01
  have hxy : y + d = x := by simp [d]
  rw [hxy] at h01
  have hinner_le : m * ‖d‖ ^ 2 ≤ ‖g x - g y‖ * ‖d‖ := by
    calc m * ‖d‖ ^ 2 ≤ ⟪g x - g y, d⟫_ℝ := by linarith
      _ ≤ ‖g x - g y‖ * ‖d‖ := real_inner_le_norm _ _
  by_cases hd0 : ‖d‖ = 0
  · rw [show x - y = d from rfl, hd0, mul_zero]
    exact norm_nonneg _
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    nlinarith

/-- **Global-to-quadratic convergence of damped Newton's method** `[nocedal2006]`:
suppose `f` is `L`-smooth, bounded below (`lb ≤ f z`), has `L₂`-Lipschitz Hessian `B z` with
`m ‖v‖² ≤ ⟪B z v, v⟫` and `‖B z‖ ≤ M`, and `g xStar = 0`.
For any damped Newton trajectory taking Armijo steps `x (n + 1) = x n + t n • d n` with
`t_min ≤ t n` while `‖g (x n)‖ ≥ η` (where `r := m / (2 * L₂)` and
`η := min (m * r) (2 * m ^ 3 * (1 / 2 - c₁) / (L * L₂))`), there exists a finite index `N` such
that:
1. `x N ∈ Metric.closedBall xStar r` (entry into the local quadratic basin),
2. pure Newton steps from `x N` stay in `closedBall xStar r`, satisfy the Armijo condition with
   unit step `t = 1`, and converge quadratically to `xStar`:
   `(m⁻¹ * L₂) * ‖(newtonStep g B)^[k] (x N) - xStar‖ ≤ ((m⁻¹ * L₂) * ‖x N - xStar‖) ^ (2 ^ k)`. -/
@[main_result,
  cite nocedal2006 "Theorem 3.5 / Section 9.5, damped Newton global-to-quadratic convergence",
  convergence (problem := polyakLojasiewicz) (algorithm := newton)
    (mode := lastIterate) (rate := "Finite damped phase followed by quadratic O(c^{2^k})")]
theorem dampedNewton_global_to_quadratic
    {f : H → ℝ} {g : H → H} {B : H → H ≃L[ℝ] H} {x : ℕ → H}
    {L m M L₂ c₁ t_min lb : ℝ} {xStar : H}
    (hL : 0 < L) (hm : 0 < m) (hM : 0 < M) (hL₂ : 0 < L₂)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1 / 2) (ht_min : 0 < t_min)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip_g : LipschitzWith (Real.toNNReal L) g)
    (hg : ∀ z, HasFDerivAt g (B z : H →L[ℝ] H) z)
    (hLip_B : ∀ u v, ‖(B u : H →L[ℝ] H) - (B v : H →L[ℝ] H)‖ ≤ L₂ * ‖u - v‖)
    (hm_coer : ∀ z (v : H), m * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ)
    (hlb : ∀ z, lb ≤ f z) (hg0 : g xStar = 0)
    (hdecrease : ∀ n,
      min (m * (m / (2 * L₂))) (2 * m ^ 3 * (1 / 2 - c₁) / (L * L₂)) ≤ ‖g (x n)‖ →
      f (x (n + 1)) ≤ f (x n) - c₁ * t_min * (m / M ^ 2) * ‖g (x n)‖ ^ 2) :
    let r := m / (2 * L₂)
    let η := min (m * r) (2 * m ^ 3 * (1 / 2 - c₁) / (L * L₂))
    ∃ N : ℕ, ‖g (x N)‖ < η ∧ x N ∈ Metric.closedBall xStar r ∧
      ∀ k : ℕ,
        let y := (newtonStep g B)^[k] (x N)
        y ∈ Metric.closedBall xStar r ∧
          m⁻¹ * L₂ * ‖y - xStar‖ ≤ (m⁻¹ * L₂ * ‖x N - xStar‖) ^ (2 ^ k) ∧
          f (newtonStep g B y) ≤ f y + c₁ * ⟪g y, -((B y).symm (g y))⟫_ℝ := by
  intro r η
  have hr_pos : 0 < r := div_pos hm (by positivity)
  have hη_pos : 0 < η := lt_min (mul_pos hm hr_pos)
    (div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hm 3)) (by linarith)) (mul_pos hL hL₂))
  have hdelta_pos : 0 < c₁ * t_min * (m / M ^ 2) * η ^ 2 := by positivity
  have hN_exists : ∃ N : ℕ, ‖g (x N)‖ < η := by
    by_contra hnone
    push Not at hnone
    have hdrop : ∀ n, f (x n) ≤ f (x 0) - n * (c₁ * t_min * (m / M ^ 2) * η ^ 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := hdecrease n (hnone n)
        have hsq : η ^ 2 ≤ ‖g (x n)‖ ^ 2 := pow_le_pow_left₀ hη_pos.le (hnone n) 2
        have hstep_drop : f (x (n + 1)) ≤ f (x n) - c₁ * t_min * (m / M ^ 2) * η ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c₁ * t_min * (m / M ^ 2))
          linarith
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((f (x 0) - lb) / (c₁ * t_min * (m / M ^ 2) * η ^ 2))
    have hlt : f (x 0) - lb < n * (c₁ * t_min * (m / M ^ 2) * η ^ 2) :=
      (div_lt_iff₀ hdelta_pos).mp hn
    linarith [hdrop n, hlb (x n)]
  rcases hN_exists with ⟨N, hN_lt⟩
  have hN_ball : x N ∈ Metric.closedBall xStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hm_dist : m * ‖x N - xStar‖ ≤ ‖g (x N) - g xStar‖ :=
      norm_sub_le_inv_coercive hm hg hm_coer (x N) xStar
    rw [hg0, sub_zero] at hm_dist
    have h1 : ‖g (x N)‖ ≤ m * r := hN_lt.le.trans (min_le_left _ _)
    have h2 : m * ‖x N - xStar‖ ≤ m * r := hm_dist.trans h1
    exact le_of_mul_le_mul_left h2 hm
  have hinv_le : ∀ z ∈ Metric.closedBall xStar r,
      ‖((B z).symm : H →L[ℝ] H)‖ ≤ m⁻¹ := by
    intro z _
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le) fun w ↦ ?_
    let v := (B z).symm w
    have h1 : m * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ := hm_coer z v
    have hBv : B z v = w := (B z).apply_symm_apply w
    rw [hBv, real_inner_comm] at h1
    have h2 : m * ‖v‖ ^ 2 ≤ ‖w‖ * ‖v‖ :=
      h1.trans ((real_inner_le_norm v w).trans_eq (mul_comm _ _))
    by_cases hv0 : ‖v‖ = 0
    · change ‖v‖ ≤ m⁻¹ * ‖w‖
      rw [hv0]
      exact mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      change ‖v‖ ≤ m⁻¹ * ‖w‖
      have : m * ‖v‖ ≤ ‖w‖ := by nlinarith
      exact le_inv_mul_iff₀ hm |>.mpr this
  have hL₂_lip : LipschitzOnWith (Real.toNNReal L₂) (fun z ↦ (B z : H →L[ℝ] H))
      (Metric.closedBall xStar r) := by
    intro u _ v _
    rw [edist_dist, edist_dist]
    have h1 := ENNReal.ofReal_le_ofReal (hLip_B u v)
    rw [ENNReal.ofReal_mul hL₂.le, ← Real.coe_toNNReal L₂ hL₂.le,
      ENNReal.ofReal_coe_nnreal] at h1
    simpa only [dist_eq_norm] using h1
  have hsmall_quad : m⁻¹ * (Real.toNNReal L₂ : ℝ) * r < 1 := by
    rw [Real.coe_toNNReal L₂ hL₂.le]
    calc m⁻¹ * L₂ * (m / (2 * L₂))
        = (1 / 2 : ℝ) := by field_simp [hm.ne', hL₂.ne']
      _ < 1 := by norm_num
  have hquad := newton_local_quadratic_convergence (inv_nonneg.mpr hm.le) hsmall_quad hg0 hN_ball
    (fun z _ ↦ hg z) hL₂_lip hinv_le
  refine ⟨N, hN_lt, hN_ball, fun k ↦ ?_⟩
  rcases hquad k with ⟨hy_ball, hy_quad⟩
  rw [Real.coe_toNNReal L₂ hL₂.le] at hy_quad
  have hgy_le : ‖g ((newtonStep g B)^[k] (x N))‖ ≤ 2 * m ^ 2 * (1 / 2 - c₁) / L₂ := by
    have hstep_le : ‖(newtonStep g B)^[k] (x N) - xStar‖ ≤ ‖x N - xStar‖ := by
      have hC_pos : 0 < m⁻¹ * L₂ := by positivity
      have hCN_lt1 : m⁻¹ * L₂ * ‖x N - xStar‖ ≤ 1 / 2 := by
        have hxN_r : ‖x N - xStar‖ ≤ r := by simpa [dist_eq_norm] using hN_ball
        calc m⁻¹ * L₂ * ‖x N - xStar‖
            ≤ m⁻¹ * L₂ * r := mul_le_mul_of_nonneg_left hxN_r hC_pos.le
          _ = 1 / 2 := by dsimp [r]; field_simp [hm.ne', hL₂.ne']
      have hpow_le : (m⁻¹ * L₂ * ‖x N - xStar‖) ^ (2 ^ k) ≤ m⁻¹ * L₂ * ‖x N - xStar‖ := by
        have hbase_nn : 0 ≤ m⁻¹ * L₂ * ‖x N - xStar‖ := mul_nonneg hC_pos.le (norm_nonneg _)
        have hbase_le1 : m⁻¹ * L₂ * ‖x N - xStar‖ ≤ 1 := hCN_lt1.trans (by norm_num)
        exact pow_le_of_le_one hbase_nn hbase_le1 (Nat.two_pow_pos k).ne'
      have := hy_quad.trans hpow_le
      exact le_of_mul_le_mul_left this hC_pos
    have hxN_le : ‖x N - xStar‖ ≤ 2 * m ^ 2 * (1 / 2 - c₁) / (L * L₂) := by
      have hm_dist : m * ‖x N - xStar‖ ≤ ‖g (x N) - g xStar‖ :=
        norm_sub_le_inv_coercive hm hg hm_coer (x N) xStar
      rw [hg0, sub_zero] at hm_dist
      have h1 : ‖g (x N)‖ ≤ 2 * m ^ 3 * (1 / 2 - c₁) / (L * L₂) := hN_lt.le.trans (min_le_right _ _)
      have h2 : m * ‖x N - xStar‖ ≤ m * (2 * m ^ 2 * (1 / 2 - c₁) / (L * L₂)) := by
        calc m * ‖x N - xStar‖ ≤ ‖g (x N)‖ := hm_dist
          _ ≤ 2 * m ^ 3 * (1 / 2 - c₁) / (L * L₂) := h1
          _ = m * (2 * m ^ 2 * (1 / 2 - c₁) / (L * L₂)) := by ring
      exact le_of_mul_le_mul_left h2 hm
    have hgy_lip :
        ‖g ((newtonStep g B)^[k] (x N))‖ ≤ L * ‖(newtonStep g B)^[k] (x N) - xStar‖ := by
      have h1 := hLip_g.dist_le_mul ((newtonStep g B)^[k] (x N)) xStar
      rw [dist_eq_norm, dist_eq_norm, hg0, sub_zero, Real.coe_toNNReal L hL.le] at h1
      exact h1
    calc ‖g ((newtonStep g B)^[k] (x N))‖
        ≤ L * ‖(newtonStep g B)^[k] (x N) - xStar‖ := hgy_lip
      _ ≤ L * ‖x N - xStar‖ := mul_le_mul_of_nonneg_left hstep_le hL.le
      _ ≤ L * (2 * m ^ 2 * (1 / 2 - c₁) / (L * L₂)) := mul_le_mul_of_nonneg_left hxN_le hL.le
      _ = 2 * m ^ 2 * (1 / 2 - c₁) / L₂ := by field_simp [hL.ne', hL₂.ne']
  refine ⟨hy_ball, hy_quad, ?_⟩
  simpa only [newtonStep, sub_eq_add_neg] using
    dampedNewton_unit_step_armijo hm hL₂ hc₁_lt hf hg hLip_B hm_coer hgy_le

end DampedNewton

end OptimizationDynamics
