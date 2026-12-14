/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Dynamics.MirrorProx.Basic
public import OptimizationDynamics.VI.Gap
import OptimizationDynamics.Dynamics.MirrorProx.Residual
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Best-iterate rates of mirror-prox

The telescoped descent inequality bounds the total movement of mirror-prox by `D(x⋆, x 0)`, so
among the first `T` steps there is one whose movement is at most `D(x⋆, x 0) / T`. Under power
coercivity and Lipschitz continuity of `F` and `ψ'`, the extrapolated point of that step is an
approximate solution of the variational inequality, with residual of order `T ^ (-1 / p)`. The
certified point is an actual iterate of the method, not an average.

## Main results

* `mirrorProx_best_iterate_movement_bound` (and `mirrorProxOn_best_iterate_movement_bound` for
  set-relative oracles): a step with movement at most `D(x⋆, x 0) / T`.
* `mirrorProx_best_iterate_displacement_bound`: a step with two-leg displacement
  `‖z t - x t‖ ^ p + ‖x (t + 1) - z t‖ ^ p ≤ D(x⋆, x 0) / (T c' c)`.
* `mirrorProx_best_iterate_stampacchia_gap_le`: an extrapolated point with gap
  `R (η L + L_J) / η · (D(x⋆, x 0) / ((1 - κ) c T)) ^ (1 / p)` over a feasible set of diameter `R`.
* `mirrorProx_best_iterate_approximate_vi_solution`: the resulting `ε`-solution at a computable
  horizon, which for monotone `F` is also an `ε`-Minty solution.
-/

public section

open Finset
open scoped NNReal

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracle E}
  {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ xStar : E} {a b κ κ' : ℝ}

/-- **Best-iterate movement bound for set-relative mirror-prox.** For a first-order optimal
set-relative prox oracle, `F` relatively Lipschitz with constants `(a, b)` on the domain, a Minty
solution `x⋆`, `x 0` in the domain, `0 ≤ η t`, `η t a ≤ κ` and `η t b ≤ κ'`, for every `T > 0`
some step `t < T` has movement
`(1 - κ) D(z t, x t) + (1 - κ') D(x (t + 1), z t) ≤ D(x⋆, x 0) / T`. -/
@[folklore,
  convergence (problem := minty) (algorithm := mirrorProx) (mode := bestIterate)
    (rate := "O(1/T)")]
theorem mirrorProxOn_best_iterate_movement_bound {Q : ProxOracleOn E} (hP : Q.FirstOrderOptimal)
    (hx₀ : x₀ ∈ Q.domain) (hF : Q.regularizer.IsRelativelyLipschitzOn a b F Q.domain)
    (hxStar : IsMintySolution F Q.feasible xStar) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ κ)
    (hb : ∀ t, η t * b ≤ κ') {T : ℕ} (hT : 0 < T) :
    ∃ t < T, (1 - κ) * Q.regularizer.divergence (mirrorProxPredictorOn Q F η x₀ t)
          (mirrorProxOn Q F η x₀ t) +
        (1 - κ') * Q.regularizer.divergence (mirrorProxOn Q F η x₀ (t + 1))
          (mirrorProxPredictorOn Q F η x₀ t)
        ≤ Q.regularizer.divergence xStar x₀ / T := by
  have hsum := sum_movement_add_divergence_mirrorProxOn_le hP hx₀ hF hxStar hη ha hb T
  have hne : (range T).Nonempty := nonempty_range_iff.mpr hT.ne'
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le hne
    (f := fun t ↦ (1 - κ) * Q.regularizer.divergence (mirrorProxPredictorOn Q F η x₀ t)
          (mirrorProxOn Q F η x₀ t) +
        (1 - κ') * Q.regularizer.divergence (mirrorProxOn Q F η x₀ (t + 1))
          (mirrorProxPredictorOn Q F η x₀ t))
    (g := fun _ ↦ Q.regularizer.divergence xStar x₀ / T) (by
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      linarith [Q.regularizer.divergence_nonneg hxStar.1
        (mirrorProxOn_mem (F := F) (η := η) hx₀ T)])
  exact ⟨t, mem_range.mp ht, hle⟩

/-- **Best-iterate movement bound.** If `F` is relatively Lipschitz with constants `(a, b)`,
`x⋆` is a Minty solution, `0 ≤ η t`, `η t a ≤ κ` and `η t b ≤ κ'`, then for every `T > 0` some
step `t < T` has movement
`(1 - κ) D(z t, x t) + (1 - κ') D(x (t + 1), z t) ≤ D(x⋆, x 0) / T`. -/
@[folklore,
  convergence (problem := minty) (algorithm := mirrorProx) (mode := bestIterate)
    (rate := "O(1/T)")]
theorem mirrorProx_best_iterate_movement_bound (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ κ)
    (hb : ∀ t, η t * b ≤ κ') {T : ℕ} (hT : 0 < T) :
    ∃ t < T, (1 - κ) *
          P.regularizer.divergence (mirrorProxPredictor P F η x₀ t) (mirrorProx P F η x₀ t) +
        (1 - κ') *
          P.regularizer.divergence (mirrorProx P F η x₀ (t + 1)) (mirrorProxPredictor P F η x₀ t)
        ≤ P.regularizer.divergence xStar x₀ / T := by
  have h := mirrorProxOn_best_iterate_movement_bound (Q := P.toOn)
    hP.toOn hx₀ hF.toOn hxStar hη ha hb hT
  rwa [mirrorProxOn_toOn, mirrorProxPredictorOn_toOn] at h

/-- **Best-iterate displacement bound.** Under the assumptions of
`mirrorProx_best_iterate_movement_bound`, assume `ψ` is `(c, p)`-coercive on the feasible set,
`κ, κ' ≤ 1` and `0 < c' ≤ min (1 - κ) (1 - κ')`. For every `T > 0`, some step `t < T` satisfies
`‖z t - x t‖ ^ p + ‖x (t + 1) - z t‖ ^ p ≤ D(x⋆, x 0) / (T c' c)`. -/
@[folklore,
  convergence (problem := minty) (algorithm := mirrorProx) (mode := bestIterate)
    (rate := "O(1/T)")]
theorem mirrorProx_best_iterate_displacement_bound (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ κ)
    (hb : ∀ t, η t * b ≤ κ') {c p c' : ℝ} (hc : 0 < c)
    (hψ : P.regularizer.CoercivePowerOn P.feasible c p) (hc' : 0 < c') (hc'κ : c' ≤ 1 - κ)
    (hc'κ' : c' ≤ 1 - κ') {T : ℕ} (hT : 0 < T) :
    ∃ t < T, ‖mirrorProxPredictor P F η x₀ t - mirrorProx P F η x₀ t‖ ^ p +
        ‖mirrorProx P F η x₀ (t + 1) - mirrorProxPredictor P F η x₀ t‖ ^ p ≤
      P.regularizer.divergence xStar x₀ / (T * c' * c) := by
  obtain ⟨t, htT, ht⟩ := mirrorProx_best_iterate_movement_bound hP hx₀ hF hxStar hη ha hb hT
  refine ⟨t, htT, ?_⟩
  set x := mirrorProx P F η x₀ t
  set z := mirrorProxPredictor P F η x₀ t
  set y := mirrorProx P F η x₀ (t + 1)
  have h1 : c * ‖z - x‖ ^ p ≤ P.regularizer.divergence z x :=
    hψ (mirrorProxPredictor_mem hx₀ t) (mirrorProx_mem hx₀ t)
  have h2 : c * ‖y - z‖ ^ p ≤ P.regularizer.divergence y z :=
    hψ (mirrorProx_mem hx₀ (t + 1)) (mirrorProxPredictor_mem hx₀ t)
  have hA : 0 ≤ ‖z - x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ ‖y - z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmove : c' * c * (‖z - x‖ ^ p + ‖y - z‖ ^ p) ≤
      (1 - κ) * P.regularizer.divergence z x + (1 - κ') * P.regularizer.divergence y z := by
    have e1 := mul_le_mul_of_nonneg_left h1 hc'.le
    have e2 := mul_le_mul_of_nonneg_left h2 hc'.le
    have e3 := mul_le_mul_of_nonneg_right hc'κ (P.regularizer.divergence_nonneg z x)
    have e4 := mul_le_mul_of_nonneg_right hc'κ' (P.regularizer.divergence_nonneg y z)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hT'] at ht
  nlinarith

/-- **Best-iterate Stampacchia gap bound.** Let `F` be relatively Lipschitz with constants `(a, b)`.
Suppose `F` is `L`-Lipschitz, `ψ'` is `L_J`-Lipschitz and `ψ` is `(c, p)`-coercive on the feasible
set, which has
diameter at most `R`, and let `x⋆` be a Minty solution. If `0 < η t`, `η t a ≤ κ < 1` and
`η t b ≤ 1`, then for every `T > 0` some `t < T` has the gap bound
`R (η t L + L_J) / η t · (D(x⋆, x 0) / ((1 - κ) c T)) ^ (1 / p)` at the extrapolated point `z t`.
The gap has rate `O(T^(-1/p))` when the steps are bounded away from zero. -/
@[folklore,
  convergence (problem := minty) (algorithm := mirrorProx) (mode := bestIterate)
    (rate := "O(T^(-1/p)) with steps bounded away from zero")]
theorem mirrorProx_best_iterate_stampacchia_gap_le (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : ∀ t, 0 < η t) (hκ : κ < 1)
    (ha : ∀ t, η t * a ≤ κ) (hb : ∀ t, η t * b ≤ 1) {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hψ : P.regularizer.CoercivePowerOn P.feasible c p) {L LJ : ℝ≥0}
    (hFL : LipschitzOnWith L F P.feasible)
    (hψL : LipschitzOnWith LJ P.regularizer.gradient P.feasible) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ ⦃u⦄, u ∈ P.feasible → ∀ ⦃w⦄, w ∈ P.feasible → ‖u - w‖ ≤ R) {T : ℕ}
    (hT : 0 < T) :
    ∃ t < T, GapLE F P.feasible (mirrorProxPredictor P F η x₀ t)
      (R * ((η t * L + LJ) / η t) *
        (P.regularizer.divergence xStar x₀ / ((1 - κ) * c * T)) ^ p⁻¹) := by
  obtain ⟨t, htT, ht⟩ :=
    mirrorProx_best_iterate_movement_bound hP hx₀ hF hxStar (fun t ↦ (hη t).le) ha hb hT
  refine ⟨t, htT, ?_⟩
  set x := mirrorProx P F η x₀ t
  set z := mirrorProxPredictor P F η x₀ t
  have hκ' : 0 < 1 - κ := sub_pos.mpr hκ
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  simp only [sub_self, zero_mul, add_zero] at ht
  have hpow : ‖z - x‖ ^ p ≤ P.regularizer.divergence xStar x₀ / ((1 - κ) * c * T) := by
    have h1 := hψ (mirrorProxPredictor_mem (F := F) (η := η) hx₀ t)
      (mirrorProx_mem (F := F) (η := η) hx₀ t)
    rw [le_div_iff₀ (by positivity)]
    have h2 : (1 - κ) * (c * ‖z - x‖ ^ p) ≤ (1 - κ) * P.regularizer.divergence z x :=
      mul_le_mul_of_nonneg_left h1 hκ'.le
    rw [le_div_iff₀ hT'] at ht
    nlinarith
  have hnorm : ‖z - x‖ ≤ (P.regularizer.divergence xStar x₀ / ((1 - κ) * c * T)) ^ p⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (div_nonneg (P.regularizer.divergence_nonneg _ _) (by positivity)) hp).2 hpow
  have hgap := ProxOracle.gapLE_extrapolate (F := F) hP
    (mirrorProx_mem (F := F) (η := η) hx₀ t) (hη t) hdiam
  have hres := ProxOracle.graphResidual_le hFL hψL (mirrorProx_mem (F := F) (η := η) hx₀ t)
    (hη t)
  refine hgap.mono_bound ?_
  have hcoef : 0 ≤ (η t * L + LJ) / η t := by have := hη t; positivity
  calc R * P.graphResidual F (η t) x ≤ R * ((η t * L + LJ) / η t * ‖z - x‖) :=
        mul_le_mul_of_nonneg_left hres hR
    _ ≤ R * ((η t * L + LJ) / η t *
          (P.regularizer.divergence xStar x₀ / ((1 - κ) * c * T)) ^ p⁻¹) := by gcongr
    _ = _ := by ring

/-- **Approximate solutions at a computable horizon.** Under the assumptions of
`mirrorProx_best_iterate_stampacchia_gap_le` with step `η > 0`, if the horizon `T > 0` satisfies
`R (η L + L_J) / η · (D(x⋆, x 0) / ((1 - κ) c T)) ^ (1 / p) ≤ ε`, then some extrapolated point
`z t`, `t < T`, is an `ε`-approximate solution of the variational inequality, and for monotone `F`
also satisfies the Minty gap bound `ε`. -/
@[folklore,
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := bestIterate)
    (rate := "O(T^(-1/p))")]
theorem mirrorProx_best_iterate_approximate_vi_solution {η ε : ℝ} (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.feasible) (hmono : IsMonotoneOn F P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible)
    (hxStar : IsMintySolution F P.feasible xStar) (hη : 0 < η) (hκ : κ < 1) (ha : η * a ≤ κ)
    (hb : η * b ≤ 1) {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hψ : P.regularizer.CoercivePowerOn P.feasible c p) {L LJ : ℝ≥0}
    (hFL : LipschitzOnWith L F P.feasible)
    (hψL : LipschitzOnWith LJ P.regularizer.gradient P.feasible) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ ⦃u⦄, u ∈ P.feasible → ∀ ⦃w⦄, w ∈ P.feasible → ‖u - w‖ ≤ R) {T : ℕ}
    (hT : 0 < T)
    (hbudget : R * ((η * L + LJ) / η) *
      (P.regularizer.divergence xStar x₀ / ((1 - κ) * c * T)) ^ p⁻¹ ≤ ε) :
    ∃ t < T, IsApproxVISolution ε F P.feasible (mirrorProxPredictor P F (fun _ ↦ η) x₀ t) ∧
      MintyGapLE F P.feasible (mirrorProxPredictor P F (fun _ ↦ η) x₀ t) ε := by
  obtain ⟨t, htT, ht⟩ := mirrorProx_best_iterate_stampacchia_gap_le (η := fun _ ↦ η)
    hP hx₀ hF hxStar (fun _ ↦ hη) hκ (fun _ ↦ ha) (fun _ ↦ hb) hc hp hψ hFL hψL hR hdiam hT
  have happrox : IsApproxVISolution ε F P.feasible (mirrorProxPredictor P F (fun _ ↦ η) x₀ t) :=
    isApproxVISolution_iff_gapLE.mpr ⟨mirrorProxPredictor_mem hx₀ t, ht.mono_bound hbudget⟩
  exact ⟨t, htT, happrox, happrox.mintyGapLE hmono⟩


alias mirrorProx_bestIterateResidualBound := mirrorProx_best_iterate_stampacchia_gap_le

@[deprecated (since := "2026-12-13")]
alias exists_lt_movement_mirrorProxOn_le :=
  OptimizationDynamics.mirrorProxOn_best_iterate_movement_bound

@[deprecated (since := "2026-12-13")]
alias exists_lt_movement_le := OptimizationDynamics.mirrorProx_best_iterate_movement_bound

@[deprecated (since := "2026-12-13")]
alias exists_lt_norm_rpow_add_le := OptimizationDynamics.mirrorProx_best_iterate_displacement_bound

@[deprecated (since := "2026-12-13")]
alias exists_lt_gapLE_mirrorProxPredictor :=
  OptimizationDynamics.mirrorProx_best_iterate_stampacchia_gap_le

@[deprecated (since := "2026-12-13")]
alias exists_lt_isApproxVISolution_mirrorProxPredictor :=
  OptimizationDynamics.mirrorProx_best_iterate_approximate_vi_solution

@[deprecated (since := "2026-12-13")]
alias mirrorProxOn_bestIterateMovementBound :=
  OptimizationDynamics.mirrorProxOn_best_iterate_movement_bound

@[deprecated (since := "2026-12-13")]
alias mirrorProx_bestIterateDisplacementBound :=
  OptimizationDynamics.mirrorProx_best_iterate_displacement_bound

@[deprecated (since := "2026-12-13")]
alias mirrorProx_bestIterateMovementBound :=
  OptimizationDynamics.mirrorProx_best_iterate_movement_bound

@[deprecated (since := "2026-12-13")]
alias mirrorProx_bestIterateStampacchiaGap_le :=
  OptimizationDynamics.mirrorProx_best_iterate_stampacchia_gap_le

@[deprecated (since := "2026-12-13")]
alias mirrorProx_bestIterate_approximateVISolution :=
  OptimizationDynamics.mirrorProx_best_iterate_approximate_vi_solution

end OptimizationDynamics
