/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Hilbert.Extragradient.TwoStep
public import OptimizationDynamics.Dynamics.Popov
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
public import OptimizationDynamics.Prox.Projection
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Nonmonotone extragradient and optimistic gradient methods in Hilbert spaces

This module proves convergence rates for nonmonotone extragradient and optimistic (Popov /
past-extragradient) methods under weak Minty variational inequality assumptions in arbitrary real
Hilbert spaces:

* Unconstrained `EG+` (`extragradientPlus`) with boundary step size `γ₁ * L ≤ 1`, obtaining
  square-summable extrapolated residuals `‖T z̄_t‖²`, an `O(1/N)` best-iterate rate, and
  `‖T z̄_t‖ → 0`.
* Constrained Extragradient+ (`cegPlus`) on any nonempty closed convex set `K ⊆ H` in a complete
  real Hilbert space `H`, forming the exact inclusion vector `w_t = T z̄_t + v_t ∈ (T + N_K)(z̄_t)`
  and specializing identically to `extragradientPlus` when `K = Set.univ`.
* Equal-step Popov (`popovStep γ γ T`) and optimistic gradient (`optimisticGradientStep γ T`)
  under weak Minty solutions, connected directly by `semiconj_optimisticGradientStep_popovStep`.

## References

* [diakonikolas2021] for EG+ on weak Minty variational inequalities.
* [gorbunov2023], Lemma 4.1 and Theorem 4.2, for the two-step extragradient descent inequality.
* [popov1980] and [hsieh2019] for Popov's method and its equivalence with optimistic gradient.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

/-! ### Unconstrained EG+ at the boundary `γ₁ * L ≤ 1` -/

section UnconstrainedEGPlus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {L : ℝ≥0}
  {γ₁ γ₂ ρ : ℝ} {z : H}

private theorem extragradientPlus_extrapolated_descent_iterate (hT : LipschitzWith L T)
    (hγ₁ : 0 ≤ γ₁) (hγ₁L : γ₁ * L ≤ 1) (hγ₂ : 0 < γ₂)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) (t : ℕ) :
    ‖extragradientPlus γ₁ γ₂ T z₀ (t + 1) - z‖ ^ 2 ≤
      ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2 -
        γ₂ * (γ₁ - γ₂ - ρ) *
          ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
            γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 := by
  have h := extragradientPlus_descent hT hγ₁ hγ₂.le hwm z₀ t
  have h0 : 0 ≤ γ₁ * L := mul_nonneg hγ₁ L.coe_nonneg
  have hrem : 0 ≤ γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) *
      ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hγ₁ hγ₂.le) (by nlinarith)) (sq_nonneg _)
  linarith

/-- **Summability of extrapolated residuals for EG+ on weak Minty operators.** For `L`-Lipschitz
`T` on any real inner product space with a weak Minty solution `z` of parameter `ρ`, step sizes
`0 ≤ γ₁`, `γ₁ * L ≤ 1` (including the boundary `γ₁ = 1 / L`), and `0 < γ₂ < γ₁ - ρ`, the
extrapolated points `z̄_t = z_t - γ₁ • T z_t` satisfy
`∑_{t < N} ‖T z̄_t‖² ≤ ‖z₀ - z‖² / (γ₂ (γ₁ - γ₂ - ρ))`.

Adapted from [gorbunov2023], Lemma 4.1 and Theorem 4.2: differs from the source by working in any
real inner product space, allowing every real `ρ` and the boundary `γ₁ * L = 1`, and summing the
extrapolated residual `‖T z̄_t‖²` instead of `‖T z_t‖²`. -/
@[main_result, cite gorbunov2023 "Lemma 4.1 and Theorem 4.2 (arXiv v3)" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/N) for the best squared extrapolated residual")]
theorem extragradient_plus_extrapolated_residual_sum_sq_le (hT : LipschitzWith L T)
    (hγ₁ : 0 ≤ γ₁) (hγ₁L : γ₁ * L ≤ 1) (hγ₂ : 0 < γ₂) (hρ : γ₂ < γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) (N : ℕ) :
    ∑ t ∈ range N,
        ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
          γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 ≤
      ‖z₀ - z‖ ^ 2 / (γ₂ * (γ₁ - γ₂ - ρ)) := by
  have hc : 0 < γ₂ * (γ₁ - γ₂ - ρ) := mul_pos hγ₂ (by linarith)
  exact sum_range_le_div_of_le_sub_mul
    (V := fun t ↦ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2)
    (a := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
      γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2)
    hc (fun _ ↦ sq_nonneg _)
    (extragradientPlus_extrapolated_descent_iterate hT hγ₁ hγ₁L hγ₂ hwm z₀) N

/-- **Best-iterate `O(1/N)` extrapolated residual rate for EG+.** Under the hypotheses of
`extragradient_plus_extrapolated_residual_sum_sq_le`, for every `N > 0` some extrapolated point
`z̄_t` with `t < N` satisfies `‖T z̄_t‖² ≤ ‖z₀ - z‖² / (N γ₂ (γ₁ - γ₂ - ρ))`.

Adapted from [diakonikolas2021], Theorem 3.2: differs from the source by working in any real inner
product space, using `extragradientPlus` with arbitrary `0 ≤ γ₁ ≤ 1 / L` and `0 < γ₂ < γ₁ - ρ`,
and allowing arbitrary real `ρ`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/N)")]
theorem extragradient_plus_extrapolated_best_iterate_rate (hT : LipschitzWith L T)
    (hγ₁ : 0 ≤ γ₁) (hγ₁L : γ₁ * L ≤ 1) (hγ₂ : 0 < γ₂) (hρ : γ₂ < γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H)
    {N : ℕ} (hN : 0 < N) :
    ∃ t < N,
      ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
        γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 ≤
      ‖z₀ - z‖ ^ 2 / ((N : ℝ) * (γ₂ * (γ₁ - γ₂ - ρ))) := by
  have hsum := extragradient_plus_extrapolated_residual_sum_sq_le hT hγ₁ hγ₁L hγ₂ hρ hwm z₀ N
  have hne : (range N).Nonempty := nonempty_range_iff.mpr hN.ne'
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le hne
    (f := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
      γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2)
    (g := fun _ ↦ ‖z₀ - z‖ ^ 2 / ((N : ℝ) * (γ₂ * (γ₁ - γ₂ - ρ))))
    (by
      rw [sum_const, card_range, nsmul_eq_mul,
        show (N : ℝ) * (‖z₀ - z‖ ^ 2 / ((N : ℝ) * (γ₂ * (γ₁ - γ₂ - ρ)))) =
          ‖z₀ - z‖ ^ 2 / (γ₂ * (γ₁ - γ₂ - ρ)) by field_simp [hNR.ne']]
      exact hsum)
  exact ⟨t, mem_range.mp ht, hle⟩

/-- **Last-iterate extrapolated residual convergence for EG+.** Under the hypotheses of
`extragradient_plus_extrapolated_residual_sum_sq_le`, `‖T z̄_t‖ → 0`.

Adapted from [gorbunov2023], Theorem 4.2: differs from the source by giving the qualitative limit
of the extrapolated residual in any real inner product space, including `γ₁ * L = 1`. -/
@[cite gorbunov2023 "Theorem 4.2 (arXiv v3)" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := lastIterate)]
theorem extragradient_plus_extrapolated_residual_convergence (hT : LipschitzWith L T)
    (hγ₁ : 0 ≤ γ₁) (hγ₁L : γ₁ * L ≤ 1) (hγ₂ : 0 < γ₂) (hρ : γ₂ < γ₁ - ρ)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) :
    Tendsto (fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
      γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖) atTop (𝓝 0) := by
  have hc : 0 < γ₂ * (γ₁ - γ₂ - ρ) := mul_pos hγ₂ (by linarith)
  have h := (tendsto_zero_of_le_sub_mul
    (V := fun t ↦ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2)
    (a := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
      γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2)
    hc (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (extragradientPlus_extrapolated_descent_iterate hT hγ₁ hγ₁L hγ₂ hwm z₀)).sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

end UnconstrainedEGPlus

/-! ### Constrained Extragradient+ (CEG+) for weak Minty inclusions -/

section ConstrainedEGPlus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The extrapolated point `z̄ = Π_K (x - γ • T x)` of constrained Extragradient+. -/
noncomputable def cegPlusPredictor (K : Set H) (γ : ℝ) (T : H → H) (x : H) : H :=
  metricProjection K (x - γ • T x)

/-- The normal-cone vector `v = γ⁻¹ • (x - z̄) - T x` associated with `z̄ = Π_K (x - γ • T x)`. -/
noncomputable def cegPlusSubgrad (K : Set H) (γ : ℝ) (T : H → H) (x : H) : H :=
  γ⁻¹ • (x - cegPlusPredictor K γ T x) - T x

/-- The inclusion vector `w = T z̄ + v = γ⁻¹ • (x - z̄) + (T z̄ - T x) ∈ (T + N_K)(z̄)`. -/
noncomputable def cegPlusInclusionVec (K : Set H) (γ : ℝ) (T : H → H) (x : H) : H :=
  T (cegPlusPredictor K γ T x) + cegPlusSubgrad K γ T x

/-- One step of constrained Extragradient+ (CEG+):
`z̄ = Π_K (x - γ • T x)`, `x⁺ = x - (β * γ) • (T z̄ + γ⁻¹ • (x - z̄) - T x)`. -/
noncomputable def cegPlusStep (K : Set H) (γ β : ℝ) (T : H → H) (x : H) : H :=
  x - (β * γ) • cegPlusInclusionVec K γ T x

/-- Iterates of constrained Extragradient+ (CEG+) from `z₀`. -/
noncomputable def cegPlus (K : Set H) (γ β : ℝ) (T : H → H) (z₀ : H) : ℕ → H
  | 0 => z₀
  | t + 1 => cegPlusStep K γ β T (cegPlus K γ β T z₀ t)

omit [CompleteSpace H] in
@[simp, folklore, nolint taxonomy]
theorem cegPlus_zero (K : Set H) (γ β : ℝ) (T : H → H) (z₀ : H) :
    cegPlus K γ β T z₀ 0 = z₀ := rfl

omit [CompleteSpace H] in
@[folklore, nolint taxonomy]
theorem cegPlus_succ (K : Set H) (γ β : ℝ) (T : H → H) (z₀ : H) (t : ℕ) :
    cegPlus K γ β T z₀ (t + 1) = cegPlusStep K γ β T (cegPlus K γ β T z₀ t) := rfl

omit [CompleteSpace H] in
@[folklore, nolint taxonomy]
theorem cegPlusInclusionVec_eq (K : Set H) (γ : ℝ) (T : H → H) (x : H) :
    cegPlusInclusionVec K γ T x =
      γ⁻¹ • (x - cegPlusPredictor K γ T x) + (T (cegPlusPredictor K γ T x) - T x) := by
  simp only [cegPlusInclusionVec, cegPlusSubgrad]
  abel

/-- **Normal-cone membership.** For nonempty closed convex `K` and `γ > 0`, the subgradient
`v = γ⁻¹ • (x - z̄) - T x` belongs to the normal cone `N_K(z̄)`. -/
@[folklore, nolint taxonomy]
theorem cegPlusSubgrad_mem_normalCone {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {γ : ℝ} (hγ : 0 < γ) (T : H → H) (x : H) {y : H} (hy : y ∈ K) :
    ⟪cegPlusSubgrad K γ T x, y - cegPlusPredictor K γ T x⟫_ℝ ≤ 0 := by
  have hp := isMetricProjection_metricProjection hne hclosed.isComplete hconv
  have hvi := hp.inner_sub_apply_le_zero (x - γ • T x) hy
  have heq : (x - γ • T x) - metricProjection K (x - γ • T x) = γ • cegPlusSubgrad K γ T x := by
    simp only [cegPlusSubgrad, cegPlusPredictor, smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne',
      one_smul]
    abel
  rw [heq, real_inner_smul_left] at hvi
  exact nonpos_of_mul_nonpos_right hvi hγ

/-- **Unconstrained specialization.** When `K = Set.univ`, `cegPlus` coincides identically with
`extragradientPlus γ (β * γ)`. -/
@[folklore, nolint taxonomy]
theorem cegPlus_univ_eq_extragradientPlus {γ β : ℝ} (hγ : γ ≠ 0) (T : H → H) (z₀ : H) :
    cegPlus (Set.univ : Set H) γ β T z₀ = extragradientPlus γ (β * γ) T z₀ := by
  have hproj : ∀ y : H, metricProjection (Set.univ : Set H) y = y := fun y ↦
    (isMetricProjection_metricProjection (Set.univ_nonempty (α := H))
      isClosed_univ.isComplete convex_univ).apply_of_mem (Set.mem_univ y)
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cegPlus_succ, ih, extragradientPlus_succ]
    simp only [cegPlusStep, cegPlusInclusionVec_eq, cegPlusPredictor, hproj,
      show extragradientPlus γ (β * γ) T z₀ t -
        (extragradientPlus γ (β * γ) T z₀ t - γ • T (extragradientPlus γ (β * γ) T z₀ t)) =
        γ • T (extragradientPlus γ (β * γ) T z₀ t) by abel,
      smul_smul, inv_mul_cancel₀ hγ, one_smul]
    abel_nf

omit [CompleteSpace H] in
/-- **One-step descent for constrained Extragradient+ (CEG+).** For `L`-Lipschitz `T`, `γ > 0`,
`β ≥ 0`, and a point `z` satisfying the inclusion weak Minty inequality
`-(ρ / 2) * ‖w‖² ≤ ⟪w, z̄ - z⟫_ℝ` for `w = T z̄ + v ∈ (T + N_K)(z̄)`:
`‖x⁺ - z‖² ≤ ‖x - z‖² - β (1 - β - ρ / γ) γ² ‖w‖² - β (1 - γ² L²) ‖x - z̄‖²`. -/
@[folklore, nolint taxonomy]
theorem cegPlus_one_step_descent {K : Set H} {T : H → H} {L : ℝ≥0} {γ β ρ : ℝ}
    (hT : LipschitzWith L T) (hγ : 0 < γ) (hβ : 0 ≤ β) {x z : H}
    (hwm : -(ρ / 2) * ‖cegPlusInclusionVec K γ T x‖ ^ 2 ≤
      ⟪cegPlusInclusionVec K γ T x, cegPlusPredictor K γ T x - z⟫_ℝ) :
    ‖cegPlusStep K γ β T x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 -
        β * (γ * (γ * (1 - β) - ρ)) * ‖cegPlusInclusionVec K γ T x‖ ^ 2 -
        β * (1 - γ ^ 2 * L ^ 2) * ‖x - cegPlusPredictor K γ T x‖ ^ 2 := by
  set xb := cegPlusPredictor K γ T x
  set w := cegPlusInclusionVec K γ T x
  set d := T xb - T x
  have hgw : γ • w = (x - xb) + γ • d := by
    dsimp only [w]
    rw [cegPlusInclusionVec_eq, smul_add, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  have hnorm_gw : γ ^ 2 * ‖w‖ ^ 2 =
      ‖x - xb‖ ^ 2 + 2 * γ * ⟪d, x - xb⟫_ℝ + γ ^ 2 * ‖d‖ ^ 2 := by
    calc γ ^ 2 * ‖w‖ ^ 2 = ‖γ • w‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
      _ = ‖(x - xb) + γ • d‖ ^ 2 := by rw [hgw]
      _ = ‖x - xb‖ ^ 2 + 2 * ⟪x - xb, γ • d⟫_ℝ + ‖γ • d‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖x - xb‖ ^ 2 + 2 * γ * ⟪d, x - xb⟫_ℝ + γ ^ 2 * ‖d‖ ^ 2 := by
          rw [real_inner_smul_right, real_inner_comm (x - xb) d, norm_smul,
            Real.norm_of_nonneg hγ.le, mul_pow]; ring
  have hin : 2 * γ * ⟪w, x - z⟫_ℝ =
      2 * γ * ⟪w, xb - z⟫_ℝ + γ ^ 2 * ‖w‖ ^ 2 + ‖x - xb‖ ^ 2 - γ ^ 2 * ‖d‖ ^ 2 := by
    have h1 : ⟪w, x - z⟫_ℝ = ⟪w, xb - z⟫_ℝ + ⟪w, x - xb⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have h2 : γ * ⟪w, x - xb⟫_ℝ = ‖x - xb‖ ^ 2 + γ * ⟪d, x - xb⟫_ℝ := by
      rw [← real_inner_smul_left, hgw, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_smul_left]
    linear_combination 2 * γ * h1 + 2 * h2 - hnorm_gw
  have hL2 : ‖d‖ ^ 2 ≤ L ^ 2 * ‖x - xb‖ ^ 2 := by
    have hd : ‖d‖ ≤ L * ‖x - xb‖ := by
      simpa only [d, norm_sub_rev] using hT.norm_sub_le xb x
    calc ‖d‖ ^ 2 ≤ (L * ‖x - xb‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = L ^ 2 * ‖x - xb‖ ^ 2 := by ring
  have hstep : ‖cegPlusStep K γ β T x - z‖ ^ 2 =
      ‖x - z‖ ^ 2 - 2 * β * γ * ⟪w, x - z⟫_ℝ + β ^ 2 * γ ^ 2 * ‖w‖ ^ 2 := by
    rw [cegPlusStep, show x - (β * γ) • w - z = (x - z) - (β * γ) • w by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - z) w,
      norm_smul, Real.norm_of_nonneg (mul_nonneg hβ hγ.le)]
    ring
  have hwm' : 2 * β * γ * (-(ρ / 2) * ‖w‖ ^ 2) ≤ 2 * β * γ * ⟪w, xb - z⟫_ℝ :=
    mul_le_mul_of_nonneg_left hwm (by positivity)
  have hL2' : β * γ ^ 2 * ‖d‖ ^ 2 ≤ β * γ ^ 2 * ((L : ℝ) ^ 2 * ‖x - xb‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (mul_nonneg hβ (sq_nonneg γ))
  have hlin : ‖cegPlusStep K γ β T x - z‖ ^ 2 =
      ‖x - z‖ ^ 2 - 2 * β * γ * ⟪w, xb - z⟫_ℝ -
        β * (1 - β) * γ ^ 2 * ‖w‖ ^ 2 - β * ‖x - xb‖ ^ 2 + β * γ ^ 2 * ‖d‖ ^ 2 := by
    linear_combination hstep - β * hin
  nlinarith [hlin, hwm', hL2']

omit [CompleteSpace H] in
/-- **Summable inclusion residuals for constrained Extragradient+ (CEG+).** On any nonempty
closed convex set `K ⊆ H` in a complete real Hilbert space `H`, let `T` be `L`-Lipschitz,
`0 < γ`, `γ * L ≤ 1`, `0 < β`, `γ * (1 - β) > ρ`, and let `z` satisfy the inclusion weak Minty
inequality `-(ρ / 2) * ‖w_t‖² ≤ ⟪w_t, z̄_t - z⟫_ℝ` along the CEG+ trajectory. Then
`∑_{t < N} ‖w_t‖² ≤ ‖z₀ - z‖² / (β γ (γ (1 - β) - ρ))`.

Adapted from [diakonikolas2021], Theorem 3.2, and [gorbunov2023], Theorem 4.2: differs from the
sources by supporting arbitrary nonempty closed convex constraints `K` in any complete real Hilbert
space via the normal-cone inclusion vector `w_t ∈ (T + N_K)(z̄_t)`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/N) for the best squared inclusion residual")]
theorem ceg_plus_weak_minty_sum_sq_le {K : Set H} {T : H → H} {L : ℝ≥0} {γ β ρ : ℝ} {z : H}
    (hT : LipschitzWith L T) (hγ : 0 < γ) (hγL : γ * L ≤ 1) (hβ : 0 < β)
    (hρ : ρ < γ * (1 - β)) (z₀ : H)
    (hwm : ∀ t, -(ρ / 2) * ‖cegPlusInclusionVec K γ T (cegPlus K γ β T z₀ t)‖ ^ 2 ≤
      ⟪cegPlusInclusionVec K γ T (cegPlus K γ β T z₀ t),
        cegPlusPredictor K γ T (cegPlus K γ β T z₀ t) - z⟫_ℝ) (N : ℕ) :
    ∑ t ∈ range N, ‖cegPlusInclusionVec K γ T (cegPlus K γ β T z₀ t)‖ ^ 2 ≤
      ‖z₀ - z‖ ^ 2 / (β * (γ * (γ * (1 - β) - ρ))) := by
  have hc : 0 < β * (γ * (γ * (1 - β) - ρ)) := mul_pos hβ (mul_pos hγ (by linarith))
  refine sum_range_le_div_of_le_sub_mul
    (V := fun t ↦ ‖cegPlus K γ β T z₀ t - z‖ ^ 2)
    (a := fun t ↦ ‖cegPlusInclusionVec K γ T (cegPlus K γ β T z₀ t)‖ ^ 2)
    hc (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) N
  have h := cegPlus_one_step_descent hT hγ hβ.le (hwm t)
  have h0 : 0 ≤ γ * L := mul_nonneg hγ.le L.coe_nonneg
  have h1 : 0 ≤ 1 - γ ^ 2 * (L : ℝ) ^ 2 := by nlinarith
  have hrem : 0 ≤ β * (1 - γ ^ 2 * (L : ℝ) ^ 2) *
      ‖cegPlus K γ β T z₀ t - cegPlusPredictor K γ T (cegPlus K γ β T z₀ t)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ.le h1) (sq_nonneg _)
  change ‖cegPlus K γ β T z₀ (t + 1) - z‖ ^ 2 ≤ _
  rw [cegPlus_succ]
  linarith

/-- **Summable natural residuals for constrained CEG+ at a Minty solution.** For any nonempty
closed convex set `K ⊆ H` in a complete real Hilbert space `H`, `L`-Lipschitz `T`, a Minty
solution `z ∈ K`, `0 < γ`, `γ * L < 1`, and `0 < β ≤ 1`, the inclusion weak Minty inequality holds
automatically with `ρ = 0`, and the natural residuals `γ⁻¹ (z_t - z̄_t)` satisfy
`∑_{t < N} ‖γ⁻¹ • (z_t - z̄_t)‖² ≤ ‖z₀ - z‖² / (β γ² (1 - γ² L²))`. -/
@[folklore, nolint taxonomy]
theorem ceg_plus_minty_natural_residual_sum_sq_le {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {T : H → H} {L : ℝ≥0} {γ β : ℝ} {z : H}
    (hT : LipschitzWith L T) (hγ : 0 < γ) (hγL : γ * L < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hz : IsMintySolution (fun x ↦ innerSL ℝ (T x)) K z) (z₀ : H) (N : ℕ) :
    ∑ t ∈ range N,
        ‖γ⁻¹ • (cegPlus K γ β T z₀ t - cegPlusPredictor K γ T (cegPlus K γ β T z₀ t))‖ ^ 2 ≤
      ‖z₀ - z‖ ^ 2 / (β * γ ^ 2 * (1 - γ ^ 2 * L ^ 2)) := by
  have h0 : 0 ≤ γ * L := mul_nonneg hγ.le L.coe_nonneg
  have hc : 0 < β * γ ^ 2 * (1 - γ ^ 2 * L ^ 2) :=
    mul_pos (mul_pos hβ (sq_pos_of_pos hγ)) (by nlinarith)
  refine sum_range_le_div_of_le_sub_mul
    (V := fun t ↦ ‖cegPlus K γ β T z₀ t - z‖ ^ 2)
    (a := fun t ↦
      ‖γ⁻¹ • (cegPlus K γ β T z₀ t - cegPlusPredictor K γ T (cegPlus K γ β T z₀ t))‖ ^ 2)
    hc (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) N
  set xt := cegPlus K γ β T z₀ t
  set xb := cegPlusPredictor K γ T xt
  have hxbK : xb ∈ K :=
    (isMetricProjection_metricProjection hne hclosed.isComplete hconv).mem _
  have hwm : -(0 / 2 : ℝ) * ‖cegPlusInclusionVec K γ T xt‖ ^ 2 ≤
      ⟪cegPlusInclusionVec K γ T xt, xb - z⟫_ℝ := by
    rw [cegPlusInclusionVec, inner_add_left]
    have h1 : 0 ≤ ⟪T xb, xb - z⟫_ℝ := hz.2 hxbK
    have h2 : 0 ≤ ⟪cegPlusSubgrad K γ T xt, xb - z⟫_ℝ := by
      have hn := cegPlusSubgrad_mem_normalCone hne hclosed hconv hγ T xt hz.1
      rw [show xb - z = -(z - xb) by abel, inner_neg_right]
      linarith
    simp only [neg_zero, zero_div, zero_mul]
    linarith
  have h := cegPlus_one_step_descent hT hγ hβ.le hwm
  have hrem : 0 ≤ β * (γ * (γ * (1 - β) - 0)) * ‖cegPlusInclusionVec K γ T xt‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ.le (mul_nonneg hγ.le (by nlinarith))) (sq_nonneg _)
  have hnorm : γ ^ 2 * ‖γ⁻¹ • (xt - xb)‖ ^ 2 = ‖xt - xb‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), mul_pow,
      inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hγ.ne'), one_mul]
  have heq : β * γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ‖γ⁻¹ • (xt - xb)‖ ^ 2 =
      β * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ‖xt - xb‖ ^ 2 := by
    rw [show β * γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ‖γ⁻¹ • (xt - xb)‖ ^ 2 =
      β * (1 - γ ^ 2 * (L : ℝ) ^ 2) * (γ ^ 2 * ‖γ⁻¹ • (xt - xb)‖ ^ 2) by ring, hnorm]
  change ‖cegPlus K γ β T z₀ (t + 1) - z‖ ^ 2 ≤ _
  rw [cegPlus_succ]
  linarith

end ConstrainedEGPlus

/-! ### Nonmonotone Popov / Optimistic Gradient -/

section NonmonotonePopov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {L : ℝ≥0}
  {γ ρ : ℝ} {z : H}

/-- **One-step Lyapunov inequality for equal-step Popov on weak Minty operators.** For
`L`-Lipschitz `T`, `γ > 0`, `ρ ≥ 0`, and a weak Minty solution `z` with parameter `ρ`, the
Lyapunov energy `V_t = ‖x_t - z‖² + ‖x_t - x̄_{t-1}‖²` along `p_t = (popovStep γ γ T)^[t] p₀`
satisfies, for every `t ≥ 1`,
`V_{t+1} ≤ V_t - γ (γ - 2 ρ - 4 L² γ² (γ + ρ)) ‖g_t‖² - (1 - 4 L² γ (γ + ρ)) ‖x_t - x̄_{t-1}‖²`. -/
private theorem popov_weak_minty_descent_succ (hT : LipschitzWith L T) (hγ : 0 < γ)
    (hρ0 : 0 ≤ ρ) (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z)
    (p₀ : H × H) (t : ℕ) :
    let p := fun k ↦ (popovStep γ γ T)^[k] p₀
    let xb := fun k ↦ (p k).1 - γ • (p k).2
    let V := fun k ↦ ‖(p (k + 1)).1 - z‖ ^ 2 + ‖(p (k + 1)).1 - xb k‖ ^ 2
    V (t + 1) ≤ V t -
      γ * (γ - 2 * ρ - 4 * L ^ 2 * γ ^ 2 * (γ + ρ)) * ‖(p (t + 1)).2‖ ^ 2 -
      (1 - 4 * L ^ 2 * γ * (γ + ρ)) * ‖(p (t + 1)).1 - xb t‖ ^ 2 := by
  intro p xb V
  have hp_succ : ∀ k, p (k + 1) = popovStep γ γ T (p k) := fun k ↦ by
    simp [p, Function.iterate_succ_apply']
  have h1 : (p (t + 2)).1 = (p (t + 1)).1 - γ • T (xb (t + 1)) := by
    rw [hp_succ (t + 1)]; rfl
  have h2 : (p (t + 1)).2 = T (xb t) := by
    rw [hp_succ t]; rfl
  set x := (p (t + 1)).1
  set g := (p (t + 1)).2
  set y := xb (t + 1)
  set y₀ := xb t
  set a := T y
  have hstep : ‖x - γ • a - z‖ ^ 2 =
      ‖x - z‖ ^ 2 - 2 * γ * ⟪a, y - z⟫_ℝ - 2 * γ ^ 2 * ⟪a, g⟫_ℝ + γ ^ 2 * ‖a‖ ^ 2 := by
    have hin : ⟪x - z, a⟫_ℝ = ⟪a, y - z⟫_ℝ + γ * ⟪a, g⟫_ℝ := by
      rw [show x - z = (y - z) + γ • g by simp [y, xb]; abel, inner_add_left,
        real_inner_smul_left, real_inner_comm (y - z) a, real_inner_comm g a]
    rw [show x - γ • a - z = (x - z) - γ • a by abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le, hin]
    ring
  have hpol : -2 * ⟪a, g⟫_ℝ + ‖a‖ ^ 2 = ‖a - g‖ ^ 2 - ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  have hdiff : ‖x - γ • a - y‖ ^ 2 = γ ^ 2 * ‖a - g‖ ^ 2 := by
    rw [show x - γ • a - y = -(γ • (a - g)) by simp [y, xb]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ.le, mul_pow]
  have hwm' : -ρ * ‖a‖ ^ 2 ≤ 2 * ⟪a, y - z⟫_ℝ := by
    have h := (isWeakMintySolution_innerSL_iff.mp hwm).2 (mem_univ y)
    linarith
  have hsq_a : ‖a‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * ‖a - g‖ ^ 2 := by
    have htri : ‖a‖ ≤ ‖g‖ + ‖a - g‖ := by
      calc ‖a‖ = ‖g + (a - g)‖ := by abel_nf
        _ ≤ ‖g‖ + ‖a - g‖ := norm_add_le _ _
    nlinarith [sq_nonneg (‖g‖ - ‖a - g‖), norm_nonneg a, norm_nonneg g, norm_nonneg (a - g)]
  have hL_ag : ‖a - g‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (γ ^ 2 * ‖g‖ ^ 2 + ‖x - y₀‖ ^ 2) := by
    have hlip : ‖a - g‖ ≤ L * ‖y - y₀‖ := by
      simpa only [a, g, h2] using hT.norm_sub_le y y₀
    have htri : ‖y - y₀‖ ≤ γ * ‖g‖ + ‖x - y₀‖ := by
      have hy_eq : y - y₀ = -(γ • g) + (x - y₀) := by
        dsimp only [y, xb, x, g]; abel
      calc ‖y - y₀‖ = ‖-(γ • g) + (x - y₀)‖ := by rw [hy_eq]
        _ ≤ ‖-(γ • g)‖ + ‖x - y₀‖ := norm_add_le _ _
        _ = γ * ‖g‖ + ‖x - y₀‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
    have hsq_y : ‖y - y₀‖ ^ 2 ≤ 2 * (γ ^ 2 * ‖g‖ ^ 2 + ‖x - y₀‖ ^ 2) := by
      nlinarith [sq_nonneg (γ * ‖g‖ - ‖x - y₀‖), norm_nonneg (y - y₀), norm_nonneg g,
        norm_nonneg (x - y₀), hγ.le]
    calc ‖a - g‖ ^ 2 ≤ (L * ‖y - y₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = (L : ℝ) ^ 2 * ‖y - y₀‖ ^ 2 := by ring
      _ ≤ (L : ℝ) ^ 2 * (2 * (γ ^ 2 * ‖g‖ ^ 2 + ‖x - y₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_y (sq_nonneg _)
      _ = 2 * (L : ℝ) ^ 2 * (γ ^ 2 * ‖g‖ ^ 2 + ‖x - y₀‖ ^ 2) := by ring
  change ‖(p (t + 2)).1 - z‖ ^ 2 + ‖(p (t + 2)).1 - y‖ ^ 2 ≤
    (‖x - z‖ ^ 2 + ‖x - y₀‖ ^ 2) -
      γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ)) * ‖g‖ ^ 2 -
      (1 - 4 * (L : ℝ) ^ 2 * γ * (γ + ρ)) * ‖x - y₀‖ ^ 2
  rw [h1]
  have h1' : ‖x - γ • a - z‖ ^ 2 + ‖x - γ • a - y‖ ^ 2 ≤
      ‖x - z‖ ^ 2 + γ * ρ * ‖a‖ ^ 2 - γ ^ 2 * ‖g‖ ^ 2 + 2 * γ ^ 2 * ‖a - g‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hwm' hγ.le
    linear_combination hstep + hdiff + γ ^ 2 * hpol + this
  have h2' : γ * ρ * ‖a‖ ^ 2 ≤ γ * ρ * (2 * ‖g‖ ^ 2 + 2 * ‖a - g‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_a (mul_nonneg hγ.le hρ0)
  have h3' : 2 * γ * (γ + ρ) * ‖a - g‖ ^ 2 ≤
      2 * γ * (γ + ρ) * (2 * (L : ℝ) ^ 2 * (γ ^ 2 * ‖g‖ ^ 2 + ‖x - y₀‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hL_ag (by positivity)
  have hcoef : 2 * γ * (γ + ρ) * (2 * (L : ℝ) ^ 2 * (γ ^ 2 * ‖g‖ ^ 2 + ‖x - y₀‖ ^ 2)) =
      4 * (L : ℝ) ^ 2 * γ ^ 3 * (γ + ρ) * ‖g‖ ^ 2 +
        4 * (L : ℝ) ^ 2 * γ * (γ + ρ) * ‖x - y₀‖ ^ 2 := by ring
  have hcoef2 : γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ)) * ‖g‖ ^ 2 =
      γ ^ 2 * ‖g‖ ^ 2 - 2 * γ * ρ * ‖g‖ ^ 2 -
        4 * (L : ℝ) ^ 2 * γ ^ 3 * (γ + ρ) * ‖g‖ ^ 2 := by ring
  have hbound : ‖x - γ • a - z‖ ^ 2 + ‖x - γ • a - y‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - γ ^ 2 * ‖g‖ ^ 2 +
        2 * γ * ρ * ‖g‖ ^ 2 + 2 * γ * (γ + ρ) * ‖a - g‖ ^ 2 := by
    nlinarith [h1', h2']
  nlinarith [hbound, h3', hcoef, hcoef2]

/-- **Summable residuals of equal-step Popov on weak Minty operators.** Let `T` be `L`-Lipschitz
on any real inner product space with a weak Minty solution `z` of parameter `ρ ≥ 0` (setting
`ρ = 0` recovers Minty for `γ L < 1 / 2`). If `γ > 0`, `4 L² γ (γ + ρ) ≤ 1`, and
`c := γ (γ - 2 ρ - 4 L² γ² (γ + ρ)) > 0`, then along `p_k = (popovStep γ γ T)^[k] p₀` with
`x̄_k = (p k).1 - γ • (p k).2`,
`∑_{t < N} ‖(p (t + 1)).2‖² ≤ (‖(p 1).1 - z‖² + ‖(p 1).1 - x̄_0‖²) / c`.

Adapted from [popov1980] and [hsieh2019]: differs from the sources by handling nonmonotone weak
Minty operators in any real inner product space with explicit Lyapunov constant `c`. -/
@[main_result, cite hsieh2019 "Single-call extragradient / Popov" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := optimisticGradient) (mode := bestIterate)
    (rate := "O(1/N) for the best squared residual")]
theorem popov_weak_minty_sum_sq_le (hT : LipschitzWith L T) (hγ : 0 < γ) (hρ0 : 0 ≤ ρ)
    (hstep1 : 4 * (L : ℝ) ^ 2 * γ * (γ + ρ) ≤ 1)
    (hstep2 : 0 < γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (p₀ : H × H) (N : ℕ) :
    let p := fun k ↦ (popovStep γ γ T)^[k] p₀
    let xb := fun k ↦ (p k).1 - γ • (p k).2
    ∑ t ∈ range N, ‖(p (t + 1)).2‖ ^ 2 ≤
      (‖(p 1).1 - z‖ ^ 2 + ‖(p 1).1 - xb 0‖ ^ 2) /
        (γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))) := by
  intro p xb
  have hc : 0 < γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ)) := mul_pos hγ hstep2
  refine sum_range_le_div_of_le_sub_mul
    (V := fun k ↦ ‖(p (k + 1)).1 - z‖ ^ 2 + ‖(p (k + 1)).1 - xb k‖ ^ 2)
    (a := fun k ↦ ‖(p (k + 1)).2‖ ^ 2)
    hc (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun t ↦ ?_) N
  have h := popov_weak_minty_descent_succ hT hγ hρ0 hwm p₀ t
  have hrem : 0 ≤ (1 - 4 * (L : ℝ) ^ 2 * γ * (γ + ρ)) * ‖(p (t + 1)).1 - xb t‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **Summable residuals of optimistic gradient on weak Minty operators.** Directly transferring
`popov_weak_minty_sum_sq_le` via `semiconj_optimisticGradientStep_popovStep`, for `w_t =
((optimisticGradientStep γ T)^[t] (w₀, w₀)).1`,
`∑_{t < N} ‖T w_t‖² ≤ (‖w₀ - z‖² + γ² ‖T w₀‖²) / (γ (γ - 2 ρ - 4 L² γ² (γ + ρ)))`.

Adapted from [hsieh2019]: differs from the source by working for weak Minty operators in any real
inner product space with explicit Lyapunov constant. -/
@[main_result, cite hsieh2019 "Past extragradient and optimistic gradient" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := optimisticGradient) (mode := bestIterate)
    (rate := "O(1/N) for the best squared residual")]
theorem optimistic_gradient_weak_minty_sum_sq_le (hT : LipschitzWith L T) (hγ : 0 < γ)
    (hρ0 : 0 ≤ ρ) (hstep1 : 4 * (L : ℝ) ^ 2 * γ * (γ + ρ) ≤ 1)
    (hstep2 : 0 < γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (w₀ : H) (N : ℕ) :
    ∑ t ∈ range N, ‖T ((optimisticGradientStep γ T)^[t] (w₀, w₀)).1‖ ^ 2 ≤
      (‖w₀ - z‖ ^ 2 + γ ^ 2 * ‖T w₀‖ ^ 2) /
        (γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))) := by
  let p₀ : H × H := (w₀ + γ • T w₀, T w₀)
  have h := popov_weak_minty_sum_sq_le hT hγ hρ0 hstep1 hstep2 hwm p₀ N
  dsimp only at h
  have hg_eq : ∀ t, ((popovStep γ γ T)^[t + 1] p₀).2 =
      T ((optimisticGradientStep γ T)^[t] (w₀, w₀)).1 := fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact congrArg T (popov_query_eq_optimistic_iterate γ T w₀ t)
  have hp1_eq : ((popovStep γ γ T)^[1] p₀).1 = w₀ := by
    simp [p₀, popovStep]
  have hxb0_eq : p₀.1 - γ • p₀.2 = w₀ := by
    simp [p₀]
  have hnorm0 : ‖w₀ - z‖ ^ 2 ≤ ‖w₀ - z‖ ^ 2 + γ ^ 2 * ‖T w₀‖ ^ 2 := by
    nlinarith [sq_nonneg γ, sq_nonneg ‖T w₀‖]
  have hc : 0 < γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ)) := mul_pos hγ hstep2
  calc ∑ t ∈ range N, ‖T ((optimisticGradientStep γ T)^[t] (w₀, w₀)).1‖ ^ 2
      = ∑ t ∈ range N, ‖((popovStep γ γ T)^[t + 1] p₀).2‖ ^ 2 :=
        sum_congr rfl fun t _ ↦ by rw [hg_eq t]
    _ ≤ (‖((popovStep γ γ T)^[1] p₀).1 - z‖ ^ 2 +
          ‖((popovStep γ γ T)^[1] p₀).1 - (p₀.1 - γ • p₀.2)‖ ^ 2) /
          (γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))) := h
    _ = ‖w₀ - z‖ ^ 2 / (γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))) := by
        rw [hp1_eq, hxb0_eq, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    _ ≤ (‖w₀ - z‖ ^ 2 + γ ^ 2 * ‖T w₀‖ ^ 2) /
          (γ * (γ - 2 * ρ - 4 * (L : ℝ) ^ 2 * γ ^ 2 * (γ + ρ))) :=
        div_le_div_of_nonneg_right hnorm0 hc.le

end NonmonotonePopov

end OptimizationDynamics
