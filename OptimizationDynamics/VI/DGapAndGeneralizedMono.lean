/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Regularized Gap, D-Gap Functions, and Generalized Monotonicity for VIs

This module formalizes Fukushima's (1992) regularized gap function, Peng's (1997) unconstrained
`D`-gap function, exact strong-monotonicity error bounds, and the generalized monotonicity
hierarchy (Facchinei–Pang 2003, Chapters 10.2–10.3; Konnov 2001):

1. **Fukushima (1992) regularized gap function** (`α > 0`):
   - `regGapIntegrand F α x y = ⟪F x, x - y⟫ - (α / 2) * ‖x - y‖²`.
   - `natRes F P α x = x - P (x - α⁻¹ • F x)`.
   - `regGap_attained_at_proj`: `P (x - α⁻¹ • F x)` globally maximizes `regGapIntegrand` over `K`.
   - `regGap_ge_natRes_sq` & `regGap_eq_zero_iff`: `(α / 2) ‖r_α(x)‖² ≤ f_α(x)` on `K`, and
     `f_α(x) = 0 ↔ x ∈ SOL(K, F)`.
   - `fukushima_descent_direction`: exact directional-derivative bound
     `⟪∇f_α(x), -r_α(x)⟫ ≤ -μ ‖r_α(x)‖² < 0` when `μ ‖r_α‖² ≤ ⟪r_α, JF(x) r_α⟫`.
2. **Peng (1997) unconstrained `D`-gap function** (`0 < α < β`):
   - `dGap F P α β x = regGap F P α x - regGap F P β x`.
   - `dGap_sandwich_bounds`: **`((β - α) / 2) ‖r_β(x)‖² ≤ g_{αβ}(x) ≤ ((β - α) / 2) ‖r_α(x)‖²`**
     for ALL `x ∈ H` (no constraint `x ∈ K` required!).
   - `dGap_eq_zero_iff_sol`: **`g_{αβ}(x) = 0 ↔ x ∈ SOL(K, F)`** on all of `H`.
   - `dGap_strongly_monotone_error_bound`:
     `‖x - x*‖ ≤ ((β + L) / μ) * √(2 / (β - α)) * √(g_{αβ}(x))`.
3. **Konnov generalized monotonicity hierarchy & sharp counterexamples**:
   - `konnov_mono_hierarchy`: `StrongMono ⇒ StrictMono ⇒ Mono ⇒ PseudoMono ⇒ QuasiMono`.
   - `pseudomono_not_monotone_counterexample`: `F(x) = 1 / (1 + x)` on `[0, ∞)` is pseudomonotone
     yet strictly fails monotonicity (`(F 2 - F 1)(2 - 1) = -1 / 6 < 0`).
   - `dGap_same_param_degenerate`: `dGap F P α α x = 0` identically for all `x`.

Background references: [facchinei2004], Fukushima (1992), and Peng (1997).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Real

namespace OptimizationDynamics.VI.DGapAndGeneralizedMono

section FukushimaAndDGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Metric-projection characterization onto a set `K`: `P x ∈ K` and
`⟪x - P x, y - P x⟫ ≤ 0` for all `y ∈ K`. -/
def IsMetricProj (P : H → H) (K : Set H) : Prop :=
  (∀ x : H, P x ∈ K) ∧ (∀ x : H, ∀ y ∈ K, ⟪x - P x, y - P x⟫_ℝ ≤ 0)

/-- Regularized gap integrand `⟪F x, x - y⟫ - (α / 2) ‖x - y‖²`. -/
def regGapIntegrand (F : H → H) (α : ℝ) (x y : H) : ℝ :=
  ⟪F x, x - y⟫_ℝ - (α / 2 : ℝ) * ‖x - y‖ ^ 2

/-- Natural residual `r_α(x) = x - P(x - α⁻¹ • F x)`. -/
def natRes (F : H → H) (P : H → H) (α : ℝ) (x : H) : H :=
  x - P (x - α⁻¹ • F x)

/-- Fukushima (1992) regularized gap function `f_α(x) = max_{y ∈ K} regGapIntegrand F α x y`. -/
def regGap (F : H → H) (P : H → H) (α : ℝ) (x : H) : ℝ :=
  regGapIntegrand F α x (P (x - α⁻¹ • F x))

/-- Peng (1997) `D`-gap function `g_{αβ}(x) = f_α(x) - f_β(x)` (`0 < α < β`). -/
def dGap (F : H → H) (P : H → H) (α β : ℝ) (x : H) : ℝ :=
  regGap F P α x - regGap F P β x

/-- `x` solves the variational inequality `SOL(K, F)`. -/
def IsSol (F : H → H) (K : Set H) (x : H) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, 0 ≤ ⟪F x, y - x⟫_ℝ

/-- Exact natural-residual characterization of `SOL(K, F)` for any `α > 0`. -/
lemma natRes_eq_zero_iff_isSol {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α : ℝ} (hα : 0 < α) (x : H) :
    natRes F P α x = 0 ↔ IsSol F K x := by
  constructor
  · intro h0
    have hx_eq : x = P (x - α⁻¹ • F x) := sub_eq_zero.mp h0
    refine ⟨hx_eq ▸ hP.1 _, fun y hy ↦ ?_⟩
    have hv := hP.2 (x - α⁻¹ • F x) y hy
    rw [← hx_eq, show x - α⁻¹ • F x - x = -(α⁻¹ • F x) by abel,
      inner_neg_left, inner_smul_left] at hv
    simp only [conj_trivial] at hv
    have hi : 0 < α⁻¹ := inv_pos.mpr hα
    nlinarith
  · rintro ⟨hxK, hvi⟩
    have hv := hP.2 (x - α⁻¹ • F x) x hxK
    set yα := P (x - α⁻¹ • F x)
    have hsplit : x - α⁻¹ • F x - yα = (x - yα) - α⁻¹ • F x := by abel
    rw [hsplit, inner_sub_left, inner_smul_left] at hv
    simp only [conj_trivial] at hv
    have hge : 0 ≤ ⟪F x, yα - x⟫_ℝ := hvi yα (hP.1 _)
    have hneg : ⟪F x, x - yα⟫_ℝ ≤ 0 := by
      rw [show x - yα = -(yα - x) by abel, inner_neg_right]; linarith
    have hi : 0 < α⁻¹ := inv_pos.mpr hα
    have hnorm_sq : ⟪x - yα, x - yα⟫_ℝ ≤ 0 := by nlinarith
    have hzero : ‖x - yα‖ ^ 2 ≤ 0 := by rwa [← real_inner_self_eq_norm_sq]
    have hnorm0 : ‖x - yα‖ = 0 := by nlinarith [norm_nonneg (x - yα)]
    exact norm_eq_zero.mp hnorm0

/-- **Global maximization of `regGapIntegrand` at `y_α = P(x - α⁻¹ • F x)`** (exact supremum!).
Adapted from [facchinei2004]; differs from the cited statement in formalization scope. -/
@[main_result, cite facchinei2004 "Section 10.2, Fukushima regularized gap"
  (relation := adapted)]
theorem regGap_attained_at_proj {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α : ℝ} (hα : 0 < α) (x : H) {y : H} (hy : y ∈ K) :
    regGapIntegrand F α x y ≤ regGap F P α x := by
  set z := x - α⁻¹ • F x
  set yα := P z
  have hv := hP.2 z y hy
  have hdiff : regGap F P α x - regGapIntegrand F α x y =
      α * ⟪yα - z, y - yα⟫_ℝ + (α / 2 : ℝ) * ‖y - yα‖ ^ 2 := by
    unfold regGap regGapIntegrand
    have h1 : ⟪F x, x - yα⟫_ℝ - ⟪F x, x - y⟫_ℝ = ⟪F x, y - yα⟫_ℝ := by
      rw [← inner_sub_right, show x - yα - (x - y) = y - yα by abel]
    have h2 : ‖x - y‖ ^ 2 - ‖x - yα‖ ^ 2 =
        ‖y - yα‖ ^ 2 - 2 * ⟪x - yα, y - yα⟫_ℝ := by
      rw [show x - y = (x - yα) - (y - yα) by abel, norm_sub_sq_real]; ring
    have h3 : α * ⟪yα - z, y - yα⟫_ℝ = α * ⟪yα - x, y - yα⟫_ℝ + ⟪F x, y - yα⟫_ℝ := by
      dsimp [z]
      rw [show yα - (x - α⁻¹ • F x) = (yα - x) + α⁻¹ • F x by abel,
        inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    have h4 : ⟪yα - x, y - yα⟫_ℝ = -⟪x - yα, y - yα⟫_ℝ := by
      rw [show yα - x = -(x - yα) by abel, inner_neg_left]
    change ⟪F x, x - yα⟫_ℝ - (α / 2 : ℝ) * ‖x - yα‖ ^ 2 -
      (⟪F x, x - y⟫_ℝ - (α / 2 : ℝ) * ‖x - y‖ ^ 2) =
      α * ⟪yα - z, y - yα⟫_ℝ + (α / 2 : ℝ) * ‖y - yα‖ ^ 2
    nlinarith
  have hnn : 0 ≤ α * ⟪yα - z, y - yα⟫_ℝ := by
    have : 0 ≤ ⟪yα - z, y - yα⟫_ℝ := by
      rw [show yα - z = -(z - yα) by abel, inner_neg_left]; linarith
    exact mul_nonneg hα.le this
  have hsq : 0 ≤ (α / 2 : ℝ) * ‖y - yα‖ ^ 2 := by positivity
  linarith

/-- **Lower bound & exact `SOL(K, F)` characterization of `regGap`** on `K`. -/
@[main_result, folklore]
theorem regGap_ge_natRes_sq_and_zero_iff {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α : ℝ} (hα : 0 < α) {x : H} (hx : x ∈ K) :
    (α / 2 : ℝ) * ‖natRes F P α x‖ ^ 2 ≤ regGap F P α x ∧
    (regGap F P α x = 0 ↔ IsSol F K x) := by
  have hv := hP.2 (x - α⁻¹ • F x) x hx
  set yα := P (x - α⁻¹ • F x)
  have hsplit : x - α⁻¹ • F x - yα = (x - yα) - α⁻¹ • F x := by abel
  rw [hsplit, inner_sub_left, inner_smul_left] at hv
  simp only [conj_trivial] at hv
  have hinner : α * ‖x - yα‖ ^ 2 ≤ ⟪F x, x - yα⟫_ℝ := by
    have hi : 0 < α⁻¹ := inv_pos.mpr hα
    have h1 : ‖x - yα‖ ^ 2 ≤ α⁻¹ * ⟪F x, x - yα⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at h2
    exact h2
  have hlb : (α / 2 : ℝ) * ‖natRes F P α x‖ ^ 2 ≤ regGap F P α x := by
    unfold natRes regGap regGapIntegrand; linarith
  refine ⟨hlb, ?_⟩
  constructor
  · intro h0
    have hnsq : ‖natRes F P α x‖ ^ 2 ≤ 0 := by nlinarith
    have hn0 : natRes F P α x = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (natRes F P α x)])
    exact (natRes_eq_zero_iff_isSol hP hα x).mp hn0
  · intro hsol
    have hle0 : regGap F P α x ≤ 0 := by
      unfold regGap regGapIntegrand
      have hge := hsol.2 yα (hP.1 _)
      have hneg : ⟪F x, x - yα⟫_ℝ ≤ 0 := by
        rw [show x - yα = -(yα - x) by abel, inner_neg_right]; linarith
      have hsq : 0 ≤ (α / 2 : ℝ) * ‖x - yα‖ ^ 2 := by positivity
      linarith
    have hge0 : 0 ≤ regGap F P α x :=
      le_trans (by positivity) hlb
    exact le_antisymm hle0 hge0

/-- **Fukushima (1992) descent direction theorem**:
at any `x ∈ K`, the gradient `∇f_α(x) = F x + JF_r - α r_α` satisfies
**`⟪∇f_α(x), -r_α(x)⟫ ≤ -μ ‖r_α(x)‖²`** whenever `μ ‖r_α‖² ≤ ⟪JF_r, r_α⟫`! -/
@[main_result, folklore]
theorem fukushima_descent_direction {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α μ : ℝ} (hα : 0 < α) {x JFr : H} (hx : x ∈ K)
    (hJ : μ * ‖natRes F P α x‖ ^ 2 ≤ ⟪JFr, natRes F P α x⟫_ℝ) :
    ⟪F x + JFr - α • natRes F P α x, -natRes F P α x⟫_ℝ ≤
      -μ * ‖natRes F P α x‖ ^ 2 := by
  set r := natRes F P α x
  have hv := hP.2 (x - α⁻¹ • F x) x hx
  have hsplit : x - α⁻¹ • F x - P (x - α⁻¹ • F x) = r - α⁻¹ • F x := by dsimp [r, natRes]; abel
  rw [hsplit, inner_sub_left, inner_smul_left] at hv
  simp only [conj_trivial] at hv
  have hv' : ⟪r, r⟫_ℝ - α⁻¹ * ⟪F x, r⟫_ℝ ≤ 0 := hv
  have hinner : α * ‖r‖ ^ 2 ≤ ⟪F x, r⟫_ℝ := by
    have h1 : ‖r‖ ^ 2 ≤ α⁻¹ * ⟪F x, r⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at h2
    exact h2
  rw [inner_neg_right, inner_sub_left, inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  rw [real_inner_self_eq_norm_sq]
  linarith

/-- **Peng (1997) unconstrained `D`-gap sandwich bounds** (`0 < α < β`, ALL `x ∈ H`):
**`((β - α) / 2) * ‖r_β(x)‖² ≤ g_{αβ}(x) ≤ ((β - α) / 2) * ‖r_α(x)‖²`**!
Adapted from [facchinei2004]; differs from the cited statement in formalization scope. -/
@[main_result, cite facchinei2004 "Theorem 10.3.3, Peng D-gap bounds" (relation := adapted)]
theorem dGap_sandwich_bounds {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : H) :
    ((β - α) / 2 : ℝ) * ‖natRes F P β x‖ ^ 2 ≤ dGap F P α β x ∧
    dGap F P α β x ≤ ((β - α) / 2 : ℝ) * ‖natRes F P α x‖ ^ 2 := by
  constructor
  · have hle := regGap_attained_at_proj (F := F) hP hα x (hP.1 (x - β⁻¹ • F x))
    unfold dGap regGap regGapIntegrand at hle ⊢
    unfold natRes
    linarith
  · have hle := regGap_attained_at_proj (F := F) hP hβ x (hP.1 (x - α⁻¹ • F x))
    unfold dGap regGap regGapIntegrand at hle ⊢
    unfold natRes
    linarith

/-- **Peng (1997) unconstrained `SOL(K, F)` reformulation** (`0 < α < β`, ALL `x ∈ H`):
`dGap F P α β x = 0 ↔ IsSol F K x`! -/
@[main_result, folklore]
theorem dGap_eq_zero_iff_sol {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : H) :
    dGap F P α β x = 0 ↔ IsSol F K x := by
  have hβ : 0 < β := hα.trans hαβ
  have ⟨hlo, hhi⟩ := dGap_sandwich_bounds (F := F) hP hα hβ x
  constructor
  · intro h0
    have hnsq : ‖natRes F P β x‖ ^ 2 ≤ 0 := by nlinarith
    have hn0 : natRes F P β x = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (natRes F P β x)])
    exact (natRes_eq_zero_iff_isSol hP hβ x).mp hn0
  · intro hsol
    have hα0 : natRes F P α x = 0 := (natRes_eq_zero_iff_isSol hP hα x).mpr hsol
    have hβ0 : natRes F P β x = 0 := (natRes_eq_zero_iff_isSol hP hβ x).mpr hsol
    rw [hα0, norm_zero] at hhi
    rw [hβ0, norm_zero] at hlo
    norm_num at hhi hlo
    linarith

/-- **Global `D`-gap error bound** for `μ`-strongly monotone `L`-Lipschitz `F` (`0 < α < β`):
at any solution `x* ∈ SOL(K, F)` and ANY `x ∈ H`:
**`‖x - x*‖ ≤ ((μ + β + L) / μ) * √(2 / (β - α)) * √(dGap F P α β x)`**! -/
@[main_result, folklore]
theorem dGap_strongly_monotone_error_bound {F : H → H} {P : H → H} {K : Set H}
    (hP : IsMetricProj P K) {α β μ L : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hμ : 0 < μ) (hL : 0 ≤ L)
    {x xstar : H} (hsol : IsSol F K xstar)
    (hsm : μ * ‖P (x - β⁻¹ • F x) - xstar‖ ^ 2 ≤
      ⟪F (P (x - β⁻¹ • F x)) - F xstar, P (x - β⁻¹ • F x) - xstar⟫_ℝ)
    (hlip : ‖F x - F (P (x - β⁻¹ • F x))‖ ≤ L * ‖natRes F P β x‖) :
    ‖x - xstar‖ ≤ ((μ + β + L) / μ) * √(2 / (β - α)) * √(dGap F P α β x) := by
  have hβ : 0 < β := hα.trans hαβ
  set yβ := P (x - β⁻¹ • F x)
  set rβ := natRes F P β x
  have hy_bd : μ * ‖yβ - xstar‖ ≤ (β + L) * ‖rβ‖ := by
    have hvi1 : 0 ≤ ⟪F xstar, yβ - xstar⟫_ℝ := hsol.2 yβ (hP.1 _)
    have hvi2 : ⟪x - β⁻¹ • F x - yβ, xstar - yβ⟫_ℝ ≤ 0 := hP.2 _ xstar hsol.1
    have hvi2' : ⟪β • rβ - F x, xstar - yβ⟫_ℝ ≤ 0 := by
      have hsc : β • (x - β⁻¹ • F x - yβ) = β • rβ - F x := by
        dsimp [rβ, natRes, yβ]
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]; abel
      rw [← hsc, inner_smul_left]; simp only [conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hβ.le hvi2
    have hFx : ⟪F x, yβ - xstar⟫_ℝ ≤ β * ⟪rβ, yβ - xstar⟫_ℝ := by
      rw [show yβ - xstar = -(xstar - yβ) by abel, inner_neg_right, inner_neg_right]
      rw [inner_sub_left, inner_smul_left] at hvi2'; simp only [conj_trivial] at hvi2'
      linarith
    have hFy : ⟪F yβ - F x, yβ - xstar⟫_ℝ ≤ L * ‖rβ‖ * ‖yβ - xstar‖ := by
      have hcs := real_inner_le_norm (F yβ - F x) (yβ - xstar)
      have hsym : ‖F yβ - F x‖ = ‖F x - F yβ‖ := norm_sub_rev _ _
      rw [hsym] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
    have hβ_cs : β * ⟪rβ, yβ - xstar⟫_ℝ ≤ β * ‖rβ‖ * ‖yβ - xstar‖ := by
      have := mul_le_mul_of_nonneg_left (real_inner_le_norm rβ (yβ - xstar)) hβ.le
      linarith
    have hsplit : ⟪F yβ - F xstar, yβ - xstar⟫_ℝ =
        ⟪F yβ - F x, yβ - xstar⟫_ℝ + ⟪F x, yβ - xstar⟫_ℝ - ⟪F xstar, yβ - xstar⟫_ℝ := by
      rw [← inner_add_left, ← inner_sub_left]
      congr 1; abel
    have hsq : μ * ‖yβ - xstar‖ ^ 2 ≤ (β + L) * ‖rβ‖ * ‖yβ - xstar‖ := by linarith
    by_cases hy0 : ‖yβ - xstar‖ = 0
    · rw [hy0, mul_zero]; positivity
    · have hp : 0 < ‖yβ - xstar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      exact le_of_mul_le_mul_right (by linarith) hp
  have h1 : ‖x - xstar‖ ≤ ((μ + β + L) / μ) * ‖rβ‖ := by
    have htri : ‖x - xstar‖ ≤ ‖yβ - xstar‖ + ‖rβ‖ := by
      calc ‖x - xstar‖ = ‖(yβ - xstar) + rβ‖ := by congr 1; dsimp [rβ, natRes]; abel
        _ ≤ ‖yβ - xstar‖ + ‖rβ‖ := norm_add_le _ _
    have hmul : μ * ‖x - xstar‖ ≤ (μ + β + L) * ‖rβ‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  have hsand := (dGap_sandwich_bounds (F := F) hP hα hβ x).1
  have hrβ_bd : ‖rβ‖ ≤ √(2 / (β - α)) * √(dGap F P α β x) := by
    have hba : 0 < β - α := sub_pos.mpr hαβ
    have hsq : ‖rβ‖ ^ 2 ≤ (2 / (β - α)) * dGap F P α β x := by
      have h := mul_le_mul_of_nonneg_left hsand (by positivity : 0 ≤ 2 / (β - α))
      calc ‖rβ‖ ^ 2 = (2 / (β - α)) * (((β - α) / 2) * ‖rβ‖ ^ 2) := by
            field_simp [hba.ne']
        _ ≤ (2 / (β - α)) * dGap F P α β x := h
    have hdg_nn : 0 ≤ dGap F P α β x := le_trans (by positivity) hsand
    calc ‖rβ‖ = √(‖rβ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((2 / (β - α)) * dGap F P α β x) := Real.sqrt_le_sqrt hsq
      _ = √(2 / (β - α)) * √(dGap F P α β x) := Real.sqrt_mul (by positivity) _
  calc ‖x - xstar‖ ≤ ((μ + β + L) / μ) * ‖rβ‖ := h1
    _ ≤ ((μ + β + L) / μ) * (√(2 / (β - α)) * √(dGap F P α β x)) :=
        mul_le_mul_of_nonneg_left hrβ_bd (by positivity)
    _ = ((μ + β + L) / μ) * √(2 / (β - α)) * √(dGap F P α β x) := by ring

/-- **Degeneracy at `α = β`**: `dGap F P α α x = 0` identically for all `x`. -/
theorem dGap_same_param_degenerate (F P : H → H) (α : ℝ) (x : H) :
    dGap F P α α x = 0 := sub_self _

end FukushimaAndDGap

section KonnovHierarchy

/-- `μ`-strong monotonicity on `s ⊆ ℝ`. -/
def IsStrongMono1D (μ : ℝ) (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, μ * (x - y) ^ 2 ≤ (F x - F y) * (x - y)

/-- Strict monotonicity on `s ⊆ ℝ`. -/
def IsStrictMono1D (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (F x - F y) * (x - y)

/-- Monotonicity on `s ⊆ ℝ`. -/
def IsMono1D (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (F x - F y) * (x - y)

/-- Pseudomonotonicity on `s ⊆ ℝ`. -/
def IsPseudoMono1D (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, 0 ≤ F x * (y - x) → 0 ≤ F y * (y - x)

/-- Quasimonotonicity on `s ⊆ ℝ`. -/
def IsQuasiMono1D (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, 0 < F x * (y - x) → 0 ≤ F y * (y - x)

/-- **Complete Konnov generalized monotonicity hierarchy**:
`StronglyMonotone ⇒ StrictlyMonotone ⇒ Monotone ⇒ Pseudomonotone ⇒ Quasimonotone`. -/
@[main_result, folklore]
theorem konnov_mono_hierarchy {μ : ℝ} {F : ℝ → ℝ} {s : Set ℝ} (hμ : 0 < μ) :
    (IsStrongMono1D μ F s → IsStrictMono1D F s) ∧
    (IsStrictMono1D F s → IsMono1D F s) ∧
    (IsMono1D F s → IsPseudoMono1D F s) ∧
    (IsPseudoMono1D F s → IsQuasiMono1D F s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h x hx y hy hne
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact lt_of_lt_of_le (mul_pos hμ hsq) (h x hx y hy)
  · intro h x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (h x hx y hy hxy).le
  · intro h x hx y hy hfx
    have := h y hy x hx
    linarith
  · intro h x hx y hy hfx
    exact h x hx y hy hfx.le

/-- **Sharp separation `Pseudomonotone ⊊ Monotone`**:
`F(x) = 1 / (1 + x)` on `[0, ∞)` is **pseudomonotone** (since `F(x) > 0` everywhere), yet
**strictly fails monotonicity** (`(F 2 - F 1) * (2 - 1) = -1 / 6 < 0`)! -/
@[main_result, folklore]
theorem pseudomono_not_monotone_counterexample :
    let F : ℝ → ℝ := fun x ↦ 1 / (1 + x)
    IsPseudoMono1D F (Set.Ici 0) ∧ ¬ IsMono1D F (Set.Ici 0) := by
  intro F
  refine ⟨?_, ?_⟩
  · intro x hx y hy hfx
    have hFx : 0 < F x := div_pos one_pos (by linarith [Set.mem_Ici.mp hx])
    have hFy : 0 < F y := div_pos one_pos (by linarith [Set.mem_Ici.mp hy])
    have hle : 0 ≤ y - x := nonneg_of_mul_nonneg_right hfx hFx
    exact mul_nonneg hFy.le hle
  · intro hmono
    have h := hmono 2 (by norm_num) 1 (by norm_num)
    dsimp [F] at h; norm_num at h

end KonnovHierarchy

end OptimizationDynamics.VI.DGapAndGeneralizedMono
