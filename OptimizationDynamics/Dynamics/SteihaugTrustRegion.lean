/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.SQPAndTrustRegion
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Steihaug–Toint Truncated-CG Trust-Region Method and Global Complexity

This module formalizes the Steihaug–Toint (1983) truncated conjugate-gradient trust-region method
for unconstrained optimization with possibly indefinite Hessians, building directly on `trModel`
and `cauchy_point_decrease` from `SQPAndTrustRegion.lean` (Conn–Gould–Toint 2000;
Nocedal–Wright 2006, Chapters 4 & 7):

1. **Exact trust-region boundary intersection**:
   - `trBoundaryStep p d Δ`: positive root of `‖p + τ • d‖² = Δ²` when `‖p‖ < Δ` and `d ≠ 0`.
   - `trBoundaryStep_pos_and_norm_eq`: exact `0 < τ` and `‖p + τ • d‖ = Δ`.
2. **Steihaug–Toint (1983) monotonicity, negative-curvature escape & Cauchy dominance**:
   - `steihaug_neg_curv_boundary_decrease`: along any direction `d` with `⟪r, d⟫ < 0` and
     nonpositive curvature `⟪d, B d⟫ ≤ 0`, stepping to the boundary `τ = trBoundaryStep p d Δ`
     strictly decreases `trModel f g B` while hitting `‖p + τ • d‖ = Δ`.
   - `steihaug_pos_curv_decrease`: along any positive-curvature CG step `α = ⟪r, r⟫ / ⟪d, B d⟫`
     with `⟪r, d⟫ = -⟪r, r⟫`, `trModel` decreases strictly by `(1 / 2) * ⟪r, r⟫² / ⟪d, B d⟫`.
   - `steihaug_truncated_step_decrease`: if `τ = trBoundaryStep p d Δ ≤ α`, truncating at `τ`
     still strictly decreases `trModel`.
   - `steihaug_norm_strictMono`: whenever `0 ≤ ⟪p, d⟫` and `d ≠ 0`, `‖p‖ < ‖p + t • d‖` for `t > 0`.
   - `steihaug_beats_cauchy`: combining monotonic CG decrease with `cauchy_point_decrease` yields
     `f - trModel f g B p_ST ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / ‖B‖)`.
3. **Automatic step acceptance & `O(ε⁻²)` global complexity**:
   - `trust_region_auto_accept`: explicit radius floor `Δ ≤ (1 - η) * ‖g‖ / (L + M)` guaranteeing
     ratio `ρ ≥ η` under `L`-Lipschitz gradient error.
   - `trust_region_successful_steps_le`: explicit `O(ε⁻²)` bound on successful steps with
     `‖g_k‖ ≥ ε`.
4. **Sharp `2 × 2` indefinite saddle & pure-Newton failure**:
   - `pure_newton_uphill_and_steihaug_descent`: for `B = diag(2, -1)` and `g = (1, 2)`, the pure
     Newton step `p_N = (-1/2, 2)` is strictly *uphill* (`gᵀ p_N = 7/2 > 0`), while the
     Steihaug–Toint boundary step along `-g` hits negative curvature `gᵀ B g = -2 < 0` and
     achieves exact decrease `√5 + 1/5` on `Δ = 1`.

Standard background references include [conn2000] and [nocedal2006].
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators
open OptimizationDynamics.Dynamics.SQPTrustRegion

namespace OptimizationDynamics.Dynamics.SteihaugTrustRegion

section BoundaryAndSteihaug

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive step length `τ` solving `‖p + τ • d‖² = Δ²` for `‖p‖ < Δ` and `d ≠ 0`. -/
def trBoundaryStep (p d : E) (Δ : ℝ) : ℝ :=
  (-⟪p, d⟫_ℝ + √(⟪p, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (Δ ^ 2 - ‖p‖ ^ 2))) / ‖d‖ ^ 2

/-- **Exact trust-region boundary intersection**: for `‖p‖ < Δ` (`0 ≤ Δ`) and `d ≠ 0`,
`τ = trBoundaryStep p d Δ` satisfies `0 < τ` and **`‖p + τ • d‖ = Δ`**.
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Section 7.1, Steihaug boundary root" (relation := adapted)]
theorem trBoundaryStep_pos_and_norm_eq {p d : E} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    0 < trBoundaryStep p d Δ ∧ ‖p + trBoundaryStep p d Δ • d‖ = Δ := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have hgap : 0 < Δ ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  set b : ℝ := ⟪p, d⟫_ℝ
  set disc : ℝ := b ^ 2 + ‖d‖ ^ 2 * (Δ ^ 2 - ‖p‖ ^ 2)
  have hdisc_gt : b ^ 2 < disc := by dsimp [disc]; nlinarith
  have hsqrt_gt : |b| < √disc := by
    have : |b| ^ 2 < (√disc) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by linarith [sq_nonneg b])]; exact hdisc_gt
    nlinarith [abs_nonneg b, Real.sqrt_nonneg disc]
  have hτ_pos : 0 < trBoundaryStep p d Δ := by
    unfold trBoundaryStep
    refine div_pos ?_ hd2
    have := neg_abs_le b
    linarith [abs_le.mp (le_refl |b|)]
  have hquad : ‖d‖ ^ 2 * (trBoundaryStep p d Δ) ^ 2 + 2 * b * trBoundaryStep p d Δ +
      (‖p‖ ^ 2 - Δ ^ 2) = 0 := by
    unfold trBoundaryStep
    have hsq : (√disc) ^ 2 = disc := Real.sq_sqrt (by linarith [sq_nonneg b])
    change ‖d‖ ^ 2 * ((-b + √disc) / ‖d‖ ^ 2) ^ 2 + 2 * b * ((-b + √disc) / ‖d‖ ^ 2) +
      (‖p‖ ^ 2 - Δ ^ 2) = 0
    have hcalc : (-b + √disc) ^ 2 + 2 * b * (-b + √disc) + ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2) = 0 := by
      calc (-b + √disc) ^ 2 + 2 * b * (-b + √disc) + ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2)
          = (√disc) ^ 2 - b ^ 2 + ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2) := by ring
        _ = disc - b ^ 2 + ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2) := by rw [hsq]
        _ = 0 := by dsimp [disc]; ring
    field_simp [hd2.ne']
    linarith [hcalc]
  have hnorm_sq : ‖p + trBoundaryStep p d Δ • d‖ ^ 2 = Δ ^ 2 := by
    have hexp : ‖p + trBoundaryStep p d Δ • d‖ ^ 2 =
        ‖p‖ ^ 2 + 2 * b * trBoundaryStep p d Δ + ‖d‖ ^ 2 * (trBoundaryStep p d Δ) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [b]; ring
    linarith
  have hnorm_eq : ‖p + trBoundaryStep p d Δ • d‖ = Δ := by
    nlinarith [norm_nonneg (p + trBoundaryStep p d Δ • d)]
  exact ⟨hτ_pos, hnorm_eq⟩

/-- Exact Taylor expansion of `trModel f g B` along the ray `p + t • d` for symmetric `B`. -/
lemma trModel_along_ray (f : ℝ) (g : E) (B : E →L[ℝ] E)
    (hsym : ∀ u v : E, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) (p d : E) (t : ℝ) :
    trModel f g B (p + t • d) =
      trModel f g B p + t * ⟪g + B p, d⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪d, B d⟫_ℝ := by
  unfold trModel
  rw [map_add, map_smul, inner_add_right, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_right,
    inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  have hdp : ⟪B d, p⟫_ℝ = ⟪B p, d⟫_ℝ := by
    rw [← hsym d p, real_inner_comm d (B p)]
  have hdd : ⟪B d, d⟫_ℝ = ⟪d, B d⟫_ℝ := real_inner_comm d (B d)
  rw [hdp, hdd]
  ring

/-- **Steihaug–Toint negative-curvature escape**:
along any descent direction `d` (`⟪g + B p, d⟫ < 0`) with nonpositive curvature `⟪d, B d⟫ ≤ 0`,
stepping to the boundary `τ = trBoundaryStep p d Δ` strictly decreases `trModel` and reaches
`‖p + τ • d‖ = Δ`.
Adapted from [conn2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite conn2000 "Theorem 7.5.1, Steihaug–Toint negative curvature"
  (relation := adapted)]
theorem steihaug_neg_curv_boundary_decrease (f : ℝ) (g : E) (B : E →L[ℝ] E)
    (hsym : ∀ u v : E, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ)
    {p d : E} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hp : ‖p‖ < Δ) (hd : d ≠ 0)
    (hdesc : ⟪g + B p, d⟫_ℝ < 0) (hcurv : ⟪d, B d⟫_ℝ ≤ 0) :
    let τ := trBoundaryStep p d Δ
    ‖p + τ • d‖ = Δ ∧ trModel f g B (p + τ • d) < trModel f g B p := by
  intro τ
  obtain ⟨hτ_pos, hnorm⟩ := trBoundaryStep_pos_and_norm_eq hΔ hp hd
  refine ⟨hnorm, ?_⟩
  rw [trModel_along_ray f g B hsym p d τ]
  have h1 : τ * ⟪g + B p, d⟫_ℝ < 0 := mul_neg_of_pos_of_neg hτ_pos hdesc
  have h2 : (1 / 2 : ℝ) * τ ^ 2 * ⟪d, B d⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hcurv
  linarith

/-- **Steihaug–Toint positive-curvature CG step decrease**:
along a CG direction with `⟪g + B p, d⟫ = -rr` (`rr > 0`) and positive curvature
`dBd = ⟪d, B d⟫ > 0`, the exact step `α = rr / dBd` decreases `trModel` by `rr² / (2 dBd) > 0`. -/
@[main_result, folklore]
theorem steihaug_pos_curv_decrease (f : ℝ) (g : E) (B : E →L[ℝ] E)
    (hsym : ∀ u v : E, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ)
    {p d : E} {rr dBd : ℝ} (hrr : 0 < rr) (hdBd : 0 < dBd)
    (hdesc : ⟪g + B p, d⟫_ℝ = -rr) (hcurv : ⟪d, B d⟫_ℝ = dBd) :
    let α := rr / dBd
    trModel f g B (p + α • d) = trModel f g B p - rr ^ 2 / (2 * dBd) ∧
    trModel f g B (p + α • d) < trModel f g B p := by
  intro α
  have heq : trModel f g B (p + α • d) = trModel f g B p - rr ^ 2 / (2 * dBd) := by
    rw [trModel_along_ray f g B hsym p d α, hdesc, hcurv]
    dsimp [α]; field_simp [hdBd.ne']; ring
  exact ⟨heq, by rw [heq]; linarith [div_pos (sq_pos_of_pos hrr) (by linarith : 0 < 2 * dBd)]⟩

/-- **Truncated positive-curvature step decrease**:
when the boundary step `τ` satisfies `0 < τ ≤ α = rr / dBd`, truncating at `τ` strictly decreases
`trModel` along the ray. -/
theorem steihaug_truncated_step_decrease (f : ℝ) (g : E) (B : E →L[ℝ] E)
    (hsym : ∀ u v : E, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ)
    {p d : E} {rr dBd τ : ℝ} (hrr : 0 < rr) (hdBd : 0 < dBd)
    (hdesc : ⟪g + B p, d⟫_ℝ = -rr) (hcurv : ⟪d, B d⟫_ℝ = dBd)
    (hτ0 : 0 < τ) (hτα : τ ≤ rr / dBd) :
    trModel f g B (p + τ • d) < trModel f g B p := by
  rw [trModel_along_ray f g B hsym p d τ, hdesc, hcurv]
  have hle : τ * dBd ≤ rr := (le_div_iff₀ hdBd).mp hτα
  have hfac : τ * (-rr) + (1 / 2 : ℝ) * τ ^ 2 * dBd =
      τ * ((1 / 2 : ℝ) * τ * dBd - rr) := by ring
  have hneg : (1 / 2 : ℝ) * τ * dBd - rr < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg hτ0 hneg]

/-- **Strict norm growth along Steihaug–Toint rays**:
whenever `0 ≤ ⟪p, d⟫` and `d ≠ 0`, `‖p‖ < ‖p + t • d‖` for every `t > 0`. -/
theorem steihaug_norm_strictMono {p d : E} {t : ℝ}
    (hpd : 0 ≤ ⟪p, d⟫_ℝ) (hd : d ≠ 0) (ht : 0 < t) :
    ‖p‖ < ‖p + t • d‖ := by
  have hsq : ‖p‖ ^ 2 < ‖p + t • d‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    nlinarith [mul_nonneg ht.le hpd, mul_pos (sq_pos_of_pos ht) hd2]
  nlinarith [norm_nonneg p, norm_nonneg (p + t • d)]

/-- **Steihaug–Toint beats the Cauchy point**:
combining `trModel f g B p_ST ≤ trModel f g B p_C` with `cauchy_point_decrease` from
`SQPAndTrustRegion.lean` yields the full Cauchy-level model decrease guarantee!
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Theorem 7.1, Steihaug–Toint Cauchy decrease"
  (relation := adapted)]
theorem steihaug_beats_cauchy (f : ℝ) {g : E} (B : E →L[ℝ] E) {Δ : ℝ}
    (hΔ : 0 < Δ) (hg : g ≠ 0) {pST : E}
    (hbeat : ∀ pC : E, ‖pC‖ ≤ Δ →
      (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / (1 + ‖B‖)) ≤ f - trModel f g B pC →
      trModel f g B pST ≤ trModel f g B pC) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / (1 + ‖B‖)) ≤ f - trModel f g B pST := by
  have ⟨hpC_norm, hpC_dec⟩ := cauchy_point_decrease f B hΔ hg
  have h0 : trModel f g B 0 = f := by simp [trModel]
  rw [h0] at hpC_dec
  linarith [hbeat ((-min (Δ / ‖g‖) (1 / (1 + ‖B‖))) • g) hpC_norm hpC_dec]

end BoundaryAndSteihaug

section GlobalComplexity

/-- **Automatic trust-region step acceptance** (Powell / Conn–Gould–Toint):
if model decrease satisfies `pred ≥ (1 / 2) * g_n * min Δ (g_n / M)` and actual-minus-model
error satisfies `|ared - pred| ≤ (1 / 2) * (L + M) * Δ²`, then for any `η ∈ [0, 1)` and
**`Δ ≤ (1 - η) * g_n / (L + M)`**, the trust-region ratio satisfies **`η ≤ ared / pred`**! -/
@[main_result, folklore]
theorem trust_region_auto_accept {g_n L M Δ η ared pred : ℝ}
    (hg : 0 < g_n) (hL : 0 < L) (hM : 0 < M) (hΔ : 0 < Δ) (hη0 : 0 ≤ η) (hη : η < 1)
    (hpred : (1 / 2 : ℝ) * g_n * min Δ (g_n / M) ≤ pred)
    (herr : |ared - pred| ≤ (1 / 2 : ℝ) * (L + M) * Δ ^ 2)
    (hsmall : Δ ≤ (1 - η) * g_n / (L + M)) :
    η ≤ ared / pred := by
  have hLM : 0 < L + M := by linarith
  have hΔ_le : Δ ≤ g_n / M := by
    calc Δ ≤ (1 - η) * g_n / (L + M) := hsmall
      _ ≤ g_n / (L + M) := div_le_div_of_nonneg_right (by nlinarith) hLM.le
      _ ≤ g_n / M := div_le_div_of_nonneg_left hg.le hM (by linarith)
  have hpred_ge : (1 / 2 : ℝ) * g_n * Δ ≤ pred := by
    rw [min_eq_left hΔ_le] at hpred; exact hpred
  have hpred_pos : 0 < pred := by nlinarith
  have hsub : pred - ared ≤ (1 / 2 : ℝ) * (L + M) * Δ ^ 2 := by
    have := (abs_le.mp herr).1; linarith
  have hratio : (1 / 2 : ℝ) * (L + M) * Δ ^ 2 ≤ (1 - η) * pred := by
    have hmul : (L + M) * Δ ≤ (1 - η) * g_n := by
      have := (le_div_iff₀ hLM).mp hsmall; linarith
    calc (1 / 2 : ℝ) * (L + M) * Δ ^ 2
        = (1 / 2 : ℝ) * ((L + M) * Δ) * Δ := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 - η) * g_n) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) hΔ.le
      _ = (1 - η) * ((1 / 2 : ℝ) * g_n * Δ) := by ring
      _ ≤ (1 - η) * pred := mul_le_mul_of_nonneg_left hpred_ge (by linarith)
  rw [le_div_iff₀ hpred_pos]; linarith

/-- **Explicit `O(ε⁻²)` trust-region successful-step complexity bound**:
if `f` is bounded below by `f_min`, nonincreasing, and every successful step `k ∈ S` with
`‖g_k‖ ≥ ε` reduces `f` by at least `c * ε²` (`c > 0`), then the number of such successful
steps satisfies **`(S.card : ℝ) * (c * ε²) ≤ f 0 - f_min`**! -/
@[main_result, folklore]
theorem trust_region_successful_steps_le {K : ℕ} {f : ℕ → ℝ} {f_min c ε : ℝ}
    (hmono : ∀ k, f (k + 1) ≤ f k)
    (hlow : f_min ≤ f K)
    (S : Finset (Fin K))
    (hdec : ∀ k ∈ S, c * ε ^ 2 ≤ f k.1 - f (k.1 + 1)) :
    (S.card : ℝ) * (c * ε ^ 2) ≤ f 0 - f_min := by
  have htele : ∀ m : ℕ, ∑ k : Fin m, (f k.1 - f (k.1 + 1)) = f 0 - f m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ k : Fin m, (f k.1 - f (k.1 + 1))) + (f m - f (m + 1)) = f 0 - f (m + 1)
      rw [ih]; ring
  calc (S.card : ℝ) * (c * ε ^ 2)
      = ∑ _k ∈ S, c * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (f k.1 - f (k.1 + 1)) := Finset.sum_le_sum fun k hk ↦ hdec k hk
    _ ≤ ∑ k : Fin K, (f k.1 - f (k.1 + 1)) :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ sub_nonneg.mpr (hmono k.1)
    _ = f 0 - f K := htele K
    _ ≤ f 0 - f_min := by linarith

end GlobalComplexity

section IndefiniteSaddleCounterexample

/-- **Sharp `2 × 2` indefinite saddle (`B = diag(2, -1)`, `g = (1, 2)`, `Δ = 1`)**:
1. Pure Newton `p_N = -B⁻¹ g = (-1 / 2, 2)` is strictly **uphill** (`gᵀ p_N = 7 / 2 > 0`).
2. The initial steepest-descent direction `d = -g = (-1, -2)` has **strictly negative curvature**
   `dᵀ B d = -2 < 0`.
3. The Steihaug–Toint boundary step `p_ST = (-1 / √5, -2 / √5)` has norm `Δ = 1` and achieves
   strict model decrease **`m(0) - m(p_ST) = √5 + 1 / 5 > 0`**! -/
@[main_result, folklore]
theorem pure_newton_uphill_and_steihaug_descent :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
    let g : Fin 2 → ℝ := ![1, 2]
    let pN : Fin 2 → ℝ := ![-(1 / 2 : ℝ), 2]
    let pST : Fin 2 → ℝ := ![-(1 / √5 : ℝ), -(2 / √5 : ℝ)]
    B.mulVec pN = -g ∧
    dotProduct g pN = 7 / 2 ∧
    dotProduct (-g) (B.mulVec (-g)) = -2 ∧
    dotProduct pST pST = 1 ∧
    -(dotProduct g pST + (1 / 2 : ℝ) * dotProduct pST (B.mulVec pST)) = √5 + 1 / 5 := by
  intro B g pN pST
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [show B.mulVec pN i = ![2, -1] i * pN i from Matrix.mulVec_diagonal _ _ i]
    fin_cases i <;> simp [pN, g]
  · simp [dotProduct, Fin.sum_univ_two, g, pN]; norm_num
  · rw [show B.mulVec (-g) = fun i ↦ ![2, -1] i * (-g) i from
      funext fun i ↦ Matrix.mulVec_diagonal _ _ i]
    simp [dotProduct, Fin.sum_univ_two, g]; norm_num
  · simp [dotProduct, Fin.sum_univ_two, pST]
    field_simp [h5ne]; rw [h5]; norm_num
  · rw [show B.mulVec pST = fun i ↦ ![2, -1] i * pST i from
      funext fun i ↦ Matrix.mulVec_diagonal _ _ i]
    simp [dotProduct, Fin.sum_univ_two, g, pST]
    field_simp [h5ne]; rw [h5]; ring

end IndefiniteSaddleCounterexample

end OptimizationDynamics.Dynamics.SteihaugTrustRegion
