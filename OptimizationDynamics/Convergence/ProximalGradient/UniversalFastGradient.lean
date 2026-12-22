/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.ProximalGradient.AdaptiveAndAccelerated
public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Tactic.Positivity.Finset

/-!
# Nesterov's Universal Fast Gradient Method (UFGM)

This module formalizes Nesterov's Universal Fast Gradient Method ([nesterov2015], Section 3) on
arbitrary real Hilbert spaces:

* `IsUFGMSeq`: Tseng's single-prox form of Nesterov's UFGM sequence `(x, y, v, L, a, A)` with
  target accuracy `ε > 0`, exact quadratic weight recurrence `L k * a k ^ 2 = A k + a k`,
  `τ k = a k / A (k + 1)`, and the adaptive inexact quadratic upper-model acceptance test
  `f (x (k + 1)) ≤ f (y k) + ⟪F (y k), x (k + 1) - y k⟫_ℝ +`
  `(L k / 2) * ‖x (k + 1) - y k‖ ^ 2 + (ε / 2) * τ k`.
* `ufgm_objective_gap_le_weight`: exact estimate-sequence bound
  `G (x N) - G u ≤ ‖x 0 - u‖ ^ 2 / (2 * A N) + ε / 2`.
* `ufgm_exists_accepted_curvature`: guaranteed finite termination of geometric doubling backtracking
  for any `(M, ν)`-Hölder-smooth convex objective (`ν ∈ [0, 1]`, `M ≥ 0`, `ε > 0`).
* `ufgm_universal_weight_lower_bound`: universal lower bound on `A N` across all `ν ∈ [0, 1]`
  without knowing `ν` or `M`.
* `ufgm_universal_complexity`: simultaneous optimal iteration complexity
  `O((M / ε) ^ (2 / (1 + 3 * ν)) * R ^ (2 * (1 + ν) / (1 + 3 * ν)))` and optimal accelerated
  objective rate `O(M * R ^ (1 + ν) / N ^ ((1 + 3 * ν) / 2))` across all `ν ∈ [0, 1]`.
-/

@[expose] public section

open Filter Finset Set Topology Real
open scoped InnerProductSpace

namespace OptimizationDynamics

section UFGM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The positive root `a` solving the Nesterov quadratic equation `L * a ^ 2 = A + a`. -/
noncomputable def ufgmStepWeight (L A : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * L * A)) / (2 * L)

@[folklore, nolint taxonomy]
theorem ufgmStepWeight_pos {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) :
    0 < ufgmStepWeight L A := by
  dsimp [ufgmStepWeight]; positivity

@[folklore, nolint taxonomy]
theorem ufgmStepWeight_sq_eq {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) :
    L * ufgmStepWeight L A ^ 2 = A + ufgmStepWeight L A := by
  dsimp [ufgmStepWeight]
  have hnn : 0 ≤ 1 + 4 * L * A := by positivity
  have hsq : Real.sqrt (1 + 4 * L * A) ^ 2 = 1 + 4 * L * A := Real.sq_sqrt hnn
  field_simp [hL.ne']
  have hsq' : Real.sqrt (1 + L * A * 4) ^ 2 = 1 + L * A * 4 := by
    rwa [show 1 + L * A * 4 = 1 + 4 * L * A by ring]
  have hsq'' : Real.sqrt (1 + L * 4 * A) ^ 2 = 1 + L * 4 * A := by
    rwa [show 1 + L * 4 * A = 1 + 4 * L * A by ring]
  nlinarith [hsq', hsq'']

/-- A **Nesterov Universal Fast Gradient Method (UFGM)** sequence in Tseng's single-prox form
([nesterov2015], Section 3) for composite objective `f + g` on a convex set `s` with target
accuracy `ε > 0`. The algorithm requires no knowledge of the Hölder exponent `ν` or constant `M`. -/
def IsUFGMSeq (f g : H → ℝ) (F : H → H) (s : Set H) (ε : ℝ)
    (x y v : ℕ → H) (L a A : ℕ → ℝ) : Prop :=
  0 < ε ∧
  v 0 = x 0 ∧
  A 0 = 0 ∧
  (∀ k, 0 < L k) ∧
  (∀ k, a k = ufgmStepWeight (L k) (A k)) ∧
  (∀ k, A (k + 1) = A k + a k) ∧
  (∀ k, y k = (a k / A (k + 1)) • v k + (A k / A (k + 1)) • x k) ∧
  (∀ k, ∃ J : H → H, (subdifferentialOn g s).IsResolvent (a k) J ∧
    v (k + 1) = Splitting.forwardBackwardStep (a k) (fun _ ↦ F (y k)) J (v k)) ∧
  (∀ k, x (k + 1) = (a k / A (k + 1)) • v (k + 1) + (A k / A (k + 1)) • x k) ∧
  (∀ k, f (x (k + 1)) ≤ f (y k) + ⟪F (y k), x (k + 1) - y k⟫_ℝ +
    (L k / 2) * ‖x (k + 1) - y k‖ ^ 2 + (ε / 2) * (a k / A (k + 1)))

/-- **Estimate-sequence objective gap bound for UFGM ([nesterov2015]).**
Regardless of the underlying Hölder smoothness parameters, any UFGM sequence satisfies
`A N * (G (x N) - G u) + ‖u - v N‖ ^ 2 / 2 ≤ ‖x 0 - u‖ ^ 2 / 2 + (ε / 2) * A N`, and hence
`G (x N) - G u ≤ ‖x 0 - u‖ ^ 2 / (2 * A N) + ε / 2` for every `N ≥ 1`. -/
@[cite nesterov2015 "Section 3, UFGM estimate-sequence bound" (relation := exact), nolint taxonomy]
theorem ufgm_objective_gap_le_weight {f g : H → ℝ} {F : H → H} {s : Set H} {ε : ℝ}
    {x y v : ℕ → H} {L a A : ℕ → ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hF : ∀ w ∈ s, HasFDerivAt f (innerSL ℝ (F w)) w)
    (hu_seq : IsUFGMSeq f g F s ε x y v L a A)
    (hx₀ : x 0 ∈ s) {u : H} (hu : u ∈ s) :
    (∀ k, x k ∈ s ∧ v k ∈ s ∧ y k ∈ s ∧ 0 ≤ A k) ∧
    (∀ k, 0 < a k ∧ 0 < A (k + 1)) ∧
    (∀ N, A N * ((f (x N) + g (x N)) - (f u + g u)) + ‖u - v N‖ ^ 2 / 2 ≤
      ‖x 0 - u‖ ^ 2 / 2 + (ε / 2) * A N) ∧
    (∀ N, 1 ≤ N → (f (x N) + g (x N)) - (f u + g u) ≤ ‖x 0 - u‖ ^ 2 / (2 * A N) + ε / 2) := by
  obtain ⟨hε, hv0, hA0, hL_pos, ha_eq, hA_upd, hy_upd, hv_upd, hx_upd, hacc⟩ := hu_seq
  have hA_nn : ∀ k, 0 ≤ A k := by
    intro k
    induction k with
    | zero => rw [hA0]
    | succ k ih =>
      rw [hA_upd k, ha_eq k]
      exact add_nonneg ih (ufgmStepWeight_pos (hL_pos k) ih).le
  have ha_pos (k : ℕ) : 0 < a k := by
    rw [ha_eq k]; exact ufgmStepWeight_pos (hL_pos k) (hA_nn k)
  have hA_pos (k : ℕ) : 0 < A (k + 1) := by
    rw [hA_upd k]; linarith [hA_nn k, ha_pos k]
  have hquad (k : ℕ) : L k * a k ^ 2 = A (k + 1) := by
    rw [ha_eq k, hA_upd k, ha_eq k]
    exact ufgmStepWeight_sq_eq (hL_pos k) (hA_nn k)
  have hmem : ∀ k, x k ∈ s ∧ v k ∈ s := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, hv0.symm ▸ hx₀⟩
    | succ k ih =>
      obtain ⟨J, hJ, hstep⟩ := hv_upd k
      have hvk1 : v (k + 1) ∈ s := by
        rw [hstep]
        exact ((SetValuedOperator.mem_resolvent_iff (ha_pos k).ne').mp (hJ _)).1
      have hτ0 : 0 ≤ a k / A (k + 1) := div_nonneg (ha_pos k).le (hA_pos k).le
      have h1τ0 : 0 ≤ A k / A (k + 1) := div_nonneg (hA_nn k) (hA_pos k).le
      have hsum1 : a k / A (k + 1) + A k / A (k + 1) = 1 := by
        rw [← add_div, add_comm, ← hA_upd k, div_self (hA_pos k).ne']
      have hxk1 : x (k + 1) ∈ s := by
        rw [hx_upd k]
        exact hg.1 hvk1 ih.1 hτ0 h1τ0 hsum1
      exact ⟨hxk1, hvk1⟩
  have hy_mem (k : ℕ) : y k ∈ s := by
    have hτ0 : 0 ≤ a k / A (k + 1) := div_nonneg (ha_pos k).le (hA_pos k).le
    have h1τ0 : 0 ≤ A k / A (k + 1) := div_nonneg (hA_nn k) (hA_pos k).le
    have hsum1 : a k / A (k + 1) + A k / A (k + 1) = 1 := by
      rw [← add_div, add_comm, ← hA_upd k, div_self (hA_pos k).ne']
    rw [hy_upd k]
    exact hg.1 (hmem k).2 (hmem k).1 hτ0 h1τ0 hsum1
  have hstep_est (k : ℕ) :
      A (k + 1) * ((f (x (k + 1)) + g (x (k + 1))) - (f u + g u)) + ‖u - v (k + 1)‖ ^ 2 / 2 ≤
        A k * ((f (x k) + g (x k)) - (f u + g u)) + ‖u - v k‖ ^ 2 / 2 + (ε / 2) * a k := by
    obtain ⟨J, hJ, hstep⟩ := hv_upd k
    have hres : (a k)⁻¹ • (v k - a k • F (y k) - v (k + 1)) ∈
        subdifferentialOn g s (v (k + 1)) := by
      rw [hstep]
      exact (SetValuedOperator.mem_resolvent_iff (ha_pos k).ne').mp (hJ _)
    have hsubg := mul_le_mul_of_nonneg_left (hres.2 u hu) (ha_pos k).le
    have hsubg_eq : a k * ⟪(a k)⁻¹ • (v k - a k • F (y k) - v (k + 1)), u - v (k + 1)⟫_ℝ =
        ⟪v k - v (k + 1), u - v (k + 1)⟫_ℝ - a k * ⟪F (y k), u - v (k + 1)⟫_ℝ := by
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (ha_pos k).ne', one_mul,
        show v k - a k • F (y k) - v (k + 1) = (v k - v (k + 1)) - a k • F (y k) by abel,
        inner_sub_left, real_inner_smul_left]
    rw [mul_add, hsubg_eq] at hsubg
    have h3pt : ⟪v k - v (k + 1), u - v (k + 1)⟫_ℝ =
        (‖u - v (k + 1)‖ ^ 2 + ‖v (k + 1) - v k‖ ^ 2 - ‖u - v k‖ ^ 2) / 2 := by
      have hsq := norm_sub_sq_real (u - v (k + 1)) (v k - v (k + 1))
      rw [show (u - v (k + 1)) - (v k - v (k + 1)) = u - v k by abel,
        norm_sub_rev (v k) (v (k + 1))] at hsq
      have hc : ⟪v k - v (k + 1), u - v (k + 1)⟫_ℝ = ⟪u - v (k + 1), v k - v (k + 1)⟫_ℝ :=
        real_inner_comm _ _
      linarith
    rw [h3pt] at hsubg
    have hdiff_xy : x (k + 1) - y k = (a k / A (k + 1)) • (v (k + 1) - v k) := by
      rw [hx_upd k, hy_upd k]; module
    have hacc_sc := mul_le_mul_of_nonneg_left (hacc k) (hA_pos k).le
    rw [mul_add, mul_add, mul_add] at hacc_sc
    have hquad_term : A (k + 1) * ((L k / 2) * ‖x (k + 1) - y k‖ ^ 2) =
        ‖v (k + 1) - v k‖ ^ 2 / 2 := by
      rw [hdiff_xy, norm_smul, Real.norm_of_nonneg (div_nonneg (ha_pos k).le (hA_pos k).le),
        mul_pow]
      have hq := hquad k
      have hA_ne : A (k + 1) ≠ 0 := (hA_pos k).ne'
      calc A (k + 1) * (L k / 2 * ((a k / A (k + 1)) ^ 2 * ‖v (k + 1) - v k‖ ^ 2))
          = (L k * a k ^ 2) / (2 * A (k + 1)) * ‖v (k + 1) - v k‖ ^ 2 := by
              field_simp [hA_ne]
        _ = A (k + 1) / (2 * A (k + 1)) * ‖v (k + 1) - v k‖ ^ 2 := by rw [hq]
        _ = ‖v (k + 1) - v k‖ ^ 2 / 2 := by field_simp [hA_ne]
    have hε_term : A (k + 1) * ((ε / 2) * (a k / A (k + 1))) = (ε / 2) * a k := by
      field_simp [(hA_pos k).ne']
    have hlin_term : A (k + 1) * (f (y k) + ⟪F (y k), x (k + 1) - y k⟫_ℝ) =
        A k * (f (y k) + ⟪F (y k), x k - y k⟫_ℝ) +
          a k * (f (y k) + ⟪F (y k), v (k + 1) - y k⟫_ℝ) := by
      have hvec : A (k + 1) • (x (k + 1) - y k) =
          A k • (x k - y k) + a k • (v (k + 1) - y k) := by
        rw [hx_upd k, smul_sub, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ (hA_pos k).ne', mul_div_cancel₀ _ (hA_pos k).ne', hA_upd k]
        module
      have hin : A (k + 1) * ⟪F (y k), x (k + 1) - y k⟫_ℝ =
          A k * ⟪F (y k), x k - y k⟫_ℝ + a k * ⟪F (y k), v (k + 1) - y k⟫_ℝ := by
        rw [← real_inner_smul_right, hvec, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
      have hAs := hA_upd k
      rw [mul_add, mul_add, mul_add, hin, hAs]
      ring
    have hconv_x : f (y k) + ⟪F (y k), x k - y k⟫_ℝ ≤ f (x k) := by
      have h := hf.fderiv_apply_sub_le (hy_mem k) (hmem k).1 (hF _ (hy_mem k))
      simp only [innerSL_apply_apply] at h
      linarith
    have hconv_u : f (y k) + ⟪F (y k), u - y k⟫_ℝ ≤ f u := by
      have h := hf.fderiv_apply_sub_le (hy_mem k) hu (hF _ (hy_mem k))
      simp only [innerSL_apply_apply] at h
      linarith
    have hfx_sc := mul_le_mul_of_nonneg_left hconv_x (hA_nn k)
    have hfu_sc := mul_le_mul_of_nonneg_left hconv_u (ha_pos k).le
    have hsplit_F : ⟪F (y k), v (k + 1) - y k⟫_ℝ + ⟪F (y k), u - v (k + 1)⟫_ℝ =
        ⟪F (y k), u - y k⟫_ℝ := by
      rw [← inner_add_right, show (v (k + 1) - y k) + (u - v (k + 1)) = u - y k by abel]
    have hgx_conv : A (k + 1) * g (x (k + 1)) ≤ a k * g (v (k + 1)) + A k * g (x k) := by
      have hτ0 : 0 ≤ a k / A (k + 1) := div_nonneg (ha_pos k).le (hA_pos k).le
      have h1τ0 : 0 ≤ A k / A (k + 1) := div_nonneg (hA_nn k) (hA_pos k).le
      have hsum1 : a k / A (k + 1) + A k / A (k + 1) = 1 := by
        rw [← add_div, add_comm, ← hA_upd k, div_self (hA_pos k).ne']
      have hg2 := hg.2 (hmem (k + 1)).2 (hmem k).1 hτ0 h1τ0 hsum1
      rw [← hx_upd k] at hg2
      simp only [smul_eq_mul] at hg2
      have hm := mul_le_mul_of_nonneg_left hg2 (hA_pos k).le
      calc A (k + 1) * g (x (k + 1))
          ≤ A (k + 1) * (a k / A (k + 1) * g (v (k + 1)) + A k / A (k + 1) * g (x k)) := hm
        _ = a k * g (v (k + 1)) + A k * g (x k) := by field_simp [(hA_pos k).ne']
    have hAs := hA_upd k
    have h1 : a k * ⟪F (y k), v (k + 1) - y k⟫_ℝ + a k * ⟪F (y k), u - v (k + 1)⟫_ℝ =
        a k * ⟪F (y k), u - y k⟫_ℝ := by
      rw [← mul_add, hsplit_F]
    have h2 : A (k + 1) * (f (y k) + ⟪F (y k), x (k + 1) - y k⟫_ℝ) =
        A k * (f (y k) + ⟪F (y k), x k - y k⟫_ℝ) +
          a k * (f (y k) + ⟪F (y k), v (k + 1) - y k⟫_ℝ) := hlin_term
    have h3 : A (k + 1) * f (x (k + 1)) ≤
        A k * f (x k) + a k * f u - a k * ⟪F (y k), u - v (k + 1)⟫_ℝ +
          ‖v (k + 1) - v k‖ ^ 2 / 2 + (ε / 2) * a k := by
      linarith [hacc_sc, hquad_term, hε_term, h2, hfx_sc, hfu_sc, h1]
    have h4 : A (k + 1) * (f (x (k + 1)) + g (x (k + 1))) ≤
        A k * (f (x k) + g (x k)) + a k * (f u + g u) +
          ‖u - v k‖ ^ 2 / 2 - ‖u - v (k + 1)‖ ^ 2 / 2 + (ε / 2) * a k := by
      have hsubg' : a k * g (v (k + 1)) - a k * g u ≤
          (‖u - v k‖ ^ 2 - ‖u - v (k + 1)‖ ^ 2 - ‖v (k + 1) - v k‖ ^ 2) / 2 +
            a k * ⟪F (y k), u - v (k + 1)⟫_ℝ := by linarith [hsubg]
      linarith [h3, hgx_conv, hsubg']
    have h5 : A (k + 1) * (f u + g u) = A k * (f u + g u) + a k * (f u + g u) := by
      rw [hAs]; ring
    have hL_d : A (k + 1) * ((f (x (k + 1)) + g (x (k + 1))) - (f u + g u)) =
        A (k + 1) * (f (x (k + 1)) + g (x (k + 1))) - A (k + 1) * (f u + g u) := by ring
    have hR_d : A k * ((f (x k) + g (x k)) - (f u + g u)) =
        A k * (f (x k) + g (x k)) - A k * (f u + g u) := by ring
    linarith [h4, h5, hL_d, hR_d]
  have htel : ∀ N, A N * ((f (x N) + g (x N)) - (f u + g u)) + ‖u - v N‖ ^ 2 / 2 ≤
      ‖x 0 - u‖ ^ 2 / 2 + (ε / 2) * A N := by
    intro N
    induction N with
    | zero =>
      rw [hA0, hv0, norm_sub_rev u (x 0)]
      simp
    | succ k ih =>
      have h1 := hstep_est k
      rw [hA_upd k] at h1 ⊢
      linarith
  refine ⟨fun k ↦ ⟨(hmem k).1, (hmem k).2, hy_mem k, hA_nn k⟩,
    fun k ↦ ⟨ha_pos k, hA_pos k⟩, htel, fun N hN ↦ ?_⟩
  cases N with
  | zero => omega
  | succ m =>
    have hAN : 0 < A (m + 1) := hA_pos m
    have h1 := htel (m + 1)
    have h2 : A (m + 1) * ((f (x (m + 1)) + g (x (m + 1))) - (f u + g u)) ≤
        ‖x 0 - u‖ ^ 2 / 2 + (ε / 2) * A (m + 1) := by
      linarith [sq_nonneg ‖u - v (m + 1)‖]
    have hdiv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hAN.le)
    have hL1 : (A (m + 1))⁻¹ * (A (m + 1) * ((f (x (m + 1)) + g (x (m + 1))) - (f u + g u))) =
        (f (x (m + 1)) + g (x (m + 1))) - (f u + g u) := by
      rw [← mul_assoc, inv_mul_cancel₀ hAN.ne', one_mul]
    have hR1 : (A (m + 1))⁻¹ * (‖x 0 - u‖ ^ 2 / 2 + (ε / 2) * A (m + 1)) =
        ‖x 0 - u‖ ^ 2 / (2 * A (m + 1)) + ε / 2 := by
      field_simp [hAN.ne']
    linarith

/-- Uniform Hölder quadratic upper-model constant valid for ALL `ν ∈ [0, 1]`, `M ≥ 0`, `δ > 0`:
for `ν ∈ [0, 1)` this equals `((1 - ν) / ((1 + ν) * δ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν))`,
and for `ν = 1` it simplifies to `M` (since `0 ^ 0 = 1`). -/
noncomputable def holderUpperModelConst (M ν δ : ℝ) : ℝ :=
  δ ^ (-((1 - ν) / (1 + ν))) * M ^ (2 / (1 + ν))

/-- **Unified Hölder inexact quadratic majorant for all `ν ∈ [0, 1]` ([nesterov2015]).**
For any `(M, ν)`-Hölder-smooth convex function on `s` (`M ≥ 0`, `ν ∈ [0, 1]`) and any `δ > 0`,
if `L ≥ holderUpperModelConst M ν δ`, then
`f y ≤ f x + ⟪F x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + δ / 2` for all `x, y ∈ s`. -/
@[cite nesterov2015 "Lemma 2, unified Hölder quadratic majorant" (relation := generalizes),
  nolint taxonomy]
theorem holder_inexact_quadratic_upper_bound {f : H → ℝ} {F : H → H} {s : Set H}
    {M ν δ L : ℝ} (hs : Convex ℝ s) (hF : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hH : IsHolderSmoothOn s F M ν) (hM : 0 ≤ M) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 < δ) (hL : holderUpperModelConst M ν δ ≤ L)
    {x y : H} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + ⟪F x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + δ / 2 := by
  have hd := proximalGradient_holder_descent_le hs hF hH hM hν hx hy
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt1
  · have hconst : holderUpperModelConst M 1 δ = M := by
      dsimp [holderUpperModelConst]
      rw [show -((1 - (1 : ℝ)) / (1 + 1)) = 0 by norm_num, Real.rpow_zero, one_mul,
        show (2 : ℝ) / (1 + 1) = 1 by norm_num, Real.rpow_one]
    rw [hconst] at hL
    have hpow : (M / (1 + (1 : ℝ))) * ‖y - x‖ ^ (1 + (1 : ℝ)) = (M / 2) * ‖y - x‖ ^ 2 := by
      norm_num
    rw [hpow] at hd
    nlinarith [sq_nonneg ‖y - x‖, hδ]
  · have hmaj := proximalGradient_inexact_quadratic_majorant_le hM ⟨hν.1, hν_lt1⟩ hδ
      (norm_nonneg (y - x))
    have h1ν : 0 < 1 + ν := by linarith [hν.1]
    have h1mν : 0 < 1 - ν := sub_pos.mpr hν_lt1
    have hexp_nn : 0 ≤ (1 - ν) / (1 + ν) := div_nonneg h1mν.le h1ν.le
    have hbase_le : (1 - ν) / (1 + ν) ≤ 1 := (div_le_one h1ν).mpr (by linarith [hν.1])
    have hfactor_le1 : ((1 - ν) / (1 + ν)) ^ ((1 - ν) / (1 + ν)) ≤ 1 :=
      Real.rpow_le_one (div_nonneg h1mν.le h1ν.le) hbase_le hexp_nn
    have hMδ_le : ((1 - ν) / ((1 + ν) * δ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν)) ≤
        holderUpperModelConst M ν δ := by
      dsimp [holderUpperModelConst]
      rw [show (1 - ν) / ((1 + ν) * δ) = ((1 - ν) / (1 + ν)) * δ⁻¹ by field_simp [h1ν.ne', hδ.ne'],
        Real.mul_rpow (div_nonneg h1mν.le h1ν.le) (inv_nonneg.mpr hδ.le),
        Real.rpow_neg hδ.le, Real.inv_rpow hδ.le]
      have : ((1 - ν) / (1 + ν)) ^ ((1 - ν) / (1 + ν)) * (δ ^ ((1 - ν) / (1 + ν)))⁻¹ ≤
          1 * (δ ^ ((1 - ν) / (1 + ν)))⁻¹ :=
        mul_le_mul_of_nonneg_right hfactor_le1 (inv_nonneg.mpr (Real.rpow_nonneg hδ.le _))
      exact (mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hM _)).trans_eq (by rw [one_mul])
    have hL_le := mul_le_mul_of_nonneg_right (hMδ_le.trans hL)
      (div_nonneg (sq_nonneg ‖y - x‖) zero_le_two)
    nlinarith [hd, hmaj, hL_le]

/-- **Universal finite termination of geometric doubling backtracking for UFGM ([nesterov2015]).**
For any `(M, ν)`-Hölder-smooth convex objective (`M ≥ 0`, `ν ∈ [0, 1]`), any `ε > 0`, `A ≥ 0`,
and any starting trial curvature `L₀ > 0`, there exists a minimal `j : ℕ` such that the doubled
trial `L_j = 2 ^ j * L₀` satisfies the UFGM acceptance test; moreover,
`L_j ≤ max L₀ (2 * holderUpperModelConst M ν (ε * τ_j))`. -/
@[cite nesterov2015 "Section 3, finite termination of UFGM backtracking" (relation := generalizes),
  nolint taxonomy]
theorem ufgm_exists_accepted_curvature {f g : H → ℝ} {F : H → H} {s : Set H}
    {M ν ε L₀ A : ℝ} {x v : H}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hF : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hH : IsHolderSmoothOn s F M ν) (hM : 0 ≤ M) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) (hL₀ : 0 < L₀) (hA : 0 ≤ A)
    (hx : x ∈ s) (hv : v ∈ s)
    (hJ : ∀ γ > 0, ∃ J : H → H, (subdifferentialOn g s).IsResolvent γ J) :
    ∃ (j : ℕ) (v' : H),
      let Lj := (2 : ℝ) ^ j * L₀
      let aj := ufgmStepWeight Lj A
      let τj := aj / (A + aj)
      let yj := τj • v + (A / (A + aj)) • x
      let x' := τj • v' + (A / (A + aj)) • x
      v' ∈ s ∧ x' ∈ s ∧
      f x' ≤ f yj + ⟪F yj, x' - yj⟫_ℝ + (Lj / 2) * ‖x' - yj‖ ^ 2 + (ε / 2) * τj ∧
      Lj ≤ max L₀ (2 * holderUpperModelConst M ν (ε * τj)) := by
  have hτ_eq (L : ℝ) (hL : 0 < L) :
      ufgmStepWeight L A / (A + ufgmStepWeight L A) = 2 / (1 + Real.sqrt (1 + 4 * L * A)) := by
    have ha_pos := ufgmStepWeight_pos hL hA
    have hq := ufgmStepWeight_sq_eq hL hA
    have hdenom : 0 < 1 + Real.sqrt (1 + 4 * L * A) := by positivity
    rw [← hq, show ufgmStepWeight L A / (L * ufgmStepWeight L A ^ 2) =
        1 / (L * ufgmStepWeight L A) by field_simp [hL.ne', ha_pos.ne']]
    dsimp [ufgmStepWeight]
    field_simp [hL.ne', hdenom.ne']
  have hτ_ge (L : ℝ) (hL : 0 < L) :
      1 / (1 + Real.sqrt (L * A)) ≤ ufgmStepWeight L A / (A + ufgmStepWeight L A) := by
    rw [hτ_eq L hL, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt (1 + 4 * L * A) ≤ 1 + 2 * Real.sqrt (L * A) := by
      have hl : 1 + 4 * L * A ≤ (1 + 2 * Real.sqrt (L * A)) ^ 2 := by
        have h1 : Real.sqrt (L * A) ^ 2 = L * A := Real.sq_sqrt (mul_nonneg hL.le hA)
        nlinarith [Real.sqrt_nonneg (L * A), h1]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hl⟩
    linarith
  have hτ_anti {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hle : L₁ ≤ L₂) :
      ufgmStepWeight L₂ A / (A + ufgmStepWeight L₂ A) ≤
        ufgmStepWeight L₁ A / (A + ufgmStepWeight L₁ A) := by
    rw [hτ_eq L₁ hL₁, hτ_eq L₂ hL₂]
    refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
    have : Real.sqrt (1 + 4 * L₁ * A) ≤ Real.sqrt (1 + 4 * L₂ * A) :=
      Real.sqrt_le_sqrt (by nlinarith [hA])
    linarith
  have hconst_anti {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hle : δ₁ ≤ δ₂) :
      holderUpperModelConst M ν δ₂ ≤ holderUpperModelConst M ν δ₁ := by
    dsimp [holderUpperModelConst]
    have h1ν : 0 < 1 + ν := by linarith [hν.1]
    have hexp : 0 ≤ (1 - ν) / (1 + ν) := div_nonneg (sub_nonneg.mpr hν.2) h1ν.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM _)
    rw [Real.rpow_neg hδ₂.le, Real.rpow_neg hδ₁.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hδ₁ _) (Real.rpow_le_rpow hδ₁.le hle hexp)
  let P : ℕ → Prop := fun j ↦
    let Lj := (2 : ℝ) ^ j * L₀
    let aj := ufgmStepWeight Lj A
    let τj := aj / (A + aj)
    let yj := τj • v + (A / (A + aj)) • x
    ∃ v' ∈ s,
      let x' := τj • v' + (A / (A + aj)) • x
      x' ∈ s ∧
      f x' ≤ f yj + ⟪F yj, x' - yj⟫_ℝ + (Lj / 2) * ‖x' - yj‖ ^ 2 + (ε / 2) * τj
  have hP_of_ge (j : ℕ) :
      let Lj := (2 : ℝ) ^ j * L₀
      let aj := ufgmStepWeight Lj A
      let τj := aj / (A + aj)
      holderUpperModelConst M ν (ε * τj) ≤ Lj → P j := by
    intro Lj aj τj hLge
    have hLj_pos : 0 < Lj := by positivity
    have haj_pos : 0 < aj := ufgmStepWeight_pos hLj_pos hA
    have hAaj_pos : 0 < A + aj := by linarith
    have hτ0 : 0 ≤ τj := div_nonneg haj_pos.le hAaj_pos.le
    have h1τ0 : 0 ≤ A / (A + aj) := div_nonneg hA hAaj_pos.le
    have hsum1 : τj + A / (A + aj) = 1 := by
      dsimp [τj]; rw [← add_div, add_comm, div_self hAaj_pos.ne']
    let yj := τj • v + (A / (A + aj)) • x
    have hyj_mem : yj ∈ s := hg.1 hv hx hτ0 h1τ0 hsum1
    obtain ⟨J, hJ_res⟩ := hJ aj haj_pos
    let v' := Splitting.forwardBackwardStep aj (fun _ ↦ F yj) J v
    have hv'_mem : v' ∈ s := ((SetValuedOperator.mem_resolvent_iff haj_pos.ne').mp (hJ_res _)).1
    let x' := τj • v' + (A / (A + aj)) • x
    have hx'_mem : x' ∈ s := hg.1 hv'_mem hx hτ0 h1τ0 hsum1
    have hτ_pos : 0 < τj := div_pos haj_pos hAaj_pos
    have hacc := holder_inexact_quadratic_upper_bound hs hF hH hM hν (mul_pos hε hτ_pos)
      hLge hyj_mem hx'_mem
    exact ⟨v', hv'_mem, hx'_mem, by linarith⟩
  have hex : ∃ j : ℕ, P j := by
    have h1ν : 0 < 1 + ν := by linarith [hν.1]
    set α : ℝ := (1 - ν) / (1 + ν)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hν.2) h1ν.le
    have hα1 : α ≤ 1 := (div_le_one h1ν).mpr (by linarith [hν.1])
    let C : ℝ := M ^ (2 / (1 + ν)) * ε ^ (-α) * (1 + Real.sqrt A) ^ α
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max 1 (C ^ 2) / L₀) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, hP_of_ge j ?_⟩
    set Lj : ℝ := (2 : ℝ) ^ j * L₀
    have hLj_pos : 0 < Lj := by positivity
    have hLj_ge : max 1 (C ^ 2) ≤ Lj := by
      have := (div_lt_iff₀ hL₀).mp hj; linarith
    have hLj_ge1 : 1 ≤ Lj := (le_max_left _ _).trans hLj_ge
    have hC_sq_le : C ^ 2 ≤ Lj := (le_max_right _ _).trans hLj_ge
    have hτ_lo := hτ_ge Lj hLj_pos
    have h1 := hconst_anti (mul_pos hε (by positivity : 0 < 1 / (1 + Real.sqrt (Lj * A))))
      (mul_pos hε (div_pos (ufgmStepWeight_pos hLj_pos hA)
        (by linarith [ufgmStepWeight_pos hLj_pos hA])))
      (mul_le_mul_of_nonneg_left hτ_lo hε.le)
    have hsqrt_le : 1 + Real.sqrt (Lj * A) ≤ (1 + Real.sqrt A) * Real.sqrt Lj := by
      rw [Real.sqrt_mul hLj_pos.le A]
      nlinarith [Real.one_le_sqrt.mpr hLj_ge1, Real.sqrt_nonneg A]
    have hpow_bd : (1 + Real.sqrt (Lj * A)) ^ α ≤ (1 + Real.sqrt A) ^ α * Real.sqrt Lj := by
      have h1_s : 1 ≤ Real.sqrt Lj := Real.one_le_sqrt.mpr hLj_ge1
      calc (1 + Real.sqrt (Lj * A)) ^ α
          ≤ ((1 + Real.sqrt A) * Real.sqrt Lj) ^ α :=
            Real.rpow_le_rpow (by positivity) hsqrt_le hα0
        _ = (1 + Real.sqrt A) ^ α * (Real.sqrt Lj) ^ α :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (1 + Real.sqrt A) ^ α * Real.sqrt Lj := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
            conv_rhs => rw [← Real.rpow_one (Real.sqrt Lj)]
            exact Real.rpow_le_rpow_of_exponent_le h1_s hα1
    have hconst_le : holderUpperModelConst M ν (ε * (1 / (1 + Real.sqrt (Lj * A)))) ≤
        C * Real.sqrt Lj := by
      dsimp [holderUpperModelConst, C]
      rw [show ε * (1 / (1 + Real.sqrt (Lj * A))) = ε / (1 + Real.sqrt (Lj * A)) by ring,
        Real.rpow_neg (by positivity), Real.div_rpow hε.le (by positivity), inv_div,
        div_eq_mul_inv, ← Real.rpow_neg hε.le]
      calc (1 + Real.sqrt (Lj * A)) ^ α * ε ^ (-α) * M ^ (2 / (1 + ν))
          ≤ ((1 + Real.sqrt A) ^ α * Real.sqrt Lj) * ε ^ (-α) * M ^ (2 / (1 + ν)) := by
            gcongr
        _ = M ^ (2 / (1 + ν)) * ε ^ (-α) * (1 + Real.sqrt A) ^ α * Real.sqrt Lj := by ring
    have hC_sqrt : C * Real.sqrt Lj ≤ Lj := by
      have hC_le : C ≤ Real.sqrt Lj := by
        have hsq : C ^ 2 ≤ (Real.sqrt Lj) ^ 2 := by rwa [Real.sq_sqrt hLj_pos.le]
        exact (sq_le_sq₀ (by dsimp [C]; positivity) (Real.sqrt_nonneg _)).mp hsq
      have hm := mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg Lj)
      rwa [Real.mul_self_sqrt hLj_pos.le] at hm
    exact h1.trans (hconst_le.trans hC_sqrt)
  classical
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  obtain ⟨v', hv', hx', hacc⟩ := hj
  refine ⟨j, v', hv', hx', hacc, ?_⟩
  cases hj_eq : j with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_max_left _ _
  | succ m =>
    have hnot : ¬ P m := Nat.find_min hex (by omega)
    have hprev_lt : (2 : ℝ) ^ m * L₀ <
        holderUpperModelConst M ν
          (ε * (ufgmStepWeight ((2 : ℝ) ^ m * L₀) A /
            (A + ufgmStepWeight ((2 : ℝ) ^ m * L₀) A))) := by
      by_contra hle
      push Not at hle
      exact hnot (hP_of_ge m hle)
    have hL_le : (2 : ℝ) ^ m * L₀ ≤ (2 : ℝ) ^ (m + 1) * L₀ := by
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m, hL₀]
    have hLm_pos : 0 < (2 : ℝ) ^ m * L₀ := by positivity
    have hLm1_pos : 0 < (2 : ℝ) ^ (m + 1) * L₀ := by positivity
    have hτ_le := hτ_anti hLm_pos hLm1_pos hL_le
    have hmc_le := hconst_anti
      (mul_pos hε (div_pos (ufgmStepWeight_pos hLm1_pos hA)
        (by linarith [ufgmStepWeight_pos hLm1_pos hA])))
      (mul_pos hε (div_pos (ufgmStepWeight_pos hLm_pos hA)
        (by linarith [ufgmStepWeight_pos hLm_pos hA])))
      (mul_le_mul_of_nonneg_left hτ_le hε.le)
    have h2 : (2 : ℝ) ^ (m + 1) * L₀ ≤
        2 * holderUpperModelConst M ν
          (ε * (ufgmStepWeight ((2 : ℝ) ^ (m + 1) * L₀) A /
            (A + ufgmStepWeight ((2 : ℝ) ^ (m + 1) * L₀) A))) := by
      have hdoub : (2 : ℝ) ^ (m + 1) * L₀ = 2 * ((2 : ℝ) ^ m * L₀) := by rw [pow_succ]; ring
      have hmul := mul_le_mul_of_nonneg_left (hprev_lt.le.trans hmc_le) zero_le_two
      rwa [← hdoub] at hmul
    exact h2.trans (le_max_right _ _)

/-- **Universal lower bound on `A N` across all `ν ∈ [0, 1]` ([nesterov2015]).**
Suppose an arbitrary UFGM sequence has accepted curvatures bounded by
`L k ≤ 2 * holderUpperModelConst M ν (ε * τ k)` (where `τ k = a k / A (k + 1)`).
Then without the algorithm knowing `ν` or `M`:
`A N ≥ (N / 2) ^ ((1 + 3 * ν) / (1 + ν)) * (1 / 2) *`
`M ^ (-2 / (1 + ν)) * ε ^ ((1 - ν) / (1 + ν))`. -/
@[cite nesterov2015 "Section 3, UFGM weight lower bound" (relation := exact), nolint taxonomy]
theorem ufgm_universal_weight_lower_bound {M ν ε : ℝ} {L a A : ℕ → ℝ}
    (hM : 0 < M) (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (hA0 : A 0 = 0)
    (hL_pos : ∀ k, 0 < L k)
    (ha_eq : ∀ k, a k = ufgmStepWeight (L k) (A k))
    (hA_upd : ∀ k, A (k + 1) = A k + a k)
    (hL_bd : ∀ k, L k ≤ 2 * holderUpperModelConst M ν (ε * (a k / A (k + 1)))) :
    ∀ N : ℕ,
      ((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)) * (2 : ℝ)⁻¹ *
        M ^ (-(2 / (1 + ν))) * ε ^ ((1 - ν) / (1 + ν)) ≤ A N := by
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have h13ν : 0 < 1 + 3 * ν := by linarith [hν.1]
  have h1mν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  have hA_nn : ∀ k, 0 ≤ A k := by
    intro k
    induction k with
    | zero => rw [hA0]
    | succ k ih =>
      rw [hA_upd k, ha_eq k]
      exact add_nonneg ih (ufgmStepWeight_pos (hL_pos k) ih).le
  have ha_pos (k : ℕ) : 0 < a k := by
    rw [ha_eq k]; exact ufgmStepWeight_pos (hL_pos k) (hA_nn k)
  have hA_pos (k : ℕ) : 0 < A (k + 1) := by
    rw [hA_upd k]; linarith [hA_nn k, ha_pos k]
  have hquad (k : ℕ) : L k * a k ^ 2 = A (k + 1) := by
    rw [ha_eq k, hA_upd k, ha_eq k]
    exact ufgmStepWeight_sq_eq (hL_pos k) (hA_nn k)
  let q : ℝ := (1 + ν) / (1 + 3 * ν)
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    dsimp [q]
    rw [div_le_div_iff₀ zero_lt_two h13ν]
    linarith [hν.2]
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one h13ν]
    linarith [hν.1]
  have hq_pos : 0 < q := by linarith
  let C₀ : ℝ := (2 : ℝ) ^ (-q) * M ^ (-(2 / (1 + 3 * ν))) * ε ^ ((1 - ν) / (1 + 3 * ν))
  have hC₀_pos : 0 < C₀ := by positivity
  -- Key per-step inequality: a k / A (k + 1) ^ (1 - q) ≥ C₀
  have hratio (k : ℕ) : C₀ ≤ a k / A (k + 1) ^ (1 - q) := by
    have hLk := hL_bd k
    have hAk1 : 0 < A (k + 1) := hA_pos k
    have hak : 0 < a k := ha_pos k
    have h1 : A (k + 1) ≤
        2 * (ε * (a k / A (k + 1))) ^ (-((1 - ν) / (1 + ν))) *
          M ^ (2 / (1 + ν)) * a k ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hLk (sq_nonneg (a k))
      rw [hquad k] at hm
      dsimp [holderUpperModelConst] at hm
      linarith
    have hrew_eps : (ε * (a k / A (k + 1))) ^ (-((1 - ν) / (1 + ν))) =
        ε ^ (-((1 - ν) / (1 + ν))) * A (k + 1) ^ ((1 - ν) / (1 + ν)) *
          a k ^ (-((1 - ν) / (1 + ν))) := by
      rw [Real.mul_rpow hε.le (by positivity), Real.div_rpow hak.le hAk1.le,
        Real.rpow_neg hε.le, Real.rpow_neg hak.le, Real.rpow_neg (by positivity)]
      field_simp [(Real.rpow_pos_of_pos hε _).ne',
        (Real.rpow_pos_of_pos hak _).ne', (Real.rpow_pos_of_pos hAk1 _).ne']
    rw [hrew_eps] at h1
    have hcombine_a : a k ^ (-((1 - ν) / (1 + ν))) * a k ^ 2 = a k ^ ((1 + 3 * ν) / (1 + ν)) := by
      rw [← Real.rpow_natCast (a k) 2, ← Real.rpow_add hak]
      congr 1; push_cast; field_simp [h1ν.ne']; ring
    have h2 : A (k + 1) ^ (2 * ν / (1 + ν)) ≤
        2 * M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) * a k ^ ((1 + 3 * ν) / (1 + ν)) := by
      have hAp : 0 < A (k + 1) ^ ((1 - ν) / (1 + ν)) := Real.rpow_pos_of_pos hAk1 _
      have hdiv := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hAp.le)
      have hlhs : A (k + 1) * (A (k + 1) ^ ((1 - ν) / (1 + ν)))⁻¹ =
          A (k + 1) ^ (2 * ν / (1 + ν)) := by
        rw [← Real.rpow_neg hAk1.le]
        calc A (k + 1) * A (k + 1) ^ (-((1 - ν) / (1 + ν)))
            = A (k + 1) ^ (1 : ℝ) * A (k + 1) ^ (-((1 - ν) / (1 + ν))) := by rw [Real.rpow_one]
          _ = A (k + 1) ^ ((1 : ℝ) + -((1 - ν) / (1 + ν))) := (Real.rpow_add hAk1 _ _).symm
          _ = A (k + 1) ^ (2 * ν / (1 + ν)) := by congr 1; field_simp [h1ν.ne']; ring
      have hrhs : (2 * (ε ^ (-((1 - ν) / (1 + ν))) * A (k + 1) ^ ((1 - ν) / (1 + ν)) *
          a k ^ (-((1 - ν) / (1 + ν)))) * M ^ (2 / (1 + ν)) * a k ^ 2) *
          (A (k + 1) ^ ((1 - ν) / (1 + ν)))⁻¹ =
          2 * M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) *
            (a k ^ (-((1 - ν) / (1 + ν))) * a k ^ 2) := by
        field_simp [hAp.ne']
      rw [hlhs, hrhs, hcombine_a] at hdiv
      exact hdiv
    -- Raise both sides to the power q = (1 + ν) / (1 + 3ν)
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hAk1.le _) h2 hq_pos.le
    rw [← Real.rpow_mul hAk1.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hak.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _),
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hM.le _),
      ← Real.rpow_mul hM.le, ← Real.rpow_mul hε.le, ← Real.rpow_mul hak.le] at h3
    have he1 : 2 * ν / (1 + ν) * q = 1 - q := by
      dsimp [q]
      have h1ν' : 1 + ν ≠ 0 := h1ν.ne'
      have h13ν' : 1 + 3 * ν ≠ 0 := h13ν.ne'
      have h13ν'' : 1 + ν * 3 ≠ 0 := by linarith
      field_simp [h1ν', h13ν', h13ν'']
      ring
    have he2 : 2 / (1 + ν) * q = 2 / (1 + 3 * ν) := by
      dsimp [q]; field_simp [h1ν.ne', h13ν.ne']
    have he3 : -((1 - ν) / (1 + ν)) * q = -((1 - ν) / (1 + 3 * ν)) := by
      dsimp [q]; field_simp [h1ν.ne', h13ν.ne']
    have he4 : (1 + 3 * ν) / (1 + ν) * q = 1 := by
      dsimp [q]; field_simp [h1ν.ne', h13ν.ne']
    rw [he1, he2, he3, he4, Real.rpow_one] at h3
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hAk1 _)]
    have hmul := mul_le_mul_of_nonneg_left h3 hC₀_pos.le
    have hinv_C₀ : C₀ * ((2 : ℝ) ^ q * M ^ (2 / (1 + 3 * ν)) * ε ^ (-((1 - ν) / (1 + 3 * ν)))) =
        1 := by
      dsimp [C₀]
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg hM.le, Real.rpow_neg hε.le]
      have h2p : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two q).ne'
      have hMp : M ^ (2 / (1 + 3 * ν)) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
      have hεp : ε ^ ((1 - ν) / (1 + 3 * ν)) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
      field_simp [h2p, hMp, hεp]
    calc C₀ * A (k + 1) ^ (1 - q)
        ≤ C₀ * ((2 : ℝ) ^ q * M ^ (2 / (1 + 3 * ν)) * ε ^ (-((1 - ν) / (1 + 3 * ν))) * a k) :=
          hmul
      _ = (C₀ * ((2 : ℝ) ^ q * M ^ (2 / (1 + 3 * ν)) * ε ^ (-((1 - ν) / (1 + 3 * ν))))) * a k :=
          by ring
      _ = a k := by rw [hinv_C₀, one_mul]
  -- Concavity of t ↦ t^q: A (k + 1)^q - A k^q ≥ q * a k / A (k + 1)^(1 - q) ≥ q * C₀
  have hconc (k : ℕ) : q * C₀ ≤ A (k + 1) ^ q - A k ^ q := by
    have hAk1 : 0 < A (k + 1) := hA_pos k
    have hAk : 0 ≤ A k := hA_nn k
    have ht_le1 : A k / A (k + 1) ≤ 1 :=
      (div_le_one hAk1).mpr (by rw [hA_upd k]; linarith [ha_pos k])
    have ht_nn : 0 ≤ A k / A (k + 1) := div_nonneg hAk hAk1.le
    -- Bernoulli: (1 - s)^q ≤ 1 - q * s for s ∈ [0, 1], q ∈ (0, 1]
    have hbern : (A k / A (k + 1)) ^ q ≤ 1 - q * (a k / A (k + 1)) := by
      let s := a k / A (k + 1)
      have hs0 : 0 ≤ s := div_nonneg (ha_pos k).le hAk1.le
      have hs1 : s ≤ 1 := (div_le_one hAk1).mpr (by rw [hA_upd k]; linarith [hA_nn k])
      have h1ms : A k / A (k + 1) = 1 - s := by
        dsimp [s]; rw [hA_upd k]
        have hpos_sum : A k + a k ≠ 0 := by rw [← hA_upd k]; exact hAk1.ne'
        field_simp [hpos_sum]
        ring
      rw [h1ms]
      have h := Real.geom_mean_le_arith_mean2_weighted hq_pos.le (sub_nonneg.mpr hq_le1)
        (show 0 ≤ 1 - s by linarith) zero_le_one (by ring)
      simp only [Real.one_rpow, mul_one] at h
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_pos_of_pos hAk1 q).le
    rw [Real.div_rpow hAk hAk1.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hAk1 q).ne'] at hmul
    have hpow_sub : A (k + 1) ^ q * (a k / A (k + 1)) = a k / A (k + 1) ^ (1 - q) := by
      rw [show A (k + 1) ^ q * (a k / A (k + 1)) = a k * (A (k + 1) ^ q / A (k + 1)) by ring,
        show a k / A (k + 1) ^ (1 - q) = a k * (A (k + 1) ^ (1 - q))⁻¹ by rw [div_eq_mul_inv]]
      congr 1
      rw [← Real.rpow_neg hAk1.le, show -(1 - q) = q - 1 by ring]
      calc A (k + 1) ^ q / A (k + 1)
          = A (k + 1) ^ q / A (k + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = A (k + 1) ^ (q - 1) := (Real.rpow_sub hAk1 q 1).symm
    nlinarith [hratio k, hmul, hpow_sub]
  -- Telescope: A N ^ q ≥ N * q * C₀
  have htel : ∀ N : ℕ, (N : ℝ) * (q * C₀) ≤ A N ^ q := by
    intro N
    induction N with
    | zero => simp [hA0, Real.zero_rpow hq_pos.ne']
    | succ m ih => push_cast; linarith [hconc m]
  intro N
  have hbase : ((N : ℝ) / 2) * C₀ ≤ A N ^ q := by
    have : (N : ℝ) * ((1 / 2) * C₀) ≤ (N : ℝ) * (q * C₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_ge_half hC₀_pos.le)
        (Nat.cast_nonneg N)
    linarith [htel N]
  have hraise := Real.rpow_le_rpow (by positivity) hbase (inv_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul (hA_nn N), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hraise
  have hrhs_eq : (((N : ℝ) / 2) * C₀) ^ q⁻¹ =
      ((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)) * (2 : ℝ)⁻¹ *
        M ^ (-(2 / (1 + ν))) * ε ^ ((1 - ν) / (1 + ν)) := by
    rw [Real.mul_rpow (by positivity) hC₀_pos.le]
    dsimp [C₀]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hM.le, ← Real.rpow_mul hε.le]
    have hiq : q⁻¹ = (1 + 3 * ν) / (1 + ν) := by dsimp [q]; exact inv_div _ _
    rw [neg_mul, mul_inv_cancel₀ hq_pos.ne', Real.rpow_neg_one, hiq]
    have heM : -(2 / (1 + 3 * ν)) * ((1 + 3 * ν) / (1 + ν)) = -(2 / (1 + ν)) := by
      field_simp [h13ν.ne', h1ν.ne']
    have heε : (1 - ν) / (1 + 3 * ν) * ((1 + 3 * ν) / (1 + ν)) = (1 - ν) / (1 + ν) := by
      have h13ν' : 1 + 3 * ν ≠ 0 := h13ν.ne'
      have h13ν'' : 1 + ν * 3 ≠ 0 := by linarith
      field_simp [h13ν', h13ν'', h1ν.ne']
    rw [heM, heε]
    ring
  linarith

/-- **Nesterov's Universal Fast Gradient Method complexity ([nesterov2015], Theorem 3).**
For ANY unknown Hölder exponent `ν ∈ [0, 1]` and constant `M > 0`, the UFGM achieves:
1. For every `N ≥ 1`, the explicit universal bound
   `G (x N) - G u ≤ M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) *`
   `‖x 0 - u‖ ^ 2 * (2 / N) ^ ((1 + 3 * ν) / (1 + ν)) + ε / 2`.
2. Choosing `ε = (2 * ‖x 0 - u‖ ^ 2) ^ ((1 + ν) / 2) * M * (2 / N) ^ ((1 + 3 * ν) / 2)` yields the
   optimal accelerated rate `O(M * ‖x 0 - u‖ ^ (1 + ν) / N ^ ((1 + 3 * ν) / 2))` simultaneously
   for all `ν ∈ [0, 1]` (interpolating `O(1 / √N)` at `ν = 0` and `O(1 / N ^ 2)` at `ν = 1`). -/
@[main_result, cite nesterov2015 "Theorem 3, universal fast gradient method complexity"
  (relation := exact),
  convergence (problem := convexOptimization) (algorithm := fista) (mode := lastIterate)
    (rate := "O(1 / N^((1 + 3*nu)/2)) universal accelerated rate")]
theorem fista_universal_complexity_le {f g : H → ℝ} {F : H → H} {s : Set H}
    {M ν ε : ℝ} {x y v : ℕ → H} {L a A : ℕ → ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hF : ∀ w ∈ s, HasFDerivAt f (innerSL ℝ (F w)) w)
    (hu_seq : IsUFGMSeq f g F s ε x y v L a A)
    (hM : 0 < M) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hL_bd : ∀ k, L k ≤ 2 * holderUpperModelConst M ν (ε * (a k / A (k + 1))))
    (hx₀ : x 0 ∈ s) {u : H} (hu : u ∈ s) {N : ℕ} (hN : 1 ≤ N) :
    (f (x N) + g (x N)) - (f u + g u) ≤
      ‖x 0 - u‖ ^ 2 * M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) *
        (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν)) + ε / 2 := by
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgap := (ufgm_objective_gap_le_weight hf hg hF hu_seq hx₀ hu).2.2.2 N hN
  have hAN := ufgm_universal_weight_lower_bound hM hν hu_seq.1 hu_seq.2.2.1
    hu_seq.2.2.2.1 hu_seq.2.2.2.2.1 hu_seq.2.2.2.2.2.1 hL_bd N
  let B : ℝ := ((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)) * (2 : ℝ)⁻¹ *
    M ^ (-(2 / (1 + ν))) * ε ^ ((1 - ν) / (1 + ν))
  have hB_pos : 0 < B := by dsimp [B]; have := hu_seq.1; positivity
  have hdiv : ‖x 0 - u‖ ^ 2 / (2 * A N) ≤ ‖x 0 - u‖ ^ 2 / (2 * B) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by dsimp [B] at hAN ⊢; linarith)
  have hsimp : ‖x 0 - u‖ ^ 2 / (2 * B) =
      ‖x 0 - u‖ ^ 2 * M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) *
        (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν)) := by
    dsimp [B]
    have hinv_N : (((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)))⁻¹ =
        (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν)) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [Real.rpow_neg hM.le, Real.rpow_neg hu_seq.1.le]
    have hNp : ((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hMp : M ^ (2 / (1 + ν)) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    have hεp : ε ^ ((1 - ν) / (1 + ν)) ≠ 0 := (Real.rpow_pos_of_pos hu_seq.1 _).ne'
    calc ‖x 0 - u‖ ^ 2 /
          (2 * (((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)) * 2⁻¹ *
            (M ^ (2 / (1 + ν)))⁻¹ * ε ^ ((1 - ν) / (1 + ν))))
        = ‖x 0 - u‖ ^ 2 * M ^ (2 / (1 + ν)) * (ε ^ ((1 - ν) / (1 + ν)))⁻¹ *
            (((N : ℝ) / 2) ^ ((1 + 3 * ν) / (1 + ν)))⁻¹ := by
          field_simp [hNp, hMp, hεp]
      _ = _ := by rw [hinv_N]
  linarith

/-- **Optimal `O(1 / N ^ ((1 + 3 * ν) / 2))` rate across Hölder exponents ([nesterov2015]).**
Instantiating the target accuracy `ε` at horizon `N ≥ 1` with
`ε = (2 * ‖x 0 - u‖ ^ 2) ^ ((1 + ν) / 2) * M * (2 / N) ^ ((1 + 3 * ν) / 2)` gives the optimal
accelerated objective gap bound
`G (x N) - G u ≤ (3 / 2) * 2 ^ ((1 + 3 * ν) / 2) *`
`(2 * ‖x 0 - u‖ ^ 2) ^ ((1 + ν) / 2) * M / N ^ ((1 + 3 * ν) / 2)`
for every `ν ∈ [0, 1]` simultaneously (interpolating `O(M R / √N)` at `ν = 0` and
`O(M R ^ 2 / N ^ 2)` at `ν = 1`). -/
@[cite nesterov2015 "Theorem 3, optimal O(1/N^((1+3nu)/2)) rate" (relation := exact),
  nolint taxonomy]
theorem ufgm_universal_optimal_rate {f g : H → ℝ} {F : H → H} {s : Set H}
    {M ν : ℝ} {x y v : ℕ → H} {L a A : ℕ → ℝ} {u : H} {N : ℕ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hF : ∀ w ∈ s, HasFDerivAt f (innerSL ℝ (F w)) w)
    (hM : 0 < M) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hx₀ : x 0 ∈ s) (hu : u ∈ s) (hN : 1 ≤ N)
    (hne : x 0 ≠ u)
    (hu_seq : IsUFGMSeq f g F s
      ((2 * ‖x 0 - u‖ ^ 2) ^ ((1 + ν) / 2) * M * (2 / (N : ℝ)) ^ ((1 + 3 * ν) / 2))
      x y v L a A)
    (hL_bd : ∀ k, L k ≤ 2 * holderUpperModelConst M ν
      (((2 * ‖x 0 - u‖ ^ 2) ^ ((1 + ν) / 2) * M * (2 / (N : ℝ)) ^ ((1 + 3 * ν) / 2)) *
        (a k / A (k + 1)))) :
    (f (x N) + g (x N)) - (f u + g u) ≤
      (3 / 2 : ℝ) * (2 : ℝ) ^ ((1 + 3 * ν) / 2) *
        (2 * ‖x 0 - u‖ ^ 2) ^ ((1 + ν) / 2) * M / (N : ℝ) ^ ((1 + 3 * ν) / 2) := by
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < ‖x 0 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set R2 : ℝ := 2 * ‖x 0 - u‖ ^ 2
  have hR2_pos : 0 < R2 := by positivity
  set ε : ℝ := R2 ^ ((1 + ν) / 2) * M * (2 / (N : ℝ)) ^ ((1 + 3 * ν) / 2)
  have hε_pos : 0 < ε := by positivity
  have hbase := fista_universal_complexity_le hf hg hF hu_seq hM hν hL_bd hx₀ hu hN
  -- Show first term equals ε / 2
  have hterm : ‖x 0 - u‖ ^ 2 * M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) *
      (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν)) = ε / 2 := by
    have hε_pow : ε ^ (2 / (1 + ν)) =
        R2 * M ^ (2 / (1 + ν)) * (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν)) := by
      dsimp [ε]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hM.le,
        ← Real.rpow_mul hR2_pos.le, ← Real.rpow_mul (by positivity)]
      have he1 : (1 + ν) / 2 * (2 / (1 + ν)) = 1 := by field_simp [h1ν.ne']
      have he2 : (1 + 3 * ν) / 2 * (2 / (1 + ν)) = (1 + 3 * ν) / (1 + ν) := by
        field_simp [h1ν.ne']
      rw [he1, he2, Real.rpow_one]
    have hsplit_e : ε ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) = ε := by
      rw [← Real.rpow_add hε_pos]
      have he : 2 / (1 + ν) + -((1 - ν) / (1 + ν)) = 1 := by field_simp [h1ν.ne']; ring
      rw [he, Real.rpow_one]
    have hR : ‖x 0 - u‖ ^ 2 = R2 / 2 := by dsimp [R2]; ring
    rw [hR]
    calc (R2 / 2) * M ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν))) *
          (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν))
        = (R2 * M ^ (2 / (1 + ν)) * (2 / (N : ℝ)) ^ ((1 + 3 * ν) / (1 + ν))) *
            ε ^ (-((1 - ν) / (1 + ν))) / 2 := by ring
      _ = (ε ^ (2 / (1 + ν)) * ε ^ (-((1 - ν) / (1 + ν)))) / 2 := by rw [← hε_pow]
      _ = ε / 2 := by rw [hsplit_e]
  have hrhs : ε = (2 : ℝ) ^ ((1 + 3 * ν) / 2) * R2 ^ ((1 + ν) / 2) * M /
      (N : ℝ) ^ ((1 + 3 * ν) / 2) := by
    dsimp [ε]
    rw [Real.div_rpow zero_le_two hN_pos.le]
    ring
  rw [hterm] at hbase
  have hrhs_eq : (3 / 2 : ℝ) * (2 : ℝ) ^ ((1 + 3 * ν) / 2) * R2 ^ ((1 + ν) / 2) * M /
      (N : ℝ) ^ ((1 + 3 * ν) / 2) = (3 / 2 : ℝ) * ε := by
    rw [hrhs]; ring
  rw [hrhs_eq]
  linarith [hε_pos]

end UFGM

end OptimizationDynamics
