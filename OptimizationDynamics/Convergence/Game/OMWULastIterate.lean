/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
public import OptimizationDynamics.Game.Learning.LastIterateGames
public import OptimizationDynamics.Game.MatrixValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# OMWU Last-Iterate Convergence on Zero-Sum Bilinear Games

Formalizes KL-potential descent and linear last-iterate convergence for Optimistic Multiplicative
Weights Update (OMWU), reusing `optimisticBilinearState`/`X`/`Y` from
`OptimizationDynamics.Game.Learning.GeneralFTRL` and `entropyMirrorMap` from
`OptimizationDynamics.Dynamics.OnlineLearning.Entropy` (for exact mirror maps `IsExactMirrorMap`,
optimistic FTRL coincides identically with optimistic mirror descent / OMWU).

## Main results
1. `optimisticBilinear_fenchel_potential_descent`: one-step Lyapunov descent of
   `Ψ(t) = F₁(x*, score₁(t+1)) + F₂(y*, score₂(t+1)) + (c / 2) * (‖x̂_{t+1} - x_t‖² +`
   `‖ŷ_{t+1} - y_t‖²)`
   for any `IsExactMirrorMap` with `IsQuadraticFenchelCoupling` and step size `η * ‖B‖ ≤ c / 2`.
2. `omwu_bilinear_summable_gap_and_suboptimal`: for **every** finite zero-sum matrix game `A`
   (no uniqueness or interiority assumption) with `η * ‖B‖ ≤ 1 / 8`:
   - summable saddle residual `∑_t (x_{t+1}ᵀ A y* - x*ᵀ A y_{t+1}) < ∞`,
   - summable squared step differences `‖x_{t+1} - x̂_{t+1}‖²`, `‖x̂_{t+2} - x_{t+1}‖²`,
   - summable probability mass on every strictly suboptimal pure action.
3. `omwu_bilinear_linear_last_iterate_convergence_quasi_strict`: geometric KL convergence
   `KL(x*, x̂_{t+1}) + KL(y*, ŷ_{t+1}) ≤ (1 - ρ)^t * Ψ(0)` and last-iterate convergence
   `(x_t, y_t) → (x*, y*)` for every zero-sum matrix game with a unique quasi-strict Nash
   equilibrium (covering all unique interior equilibria such as Matching Pennies / RPS and all
   strict pure equilibria).

## References
* `[rakhlin2013]`, `[daskalakis2018]`, `[mertikopoulos2018]`, `[mertikopoulos2019]`, `[wei2021]`
* Missing keys for integrator: `daskalakis2019`, `lee2021`, `cai2022`.
-/

set_option linter.style.longFile 1600

@[expose] public section

open Finset Set Filter Topology
open scoped NNReal

namespace OptimizationDynamics.Game

/-! ### Part 1: Exact-mirror optimistic bilinear KL/Fenchel potential descent -/

section GeneralOptimisticDescent

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {K₁ : Set E₁} {K₂ : Set E₂}

/-- Single-player three-point Fenchel identity for an exact-mirror optimistic step. -/
theorem exact_mirror_optimistic_three_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {M : MirrorMapOn E K} (hex : IsExactMirrorMap M)
    (u : E) (yHat gPrev gCur : StrongDual ℝ E) (η : ℝ) :
    let p := yHat - η • gPrev
    let yHat' := yHat - η • gCur
    let z := M.choice p
    let xHat' := M.choice yHat'
    M.fenchelCoupling u yHat' - M.fenchelCoupling u yHat =
      -(η * gCur (z - u)) - M.fenchelCoupling z yHat - M.fenchelCoupling xHat' p +
        η * (gCur - gPrev) (z - xHat') := by
  dsimp only
  set p := yHat - η • gPrev
  set yHat' := yHat - η • gCur
  set z := M.choice p
  set xHat' := M.choice yHat'
  have hz_eq : M.regularizer z + M.conjugate p = yHat z - η * gPrev z := by
    have h0 := hex p
    unfold MirrorMapOn.fenchelCoupling at h0
    simp only [p, sub_apply, smul_apply, smul_eq_mul] at h0
    linarith
  have hx'_eq : M.regularizer xHat' + M.conjugate yHat' = yHat xHat' - η * gCur xHat' := by
    have h0 := hex yHat'
    unfold MirrorMapOn.fenchelCoupling at h0
    simp only [yHat', sub_apply, smul_apply, smul_eq_mul] at h0
    linarith
  unfold MirrorMapOn.fenchelCoupling
  simp only [yHat', p, sub_apply, smul_apply, smul_eq_mul, map_sub] at *
  linarith

/-- Auxiliary midpoint primal iterate for optimistic bilinear MD. -/
noncomputable def optimisticBilinearXHat (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η : ℝ) (t : ℕ) : E₁ :=
  M₁.choice (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η t).score₁

/-- Auxiliary midpoint dual iterate for optimistic bilinear MD. -/
noncomputable def optimisticBilinearYHat (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (η : ℝ) (t : ℕ) : E₂ :=
  M₂.choice (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η t).score₂

/-- Lyapunov potential for optimistic bilinear mirror descent. -/
noncomputable def optimisticBilinearPotential (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (xStar : E₁) (yStar : E₂)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (c η : ℝ) (t : ℕ) : ℝ :=
  let st := optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 1)
  let x := optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η
  let y := optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η
  let xHat := optimisticBilinearXHat M₁ M₂ B y₀₁ y₀₂ η
  let yHat := optimisticBilinearYHat M₁ M₂ B y₀₁ y₀₂ η
  M₁.fenchelCoupling xStar st.score₁ + M₂.fenchelCoupling yStar st.score₂ +
    (c / 2) * (‖xHat (t + 1) - x t‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2)

theorem optimisticBilinearPotential_nonneg (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {xStar : E₁} {yStar : E₂}
    (hxStar : xStar ∈ K₁) (hyStar : yStar ∈ K₂)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) {c : ℝ} (hc : 0 ≤ c) (η : ℝ) (t : ℕ) :
    0 ≤ optimisticBilinearPotential M₁ M₂ B xStar yStar y₀₁ y₀₂ c η t := by
  unfold optimisticBilinearPotential
  have h1 := M₁.fenchelCoupling_nonneg hxStar
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 1)).score₁
  have h2 := M₂.fenchelCoupling_nonneg hyStar
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 1)).score₂
  have h3 : 0 ≤ (c / 2) * (‖optimisticBilinearXHat M₁ M₂ B y₀₁ y₀₂ η (t + 1) -
      optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η t‖ ^ 2 +
    ‖optimisticBilinearYHat M₁ M₂ B y₀₁ y₀₂ η (t + 1) -
      optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η t‖ ^ 2) := by positivity
  linarith

set_option maxHeartbeats 400000 in
-- bilinear three-point identity + quadratic Fenchel coupling cancellation
/-- **One-step Fenchel/KL potential descent for simultaneous optimistic bilinear self-play.**
Adapted from [wei2021]; differs from the cited statement in formalization scope. -/
@[main_result,
  cite wei2021 "One-step KL/Fenchel potential descent for optimistic bilinear play"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := followTheRegularizedLeader) (mode := lastIterate)]
theorem optimisticBilinear_fenchel_potential_descent
    {M₁ : MirrorMapOn E₁ K₁} {M₂ : MirrorMapOn E₂ K₂}
    (hex₁ : IsExactMirrorMap M₁) (hex₂ : IsExactMirrorMap M₂)
    {c₁ c₂ : ℝ} (hM₁ : IsQuadraticFenchelCoupling M₁ c₁) (hM₂ : IsQuadraticFenchelCoupling M₂ c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖B‖ ≤ min c₁ c₂ / 2)
    (xStar : E₁) (yStar : E₂)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (t : ℕ) :
    let c := min c₁ c₂
    let x := optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η
    let y := optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η
    let xHat := optimisticBilinearXHat M₁ M₂ B y₀₁ y₀₂ η
    let yHat := optimisticBilinearYHat M₁ M₂ B y₀₁ y₀₂ η
    let Ψ := optimisticBilinearPotential M₁ M₂ B xStar yStar y₀₁ y₀₂ c η
    Ψ (t + 1) ≤ Ψ t -
      (c / 2) * (‖x (t + 1) - xHat (t + 1)‖ ^ 2 + ‖y (t + 1) - yHat (t + 1)‖ ^ 2) -
      (c / 4) * (‖xHat (t + 2) - x (t + 1)‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2) -
      η * (B (x (t + 1)) yStar - B xStar (y (t + 1))) := by
  intro c x y xHat yHat Ψ
  have hc_pos : 0 < c := lt_min hc₁ hc₂
  have hc_le1 : c ≤ c₁ := min_le_left _ _
  have hc_le2 : c ≤ c₂ := min_le_right _ _
  set st := optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 1)
  set gPrev₁ := B.flip (y t)
  set gCur₁ := B.flip (y (t + 1))
  set gPrev₂ := -(B (x t))
  set gCur₂ := -(B (x (t + 1)))
  have hst_next1 : (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 2)).score₁ =
      st.score₁ - η • gCur₁ := rfl
  have hst_next2 : (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 2)).score₂ =
      st.score₂ - η • gCur₂ := rfl
  have hx1_eq : M₁.choice (st.score₁ - η • gPrev₁) = x (t + 1) := rfl
  have hy1_eq : M₂.choice (st.score₂ - η • gPrev₂) = y (t + 1) := rfl
  have hxH2_eq : M₁.choice (st.score₁ - η • gCur₁) = xHat (t + 2) := rfl
  have hyH2_eq : M₂.choice (st.score₂ - η • gCur₂) = yHat (t + 2) := rfl
  have hid₁ : M₁.fenchelCoupling xStar
        (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 2)).score₁ -
      M₁.fenchelCoupling xStar st.score₁ =
      -(η * gCur₁ (x (t + 1) - xStar)) - M₁.fenchelCoupling (x (t + 1)) st.score₁ -
        M₁.fenchelCoupling (xHat (t + 2)) (st.score₁ - η • gPrev₁) +
        η * (gCur₁ - gPrev₁) (x (t + 1) - xHat (t + 2)) :=
    exact_mirror_optimistic_three_point hex₁ xStar st.score₁ gPrev₁ gCur₁ η
  have hid₂ : M₂.fenchelCoupling yStar
        (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 2)).score₂ -
      M₂.fenchelCoupling yStar st.score₂ =
      -(η * gCur₂ (y (t + 1) - yStar)) - M₂.fenchelCoupling (y (t + 1)) st.score₂ -
        M₂.fenchelCoupling (yHat (t + 2)) (st.score₂ - η • gPrev₂) +
        η * (gCur₂ - gPrev₂) (y (t + 1) - yHat (t + 2)) :=
    exact_mirror_optimistic_three_point hex₂ yStar st.score₂ gPrev₂ gCur₂ η
  have hquad1a : c * ‖x (t + 1) - xHat (t + 1)‖ ^ 2 ≤ M₁.fenchelCoupling (x (t + 1)) st.score₁ :=
    (mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg _)).trans
      (hM₁ (optimisticBilinearX_mem M₁ M₂ B y₀₁ y₀₂ η (t + 1)) st.score₁)
  have hquad1b : c * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 ≤
      M₁.fenchelCoupling (xHat (t + 2)) (st.score₁ - η • gPrev₁) := by
    have h := hM₁ (M₁.choice_mem (st.score₁ - η • gCur₁)) (st.score₁ - η • gPrev₁)
    rw [hxH2_eq, hx1_eq] at h
    exact (mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg _)).trans h
  have hquad2a : c * ‖y (t + 1) - yHat (t + 1)‖ ^ 2 ≤ M₂.fenchelCoupling (y (t + 1)) st.score₂ :=
    (mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg _)).trans
      (hM₂ (optimisticBilinearY_mem M₁ M₂ B y₀₁ y₀₂ η (t + 1)) st.score₂)
  have hquad2b : c * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 ≤
      M₂.fenchelCoupling (yHat (t + 2)) (st.score₂ - η • gPrev₂) := by
    have h := hM₂ (M₂.choice_mem (st.score₂ - η • gCur₂)) (st.score₂ - η • gPrev₂)
    rw [hyH2_eq, hy1_eq] at h
    exact (mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg _)).trans h
  have hgap_eq : gCur₁ (x (t + 1) - xStar) + gCur₂ (y (t + 1) - yStar) =
      B (x (t + 1)) yStar - B xStar (y (t + 1)) := by
    simp only [gCur₁, gCur₂, ContinuousLinearMap.flip_apply, neg_apply, map_sub]; ring
  have herr₁ : η * (gCur₁ - gPrev₁) (x (t + 1) - xHat (t + 2)) ≤
      (η * ‖B‖ / 2) * (‖y (t + 1) - y t‖ ^ 2 + ‖xHat (t + 2) - x (t + 1)‖ ^ 2) := by
    have hop1 : (gCur₁ - gPrev₁) (x (t + 1) - xHat (t + 2)) ≤
        ‖gCur₁ - gPrev₁‖ * ‖x (t + 1) - xHat (t + 2)‖ :=
      (le_abs_self _).trans ((gCur₁ - gPrev₁).le_opNorm _)
    have hlip1 : ‖gCur₁ - gPrev₁‖ ≤ ‖B‖ * ‖y (t + 1) - y t‖ := by
      have heq : gCur₁ - gPrev₁ = B.flip (y (t + 1) - y t) := by simp [gCur₁, gPrev₁, map_sub]
      rw [heq]
      calc ‖B.flip (y (t + 1) - y t)‖ ≤ ‖B.flip‖ * ‖y (t + 1) - y t‖ := B.flip.le_opNorm _
        _ = ‖B‖ * ‖y (t + 1) - y t‖ := by rw [B.opNorm_flip]
    rw [norm_sub_rev (x (t + 1)) (xHat (t + 2))] at hop1
    have hprod := hop1.trans (mul_le_mul_of_nonneg_right hlip1 (norm_nonneg _))
    have hamgm : ‖y (t + 1) - y t‖ * ‖xHat (t + 2) - x (t + 1)‖ ≤
        (‖y (t + 1) - y t‖ ^ 2 + ‖xHat (t + 2) - x (t + 1)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖y (t + 1) - y t‖ - ‖xHat (t + 2) - x (t + 1)‖)]
    have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
    have := mul_le_mul_of_nonneg_left hamgm hB_nn
    nlinarith
  have herr₂ : η * (gCur₂ - gPrev₂) (y (t + 1) - yHat (t + 2)) ≤
      (η * ‖B‖ / 2) * (‖x (t + 1) - x t‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2) := by
    have hop2 : (gCur₂ - gPrev₂) (y (t + 1) - yHat (t + 2)) ≤
        ‖gCur₂ - gPrev₂‖ * ‖y (t + 1) - yHat (t + 2)‖ :=
      (le_abs_self _).trans ((gCur₂ - gPrev₂).le_opNorm _)
    have hlip2 : ‖gCur₂ - gPrev₂‖ ≤ ‖B‖ * ‖x (t + 1) - x t‖ := by
      have heq : gCur₂ - gPrev₂ = -(B (x (t + 1) - x t)) := by
        simp [gCur₂, gPrev₂, map_sub]; abel
      rw [heq, norm_neg]; exact B.le_opNorm _
    rw [norm_sub_rev (y (t + 1)) (yHat (t + 2))] at hop2
    have hprod := hop2.trans (mul_le_mul_of_nonneg_right hlip2 (norm_nonneg _))
    have hamgm : ‖x (t + 1) - x t‖ * ‖yHat (t + 2) - y (t + 1)‖ ≤
        (‖x (t + 1) - x t‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖x (t + 1) - x t‖ - ‖yHat (t + 2) - y (t + 1)‖)]
    have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
    have := mul_le_mul_of_nonneg_left hamgm hB_nn
    nlinarith
  have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a - b)]
  have htri_x : ‖x (t + 1) - x t‖ ^ 2 ≤
      2 * ‖x (t + 1) - xHat (t + 1)‖ ^ 2 + 2 * ‖xHat (t + 1) - x t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [sub_add_sub_cancel] using
        norm_add_le (x (t + 1) - xHat (t + 1)) (xHat (t + 1) - x t)) 2).trans
      (hsq_add _ _)
  have htri_y : ‖y (t + 1) - y t‖ ^ 2 ≤
      2 * ‖y (t + 1) - yHat (t + 1)‖ ^ 2 + 2 * ‖yHat (t + 1) - y t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [sub_add_sub_cancel] using
        norm_add_le (y (t + 1) - yHat (t + 1)) (yHat (t + 1) - y t)) 2).trans
      (hsq_add _ _)
  have hbound_x : (η * ‖B‖ / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
      (c / 2) * ‖x (t + 1) - xHat (t + 1)‖ ^ 2 + (c / 2) * ‖xHat (t + 1) - x t‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left htri_x (by positivity : 0 ≤ η * ‖B‖ / 2)).trans <| by
      have hcoef : η * ‖B‖ ≤ c / 2 := hstep
      have h := mul_le_mul_of_nonneg_right hcoef
        (by positivity : 0 ≤ ‖x (t + 1) - xHat (t + 1)‖ ^ 2 + ‖xHat (t + 1) - x t‖ ^ 2)
      linarith
  have hbound_y : (η * ‖B‖ / 2) * ‖y (t + 1) - y t‖ ^ 2 ≤
      (c / 2) * ‖y (t + 1) - yHat (t + 1)‖ ^ 2 + (c / 2) * ‖yHat (t + 1) - y t‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left htri_y (by positivity : 0 ≤ η * ‖B‖ / 2)).trans <| by
      have hcoef : η * ‖B‖ ≤ c / 2 := hstep
      have h := mul_le_mul_of_nonneg_right hcoef
        (by positivity : 0 ≤ ‖y (t + 1) - yHat (t + 1)‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2)
      linarith
  have hbound_h2 :
      (η * ‖B‖ / 2) * (‖xHat (t + 2) - x (t + 1)‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2) ≤
      (c / 4) * (‖xHat (t + 2) - x (t + 1)‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2) := by
    have h2 : η * ‖B‖ / 2 ≤ c / 4 := by linarith [hstep]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hΨ_t : Ψ t = M₁.fenchelCoupling xStar st.score₁ + M₂.fenchelCoupling yStar st.score₂ +
      (c / 2) * (‖xHat (t + 1) - x t‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2) := rfl
  have hΨ_t1 : Ψ (t + 1) =
      M₁.fenchelCoupling xStar (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 2)).score₁ +
      M₂.fenchelCoupling yStar (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (t + 2)).score₂ +
      (c / 2) * (‖xHat (t + 2) - x (t + 1)‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2) := rfl
  have hη_gap : η * gCur₁ (x (t + 1) - xStar) + η * gCur₂ (y (t + 1) - yStar) =
      η * (B (x (t + 1)) yStar - B xStar (y (t + 1))) := by
    rw [← mul_add, hgap_eq]
  rw [hΨ_t, hΨ_t1]
  linarith [hid₁, hid₂, hquad1a, hquad1b, hquad2a, hquad2b, hη_gap, herr₁, herr₂,
    hbound_x, hbound_y, hbound_h2]

end GeneralOptimisticDescent

/-! ### Part 2: OMWU specialization on zero-sum matrix games -/

section OMWUMatrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J]

/-- Continuous bilinear payoff map associated to a finite matrix `A : Matrix I J ℝ`. -/
noncomputable def bilinearOfMatrix (A : Matrix I J ℝ) : (I → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ LinearMap.toContinuousLinearMap {
      toFun := fun y ↦ Game.matrixPayoff A x y
      map_add' := fun y₁ y₂ ↦ by
        simp only [Game.matrixPayoff, FiniteProbability.expectation, Pi.add_apply, add_mul,
          mul_add, sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [Game.matrixPayoff, FiniteProbability.expectation, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    }
    map_add' := fun x₁ x₂ ↦ by
      ext y
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        add_apply, Game.matrixPayoff, FiniteProbability.expectation,
        Pi.add_apply, add_mul, sum_add_distrib]
    map_smul' := fun r x ↦ by
      ext y
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        smul_apply, RingHom.id_apply, smul_eq_mul,
        Game.matrixPayoff, FiniteProbability.expectation, Pi.smul_apply, mul_sum]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  }

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
@[simp] theorem bilinearOfMatrix_apply (A : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    bilinearOfMatrix A x y = Game.matrixPayoff A x y := rfl

/-- Primal iterate of optimistic multiplicative weights update (OMWU). -/
noncomputable def omwuX (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) : I → ℝ :=
  optimisticBilinearX (entropyMirrorMap I) (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η t

/-- Dual iterate of optimistic multiplicative weights update (OMWU). -/
noncomputable def omwuY (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) : J → ℝ :=
  optimisticBilinearY (entropyMirrorMap I) (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η t

/-- Auxiliary primal midpoint iterate of OMWU. -/
noncomputable def omwuXHat (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) : I → ℝ :=
  optimisticBilinearXHat (entropyMirrorMap I) (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η t

/-- Auxiliary dual midpoint iterate of OMWU. -/
noncomputable def omwuYHat (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) : J → ℝ :=
  optimisticBilinearYHat (entropyMirrorMap I) (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η t

/-- Bregman/KL potential tracking OMWU convergence. -/
noncomputable def omwuPotential (A : Matrix I J ℝ) (xStar : I → ℝ) (yStar : J → ℝ)
    (y₀₁ : StrongDual ℝ (I → ℝ)) (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) : ℝ :=
  optimisticBilinearPotential (entropyMirrorMap I) (entropyMirrorMap J)
    (bilinearOfMatrix A) xStar yStar y₀₁ y₀₂ (1 / 4) η t

theorem omwuX_mem_simplex (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) :
    omwuX A y₀₁ y₀₂ η t ∈ simplex I :=
  optimisticBilinearX_mem _ _ _ _ _ _ _

theorem omwuY_mem_simplex (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) :
    omwuY A y₀₁ y₀₂ η t ∈ simplex J :=
  optimisticBilinearY_mem _ _ _ _ _ _ _

theorem omwuXHat_mem_positiveSimplex (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) :
    omwuXHat A y₀₁ y₀₂ η t ∈ positiveSimplex I :=
  softmax_mem_positiveSimplex _

theorem omwuYHat_mem_positiveSimplex (A : Matrix I J ℝ) (y₀₁ : StrongDual ℝ (I → ℝ))
    (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) :
    omwuYHat A y₀₁ y₀₂ η t ∈ positiveSimplex J :=
  softmax_mem_positiveSimplex _

theorem omwuPotential_eq_kl (A : Matrix I J ℝ) {xStar : I → ℝ} {yStar : J → ℝ}
    (hxStar : xStar ∈ simplex I) (hyStar : yStar ∈ simplex J)
    (y₀₁ : StrongDual ℝ (I → ℝ)) (y₀₂ : StrongDual ℝ (J → ℝ)) (η : ℝ) (t : ℕ) :
    omwuPotential A xStar yStar y₀₁ y₀₂ η t =
      relativeEntropy xStar (omwuXHat A y₀₁ y₀₂ η (t + 1)) +
      relativeEntropy yStar (omwuYHat A y₀₁ y₀₂ η (t + 1)) +
      (1 / 8 : ℝ) * (‖omwuXHat A y₀₁ y₀₂ η (t + 1) - omwuX A y₀₁ y₀₂ η t‖ ^ 2 +
                     ‖omwuYHat A y₀₁ y₀₂ η (t + 1) - omwuY A y₀₁ y₀₂ η t‖ ^ 2) := by
  simp only [omwuPotential, optimisticBilinearPotential,
    entropyMirrorMap_fenchelCoupling hxStar, entropyMirrorMap_fenchelCoupling hyStar,
    omwuXHat, omwuYHat, optimisticBilinearXHat, optimisticBilinearYHat, omwuX, omwuY]
  ring

theorem omwu_kl_potential_descent (A : Matrix I J ℝ) {xStar : I → ℝ} {yStar : J → ℝ}
    (y₀₁ : StrongDual ℝ (I → ℝ)) (y₀₂ : StrongDual ℝ (J → ℝ))
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖bilinearOfMatrix A‖ ≤ 1 / 8) (t : ℕ) :
    omwuPotential A xStar yStar y₀₁ y₀₂ η (t + 1) ≤
      omwuPotential A xStar yStar y₀₁ y₀₂ η t -
      (1 / 8 : ℝ) * (‖omwuX A y₀₁ y₀₂ η (t + 1) - omwuXHat A y₀₁ y₀₂ η (t + 1)‖ ^ 2 +
                     ‖omwuY A y₀₁ y₀₂ η (t + 1) - omwuYHat A y₀₁ y₀₂ η (t + 1)‖ ^ 2) -
      (1 / 16 : ℝ) * (‖omwuXHat A y₀₁ y₀₂ η (t + 2) - omwuX A y₀₁ y₀₂ η (t + 1)‖ ^ 2 +
                      ‖omwuYHat A y₀₁ y₀₂ η (t + 2) - omwuY A y₀₁ y₀₂ η (t + 1)‖ ^ 2) -
      η * (Game.matrixPayoff A (omwuX A y₀₁ y₀₂ η (t + 1)) yStar -
           Game.matrixPayoff A xStar (omwuY A y₀₁ y₀₂ η (t + 1))) := by
  have h := optimisticBilinear_fenchel_potential_descent
    (isExactMirrorMap_entropyMirrorMap I) (isExactMirrorMap_entropyMirrorMap J)
    (isQuadraticFenchelCoupling_entropyMirrorMap I) (isQuadraticFenchelCoupling_entropyMirrorMap J)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    (bilinearOfMatrix A) hη (by simpa only [min_self] using (by linarith :
      η * ‖bilinearOfMatrix A‖ ≤ (1 / 4) / 2))
    xStar yStar y₀₁ y₀₂ t
  simpa only [min_self, omwuPotential, omwuX, omwuY, omwuXHat, omwuYHat,
    bilinearOfMatrix_apply, show ((1 / 4 : ℝ) / 2) = 1 / 8 by norm_num,
    show ((1 / 4 : ℝ) / 4) = 1 / 16 by norm_num] using h

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private lemma matrixPayoff_swap (A : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    ∑ j : J, y j * ∑ i : I, x i * A i j = Game.matrixPayoff A x y := by
  simp only [Game.matrixPayoff, FiniteProbability.expectation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private lemma gap_decomp_eq (A : Matrix I J ℝ) {x xStar : I → ℝ} {y yStar : J → ℝ}
    (hx : x ∈ simplex I) (hy : y ∈ simplex J) :
    Game.matrixPayoff A x yStar - Game.matrixPayoff A xStar y =
      ∑ i : I, x i * ((∑ j, yStar j * A i j) - Game.matrixPayoff A xStar yStar) +
      ∑ j : J, y j * (Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i j) := by
  have h1 : ∑ i : I, x i * ((∑ j, yStar j * A i j) - Game.matrixPayoff A xStar yStar) =
      Game.matrixPayoff A x yStar - Game.matrixPayoff A xStar yStar := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hx.2, one_mul]; rfl
  have h2 : ∑ j : J, y j * (Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i j) =
      Game.matrixPayoff A xStar yStar - Game.matrixPayoff A xStar y := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hy.2, one_mul, matrixPayoff_swap]
  linarith

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private lemma saddle_col_le (A : Matrix I J ℝ) {xStar : I → ℝ} {yStar : J → ℝ}
    (hxStar : xStar ∈ simplex I)
    (hsad : IsSaddlePointOn (simplex I) (simplex J) (Game.matrixPayoff A) xStar yStar) (j : J) :
    ∑ i, xStar i * A i j ≤ Game.matrixPayoff A xStar yStar := by
  classical
  have hmem : Pi.single j (1 : ℝ) ∈ simplex J :=
    ⟨fun k ↦ by by_cases hk : k = j <;> simp [hk], by simp⟩
  have h := hsad xStar hxStar (Pi.single j 1) hmem
  have hrhs : Game.matrixPayoff A xStar (Pi.single j 1) = ∑ i, xStar i * A i j := by
    simp [Game.matrixPayoff, FiniteProbability.expectation, Pi.single_apply]
  linarith

/-- **Unconditional summable gap, step dissipation, and suboptimal-action mass for OMWU.**
Adapted from [wei2021]; differs from the cited statement in formalization scope. -/
@[main_result,
  cite wei2021 "Summable gap and step dissipation for OMWU" (relation := adapted),
  convergence (problem := bilinear) (algorithm := followTheRegularizedLeader) (mode := lastIterate)]
theorem omwu_bilinear_summable_gap_and_suboptimal (A : Matrix I J ℝ)
    {xStar : I → ℝ} {yStar : J → ℝ}
    (hxStar : xStar ∈ simplex I) (hyStar : yStar ∈ simplex J)
    (hsad : IsSaddlePointOn (simplex I) (simplex J) (Game.matrixPayoff A) xStar yStar)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖bilinearOfMatrix A‖ ≤ 1 / 8)
    (y₀₁ : StrongDual ℝ (I → ℝ)) (y₀₂ : StrongDual ℝ (J → ℝ)) :
    let gap : ℕ → ℝ := fun t ↦
      Game.matrixPayoff A (omwuX A y₀₁ y₀₂ η (t + 1)) yStar -
      Game.matrixPayoff A xStar (omwuY A y₀₁ y₀₂ η (t + 1))
    Summable gap ∧
    Summable (fun t ↦ ‖omwuX A y₀₁ y₀₂ η (t + 1) - omwuXHat A y₀₁ y₀₂ η (t + 1)‖ ^ 2 +
                      ‖omwuY A y₀₁ y₀₂ η (t + 1) - omwuYHat A y₀₁ y₀₂ η (t + 1)‖ ^ 2) ∧
    Summable (fun t ↦ ‖omwuXHat A y₀₁ y₀₂ η (t + 2) - omwuX A y₀₁ y₀₂ η (t + 1)‖ ^ 2 +
                      ‖omwuYHat A y₀₁ y₀₂ η (t + 2) - omwuY A y₀₁ y₀₂ η (t + 1)‖ ^ 2) ∧
    (∀ i : I, Game.matrixPayoff A xStar yStar < ∑ j, yStar j * A i j →
      Summable (fun t ↦ omwuX A y₀₁ y₀₂ η (t + 1) i)) ∧
    (∀ j : J, ∑ i, xStar i * A i j < Game.matrixPayoff A xStar yStar →
      Summable (fun t ↦ omwuY A y₀₁ y₀₂ η (t + 1) j)) := by
  intro gap
  let Ψ := omwuPotential A xStar yStar y₀₁ y₀₂ η
  let d1 : ℕ → ℝ := fun t ↦
    ‖omwuX A y₀₁ y₀₂ η (t + 1) - omwuXHat A y₀₁ y₀₂ η (t + 1)‖ ^ 2 +
    ‖omwuY A y₀₁ y₀₂ η (t + 1) - omwuYHat A y₀₁ y₀₂ η (t + 1)‖ ^ 2
  let d2 : ℕ → ℝ := fun t ↦
    ‖omwuXHat A y₀₁ y₀₂ η (t + 2) - omwuX A y₀₁ y₀₂ η (t + 1)‖ ^ 2 +
    ‖omwuYHat A y₀₁ y₀₂ η (t + 2) - omwuY A y₀₁ y₀₂ η (t + 1)‖ ^ 2
  let D : ℕ → ℝ := fun t ↦ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t
  have hgap_nn : ∀ t, 0 ≤ gap t := fun t ↦ by
    have h := hsad (omwuX A y₀₁ y₀₂ η (t + 1)) (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1))
      (omwuY A y₀₁ y₀₂ η (t + 1)) (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1))
    dsimp [gap]; linarith
  have hΨ_nn : ∀ t, 0 ≤ Ψ t := fun t ↦
    optimisticBilinearPotential_nonneg (entropyMirrorMap I) (entropyMirrorMap J)
      (bilinearOfMatrix A) (xStar := xStar) (yStar := yStar) hxStar hyStar
      y₀₁ y₀₂ (by norm_num) η t
  have hD_nn : ∀ t, 0 ≤ D t := fun t ↦ by
    have := hgap_nn t; change 0 ≤ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t; positivity
  have hdec : ∀ t, Ψ (t + 1) ≤ Ψ t - D t := fun t ↦ by
    have h := omwu_kl_potential_descent A (xStar := xStar) (yStar := yStar) y₀₁ y₀₂ hη hstep t
    linarith [show D t = (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t from rfl]
  have hsum_D : Summable D :=
    summable_of_sum_range_le (c := Ψ 0) hD_nn fun N ↦ by
      have htele : ∑ t ∈ range N, D t ≤ Ψ 0 - Ψ N :=
        (sum_le_sum fun t _ ↦ by linarith [hdec t]).trans_eq (sum_range_sub' Ψ N)
      linarith [hΨ_nn N]
  have hd1_nn : ∀ t, 0 ≤ d1 t := fun t ↦ by dsimp [d1]; positivity
  have hd2_nn : ∀ t, 0 ≤ d2 t := fun t ↦ by dsimp [d2]; positivity
  have hsum_gap : Summable gap :=
    ((Summable.of_nonneg_of_le (fun t ↦ mul_nonneg hη.le (hgap_nn t))
      (fun t ↦ by
        change η * gap t ≤ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t
        linarith [hd1_nn t, hd2_nn t])
      hsum_D).mul_left η⁻¹).congr fun t ↦ by field_simp [hη.ne']
  have hsum_d1 : Summable d1 :=
    ((Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (hd1_nn t))
      (fun t ↦ by
        change (1 / 8 : ℝ) * d1 t ≤ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t
        linarith [hd2_nn t, mul_nonneg hη.le (hgap_nn t)])
      hsum_D).mul_left 8).congr fun t ↦ by ring
  have hsum_d2 : Summable d2 :=
    ((Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (hd2_nn t))
      (fun t ↦ by
        change (1 / 16 : ℝ) * d2 t ≤ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t
        linarith [hd1_nn t, mul_nonneg hη.le (hgap_nn t)])
      hsum_D).mul_left 16).congr fun t ↦ by ring
  have hrow_ge : ∀ i : I, Game.matrixPayoff A xStar yStar ≤ ∑ j, yStar j * A i j := fun i ↦ by
    have hm : Pi.single i (1 : ℝ) ∈ simplex I :=
      ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk], by simp⟩
    have h := hsad (Pi.single i 1) hm yStar hyStar
    have hl : Game.matrixPayoff A (Pi.single i 1) yStar = ∑ j, yStar j * A i j := by
      simp [Game.matrixPayoff, FiniteProbability.expectation, Pi.single_apply]
    linarith
  have hcol_le : ∀ j : J, ∑ i, xStar i * A i j ≤ Game.matrixPayoff A xStar yStar :=
    saddle_col_le A hxStar hsad
  refine ⟨hsum_gap, hsum_d1, hsum_d2, ?_, ?_⟩
  · intro i hi
    set δ : ℝ := (∑ j, yStar j * A i j) - Game.matrixPayoff A xStar yStar
    have hδ : 0 < δ := sub_pos.mpr hi
    refine ((Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ((omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)).1 i) hδ.le)
      (fun t ↦ by
        change omwuX A y₀₁ y₀₂ η (t + 1) i * δ ≤
          Game.matrixPayoff A (omwuX A y₀₁ y₀₂ η (t + 1)) yStar -
          Game.matrixPayoff A xStar (omwuY A y₀₁ y₀₂ η (t + 1))
        rw [gap_decomp_eq A (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1))
          (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1))]
        have h1 := single_le_sum (fun i' _ ↦ mul_nonneg
          ((omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)).1 i') (sub_nonneg.mpr (hrow_ge i'))) (mem_univ i)
        have h2 : 0 ≤ ∑ j : J, omwuY A y₀₁ y₀₂ η (t + 1) j *
            (Game.matrixPayoff A xStar yStar - ∑ i', xStar i' * A i' j) :=
          sum_nonneg fun j _ ↦ mul_nonneg ((omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)).1 j)
            (sub_nonneg.mpr (hcol_le j))
        linarith)
      hsum_gap).mul_left δ⁻¹).congr fun t ↦ by field_simp [hδ.ne']
  · intro j hj
    set δ : ℝ := Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i j
    have hδ : 0 < δ := sub_pos.mpr hj
    refine ((Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ((omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)).1 j) hδ.le)
      (fun t ↦ by
        change omwuY A y₀₁ y₀₂ η (t + 1) j * δ ≤
          Game.matrixPayoff A (omwuX A y₀₁ y₀₂ η (t + 1)) yStar -
          Game.matrixPayoff A xStar (omwuY A y₀₁ y₀₂ η (t + 1))
        rw [gap_decomp_eq A (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1))
          (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1))]
        have h1 : 0 ≤ ∑ i : I, omwuX A y₀₁ y₀₂ η (t + 1) i *
            ((∑ j', yStar j' * A i j') - Game.matrixPayoff A xStar yStar) :=
          sum_nonneg fun i _ ↦ mul_nonneg ((omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)).1 i)
            (sub_nonneg.mpr (hrow_ge i))
        have h2 := single_le_sum (fun j' _ ↦ mul_nonneg
          ((omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)).1 j') (sub_nonneg.mpr (hcol_le j'))) (mem_univ j)
        linarith)
      hsum_gap).mul_left δ⁻¹).congr fun t ↦ by field_simp [hδ.ne']

/-! ### Part 3: Linear last-iterate convergence for unique quasi-strict equilibria -/

/-- Quasi-strict Nash equilibrium predicate for a matrix game. -/
def IsQuasiStrictEquilibrium (A : Matrix I J ℝ) (xStar : I → ℝ) (yStar : J → ℝ) : Prop :=
  (∀ i : I, xStar i = 0 → Game.matrixPayoff A xStar yStar < ∑ j, yStar j * A i j) ∧
  (∀ j : J, yStar j = 0 → ∑ i, xStar i * A i j < Game.matrixPayoff A xStar yStar)

/-- Support-uniqueness predicate for a matrix-game equilibrium. -/
def IsUniqueOnSupport (A : Matrix I J ℝ) (xStar : I → ℝ) (yStar : J → ℝ) : Prop :=
  (∀ d : I → ℝ, (∀ i, xStar i = 0 → d i = 0) → (∑ i, d i = 0) →
    (∀ j₁ j₂ : J, 0 < yStar j₁ → 0 < yStar j₂ →
      ∑ i, d i * A i j₁ = ∑ i, d i * A i j₂) → d = 0) ∧
  (∀ e : J → ℝ, (∀ j, yStar j = 0 → e j = 0) → (∑ j, e j = 0) →
    (∀ i₁ i₂ : I, 0 < xStar i₁ → 0 < xStar i₂ →
      ∑ j, e j * A i₁ j = ∑ j, e j * A i₂ j) → e = 0)

lemma pos_on_supp_of_relativeEntropy_le {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ positiveSimplex ι)
    {B : ℝ} (hKL : relativeEntropy p q ≤ B) {i : ι} (hi : 0 < p i) :
    p i * Real.exp (-(B + 1) / p i) ≤ q i := by
  classical
  have hkl_eq : relativeEntropy p q =
      ∑ j : ι, (q j - p j + if p j = 0 then 0 else p j * Real.log (p j / q j)) := by
    have hz : ∑ j : ι, (q j - p j) = 0 := by rw [sum_sub_distrib, hq.2, hp.2, sub_self]
    calc relativeEntropy p q
        = 0 + relativeEntropy p q := (zero_add _).symm
      _ = (∑ j : ι, (q j - p j)) + ∑ j : ι, p j * (Real.log (p j) - Real.log (q j)) := by
          rw [hz]; rfl
      _ = ∑ j : ι, (q j - p j + if p j = 0 then 0 else p j * Real.log (p j / q j)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases hpj : p j = 0
          · simp [hpj]
          · simp only [hpj, ↓reduceIte, Real.log_div hpj (hq.1 j).ne']
  have hterm_nn : ∀ j : ι,
      0 ≤ q j - p j + (if p j = 0 then 0 else p j * Real.log (p j / q j)) := fun j ↦ by
    by_cases hpj : p j = 0
    · simp [hpj, (hq.1 j).le]
    · simp only [hpj, ↓reduceIte]
      have hp_pos : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm hpj)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq.1 j) hp_pos)
      have hneg : Real.log (q j / p j) = -Real.log (p j / q j) := by rw [← Real.log_inv, inv_div]
      have h1 := mul_le_mul_of_nonneg_left
        (show -Real.log (p j / q j) ≤ q j / p j - 1 by linarith) hp_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at h1
      linarith
  have hi_single : q i - p i + p i * Real.log (p i / q i) ≤ relativeEntropy p q := by
    rw [hkl_eq]
    simpa [hi.ne'] using single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
  have hpi1 : p i ≤ 1 := (single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans_eq hp.2
  have hqi_pos : 0 < q i := hq.1 i
  have hlog_le : Real.log (p i / q i) ≤ (B + 1) / p i := by
    rw [le_div_iff₀ hi]; linarith
  have hexp : p i / q i ≤ Real.exp ((B + 1) / p i) := by
    rw [← Real.exp_log (div_pos hi hqi_pos)]; exact Real.exp_le_exp.mpr hlog_le
  have hinv : Real.exp (-(B + 1) / p i) ≤ q i / p i := by
    rw [neg_div, Real.exp_neg]
    simpa [inv_div] using inv_anti₀ (div_pos hi hqi_pos) hexp
  rw [le_div_iff₀ hi] at hinv; linarith

lemma relativeEntropy_le_inv_eps_supp_sq_add_offSupp {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ positiveSimplex ι)
    {ε : ℝ} (hε : 0 < ε) (hq_lo : ∀ i, 0 < p i → ε ≤ q i) :
    relativeEntropy p q ≤
      (1 / ε) * ∑ i ∈ univ.filter (fun i ↦ 0 < p i), (q i - p i) ^ 2 +
      ∑ i ∈ univ.filter (fun i ↦ p i = 0), q i := by
  classical
  have hkl_split : relativeEntropy p q =
      ∑ i ∈ univ.filter (fun i ↦ 0 < p i), p i * (q i / p i - 1 - Real.log (q i / p i)) +
      ∑ i ∈ univ.filter (fun i ↦ p i = 0), q i := by
    have hz : ∑ i : ι, (q i - p i) = 0 := by rw [sum_sub_distrib, hq.2, hp.2, sub_self]
    have htot : relativeEntropy p q =
        ∑ i : ι, (if p i = 0 then q i else p i * (q i / p i - 1 - Real.log (q i / p i))) := by
      calc relativeEntropy p q
          = 0 + relativeEntropy p q := (zero_add _).symm
        _ = (∑ i : ι, (q i - p i)) + ∑ i : ι, p i * (Real.log (p i) - Real.log (q i)) := by
            rw [hz]; rfl
        _ = ∑ i : ι, (if p i = 0 then q i else p i * (q i / p i - 1 - Real.log (q i / p i))) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ ↦ ?_
            by_cases hpi : p i = 0
            · simp [hpi]
            · simp only [hpi, ↓reduceIte, Real.log_div (hq.1 i).ne' hpi]
              field_simp [hpi]; ring
    rw [htot, ← sum_filter_add_sum_filter_not univ (fun i : ι ↦ 0 < p i)]
    congr 1
    · exact sum_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2.ne']
    · have hfeq : univ.filter (fun i : ι ↦ ¬0 < p i) = univ.filter (fun i : ι ↦ p i = 0) := by
        ext i; simp only [mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (hp.1 i), fun h ↦ by linarith⟩
      rw [hfeq]; exact sum_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2]
  rw [hkl_split]; apply add_le_add _ le_rfl; rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hpi : 0 < p i := (mem_filter.mp hi).2
  have hqi : ε ≤ q i := hq_lo i hpi
  have hqi_pos : 0 < q i := hε.trans_le hqi
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpi hqi_pos)
  have hneg : -Real.log (q i / p i) = Real.log (p i / q i) := by rw [← Real.log_inv, inv_div]
  have h1 := mul_le_mul_of_nonneg_left
    (show q i / p i - 1 - Real.log (q i / p i) ≤ q i / p i - 1 + (p i / q i - 1) by linarith) hpi.le
  have h2 : p i * (q i / p i - 1 + (p i / q i - 1)) = (q i - p i) ^ 2 / q i := by
    field_simp [hpi.ne', hqi_pos.ne']; ring
  have h3 : (q i - p i) ^ 2 / q i ≤ (1 / ε) * (q i - p i) ^ 2 := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (sq_nonneg _) hε hqi
  linarith

lemma exists_support_error_bound_eq {ι κ : Type*} [Fintype ι]
    (M : ι → κ → ℝ) (p : ι → ℝ) (S : Finset κ) (hp : p ∈ simplex ι)
    (hconst : ∀ j₁ ∈ S, ∀ j₂ ∈ S, ∑ i, p i * M i j₁ = ∑ i, p i * M i j₂)
    (huniq : ∀ d : ι → ℝ, (∀ i, p i = 0 → d i = 0) → (∑ i, d i = 0) →
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, ∑ i, d i * M i j₁ = ∑ i, d i * M i j₂) → d = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ simplex ι,
      ‖x - p‖ ≤ C * (∑ j₁ ∈ S, ∑ j₂ ∈ S, |∑ i, x i * M i j₁ - ∑ i, x i * M i j₂| +
        ∑ i ∈ univ.filter (fun i ↦ p i = 0), x i) := by
  classical
  let q : (ι → ℝ) → ℝ := fun d ↦
    ∑ j₁ ∈ S, ∑ j₂ ∈ S, |∑ i, d i * M i j₁ - ∑ i, d i * M i j₂|
  have hq_cont : Continuous q := continuous_finsetSum _ fun j₁ _ ↦
    continuous_finsetSum _ fun j₂ _ ↦
      ((continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const).sub
        (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)).abs
  have hq_nn : ∀ d, 0 ≤ q d := fun _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq_hom : ∀ (r : ℝ) (d : ι → ℝ), 0 ≤ r → q (r • d) = r * q d := fun r d hr ↦ by
    simp only [q, mul_sum]
    refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
    have heq : ∑ i, (r • d) i * M i j₁ - ∑ i, (r • d) i * M i j₂ =
        r * (∑ i, d i * M i j₁ - ∑ i, d i * M i j₂) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_sub]
    rw [heq, abs_mul, abs_of_nonneg hr]
  let W : Set (ι → ℝ) := {d | (∀ i, p i = 0 → d i = 0) ∧ ∑ i, d i = 0}
  let Sph : Set (ι → ℝ) := W ∩ Metric.sphere 0 1
  have hW_closed : IsClosed W := by
    have h1 : IsClosed {d : ι → ℝ | ∀ i, p i = 0 → d i = 0} := by
      have heq : {d : ι → ℝ | ∀ i, p i = 0 → d i = 0} =
          ⋂ i : ι, ⋂ (_ : p i = 0), {d : ι → ℝ | d i = 0} := by
        ext d; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i) continuous_const
    have h2 : IsClosed {d : ι → ℝ | ∑ i : ι, d i = 0} :=
      isClosed_eq (continuous_finsetSum univ fun i _ ↦ continuous_apply i) continuous_const
    exact h1.inter h2
  have hSph_comp : IsCompact Sph :=
    (isCompact_sphere (0 : ι → ℝ) 1).of_isClosed_subset
      (hW_closed.inter Metric.isClosed_sphere) Set.inter_subset_right
  have hex_c0 : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ d ∈ W, c₀ * ‖d‖ ≤ q d := by
    by_cases hne : Sph.Nonempty
    · obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := hSph_comp.exists_isMinOn hne hq_cont.continuousOn
      have hd₀_ne : d₀ ≠ 0 := by
        intro h; have := hd₀_mem.2; rw [h, Metric.mem_sphere, dist_self] at this; norm_num at this
      have hc0_pos : 0 < q d₀ := lt_of_le_of_ne (hq_nn d₀) fun hz ↦ hd₀_ne <|
        huniq d₀ hd₀_mem.1.1 hd₀_mem.1.2 fun j₁ hj₁ j₂ hj₂ ↦ by
          have h1 : |∑ i, d₀ i * M i j₁ - ∑ i, d₀ i * M i j₂| ≤
              ∑ k₂ ∈ S, |∑ i, d₀ i * M i j₁ - ∑ i, d₀ i * M i k₂| :=
            single_le_sum (f := fun k₂ ↦ |∑ i, d₀ i * M i j₁ - ∑ i, d₀ i * M i k₂|)
              (fun _ _ ↦ abs_nonneg _) hj₂
          have h2 : ∑ k₂ ∈ S, |∑ i, d₀ i * M i j₁ - ∑ i, d₀ i * M i k₂| ≤ q d₀ :=
            single_le_sum (f := fun k₁ ↦ ∑ k₂ ∈ S, |∑ i, d₀ i * M i k₁ - ∑ i, d₀ i * M i k₂|)
              (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) hj₁
          exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((h1.trans h2).trans_eq hz.symm)
            (abs_nonneg _)))
      refine ⟨q d₀, hc0_pos, fun d hd ↦ ?_⟩
      by_cases hdz : d = 0
      · simp [hdz, hq_nn]
      · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hdz
        have hunit_mem : (‖d‖⁻¹ • d) ∈ Sph :=
          ⟨⟨fun i hi ↦ by simp [hd.1 i hi], by simp [← mul_sum, hd.2]⟩, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
        have hmin : q d₀ ≤ q (‖d‖⁻¹ • d) := hd₀_min hunit_mem
        rw [hq_hom ‖d‖⁻¹ d (inv_nonneg.mpr hpos.le)] at hmin
        have hm := mul_le_mul_of_nonneg_left hmin hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hm; linarith
    · refine ⟨1, one_pos, fun d hd ↦ ?_⟩
      by_cases hdz : d = 0
      · simp [hdz, hq_nn]
      · exfalso; have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hdz
        exact hne ⟨‖d‖⁻¹ • d, ⟨fun i hi ↦ by simp [hd.1 i hi], by simp [← mul_sum, hd.2]⟩, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hex_c0
  have hsupp_ne : (univ.filter (fun i : ι ↦ 0 < p i)).Nonempty := by
    by_contra hemp
    have hall : ∀ i : ι, p i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun h ↦ hemp ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩) (hp.1 i)
    linarith [hp.2, show ∑ i : ι, p i = 0 by simp [hall]]
  obtain ⟨i₀, hi₀_mem⟩ := hsupp_ne
  have hi₀_pos : 0 < p i₀ := (mem_filter.mp hi₀_mem).2
  set Mmax : ℝ := ∑ j₁ ∈ S, ∑ j₂ ∈ S, ∑ i : ι, |M i j₁ - M i j₂|
  set C : ℝ := max (c₀⁻¹) (1 + c₀⁻¹ * Mmax)
  refine ⟨C, lt_of_lt_of_le (inv_pos.mpr hc₀_pos) (le_max_left _ _), fun x hx ↦ ?_⟩
  let offMass : ℝ := ∑ i ∈ univ.filter (fun i ↦ p i = 0), x i
  have hoff_nn : 0 ≤ offMass := sum_nonneg fun i _ ↦ hx.1 i
  let xp : ι → ℝ := fun i ↦ if p i = 0 then 0 else if i = i₀ then x i + offMass else x i
  have hdiff_W : xp - p ∈ W := by
    refine ⟨fun i hi ↦ by simp [xp, hi], ?_⟩
    have hsub : ∑ i : ι, (xp - p) i = ∑ i : ι, xp i - ∑ i : ι, p i := by
      simp only [Pi.sub_apply, sum_sub_distrib]
    rw [hsub, hp.2]
    have hsum_xp : ∑ i : ι, xp i = 1 := by
      have hsplit := (sum_filter_add_sum_filter_not univ (fun i : ι ↦ p i = 0) xp).symm
      rw [hsplit]
      have hz : ∑ i ∈ univ.filter (fun i ↦ p i = 0), xp i = 0 :=
        sum_eq_zero fun i hi ↦ by simp [xp, (mem_filter.mp hi).2]
      have hi₀_in : i₀ ∈ univ.filter (fun i ↦ p i ≠ 0) :=
        mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos.ne'⟩
      have hnz : ∑ i ∈ univ.filter (fun i ↦ p i ≠ 0), xp i =
          offMass + ∑ i ∈ univ.filter (fun i ↦ p i ≠ 0), x i := by
        rw [← add_sum_erase _ _ hi₀_in, ← add_sum_erase _ x hi₀_in]
        have heq_er : ∑ i ∈ (univ.filter (fun i ↦ p i ≠ 0)).erase i₀, xp i =
            ∑ i ∈ (univ.filter (fun i ↦ p i ≠ 0)).erase i₀, x i :=
          sum_congr rfl fun i hi ↦ by
            simp [xp, (mem_filter.mp (mem_of_mem_erase hi)).2, ne_of_mem_erase hi]
        simp only [xp, hi₀_pos.ne', ↓reduceIte, heq_er]; ring
      rw [hz, zero_add, hnz]
      linarith [sum_filter_add_sum_filter_not univ (fun i : ι ↦ p i = 0) x, hx.2]
    linarith
  have hnorm_xxp : ‖x - xp‖ ≤ offMass := (pi_norm_le_iff_of_nonneg hoff_nn).mpr fun i ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hpi : p i = 0
    · simp only [xp, hpi, ↓reduceIte, sub_zero, abs_of_nonneg (hx.1 i)]
      exact single_le_sum (fun k _ ↦ hx.1 k) (mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩)
    · by_cases hi0 : i = i₀
      · rw [show xp i = x i + offMass by simp [xp, hi0, hi₀_pos.ne'],
          show x i - (x i + offMass) = -offMass by ring, abs_neg, abs_of_nonneg hoff_nn]
      · rw [show xp i = x i by simp [xp, hpi, hi0], sub_self, abs_zero]
        exact hoff_nn
  have hq_diff : q (xp - p) ≤ q x + Mmax * offMass := by
    have hrhs : q x + Mmax * offMass =
        ∑ j₁ ∈ S, ∑ j₂ ∈ S,
          (|∑ i, x i * M i j₁ - ∑ i, x i * M i j₂| + (∑ i : ι, |M i j₁ - M i j₂|) * offMass) := by
      simp only [q, Mmax, sum_mul, sum_add_distrib]
    rw [hrhs]
    refine sum_le_sum fun j₁ hj₁ ↦ sum_le_sum fun j₂ hj₂ ↦ ?_
    have hp0 : ∑ i, p i * M i j₁ - ∑ i, p i * M i j₂ = 0 := sub_eq_zero.mpr (hconst j₁ hj₁ j₂ hj₂)
    have hsplit : ∑ i, (xp - p) i * M i j₁ - ∑ i, (xp - p) i * M i j₂ =
        (∑ i, x i * M i j₁ - ∑ i, x i * M i j₂) + ∑ i, (xp i - x i) * (M i j₁ - M i j₂) := by
      simp only [Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]; linarith
    rw [hsplit]
    calc |(∑ i, x i * M i j₁ - ∑ i, x i * M i j₂) + ∑ i, (xp i - x i) * (M i j₁ - M i j₂)|
        ≤ |∑ i, x i * M i j₁ - ∑ i, x i * M i j₂| + |∑ i, (xp i - x i) * (M i j₁ - M i j₂)| :=
          abs_add_le _ _
      _ ≤ |∑ i, x i * M i j₁ - ∑ i, x i * M i j₂| + ∑ i, |xp i - x i| * |M i j₁ - M i j₂| :=
          add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul]))
      _ ≤ |∑ i, x i * M i j₁ - ∑ i, x i * M i j₂| + (∑ i, |M i j₁ - M i j₂|) * offMass := by
          rw [sum_mul]
          exact add_le_add le_rfl (sum_le_sum fun i _ ↦ by
            rw [mul_comm (|M i j₁ - M i j₂|) offMass]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [abs_sub_comm]
            exact (show |x i - xp i| ≤ ‖x - xp‖ by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xp) i).trans hnorm_xxp)
  have hxpp : ‖xp - p‖ ≤ c₀⁻¹ * q (xp - p) := by
    have := mul_le_mul_of_nonneg_left (hc₀ (xp - p) hdiff_W) (inv_nonneg.mpr hc₀_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul] at this; linarith
  calc ‖x - p‖
      ≤ ‖x - xp‖ + ‖xp - p‖ := by simpa [sub_add_sub_cancel] using norm_add_le (x - xp) (xp - p)
    _ ≤ offMass + c₀⁻¹ * (q x + Mmax * offMass) :=
        add_le_add hnorm_xxp
          (hxpp.trans (mul_le_mul_of_nonneg_left hq_diff (inv_nonneg.mpr hc₀_pos.le)))
    _ = c₀⁻¹ * q x + (1 + c₀⁻¹ * Mmax) * offMass := by ring
    _ ≤ C * q x + C * offMass :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hq_nn x))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hoff_nn)
    _ = C * (q x + offMass) := by ring

private lemma simplex_norm_le_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i)]
  exact (single_le_sum (fun m _ ↦ hp.1 m) (mem_univ i)).trans_eq hp.2

private lemma softmax_ratio_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → ℝ) {R : ℝ} (hR : ∀ i, |u i - v i| ≤ R) (i : ι) :
    softmax u i ≤ Real.exp (2 * R) * softmax v i := by
  have hnum : Real.exp (u i) ≤ Real.exp R * Real.exp (v i) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR i)).2])
  have hden : Real.exp (-R) * ∑ k, Real.exp (v k) ≤ ∑ k, Real.exp (u k) := by
    rw [mul_sum]; refine sum_le_sum fun k _ ↦ ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR k)).1])
  have hsum_v : 0 < ∑ k, Real.exp (v k) := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  simp only [softmax]
  calc Real.exp (u i) / ∑ k, Real.exp (u k)
      ≤ (Real.exp R * Real.exp (v i)) / (Real.exp (-R) * ∑ k, Real.exp (v k)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = Real.exp (2 * R) * (Real.exp (v i) / ∑ k, Real.exp (v k)) := by
        rw [show Real.exp (2 * R) = Real.exp R / Real.exp (-R) by
          rw [← Real.exp_sub]; ring_nf]
        ring

set_option maxHeartbeats 1200000 in
-- Wei et al. (2021) linear KL contraction combining error bound, KL lower bound, and descent
/-- **Linear last-iterate KL and norm convergence of OMWU for unique quasi-strict equilibria.**
Adapted from [wei2021]; differs from the cited statement in formalization scope. -/
@[main_result,
  cite wei2021 "Linear last-iterate convergence of OMWU for unique quasi-strict matrix games"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := followTheRegularizedLeader) (mode := lastIterate)]
theorem omwu_bilinear_linear_last_iterate_convergence_quasi_strict (A : Matrix I J ℝ)
    {xStar : I → ℝ} {yStar : J → ℝ}
    (hxStar : xStar ∈ simplex I) (hyStar : yStar ∈ simplex J)
    (hsad : IsSaddlePointOn (simplex I) (simplex J) (Game.matrixPayoff A) xStar yStar)
    (hqs : IsQuasiStrictEquilibrium A xStar yStar)
    (huniq : IsUniqueOnSupport A xStar yStar)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖bilinearOfMatrix A‖ ≤ 1 / 8)
    (y₀₁ : StrongDual ℝ (I → ℝ)) (y₀₂ : StrongDual ℝ (J → ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ t : ℕ,
        relativeEntropy xStar (omwuXHat A y₀₁ y₀₂ η (t + 1)) +
        relativeEntropy yStar (omwuYHat A y₀₁ y₀₂ η (t + 1)) ≤
        (1 - ρ) ^ t * omwuPotential A xStar yStar y₀₁ y₀₂ η 0) ∧
      Tendsto (omwuX A y₀₁ y₀₂ η) atTop (𝓝 xStar) ∧
      Tendsto (omwuY A y₀₁ y₀₂ η) atTop (𝓝 yStar) := by
  let x := omwuX A y₀₁ y₀₂ η
  let y := omwuY A y₀₁ y₀₂ η
  let xHat := omwuXHat A y₀₁ y₀₂ η
  let yHat := omwuYHat A y₀₁ y₀₂ η
  let Ψ := omwuPotential A xStar yStar y₀₁ y₀₂ η
  let gap : ℕ → ℝ := fun t ↦
    Game.matrixPayoff A (x (t + 1)) yStar - Game.matrixPayoff A xStar (y (t + 1))
  let d1 : ℕ → ℝ := fun t ↦ ‖x (t + 1) - xHat (t + 1)‖ ^ 2 + ‖y (t + 1) - yHat (t + 1)‖ ^ 2
  let d2 : ℕ → ℝ := fun t ↦ ‖xHat (t + 2) - x (t + 1)‖ ^ 2 + ‖yHat (t + 2) - y (t + 1)‖ ^ 2
  let D : ℕ → ℝ := fun t ↦ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t
  have hgap_nn : ∀ t, 0 ≤ gap t := fun t ↦ by
    have h := hsad (x (t + 1)) (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1))
      (y (t + 1)) (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1))
    dsimp [gap]; linarith
  have hΨ_nn : ∀ t, 0 ≤ Ψ t := fun t ↦
    optimisticBilinearPotential_nonneg (entropyMirrorMap I) (entropyMirrorMap J)
      (bilinearOfMatrix A) (xStar := xStar) (yStar := yStar) hxStar hyStar
      y₀₁ y₀₂ (by norm_num) η t
  have hD_nn : ∀ t, 0 ≤ D t := fun t ↦ by
    have := hgap_nn t; change 0 ≤ (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t; positivity
  have hdec : ∀ t, Ψ (t + 1) ≤ Ψ t - D t := fun t ↦ by
    have h := omwu_kl_potential_descent A (xStar := xStar) (yStar := yStar) y₀₁ y₀₂ hη hstep t
    linarith [show D t = (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t from rfl]
  have hΨ_le0 : ∀ t, Ψ t ≤ Ψ 0 := by
    intro t; induction t with
    | zero => exact le_rfl
    | succ t ih => linarith [hdec t, hD_nn t]
  have hKL_bound : ∀ t,
      relativeEntropy xStar (xHat (t + 1)) ≤ Ψ 0 ∧
      relativeEntropy yStar (yHat (t + 1)) ≤ Ψ 0 := fun t ↦ by
    have h := hΨ_le0 t
    rw [show Ψ t = relativeEntropy xStar (xHat (t + 1)) + relativeEntropy yStar (yHat (t + 1)) +
      (1 / 8 : ℝ) * (‖xHat (t + 1) - x t‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2) from
      omwuPotential_eq_kl A hxStar hyStar y₀₁ y₀₂ η t] at h
    have hxnn := relativeEntropy_nonneg_of_mem hxStar
      (omwuXHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1))
    have hynn := relativeEntropy_nonneg_of_mem hyStar
      (omwuYHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1))
    have hdnn : 0 ≤ (1 / 8 : ℝ) * (‖xHat (t + 1) - x t‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2) := by
      positivity
    exact ⟨by linarith, by linarith⟩
  let SI : Finset I := univ.filter (fun i ↦ 0 < xStar i)
  let SJ : Finset J := univ.filter (fun j ↦ 0 < yStar j)
  have hSI_ne : SI.Nonempty := by
    by_contra hemp
    have hall : ∀ i, xStar i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun h ↦ hemp ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩) (hxStar.1 i)
    linarith [hxStar.2, show ∑ i : I, xStar i = 0 by simp [hall]]
  have hSJ_ne : SJ.Nonempty := by
    by_contra hemp
    have hall : ∀ j, yStar j = 0 := fun j ↦
      le_antisymm (not_lt.mp fun h ↦ hemp ⟨j, mem_filter.mpr ⟨mem_univ j, h⟩⟩) (hyStar.1 j)
    linarith [hyStar.2, show ∑ j : J, yStar j = 0 by simp [hall]]
  set ε₀ : ℝ := min
    (SI.inf' hSI_ne (fun i ↦ xStar i * Real.exp (-(Ψ 0 + 1) / xStar i)))
    (SJ.inf' hSJ_ne (fun j ↦ yStar j * Real.exp (-(Ψ 0 + 1) / yStar j)))
  have hε₀_pos : 0 < ε₀ := lt_min
    ((lt_inf'_iff hSI_ne).mpr fun i hi ↦ mul_pos (mem_filter.mp hi).2 (Real.exp_pos _))
    ((lt_inf'_iff hSJ_ne).mpr fun j hj ↦ mul_pos (mem_filter.mp hj).2 (Real.exp_pos _))
  have hxHat_lo : ∀ t i, 0 < xStar i → ε₀ ≤ xHat (t + 1) i := fun t i hi ↦
    ((min_le_left _ _).trans (inf'_le _ (mem_filter.mpr ⟨mem_univ i, hi⟩))).trans
      (pos_on_supp_of_relativeEntropy_le hxStar
        (omwuXHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1)) (hKL_bound t).1 hi)
  have hyHat_lo : ∀ t j, 0 < yStar j → ε₀ ≤ yHat (t + 1) j := fun t j hj ↦
    ((min_le_right _ _).trans (inf'_le _ (mem_filter.mpr ⟨mem_univ j, hj⟩))).trans
      (pos_on_supp_of_relativeEntropy_le hyStar
        (omwuYHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1)) (hKL_bound t).2 hj)
  have hrow_ge : ∀ i : I, Game.matrixPayoff A xStar yStar ≤ ∑ j, yStar j * A i j := fun i ↦ by
    have hm : Pi.single i (1 : ℝ) ∈ simplex I :=
      ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk], by simp⟩
    have h := hsad (Pi.single i 1) hm yStar hyStar
    have hl : Game.matrixPayoff A (Pi.single i 1) yStar = ∑ j, yStar j * A i j := by
      simp [Game.matrixPayoff, FiniteProbability.expectation, Pi.single_apply]
    linarith
  have hcol_le : ∀ j : J, ∑ i, xStar i * A i j ≤ Game.matrixPayoff A xStar yStar :=
    saddle_col_le A hxStar hsad
  have hrow_eq_on : ∀ i : I, 0 < xStar i →
      ∑ j, yStar j * A i j = Game.matrixPayoff A xStar yStar := fun i hi ↦ by
    by_contra hne
    have hpos_sum :
        0 < ∑ k : I, xStar k * ((∑ j, yStar j * A k j) - Game.matrixPayoff A xStar yStar) :=
      lt_of_lt_of_le (mul_pos hi (sub_pos.mpr (lt_of_le_of_ne (hrow_ge i) (Ne.symm hne))))
        (single_le_sum
          (fun k _ ↦ mul_nonneg (hxStar.1 k) (sub_nonneg.mpr (hrow_ge k))) (mem_univ i))
    have hz :
        ∑ k : I, xStar k * ((∑ j, yStar j * A k j) - Game.matrixPayoff A xStar yStar) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hxStar.2, one_mul]
      change Game.matrixPayoff A xStar yStar - Game.matrixPayoff A xStar yStar = 0; ring
    linarith
  have hcol_eq_on : ∀ j : J, 0 < yStar j →
      ∑ i, xStar i * A i j = Game.matrixPayoff A xStar yStar := fun j hj ↦ by
    by_contra hne
    have hpos_sum :
        0 < ∑ k : J, yStar k * (Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i k) :=
      lt_of_lt_of_le (mul_pos hj (sub_pos.mpr (lt_of_le_of_ne (hcol_le j) hne)))
        (single_le_sum
          (fun k _ ↦ mul_nonneg (hyStar.1 k) (sub_nonneg.mpr (hcol_le k))) (mem_univ j))
    have hz :
        ∑ k : J, yStar k * (Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i k) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hyStar.2, one_mul,
        matrixPayoff_swap, sub_self]
    linarith
  obtain ⟨Cx, hCx_pos, hCx⟩ := exists_support_error_bound_eq (fun j i ↦ A i j) yStar SI hyStar
    (fun i₁ hi₁ i₂ hi₂ ↦ (hrow_eq_on i₁ (mem_filter.mp hi₁).2).trans
      (hrow_eq_on i₂ (mem_filter.mp hi₂).2).symm)
    (fun e he0 hesum heq ↦ huniq.2 e he0 hesum fun i₁ i₂ hi₁ hi₂ ↦
      heq i₁ (mem_filter.mpr ⟨mem_univ _, hi₁⟩) i₂ (mem_filter.mpr ⟨mem_univ _, hi₂⟩))
  obtain ⟨Cy, hCy_pos, hCy⟩ := exists_support_error_bound_eq (fun i j ↦ A i j) xStar SJ hxStar
    (fun j₁ hj₁ j₂ hj₂ ↦ (hcol_eq_on j₁ (mem_filter.mp hj₁).2).trans
      (hcol_eq_on j₂ (mem_filter.mp hj₂).2).symm)
    (fun d hd0 hdsum hdeq ↦ huniq.1 d hd0 hdsum fun j₁ j₂ hj₁ hj₂ ↦
      hdeq j₁ (mem_filter.mpr ⟨mem_univ _, hj₁⟩) j₂ (mem_filter.mpr ⟨mem_univ _, hj₂⟩))
  let offI : Finset I := univ.filter (fun i ↦ xStar i = 0)
  let offJ : Finset J := univ.filter (fun j ↦ yStar j = 0)
  set δ : ℝ := min
    (if h : offI.Nonempty then
      offI.inf' h (fun i ↦ (∑ j, yStar j * A i j) - Game.matrixPayoff A xStar yStar) else 1)
    (if h : offJ.Nonempty then
      offJ.inf' h (fun j ↦ Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i j) else 1)
  have hδ_pos : 0 < δ := lt_min
    (by split_ifs with h
        · exact (lt_inf'_iff h).mpr fun i hi ↦ sub_pos.mpr (hqs.1 i (mem_filter.mp hi).2)
        · norm_num)
    (by split_ifs with h
        · exact (lt_inf'_iff h).mpr fun j hj ↦ sub_pos.mpr (hqs.2 j (mem_filter.mp hj).2)
        · norm_num)
  have hoff_x_le_gap : ∀ t, ∑ i ∈ offI, x (t + 1) i ≤ gap t / δ := fun t ↦ by
    rw [le_div_iff₀ hδ_pos, sum_mul]
    have hx_s := omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)
    have hy_s := omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)
    have hδ_le : ∀ i ∈ offI, δ ≤ (∑ j, yStar j * A i j) - Game.matrixPayoff A xStar yStar :=
      fun i hi ↦ by
        have hne : offI.Nonempty := ⟨i, hi⟩
        have h1 : δ ≤ (if h : offI.Nonempty then
            offI.inf' h (fun k ↦ (∑ j, yStar j * A k j) - Game.matrixPayoff A xStar yStar)
          else 1) := min_le_left _ _
        rw [dite_eq_left hne] at h1
        exact h1.trans (inf'_le _ hi)
    have h1 := (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hδ_le i hi) (hx_s.1 i)).trans
      (sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hx_s.1 i) (sub_nonneg.mpr (hrow_ge i)))
    have h2 : 0 ≤ ∑ j : J, y (t + 1) j *
        (Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i j) :=
      sum_nonneg fun j _ ↦ mul_nonneg (hy_s.1 j) (sub_nonneg.mpr (hcol_le j))
    have hd := gap_decomp_eq A (xStar := xStar) (yStar := yStar) hx_s hy_s
    change ∑ i ∈ offI, x (t + 1) i * δ ≤
      Game.matrixPayoff A (x (t + 1)) yStar - Game.matrixPayoff A xStar (y (t + 1))
    linarith
  have hoff_y_le_gap : ∀ t, ∑ j ∈ offJ, y (t + 1) j ≤ gap t / δ := fun t ↦ by
    rw [le_div_iff₀ hδ_pos, sum_mul]
    have hx_s := omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)
    have hy_s := omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)
    have hδ_le : ∀ j ∈ offJ, δ ≤ Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i j :=
      fun j hj ↦ by
        have hne : offJ.Nonempty := ⟨j, hj⟩
        have h1 : δ ≤ (if h : offJ.Nonempty then
            offJ.inf' h (fun k ↦ Game.matrixPayoff A xStar yStar - ∑ i, xStar i * A i k)
          else 1) := min_le_right _ _
        rw [dite_eq_left hne] at h1
        exact h1.trans (inf'_le _ hj)
    have h1 := (sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hδ_le j hj) (hy_s.1 j)).trans
      (sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hy_s.1 j) (sub_nonneg.mpr (hcol_le j)))
    have h2 : 0 ≤ ∑ i : I, x (t + 1) i *
        ((∑ j, yStar j * A i j) - Game.matrixPayoff A xStar yStar) :=
      sum_nonneg fun i _ ↦ mul_nonneg (hx_s.1 i) (sub_nonneg.mpr (hrow_ge i))
    have hd := gap_decomp_eq A (xStar := xStar) (yStar := yStar) hx_s hy_s
    change ∑ j ∈ offJ, y (t + 1) j * δ ≤
      Game.matrixPayoff A (x (t + 1)) yStar - Game.matrixPayoff A xStar (y (t + 1))
    linarith
  set K_ratio : ℝ := Real.exp (4 * η * ‖bilinearOfMatrix A‖)
  have hxHat_ratio : ∀ t i, xHat (t + 2) i ≤ K_ratio * x (t + 1) i := fun t i ↦ by
    set st := optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
      (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 1)
    let u := simplexScore (st.score₁ - η • (bilinearOfMatrix A).flip (y (t + 1)))
    let v := simplexScore (st.score₁ - η • (bilinearOfMatrix A).flip (y t))
    have hdiff : ∀ k : I, |u k - v k| ≤ 2 * η * ‖bilinearOfMatrix A‖ := fun k ↦ by
      have heq :
          u k - v k = -η * ((bilinearOfMatrix A).flip (y (t + 1) - y t) (Pi.single k 1)) := by
        change (st.score₁ - η • (bilinearOfMatrix A).flip (y (t + 1))) (Pi.single k 1) -
            (st.score₁ - η • (bilinearOfMatrix A).flip (y t)) (Pi.single k 1) = _
        simp only [sub_apply, smul_apply, smul_eq_mul, map_sub]; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hη]
      have hny : ‖y (t + 1) - y t‖ ≤ 2 := (norm_sub_le _ _).trans (by
        linarith [simplex_norm_le_one (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)),
                  simplex_norm_le_one (omwuY_mem_simplex A y₀₁ y₀₂ η t)])
      have hne : ‖(Pi.single k (1 : ℝ) : I → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun m ↦ by
          rw [Real.norm_eq_abs, Pi.single_apply]
          by_cases hm : m = k <;> simp [hm]
      have hop : |(bilinearOfMatrix A).flip (y (t + 1) - y t) (Pi.single k 1)| ≤
          ‖bilinearOfMatrix A‖ * 2 := by
        have h1 := ((bilinearOfMatrix A).flip (y (t + 1) - y t)).le_opNorm
          (Pi.single k (1 : ℝ) : I → ℝ)
        have h2 := (bilinearOfMatrix A).flip.le_opNorm (y (t + 1) - y t)
        rw [Real.norm_eq_abs] at h1
        rw [(bilinearOfMatrix A).opNorm_flip] at h2
        calc |(bilinearOfMatrix A).flip (y (t + 1) - y t) (Pi.single k 1)|
            ≤ ‖(bilinearOfMatrix A).flip (y (t + 1) - y t)‖ * ‖(Pi.single k (1 : ℝ) : I → ℝ)‖ := h1
          _ ≤ (‖bilinearOfMatrix A‖ * ‖y (t + 1) - y t‖) * 1 :=
              mul_le_mul h2 hne (norm_nonneg _) (by positivity)
          _ ≤ ‖bilinearOfMatrix A‖ * 2 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hny (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hop hη.le]
    have hrat := softmax_ratio_le u v hdiff i
    rw [show 2 * (2 * η * ‖bilinearOfMatrix A‖) = 4 * η * ‖bilinearOfMatrix A‖ by ring] at hrat
    exact hrat
  have hyHat_ratio : ∀ t j, yHat (t + 2) j ≤ K_ratio * y (t + 1) j := fun t j ↦ by
    set st := optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
      (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 1)
    let u := simplexScore (st.score₂ - η • (-(bilinearOfMatrix A (x (t + 1)))))
    let v := simplexScore (st.score₂ - η • (-(bilinearOfMatrix A (x t))))
    have hdiff : ∀ k : J, |u k - v k| ≤ 2 * η * ‖bilinearOfMatrix A‖ := fun k ↦ by
      have heq : u k - v k = η * ((bilinearOfMatrix A (x (t + 1) - x t)) (Pi.single k 1)) := by
        change (st.score₂ - η • (-(bilinearOfMatrix A (x (t + 1))))) (Pi.single k 1) -
            (st.score₂ - η • (-(bilinearOfMatrix A (x t)))) (Pi.single k 1) = _
        simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul, map_sub]; ring
      rw [heq, abs_mul, abs_of_pos hη]
      have hnx : ‖x (t + 1) - x t‖ ≤ 2 := (norm_sub_le _ _).trans (by
        linarith [simplex_norm_le_one (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)),
                  simplex_norm_le_one (omwuX_mem_simplex A y₀₁ y₀₂ η t)])
      have hne : ‖(Pi.single k (1 : ℝ) : J → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun m ↦ by
          rw [Real.norm_eq_abs, Pi.single_apply]
          by_cases hm : m = k <;> simp [hm]
      have hop : |(bilinearOfMatrix A (x (t + 1) - x t)) (Pi.single k 1)| ≤
          ‖bilinearOfMatrix A‖ * 2 := by
        have h1 := (bilinearOfMatrix A (x (t + 1) - x t)).le_opNorm
          (Pi.single k (1 : ℝ) : J → ℝ)
        have h2 := (bilinearOfMatrix A).le_opNorm (x (t + 1) - x t)
        rw [Real.norm_eq_abs] at h1
        calc |(bilinearOfMatrix A (x (t + 1) - x t)) (Pi.single k 1)|
            ≤ ‖bilinearOfMatrix A (x (t + 1) - x t)‖ * ‖(Pi.single k (1 : ℝ) : J → ℝ)‖ := h1
          _ ≤ (‖bilinearOfMatrix A‖ * ‖x (t + 1) - x t‖) * 1 :=
              mul_le_mul h2 hne (norm_nonneg _) (by positivity)
          _ ≤ ‖bilinearOfMatrix A‖ * 2 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hnx (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hop hη.le]
    have hrat := softmax_ratio_le u v hdiff j
    rw [show 2 * (2 * η * ‖bilinearOfMatrix A‖) = 4 * η * ‖bilinearOfMatrix A‖ by ring] at hrat
    exact hrat
  have hlog_step : ∀ {a b : ℝ}, ε₀ ≤ a → ε₀ ≤ b → |Real.log a - Real.log b| ≤ |a - b| / ε₀ := by
    have hlo : ∀ {u v : ℝ}, ε₀ ≤ u → u ≤ v → Real.log v - Real.log u ≤ (v - u) / ε₀ := by
      intro u v hu huv
      have hu_pos : 0 < u := hε₀_pos.trans_le hu
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hu_pos.trans_le huv) hu_pos)
      rw [Real.log_div (hu_pos.trans_le huv).ne' hu_pos.ne',
        show v / u - 1 = (v - u) / u by field_simp [hu_pos.ne']] at h1
      exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hε₀_pos hu)
    intro a b ha hb
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm (Real.log a), abs_of_nonneg (sub_nonneg.mpr
          (Real.log_le_log (hε₀_pos.trans_le ha) hab)),
        abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hlo ha hab
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hε₀_pos.trans_le hb) hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hlo hb hba
  have hpayoff_x_step : ∀ t, ∀ i₁ ∈ SI, ∀ i₂ ∈ SI,
      |∑ j, y (t + 1) j * A i₁ j - ∑ j, y (t + 1) j * A i₂ j| ≤
        (2 / (η * ε₀)) * ‖xHat (t + 2) - xHat (t + 1)‖ := fun t i₁ hi₁ i₂ hi₂ ↦ by
    have hlog_eq : ∀ i : I,
        Real.log (xHat (t + 2) i) - Real.log (xHat (t + 1) i) =
          -η * (∑ j, y (t + 1) j * A i j) +
            (logSumExp (simplexScore (optimisticBilinearState (entropyMirrorMap I)
              (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 1)).score₁) -
             logSumExp (simplexScore (optimisticBilinearState (entropyMirrorMap I)
              (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 2)).score₁)) := by
      intro i
      set st1 := optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
        (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 1)
      have hsc_next : (optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
          (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 2)).score₁ =
          st1.score₁ - η • (bilinearOfMatrix A).flip (y (t + 1)) := rfl
      have hsc : simplexScore (optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
            (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 2)).score₁ i =
          simplexScore st1.score₁ i - η * (∑ j, y (t + 1) j * A i j) := by
        rw [hsc_next]
        change (st1.score₁ - η • (bilinearOfMatrix A).flip (y (t + 1))) (Pi.single i 1) =
          st1.score₁ (Pi.single i 1) - η * (∑ j, y (t + 1) j * A i j)
        simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
          bilinearOfMatrix_apply, Game.matrixPayoff, FiniteProbability.expectation, Pi.single_apply]
        simp
      change Real.log (softmax _ i) - Real.log (softmax _ i) = _
      rw [log_softmax, log_softmax]; linarith
    have hdiff : η * |∑ j, y (t + 1) j * A i₁ j - ∑ j, y (t + 1) j * A i₂ j| =
        |(Real.log (xHat (t + 2) i₁) - Real.log (xHat (t + 1) i₁)) -
         (Real.log (xHat (t + 2) i₂) - Real.log (xHat (t + 1) i₂))| := by
      rw [hlog_eq i₁, hlog_eq i₂]
      calc η * |∑ j, y (t + 1) j * A i₁ j - ∑ j, y (t + 1) j * A i₂ j|
          = |η| * |∑ j, y (t + 1) j * A i₁ j - ∑ j, y (t + 1) j * A i₂ j| := by
              rw [abs_of_pos hη]
        _ = |η * (∑ j, y (t + 1) j * A i₁ j - ∑ j, y (t + 1) j * A i₂ j)| := (abs_mul _ _).symm
        _ = _ := by rw [← abs_neg]; congr 1; ring
    have hb : η * |∑ j, y (t + 1) j * A i₁ j - ∑ j, y (t + 1) j * A i₂ j| ≤
        2 * ‖xHat (t + 2) - xHat (t + 1)‖ / ε₀ := by
      rw [hdiff]
      calc _ ≤ |Real.log (xHat (t + 2) i₁) - Real.log (xHat (t + 1) i₁)| +
               |Real.log (xHat (t + 2) i₂) - Real.log (xHat (t + 1) i₂)| := abs_sub _ _
        _ ≤ |xHat (t + 2) i₁ - xHat (t + 1) i₁| / ε₀ +
            |xHat (t + 2) i₂ - xHat (t + 1) i₂| / ε₀ := add_le_add
              (hlog_step (hxHat_lo (t + 1) i₁ (mem_filter.mp hi₁).2)
                (hxHat_lo t i₁ (mem_filter.mp hi₁).2))
              (hlog_step (hxHat_lo (t + 1) i₂ (mem_filter.mp hi₂).2)
                (hxHat_lo t i₂ (mem_filter.mp hi₂).2))
        _ ≤ ‖xHat (t + 2) - xHat (t + 1)‖ / ε₀ + ‖xHat (t + 2) - xHat (t + 1)‖ / ε₀ := by
            gcongr
            · simpa [Real.norm_eq_abs] using norm_le_pi_norm (xHat (t + 2) - xHat (t + 1)) i₁
            · simpa [Real.norm_eq_abs] using norm_le_pi_norm (xHat (t + 2) - xHat (t + 1)) i₂
        _ = 2 * ‖xHat (t + 2) - xHat (t + 1)‖ / ε₀ := by ring
    have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hη.le)
    field_simp [hη.ne', hε₀_pos.ne'] at hm ⊢; linarith
  have hpayoff_y_step : ∀ t, ∀ j₁ ∈ SJ, ∀ j₂ ∈ SJ,
      |∑ i, x (t + 1) i * A i j₁ - ∑ i, x (t + 1) i * A i j₂| ≤
        (2 / (η * ε₀)) * ‖yHat (t + 2) - yHat (t + 1)‖ := fun t j₁ hj₁ j₂ hj₂ ↦ by
    have hlog_eq : ∀ j : J,
        Real.log (yHat (t + 2) j) - Real.log (yHat (t + 1) j) =
          η * (∑ i, x (t + 1) i * A i j) +
            (logSumExp (simplexScore (optimisticBilinearState (entropyMirrorMap I)
              (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 1)).score₂) -
             logSumExp (simplexScore (optimisticBilinearState (entropyMirrorMap I)
              (entropyMirrorMap J) (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 2)).score₂)) := by
      intro j
      set st1 := optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
        (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 1)
      have hsc_next : (optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
          (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 2)).score₂ =
          st1.score₂ - η • (-(bilinearOfMatrix A (x (t + 1)))) := rfl
      have hsc : simplexScore (optimisticBilinearState (entropyMirrorMap I) (entropyMirrorMap J)
            (bilinearOfMatrix A) y₀₁ y₀₂ η (t + 2)).score₂ j =
          simplexScore st1.score₂ j + η * (∑ i, x (t + 1) i * A i j) := by
        rw [hsc_next]
        change (st1.score₂ - η • (-(bilinearOfMatrix A (x (t + 1))))) (Pi.single j 1) =
          st1.score₂ (Pi.single j 1) + η * (∑ i, x (t + 1) i * A i j)
        simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul,
          bilinearOfMatrix_apply, Game.matrixPayoff, FiniteProbability.expectation, Pi.single_apply]
        simp [mul_neg, sub_neg_eq_add]
      change Real.log (softmax _ j) - Real.log (softmax _ j) = _
      rw [log_softmax, log_softmax]; linarith
    have hdiff : η * |∑ i, x (t + 1) i * A i j₁ - ∑ i, x (t + 1) i * A i j₂| =
        |(Real.log (yHat (t + 2) j₁) - Real.log (yHat (t + 1) j₁)) -
         (Real.log (yHat (t + 2) j₂) - Real.log (yHat (t + 1) j₂))| := by
      rw [hlog_eq j₁, hlog_eq j₂]
      calc η * |∑ i, x (t + 1) i * A i j₁ - ∑ i, x (t + 1) i * A i j₂|
          = |η| * |∑ i, x (t + 1) i * A i j₁ - ∑ i, x (t + 1) i * A i j₂| := by
              rw [abs_of_pos hη]
        _ = |η * (∑ i, x (t + 1) i * A i j₁ - ∑ i, x (t + 1) i * A i j₂)| := (abs_mul _ _).symm
        _ = _ := by congr 1; ring
    have hb : η * |∑ i, x (t + 1) i * A i j₁ - ∑ i, x (t + 1) i * A i j₂| ≤
        2 * ‖yHat (t + 2) - yHat (t + 1)‖ / ε₀ := by
      rw [hdiff]
      calc _ ≤ |Real.log (yHat (t + 2) j₁) - Real.log (yHat (t + 1) j₁)| +
               |Real.log (yHat (t + 2) j₂) - Real.log (yHat (t + 1) j₂)| := abs_sub _ _
        _ ≤ |yHat (t + 2) j₁ - yHat (t + 1) j₁| / ε₀ +
            |yHat (t + 2) j₂ - yHat (t + 1) j₂| / ε₀ := add_le_add
              (hlog_step (hyHat_lo (t + 1) j₁ (mem_filter.mp hj₁).2)
                (hyHat_lo t j₁ (mem_filter.mp hj₁).2))
              (hlog_step (hyHat_lo (t + 1) j₂ (mem_filter.mp hj₂).2)
                (hyHat_lo t j₂ (mem_filter.mp hj₂).2))
        _ ≤ ‖yHat (t + 2) - yHat (t + 1)‖ / ε₀ + ‖yHat (t + 2) - yHat (t + 1)‖ / ε₀ := by
            gcongr
            · simpa [Real.norm_eq_abs] using norm_le_pi_norm (yHat (t + 2) - yHat (t + 1)) j₁
            · simpa [Real.norm_eq_abs] using norm_le_pi_norm (yHat (t + 2) - yHat (t + 1)) j₂
        _ = 2 * ‖yHat (t + 2) - yHat (t + 1)‖ / ε₀ := by ring
    have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hη.le)
    field_simp [hη.ne', hε₀_pos.ne'] at hm ⊢; linarith
  set sSI : ℝ := (SI.card : ℝ)
  set sSJ : ℝ := (SJ.card : ℝ)
  set a_step : ℝ :=
    1 / 8 + 2 * (sSI / ε₀) + 2 * (sSJ / ε₀) +
      4 * (sSI / ε₀) * (2 * Cy ^ 2 * (sSJ ^ 2 * (2 / (η * ε₀))) ^ 2) +
      4 * (sSJ / ε₀) * (2 * Cx ^ 2 * (sSI ^ 2 * (2 / (η * ε₀))) ^ 2)
  set a_gap : ℝ :=
    2 * K_ratio / δ +
      2 * (sSI / ε₀) * (2 * Cy ^ 2 * (4 * ‖bilinearOfMatrix A‖ / δ ^ 2)) +
      2 * (sSJ / ε₀) * (2 * Cx ^ 2 * (4 * ‖bilinearOfMatrix A‖ / δ ^ 2))
  set C_fin : ℝ := max (16 * a_step) (a_gap / η)
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hcontr : ∀ t, Ψ (t + 1) ≤ (C_fin / (C_fin + 1)) * Ψ t := fun t ↦ by
    have hstep_sq : ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 + ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 ≤
        2 * (d1 t + d2 t) := by
      have hx_t : ‖xHat (t + 2) - xHat (t + 1)‖ ≤
          ‖xHat (t + 2) - x (t + 1)‖ + ‖x (t + 1) - xHat (t + 1)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (xHat (t + 2) - x (t + 1)) (x (t + 1) - xHat (t + 1))
      have hy_t : ‖yHat (t + 2) - yHat (t + 1)‖ ≤
          ‖yHat (t + 2) - y (t + 1)‖ + ‖y (t + 1) - yHat (t + 1)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (yHat (t + 2) - y (t + 1)) (y (t + 1) - yHat (t + 1))
      dsimp [d1, d2]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx_t 2, pow_le_pow_left₀ (norm_nonneg _) hy_t 2,
        sq_nonneg (‖xHat (t + 2) - x (t + 1)‖ - ‖x (t + 1) - xHat (t + 1)‖),
        sq_nonneg (‖yHat (t + 2) - y (t + 1)‖ - ‖y (t + 1) - yHat (t + 1)‖)]
    have hx_err : ‖x (t + 1) - xStar‖ ≤
        Cy * (sSJ ^ 2 * (2 / (η * ε₀)) * ‖yHat (t + 2) - yHat (t + 1)‖ + gap t / δ) :=
      (hCy (x (t + 1)) (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1))).trans
        (mul_le_mul_of_nonneg_left (add_le_add
          ((sum_le_sum fun j₁ hj₁ ↦ sum_le_sum fun j₂ hj₂ ↦
              hpayoff_y_step t j₁ hj₁ j₂ hj₂).trans_eq (by
            simp only [sum_const, nsmul_eq_mul, sSJ]; ring))
          (hoff_x_le_gap t)) hCy_pos.le)
    have hy_err : ‖y (t + 1) - yStar‖ ≤
        Cx * (sSI ^ 2 * (2 / (η * ε₀)) * ‖xHat (t + 2) - xHat (t + 1)‖ + gap t / δ) :=
      (hCx (y (t + 1)) (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1))).trans
        (mul_le_mul_of_nonneg_left (add_le_add
          ((sum_le_sum fun i₁ hi₁ ↦ sum_le_sum fun i₂ hi₂ ↦
              hpayoff_x_step t i₁ hi₁ i₂ hi₂).trans_eq (by
            simp only [sum_const, nsmul_eq_mul, sSI]; ring))
          (hoff_y_le_gap t)) hCx_pos.le)
    have hgap_bdd : gap t ≤ 4 * ‖bilinearOfMatrix A‖ := by
      have hbl : ∀ u ∈ simplex I, ∀ v ∈ simplex J,
          |Game.matrixPayoff A u v| ≤ ‖bilinearOfMatrix A‖ := fun u hu v hv ↦ by
        have h1 := (bilinearOfMatrix A u).le_opNorm v
        have h2 := (bilinearOfMatrix A).le_opNorm u
        rw [Real.norm_eq_abs, bilinearOfMatrix_apply] at h1
        calc |Game.matrixPayoff A u v|
            ≤ ‖bilinearOfMatrix A u‖ * ‖v‖ := h1
          _ ≤ (‖bilinearOfMatrix A‖ * ‖u‖) * 1 :=
              mul_le_mul h2 (simplex_norm_le_one hv) (norm_nonneg v) (by positivity)
          _ ≤ ‖bilinearOfMatrix A‖ := by
              rw [mul_one]
              exact (mul_le_mul_of_nonneg_left (simplex_norm_le_one hu) (norm_nonneg _)).trans_eq
                (mul_one _)
      have h1 :=
        (abs_le.mp (hbl (x (t + 1)) (omwuX_mem_simplex A y₀₁ y₀₂ η (t + 1)) yStar hyStar)).2
      have h2 :=
        (abs_le.mp (hbl xStar hxStar (y (t + 1)) (omwuY_mem_simplex A y₀₁ y₀₂ η (t + 1)))).1
      have hB : 0 ≤ ‖bilinearOfMatrix A‖ := norm_nonneg _
      change Game.matrixPayoff A (x (t + 1)) yStar - Game.matrixPayoff A xStar (y (t + 1)) ≤
        4 * ‖bilinearOfMatrix A‖
      linarith
    have hgap_sq : (gap t / δ) ^ 2 ≤ (4 * ‖bilinearOfMatrix A‖ / δ ^ 2) * gap t := by
      have hnn := hgap_nn t
      calc (gap t / δ) ^ 2 = gap t ^ 2 / δ ^ 2 := by ring
        _ ≤ (4 * ‖bilinearOfMatrix A‖ * gap t) / δ ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg δ)
        _ = (4 * ‖bilinearOfMatrix A‖ / δ ^ 2) * gap t := by ring
    have hx_sq : ‖x (t + 1) - xStar‖ ^ 2 ≤
        2 * Cy ^ 2 * (sSJ ^ 2 * (2 / (η * ε₀))) ^ 2 * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 +
        2 * Cy ^ 2 * (4 * ‖bilinearOfMatrix A‖ / δ ^ 2) * gap t := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_err 2
      rw [mul_pow] at hsq
      have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      have htri : (sSJ ^ 2 * (2 / (η * ε₀)) * ‖yHat (t + 2) - yHat (t + 1)‖ + gap t / δ) ^ 2 ≤
          2 * (sSJ ^ 2 * (2 / (η * ε₀))) ^ 2 * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 +
          2 * (gap t / δ) ^ 2 :=
        (hsq_add _ _).trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left htri (sq_nonneg Cy)
      have hg := mul_le_mul_of_nonneg_left hgap_sq (show 0 ≤ 2 * Cy ^ 2 by positivity)
      linarith
    have hy_sq : ‖y (t + 1) - yStar‖ ^ 2 ≤
        2 * Cx ^ 2 * (sSI ^ 2 * (2 / (η * ε₀))) ^ 2 * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 +
        2 * Cx ^ 2 * (4 * ‖bilinearOfMatrix A‖ / δ ^ 2) * gap t := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hy_err 2
      rw [mul_pow] at hsq
      have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      have htri : (sSI ^ 2 * (2 / (η * ε₀)) * ‖xHat (t + 2) - xHat (t + 1)‖ + gap t / δ) ^ 2 ≤
          2 * (sSI ^ 2 * (2 / (η * ε₀))) ^ 2 * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 +
          2 * (gap t / δ) ^ 2 :=
        (hsq_add _ _).trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left htri (sq_nonneg Cx)
      have hg := mul_le_mul_of_nonneg_left hgap_sq (show 0 ≤ 2 * Cx ^ 2 by positivity)
      linarith
    have hkl_x : relativeEntropy xStar (xHat (t + 2)) ≤
        (1 / ε₀) * (sSI * (2 * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 + 2 * ‖x (t + 1) - xStar‖ ^ 2)) +
        K_ratio * (gap t / δ) := by
      have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      have hterm1 : ∑ i ∈ SI, (xHat (t + 2) i - xStar i) ^ 2 ≤
          sSI * (2 * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 + 2 * ‖x (t + 1) - xStar‖ ^ 2) := by
        have h1 : ∀ i ∈ SI, (xHat (t + 2) i - xStar i) ^ 2 ≤ ‖xHat (t + 2) - xStar‖ ^ 2 :=
          fun i _ ↦ by
            have h := norm_le_pi_norm (xHat (t + 2) - xStar) i
            rw [Pi.sub_apply, Real.norm_eq_abs] at h
            rw [← sq_abs (xHat (t + 2) i - xStar i)]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have htri : ‖xHat (t + 2) - xStar‖ ^ 2 ≤
            2 * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 + 2 * ‖x (t + 1) - xStar‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [sub_add_sub_cancel] using
              norm_add_le (xHat (t + 2) - x (t + 1)) (x (t + 1) - xStar)) 2).trans
            (hsq_add _ _)
        calc ∑ i ∈ SI, (xHat (t + 2) i - xStar i) ^ 2
            ≤ ∑ _i ∈ SI, ‖xHat (t + 2) - xStar‖ ^ 2 := sum_le_sum h1
          _ = sSI * ‖xHat (t + 2) - xStar‖ ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ sSI * (2 * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 + 2 * ‖x (t + 1) - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
      have hterm2 : ∑ i ∈ offI, xHat (t + 2) i ≤ K_ratio * (gap t / δ) :=
        ((sum_le_sum fun i _ ↦ hxHat_ratio t i).trans_eq (mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left (hoff_x_le_gap t) (Real.exp_pos _).le)
      exact (relativeEntropy_le_inv_eps_supp_sq_add_offSupp hxStar
        (omwuXHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 2)) hε₀_pos (hxHat_lo (t + 1))).trans
        (add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hterm2)
    have hkl_y : relativeEntropy yStar (yHat (t + 2)) ≤
        (1 / ε₀) * (sSJ * (2 * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 + 2 * ‖y (t + 1) - yStar‖ ^ 2)) +
        K_ratio * (gap t / δ) := by
      have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      have hterm1 : ∑ j ∈ SJ, (yHat (t + 2) j - yStar j) ^ 2 ≤
          sSJ * (2 * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 + 2 * ‖y (t + 1) - yStar‖ ^ 2) := by
        have h1 : ∀ j ∈ SJ, (yHat (t + 2) j - yStar j) ^ 2 ≤ ‖yHat (t + 2) - yStar‖ ^ 2 :=
          fun j _ ↦ by
            have h := norm_le_pi_norm (yHat (t + 2) - yStar) j
            rw [Pi.sub_apply, Real.norm_eq_abs] at h
            rw [← sq_abs (yHat (t + 2) j - yStar j)]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have htri : ‖yHat (t + 2) - yStar‖ ^ 2 ≤
            2 * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 + 2 * ‖y (t + 1) - yStar‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [sub_add_sub_cancel] using
              norm_add_le (yHat (t + 2) - y (t + 1)) (y (t + 1) - yStar)) 2).trans
            (hsq_add _ _)
        calc ∑ j ∈ SJ, (yHat (t + 2) j - yStar j) ^ 2
            ≤ ∑ _j ∈ SJ, ‖yHat (t + 2) - yStar‖ ^ 2 := sum_le_sum h1
          _ = sSJ * ‖yHat (t + 2) - yStar‖ ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ sSJ * (2 * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 + 2 * ‖y (t + 1) - yStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
      have hterm2 : ∑ j ∈ offJ, yHat (t + 2) j ≤ K_ratio * (gap t / δ) :=
        ((sum_le_sum fun j _ ↦ hyHat_ratio t j).trans_eq (mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left (hoff_y_le_gap t) (Real.exp_pos _).le)
      exact (relativeEntropy_le_inv_eps_supp_sq_add_offSupp hyStar
        (omwuYHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 2)) hε₀_pos (hyHat_lo (t + 1))).trans
        (add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hterm2)
    have hΨ_le_D : Ψ (t + 1) ≤ C_fin * D t := by
      have hkl_sum : Ψ (t + 1) ≤ a_step * (d1 t + d2 t) + a_gap * gap t := by
        rw [show Ψ (t + 1) = relativeEntropy xStar (xHat (t + 2)) +
          relativeEntropy yStar (yHat (t + 2)) + (1 / 8 : ℝ) * d2 t from
          omwuPotential_eq_kl A hxStar hyStar y₀₁ y₀₂ η (t + 1)]
        have hx_d2 : ‖xHat (t + 2) - x (t + 1)‖ ^ 2 ≤ d2 t := by
          dsimp [d2]; linarith [sq_nonneg ‖yHat (t + 2) - y (t + 1)‖]
        have hy_d2 : ‖yHat (t + 2) - y (t + 1)‖ ^ 2 ≤ d2 t := by
          dsimp [d2]; linarith [sq_nonneg ‖xHat (t + 2) - x (t + 1)‖]
        have hy_h : ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 ≤ 2 * (d1 t + d2 t) := by
          linarith [hstep_sq, sq_nonneg ‖xHat (t + 2) - xHat (t + 1)‖]
        have hx_h : ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 ≤ 2 * (d1 t + d2 t) := by
          linarith [hstep_sq, sq_nonneg ‖yHat (t + 2) - yHat (t + 1)‖]
        set cSI : ℝ := sSI / ε₀
        set cSJ : ℝ := sSJ / ε₀
        set pY : ℝ := 2 * Cy ^ 2 * (sSJ ^ 2 * (2 / (η * ε₀))) ^ 2
        set pX : ℝ := 2 * Cx ^ 2 * (sSI ^ 2 * (2 / (η * ε₀))) ^ 2
        set gY : ℝ := 2 * Cy ^ 2 * (4 * ‖bilinearOfMatrix A‖ / δ ^ 2)
        set gX : ℝ := 2 * Cx ^ 2 * (4 * ‖bilinearOfMatrix A‖ / δ ^ 2)
        have hkl_x' : relativeEntropy xStar (xHat (t + 2)) ≤
            2 * cSI * d2 t + 2 * cSI * pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 +
            (K_ratio / δ + 2 * cSI * gY) * gap t := by
          have h1 : (1 / ε₀) * (sSI * (2 * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 +
              2 * ‖x (t + 1) - xStar‖ ^ 2)) ≤
              2 * cSI * (d2 t + pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 + gY * gap t) := by
            have hsum := add_le_add hx_d2 hx_sq
            have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * cSI)
            calc (1 / ε₀) * (sSI * (2 * ‖xHat (t + 2) - x (t + 1)‖ ^ 2 +
                    2 * ‖x (t + 1) - xStar‖ ^ 2))
                = 2 * cSI * (‖xHat (t + 2) - x (t + 1)‖ ^ 2 + ‖x (t + 1) - xStar‖ ^ 2) := by
                  dsimp [cSI]; ring
              _ ≤ 2 * cSI * (d2 t + (pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 + gY * gap t)) := hmul
              _ = 2 * cSI * (d2 t + pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 + gY * gap t) := by ring
          calc relativeEntropy xStar (xHat (t + 2))
              ≤ _ := hkl_x
            _ ≤ 2 * cSI * (d2 t + pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 + gY * gap t) +
                K_ratio * (gap t / δ) := add_le_add h1 le_rfl
            _ = _ := by ring
        have hkl_y' : relativeEntropy yStar (yHat (t + 2)) ≤
            2 * cSJ * d2 t + 2 * cSJ * pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 +
            (K_ratio / δ + 2 * cSJ * gX) * gap t := by
          have h1 : (1 / ε₀) * (sSJ * (2 * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 +
              2 * ‖y (t + 1) - yStar‖ ^ 2)) ≤
              2 * cSJ * (d2 t + pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 + gX * gap t) := by
            have hsum := add_le_add hy_d2 hy_sq
            have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * cSJ)
            calc (1 / ε₀) * (sSJ * (2 * ‖yHat (t + 2) - y (t + 1)‖ ^ 2 +
                    2 * ‖y (t + 1) - yStar‖ ^ 2))
                = 2 * cSJ * (‖yHat (t + 2) - y (t + 1)‖ ^ 2 + ‖y (t + 1) - yStar‖ ^ 2) := by
                  dsimp [cSJ]; ring
              _ ≤ 2 * cSJ * (d2 t + (pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 + gX * gap t)) := hmul
              _ = 2 * cSJ * (d2 t + pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 + gX * gap t) := by ring
          calc relativeEntropy yStar (yHat (t + 2))
              ≤ _ := hkl_y
            _ ≤ 2 * cSJ * (d2 t + pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 + gX * gap t) +
                K_ratio * (gap t / δ) := add_le_add h1 le_rfl
            _ = _ := by ring
        have hm1 : 2 * cSI * pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 ≤
            4 * cSI * pY * (d1 t + d2 t) := by
          have := mul_le_mul_of_nonneg_left hy_h (show 0 ≤ 2 * cSI * pY by positivity)
          linarith
        have hm2 : 2 * cSJ * pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 ≤
            4 * cSJ * pX * (d1 t + d2 t) := by
          have := mul_le_mul_of_nonneg_left hx_h (show 0 ≤ 2 * cSJ * pX by positivity)
          linarith
        have hd1_nn : 0 ≤ d1 t := by dsimp [d1]; positivity
        have hdrop : 0 ≤ (1 / 8 + 2 * cSI + 2 * cSJ) * d1 t :=
          mul_nonneg (by positivity) hd1_nn
        have heq_step : a_step = 1 / 8 + 2 * cSI + 2 * cSJ + 4 * cSI * pY + 4 * cSJ * pX := by
          dsimp only [a_step, cSI, cSJ, pY, pX]
        have heq_gap : a_gap = 2 * K_ratio / δ + 2 * cSI * gY + 2 * cSJ * gX := by
          dsimp only [a_gap, cSI, cSJ, gY, gX]
        calc relativeEntropy xStar (xHat (t + 2)) + relativeEntropy yStar (yHat (t + 2)) +
              (1 / 8 : ℝ) * d2 t
            ≤ (2 * cSI * d2 t + 2 * cSI * pY * ‖yHat (t + 2) - yHat (t + 1)‖ ^ 2 +
                (K_ratio / δ + 2 * cSI * gY) * gap t) +
              (2 * cSJ * d2 t + 2 * cSJ * pX * ‖xHat (t + 2) - xHat (t + 1)‖ ^ 2 +
                (K_ratio / δ + 2 * cSJ * gX) * gap t) + (1 / 8 : ℝ) * d2 t :=
              add_le_add (add_le_add hkl_x' hkl_y') le_rfl
          _ ≤ (2 * cSI * d2 t + 4 * cSI * pY * (d1 t + d2 t) +
                (K_ratio / δ + 2 * cSI * gY) * gap t) +
              (2 * cSJ * d2 t + 4 * cSJ * pX * (d1 t + d2 t) +
                (K_ratio / δ + 2 * cSJ * gX) * gap t) + (1 / 8 : ℝ) * d2 t :=
              add_le_add (add_le_add (add_le_add (add_le_add le_rfl hm1) le_rfl)
                (add_le_add (add_le_add le_rfl hm2) le_rfl)) le_rfl
          _ = (1 / 8 + 2 * cSI + 2 * cSJ) * d2 t +
                (4 * cSI * pY + 4 * cSJ * pX) * (d1 t + d2 t) + a_gap * gap t := by
              rw [heq_gap]; ring
          _ ≤ (1 / 8 + 2 * cSI + 2 * cSJ) * (d1 t + d2 t) +
                (4 * cSI * pY + 4 * cSJ * pX) * (d1 t + d2 t) + a_gap * gap t := by
              linarith [hdrop]
          _ = a_step * (d1 t + d2 t) + a_gap * gap t := by
              rw [heq_step]; ring
      have hD_lo : (1 / 16 : ℝ) * (d1 t + d2 t) + η * gap t ≤ D t := by
        change (1 / 16 : ℝ) * (d1 t + d2 t) + η * gap t ≤
          (1 / 8 : ℝ) * d1 t + (1 / 16 : ℝ) * d2 t + η * gap t
        have hd1_nn : 0 ≤ d1 t := by dsimp [d1]; positivity
        linarith
      have h1 : a_step * (d1 t + d2 t) ≤ C_fin * ((1 / 16 : ℝ) * (d1 t + d2 t)) := by
        have hC1 : a_step ≤ C_fin * (1 / 16 : ℝ) := by
          have := le_max_left (16 * a_step) (a_gap / η)
          linarith
        have hd_nn : 0 ≤ d1 t + d2 t := by dsimp [d1, d2]; positivity
        calc a_step * (d1 t + d2 t) ≤ (C_fin * (1 / 16 : ℝ)) * (d1 t + d2 t) :=
              mul_le_mul_of_nonneg_right hC1 hd_nn
          _ = C_fin * ((1 / 16 : ℝ) * (d1 t + d2 t)) := by ring
      have h2 : a_gap * gap t ≤ C_fin * (η * gap t) := by
        have hC2 : a_gap ≤ C_fin * η := (div_le_iff₀ hη).mp (le_max_right (16 * a_step) (a_gap / η))
        calc a_gap * gap t ≤ (C_fin * η) * gap t :=
              mul_le_mul_of_nonneg_right hC2 (hgap_nn t)
          _ = C_fin * (η * gap t) := by ring
      exact hkl_sum.trans ((add_le_add h1 h2).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hD_lo hC_fin_pos.le))
    have hmul : (C_fin + 1) * Ψ (t + 1) ≤ C_fin * Ψ t := by
      have hsub := mul_le_mul_of_nonneg_left (hdec t) hC_fin_pos.le
      rw [mul_sub] at hsub
      calc (C_fin + 1) * Ψ (t + 1) = C_fin * Ψ (t + 1) + Ψ (t + 1) := by ring
        _ ≤ C_fin * Ψ (t + 1) + C_fin * D t := add_le_add le_rfl hΨ_le_D
        _ ≤ C_fin * Ψ t := by linarith [hsub]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < C_fin + 1)]
    rwa [mul_comm] at hmul
  set ρ : ℝ := 1 / (C_fin + 1)
  have hρ_pos : 0 < ρ := div_pos one_pos (by positivity)
  have hρ_lt1 : ρ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1mρ : 1 - ρ = C_fin / (C_fin + 1) := by
    dsimp [ρ]; field_simp [(by positivity : C_fin + 1 ≠ 0)]; ring
  have hΨ_geom : ∀ t : ℕ, Ψ t ≤ (1 - ρ) ^ t * Ψ 0 := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_assoc]
      exact (by rw [h1mρ]; exact hcontr t : Ψ (t + 1) ≤ (1 - ρ) * Ψ t).trans
        (mul_le_mul_of_nonneg_left ih (by linarith))
  have hKL_geom : ∀ t : ℕ,
      relativeEntropy xStar (xHat (t + 1)) + relativeEntropy yStar (yHat (t + 1)) ≤
        (1 - ρ) ^ t * Ψ 0 := fun t ↦ by
    have h := hΨ_geom t
    rw [show Ψ t = relativeEntropy xStar (xHat (t + 1)) + relativeEntropy yStar (yHat (t + 1)) +
      (1 / 8 : ℝ) * (‖xHat (t + 1) - x t‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2) from
      omwuPotential_eq_kl A hxStar hyStar y₀₁ y₀₂ η t] at h
    have hdnn : 0 ≤ (1 / 8 : ℝ) * (‖xHat (t + 1) - x t‖ ^ 2 + ‖yHat (t + 1) - y t‖ ^ 2) := by
      positivity
    linarith
  have hgeom_zero : Tendsto (fun t : ℕ ↦ (1 - ρ) ^ t * Ψ 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const (Ψ 0)
  have hd1_zero : Tendsto d1 atTop (𝓝 0) :=
    ((omwu_bilinear_summable_gap_and_suboptimal A hxStar hyStar hsad hη hstep y₀₁ y₀₂).2.1
      ).tendsto_atTop_zero
  have hrad_zero : Tendsto (fun t ↦ Real.sqrt (d1 t) + 2 * Real.sqrt ((1 - ρ) ^ t * Ψ 0))
      atTop (𝓝 0) := by
    simpa using hd1_zero.sqrt.add (hgeom_zero.sqrt.const_mul 2)
  refine ⟨ρ, hρ_pos, hρ_lt1, hKL_geom, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrad_zero
    have htri : ‖x (t + 1) - xStar‖ ≤ ‖x (t + 1) - xHat (t + 1)‖ + ‖xHat (t + 1) - xStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x (t + 1) - xHat (t + 1)) (xHat (t + 1) - xStar)
    have h1 : ‖x (t + 1) - xHat (t + 1)‖ ≤ Real.sqrt (d1 t) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by dsimp [d1]; linarith [sq_nonneg ‖y (t + 1) - yHat (t + 1)‖])
    have h2 : ‖xHat (t + 1) - xStar‖ ≤ 2 * Real.sqrt ((1 - ρ) ^ t * Ψ 0) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        have hp := sq_sub_le_four_mul_relativeEntropy hxStar
          (omwuXHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1)) i
        have hynn := relativeEntropy_nonneg_of_mem hyStar
          (omwuYHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1))
        have hsq : (xStar i - xHat (t + 1) i) ^ 2 ≤ (2 * Real.sqrt ((1 - ρ) ^ t * Ψ 0)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by have := hΨ_nn 0; positivity)]
          linarith [hKL_geom t]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    exact htri.trans (add_le_add h1 h2)
  · rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrad_zero
    have htri : ‖y (t + 1) - yStar‖ ≤ ‖y (t + 1) - yHat (t + 1)‖ + ‖yHat (t + 1) - yStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y (t + 1) - yHat (t + 1)) (yHat (t + 1) - yStar)
    have h1 : ‖y (t + 1) - yHat (t + 1)‖ ≤ Real.sqrt (d1 t) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by dsimp [d1]; linarith [sq_nonneg ‖x (t + 1) - xHat (t + 1)‖])
    have h2 : ‖yHat (t + 1) - yStar‖ ≤ 2 * Real.sqrt ((1 - ρ) ^ t * Ψ 0) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        have hp := sq_sub_le_four_mul_relativeEntropy hyStar
          (omwuYHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1)) j
        have hxnn := relativeEntropy_nonneg_of_mem hxStar
          (omwuXHat_mem_positiveSimplex A y₀₁ y₀₂ η (t + 1))
        have hsq : (yStar j - yHat (t + 1) j) ^ 2 ≤ (2 * Real.sqrt ((1 - ρ) ^ t * Ψ 0)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by have := hΨ_nn 0; positivity)]
          linarith [hKL_geom t]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    exact htri.trans (add_le_add h1 h2)

end OMWUMatrix

attribute [nolint provenance taxonomy]
  exact_mirror_optimistic_three_point optimisticBilinearPotential_nonneg bilinearOfMatrix_apply
  omwuX_mem_simplex omwuY_mem_simplex omwuXHat_mem_positiveSimplex omwuYHat_mem_positiveSimplex
  omwuPotential_eq_kl omwu_kl_potential_descent pos_on_supp_of_relativeEntropy_le
  relativeEntropy_le_inv_eps_supp_sq_add_offSupp exists_support_error_bound_eq

end OptimizationDynamics.Game
