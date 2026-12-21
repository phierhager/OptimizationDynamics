/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.Entropy

/-!
# General FTRL, Optimistic FTRL, and Dual Averaging Definitions

Helper predicates, recursive trajectories, and regularizer properties supporting the general FTRL,
optimistic FTRL, and anytime dual averaging convergence results in
`OptimizationDynamics.Convergence.Game.GeneralFTRL`:

1. `IsQuadraticFenchelCoupling`: quadratic lower bound on `MirrorMapOn.fenchelCoupling`,
   implying Lipschitz continuity of the choice map `M.choice`.
2. `anytimeDualAveraging`: Nesterov–Xiao dual averaging with time-varying step sizes `η : ℕ → ℝ`.
3. `optimisticBilinearPlay`: constructive two-player simultaneous optimistic FTRL self-play on a
   bilinear zero-sum game with previous-gradient optimism.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

namespace Game

section MirrorMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A mirror map has *`c`-quadratic Fenchel coupling* on `K` if
`c * ‖p - M.choice y‖^2 ≤ M.fenchelCoupling p y` for all `p ∈ K` and `y : StrongDual ℝ E`.
This corresponds to `(2 * c)`-strong convexity of the regularizer with respect to `‖·‖`. -/
def IsQuadraticFenchelCoupling (M : MirrorMapOn E K) (c : ℝ) : Prop :=
  ∀ ⦃p : E⦄, p ∈ K → ∀ y : StrongDual ℝ E, c * ‖p - M.choice y‖ ^ 2 ≤ M.fenchelCoupling p y

lemma fenchelCoupling_symm_eq (M : MirrorMapOn E K) (y₁ y₂ : StrongDual ℝ E) :
    M.fenchelCoupling (M.choice y₁) y₂ + M.fenchelCoupling (M.choice y₂) y₁ =
      (y₁ - y₂) (M.choice y₁ - M.choice y₂) := by
  simp only [MirrorMapOn.fenchelCoupling, MirrorMapOn.conjugate, sub_apply, map_sub]
  ring

lemma fenchelCoupling_le_of_isQuadratic {M : MirrorMapOn E K} {c : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (y₁ y₂ : StrongDual ℝ E) :
    M.fenchelCoupling (M.choice y₁) y₂ ≤ ‖y₁ - y₂‖ ^ 2 / (4 * c) := by
  let q₁ := M.choice y₁
  let q₂ := M.choice y₂
  have h1 : c * ‖q₁ - q₂‖ ^ 2 ≤ M.fenchelCoupling q₁ y₂ := hM (M.choice_mem y₁) y₂
  have h2 : c * ‖q₂ - q₁‖ ^ 2 ≤ M.fenchelCoupling q₂ y₁ := hM (M.choice_mem y₂) y₁
  have hsym : M.fenchelCoupling q₁ y₂ + M.fenchelCoupling q₂ y₁ = (y₁ - y₂) (q₁ - q₂) :=
    fenchelCoupling_symm_eq M y₁ y₂
  have hop : (y₁ - y₂) (q₁ - q₂) ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖ :=
    (le_abs_self _).trans ((y₁ - y₂).le_opNorm (q₁ - q₂))
  have hnorm : ‖q₂ - q₁‖ = ‖q₁ - q₂‖ := norm_sub_rev q₂ q₁
  have hsq : c * ‖q₁ - q₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖ - M.fenchelCoupling q₁ y₂ := by
    rw [hnorm] at h2
    linarith
  have hle : M.fenchelCoupling q₁ y₂ ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖ - c * ‖q₁ - q₂‖ ^ 2 := by linarith
  have hquad : ‖y₁ - y₂‖ * ‖q₁ - q₂‖ - c * ‖q₁ - q₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * ‖q₁ - q₂‖ - ‖y₁ - y₂‖)]
  exact hle.trans hquad

lemma norm_choice_sub_le_of_isQuadratic {M : MirrorMapOn E K} {c : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (y₁ y₂ : StrongDual ℝ E) :
    ‖M.choice y₁ - M.choice y₂‖ ≤ ‖y₁ - y₂‖ / (2 * c) := by
  let q₁ := M.choice y₁
  let q₂ := M.choice y₂
  have h1 : c * ‖q₁ - q₂‖ ^ 2 ≤ M.fenchelCoupling q₁ y₂ := hM (M.choice_mem y₁) y₂
  have h2 : c * ‖q₂ - q₁‖ ^ 2 ≤ M.fenchelCoupling q₂ y₁ := hM (M.choice_mem y₂) y₁
  have hsym : M.fenchelCoupling q₁ y₂ + M.fenchelCoupling q₂ y₁ = (y₁ - y₂) (q₁ - q₂) :=
    fenchelCoupling_symm_eq M y₁ y₂
  have hop : (y₁ - y₂) (q₁ - q₂) ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖ :=
    (le_abs_self _).trans ((y₁ - y₂).le_opNorm (q₁ - q₂))
  have hnorm : ‖q₂ - q₁‖ = ‖q₁ - q₂‖ := norm_sub_rev q₂ q₁
  have h2c : 2 * c * ‖q₁ - q₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖ := by
    rw [hnorm] at h2
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (q₁ - q₂)) with h0 | hpos
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ (by positivity)]
    have hdiv : ‖M.choice y₁ - M.choice y₂‖ * (2 * c) * ‖q₁ - q₂‖ ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖ := by
      change ‖q₁ - q₂‖ * (2 * c) * ‖q₁ - q₂‖ ≤ ‖y₁ - y₂‖ * ‖q₁ - q₂‖
      linarith [h2c, show ‖q₁ - q₂‖ * (2 * c) * ‖q₁ - q₂‖ = 2 * c * ‖q₁ - q₂‖ ^ 2 by ring]
    exact le_of_mul_le_mul_right hdiv hpos

end MirrorMap

section Entropy

lemma isQuadraticFenchelCoupling_entropyMirrorMap (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    IsQuadraticFenchelCoupling (entropyMirrorMap ι) (1 / 4) := by
  intro p hp y
  rw [entropyMirrorMap_fenchelCoupling hp]
  set q := (entropyMirrorMap ι).choice y
  have hq : q ∈ positiveSimplex ι := softmax_mem_positiveSimplex (simplexScore y)
  have hrel : 0 ≤ relativeEntropy p q :=
    relativeEntropy_nonneg_of_mem hp (softmax_mem_positiveSimplex (simplexScore y))
  have hpi : ‖p - q‖ ≤ 2 * Real.sqrt (relativeEntropy p q) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hsq : (p i - q i) ^ 2 ≤ 4 * relativeEntropy p q :=
      sq_sub_le_four_mul_relativeEntropy hp hq i
    have hsq2 : ‖(p - q) i‖ ^ 2 ≤ (2 * Real.sqrt (relativeEntropy p q)) ^ 2 := by
      rw [Pi.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hrel]
      linarith
    exact abs_le_of_sq_le_sq' hsq2 (by positivity) |>.2
  have hsq : ‖p - q‖ ^ 2 ≤ (2 * Real.sqrt (relativeEntropy p q)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpi 2
  rw [mul_pow, Real.sq_sqrt hrel] at hsq
  linarith

lemma entropyMirrorMap_fenchelCoupling_zero_le (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {p : ι → ℝ} (hp : p ∈ simplex ι) :
    (entropyMirrorMap ι).fenchelCoupling p 0 ≤ Real.log (Fintype.card ι) := by
  rw [MirrorMapOn.fenchelCoupling, entropyMirrorMap_conjugate, map_zero, zero_apply, sub_zero]
  have hneg : (entropyMirrorMap ι).regularizer p ≤ 0 := by
    change negEntropy p ≤ 0
    unfold negEntropy
    apply Finset.sum_nonpos
    intro i _
    rcases eq_or_lt_of_le (hp.1 i) with hi0 | hipos
    · simp [← hi0]
    · have hi1 : p i ≤ 1 := by
        calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
          _ = 1 := hp.2
      exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (Real.log_nonpos (hp.1 i) hi1)
  have hcard : logSumExp (0 : ι → ℝ) = Real.log (Fintype.card ι) := by
    simp [logSumExp]
  linarith

end Entropy

section DualAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Anytime dual averaging iterates with time-varying step sizes `η : ℕ → ℝ` and initial
score `0`: `x n = M.choice (η n • dualAveragingScore 0 g n)`. -/
noncomputable def anytimeDualAveraging (M : MirrorMapOn E K) (η : ℕ → ℝ)
    (g : ℕ → StrongDual ℝ E) (n : ℕ) : E :=
  M.choice (η n • dualAveragingScore 0 g n)

lemma anytimeDualAveraging_mem (M : MirrorMapOn E K) (η : ℕ → ℝ)
    (g : ℕ → StrongDual ℝ E) (n : ℕ) :
    anytimeDualAveraging M η g n ∈ K :=
  M.choice_mem _

lemma anytimeDualAveraging_const_eq_linearizedFTRL (M : MirrorMapOn E K) (c : ℝ)
    (g : ℕ → StrongDual ℝ E) (n : ℕ) :
    anytimeDualAveraging M (fun _ ↦ c) g n = linearizedFTRL M 0 (fun k ↦ c • g k) n := by
  unfold anytimeDualAveraging linearizedFTRL
  congr 1
  simp only [dualAveragingScore, zero_sub, smul_neg, Finset.smul_sum]

end DualAveraging

section OptimisticBilinear

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}

/-- State for simultaneous optimistic FTRL self-play on a bilinear zero-sum game `(x, y) ↦ B x y`:
cumulative dual scores `(S₁, S₂)` and previous gradient predictions `(m₁, m₂)`. -/
structure OptimisticBilinearState (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] where
  /-- Cumulative dual score for Player 1. -/
  score₁ : StrongDual ℝ E₁
  /-- Cumulative dual score for Player 2. -/
  score₂ : StrongDual ℝ E₂
  /-- Optimistic gradient prediction for Player 1. -/
  pred₁ : StrongDual ℝ E₁
  /-- Optimistic gradient prediction for Player 2. -/
  pred₂ : StrongDual ℝ E₂

/-- Constructive trajectory of simultaneous optimistic FTRL self-play with constant step size `η`
and previous-gradient predictions (`m 0 = 0`, `m (t + 1) = g t`). -/
noncomputable def optimisticBilinearState (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ) :
    ℕ → OptimisticBilinearState E₁ E₂
  | 0 => ⟨y₀₁, y₀₂, 0, 0⟩
  | n + 1 =>
    let st := optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η n
    let x := M₁.choice (st.score₁ - η • st.pred₁)
    let y := M₂.choice (st.score₂ - η • st.pred₂)
    let g₁ := B.flip y
    let g₂ := -(B x)
    ⟨st.score₁ - η • g₁, st.score₂ - η • g₂, g₁, g₂⟩

/-- Player 1 iterate in simultaneous optimistic FTRL bilinear self-play. -/
noncomputable def optimisticBilinearX (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) : E₁ :=
  let st := optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η n
  M₁.choice (st.score₁ - η • st.pred₁)

/-- Player 2 iterate in simultaneous optimistic FTRL bilinear self-play. -/
noncomputable def optimisticBilinearY (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) : E₂ :=
  let st := optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η n
  M₂.choice (st.score₂ - η • st.pred₂)

lemma optimisticBilinearX_mem (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) :
    optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η n ∈ K₁ :=
  M₁.choice_mem _

lemma optimisticBilinearY_mem (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) :
    optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η n ∈ K₂ :=
  M₂.choice_mem _

private lemma optimisticBilinearState_score_eq (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) :
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η n).score₁ =
      dualAveragingScore y₀₁
        (fun k ↦ η • B.flip (optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η k)) n ∧
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η n).score₂ =
      dualAveragingScore y₀₂
        (fun k ↦ η • (-(B (optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η k)))) n := by
  induction n with
  | zero => simp [optimisticBilinearState, dualAveragingScore_zero]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · change (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η k).score₁ -
          η • B.flip (optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η k) = _
      rw [h1, dualAveragingScore_succ]
    · change (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η k).score₂ -
          η • (-(B (optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η k))) = _
      rw [h2, dualAveragingScore_succ]

private lemma optimisticBilinearState_pred_zero (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ) :
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η 0).pred₁ = 0 ∧
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η 0).pred₂ = 0 :=
  ⟨rfl, rfl⟩

private lemma optimisticBilinearState_pred_succ (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) :
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (n + 1)).pred₁ =
      B.flip (optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η n) ∧
    (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η (n + 1)).pred₂ =
      -(B (optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η n)) :=
  ⟨rfl, rfl⟩

lemma optimisticBilinearX_eq_optimisticFTRL (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) :
    optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η n =
      optimisticFTRL M₁ y₀₁
        (fun k ↦ η • B.flip (optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η k))
        (fun k ↦ η • (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η k).pred₁) n := by
  unfold optimisticBilinearX optimisticFTRL
  dsimp only
  rw [(optimisticBilinearState_score_eq M₁ M₂ B y₀₁ y₀₂ η n).1]

lemma optimisticBilinearY_eq_optimisticFTRL (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ)
    (n : ℕ) :
    optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η n =
      optimisticFTRL M₂ y₀₂
        (fun k ↦ η • (-(B (optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η k))))
        (fun k ↦ η • (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η k).pred₂) n := by
  unfold optimisticBilinearY optimisticFTRL
  dsimp only
  rw [(optimisticBilinearState_score_eq M₁ M₂ B y₀₁ y₀₂ η n).2]

lemma optimisticBilinearState_pred₁_eq (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ) :
    (fun k ↦ (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η k).pred₁) =
      fun k ↦ match k with
        | 0 => 0
        | k + 1 => B.flip (optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η k) := by
  funext k
  cases k with
  | zero => exact (optimisticBilinearState_pred_zero M₁ M₂ B y₀₁ y₀₂ η).1
  | succ k => exact (optimisticBilinearState_pred_succ M₁ M₂ B y₀₁ y₀₂ η k).1

lemma optimisticBilinearState_pred₂_eq (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂) (η : ℝ) :
    (fun k ↦ (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η k).pred₂) =
      fun k ↦ match k with
        | 0 => 0
        | k + 1 => -(B (optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η k)) := by
  funext k
  cases k with
  | zero => exact (optimisticBilinearState_pred_zero M₁ M₂ B y₀₁ y₀₂ η).2
  | succ k => exact (optimisticBilinearState_pred_succ M₁ M₂ B y₀₁ y₀₂ η k).2

end OptimisticBilinear

end Game

end OptimizationDynamics
