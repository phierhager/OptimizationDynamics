/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Dynamics.Splitting.ProximalGradient
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.PDHG
import OptimizationDynamics.Convergence.ProximalGradient.FISTA

/-!
# Adaptive, Extrapolated, Restarted, and Universal First-Order Methods

This module formalizes four convex optimization advances beyond fixed-stepsize
proximal gradient and PDHG:
1. Adaptive gradient descent without descent (Malitsky–Mishchenko 2020) and adaptive
   composite proximal gradient under local curvature checks.
2. Adaptive primal–dual hybrid gradient (Malitsky–Pock linesearch PDHG) achieving
   `O(1 / ∑ τ_k)` ergodic saddle-gap convergence without global `‖K‖`.
3. Chambolle–Dossal extrapolated FISTA (`t_k = (k + a) / a` with `a > 2`) yielding both
   `O(1 / k^2)` objective decrease and weighted gap summability, plus restarted FISTA
   achieving global linear convergence under strong convexity.
4. Nesterov's universal gradient method for `(M_ν, ν)` Hölder-smooth convex functions
   via the Hölder descent lemma and the inexact quadratic upper-model transformation.
-/

public section

open Filter Finset Set Topology Real
open scoped InnerProductSpace

namespace OptimizationDynamics

section AdaptiveProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adaptive gradient descent sequence `(x, lam)` without backtracking or global Lipschitz
constant (Malitsky–Mishchenko 2020). Here `x (k + 1) = x k - lam k • F (x k)` with positive
stepsizes bounded by `lam (k + 1) ^ 2 ≤ (1 + lam k / lam (k - 1)) * lam k ^ 2` and the local
secant curvature check `lam k * ‖F (x k) - F (x (k - 1))‖ ≤ (1 / 2) * ‖x k - x (k - 1)‖`. -/
def IsAdaptiveGDSeq (F : H → H) (x : ℕ → H) (lam : ℕ → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧
  (∀ k, x (k + 1) = x k - lam k • F (x k)) ∧
  (∀ k ≥ 1, lam (k + 1) ^ 2 ≤ (1 + lam k / lam (k - 1)) * lam k ^ 2) ∧
  (∀ k ≥ 1, lam k * ‖F (x k) - F (x (k - 1))‖ ≤ (1 / 2) * ‖x k - x (k - 1)‖)

/-- Weights for Malitsky–Mishchenko adaptive gradient descent ergodic averaging. -/
noncomputable def adaptiveGDWeight (lam : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k < N then
    lam k + lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
  else if k = N then
    lam N * (1 + lam N / lam (N - 1))
  else 0

private lemma adaptiveGDWeight_nonneg {F : H → H} {x : ℕ → H} {lam : ℕ → ℝ}
    (had : IsAdaptiveGDSeq F x lam) (N k : ℕ) :
    0 ≤ adaptiveGDWeight lam N k := by
  dsimp [adaptiveGDWeight]
  split_ifs with h0 hk hN
  · exact le_rfl
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
    have hlamk : 0 < lam k := had.1 k
    have hgrow := had.2.2.1 k hk1
    have hmul : lam (k + 1) * (lam (k + 1) / lam k) ≤
        lam k + lam k * (lam k / lam (k - 1)) := by
      rw [show lam (k + 1) * (lam (k + 1) / lam k) = lam (k + 1) ^ 2 / lam k by ring]
      rw [div_le_iff₀ hlamk]
      nlinarith only [hgrow, hlamk]
    linarith
  · have hpos1 : 0 ≤ lam N := (had.1 N).le
    have hpos2 : 0 ≤ lam N / lam (N - 1) := div_nonneg hpos1 (had.1 (N - 1)).le
    exact mul_nonneg hpos1 (by linarith)
  · exact le_rfl

private lemma adaptiveGDWeight_sum {lam : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, adaptiveGDWeight lam N k =
      (∑ k ∈ Finset.Icc 1 N, lam k) + lam 1 * (lam 1 / lam 0) := by
  have hrew : ∀ k ∈ Finset.Icc 1 N, adaptiveGDWeight lam N k =
      lam k + (if k < N then lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
        else lam N * (lam N / lam (N - 1))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk0 : k ≠ 0 := by omega
    dsimp [adaptiveGDWeight]
    simp only [hk0, ↓reduceIte]
    by_cases hlt : k < N
    · simp only [hlt, ↓reduceIte]; ring
    · have heq : k = N := by omega
      subst heq
      have hnot : ¬ k < k := lt_irrefl k
      simp only [hnot, ↓reduceIte]; ring
  rw [sum_congr rfl hrew, sum_add_distrib]
  have htail : ∑ k ∈ Finset.Icc 1 N,
      (if k < N then lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
        else lam N * (lam N / lam (N - 1))) = lam 1 * (lam 1 / lam 0) := by
    clear hrew
    induction N with
    | zero => omega
    | succ m ihm =>
      rcases eq_or_lt_of_le hN with hm0 | hm1
      · have hm : m = 0 := by omega
        subst hm; simp
      · have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, sum_insert hnot]
        have hm_le : 1 ≤ m := by omega
        have ih_val := ihm hm_le
        have hcongr : ∑ k ∈ Finset.Icc 1 m,
            (if k < m + 1 then
              lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
              else lam (m + 1) * (lam (m + 1) / lam m)) =
            (∑ k ∈ Finset.Icc 1 m,
              (if k < m then
                lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
                else lam m * (lam m / lam (m - 1)))) -
            lam (m + 1) * (lam (m + 1) / lam m) := by
          have hsub : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hm_not : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
          rw [hsub, sum_insert hm_not, sum_insert hm_not]
          have hltm : m < m + 1 := Nat.lt_succ_self m
          have hnotlt : ¬ m < m := lt_irrefl m
          simp only [hltm, hnotlt, ↓reduceIte]
          have hsub_eq : ∀ k ∈ Finset.Icc 1 (m - 1),
              (if k < m + 1 then
                lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
                else lam (m + 1) * (lam (m + 1) / lam m)) =
              (if k < m then
                lam k * (lam k / lam (k - 1)) - lam (k + 1) * (lam (k + 1) / lam k)
                else lam m * (lam m / lam (m - 1))) := by
            intro k hk
            have hk_lt : k < m := by
              have := (Finset.mem_Icc.mp hk).2
              omega
            simp only [hk_lt, hk_lt.trans (Nat.lt_succ_self m), ↓reduceIte]
          rw [sum_congr rfl hsub_eq]
          ring
        have hnot_last : ¬ m + 1 < m + 1 := lt_irrefl _
        simp only [hnot_last, ↓reduceIte, Nat.add_sub_cancel]
        rw [hcongr, ih_val]
        ring
  rw [htail]

private lemma adaptiveGD_one_step {f : H → ℝ} {F : H → H} {x : ℕ → H} {lam : ℕ → ℝ}
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (had : IsAdaptiveGDSeq F x lam) {xStar : H} {k : ℕ} (hk : 1 ≤ k) :
    ‖x (k + 1) - xStar‖ ^ 2 + (1 / 2) * ‖x (k + 1) - x k‖ ^ 2 +
        2 * lam k * (1 + lam k / lam (k - 1)) * (f (x k) - f xStar) ≤
      ‖x k - xStar‖ ^ 2 + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 +
        2 * lam k * (lam k / lam (k - 1)) * (f (x (k - 1)) - f xStar) := by
  have hlamk : 0 < lam k := had.1 k
  have hlamkm : 0 < lam (k - 1) := had.1 (k - 1)
  set θ := lam k / lam (k - 1)
  have hθ0 : 0 ≤ θ := div_nonneg hlamk.le hlamkm.le
  have hstepk : x k - x (k + 1) = lam k • F (x k) := by
    rw [had.2.1 k]; abel
  have hstepkm : x (k - 1) - x k = lam (k - 1) • F (x (k - 1)) := by
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [← hk_eq, had.2.1 (k - 1)]
    simp only [hk_eq]
    abel
  have hconv_star : ⟪F (x k), xStar - x k⟫_ℝ ≤ f xStar - f (x k) := by
    simpa only [innerSL_apply_apply] using
      hf.fderiv_apply_sub_le (mem_univ (x k)) (mem_univ xStar) (hF (x k))
  have hconv_prev : ⟪F (x k), x (k - 1) - x k⟫_ℝ ≤ f (x (k - 1)) - f (x k) := by
    simpa only [innerSL_apply_apply] using
      hf.fderiv_apply_sub_le (mem_univ (x k)) (mem_univ (x (k - 1))) (hF (x k))
  have hnorm_star : ‖x (k + 1) - xStar‖ ^ 2 =
      ‖x k - xStar‖ ^ 2 + 2 * ⟪x (k + 1) - x k, x k - xStar⟫_ℝ + ‖x (k + 1) - x k‖ ^ 2 := by
    rw [show x (k + 1) - xStar = (x (k + 1) - x k) + (x k - xStar) by abel, norm_add_sq_real]
    ring
  have hlin1 : 2 * ⟪x (k + 1) - x k, x k - xStar⟫_ℝ = 2 * lam k * ⟪F (x k), xStar - x k⟫_ℝ := by
    rw [show x (k + 1) - x k = -(lam k • F (x k)) by rw [had.2.1 k]; abel,
      inner_neg_left, real_inner_smul_left, ← neg_sub xStar (x k), inner_neg_right]
    ring
  have hcross1 : ‖x (k + 1) - x k‖ ^ 2 =
      lam k * ⟪F (x k) - F (x (k - 1)), x k - x (k + 1)⟫_ℝ +
        θ * ⟪x (k - 1) - x k, x k - x (k + 1)⟫_ℝ := by
    have hdiff : x k - x (k + 1) =
        lam k • (F (x k) - F (x (k - 1))) + θ • (x (k - 1) - x k) := by
      rw [hstepk, hstepkm, smul_smul, show θ * lam (k - 1) = lam k by
        dsimp [θ]; exact div_mul_cancel₀ _ hlamkm.ne']
      rw [smul_sub]
      abel
    calc ‖x (k + 1) - x k‖ ^ 2 = ‖x k - x (k + 1)‖ ^ 2 := by rw [norm_sub_rev]
      _ = ⟪x k - x (k + 1), x k - x (k + 1)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪lam k • (F (x k) - F (x (k - 1))) + θ • (x (k - 1) - x k), x k - x (k + 1)⟫_ℝ := by
          nth_rw 1 [hdiff]
      _ = lam k * ⟪F (x k) - F (x (k - 1)), x k - x (k + 1)⟫_ℝ +
            θ * ⟪x (k - 1) - x k, x k - x (k + 1)⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hprev_eq : θ * ⟪x (k - 1) - x k, x k - x (k + 1)⟫_ℝ =
      θ * lam k * ⟪F (x k), x (k - 1) - x k⟫_ℝ := by
    rw [hstepk, real_inner_smul_right, real_inner_comm]
    ring
  have hsec : 2 * lam k * ⟪F (x k) - F (x (k - 1)), x k - x (k + 1)⟫_ℝ ≤
      (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 + (1 / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    have hcs := real_inner_le_norm (F (x k) - F (x (k - 1))) (x k - x (k + 1))
    have hlip := had.2.2.2 k hk
    have h1 : 2 * lam k * ⟪F (x k) - F (x (k - 1)), x k - x (k + 1)⟫_ℝ ≤
        ‖x k - x (k - 1)‖ * ‖x k - x (k + 1)‖ := by
      have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * lam k)
      have hm2 := mul_le_mul_of_nonneg_right hlip (norm_nonneg (x k - x (k + 1)))
      linarith
    have h2 : ‖x k - x (k - 1)‖ * ‖x k - x (k + 1)‖ ≤
        (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 + (1 / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
      rw [norm_sub_rev (x (k + 1)) (x k)]
      nlinarith only [sq_nonneg (‖x k - x (k - 1)‖ - ‖x k - x (k + 1)‖)]
    linarith
  have hf1 := mul_le_mul_of_nonneg_left hconv_star (by positivity : 0 ≤ 2 * lam k)
  have hf2 := mul_le_mul_of_nonneg_left hconv_prev (by positivity : 0 ≤ 2 * θ * lam k)
  nlinarith only [hnorm_star, hlin1, hcross1, hprev_eq, hsec, hf1, hf2]

/-- **Adaptive gradient descent without descent** ([malitsky2020], Theorem 1).
Without line search or prior knowledge of the Lipschitz constant `L`, the weighted ergodic
average `xBar N` over steps `1 ≤ k ≤ N` achieves `O(1 / ∑_{k=1}^N lam k)` objective gap
against any minimizer `xStar`. -/
@[main_result, cite malitsky2020 "Theorem 1, O(1 / ∑ λ_k) ergodic convergence"
  (relation := exact),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := ergodic)
    (rate := "O(1 / sum of adaptive stepsizes)")]
theorem gradientDescent_ergodic_gap_le_adaptive {f : H → ℝ} {F : H → H} {x : ℕ → H} {lam : ℕ → ℝ}
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (had : IsAdaptiveGDSeq F x lam) {xStar : H} (_hmin : ∀ z, f xStar ≤ f z)
    {N : ℕ} (hN : 1 ≤ N) :
    let w := adaptiveGDWeight lam N
    let W := ∑ k ∈ Finset.Icc 1 N, w k
    let xBar := (W⁻¹) • ∑ k ∈ Finset.Icc 1 N, w k • x k
    0 < W ∧
      f xBar - f xStar ≤
        (‖x 1 - xStar‖ ^ 2 + (1 / 2) * ‖x 1 - x 0‖ ^ 2 +
          2 * lam 1 * (lam 1 / lam 0) * (f (x 0) - f xStar)) / (2 * W) := by
  dsimp only
  set w := adaptiveGDWeight lam N
  set W := ∑ k ∈ Finset.Icc 1 N, w k
  have hW_eq := adaptiveGDWeight_sum (lam := lam) hN
  have hW_pos : 0 < W := by
    have hlam_sum : 0 < ∑ k ∈ Finset.Icc 1 N, lam k := by
      refine Finset.sum_pos (fun k _ ↦ had.1 k) ?_
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    have htail : 0 ≤ lam 1 * (lam 1 / lam 0) :=
      mul_nonneg (had.1 1).le (div_nonneg (had.1 1).le (had.1 0).le)
    change ∑ k ∈ Finset.Icc 1 N, adaptiveGDWeight lam N k =
      (∑ k ∈ Finset.Icc 1 N, lam k) + lam 1 * (lam 1 / lam 0) at hW_eq
    linarith
  have hw_nn : ∀ k ∈ Finset.Icc 1 N, 0 ≤ w k := fun k _ ↦ adaptiveGDWeight_nonneg had N k
  have hw_sum_le :
      2 * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar) ≤
        ‖x 1 - xStar‖ ^ 2 + (1 / 2) * ‖x 1 - x 0‖ ^ 2 +
          2 * lam 1 * (lam 1 / lam 0) * (f (x 0) - f xStar) := by
    have htel : ∀ M : ℕ, 1 ≤ M →
        ‖x (M + 1) - xStar‖ ^ 2 + (1 / 2) * ‖x (M + 1) - x M‖ ^ 2 +
          2 * lam (M + 1) * (lam (M + 1) / lam M) * (f (x M) - f xStar) +
          2 * ∑ k ∈ Finset.Icc 1 M, adaptiveGDWeight lam M k * (f (x k) - f xStar) ≤
        ‖x 1 - xStar‖ ^ 2 + (1 / 2) * ‖x 1 - x 0‖ ^ 2 +
          2 * lam 1 * (lam 1 / lam 0) * (f (x 0) - f xStar) +
          2 * lam (M + 1) * (lam (M + 1) / lam M) * (f (x M) - f xStar) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le hM with hm0 | hm1
        · have hm : m = 0 := by omega
          subst hm
          have h1 := adaptiveGD_one_step hf hF had (xStar := xStar) (le_rfl : 1 ≤ 1)
          have hw1 : adaptiveGDWeight lam 1 1 = lam 1 * (1 + lam 1 / lam 0) := by
            simp [adaptiveGDWeight]
          simp only [Nat.zero_add, Finset.Icc_self, sum_singleton, hw1]
          linarith
        · have hm_le : 1 ≤ m := by omega
          have ih := ihm hm_le
          have hstep := adaptiveGD_one_step hf hF had (xStar := xStar) (show 1 ≤ m + 1 by omega)
          have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
          have hsplit_w :
              ∑ k ∈ Finset.Icc 1 (m + 1), adaptiveGDWeight lam (m + 1) k * (f (x k) - f xStar) =
                (∑ k ∈ Finset.Icc 1 m, adaptiveGDWeight lam m k * (f (x k) - f xStar)) +
                lam (m + 1) * (1 + lam (m + 1) / lam m) * (f (x (m + 1)) - f xStar) -
                lam (m + 1) * (lam (m + 1) / lam m) * (f (x m) - f xStar) := by
            rw [hsub, sum_insert hnot]
            have hlast : adaptiveGDWeight lam (m + 1) (m + 1) =
                lam (m + 1) * (1 + lam (m + 1) / lam m) := by
              simp [adaptiveGDWeight]
            have hprev :
                ∑ k ∈ Finset.Icc 1 m, adaptiveGDWeight lam (m + 1) k * (f (x k) - f xStar) =
                  ∑ k ∈ Finset.Icc 1 m, adaptiveGDWeight lam m k * (f (x k) - f xStar) -
                    lam (m + 1) * (lam (m + 1) / lam m) * (f (x m) - f xStar) := by
              have hsub2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by
                simp only [Finset.mem_Icc]; omega
              rw [hsub2, sum_insert hnot2, sum_insert hnot2]
              have hcongr_k : ∀ k ∈ Finset.Icc 1 (m - 1),
                  adaptiveGDWeight lam (m + 1) k * (f (x k) - f xStar) =
                    adaptiveGDWeight lam m k * (f (x k) - f xStar) := by
                intro k hk
                have hk_lt : k < m := by have := (Finset.mem_Icc.mp hk).2; omega
                have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                simp [adaptiveGDWeight, hk0, hk_lt, hk_lt.trans (Nat.lt_succ_self m)]
              rw [sum_congr rfl hcongr_k]
              have hm0 : m ≠ 0 := by omega
              have hm_w1 : adaptiveGDWeight lam (m + 1) m =
                  lam m + lam m * (lam m / lam (m - 1)) -
                    lam (m + 1) * (lam (m + 1) / lam m) := by
                simp [adaptiveGDWeight, hm0]
              have hm_w2 : adaptiveGDWeight lam m m = lam m * (1 + lam m / lam (m - 1)) := by
                simp [adaptiveGDWeight, hm0]
              rw [hm_w1, hm_w2]
              ring
            rw [hlast, hprev]
            ring
          simp only [Nat.add_sub_cancel] at hstep
          linarith [ih, hstep, hsplit_w]
    have hN_tel := htel N hN
    have hE_nn : 0 ≤ ‖x (N + 1) - xStar‖ ^ 2 + (1 / 2) * ‖x (N + 1) - x N‖ ^ 2 := by
      positivity
    linarith
  have hjensen : f ((W⁻¹) • ∑ k ∈ Finset.Icc 1 N, w k • x k) - f xStar ≤
      W⁻¹ * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar) := by
    have hsum1 : ∑ k ∈ Finset.Icc 1 N, W⁻¹ * w k = 1 := by
      rw [← mul_sum, inv_mul_cancel₀ hW_pos.ne']
    have hcomb := hf.map_sum_le
      (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_nn k hk))
      hsum1 (fun k _ ↦ mem_univ (x k))
    have hpt : (∑ k ∈ Finset.Icc 1 N, (W⁻¹ * w k) • x k) =
        W⁻¹ • ∑ k ∈ Finset.Icc 1 N, w k • x k := by
      rw [smul_sum]; exact sum_congr rfl fun k _ ↦ mul_smul _ _ _
    rw [hpt] at hcomb
    have hval : (∑ k ∈ Finset.Icc 1 N, W⁻¹ * w k * f (x k)) - f xStar =
        W⁻¹ * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar) := by
      calc (∑ k ∈ Finset.Icc 1 N, W⁻¹ * w k * f (x k)) - f xStar
          = (∑ k ∈ Finset.Icc 1 N, W⁻¹ * w k * f (x k)) -
              (∑ k ∈ Finset.Icc 1 N, W⁻¹ * w k) * f xStar := by
              rw [hsum1, one_mul]
        _ = ∑ k ∈ Finset.Icc 1 N, W⁻¹ * (w k * (f (x k) - f xStar)) := by
              rw [sum_mul, ← sum_sub_distrib]
              refine sum_congr rfl fun k _ ↦ ?_
              ring
        _ = W⁻¹ * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar) := (mul_sum _ _ _).symm
    simp only [smul_eq_mul] at hcomb
    linarith
  refine ⟨hW_pos, ?_⟩
  have hdiv : W⁻¹ * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar) ≤
      (‖x 1 - xStar‖ ^ 2 + (1 / 2) * ‖x 1 - x 0‖ ^ 2 +
        2 * lam 1 * (lam 1 / lam 0) * (f (x 0) - f xStar)) / (2 * W) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : (W⁻¹ * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar)) * (2 * W) =
        2 * ∑ k ∈ Finset.Icc 1 N, w k * (f (x k) - f xStar) := by
      field_simp [hW_pos.ne']
    linarith
  exact hjensen.trans hdiv

/-- Adaptive composite proximal gradient sequence `(x, lam)` satisfying the local curvature test
`lam k * ‖F (x (k + 1)) - F (x k)‖ ≤ (1 / 2) * ‖x (k + 1) - x k‖` without global `L`. -/
def IsAdaptiveProxGradSeq (F : H → H) (g : H → ℝ) (s : Set H) (x : ℕ → H) (lam : ℕ → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧
  (∀ k, ∃ J : H → H, (subdifferentialOn g s).IsResolvent (lam k) J ∧
    x (k + 1) = Splitting.forwardBackwardStep (lam k) F J (x k)) ∧
  (∀ k, lam k * ‖F (x (k + 1)) - F (x k)‖ ≤ (1 / 2) * ‖x (k + 1) - x k‖)

private lemma adaptiveProxGrad_three_point {f g : H → ℝ} {F : H → H} {s : Set H}
    {x : ℕ → H} {lam : ℕ → ℝ} (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (had : IsAdaptiveProxGradSeq F g s x lam)
    {u : H} (hu : u ∈ s) (k : ℕ) :
    2 * lam k * ((f (x (k + 1)) + g (x (k + 1))) - (f u + g u)) + ‖x (k + 1) - u‖ ^ 2 ≤
      ‖x k - u‖ ^ 2 := by
  obtain ⟨J, hJ, hstep⟩ := had.2.1 k
  have hlam : 0 < lam k := had.1 k
  have hr : (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) ∈
      subdifferentialOn g s (x (k + 1)) := by
    rw [hstep]
    exact (SetValuedOperator.mem_resolvent_iff hlam.ne').mp (hJ (x k - lam k • F (x k)))
  have hsubg := hr.2 u hu
  have hconv_u : ⟪F (x k), u - x k⟫_ℝ ≤ f u - f (x k) := by
    simpa only [innerSL_apply_apply] using
      hf.fderiv_apply_sub_le (mem_univ (x k)) (mem_univ u) (hF (x k))
  have hconv_step : ⟪F (x (k + 1)), x k - x (k + 1)⟫_ℝ ≤ f (x k) - f (x (k + 1)) := by
    simpa only [innerSL_apply_apply] using
      hf.fderiv_apply_sub_le (mem_univ (x (k + 1))) (mem_univ (x k)) (hF (x (k + 1)))
  have hsec : ⟪F (x k), x k - x (k + 1)⟫_ℝ ≤
      f (x k) - f (x (k + 1)) + ⟪F (x (k + 1)) - F (x k), x (k + 1) - x k⟫_ℝ := by
    have hid : ⟪F (x k), x k - x (k + 1)⟫_ℝ =
        ⟪F (x (k + 1)), x k - x (k + 1)⟫_ℝ +
          ⟪F (x (k + 1)) - F (x k), x (k + 1) - x k⟫_ℝ := by
      rw [show x (k + 1) - x k = -(x k - x (k + 1)) by abel, inner_neg_right, inner_sub_left]
      ring
    linarith
  have hcurv : 2 * lam k * ⟪F (x (k + 1)) - F (x k), x (k + 1) - x k⟫_ℝ ≤
      ‖x (k + 1) - x k‖ ^ 2 := by
    have hcs := real_inner_le_norm (F (x (k + 1)) - F (x k)) (x (k + 1) - x k)
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * lam k)
    have htest := mul_le_mul_of_nonneg_right (had.2.2 k) (norm_nonneg (x (k + 1) - x k))
    linarith
  have he : lam k * ⟪(lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)), u - x (k + 1)⟫_ℝ =
      ⟪x k - x (k + 1), u - x (k + 1)⟫_ℝ - lam k * ⟪F (x k), u - x (k + 1)⟫_ℝ := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
      show x k - lam k • F (x k) - x (k + 1) = (x k - x (k + 1)) - lam k • F (x k) by abel,
      inner_sub_left, real_inner_smul_left]
  have hscaled := mul_le_mul_of_nonneg_left hsubg hlam.le
  rw [mul_add, he] at hscaled
  have hnorm : ‖x k - u‖ ^ 2 =
      ‖x (k + 1) - x k‖ ^ 2 - 2 * ⟪x k - x (k + 1), u - x (k + 1)⟫_ℝ + ‖x (k + 1) - u‖ ^ 2 := by
    rw [show x k - u = (x k - x (k + 1)) - (u - x (k + 1)) by abel, norm_sub_sq_real,
      norm_sub_rev (x k) (x (k + 1)), norm_sub_rev u (x (k + 1))]
  have hsplit : ⟪F (x k), u - x (k + 1)⟫_ℝ =
      ⟪F (x k), u - x k⟫_ℝ + ⟪F (x k), x k - x (k + 1)⟫_ℝ := by
    rw [← inner_add_right, show (u - x k) + (x k - x (k + 1)) = u - x (k + 1) by abel]
  have hcomb := mul_le_mul_of_nonneg_left
    (show ⟪F (x k), u - x (k + 1)⟫_ℝ ≤ (f u - f (x (k + 1))) +
        ⟪F (x (k + 1)) - F (x k), x (k + 1) - x k⟫_ℝ by linarith) hlam.le
  nlinarith only [hscaled, hnorm, hcomb, hcurv]

/-- **Adaptive composite proximal gradient ergodic convergence** ([malitsky2020]).
Under the local curvature test `lam k * ‖F (x (k + 1)) - F (x k)‖ ≤ (1 / 2) * ‖x (k + 1) - x k‖`,
each iterate satisfies Fejér monotonicity `‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2`
against any minimizer `xStar ∈ s`, and the `lam`-weighted average `xBar N` achieves an
`O(1 / ∑_{k=0}^{N-1} lam k)` objective gap without global Lipschitz knowledge. -/
@[main_result, cite malitsky2020 "Adaptive proximal-gradient ergodic convergence"
  (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := ergodic)
    (rate := "O(1 / sum of adaptive stepsizes)")]
theorem proximalGradient_ergodic_gap_le_adaptive {f g : H → ℝ} {F : H → H} {s : Set H}
    {x : ℕ → H} {lam : ℕ → ℝ} (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (had : IsAdaptiveProxGradSeq F g s x lam)
    {xStar : H} (hxStar : xStar ∈ s) (hmin : ∀ z ∈ s, f xStar + g xStar ≤ f z + g z)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := ∑ k ∈ range N, lam k
    let xBar := W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1)
    (∀ k, x (k + 1) ∈ s ∧ ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖) ∧
      xBar ∈ s ∧
      (f xBar + g xBar) - (f xStar + g xStar) ≤ ‖x 0 - xStar‖ ^ 2 / (2 * W) := by
  dsimp only
  set W := ∑ k ∈ range N, lam k
  have hmem : ∀ k, x (k + 1) ∈ s := fun k ↦ by
    obtain ⟨J, hJ, hstep⟩ := had.2.1 k
    rw [hstep]
    exact ((SetValuedOperator.mem_resolvent_iff (had.1 k).ne').mp
      (hJ (x k - lam k • F (x k)))).1
  have hfejer : ∀ k, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ := fun k ↦ by
    have h1 := adaptiveProxGrad_three_point hf hF had hxStar k
    have hgap : 0 ≤ (f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar) :=
      sub_nonneg.mpr (hmin _ (hmem k))
    have hlam_nn : 0 ≤ 2 * lam k := mul_nonneg zero_le_two (had.1 k).le
    have hsq : ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 := by
      nlinarith [mul_nonneg hlam_nn hgap]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ had.1 k) ⟨0, mem_range.mpr hN⟩
  have htel_all (M : ℕ) :
      2 * ∑ k ∈ range M, lam k * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) +
        ‖x M - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 := by
    induction M with
    | zero => simp
    | succ m ihm =>
      have hstep := adaptiveProxGrad_three_point hf hF had hxStar m
      rw [Finset.sum_range_succ]
      linarith
  have htel := htel_all N
  have hsum1 : ∑ k ∈ range N, W⁻¹ * lam k = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hW_pos.ne']
  have hwnn : ∀ k ∈ range N, 0 ≤ W⁻¹ * lam k := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hW_pos.le) (had.1 k).le
  have hxBar_mem : W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1) ∈ s := by
    have hs := hg.1.sum_mem hwnn hsum1 fun k _ ↦ hmem k
    rwa [show (∑ k ∈ range N, (W⁻¹ * lam k) • x (k + 1)) =
        W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1) by
      rw [smul_sum]; refine sum_congr rfl fun k _ ↦ mul_smul _ _ _] at hs
  have hf_jensen := hf.map_sum_le (p := fun k ↦ x (k + 1)) hwnn hsum1 fun k _ ↦ mem_univ _
  have hg_jensen := hg.map_sum_le (p := fun k ↦ x (k + 1)) hwnn hsum1 fun k _ ↦ hmem k
  simp only [smul_eq_mul] at hf_jensen hg_jensen
  have hpt : (∑ k ∈ range N, (W⁻¹ * lam k) • x (k + 1)) =
      W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1) := by
    rw [smul_sum]; exact sum_congr rfl fun k _ ↦ mul_smul _ _ _
  rw [hpt] at hf_jensen hg_jensen
  have hgap : (f (W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1)) +
        g (W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1))) - (f xStar + g xStar) ≤
      W⁻¹ * ∑ k ∈ range N, lam k * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
    calc _ ≤ (∑ k ∈ range N, W⁻¹ * lam k * f (x (k + 1))) +
              (∑ k ∈ range N, W⁻¹ * lam k * g (x (k + 1))) - 1 * (f xStar + g xStar) := by
            linarith
      _ = (∑ k ∈ range N, W⁻¹ * lam k * (f (x (k + 1)) + g (x (k + 1)))) -
            (∑ k ∈ range N, W⁻¹ * lam k) * (f xStar + g xStar) := by
            rw [hsum1, ← sum_add_distrib]
            refine congrArg₂ (· - ·) (sum_congr rfl fun k _ ↦ by ring) rfl
      _ = W⁻¹ * ∑ k ∈ range N, lam k * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
            rw [sum_mul, ← sum_sub_distrib, mul_sum]
            refine sum_congr rfl fun k _ ↦ by ring
  refine ⟨fun k ↦ ⟨hmem k, hfejer k⟩, hxBar_mem, ?_⟩
  have hbound : W⁻¹ * ∑ k ∈ range N,
        lam k * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * W) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : (W⁻¹ * ∑ k ∈ range N, lam k *
          ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar))) * (2 * W) =
        2 * ∑ k ∈ range N, lam k * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
      field_simp [hW_pos.ne']
    nlinarith [sq_nonneg ‖x N - xStar‖, htel]
  exact hgap.trans hbound

end AdaptiveProxGrad

section AdaptivePDHG

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Adaptive linesearch PDHG sequence `(x, y, τ)` with fixed primal-dual ratio `β > 0`
(`σ_k = β * τ_k`), extrapolation `d (k + 1) = (τ k / τ (k + 1)) • (x (k + 1) - x k)`, and local
linesearch `τ k * (β * τ k) * ‖K (x (k + 1) - x k)‖ ^ 2 ≤ δ ^ 2 * ‖x (k + 1) - x k‖ ^ 2`
without global knowledge of `‖K‖` (Malitsky–Pock 2018). -/
def IsAdaptivePDHGSeq (K : X →L[ℝ] Y) (G : X → ℝ) (H : Y → ℝ) (s : Set X) (t : Set Y)
    (β δ : ℝ) (x : ℕ → X) (y : ℕ → Y) (d : ℕ → X) (τ : ℕ → ℝ) : Prop :=
  (∀ k, 0 < τ k) ∧
  d 0 = 0 ∧
  (∀ k, ∃ JG : X → X, ∃ JH : Y → Y,
    (subdifferentialOn G s).IsResolvent (τ k) JG ∧
    (subdifferentialOn H t).IsResolvent (β * τ k) JH ∧
    y (k + 1) = JH (y k + (β * τ k) • K (x k + d k)) ∧
    x (k + 1) = JG (x k - τ k • K.adjoint (y (k + 1)))) ∧
  (∀ k, τ (k + 1) • d (k + 1) = τ k • (x (k + 1) - x k)) ∧
  (∀ k, τ k * (β * τ k) * ‖K (x (k + 1) - x k)‖ ^ 2 ≤ δ ^ 2 * ‖x (k + 1) - x k‖ ^ 2)

private noncomputable def adaptivePDHGEnergy (K : X →L[ℝ] Y) (β : ℝ) (u : X) (v : Y)
    (τ : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) : ℕ → ℝ
  | 0 => ‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β)
  | k + 1 =>
    ‖x (k + 1) - u‖ ^ 2 / 2 + ‖y (k + 1) - v‖ ^ 2 / (2 * β) + ‖x (k + 1) - x k‖ ^ 2 / 2 +
      τ k * ⟪K (x (k + 1) - x k), y (k + 1) - v⟫_ℝ

private lemma adaptivePDHGEnergy_nonneg {K : X →L[ℝ] Y} {G : X → ℝ} {H : Y → ℝ}
    {s : Set X} {t : Set Y} {β δ : ℝ} {x : ℕ → X} {y : ℕ → Y} {d : ℕ → X} {τ : ℕ → ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo 0 1)
    (had : IsAdaptivePDHGSeq K G H s t β δ x y d τ) (u : X) (v : Y) (N : ℕ) :
    0 ≤ adaptivePDHGEnergy K β u v τ x y N := by
  cases N with
  | zero =>
    dsimp [adaptivePDHGEnergy]
    exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
      (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hβ.le))
  | succ m =>
    dsimp [adaptivePDHGEnergy]
    have hline := had.2.2.2.2 m
    have hcs := neg_le_abs (⟪K (x (m + 1) - x m), y (m + 1) - v⟫_ℝ) |>.trans
      (abs_real_inner_le_norm (K (x (m + 1) - x m)) (y (m + 1) - v))
    have hτm : 0 ≤ τ m := (had.1 m).le
    have hbound1 : -(τ m * ⟪K (x (m + 1) - x m), y (m + 1) - v⟫_ℝ) ≤
        (τ m * ‖K (x (m + 1) - x m)‖) * ‖y (m + 1) - v‖ := by
      have hm := mul_le_mul_of_nonneg_left hcs hτm
      linarith
    have hnorm_le : β * (τ m * ‖K (x (m + 1) - x m)‖) ^ 2 ≤ (δ * ‖x (m + 1) - x m‖) ^ 2 := by
      have hrew : β * (τ m * ‖K (x (m + 1) - x m)‖) ^ 2 =
          τ m * (β * τ m) * ‖K (x (m + 1) - x m)‖ ^ 2 := by ring
      rw [hrew, mul_pow]
      exact hline
    have hcross : 2 * (τ m * ‖K (x (m + 1) - x m)‖) * ‖y (m + 1) - v‖ ≤
        δ * ‖x (m + 1) - x m‖ ^ 2 + (δ / β) * ‖y (m + 1) - v‖ ^ 2 := by
      have hpos_rβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have hprod : (τ m * ‖K (x (m + 1) - x m)‖) * Real.sqrt β ≤ δ * ‖x (m + 1) - x m‖ := by
        have h1 : (τ m * ‖K (x (m + 1) - x m)‖ * Real.sqrt β) ^ 2 ≤
            (δ * ‖x (m + 1) - x m‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hβ.le]
          linarith
        exact (sq_le_sq₀ (by positivity) (mul_nonneg hδ.1.le (norm_nonneg _))).mp h1
      have hsq2 : 0 ≤ (‖x (m + 1) - x m‖ - ‖y (m + 1) - v‖ / Real.sqrt β) ^ 2 := sq_nonneg _
      have hdiv2 : (‖y (m + 1) - v‖ / Real.sqrt β) ^ 2 = ‖y (m + 1) - v‖ ^ 2 / β := by
        rw [div_pow, Real.sq_sqrt hβ.le]
      have h2xy : 2 * ‖x (m + 1) - x m‖ * (‖y (m + 1) - v‖ / Real.sqrt β) ≤
          ‖x (m + 1) - x m‖ ^ 2 + ‖y (m + 1) - v‖ ^ 2 / β := by
        nlinarith [hsq2, hdiv2]
      have hmul_δ := mul_le_mul_of_nonneg_left h2xy hδ.1.le
      have hm2 : 2 * ((τ m * ‖K (x (m + 1) - x m)‖) * Real.sqrt β) *
          (‖y (m + 1) - v‖ / Real.sqrt β) =
          2 * (τ m * ‖K (x (m + 1) - x m)‖) * ‖y (m + 1) - v‖ := by
        field_simp [hpos_rβ.ne']
      have hmul2 := mul_le_mul_of_nonneg_right hprod
        (div_nonneg (norm_nonneg (y (m + 1) - v)) hpos_rβ.le)
      have h3 : 2 * (τ m * ‖K (x (m + 1) - x m)‖) * ‖y (m + 1) - v‖ ≤
          δ * (2 * ‖x (m + 1) - x m‖ * (‖y (m + 1) - v‖ / Real.sqrt β)) := by
        linarith
      have hrew : δ * (‖x (m + 1) - x m‖ ^ 2 + ‖y (m + 1) - v‖ ^ 2 / β) =
          δ * ‖x (m + 1) - x m‖ ^ 2 + (δ / β) * ‖y (m + 1) - v‖ ^ 2 := by ring
      linarith
    have hrem_x : 0 ≤ (1 - δ) / 2 * ‖x (m + 1) - x m‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hδ.2.le) zero_le_two) (sq_nonneg _)
    have hrem_y : 0 ≤ (1 - δ) / (2 * β) * ‖y (m + 1) - v‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hδ.2.le) (mul_nonneg zero_le_two hβ.le))
        (sq_nonneg _)
    have hrem_u : 0 ≤ ‖x (m + 1) - u‖ ^ 2 / 2 := by positivity
    have hsplit_x : ‖x (m + 1) - x m‖ ^ 2 / 2 =
        (δ / 2) * ‖x (m + 1) - x m‖ ^ 2 + (1 - δ) / 2 * ‖x (m + 1) - x m‖ ^ 2 := by ring
    have hsplit_y : ‖y (m + 1) - v‖ ^ 2 / (2 * β) =
        ((δ / β) * ‖y (m + 1) - v‖ ^ 2) / 2 + (1 - δ) / (2 * β) * ‖y (m + 1) - v‖ ^ 2 := by
      field_simp [hβ.ne']; ring
    linarith

private lemma adaptivePDHG_one_step {K : X →L[ℝ] Y} {G : X → ℝ} {H : Y → ℝ}
    {s : Set X} {t : Set Y} {β δ : ℝ} {x : ℕ → X} {y : ℕ → Y} {d : ℕ → X} {τ : ℕ → ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo 0 1)
    (had : IsAdaptivePDHGSeq K G H s t β δ x y d τ) {u : X} {v : Y} (hu : u ∈ s) (hv : v ∈ t)
    (k : ℕ) :
    τ k * (primalDualSaddle K G H (x (k + 1)) v - primalDualSaddle K G H u (y (k + 1))) +
        adaptivePDHGEnergy K β u v τ x y (k + 1) ≤
      adaptivePDHGEnergy K β u v τ x y k := by
  obtain ⟨JG, JH, hJG, hJH, hy_eq, hx_eq⟩ := had.2.2.1 k
  have hτk : 0 < τ k := had.1 k
  have hσk : 0 < β * τ k := mul_pos hβ hτk
  have h₁ : (τ k)⁻¹ • (x k - τ k • K.adjoint (y (k + 1)) - x (k + 1)) ∈
      subdifferentialOn G s (x (k + 1)) := by
    rw [hx_eq]
    exact (SetValuedOperator.mem_resolvent_iff hτk.ne').mp
      (hJG (x k - τ k • K.adjoint (y (k + 1))))
  have h₂ : (β * τ k)⁻¹ • (y k + (β * τ k) • K (x k + d k) - y (k + 1)) ∈
      subdifferentialOn H t (y (k + 1)) := by
    rw [hy_eq]
    exact (SetValuedOperator.mem_resolvent_iff hσk.ne').mp
      (hJH (y k + (β * τ k) • K (x k + d k)))
  have hx := mul_le_mul_of_nonneg_left (h₁.2 u hu) hτk.le
  have hy := mul_le_mul_of_nonneg_left (h₂.2 v hv) hτk.le
  have hax : ⟪K.adjoint (y (k + 1)), u - x (k + 1)⟫_ℝ =
      ⟪K u, y (k + 1)⟫_ℝ - ⟪K (x (k + 1)), y (k + 1)⟫_ℝ := by
    rw [K.adjoint_inner_left, map_sub, inner_sub_right,
      real_inner_comm _ (K u), real_inner_comm _ (K (x (k + 1)))]
  have hxneg : ⟪x k - x (k + 1), u - x (k + 1)⟫_ℝ = -⟪x k - x (k + 1), x (k + 1) - u⟫_ℝ := by
    rw [← neg_sub (x (k + 1)) u, inner_neg_right]
  have hx_rew :
      τ k * ⟪(τ k)⁻¹ • (x k - τ k • K.adjoint (y (k + 1)) - x (k + 1)), u - x (k + 1)⟫_ℝ =
        -⟪x k - x (k + 1), x (k + 1) - u⟫_ℝ -
          τ k * (⟪K u, y (k + 1)⟫_ℝ - ⟪K (x (k + 1)), y (k + 1)⟫_ℝ) := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hτk.ne', one_mul,
      show x k - τ k • K.adjoint (y (k + 1)) - x (k + 1) =
        (x k - x (k + 1)) - τ k • K.adjoint (y (k + 1)) by abel,
      inner_sub_left, real_inner_smul_left, hax, hxneg]
  rw [mul_add, hx_rew] at hx
  have hy_rew :
      τ k * ⟪(β * τ k)⁻¹ • (y k + (β * τ k) • K (x k + d k) - y (k + 1)), v - y (k + 1)⟫_ℝ =
        β⁻¹ * (-⟪y k - y (k + 1), y (k + 1) - v⟫_ℝ) + τ k * ⟪K (x k + d k), v - y (k + 1)⟫_ℝ := by
    have hcoeff : τ k * (β * τ k)⁻¹ = β⁻¹ := by field_simp [hβ.ne', hτk.ne']
    rw [real_inner_smul_left, ← mul_assoc, hcoeff,
      show y k + (β * τ k) • K (x k + d k) - y (k + 1) =
        (y k - y (k + 1)) + (β * τ k) • K (x k + d k) by abel,
      inner_add_left, real_inner_smul_left, ← neg_sub (y (k + 1)) v, inner_neg_right,
      mul_add, ← mul_assoc, inv_mul_cancel_left₀ hβ.ne']
  rw [mul_add, hy_rew] at hy
  have hsq₁ : ‖x k - u‖ ^ 2 =
      ‖x (k + 1) - x k‖ ^ 2 + 2 * ⟪x k - x (k + 1), x (k + 1) - u⟫_ℝ + ‖x (k + 1) - u‖ ^ 2 := by
    rw [show x k - u = (x k - x (k + 1)) + (x (k + 1) - u) by abel, norm_add_sq_real,
      norm_sub_rev (x k) (x (k + 1))]
  have hsq₂ : ‖y k - v‖ ^ 2 =
      ‖y (k + 1) - y k‖ ^ 2 + 2 * ⟪y k - y (k + 1), y (k + 1) - v⟫_ℝ + ‖y (k + 1) - v‖ ^ 2 := by
    rw [show y k - v = (y k - y (k + 1)) + (y (k + 1) - v) by abel, norm_add_sq_real,
      norm_sub_rev (y k) (y (k + 1))]
  have hk_cross : τ k * ⟪K (d k), y (k + 1) - y k⟫_ℝ +
      τ k * ⟪K (d k), y k - v⟫_ℝ = τ k * ⟪K (d k), y (k + 1) - v⟫_ℝ := by
    rw [← mul_add, ← inner_add_right, show (y (k + 1) - y k) + (y k - v) = y (k + 1) - v by abel]
  have hdk_bound :
      match k with
      | 0 => τ 0 * ⟪K (d 0), y 1 - y 0⟫_ℝ = 0 ∧ τ 0 * ⟪K (d 0), y 0 - v⟫_ℝ = 0
      | m + 1 =>
        τ (m + 1) * ⟪K (d (m + 1)), y (m + 2) - y (m + 1)⟫_ℝ ≤
          (1 / 2) * ‖x (m + 1) - x m‖ ^ 2 + (1 / (2 * β)) * ‖y (m + 2) - y (m + 1)‖ ^ 2 ∧
        τ (m + 1) * ⟪K (d (m + 1)), y (m + 1) - v⟫_ℝ =
          τ m * ⟪K (x (m + 1) - x m), y (m + 1) - v⟫_ℝ := by
    cases k with
    | zero =>
      have hd0 : τ 0 * ⟪K (d 0), y 1 - y 0⟫_ℝ = 0 ∧ τ 0 * ⟪K (d 0), y 0 - v⟫_ℝ = 0 := by
        simp [had.2.1]
      exact hd0
    | succ m =>
      have hdm : τ (m + 1) • d (m + 1) = τ m • (x (m + 1) - x m) := had.2.2.2.1 m
      have hKd : τ (m + 1) • K (d (m + 1)) = τ m • K (x (m + 1) - x m) := by
        rw [← map_smul, hdm, map_smul]
      have heq_prev (w : Y) :
          τ (m + 1) * ⟪K (d (m + 1)), w⟫_ℝ = τ m * ⟪K (x (m + 1) - x m), w⟫_ℝ := by
        rw [← real_inner_smul_left, hKd, real_inner_smul_left]
      refine ⟨?_, heq_prev _⟩
      rw [heq_prev]
      have hline := had.2.2.2.2 m
      have hτm : 0 ≤ τ m := (had.1 m).le
      have hcs := real_inner_le_norm (K (x (m + 1) - x m)) (y (m + 2) - y (m + 1))
      have hprod : (τ m * ‖K (x (m + 1) - x m)‖) * Real.sqrt β ≤ 1 * ‖x (m + 1) - x m‖ := by
        have h1 : (τ m * ‖K (x (m + 1) - x m)‖ * Real.sqrt β) ^ 2 ≤
            (1 * ‖x (m + 1) - x m‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hβ.le, one_mul]
          have hrew : (τ m * ‖K (x (m + 1) - x m)‖) ^ 2 * β =
              τ m * (β * τ m) * ‖K (x (m + 1) - x m)‖ ^ 2 := by ring
          rw [hrew]
          have hδ1 : δ ^ 2 ≤ 1 := by nlinarith [hδ.1, hδ.2]
          simpa [one_mul] using hline.trans (mul_le_mul_of_nonneg_right hδ1 (sq_nonneg _))
        exact (sq_le_sq₀ (by positivity) (mul_nonneg zero_le_one (norm_nonneg _))).mp h1
      have hpos_rβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have hsq2 : 0 ≤ (‖x (m + 1) - x m‖ - ‖y (m + 2) - y (m + 1)‖ / Real.sqrt β) ^ 2 :=
        sq_nonneg _
      have hdiv2 : (‖y (m + 2) - y (m + 1)‖ / Real.sqrt β) ^ 2 =
          ‖y (m + 2) - y (m + 1)‖ ^ 2 / β := by
        rw [div_pow, Real.sq_sqrt hβ.le]
      have hm2 : 2 * ((τ m * ‖K (x (m + 1) - x m)‖) * Real.sqrt β) *
          (‖y (m + 2) - y (m + 1)‖ / Real.sqrt β) =
          2 * (τ m * ‖K (x (m + 1) - x m)‖) * ‖y (m + 2) - y (m + 1)‖ := by
        field_simp [hpos_rβ.ne']
      have hmul2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod
          (div_nonneg (norm_nonneg (y (m + 2) - y (m + 1))) hpos_rβ.le))
        zero_le_two
      have hle_inner : τ m * ⟪K (x (m + 1) - x m), y (m + 2) - y (m + 1)⟫_ℝ ≤
          τ m * ‖K (x (m + 1) - x m)‖ * ‖y (m + 2) - y (m + 1)‖ := by
        have := mul_le_mul_of_nonneg_left hcs hτm
        linarith
      have h2xy : 2 * ‖x (m + 1) - x m‖ * (‖y (m + 2) - y (m + 1)‖ / Real.sqrt β) ≤
          ‖x (m + 1) - x m‖ ^ 2 + ‖y (m + 2) - y (m + 1)‖ ^ 2 / β := by
        nlinarith [hsq2, hdiv2]
      have hrewβ : (‖y (m + 2) - y (m + 1)‖ ^ 2 / β) / 2 =
          (1 / (2 * β)) * ‖y (m + 2) - y (m + 1)‖ ^ 2 := by ring
      linarith
  change τ k * (primalDualSaddle K G H (x (k + 1)) v - primalDualSaddle K G H u (y (k + 1))) +
    adaptivePDHGEnergy K β u v τ x y (k + 1) ≤ adaptivePDHGEnergy K β u v τ x y k
  have hβ_inv (z : ℝ) : z / (2 * β) = β⁻¹ * z / 2 := by
    field_simp [hβ.ne']
  cases k with
  | zero =>
    dsimp [adaptivePDHGEnergy]
    simp only [had.2.1, map_zero, zero_add] at hy hsq₁ hsq₂ hdk_bound ⊢
    simp only [primalDualSaddle, map_add, map_sub, inner_add_left, inner_sub_left, inner_sub_right,
      Nat.zero_add] at hx hy hsq₁ hsq₂ ⊢
    simp only [map_zero, inner_zero_left, add_zero] at hy
    obtain ⟨hd0a, hd0b⟩ := hdk_bound
    have h1 := congrArg (fun z ↦ z / 2) hsq₁
    have h2 := congrArg (fun z ↦ β⁻¹ * z / 2) hsq₂
    have hnn1 : 0 ≤ ‖x 1 - x 0‖ ^ 2 / 2 := div_nonneg (sq_nonneg _) zero_le_two
    have hnn2 : 0 ≤ β⁻¹ * ‖y 1 - y 0‖ ^ 2 / 2 :=
      div_nonneg (mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg _)) zero_le_two
    rw [hβ_inv, hβ_inv]
    linarith [hx, hy, h1, h2, hnn1, hnn2]
  | succ m =>
    dsimp [adaptivePDHGEnergy]
    have hsucc : m + 1 + 1 = m + 2 := by omega
    simp only [hsucc, primalDualSaddle, map_add, map_sub, inner_add_left, inner_sub_left,
      inner_sub_right] at hx hy hsq₁ hsq₂ hk_cross hdk_bound ⊢
    obtain ⟨hdk1, hdk2⟩ := hdk_bound
    have hβ_inv2 : 1 / (2 * β) * ‖y (m + 2) - y (m + 1)‖ ^ 2 =
        β⁻¹ * ‖y (m + 2) - y (m + 1)‖ ^ 2 / 2 := by
      field_simp [hβ.ne']
    have h1 := congrArg (fun z ↦ z / 2) hsq₁
    have h2 := congrArg (fun z ↦ β⁻¹ * z / 2) hsq₂
    rw [hβ_inv, hβ_inv]
    linarith [hx, hy, h1, h2, hk_cross, hdk1, hdk2, hβ_inv2]

/-- **Adaptive primal–dual splitting (Malitsky–Pock linesearch PDHG, [malitsky2018]).**
Without prior knowledge of `‖K‖`, if the adaptive linesearch condition
`τ k * (β * τ k) * ‖K (x (k + 1) - x k)‖ ^ 2 ≤ δ ^ 2 * ‖x (k + 1) - x k‖ ^ 2` holds with
`δ ∈ (0, 1)`, the `τ`-weighted ergodic primal-dual average `(xBar N, yBar N)` achieves the
`O(1 / ∑_{k=0}^{N-1} τ k)` saddle-point gap bound against every feasible `(u, v)`. -/
@[main_result, cite malitsky2018 "Theorem 1, adaptive linesearch PDHG ergodic saddle-gap rate"
  (relation := exact),
  convergence (problem := convexConcave) (algorithm := chambollePock) (mode := ergodic)
    (rate := "O(1 / sum of adaptive stepsizes)")]
theorem chambollePock_ergodic_saddle_gap_le_adaptive {K : X →L[ℝ] Y} {G : X → ℝ} {H : Y → ℝ}
    {s : Set X} {t : Set Y} {β δ : ℝ} {x : ℕ → X} {y : ℕ → Y} {d : ℕ → X} {τ : ℕ → ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo 0 1)
    (hG : ConvexOn ℝ s G) (hH : ConvexOn ℝ t H)
    (had : IsAdaptivePDHGSeq K G H s t β δ x y d τ) {u : X} {v : Y} (hu : u ∈ s) (hv : v ∈ t)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := ∑ k ∈ range N, τ k
    let xBar := W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1)
    let yBar := W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1)
    0 < W ∧ xBar ∈ s ∧ yBar ∈ t ∧
      primalDualSaddle K G H xBar v - primalDualSaddle K G H u yBar ≤
        (‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β)) / W := by
  dsimp only
  set W := ∑ k ∈ range N, τ k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ had.1 k) ⟨0, mem_range.mpr hN⟩
  have hx_mem : ∀ k, x (k + 1) ∈ s := fun k ↦ by
    obtain ⟨JG, _, hJG, _, _, hx_eq⟩ := had.2.2.1 k
    rw [hx_eq]
    exact ((SetValuedOperator.mem_resolvent_iff (had.1 k).ne').mp
      (hJG (x k - τ k • K.adjoint (y (k + 1))))).1
  have hy_mem : ∀ k, y (k + 1) ∈ t := fun k ↦ by
    obtain ⟨_, JH, _, hJH, hy_eq, _⟩ := had.2.2.1 k
    rw [hy_eq]
    exact ((SetValuedOperator.mem_resolvent_iff (mul_pos hβ (had.1 k)).ne').mp
      (hJH (y k + (β * τ k) • K (x k + d k)))).1
  have hwnn : ∀ k ∈ range N, 0 ≤ W⁻¹ * τ k := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hW_pos.le) (had.1 k).le
  have hsum1 : ∑ k ∈ range N, W⁻¹ * τ k = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hW_pos.ne']
  have hxBar_mem : W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1) ∈ s := by
    have hs := hG.1.sum_mem hwnn hsum1 fun k _ ↦ hx_mem k
    rwa [show (∑ k ∈ range N, (W⁻¹ * τ k) • x (k + 1)) =
        W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1) by
      rw [smul_sum]; refine sum_congr rfl fun k _ ↦ mul_smul _ _ _] at hs
  have hyBar_mem : W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1) ∈ t := by
    have ht := hH.1.sum_mem hwnn hsum1 fun k _ ↦ hy_mem k
    rwa [show (∑ k ∈ range N, (W⁻¹ * τ k) • y (k + 1)) =
        W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1) by
      rw [smul_sum]; refine sum_congr rfl fun k _ ↦ mul_smul _ _ _] at ht
  have htel_all (M : ℕ) :
      ∑ k ∈ range M, τ k * (primalDualSaddle K G H (x (k + 1)) v -
          primalDualSaddle K G H u (y (k + 1))) +
        adaptivePDHGEnergy K β u v τ x y M ≤
      adaptivePDHGEnergy K β u v τ x y 0 := by
    induction M with
    | zero => simp
    | succ m ihm =>
      have hstep := adaptivePDHG_one_step hβ hδ had hu hv m
      rw [Finset.sum_range_succ]
      linarith
  have htel := htel_all N
  have hEN_nn := adaptivePDHGEnergy_nonneg hβ hδ had u v N
  have hG_jensen := hG.map_sum_le hwnn hsum1 fun k _ ↦ hx_mem k
  have hH_jensen := hH.map_sum_le hwnn hsum1 fun k _ ↦ hy_mem k
  simp only [smul_eq_mul] at hG_jensen hH_jensen
  have hx_pt : (∑ k ∈ range N, (W⁻¹ * τ k) • x (k + 1)) =
      W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1) := by
    rw [smul_sum]; exact sum_congr rfl fun k _ ↦ mul_smul _ _ _
  have hy_pt : (∑ k ∈ range N, (W⁻¹ * τ k) • y (k + 1)) =
      W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1) := by
    rw [smul_sum]; exact sum_congr rfl fun k _ ↦ mul_smul _ _ _
  rw [hx_pt] at hG_jensen
  rw [hy_pt] at hH_jensen
  have hx_lin : ⟪K (W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1)), v⟫_ℝ =
      W⁻¹ * ∑ k ∈ range N, τ k * ⟪K (x (k + 1)), v⟫_ℝ := by
    rw [map_smul, map_sum, real_inner_smul_left, sum_inner]
    refine congrArg (W⁻¹ * ·) (sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, real_inner_smul_left]
  have hy_lin : ⟪K u, W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1)⟫_ℝ =
      W⁻¹ * ∑ k ∈ range N, τ k * ⟪K u, y (k + 1)⟫_ℝ := by
    rw [real_inner_smul_right, inner_sum]
    refine congrArg (W⁻¹ * ·) (sum_congr rfl fun k _ ↦ ?_)
    rw [real_inner_smul_right]
  have hsaddle_jensen :
      primalDualSaddle K G H (W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1)) v -
          primalDualSaddle K G H u (W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1)) ≤
        W⁻¹ * ∑ k ∈ range N, τ k *
          (primalDualSaddle K G H (x (k + 1)) v - primalDualSaddle K G H u (y (k + 1))) := by
    dsimp [primalDualSaddle]
    rw [hx_lin, hy_lin]
    have hsum_G : ∑ k ∈ range N, (W⁻¹ * τ k) * G (x (k + 1)) =
        W⁻¹ * ∑ k ∈ range N, τ k * G (x (k + 1)) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    have hsum_H : ∑ k ∈ range N, (W⁻¹ * τ k) * H (y (k + 1)) =
        W⁻¹ * ∑ k ∈ range N, τ k * H (y (k + 1)) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    have hcG : G u = W⁻¹ * ∑ k ∈ range N, τ k * G u := by
      rw [← sum_mul, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul]
    have hcH : H v = W⁻¹ * ∑ k ∈ range N, τ k * H v := by
      rw [← sum_mul, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul]
    have hrhs : W⁻¹ * ∑ k ∈ range N, τ k *
          ((G (x (k + 1)) + ⟪K (x (k + 1)), v⟫_ℝ - H v) -
            (G u + ⟪K u, y (k + 1)⟫_ℝ - H (y (k + 1)))) =
        (W⁻¹ * ∑ k ∈ range N, τ k * G (x (k + 1))) +
          (W⁻¹ * ∑ k ∈ range N, τ k * ⟪K (x (k + 1)), v⟫_ℝ) -
          (W⁻¹ * ∑ k ∈ range N, τ k * H v) -
          ((W⁻¹ * ∑ k ∈ range N, τ k * G u) +
            (W⁻¹ * ∑ k ∈ range N, τ k * ⟪K u, y (k + 1)⟫_ℝ) -
            (W⁻¹ * ∑ k ∈ range N, τ k * H (y (k + 1)))) := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    rw [hrhs]
    linarith [hG_jensen, hH_jensen, hsum_G, hsum_H, hcG, hcH]
  refine ⟨hW_pos, hxBar_mem, hyBar_mem, ?_⟩
  have hdiv :
      W⁻¹ * ∑ k ∈ range N, τ k *
          (primalDualSaddle K G H (x (k + 1)) v - primalDualSaddle K G H u (y (k + 1))) ≤
        (‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β)) / W := by
    rw [le_div_iff₀ hW_pos]
    have hmul :
        (W⁻¹ * ∑ k ∈ range N, τ k *
          (primalDualSaddle K G H (x (k + 1)) v - primalDualSaddle K G H u (y (k + 1)))) * W =
        ∑ k ∈ range N, τ k *
          (primalDualSaddle K G H (x (k + 1)) v - primalDualSaddle K G H u (y (k + 1))) := by
      field_simp [hW_pos.ne']
    have hE0 : adaptivePDHGEnergy K β u v τ x y 0 =
        ‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β) := rfl
    linarith
  exact hsaddle_jensen.trans hdiv

end AdaptivePDHG
section ChambolleDossalAndRestart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Chambolle–Dossal over-relaxed inertial sequence `t_k = (k + a) / a` for `a > 2`. -/
noncomputable def cdWeight (a : ℝ) (k : ℕ) : ℝ :=
  (k + a) / a

private lemma cdWeight_zero {a : ℝ} (ha : 0 < a) : cdWeight a 0 = 1 := by
  simp [cdWeight, div_self ha.ne']

private lemma one_le_cdWeight {a : ℝ} (ha : 0 < a) (k : ℕ) : 1 ≤ cdWeight a k := by
  dsimp [cdWeight]
  rw [one_le_div ha]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma cdWeight_gap_ge {a : ℝ} (ha : 2 < a) (k : ℕ) :
    ((a - 2) * k + 1) / a ^ 2 ≤
      cdWeight a k ^ 2 - (cdWeight a (k + 1) ^ 2 - cdWeight a (k + 1)) := by
  have hne : a ≠ 0 := by linarith
  have hdiff : cdWeight a k ^ 2 - (cdWeight a (k + 1) ^ 2 - cdWeight a (k + 1)) =
      ((a - 2) * k + (a ^ 2 - a - 1)) / a ^ 2 := by
    dsimp [cdWeight]
    push_cast
    field_simp [hne]
    ring
  rw [hdiff]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
  nlinarith

/-- Iterated Chambolle–Dossal FISTA sequence `(x, y)` with parameter `a > 2`. -/
noncomputable def cdFistaPair (γ a : ℝ) (F J : H → H) (x₀ : H) : ℕ → H × H :=
  Nat.rec (x₀, x₀) fun n p ↦
    let x' := Splitting.forwardBackwardStep γ F J p.2
    let β := (cdWeight a n - 1) / cdWeight a (n + 1)
    (x', x' + β • (x' - p.1))

/-- **Chambolle–Dossal extrapolated FISTA (`t_k = (k + a) / a`, `a > 2`, [chambolle2015]).**
Preserves the accelerated `O(a^2 / (γ (N + a)^2))` objective bound while simultaneously giving
strict Lyapunov energy slack `(a - 2) k + 1`, yielding summability of weighted objective gaps
`∑_{k=0}^N ((a - 2) k + 1) * (G (x (k + 1)) - G xStar) ≤ a^2 / (2 * γ) * ‖x₀ - xStar‖^2`. -/
@[main_result, cite chambolle2015 "Theorem 3 & Lemma 1, Chambolle–Dossal FISTA rate and slack"
  (relation := exact),
  convergence (problem := convexOptimization) (algorithm := fista) (mode := lastIterate)
    (rate := "O(1/k^2) with weighted gap summability")]
theorem fista_objective_gap_le_chambolle_dossal
    {f g : H → ℝ} {F J : H → H} {s : Set H} {L : NNReal} {γ a : ℝ} {x₀ xStar : H}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (ha : 2 < a)
    (hx₀ : x₀ ∈ s) (hxStar : xStar ∈ s)
    (hmin : IsMinOn (fun z ↦ f z + g z) s xStar) (n : ℕ) :
    let G := fun z ↦ f z + g z
    let x := fun k ↦ (cdFistaPair γ a F J x₀ k).1
    x (n + 1) ∈ s ∧
      G (x (n + 1)) - G xStar ≤
        a ^ 2 / (2 * γ * ((n : ℝ) + a) ^ 2) * ‖x₀ - xStar‖ ^ 2 ∧
      ∑ k ∈ range (n + 1), ((a - 2) * (k : ℝ) + 1) * (G (x (k + 1)) - G xStar) ≤
        a ^ 2 / (2 * γ) * ‖x₀ - xStar‖ ^ 2 := by
  dsimp only
  let G : H → ℝ := fun z ↦ f z + g z
  let t := cdWeight a
  let x := fun k ↦ (cdFistaPair γ a F J x₀ k).1
  let y := fun k ↦ (cdFistaPair γ a F J x₀ k).2
  let z : ℕ → H := fun k ↦ t k • y k - (t k - 1) • x k - xStar
  let E : ℕ → ℝ := fun k ↦ γ * (t k ^ 2 - t k) * (G (x k) - G xStar) + ‖z k‖ ^ 2 / 2
  have ha0 : 0 < a := by linarith
  have hxs (k : ℕ) : x (k + 1) = Splitting.forwardBackwardStep γ F J (y k) := rfl
  have hxt (k : ℕ) : x k ∈ s := by
    cases k with
    | zero => exact hx₀
    | succ k =>
      rw [hxs]
      exact ((SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ (y k - γ • F (y k)))).1
  have hG : ConvexOn ℝ s G := (hf.subset (subset_univ s) hg.1).add hg
  have hstep_dec (k : ℕ) :
      γ * t k ^ 2 * (G (x (k + 1)) - G xStar) + ‖z (k + 1)‖ ^ 2 / 2 ≤ E k := by
    let α := (t k)⁻¹
    let v := (1 - α) • x k + α • xStar
    have ht : 0 < t k := zero_lt_one.trans_le (one_le_cdWeight ha0 k)
    have ht' : 0 < t (k + 1) := zero_lt_one.trans_le (one_le_cdWeight ha0 (k + 1))
    have hα0 : 0 ≤ α := inv_nonneg.mpr ht.le
    have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_cdWeight ha0 k))
    have hv : v ∈ s := hg.1 (hxt k) hxStar hα1 hα0 (sub_add_cancel _ _)
    have hconv := hG.2 (hxt k) hxStar hα1 hα0 (sub_add_cancel _ _)
    change G v ≤ (1 - α) * G (x k) + α * G xStar at hconv
    have hmodel := Splitting.proximalGradient_three_point hf (subset_univ s)
      (fun w _ ↦ hF w) hL.lipschitzOnWith hJ hγ hstep (mem_univ (y k)) hv
    change γ * (G (x (k + 1)) - G v) ≤ (‖y k - v‖ ^ 2 - ‖x (k + 1) - v‖ ^ 2) / 2 at hmodel
    have hascale : t k * α = 1 := mul_inv_cancel₀ ht.ne'
    have he (w : H) : t k • (w - v) = t k • w - (t k - 1) • x k - xStar := by
      dsimp only [v]
      rw [smul_sub, smul_add, smul_smul, smul_smul, hascale, one_smul, mul_sub, mul_one,
        hascale, sub_sub]
    have hzn : z (k + 1) = t k • x (k + 1) - (t k - 1) • x k - xStar := by
      have hys : y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := rfl
      have hcoef : t (k + 1) * ((t k - 1) / t (k + 1)) = t k - 1 := by
        field_simp [ht'.ne']
      change t (k + 1) • y (k + 1) - (t (k + 1) - 1) • x (k + 1) - xStar = _
      rw [hys, smul_add, smul_smul, hcoef]
      module
    have hnorm (w : H) : ‖t k • (w - v)‖ ^ 2 = t k ^ 2 * ‖w - v‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    have hn₁ : t k ^ 2 * ‖y k - v‖ ^ 2 = ‖z k‖ ^ 2 := (hnorm _).symm.trans (by rw [he])
    have hn₂ : t k ^ 2 * ‖x (k + 1) - v‖ ^ 2 = ‖z (k + 1)‖ ^ 2 :=
      (hnorm _).symm.trans (by rw [he, ← hzn])
    have hbound := mul_le_mul_of_nonneg_left hmodel (sq_nonneg (t k))
    have hcompare := mul_le_mul_of_nonneg_left hconv (mul_nonneg hγ.le (sq_nonneg (t k)))
    have hscale : t k ^ 2 * α = t k := by
      rw [pow_two, mul_assoc, hascale, mul_one]
    have hcmp : γ * t k ^ 2 * G v ≤ γ * (t k ^ 2 - t k) * G (x k) + γ * t k * G xStar := by
      calc _ ≤ _ := hcompare
        _ = _ := by linear_combination -(γ * G (x k) - γ * G xStar) * hscale
    change γ * t k ^ 2 * (G (x (k + 1)) - G xStar) + ‖z (k + 1)‖ ^ 2 / 2 ≤
      γ * (t k ^ 2 - t k) * (G (x k) - G xStar) + ‖z k‖ ^ 2 / 2
    nlinarith only [hbound, hcmp, hn₁, hn₂]
  have hslack (k : ℕ) :
      E (k + 1) + γ * (((a - 2) * (k : ℝ) + 1) / a ^ 2) * (G (x (k + 1)) - G xStar) ≤ E k := by
    have h1 := hstep_dec k
    have hgap : 0 ≤ G (x (k + 1)) - G xStar := sub_nonneg.mpr (hmin (hxt _))
    have hwg := mul_le_mul_of_nonneg_left (cdWeight_gap_ge ha k) (mul_nonneg hγ.le hgap)
    dsimp [E] at h1 ⊢
    nlinarith only [h1, hwg]
  have htel (m : ℕ) :
      E m + ∑ k ∈ range m, γ * (((a - 2) * (k : ℝ) + 1) / a ^ 2) * (G (x (k + 1)) - G xStar) ≤
        E 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [hslack m]
  have hE0 : E 0 = ‖x₀ - xStar‖ ^ 2 / 2 := by
    have hz0 : z 0 = x₀ - xStar := by
      dsimp [z, y, x, t]
      rw [cdWeight_zero ha0]
      simp [cdFistaPair]
    dsimp [E, t]
    rw [hz0, cdWeight_zero ha0]
    simp
  have hEn_le : E n ≤ ‖x₀ - xStar‖ ^ 2 / 2 := by
    have hnn : 0 ≤ ∑ k ∈ range n,
        γ * (((a - 2) * (k : ℝ) + 1) / a ^ 2) * (G (x (k + 1)) - G xStar) := by
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hγ.le ?_)
        (sub_nonneg.mpr (hmin (hxt _)))
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ha2 : 0 ≤ a - 2 := by linarith
      positivity
    linarith [htel n]
  refine ⟨hxt (n + 1), ?_, ?_⟩
  · have hlast := (hstep_dec n).trans hEn_le
    have hzn_nn : 0 ≤ ‖z (n + 1)‖ ^ 2 / 2 := by positivity
    have hrate : γ * (((n : ℝ) + a) / a) ^ 2 * (G (x (n + 1)) - G xStar) ≤
        ‖x₀ - xStar‖ ^ 2 / 2 := by
      dsimp only [t, cdWeight] at hlast
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hmul :
        (G (x (n + 1)) - G xStar) * (2 * γ * ((n : ℝ) + a) ^ 2) =
          2 * a ^ 2 * (γ * (((n : ℝ) + a) / a) ^ 2 * (G (x (n + 1)) - G xStar)) := by
      field_simp [ha0.ne']
    have hmul_le := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ 2 * a ^ 2)
    linarith
  · have htel_n1 := htel (n + 1)
    have hEn1_nn : 0 ≤ E (n + 1) := by
      have ht_ge : 1 ≤ t (n + 1) := one_le_cdWeight ha0 (n + 1)
      have hsq_ge : 0 ≤ t (n + 1) ^ 2 - t (n + 1) := by nlinarith
      have hgap : 0 ≤ G (x (n + 1)) - G xStar := sub_nonneg.mpr (hmin (hxt _))
      dsimp [E]
      positivity
    have hsum_le :
        (γ / a ^ 2) * ∑ k ∈ range (n + 1), ((a - 2) * (k : ℝ) + 1) * (G (x (k + 1)) - G xStar) ≤
          ‖x₀ - xStar‖ ^ 2 / 2 := by
      have hrew :
          ∑ k ∈ range (n + 1), γ * (((a - 2) * (k : ℝ) + 1) / a ^ 2) *
              (G (x (k + 1)) - G xStar) =
            (γ / a ^ 2) * ∑ k ∈ range (n + 1),
              ((a - 2) * (k : ℝ) + 1) * (G (x (k + 1)) - G xStar) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        ring
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha0
    have hcalc :
        (∑ k ∈ range (n + 1), ((a - 2) * (k : ℝ) + 1) * (G (x (k + 1)) - G xStar)) * (2 * γ) =
          2 * a ^ 2 * ((γ / a ^ 2) * ∑ k ∈ range (n + 1),
            ((a - 2) * (k : ℝ) + 1) * (G (x (k + 1)) - G xStar)) := by
      field_simp [ha2_pos.ne']
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * a ^ 2)
    linarith

/-- Periodic restarted FISTA sequence running `K + 1` inner FISTA steps per epoch. -/
noncomputable def restartedFISTA (γ : ℝ) (F J : H → H) (K : ℕ) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun _ prev ↦
    (Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J) prev (K + 1)).1

private lemma strongConvexOn_quadratic_growth {s : Set H} {G : H → ℝ} {μ : ℝ} {xStar x : H}
    (hG : StrongConvexOn s μ G) (hxStar : xStar ∈ s) (hx : x ∈ s)
    (hmin : IsMinOn G s xStar) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ G x - G xStar := by
  have hts : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2) ≤ G x - G xStar := by
    intro t ht
    have hmem : (1 - t) • xStar + t • x ∈ s :=
      hG.1 hxStar hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_pt : G xStar ≤ G ((1 - t) • xStar + t • x) := hmin hmem
    have hsc := hG.2 hxStar hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    change G ((1 - t) • xStar + t • x) ≤
      (1 - t) * G xStar + t * G x - (1 - t) * t * (μ / 2 * ‖xStar - x‖ ^ 2) at hsc
    rw [norm_sub_rev xStar x] at hsc
    have h1 : t * ((1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2)) ≤ t * (G x - G xStar) := by linarith
    exact (mul_le_mul_iff_of_pos_left ht.1).mp h1
  have hlim_lhs : Tendsto (fun t : ℝ ↦ (1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (μ / 2 * ‖x - xStar‖ ^ 2))) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt
  have hres := le_of_tendsto hlim_lhs
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hts t ht)
  simpa using hres

/-- **Restarted FISTA linear convergence under strong convexity ([odonoghue2015]).**
Restarting constant-step FISTA every `K + 1` steps on a `μ`-strongly convex composite objective
`f + g` contracts the objective gap geometrically at rate `ρ := 4 / (γ * μ * (K + 2) ^ 2)` per
epoch, yielding global linear convergence whenever `4 < γ * μ * (K + 2) ^ 2`. -/
@[main_result, cite odonoghue2015 "Section 3, fixed-restart linear convergence of FISTA"
  (relation := exact),
  convergence (problem := stronglyMonotone) (algorithm := fista) (mode := lastIterate)
    (rate := "O(rho^m) linear convergence per restart epoch")]
theorem restartedFista_linear_convergence_of_strong_convexity
    {f g : H → ℝ} {F J : H → H} {s : Set H} {L : NNReal} {γ μ : ℝ} {x₀ xStar : H}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g) (hG_sc : StrongConvexOn s μ (fun z ↦ f z + g z))
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hμ : 0 < μ)
    (hx₀ : x₀ ∈ s) (hxStar : xStar ∈ s)
    (hmin : IsMinOn (fun z ↦ f z + g z) s xStar) (K : ℕ) :
    let G := fun z ↦ f z + g z
    let ρ := 4 / (γ * μ * ((K : ℝ) + 2) ^ 2)
    (∀ m : ℕ, restartedFISTA γ F J K x₀ m ∈ s ∧
      G (restartedFISTA γ F J K x₀ m) - G xStar ≤ ρ ^ m * (G x₀ - G xStar)) ∧
      (ρ < 1 → Tendsto (fun m ↦ G (restartedFISTA γ F J K x₀ m)) atTop (𝓝 (G xStar))) := by
  dsimp only
  set G : H → ℝ := fun z ↦ f z + g z
  set ρ := 4 / (γ * μ * ((K : ℝ) + 2) ^ 2)
  have hmem : ∀ m : ℕ, restartedFISTA γ F J K x₀ m ∈ s := by
    intro m
    induction m with
    | zero => exact hx₀
    | succ m _ =>
      change (Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J)
        (restartedFISTA γ F J K x₀ m) (K + 1)).1 ∈ s
      change Splitting.forwardBackwardStep γ F J
        (Splitting.fistaIterate (Splitting.forwardBackwardStep γ F J)
          (restartedFISTA γ F J K x₀ m) K).2 ∈ s
      exact ((SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ _)).1
  have hrate : ∀ m : ℕ, G (restartedFISTA γ F J K x₀ m) - G xStar ≤ ρ ^ m * (G x₀ - G xStar) := by
    intro m
    induction m with
    | zero => simp [restartedFISTA]
    | succ m ih =>
      have hm_s := hmem m
      have hfis := OptimizationDynamics.fista_objective_gap_le hf hg hF hL hJ hγ hstep
        hm_s hxStar hmin K
      change G (restartedFISTA γ F J K x₀ (m + 1)) - G xStar ≤
        2 * ‖restartedFISTA γ F J K x₀ m - xStar‖ ^ 2 / (γ * ((K : ℝ) + 2) ^ 2) at hfis
      have hqg := strongConvexOn_quadratic_growth hG_sc hxStar hm_s hmin
      have hnorm : ‖restartedFISTA γ F J K x₀ m - xStar‖ ^ 2 ≤
          (2 / μ) * (G (restartedFISTA γ F J K x₀ m) - G xStar) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
        linarith
      have hcontr : G (restartedFISTA γ F J K x₀ (m + 1)) - G xStar ≤
          ρ * (G (restartedFISTA γ F J K x₀ m) - G xStar) := by
        have h1 : 2 * ‖restartedFISTA γ F J K x₀ m - xStar‖ ^ 2 / (γ * ((K : ℝ) + 2) ^ 2) ≤
            2 * ((2 / μ) * (G (restartedFISTA γ F J K x₀ m) - G xStar)) /
              (γ * ((K : ℝ) + 2) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm zero_le_two) (by positivity)
        have h2 : 2 * ((2 / μ) * (G (restartedFISTA γ F J K x₀ m) - G xStar)) /
              (γ * ((K : ℝ) + 2) ^ 2) =
            ρ * (G (restartedFISTA γ F J K x₀ m) - G xStar) := by
          dsimp [ρ]
          have hK2 : (K : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hμ.ne', hγ.ne', hK2]
          ring
        linarith
      have hρ_nn : 0 ≤ ρ := by positivity
      calc G (restartedFISTA γ F J K x₀ (m + 1)) - G xStar
          ≤ ρ * (G (restartedFISTA γ F J K x₀ m) - G xStar) := hcontr
        _ ≤ ρ * (ρ ^ m * (G x₀ - G xStar)) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (m + 1) * (G x₀ - G xStar) := by rw [pow_succ']; ring
  refine ⟨fun m ↦ ⟨hmem m, hrate m⟩, fun hρ1 ↦ ?_⟩
  have hgeom : Tendsto (fun m : ℕ ↦ ρ ^ m * (G x₀ - G xStar)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ1).mul_const
      (G x₀ - G xStar)
  have hgap : Tendsto (fun m ↦ G (restartedFISTA γ F J K x₀ m) - G xStar) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ sub_nonneg.mpr (hmin (hmem m))) hrate hgeom
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (G xStar)

end ChambolleDossalAndRestart

section UniversalGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `(M, ν)`-Hölder continuity of the gradient operator `F` on a set `s`. -/
def IsHolderSmoothOn (s : Set H) (F : H → H) (M ν : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖F y - F x‖ ≤ M * ‖y - x‖ ^ ν

/-- **Hölder gradient descent lemma ([nesterov2015], Lemma 1).**
If `f` has `(M, ν)`-Hölder continuous gradient `F`
on a convex set `s` (`ν ∈ [0, 1]`, `M ≥ 0`), then for all `x, y ∈ s`,
`f y ≤ f x + ⟪F x, y - x⟫_ℝ + (M / (1 + ν)) * ‖y - x‖ ^ (1 + ν)`. -/
@[main_result, cite nesterov2015 "Lemma 1, Hölder gradient upper bound" (relation := exact),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Hölder upper model O(r^(1+nu))")]
theorem proximalGradient_holder_descent_le {f : H → ℝ} {F : H → H} {s : Set H} {M ν : ℝ}
    (hs : Convex ℝ s) (hF : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hH : IsHolderSmoothOn s F M ν) (_hM : 0 ≤ M) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    {x y : H} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + ⟪F x, y - x⟫_ℝ + (M / (1 + ν)) * ‖y - x‖ ^ (1 + ν) := by
  let d := y - x
  let z := fun t : ℝ ↦ x + t • d
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  let Q := fun t : ℝ ↦ f (z t) - t * ⟪F x, d⟫_ℝ - (M / (1 + ν)) * ‖d‖ ^ (1 + ν) * t ^ (1 + ν)
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z t ∈ s := by
    rw [show z t = (1 - t) • x + t • y by dsimp [z, d]; module]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hQ_cont : ContinuousOn Q (Set.Icc 0 1) := by
    have hfz : ContinuousOn (fun t ↦ f (z t)) (Set.Icc 0 1) := fun t ht ↦
      ((hF _ (hz t ht)).continuousAt.comp
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt)).continuousWithinAt
    have hlin : ContinuousOn (fun t : ℝ ↦ t * ⟪F x, d⟫_ℝ) (Set.Icc 0 1) :=
      (continuous_id.mul continuous_const).continuousOn
    have hpow : ContinuousOn (fun t : ℝ ↦ (M / (1 + ν)) * ‖d‖ ^ (1 + ν) * t ^ (1 + ν))
        (Set.Icc 0 1) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h1ν_pos.le)).continuousOn
    exact (hfz.sub hlin).sub hpow
  have hQ_deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt Q (⟪F (z t) - F x, d⟫_ℝ - M * ‖d‖ ^ (1 + ν) * t ^ ν) t := by
    have hd : HasDerivAt z d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hcomp := (hF _ (hz t (Ioo_subset_Icc_self ht))).comp_hasDerivAt t hd
    have hlin := (hasDerivAt_id' t).mul_const ⟪F x, d⟫_ℝ
    have hrpow := (Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl ht.1.ne')).const_mul
      ((M / (1 + ν)) * ‖d‖ ^ (1 + ν))
    convert (hcomp.sub hlin).sub hrpow using 1
    · rfl
    · have h1ν_ne : 1 + ν ≠ 0 := h1ν_pos.ne'
      simp only [inner_sub_left, innerSL_apply_apply, one_mul, add_sub_cancel_left]
      field_simp [h1ν_ne]
  have hanti : AntitoneOn Q (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hQ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hQ_deriv t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ht
    rw [(hQ_deriv t ht').deriv]
    have hlip : ‖F (z t) - F x‖ ≤ M * (t ^ ν * ‖d‖ ^ ν) := by
      have h := hH x hx (z t) (hz t (Ioo_subset_Icc_self ht'))
      rw [show z t - x = t • d by dsimp [z]; abel, norm_smul,
        Real.norm_of_nonneg ht'.1.le] at h
      rwa [Real.mul_rpow ht'.1.le (norm_nonneg d)] at h
    have hinner := (real_inner_le_norm (F (z t) - F x) d).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg d))
    have hnorm_pow : ‖d‖ ^ ν * ‖d‖ = ‖d‖ ^ (1 + ν) := by
      by_cases hd0 : ‖d‖ = 0
      · rw [hd0, mul_zero, Real.zero_rpow h1ν_pos.ne']
      · rw [show (1 + ν : ℝ) = ν + 1 by ring,
          Real.rpow_add (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)), Real.rpow_one]
    have hcalc : M * (t ^ ν * ‖d‖ ^ ν) * ‖d‖ = M * ‖d‖ ^ (1 + ν) * t ^ ν := by
      rw [mul_assoc, mul_assoc, hnorm_pow]
      ring
    linarith
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [Q, z, zero_smul, one_smul, add_zero, zero_mul, one_mul, Real.one_rpow,
    Real.zero_rpow h1ν_pos.ne', mul_zero, sub_zero, d] at h
  rw [show x + (y - x) = y by abel] at h
  linarith

/-- **Nesterov's inexact quadratic upper-model lemma ([nesterov2015], Lemma 2).**
For any `(M, ν)` Hölder-smooth convex function with `ν ∈ [0, 1)` and any accuracy `δ > 0`,
setting `Mδ := ((1 - ν) / ((1 + ν) * δ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν))` gives the
uniform quadratic majorant `(M / (1 + ν)) * r ^ (1 + ν) ≤ (Mδ / 2) * r ^ 2 + δ / 2`
for all `r ≥ 0`. -/
@[main_result, cite nesterov2015 "Lemma 2, inexact quadratic majorant for Hölder smoothness"
  (relation := exact),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Exact additive delta/2 quadratic upper model")]
theorem proximalGradient_inexact_quadratic_majorant_le {M ν δ r : ℝ}
    (hM : 0 ≤ M) (hν : ν ∈ Set.Ico (0 : ℝ) 1) (hδ : 0 < δ) (hr : 0 ≤ r) :
    let Mδ := ((1 - ν) / ((1 + ν) * δ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν))
    (M / (1 + ν)) * r ^ (1 + ν) ≤ (Mδ / 2) * r ^ 2 + δ / 2 := by
  dsimp only
  set Mδ := ((1 - ν) / ((1 + ν) * δ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν))
  have h1ν : 0 < 1 + ν := by linarith [hν.1]
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν.2
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · simp only [zero_div, zero_mul]
    positivity
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [Real.zero_rpow h1ν.ne', mul_zero]
    positivity
  have hMδ_pos : 0 < Mδ := by positivity
  let α : ℝ := (1 + ν) / 2
  let β : ℝ := (1 - ν) / 2
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hαβ : α + β = 1 := by dsimp [α, β]; ring
  let A : ℝ := (Mδ / (1 + ν)) * r ^ 2
  let B : ℝ := δ / (1 - ν)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hym := Real.geom_mean_le_arith_mean2_weighted hα0 hβ0 hA0 hB0 hαβ
  have hpow_r : (r ^ 2) ^ ((1 + ν) / 2) = r ^ (1 + ν) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
    ring_nf
  have hpow_coeff : (Mδ / (1 + ν)) ^ ((1 + ν) / 2) * (δ / (1 - ν)) ^ ((1 - ν) / 2) =
      M / (1 + ν) := by
    have h1 : Mδ / (1 + ν) =
        ((1 - ν) / δ) ^ ((1 - ν) / (1 + ν)) * (M / (1 + ν)) ^ (2 / (1 + ν)) := by
      have hdiv : (1 + ν) ^ ((1 - ν) / (1 + ν)) * (1 + ν) =
          (1 + ν) ^ (2 / (1 + ν)) := by
        calc (1 + ν) ^ ((1 - ν) / (1 + ν)) * (1 + ν)
            = (1 + ν) ^ ((1 - ν) / (1 + ν)) * (1 + ν) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (1 + ν) ^ ((1 - ν) / (1 + ν) + 1) := (Real.rpow_add h1ν _ _).symm
          _ = (1 + ν) ^ (2 / (1 + ν)) := by
              congr 1; field_simp [h1ν.ne']; ring
      calc Mδ / (1 + ν)
          = (((1 - ν) / δ) / (1 + ν)) ^ ((1 - ν) / (1 + ν)) *
              M ^ (2 / (1 + ν)) / (1 + ν) := by
              dsimp [Mδ]
              rw [div_div, mul_comm δ (1 + ν)]
        _ = ((1 - ν) / δ) ^ ((1 - ν) / (1 + ν)) / (1 + ν) ^ ((1 - ν) / (1 + ν)) *
              M ^ (2 / (1 + ν)) / (1 + ν) := by
              rw [Real.div_rpow (by positivity) h1ν.le]
        _ = ((1 - ν) / δ) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν)) /
              ((1 + ν) ^ ((1 - ν) / (1 + ν)) * (1 + ν)) := by field_simp
        _ = ((1 - ν) / δ) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν)) /
              (1 + ν) ^ (2 / (1 + ν)) := by rw [hdiv]
        _ = ((1 - ν) / δ) ^ ((1 - ν) / (1 + ν)) *
              (M ^ (2 / (1 + ν)) / (1 + ν) ^ (2 / (1 + ν))) := by ring
        _ = ((1 - ν) / δ) ^ ((1 - ν) / (1 + ν)) * (M / (1 + ν)) ^ (2 / (1 + ν)) := by
              rw [← Real.div_rpow hM h1ν.le]
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have he1 : (1 - ν) / (1 + ν) * ((1 + ν) / 2) = (1 - ν) / 2 := by
      field_simp [h1ν.ne']
    have he2 : 2 / (1 + ν) * ((1 + ν) / 2) = 1 := by field_simp [h1ν.ne']
    rw [he1, he2, Real.rpow_one]
    have hinv : ((1 - ν) / δ) ^ ((1 - ν) / 2) * (δ / (1 - ν)) ^ ((1 - ν) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have hc : ((1 - ν) / δ) * (δ / (1 - ν)) = 1 := by field_simp [h1mν.ne', hδ.ne']
      rw [hc, Real.one_rpow]
    calc (((1 - ν) / δ) ^ ((1 - ν) / 2) * (M / (1 + ν))) * (δ / (1 - ν)) ^ ((1 - ν) / 2)
        = (M / (1 + ν)) * (((1 - ν) / δ) ^ ((1 - ν) / 2) * (δ / (1 - ν)) ^ ((1 - ν) / 2)) := by
            ring
      _ = M / (1 + ν) := by rw [hinv, mul_one]
  have hlhs : A ^ α * B ^ β = (M / (1 + ν)) * r ^ (1 + ν) := by
    dsimp [A, B, α, β]
    rw [Real.mul_rpow (by positivity) (by positivity), hpow_r]
    calc ((Mδ / (1 + ν)) ^ ((1 + ν) / 2) * r ^ (1 + ν)) * (δ / (1 - ν)) ^ ((1 - ν) / 2)
        = ((Mδ / (1 + ν)) ^ ((1 + ν) / 2) * (δ / (1 - ν)) ^ ((1 - ν) / 2)) * r ^ (1 + ν) := by
            ring
      _ = (M / (1 + ν)) * r ^ (1 + ν) := by rw [hpow_coeff]
  have hrhs : α * A + β * B = (Mδ / 2) * r ^ 2 + δ / 2 := by
    dsimp [A, B, α, β]
    field_simp [h1ν.ne', h1mν.ne']
  linarith

/-- Universal proximal gradient sequence `(x, L, δ)` satisfying the adaptive inexact
upper model `f (x (k + 1)) ≤ f (x k) + ⟪F (x k), x (k + 1) - x k⟫_ℝ +
(L k / 2) * ‖x (k + 1) - x k‖^2 + δ k / 2` for composite objective `f + g` on `s`. -/
def IsUniversalProxGradSeq (f g : H → ℝ) (F : H → H) (s : Set H)
    (x : ℕ → H) (L δ : ℕ → ℝ) : Prop :=
  (∀ k, 0 < L k) ∧
  (∀ k, 0 ≤ δ k) ∧
  (∀ k, ∃ J : H → H, (subdifferentialOn g s).IsResolvent ((L k)⁻¹) J ∧
    x (k + 1) = Splitting.forwardBackwardStep ((L k)⁻¹) F J (x k)) ∧
  (∀ k, f (x (k + 1)) ≤ f (x k) + ⟪F (x k), x (k + 1) - x k⟫_ℝ +
    (L k / 2) * ‖x (k + 1) - x k‖ ^ 2 + δ k / 2)

/-- **Universal proximal gradient ergodic convergence ([nesterov2015], Theorem 1).**
If at every iteration `k` the trial curvature `L k > 0` satisfies the inexact upper-model test
with accuracy `δ k ≥ 0`, then the `L⁻¹`-weighted average `xBar N` achieves the universal
ergodic bound `(‖x 0 - xStar‖^2 / 2 + ∑ δ k / (2 L k)) / ∑ (L k)⁻¹` with no prior
knowledge of `(M_ν, ν)`. -/
@[main_result, cite nesterov2015 "Theorem 1, universal primal-gradient complexity bound"
  (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := ergodic)
    (rate := "O((||x0-x*||^2 + sum delta_k/L_k) / sum 1/L_k)")]
theorem proximalGradient_universal_ergodic_gap_le {f g : H → ℝ} {F : H → H} {s : Set H}
    {x : ℕ → H} {L δ : ℕ → ℝ} (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hF : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hu : IsUniversalProxGradSeq f g F s x L δ)
    (hx₀ : x 0 ∈ s) {xStar : H} (hxStar : xStar ∈ s) {N : ℕ} (hN : 1 ≤ N) :
    let W := ∑ k ∈ range N, (L k)⁻¹
    let xBar := W⁻¹ • ∑ k ∈ range N, (L k)⁻¹ • x (k + 1)
    0 < W ∧ xBar ∈ s ∧
      (f xBar + g xBar) - (f xStar + g xStar) ≤
        (‖x 0 - xStar‖ ^ 2 / 2 + ∑ k ∈ range N, δ k / (2 * L k)) / W := by
  dsimp only
  set W := ∑ k ∈ range N, (L k)⁻¹
  have hmem : ∀ k, x k ∈ s := by
    intro k
    cases k with
    | zero => exact hx₀
    | succ k =>
      obtain ⟨J, hJ, hstep⟩ := hu.2.2.1 k
      rw [hstep]
      exact ((SetValuedOperator.mem_resolvent_iff (inv_pos.mpr (hu.1 k)).ne').mp
        (hJ (x k - (L k)⁻¹ • F (x k)))).1
  have h3pt : ∀ k, (L k)⁻¹ * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) ≤
      (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / 2 + δ k / (2 * L k) := by
    intro k
    obtain ⟨J, hJ, hstep⟩ := hu.2.2.1 k
    have hLk : 0 < L k := hu.1 k
    have hγ : 0 < (L k)⁻¹ := inv_pos.mpr hLk
    have hr : L k • (x k - (L k)⁻¹ • F (x k) - x (k + 1)) ∈
        subdifferentialOn g s (x (k + 1)) := by
      have h0 : ((L k)⁻¹)⁻¹ = L k := inv_inv (L k)
      have hmem_res := (SetValuedOperator.mem_resolvent_iff hγ.ne').mp
        (hJ (x k - (L k)⁻¹ • F (x k)))
      dsimp [Splitting.forwardBackwardStep] at hstep
      rwa [← hstep, h0] at hmem_res
    have hsubg := mul_le_mul_of_nonneg_left (hr.2 xStar hxStar) hγ.le
    have hconv_f : ⟪F (x k), xStar - x k⟫_ℝ ≤ f xStar - f (x k) := by
      simpa only [innerSL_apply_apply] using
        hf.fderiv_apply_sub_le (hmem k) hxStar (hF (x k) (hmem k))
    have he : (L k)⁻¹ * ⟪L k • (x k - (L k)⁻¹ • F (x k) - x (k + 1)), xStar - x (k + 1)⟫_ℝ =
        ⟪x k - x (k + 1), xStar - x (k + 1)⟫_ℝ - (L k)⁻¹ * ⟪F (x k), xStar - x (k + 1)⟫_ℝ := by
      rw [real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul,
        show x k - (L k)⁻¹ • F (x k) - x (k + 1) = (x k - x (k + 1)) - (L k)⁻¹ • F (x k) by abel,
        inner_sub_left, real_inner_smul_left]
    rw [mul_add, he] at hsubg
    have hmodel := hu.2.2.2 k
    have hcancel : ⟪F (x k), x (k + 1) - x k⟫_ℝ - ⟪F (x k), xStar - x k⟫_ℝ =
        -⟪F (x k), xStar - x (k + 1)⟫_ℝ := by
      rw [← inner_sub_right, show x (k + 1) - x k - (xStar - x k) = -(xStar - x (k + 1)) by abel,
        inner_neg_right]
    have hm2 : f (x (k + 1)) + g (x (k + 1)) - (f xStar + g xStar) ≤
        -⟪F (x k), xStar - x (k + 1)⟫_ℝ + (L k / 2) * ‖x (k + 1) - x k‖ ^ 2 + δ k / 2 +
          (g (x (k + 1)) - g xStar) := by linarith
    have hm_scaled := mul_le_mul_of_nonneg_left hm2 hγ.le
    have hnorm : ‖x k - xStar‖ ^ 2 =
        ‖x (k + 1) - x k‖ ^ 2 - 2 * ⟪x k - x (k + 1), xStar - x (k + 1)⟫_ℝ +
          ‖x (k + 1) - xStar‖ ^ 2 := by
      rw [show x k - xStar = (x k - x (k + 1)) - (xStar - x (k + 1)) by abel, norm_sub_sq_real,
        norm_sub_rev (x k) (x (k + 1)), norm_sub_rev xStar (x (k + 1))]
    have hq1 : (L k)⁻¹ * ((L k / 2) * ‖x (k + 1) - x k‖ ^ 2) = ‖x (k + 1) - x k‖ ^ 2 / 2 := by
      field_simp [hLk.ne']
    have hq2 : (L k)⁻¹ * (δ k / 2) = δ k / (2 * L k) := by field_simp [hLk.ne']
    linarith [hsubg, hm_scaled, hnorm, hq1, hq2]
  have htel : ∑ k ∈ range N, (L k)⁻¹ * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) ≤
      ‖x 0 - xStar‖ ^ 2 / 2 + ∑ k ∈ range N, δ k / (2 * L k) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ range N) ↦ h3pt k
    have htele : ∀ M : ℕ, ∑ k ∈ range M, ((‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / 2) =
        (‖x 0 - xStar‖ ^ 2 - ‖x M - xStar‖ ^ 2) / 2 := by
      intro M
      induction M with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        ring
    rw [Finset.sum_add_distrib, htele N] at hsum
    linarith [sq_nonneg ‖x N - xStar‖]
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hu.1 k)) ⟨0, mem_range.mpr hN⟩
  have hsum1 : ∑ k ∈ range N, W⁻¹ * (L k)⁻¹ = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hW_pos.ne']
  have hwnn : ∀ k ∈ range N, 0 ≤ W⁻¹ * (L k)⁻¹ := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hW_pos.le) (inv_nonneg.mpr (hu.1 k).le)
  have hxBar_mem : W⁻¹ • ∑ k ∈ range N, (L k)⁻¹ • x (k + 1) ∈ s := by
    have hs := hg.1.sum_mem hwnn hsum1 fun k _ ↦ hmem (k + 1)
    rwa [show (∑ k ∈ range N, (W⁻¹ * (L k)⁻¹) • x (k + 1)) =
        W⁻¹ • ∑ k ∈ range N, (L k)⁻¹ • x (k + 1) by
      rw [smul_sum]; refine sum_congr rfl fun k _ ↦ mul_smul _ _ _] at hs
  have hf_jensen := hf.map_sum_le hwnn hsum1 fun k _ ↦ hmem (k + 1)
  have hg_jensen := hg.map_sum_le hwnn hsum1 fun k _ ↦ hmem (k + 1)
  simp only [smul_eq_mul] at hf_jensen hg_jensen
  have hpt : (∑ k ∈ range N, (W⁻¹ * (L k)⁻¹) • x (k + 1)) =
      W⁻¹ • ∑ k ∈ range N, (L k)⁻¹ • x (k + 1) := by
    rw [smul_sum]; exact sum_congr rfl fun k _ ↦ mul_smul _ _ _
  rw [hpt] at hf_jensen hg_jensen
  have hgap : (f (W⁻¹ • ∑ k ∈ range N, (L k)⁻¹ • x (k + 1)) +
        g (W⁻¹ • ∑ k ∈ range N, (L k)⁻¹ • x (k + 1))) - (f xStar + g xStar) ≤
      W⁻¹ * ∑ k ∈ range N, (L k)⁻¹ * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
    calc _ ≤ (∑ k ∈ range N, W⁻¹ * (L k)⁻¹ * f (x (k + 1))) +
              (∑ k ∈ range N, W⁻¹ * (L k)⁻¹ * g (x (k + 1))) - 1 * (f xStar + g xStar) := by
            linarith
      _ = (∑ k ∈ range N, W⁻¹ * (L k)⁻¹ * (f (x (k + 1)) + g (x (k + 1)))) -
            (∑ k ∈ range N, W⁻¹ * (L k)⁻¹) * (f xStar + g xStar) := by
            rw [hsum1, ← sum_add_distrib]
            refine congrArg₂ (· - ·) (sum_congr rfl fun k _ ↦ by ring) rfl
      _ = W⁻¹ * ∑ k ∈ range N,
            (L k)⁻¹ * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
            rw [sum_mul, ← sum_sub_distrib, mul_sum]
            refine sum_congr rfl fun k _ ↦ by ring
  refine ⟨hW_pos, hxBar_mem, hgap.trans ?_⟩
  rw [le_div_iff₀ hW_pos]
  have hmul : (W⁻¹ * ∑ k ∈ range N, (L k)⁻¹ *
        ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar))) * W =
      ∑ k ∈ range N, (L k)⁻¹ * ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
    field_simp [hW_pos.ne']
  linarith
end UniversalGradient
end OptimizationDynamics

