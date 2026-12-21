/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.SmoothGradient
public import OptimizationDynamics.Convergence.Distributed.Extra
import OptimizationDynamics.Convergence.Distributed.DecentralizedProximal

/-!
# Extended EXTRA Convergence: Convex Ergodic Rates and Average-Iterate Bounds (`21.10`)

Complements `OptimizationDynamics.Convergence.Distributed.Extra` (`[shi2015]`) and
`OptimizationDynamics.Convergence.Distributed.DecentralizedProximal` (`[shi2015b]`) over an
arbitrary real Hilbert space `H`:

* **Non-strongly-convex EXTRA ergodic convergence** (`[shi2015]`, Theorem 3.1):
  `extra_ergodic_convex_convergence` derives exact `O(1 / K²)` consensus energy decay and
  `O(1 / K)` ergodic objective error convergence for smooth convex local objectives under constant
  stepsize `0 < α ≤ (1 - ρ) / (2 L)`.
* **Common-average ergodic objective gap** (`[shi2015]`, Corollary 3.2):
  `extra_avg_objective_gap_rate` establishes a clean one-sided `O(1 / K)` suboptimality bound on
  `fAvg f (avgVec x̄_K) - fAvg f xStar` evaluated at the common global average iterate.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed Matrix
open scoped InnerProductSpace

section ExtraConvex

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Nonempty V] in
/-- Every `extraTrajectory` is an instance of `IsPGExtra` with zero nonsmooth term `g = 0` and
zero subgradients `u = 0`. -/
private lemma extraTrajectory_isPGExtra {W : Matrix V V ℝ} {α : ℝ} {f : V → H → ℝ} {F : V → H → H}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (x₀ : V → H) :
    IsPGExtra W α f (fun _ _ ↦ 0) F (extraTrajectory W F α x₀) (fun _ _ ↦ 0) := by
  refine ⟨hf, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun i ↦ ?_, fun k i ↦ ?_⟩
  · change mixVec W x₀ i - α • F i (x₀ i) = mixVec W x₀ i - α • (F i (x₀ i) + 0)
    simp
  · change extraTrajectory W F α x₀ (k + 1) i +
        mixVec W (extraTrajectory W F α x₀ (k + 1)) i -
        mixVec (wTilde W) (extraTrajectory W F α x₀ k) i -
        α • (F i (extraTrajectory W F α x₀ (k + 1) i) - F i (extraTrajectory W F α x₀ k i)) =
      extraTrajectory W F α x₀ (k + 1) i +
        mixVec W (extraTrajectory W F α x₀ (k + 1)) i -
        mixVec (wTilde W) (extraTrajectory W F α x₀ k) i -
        α • (F i (extraTrajectory W F α x₀ (k + 1) i) - F i (extraTrajectory W F α x₀ k i) + 0 - 0)
    simp

/-- **EXTRA non-strongly-convex ergodic convergence (`21.10`, [shi2015], Theorem 3.1).**
For convex `L`-smooth local objectives `f i : H → ℝ` on an arbitrary real Hilbert space `H`
(without strong convexity!) over a network with symmetric doubly stochastic mixing matrix `W`
having spectral mixing gap `ρ ∈ [0, 1)`, constant-stepsize EXTRA with
`0 < α ≤ (1 - ρ) / (2 L)` achieves `O(1 / K²)` consensus energy decay and `O(1 / K)` ergodic
objective error on `x̄_K = K⁻¹ ∑_{k=1}^K x_k`.

This formalization differs from [shi2015] Theorem 3.1 by reducing smooth EXTRA to `IsPGExtra`
with `g = 0` and instantiating `pg_extra_ergodic_convergence` over an arbitrary real Hilbert
space `H`. -/
@[main_result, cite shi2015 "Theorem 3.1, O(1/K) ergodic convergence of EXTRA for convex f"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := ergodic)
    (rate := "O(1/K²) consensus energy and O(1/K) ergodic objective error")]
theorem extra_ergodic_convex_convergence {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {α : ℝ} (hα_pos : 0 < α)
    {f : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hα_ub : α * (L : ℝ) ≤ (1 - ρ) / 2)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    (x₀ : V → H) :
    let S := spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    let x := extraTrajectory W F α x₀
    ∃ qStar : V → H,
      (∑ i : V, qStar i = 0) ∧
      mixVec S qStar = -(fun i ↦ α • F i xStar) ∧
      ∀ K : ℕ, 0 < K →
        let xBar : V → H := fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : V, ‖x₀ i - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : V, ‖mixVec S x₀ i - qStar i‖ ^ 2
        consensusEnergy xBar ≤ 16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) ∧
        |∑ i : V, f i (xBar i) - ∑ i : V, f i xStar| ≤
          (V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)))) / (K : ℝ) := by
  have huStar_sum : ∑ i : V, (F i xStar + (0 : H)) = 0 := by
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h := congrArg (fun z : H ↦ (Fintype.card V : ℝ) • z) hxStar
    simp only [FAvg, avgVec, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, smul_zero] at h
    simpa only [add_zero] using h
  have hpg := extraTrajectory_isPGExtra (W := W) (α := α) (F := F) hf x₀
  obtain ⟨qStar, hq1, hq2, hq3⟩ := pg_extra_ergodic_convergence hW hα_pos hf
    (fun _ ↦ convexOn_const 0 convex_univ) hF hL hα_ub huStar_sum
    (fun _ _ ↦ by simp) hpg
  refine ⟨qStar, hq1, by simpa only [add_zero] using hq2, fun K hK ↦ ?_⟩
  have hx0 : extraTrajectory W F α x₀ 0 = x₀ := rfl
  simpa only [add_zero, hx0] using hq3 K hK

/-- **EXTRA common-average `O(1 / K)` objective suboptimality (`21.10`, [shi2015],
Corollary 3.2).**
Evaluating the global average objective `fAvg f` at the common consensus average
`avgVec x̄_K = |V|⁻¹ ∑_i x̄_{K,i}` yields an explicit one-sided `O(1 / K)` suboptimality bound
without strong convexity on an arbitrary real Hilbert space `H`.

This formalization differs from [shi2015] Corollary 3.2 by transferring the node-wise ergodic
bound from `extra_ergodic_convex_convergence` to the common average via `L`-smoothness,
convexity, and the `O(1 / K²)` consensus energy decay. -/
@[main_result, cite shi2015 "Corollary 3.2, O(1/K) common-average objective gap of EXTRA"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := ergodic)
    (rate := "O(1/K) global-average ergodic objective gap")]
theorem extra_avg_objective_gap_rate {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {α : ℝ} (hα_pos : 0 < α)
    {f : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i)) (hL_pos : 0 < (L : ℝ))
    (hα_ub : α * (L : ℝ) ≤ (1 - ρ) / 2)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    (x₀ : V → H) :
    let S := spectralMatrix W hW.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    let x := extraTrajectory W F α x₀
    ∃ qStar : V → H,
      ∀ K : ℕ, 0 < K →
        let xBar : V → H := fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : V, ‖x₀ i - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : V, ‖mixVec S x₀ i - qStar i‖ ^ 2
        fAvg f (avgVec xBar) - fAvg f xStar ≤
          (Fintype.card V : ℝ)⁻¹ *
            (2 * (V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)))) / (K : ℝ) +
              8 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ) +
              16 * (L : ℝ) * V₀ / ((1 - ρ) * (K : ℝ) ^ 2)) := by
  obtain ⟨qStar, hqStar_sum, hSq, hbd⟩ :=
    extra_ergodic_convex_convergence hW hα_pos hf hF hL hα_ub hxStar x₀
  refine ⟨qStar, fun K hK ↦ ?_⟩
  intro xBar V₀
  obtain ⟨hcons, hobj⟩ := hbd K hK
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_Fstar : ∑ i : V, F i xStar = 0 := by
    have h := congrArg (fun z : H ↦ (Fintype.card V : ℝ) • z) hxStar
    simp only [FAvg, avgVec, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, smul_zero] at h
    exact h
  have hdiff_i_clean (i : V) :
      f i (avgVec xBar) - f i xStar ≤
        2 * (f i (xBar i) - f i xStar) - 2 * ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ -
          ⟪F i xStar, avgVec xBar - xStar⟫_ℝ + (L : ℝ) * ‖xBar i - avgVec xBar‖ ^ 2 := by
    have hdesc := descentLemma convex_univ (Set.mem_univ (xBar i)) (Set.mem_univ (avgVec xBar))
      (fun y _ ↦ hF i y) (hL i).lipschitzOnWith
    have hcoer := smoothConvex_interpolationInequality (hf i) (hF i) (hL i) hL_pos
      xStar (xBar i)
    have hmid : ⟪F i (xBar i) - F i xStar, avgVec xBar - xBar i⟫_ℝ ≤
        (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ ^ 2 / 2 +
          (L : ℝ) * ‖avgVec xBar - xBar i‖ ^ 2 / 2 := by
      have hcs := real_inner_le_norm (F i (xBar i) - F i xStar) (avgVec xBar - xBar i)
      have hsq : 0 ≤ (Real.sqrt (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ -
          Real.sqrt (L : ℝ) * ‖avgVec xBar - xBar i‖) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ -
          Real.sqrt (L : ℝ) * ‖avgVec xBar - xBar i‖) ^ 2 =
          (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ ^ 2 + (L : ℝ) * ‖avgVec xBar - xBar i‖ ^ 2 -
            2 * ‖F i (xBar i) - F i xStar‖ * ‖avgVec xBar - xBar i‖ := by
        have hrt : Real.sqrt (L : ℝ)⁻¹ * Real.sqrt (L : ℝ) = 1 := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne', Real.sqrt_one]
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hL_pos.le),
          Real.sq_sqrt hL_pos.le]
        calc _ = (L : ℝ)⁻¹ * ‖F i (xBar i) - F i xStar‖ ^ 2 +
              (L : ℝ) * ‖avgVec xBar - xBar i‖ ^ 2 -
              2 * (Real.sqrt (L : ℝ)⁻¹ * Real.sqrt (L : ℝ)) *
                ‖F i (xBar i) - F i xStar‖ * ‖avgVec xBar - xBar i‖ := by ring
          _ = _ := by rw [hrt]; ring
      linarith
    have hsplit_inner : ⟪F i (xBar i), avgVec xBar - xBar i⟫_ℝ =
        ⟪F i xStar, avgVec xBar - xBar i⟫_ℝ +
          ⟪F i (xBar i) - F i xStar, avgVec xBar - xBar i⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    have hrev : ‖avgVec xBar - xBar i‖ = ‖xBar i - avgVec xBar‖ := norm_sub_rev _ _
    have hneg_inner : ⟪F i xStar, avgVec xBar - xBar i⟫_ℝ =
        -⟪F i xStar, xBar i - avgVec xBar⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    have h0 : ⟪F i xStar, xBar i - xStar⟫_ℝ =
        ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ + ⟪F i xStar, avgVec xBar - xStar⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hrev_sq : ‖avgVec xBar - xBar i‖ ^ 2 = ‖xBar i - avgVec xBar‖ ^ 2 := by rw [hrev]
    rw [hrev_sq] at hdesc hmid
    linarith [hdesc, hcoer, hmid, hsplit_inner, hneg_inner, h0]
  have hsum_zero : ∑ i : V, ⟪F i xStar, avgVec xBar - xStar⟫_ℝ = 0 := by
    rw [← sum_inner, hsum_Fstar, inner_zero_left]
  have hcross_bd : -∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ ≤
      4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ) := by
    have hcs1 : |∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ| ≤
        ∑ i : V, ‖F i xStar‖ * ‖xBar i - avgVec xBar‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
    have hcs2 : (∑ i : V, ‖F i xStar‖ * ‖xBar i - avgVec xBar‖) ^ 2 ≤
        (∑ i : V, ‖F i xStar‖ ^ 2) * consensusEnergy xBar := by
      simpa only [consensusEnergy] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ ‖F i xStar‖) (fun i ↦ ‖xBar i - avgVec xBar‖)
    have hprod : (∑ i : V, ‖F i xStar‖ ^ 2) * consensusEnergy xBar ≤
        (4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hcons
        (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖F i xStar‖)
      refine h1.trans ?_
      have hnn : 0 ≤ (∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      rw [div_pow, mul_pow, Real.sq_sqrt hnn]
      field_simp [hK_pos.ne', h1ρ.ne']; dsimp only [V₀]; ring_nf; linarith
    have habs := hcs1.trans (le_of_sq_le_sq (hcs2.trans hprod) (by positivity))
    linarith [(abs_le.mp habs).1]
  have hobj_ub : ∑ i : V, f i (xBar i) - ∑ i : V, f i xStar ≤
      (V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)))) / (K : ℝ) :=
    (abs_le.mp hobj).2
  have hsum_le : ∑ i : V, f i (avgVec xBar) - ∑ i : V, f i xStar ≤
      2 * (∑ i : V, f i (xBar i) - ∑ i : V, f i xStar) +
        2 * (-∑ i : V, ⟪F i xStar, xBar i - avgVec xBar⟫_ℝ) +
        (L : ℝ) * consensusEnergy xBar := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiff_i_clean i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [hsum_zero, sub_zero] at hs
    have hce_def : ∑ i : V, ‖xBar i - avgVec xBar‖ ^ 2 = consensusEnergy xBar := rfl
    rw [hce_def] at hs
    linarith
  have hLcons : (L : ℝ) * consensusEnergy xBar ≤ 16 * (L : ℝ) * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hcons hL_pos.le
    linarith [show (L : ℝ) * (16 * V₀ / ((1 - ρ) * (K : ℝ) ^ 2)) =
      16 * (L : ℝ) * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) by ring]
  have htot : ∑ i : V, f i (avgVec xBar) - ∑ i : V, f i xStar ≤
      2 * (V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)))) / (K : ℝ) +
        8 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ) +
        16 * (L : ℝ) * V₀ / ((1 - ρ) * (K : ℝ) ^ 2) := by
    have h2div : 2 * ((V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)))) /
        (K : ℝ)) = 2 * (V₀ / α + 4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ)))) /
        (K : ℝ) := by ring
    have h8div : 2 * (4 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ)) =
        8 * Real.sqrt ((∑ i : V, ‖F i xStar‖ ^ 2) * (V₀ / (1 - ρ))) / (K : ℝ) := by ring
    linarith
  have hscaled := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
  dsimp only [fAvg]
  rw [mul_sub] at hscaled
  exact hscaled

end ExtraConvex

end

end OptimizationDynamics.Convergence.Distributed
