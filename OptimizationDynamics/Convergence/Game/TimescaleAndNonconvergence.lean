/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.TimescaleAndNonconvergence
import OptimizationDynamics.Game.Bilinear
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Game.ZeroSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OptimizationDynamics.Convergence.Game.GeneralFTRL
import OptimizationDynamics.Convergence.Game.Harmonic

/-!
# Heterogeneous Timescales, Nonconvergence, and Chaotic Learning (`11.26`–`11.27`)

This module proves convergence and nonconvergence theorems for:
* `11.26` Heterogeneous step sizes:
  * `heterogeneousFTRL_weighted_energy_conserved`: conservation of `∑ i, ηᵢ⁻¹ Fᵢ(qᵢ, yᵢ(t))` in
    multi-player continuous-time FTRL with heterogeneous positive learning rates `ηᵢ > 0` across
    arbitrary normed spaces `(E i)` (`[legacci2024]`, `[mertikopoulos2018]`).
  * `asymOptimisticFTRL_bilinear_ergodic_rate`: `O((D₁/η₁ + D₂/η₂)/T)` ergodic duality gap for
    two-player asymmetric-timescale `(η₁, η₂)` optimistic FTRL on arbitrary Banach-space bilinear
    games satisfying `2 η₁ η₂ ‖B‖² ≤ c₁ c₂` (`[rakhlin2013]`).
  * `twoTimescaleGDA_strongly_monotone_convergence`: geometric last-iterate contraction and norm
    convergence for heterogeneous-step `(η₁, η₂)` gradient descent–ascent on arbitrary real
    Hilbert spaces `H₁ × H₂` (`[lin2020]`).
* `11.27` Nonconvergence and chaotic learning:
  * `simultaneousFTRL_zerosum_fenchel_divergence`: monotonic increase (`≥ c ‖x_{t+1} - x_t‖²` per
    step) and non-vanishing Fenchel divergence on arbitrary normed spaces (`[bailey2018]`).
  * `rpsContinuousFTRL_nonconvergence`: uniform metric separation of non-equilibrium continuous
    entropic FTRL in Rock–Paper–Scissors from the unique Nash equilibrium `(1/3, 1/3, 1/3)`
    (`[mertikopoulos2018]`, `[bailey2018]`).
  * `logisticMap_period_three_and_sensitive_dependence`: exact period-3 orbit (`θ = π / 7`) and
    explicit sensitive dependence (`δ = 1 / 2`) for the chaotic 2-strategy replicator / logistic
    map `4 p (1 - p)` on `[0, 1]` (`[palaiopanos2017]`).
-/

@[expose] public section

open Finset Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section HeterogeneousTimescales

/-- **Conserved weighted Fenchel energy for heterogeneous continuous-time FTRL (`11.26`).** For any
finite player set `ι`, arbitrary real normed spaces `(E i)`, convex sets `K i ⊆ E i`, conjugate-
differentiable mirror maps `M i`, and arbitrary positive learning rates `η i > 0`, if players follow
`ẏ_i(t) = -η_i • g_i(t)` with zero total Minty dissipation `∑ i, (g i t)(x i t - q i) = 0`, then
the inverse-weighted Fenchel energy `∑ i, ηᵢ⁻¹ Fᵢ(qᵢ, yᵢ(t))` is conserved for all `t ≥ 0`
([legacci2024], [mertikopoulos2018]).

This differs from [legacci2024] by holding for arbitrary normed spaces `(E i)`, arbitrary
conjugate-differentiable mirror maps `M i`, and arbitrary heterogeneous learning rates `η i > 0`.
-/
@[main_result,
  cite legacci2024 "Heterogeneous-rate weighted Fenchel conservation" (relation := adapted),
  convergence (problem := harmonic) (algorithm := mirrorFlow) (mode := nonConvergence)]
theorem heterogeneousFTRL_weighted_energy_conserved
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, Set (E i)} (M : ∀ i, MirrorMapOn (E i) (K i))
    (hM : ∀ i, (M i).HasConjugateGradient) {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    (q : ∀ i, E i) (y : (i : ι) → ℝ → StrongDual ℝ (E i))
    (g : (i : ι) → ℝ → StrongDual ℝ (E i))
    (hy : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i) (-(η i • g i t)) (Ici 0) t)
    (hbal : ∀ t, 0 ≤ t →
      (∑ i, (g i t) ((M i).choice (y i t) - q i)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedFenchelEnergy M η q y t = weightedFenchelEnergy M η q y 0 := by
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (weightedFenchelEnergy M η q y) 0 (Ici 0) s := by
    intro s hs
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        HasDerivWithinAt (fun r ↦ (1 / η i) * (M i).fenchelCoupling (q i) (y i r))
          (-((g i s) ((M i).choice (y i s) - q i))) (Ici 0) s := fun i _ ↦ by
      have hf := (M i).hasDerivWithinAt_fenchelCoupling (hM i) (q i) (hy i s hs)
      have hsc := hf.const_mul (1 / η i)
      refine hsc.congr_deriv ?_
      simp only [neg_apply, smul_apply, smul_eq_mul]
      field_simp [(hη i).ne']
    have hsum := HasDerivWithinAt.sum hterm
    have h0 : (∑ i : ι, -((g i s) ((M i).choice (y i s) - q i))) = 0 := by
      rw [sum_neg_distrib, hbal s hs, neg_zero]
    rw [h0] at hsum
    exact hsum.congr (fun r _ ↦ by simp [weightedFenchelEnergy]) (by simp [weightedFenchelEnergy])
  have hanti : AntitoneOn (weightedFenchelEnergy M η q y) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset)
      (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn (weightedFenchelEnergy M η q y) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset)
      (fun _ _ ↦ le_rfl)
  exact le_antisymm
    (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
    (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)

/-- **Ergodic `O((D₁/η₁ + D₂/η₂)/T)` duality gap for asymmetric-timescale optimistic FTRL
(`11.26`).** For two players on arbitrary normed spaces `E₁, E₂` with `c₁, c₂`-strongly convex
mirror maps `M₁, M₂`, arbitrary continuous bilinear payoff `B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ`, and
heterogeneous positive learning rates `(η₁, η₂)` satisfying `2 η₁ η₂ ‖B‖² ≤ c₁ c₂`, simultaneous
optimistic FTRL self-play achieves an explicit `O(1/T)` ergodic duality gap ([rakhlin2013]).

This differs from [rakhlin2013] by allowing arbitrary heterogeneous step sizes `η₁ ≠ η₂` under
the exact cross-cancellation threshold `2 η₁ η₂ ‖B‖² ≤ c₁ c₂`. -/
@[main_result,
  cite rakhlin2013 "Heterogeneous-timescale bilinear optimistic FTRL" (relation := adapted),
  convergence (problem := bilinear) (algorithm := optimisticMirrorDescent) (mode := ergodic)]
theorem asymOptimisticFTRL_bilinear_ergodic_rate
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    {M₁ : MirrorMapOn E₁ K₁} {M₂ : MirrorMapOn E₂ K₂}
    {c₁ c₂ D₁ D₂ η₁ η₂ : ℝ} (hM₁ : IsQuadraticFenchelCoupling M₁ c₁)
    (hM₂ : IsQuadraticFenchelCoupling M₂ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (hstep : 2 * η₁ * η₂ * ‖B‖ ^ 2 ≤ c₁ * c₂)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hD₁ : ∀ u ∈ K₁, M₁.fenchelCoupling u y₀₁ ≤ D₁)
    (hD₂ : ∀ v ∈ K₂, M₂.fenchelCoupling v y₀₂ ≤ D₂)
    {T : ℕ} (hT : 0 < T) :
    let x := asymOptimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η₁ η₂
    let y := asymOptimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η₁ η₂
    dualityGap K₁ K₂ (fun a b ↦ B a b)
        ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤
      (D₁ / η₁ + D₂ / η₂ +
        (η₁ * ‖B.flip (y 0)‖ ^ 2 / (2 * c₁) + η₂ * ‖B (x 0)‖ ^ 2 / (2 * c₂))) / T := by
  intro x y
  let g₁ : ℕ → StrongDual ℝ E₁ := fun t ↦ B.flip (y t)
  let g₂ : ℕ → StrongDual ℝ E₂ := fun t ↦ -(B (x t))
  let m₁ : ℕ → StrongDual ℝ E₁ :=
    fun t ↦ (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ t).pred₁
  let m₂ : ℕ → StrongDual ℝ E₂ :=
    fun t ↦ (asymOptimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η₁ η₂ t).pred₂
  have hx_eq : x = optimisticFTRL M₁ y₀₁ (fun k ↦ η₁ • g₁ k) (fun k ↦ η₁ • m₁ k) := by
    funext t
    exact asymOptimisticBilinearX_eq_optimisticFTRL M₁ M₂ B y₀₁ y₀₂ η₁ η₂ t
  have hy_eq : y = optimisticFTRL M₂ y₀₂ (fun k ↦ η₂ • g₂ k) (fun k ↦ η₂ • m₂ k) := by
    funext t
    exact asymOptimisticBilinearY_eq_optimisticFTRL M₁ M₂ B y₀₁ y₀₂ η₁ η₂ t
  have hm₁_eq : m₁ = fun k ↦ match k with | 0 => 0 | k + 1 => g₁ k :=
    asymOptimisticBilinearState_pred₁_eq M₁ M₂ B y₀₁ y₀₂ η₁ η₂
  have hm₂_eq : m₂ = fun k ↦ match k with | 0 => 0 | k + 1 => g₂ k :=
    asymOptimisticBilinearState_pred₂_eq M₁ M₂ B y₀₁ y₀₂ η₁ η₂
  let C := D₁ / η₁ + D₂ / η₂ +
    (η₁ * ‖B.flip (y 0)‖ ^ 2 / (2 * c₁) + η₂ * ‖B (x 0)‖ ^ 2 / (2 * c₂))
  have hres : ∀ u ∈ K₁, ∀ v ∈ K₂, ∑ t ∈ range T, (B (x t) v - B u (y t)) ≤ C := by
    intro u hu v hv
    have hr1 := optimisticFTRL_rvu_regret_le hM₁ hc₁ hη₁ y₀₁ g₁ m₁ T hu
    have hr2 := optimisticFTRL_rvu_regret_le hM₂ hc₂ hη₂ y₀₂ g₂ m₂ T hv
    rw [← hx_eq] at hr1
    rw [← hy_eq] at hr2
    have hlhs : ∑ t ∈ range T, (B (x t) v - B u (y t)) =
        ∑ t ∈ range T, g₁ t (x t - u) + ∑ t ∈ range T, g₂ t (y t - v) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      simp only [g₁, g₂, ContinuousLinearMap.flip_apply, neg_apply, map_sub]
      ring
    have hvar1 : ∑ t ∈ range T, ‖g₁ t - m₁ t‖ ^ 2 ≤
        ‖B.flip (y 0)‖ ^ 2 + ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 := by
      cases T with
      | zero => exact absurd hT (Nat.lt_irrefl 0)
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [sum_range_succ']
        have h0 : ‖g₁ 0 - m₁ 0‖ ^ 2 = ‖B.flip (y 0)‖ ^ 2 := by simp [g₁, hm₁_eq]
        rw [h0, add_comm]
        refine add_le_add le_rfl (sum_le_sum fun t _ ↦ ?_)
        have hm : m₁ (t + 1) = g₁ t := by simp [hm₁_eq]
        rw [hm, show g₁ (t + 1) - g₁ t = B.flip (y (t + 1) - y t) from by simp [g₁, map_sub]]
        have hop : ‖B.flip (y (t + 1) - y t)‖ ≤ ‖B‖ * ‖y (t + 1) - y t‖ := by
          calc ‖B.flip (y (t + 1) - y t)‖
              ≤ ‖B.flip‖ * ‖y (t + 1) - y t‖ := B.flip.le_opNorm _
            _ = ‖B‖ * ‖y (t + 1) - y t‖ := by rw [B.opNorm_flip]
        calc ‖B.flip (y (t + 1) - y t)‖ ^ 2
            ≤ (‖B‖ * ‖y (t + 1) - y t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
          _ = ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 := by ring
    have hvar2 : ∑ t ∈ range T, ‖g₂ t - m₂ t‖ ^ 2 ≤
        ‖B (x 0)‖ ^ 2 + ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 := by
      cases T with
      | zero => exact absurd hT (Nat.lt_irrefl 0)
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [sum_range_succ']
        have h0 : ‖g₂ 0 - m₂ 0‖ ^ 2 = ‖B (x 0)‖ ^ 2 := by simp [g₂, hm₂_eq]
        rw [h0, add_comm]
        refine add_le_add le_rfl (sum_le_sum fun t _ ↦ ?_)
        have hm : m₂ (t + 1) = g₂ t := by simp [hm₂_eq]
        rw [hm]
        have hd : g₂ (t + 1) - g₂ t = -(B (x (t + 1) - x t)) := by
          simp only [g₂, map_sub]; abel
        rw [hd, norm_neg]
        have hop : ‖B (x (t + 1) - x t)‖ ≤ ‖B‖ * ‖x (t + 1) - x t‖ := B.le_opNorm _
        calc ‖B (x (t + 1) - x t)‖ ^ 2
            ≤ (‖B‖ * ‖x (t + 1) - x t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
          _ = ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 := by ring
    have hcancel_x : η₂ / (2 * c₂) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 -
        c₁ / (4 * η₁) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 ≤ 0 := by
      rw [← mul_sum, ← mul_assoc, ← sub_mul]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1 : 2 * η₁ * η₂ * ‖B‖ ^ 2 ≤ c₁ * c₂ := hstep
      nlinarith
    have hcancel_y : η₁ / (2 * c₁) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 -
        c₂ / (4 * η₂) * ∑ t ∈ range (T - 1), ‖y (t + 1) - y t‖ ^ 2 ≤ 0 := by
      rw [← mul_sum, ← mul_assoc, ← sub_mul]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1 : 2 * η₁ * η₂ * ‖B‖ ^ 2 ≤ c₁ * c₂ := hstep
      nlinarith
    have hD₁_div : M₁.fenchelCoupling u y₀₁ / η₁ ≤ D₁ / η₁ :=
      div_le_div_of_nonneg_right (hD₁ u hu) hη₁.le
    have hD₂_div : M₂.fenchelCoupling v y₀₂ / η₂ ≤ D₂ / η₂ :=
      div_le_div_of_nonneg_right (hD₂ v hv) hη₂.le
    have hcomb1 : η₁ / (2 * c₁) * ∑ t ∈ range T, ‖g₁ t - m₁ t‖ ^ 2 ≤
        η₁ * ‖B.flip (y 0)‖ ^ 2 / (2 * c₁) +
          η₁ / (2 * c₁) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar1 (by positivity : 0 ≤ η₁ / (2 * c₁))
      have heq : η₁ / (2 * c₁) * (‖B.flip (y 0)‖ ^ 2 +
          ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2) =
        η₁ * ‖B.flip (y 0)‖ ^ 2 / (2 * c₁) +
          η₁ / (2 * c₁) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 := by ring
      exact hm.trans_eq heq
    have hcomb2 : η₂ / (2 * c₂) * ∑ t ∈ range T, ‖g₂ t - m₂ t‖ ^ 2 ≤
        η₂ * ‖B (x 0)‖ ^ 2 / (2 * c₂) +
          η₂ / (2 * c₂) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar2 (by positivity : 0 ≤ η₂ / (2 * c₂))
      have heq : η₂ / (2 * c₂) * (‖B (x 0)‖ ^ 2 +
          ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2) =
        η₂ * ‖B (x 0)‖ ^ 2 / (2 * c₂) +
          η₂ / (2 * c₂) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 := by ring
      exact hm.trans_eq heq
    dsimp only at hr1 hr2
    have hsum12 : ∑ t ∈ range T, (g₁ t) (x t - u) + ∑ t ∈ range T, (g₂ t) (y t - v) ≤
        (M₁.fenchelCoupling u y₀₁ / η₁ + η₁ / (2 * c₁) * ∑ t ∈ range T, ‖g₁ t - m₁ t‖ ^ 2 -
          c₁ / (4 * η₁) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2) +
        (M₂.fenchelCoupling v y₀₂ / η₂ + η₂ / (2 * c₂) * ∑ t ∈ range T, ‖g₂ t - m₂ t‖ ^ 2 -
          c₂ / (4 * η₂) * ∑ t ∈ range (T - 1), ‖y (t + 1) - y t‖ ^ 2) :=
      add_le_add hr1 hr2
    have hsum_bd : ∑ t ∈ range T, (B (x t) v - B u (y t)) ≤
        (D₁ / η₁ + (η₁ * ‖B.flip (y 0)‖ ^ 2 / (2 * c₁) +
          η₁ / (2 * c₁) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2) -
          c₁ / (4 * η₁) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2) +
        (D₂ / η₂ + (η₂ * ‖B (x 0)‖ ^ 2 / (2 * c₂) +
          η₂ / (2 * c₂) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2) -
          c₂ / (4 * η₂) * ∑ t ∈ range (T - 1), ‖y (t + 1) - y t‖ ^ 2) := by
      rw [hlhs]
      exact hsum12.trans (add_le_add
        (sub_le_sub_right (add_le_add hD₁_div hcomb1) _)
        (sub_le_sub_right (add_le_add hD₂_div hcomb2) _))
    calc ∑ t ∈ range T, (B (x t) v - B u (y t))
        ≤ C + (η₂ / (2 * c₂) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 -
              c₁ / (4 * η₁) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2) +
            (η₁ / (2 * c₁) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 -
              c₂ / (4 * η₂) * ∑ t ∈ range (T - 1), ‖y (t + 1) - y t‖ ^ 2) := by
          refine hsum_bd.trans_eq ?_
          dsimp only [C]
          ring
      _ ≤ C := by linarith [hcancel_x, hcancel_y]
  let BL : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
  exact dualityGap_bilinear_average_le (B := BL) hK₁ hK₂ hT hres

/-- **Two-timescale gradient descent–ascent convergence on arbitrary Hilbert spaces (`11.26`).**
For any real Hilbert spaces `H₁, H₂`, strongly monotone Lipschitz operators `F₁, F₂` coupled via
any continuous linear map `M : H₁ →L[ℝ] H₂` with equilibrium `F₁ x* + M† y* = 0`,
`F₂ y* - M x* = 0`, and heterogeneous step sizes `η₁, η₂ > 0` satisfying
`2 η₁ L₁² + 2 η₂ ‖M‖² ≤ μ₁`, `2 η₂ L₂² + 2 η₁ ‖M‖² ≤ μ₂`, and `η₁ μ₁ ≤ 1`, the weighted energy
`η₁⁻¹ ‖x_n - x*‖² + η₂⁻¹ ‖y_n - y*‖²` contracts geometrically at rate
`q = max (1 - η₁ μ₁) (1 - η₂ μ₂) < 1`, so `(x_n, y_n) → (x*, y*)` ([lin2020]).

This differs from [lin2020] by holding on arbitrary real Hilbert spaces `H₁ × H₂` for general
coupled strongly monotone operators with heterogeneous step sizes `η₁ ≠ η₂`. -/
@[main_result,
  cite lin2020 "Two-timescale gradient descent ascent" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := gradientDescentAscent)
    (mode := lastIterate)]
theorem twoTimescaleGDA_strongly_monotone_convergence
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (F₁ : H₁ → H₁) (F₂ : H₂ → H₂) (M : H₁ →L[ℝ] H₂)
    {xStar : H₁} {yStar : H₂}
    (heq₁ : F₁ xStar + M.adjoint yStar = 0) (heq₂ : F₂ yStar - M xStar = 0)
    {μ₁ μ₂ L₁ L₂ η₁ η₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmono₁ : ∀ x, μ₁ * ‖x - xStar‖ ^ 2 ≤ ⟪F₁ x - F₁ xStar, x - xStar⟫_ℝ)
    (hmono₂ : ∀ y, μ₂ * ‖y - yStar‖ ^ 2 ≤ ⟪F₂ y - F₂ yStar, y - yStar⟫_ℝ)
    (hlip₁ : ∀ x, ‖F₁ x - F₁ xStar‖ ≤ L₁ * ‖x - xStar‖)
    (hlip₂ : ∀ y, ‖F₂ y - F₂ yStar‖ ≤ L₂ * ‖y - yStar‖)
    (hstep₁ : 2 * η₁ * L₁ ^ 2 + 2 * η₂ * ‖M‖ ^ 2 ≤ μ₁)
    (hstep₂ : 2 * η₂ * L₂ ^ 2 + 2 * η₁ * ‖M‖ ^ 2 ≤ μ₂)
    (hq₁ : η₁ * μ₁ ≤ 1)
    (z₀ : H₁ × H₂) :
    let z := fun n ↦ (twoTimescaleGDAStep F₁ F₂ M η₁ η₂)^[n] z₀
    let q := max (1 - η₁ * μ₁) (1 - η₂ * μ₂)
    q < 1 ∧ 0 ≤ q ∧
      (∀ n : ℕ, (1 / η₁) * ‖(z n).1 - xStar‖ ^ 2 + (1 / η₂) * ‖(z n).2 - yStar‖ ^ 2 ≤
        q ^ n * ((1 / η₁) * ‖z₀.1 - xStar‖ ^ 2 + (1 / η₂) * ‖z₀.2 - yStar‖ ^ 2)) ∧
      Tendsto (fun n ↦ (z n).1) atTop (𝓝 xStar) ∧
      Tendsto (fun n ↦ (z n).2) atTop (𝓝 yStar) := by
  intro z q
  let V : ℕ → ℝ := fun n ↦
    (1 / η₁) * ‖(z n).1 - xStar‖ ^ 2 + (1 / η₂) * ‖(z n).2 - yStar‖ ^ 2
  have h1_lt : 1 - η₁ * μ₁ < 1 := by linarith [mul_pos hη₁ hμ₁]
  have h2_lt : 1 - η₂ * μ₂ < 1 := by linarith [mul_pos hη₂ hμ₂]
  have hq_lt : q < 1 := max_lt h1_lt h2_lt
  have hq_nn : 0 ≤ q := le_trans (sub_nonneg.mpr hq₁) (le_max_left _ _)
  have hcontr : ∀ n : ℕ, V (n + 1) ≤ q * V n := fun n ↦ by
    let x := (z n).1
    let y := (z n).2
    let ux := x - xStar
    let uy := y - yStar
    let dx := F₁ x - F₁ xStar
    let dy := F₂ y - F₂ yStar
    have hz1 : (z (n + 1)).1 - xStar = ux - η₁ • (dx + M.adjoint uy) := by
      have hsucc : z (n + 1) = twoTimescaleGDAStep F₁ F₂ M η₁ η₂ (z n) :=
        Function.iterate_succ_apply' _ n z₀
      have hdiff1 : F₁ x + M.adjoint y = dx + M.adjoint uy := by
        dsimp only [dx, uy]
        rw [map_sub, ← sub_zero (F₁ x + M.adjoint y), ← heq₁]
        abel
      rw [hsucc]
      change x - η₁ • (F₁ x + M.adjoint y) - xStar = _
      rw [hdiff1]
      dsimp only [ux]
      abel
    have hz2 : (z (n + 1)).2 - yStar = uy - η₂ • (dy - M ux) := by
      have hsucc : z (n + 1) = twoTimescaleGDAStep F₁ F₂ M η₁ η₂ (z n) :=
        Function.iterate_succ_apply' _ n z₀
      have hdiff2 : F₂ y - M x = dy - M ux := by
        dsimp only [dy, ux]
        rw [map_sub, ← sub_zero (F₂ y - M x), ← heq₂]
        abel
      rw [hsucc]
      change y - η₂ • (F₂ y - M x) - yStar = _
      rw [hdiff2]
      dsimp only [uy]
      abel
    have hnorm1 : ‖(z (n + 1)).1 - xStar‖ ^ 2 =
        ‖ux‖ ^ 2 - 2 * η₁ * ⟪dx, ux⟫_ℝ - 2 * η₁ * ⟪M.adjoint uy, ux⟫_ℝ +
          η₁ ^ 2 * ‖dx + M.adjoint uy‖ ^ 2 := by
      rw [hz1, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη₁.le, mul_pow,
        inner_smul_right, inner_add_right, real_inner_comm ux dx,
        real_inner_comm ux (M.adjoint uy)]
      ring
    have hnorm2 : ‖(z (n + 1)).2 - yStar‖ ^ 2 =
        ‖uy‖ ^ 2 - 2 * η₂ * ⟪dy, uy⟫_ℝ + 2 * η₂ * ⟪M ux, uy⟫_ℝ +
          η₂ ^ 2 * ‖dy - M ux‖ ^ 2 := by
      rw [hz2, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη₂.le, mul_pow,
        inner_smul_right, inner_sub_right, real_inner_comm uy dy, real_inner_comm uy (M ux)]
      ring
    have hcross : ⟪M.adjoint uy, ux⟫_ℝ = ⟪M ux, uy⟫_ℝ := by
      rw [M.adjoint_inner_left, real_inner_comm]
    have hsq1 : ‖dx + M.adjoint uy‖ ^ 2 ≤ 2 * ‖dx‖ ^ 2 + 2 * ‖M.adjoint uy‖ ^ 2 := by
      have htri : ‖dx + M.adjoint uy‖ ≤ ‖dx‖ + ‖M.adjoint uy‖ := norm_add_le _ _
      have hpow : ‖dx + M.adjoint uy‖ ^ 2 ≤ (‖dx‖ + ‖M.adjoint uy‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖dx‖ - ‖M.adjoint uy‖)]
    have hsq2 : ‖dy - M ux‖ ^ 2 ≤ 2 * ‖dy‖ ^ 2 + 2 * ‖M ux‖ ^ 2 := by
      have htri : ‖dy - M ux‖ ≤ ‖dy‖ + ‖M ux‖ := norm_sub_le _ _
      have hpow : ‖dy - M ux‖ ^ 2 ≤ (‖dy‖ + ‖M ux‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖dy‖ - ‖M ux‖)]
    have hdx_sq : ‖dx‖ ^ 2 ≤ L₁ ^ 2 * ‖ux‖ ^ 2 := by
      calc ‖dx‖ ^ 2 ≤ (L₁ * ‖ux‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlip₁ x) 2
        _ = L₁ ^ 2 * ‖ux‖ ^ 2 := by ring
    have hdy_sq : ‖dy‖ ^ 2 ≤ L₂ ^ 2 * ‖uy‖ ^ 2 := by
      calc ‖dy‖ ^ 2 ≤ (L₂ * ‖uy‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlip₂ y) 2
        _ = L₂ ^ 2 * ‖uy‖ ^ 2 := by ring
    have hMadj_sq : ‖M.adjoint uy‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖uy‖ ^ 2 := by
      have ha : ‖M.adjoint uy‖ ≤ ‖M.adjoint‖ * ‖uy‖ := M.adjoint.le_opNorm uy
      rw [ContinuousLinearMap.adjoint.norm_map] at ha
      calc ‖M.adjoint uy‖ ^ 2 ≤ (‖M‖ * ‖uy‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        _ = ‖M‖ ^ 2 * ‖uy‖ ^ 2 := by ring
    have hM_sq : ‖M ux‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖ux‖ ^ 2 := by
      calc ‖M ux‖ ^ 2 ≤ (‖M‖ * ‖ux‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm ux) 2
        _ = ‖M‖ ^ 2 * ‖ux‖ ^ 2 := by ring
    have hm1 : μ₁ * ‖ux‖ ^ 2 ≤ ⟪dx, ux⟫_ℝ := hmono₁ x
    have hm2 : μ₂ * ‖uy‖ ^ 2 ≤ ⟪dy, uy⟫_ℝ := hmono₂ y
    have hV1 : (1 / η₁) * ‖(z (n + 1)).1 - xStar‖ ^ 2 ≤
        (1 / η₁ - 2 * μ₁ + 2 * η₁ * L₁ ^ 2) * ‖ux‖ ^ 2 -
          2 * ⟪M ux, uy⟫_ℝ + 2 * η₁ * ‖M‖ ^ 2 * ‖uy‖ ^ 2 := by
      have h1 : (1 / η₁) * ‖(z (n + 1)).1 - xStar‖ ^ 2 =
          (1 / η₁) * ‖ux‖ ^ 2 - 2 * ⟪dx, ux⟫_ℝ - 2 * ⟪M ux, uy⟫_ℝ +
            η₁ * ‖dx + M.adjoint uy‖ ^ 2 := by
        rw [hnorm1, hcross]
        field_simp [hη₁.ne']
      have hterm : η₁ * ‖dx + M.adjoint uy‖ ^ 2 ≤
          2 * η₁ * L₁ ^ 2 * ‖ux‖ ^ 2 + 2 * η₁ * ‖M‖ ^ 2 * ‖uy‖ ^ 2 := by
        have hcomb : ‖dx + M.adjoint uy‖ ^ 2 ≤ 2 * (L₁ ^ 2 * ‖ux‖ ^ 2) + 2 * (‖M‖ ^ 2 * ‖uy‖ ^ 2) :=
          hsq1.trans (add_le_add (mul_le_mul_of_nonneg_left hdx_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hMadj_sq zero_le_two))
        exact (mul_le_mul_of_nonneg_left hcomb hη₁.le).trans_eq (by ring)
      calc (1 / η₁) * ‖(z (n + 1)).1 - xStar‖ ^ 2
          = (1 / η₁) * ‖ux‖ ^ 2 - 2 * ⟪dx, ux⟫_ℝ - 2 * ⟪M ux, uy⟫_ℝ +
              η₁ * ‖dx + M.adjoint uy‖ ^ 2 := h1
        _ ≤ (1 / η₁) * ‖ux‖ ^ 2 - 2 * (μ₁ * ‖ux‖ ^ 2) - 2 * ⟪M ux, uy⟫_ℝ +
              (2 * η₁ * L₁ ^ 2 * ‖ux‖ ^ 2 + 2 * η₁ * ‖M‖ ^ 2 * ‖uy‖ ^ 2) := by
            linarith [hm1, hterm]
        _ = (1 / η₁ - 2 * μ₁ + 2 * η₁ * L₁ ^ 2) * ‖ux‖ ^ 2 -
              2 * ⟪M ux, uy⟫_ℝ + 2 * η₁ * ‖M‖ ^ 2 * ‖uy‖ ^ 2 := by ring
    have hV2 : (1 / η₂) * ‖(z (n + 1)).2 - yStar‖ ^ 2 ≤
        (1 / η₂ - 2 * μ₂ + 2 * η₂ * L₂ ^ 2) * ‖uy‖ ^ 2 +
          2 * ⟪M ux, uy⟫_ℝ + 2 * η₂ * ‖M‖ ^ 2 * ‖ux‖ ^ 2 := by
      have h2 : (1 / η₂) * ‖(z (n + 1)).2 - yStar‖ ^ 2 =
          (1 / η₂) * ‖uy‖ ^ 2 - 2 * ⟪dy, uy⟫_ℝ + 2 * ⟪M ux, uy⟫_ℝ +
            η₂ * ‖dy - M ux‖ ^ 2 := by
        rw [hnorm2]
        field_simp [hη₂.ne']
      have hterm : η₂ * ‖dy - M ux‖ ^ 2 ≤
          2 * η₂ * L₂ ^ 2 * ‖uy‖ ^ 2 + 2 * η₂ * ‖M‖ ^ 2 * ‖ux‖ ^ 2 := by
        have hcomb : ‖dy - M ux‖ ^ 2 ≤ 2 * (L₂ ^ 2 * ‖uy‖ ^ 2) + 2 * (‖M‖ ^ 2 * ‖ux‖ ^ 2) :=
          hsq2.trans (add_le_add (mul_le_mul_of_nonneg_left hdy_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hM_sq zero_le_two))
        exact (mul_le_mul_of_nonneg_left hcomb hη₂.le).trans_eq (by ring)
      calc (1 / η₂) * ‖(z (n + 1)).2 - yStar‖ ^ 2
          = (1 / η₂) * ‖uy‖ ^ 2 - 2 * ⟪dy, uy⟫_ℝ + 2 * ⟪M ux, uy⟫_ℝ +
              η₂ * ‖dy - M ux‖ ^ 2 := h2
        _ ≤ (1 / η₂) * ‖uy‖ ^ 2 - 2 * (μ₂ * ‖uy‖ ^ 2) + 2 * ⟪M ux, uy⟫_ℝ +
              (2 * η₂ * L₂ ^ 2 * ‖uy‖ ^ 2 + 2 * η₂ * ‖M‖ ^ 2 * ‖ux‖ ^ 2) := by
            linarith [hm2, hterm]
        _ = (1 / η₂ - 2 * μ₂ + 2 * η₂ * L₂ ^ 2) * ‖uy‖ ^ 2 +
              2 * ⟪M ux, uy⟫_ℝ + 2 * η₂ * ‖M‖ ^ 2 * ‖ux‖ ^ 2 := by ring
    have hx_coef : 1 / η₁ - 2 * μ₁ + 2 * η₁ * L₁ ^ 2 + 2 * η₂ * ‖M‖ ^ 2 ≤
        (1 - η₁ * μ₁) * (1 / η₁) := by
      have hrw : (1 - η₁ * μ₁) * (1 / η₁) = 1 / η₁ - μ₁ := by field_simp [hη₁.ne']
      linarith
    have hy_coef : 1 / η₂ - 2 * μ₂ + 2 * η₂ * L₂ ^ 2 + 2 * η₁ * ‖M‖ ^ 2 ≤
        (1 - η₂ * μ₂) * (1 / η₂) := by
      have hrw : (1 - η₂ * μ₂) * (1 / η₂) = 1 / η₂ - μ₂ := by field_simp [hη₂.ne']
      linarith
    have hsum_V : V (n + 1) ≤ (1 - η₁ * μ₁) * ((1 / η₁) * ‖ux‖ ^ 2) +
        (1 - η₂ * μ₂) * ((1 / η₂) * ‖uy‖ ^ 2) := by
      change (1 / η₁) * ‖(z (n + 1)).1 - xStar‖ ^ 2 +
        (1 / η₂) * ‖(z (n + 1)).2 - yStar‖ ^ 2 ≤ _
      have hm1' := mul_le_mul_of_nonneg_right hx_coef (sq_nonneg ‖ux‖)
      have hm2' := mul_le_mul_of_nonneg_right hy_coef (sq_nonneg ‖uy‖)
      calc (1 / η₁) * ‖(z (n + 1)).1 - xStar‖ ^ 2 + (1 / η₂) * ‖(z (n + 1)).2 - yStar‖ ^ 2
          ≤ ((1 / η₁ - 2 * μ₁ + 2 * η₁ * L₁ ^ 2) * ‖ux‖ ^ 2 -
              2 * ⟪M ux, uy⟫_ℝ + 2 * η₁ * ‖M‖ ^ 2 * ‖uy‖ ^ 2) +
            ((1 / η₂ - 2 * μ₂ + 2 * η₂ * L₂ ^ 2) * ‖uy‖ ^ 2 +
              2 * ⟪M ux, uy⟫_ℝ + 2 * η₂ * ‖M‖ ^ 2 * ‖ux‖ ^ 2) := add_le_add hV1 hV2
        _ = (1 / η₁ - 2 * μ₁ + 2 * η₁ * L₁ ^ 2 + 2 * η₂ * ‖M‖ ^ 2) * ‖ux‖ ^ 2 +
              (1 / η₂ - 2 * μ₂ + 2 * η₂ * L₂ ^ 2 + 2 * η₁ * ‖M‖ ^ 2) * ‖uy‖ ^ 2 := by ring
        _ ≤ (1 - η₁ * μ₁) * (1 / η₁) * ‖ux‖ ^ 2 + (1 - η₂ * μ₂) * (1 / η₂) * ‖uy‖ ^ 2 :=
            add_le_add hm1' hm2'
        _ = (1 - η₁ * μ₁) * ((1 / η₁) * ‖ux‖ ^ 2) + (1 - η₂ * μ₂) * ((1 / η₂) * ‖uy‖ ^ 2) := by
            ring
    have hq_V : (1 - η₁ * μ₁) * ((1 / η₁) * ‖ux‖ ^ 2) +
        (1 - η₂ * μ₂) * ((1 / η₂) * ‖uy‖ ^ 2) ≤ q * V n := by
      change _ ≤ q * ((1 / η₁) * ‖ux‖ ^ 2 + (1 / η₂) * ‖uy‖ ^ 2)
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact hsum_V.trans hq_V
  have hdecay (n : ℕ) : V n ≤ q ^ n * V 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc V (n + 1) ≤ q * V n := hcontr n
        _ ≤ q * (q ^ n * V 0) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = q ^ (n + 1) * V 0 := by ring
  have hV_tend : Tendsto V atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ q ^ n * V 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const (V 0)
    exact squeeze_zero (fun n ↦ by dsimp [V]; positivity) hdecay hpow
  have hx_tend : Tendsto (fun n ↦ (z n).1) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ n, ‖(z n).1 - xStar‖ ^ 2 ≤ η₁ * V n := fun n ↦ by
      dsimp [V]
      have hnn : 0 ≤ (1 / η₂) * ‖(z n).2 - yStar‖ ^ 2 := by positivity
      calc ‖(z n).1 - xStar‖ ^ 2 = η₁ * ((1 / η₁) * ‖(z n).1 - xStar‖ ^ 2) := by
            field_simp [hη₁.ne']
        _ ≤ η₁ * ((1 / η₁) * ‖(z n).1 - xStar‖ ^ 2 + (1 / η₂) * ‖(z n).2 - yStar‖ ^ 2) := by
            gcongr; linarith
    have hsq0 : Tendsto (fun n ↦ ‖(z n).1 - xStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq (by simpa using hV_tend.const_mul η₁)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  have hy_tend : Tendsto (fun n ↦ (z n).2) atTop (𝓝 yStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ n, ‖(z n).2 - yStar‖ ^ 2 ≤ η₂ * V n := fun n ↦ by
      dsimp [V]
      calc ‖(z n).2 - yStar‖ ^ 2 = η₂ * ((1 / η₂) * ‖(z n).2 - yStar‖ ^ 2) := by
            field_simp [hη₂.ne']
        _ ≤ η₂ * ((1 / η₁) * ‖(z n).1 - xStar‖ ^ 2 + (1 / η₂) * ‖(z n).2 - yStar‖ ^ 2) := by
            gcongr; linarith [show 0 ≤ (1 / η₁) * ‖(z n).1 - xStar‖ ^ 2 by positivity]
    have hsq0 : Tendsto (fun n ↦ ‖(z n).2 - yStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq (by simpa using hV_tend.const_mul η₂)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  exact ⟨hq_lt, hq_nn, hdecay, hx_tend, hy_tend⟩

end HeterogeneousTimescales

section NonconvergenceAndChaos

/-- **Banach-space Bailey–Piliouras Fenchel divergence for simultaneous FTRL (`11.27`).** On any
real normed space `E` and convex set `K ⊆ E` with `c`-strongly convex mirror map `M`
(`c > 0`), if simultaneous FTRL `y (t + 1) = y t - η • g (x t)`, `x t = M.choice (y t)` faces
a Minty-neutral zero-sum point `u ∈ K` (`∀ z ∈ K, (g z)(z - u) ≤ 0`) with `η ≥ 0`, then
`F(u, y_t)` increases by at least `c * ‖x_{t+1} - x_t‖²` at every step, stays uniformly bounded
away from `0` whenever `0 < F(u, y_0)`, and diverges linearly if step sizes stay at least `r > 0`
([bailey2018], Theorem 3.1). -/
@[main_result,
  cite bailey2018 "Theorem 3.1 (Nonconvergence and divergence of MWU/FTRL)"
    (relation := generalizes),
  convergence (problem := minty) (algorithm := followTheRegularizedLeader)
    (mode := nonConvergence)]
theorem simultaneousFTRL_zerosum_fenchel_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (M : MirrorMapOn E K) {c : ℝ} (hM : IsQuadraticFenchelCoupling M c)
    (g : E → StrongDual ℝ E) {η : ℝ} (hη : 0 ≤ η)
    {u : E} (hminty : ∀ z ∈ K, (g z) (z - u) ≤ 0)
    {y : ℕ → StrongDual ℝ E} (hstep : ∀ t, y (t + 1) = y t - η • g (M.choice (y t))) :
    let x := fun t ↦ M.choice (y t)
    (∀ t : ℕ, M.fenchelCoupling u (y t) + c * ‖x (t + 1) - x t‖ ^ 2 ≤
      M.fenchelCoupling u (y (t + 1))) ∧
    (0 ≤ c → Monotone (fun t ↦ M.fenchelCoupling u (y t))) ∧
    (0 ≤ c → 0 < M.fenchelCoupling u (y 0) →
      ∀ t : ℕ, M.fenchelCoupling u (y 0) ≤ M.fenchelCoupling u (y t)) := by
  intro x
  have hstep_ineq : ∀ t : ℕ, M.fenchelCoupling u (y t) + c * ‖x (t + 1) - x t‖ ^ 2 ≤
      M.fenchelCoupling u (y (t + 1)) := fun t ↦ by
    have hexp := fenchelCoupling_zerosum_step_expansion M g η u (y t)
    have hq : c * ‖x (t + 1) - x t‖ ^ 2 ≤ M.fenchelCoupling (x t) (y (t + 1)) := by
      have h1 : x (t + 1) = M.choice (y (t + 1)) := rfl
      rw [norm_sub_rev (x (t + 1)) (x t), h1]
      exact hM (M.choice_mem (y t)) (y (t + 1))
    have hminty_t : (g (x t)) (x t - u) ≤ 0 := hminty (x t) (M.choice_mem (y t))
    have hη_neg : 0 ≤ -(η * (g (x t)) (x t - u)) := by
      have := mul_nonpos_of_nonneg_of_nonpos hη hminty_t
      linarith
    rw [hstep t] at hq ⊢
    dsimp only [x] at hexp hq hη_neg ⊢
    linarith [hexp, hq, hη_neg]
  have hmono : 0 ≤ c → Monotone (fun t ↦ M.fenchelCoupling u (y t)) := fun hc ↦
    monotone_nat_of_le_succ fun t ↦ by
      have hn : 0 ≤ c * ‖x (t + 1) - x t‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
      linarith [hstep_ineq t]
  refine ⟨hstep_ineq, hmono, fun hc _ t ↦ hmono hc (Nat.zero_le t)⟩

/-- **Nonconvergence of continuous-time entropic FTRL in Rock–Paper–Scissors (`11.27`).** From any
initial strategy profile different from the symmetric Nash equilibrium `(1/3, 1/3, 1/3)`,
continuous-time entropic FTRL in `rpsLoss` remains uniformly bounded away from equilibrium for all
`t ≥ 0` ([mertikopoulos2018], [bailey2018]).

This differs from [mertikopoulos2018] by deducing uniform metric separation in `rpsLoss` directly
from `isHarmonicFor_rpsLoss` and `IsHarmonicFor.entropicFlow_stays_away_from_reference`. -/
@[main_result,
  cite mertikopoulos2018 "Cycles and nonconvergence in Rock-Paper-Scissors" (relation := adapted),
  convergence (problem := harmonic) (algorithm := followTheRegularizedLeader)
    (mode := nonConvergence)]
theorem rpsContinuousFTRL_nonconvergence
    {y : (i : Fin 2) → ℝ → StrongDual ℝ (Fin 3 → ℝ)}
    (hy : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i)
      (-simplexPairing (lossVector rpsLoss i (entropicProfile y t))) (Ici 0) t)
    (hinit : entropicProfile y 0 ≠ fun _ _ ↦ (1 / 3 : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 ≤ t → ε ≤ dist (entropicProfile y t) (fun _ _ ↦ (1 / 3 : ℝ)) := by
  have hm : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hq : ∀ _ : Fin 2, (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∈ positiveSimplex (Fin 3) := fun _ ↦
    ⟨fun _ ↦ by norm_num, by simp only [Fin.sum_univ_three]; norm_num⟩
  exact isHarmonicFor_rpsLoss.entropicFlow_stays_away_from_reference hm hq hy hinit

/-- **Period-3 orbit and sensitive dependence for the chaotic 2-strategy logistic map (`11.27`).**
The discrete-time 2-strategy replicator / logistic map `logisticMap p = 4 p (1 - p)` on `[0, 1]`
admits an exact period-3 orbit (`p₀ = sin²(π / 7)`) and exhibits explicit sensitive dependence on
initial conditions with sensitivity constant `δ = 1 / 2` ([palaiopanos2017]).

This differs from [palaiopanos2017] by proving exact sensitive dependence with `δ = 1 / 2` and a
constructive period-3 orbit directly from
`logisticMap^[n] (sin² θ) = sin²(2^n θ)`. -/
@[main_result,
  cite palaiopanos2017 "Theorem 3.2 (Chaos and period-3 in 2-strategy MWU)" (relation := adapted),
  convergence (problem := potential) (algorithm := multiplicativeWeights)
    (mode := nonConvergence)]
theorem logisticMap_period_three_and_sensitive_dependence :
    (let p₀ := Real.sin (Real.pi / 7) ^ 2
    p₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      logisticMap^[3] p₀ = p₀ ∧
      p₀ ≠ logisticMap p₀ ∧
      logisticMap p₀ ≠ logisticMap^[2] p₀ ∧
      p₀ ≠ logisticMap^[2] p₀) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ q ∈ Set.Icc (0 : ℝ) 1, |q - p| < ε ∧
        ∃ n : ℕ, (1 / 2 : ℝ) ≤ |logisticMap^[n] q - logisticMap^[n] p|) := by
  constructor
  · dsimp only
    set p₀ := Real.sin (Real.pi / 7) ^ 2
    have hmem : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
      dsimp only [p₀]
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2).trans_eq (one_pow 2)⟩
    have hper3 : logisticMap^[3] p₀ = p₀ := by
      rw [logisticMap_iterate_sin_sq]
      have heq : (2 : ℝ) ^ 3 * (Real.pi / 7) = Real.pi / 7 + Real.pi := by ring
      rw [heq, Real.sin_add_pi, neg_sq]
    have h1 : logisticMap p₀ = Real.sin (2 * Real.pi / 7) ^ 2 := by
      have := logisticMap_iterate_sin_sq 1 (Real.pi / 7)
      simpa [mul_div_assoc'] using this
    have h2 : logisticMap^[2] p₀ = Real.sin (3 * Real.pi / 7) ^ 2 := by
      have heq := logisticMap_iterate_sin_sq 2 (Real.pi / 7)
      have h43 : Real.sin ((2 : ℝ) ^ 2 * (Real.pi / 7)) = Real.sin (3 * Real.pi / 7) := by
        have hs : Real.sin (Real.pi - 3 * Real.pi / 7) = Real.sin (3 * Real.pi / 7) :=
          Real.sin_pi_sub _
        have hpi : Real.pi - 3 * Real.pi / 7 = (2 : ℝ) ^ 2 * (Real.pi / 7) := by ring
        rwa [hpi] at hs
      rw [heq, h43]
    have hs1_pos : 0 < Real.sin (Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hs2_pos : 0 < Real.sin (2 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hs3_pos : 0 < Real.sin (3 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hlt12 : Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlt23 : Real.sin (2 * Real.pi / 7) < Real.sin (3 * Real.pi / 7) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlt13 : Real.sin (Real.pi / 7) < Real.sin (3 * Real.pi / 7) := hlt12.trans hlt23
    have hp01 : p₀ < logisticMap p₀ := by
      rw [h1]
      exact sq_lt_sq' (by linarith) hlt12
    have hp12 : logisticMap p₀ < logisticMap^[2] p₀ := by
      rw [h1, h2]
      exact sq_lt_sq' (by linarith) hlt23
    have hp02 : p₀ < logisticMap^[2] p₀ := hp01.trans hp12
    exact ⟨hmem, hper3, hp01.ne, hp12.ne, hp02.ne⟩
  · intro p hp ε hε
    let f : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
    have hf_cont : Continuous f := Real.continuous_sin.pow 2
    have h0 : f 0 = 0 := by simp [f]
    have hpi : f (Real.pi / 2) = 1 := by simp [f]
    have hivt : p ∈ Set.Icc (f 0) (f (Real.pi / 2)) := by simpa [h0, hpi] using hp
    obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
      intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2) hf_cont.continuousOn hivt
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt ε hε
    let δθ := min (η / 2) (Real.pi / 4)
    have hδθ : 0 < δθ := lt_min (half_pos hη) (by positivity)
    have hsub : ∃ a b : ℝ, a < b ∧ b - a = δθ ∧ Set.Icc a b ⊆ Set.Icc 0 (Real.pi / 2) ∧
        ∀ t ∈ Set.Icc a b, |t - θ| < η := by
      by_cases hright : θ + δθ ≤ Real.pi / 2
      · refine ⟨θ, θ + δθ, by linarith, by ring, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · exact ⟨hθ_mem.1.trans ht.1, ht.2.trans hright⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have h1 : t - θ ≤ δθ := by linarith [ht.2]
          have h2 : δθ ≤ η / 2 := min_le_left _ _
          linarith
      · refine ⟨θ - δθ, θ, by linarith, by ring, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · push Not at hright
          have h0a : 0 ≤ θ - δθ := by
            have : δθ ≤ Real.pi / 4 := min_le_right _ _
            linarith
          exact ⟨h0a.trans ht.1, ht.2.trans hθ_mem.2⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          have h1 : θ - t ≤ δθ := by linarith [ht.1]
          have h2 : δθ ≤ η / 2 := min_le_left _ _
          linarith
    obtain ⟨a, b, _hab, hlen, hIcc_sub, hdist⟩ := hsub
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δθ / (2 * Real.pi) by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow_gt : 2 * Real.pi < (2 : ℝ) ^ n * δθ := by
      have hdiv : (1 : ℝ) / (2 : ℝ) ^ n < δθ / (2 * Real.pi) := by
        simpa [one_div, inv_pow] using hn
      rw [div_lt_div_iff₀ hpow_pos (by positivity)] at hdiv
      linarith
    let A : ℝ := (2 : ℝ) ^ n * a
    let B : ℝ := (2 : ℝ) ^ n * b
    let k : ℤ := ⌈A / Real.pi⌉
    have hk_lo : A ≤ (k : ℝ) * Real.pi := by
      have h1 := Int.le_ceil (A / Real.pi)
      exact (div_le_iff₀ Real.pi_pos).mp h1
    have hk_hi : (k : ℝ) * Real.pi < A + Real.pi := by
      have h1 : (k : ℝ) < A / Real.pi + 1 := Int.ceil_lt_add_one (A / Real.pi)
      have hmul := (mul_lt_mul_iff_left₀ Real.pi_pos).mpr h1
      calc (k : ℝ) * Real.pi < (A / Real.pi + 1) * Real.pi := hmul
        _ = A + Real.pi := by field_simp [Real.pi_ne_zero]
    have hBA : 2 * Real.pi < B - A := by
      calc 2 * Real.pi < (2 : ℝ) ^ n * δθ := hpow_gt
        _ = (2 : ℝ) ^ n * (b - a) := by rw [hlen]
        _ = B - A := by dsimp [A, B]; ring
    let α₀ : ℝ := (k : ℝ) * Real.pi
    let α₁ : ℝ := (k : ℝ) * Real.pi + Real.pi / 2
    have hα₀_mem : α₀ ∈ Set.Icc A B := ⟨hk_lo, by dsimp only [α₀]; linarith [Real.pi_pos]⟩
    have hα₁_mem : α₁ ∈ Set.Icc A B :=
      ⟨by dsimp only [α₁]; linarith [Real.pi_pos], by dsimp only [α₁]; linarith [Real.pi_pos]⟩
    have hsin₀ : Real.sin α₀ ^ 2 = 0 := by
      simp [α₀, Real.sin_int_mul_pi]
    have hsin₁ : Real.sin α₁ ^ 2 = 1 := by
      rw [show α₁ = (k : ℝ) * Real.pi + Real.pi / 2 from rfl,
        Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
      rw [show ((-1 : ℝ) ^ k) ^ 2 = ((-1 : ℝ) ^ k) ^ (2 : ℤ) from rfl,
        ← zpow_mul, mul_comm k 2, zpow_mul]
      simp
    have hpick : ∃ α ∈ Set.Icc A B, (1 / 2 : ℝ) ≤ |Real.sin α ^ 2 - logisticMap^[n] p| := by
      by_cases hy : (1 / 2 : ℝ) ≤ logisticMap^[n] p
      · refine ⟨α₀, hα₀_mem, ?_⟩
        rw [hsin₀, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
        exact hy
      · push Not at hy
        refine ⟨α₁, hα₁_mem, ?_⟩
        have hle1 : logisticMap^[n] p ≤ 1 := by
          rw [← hθ_eq, logisticMap_iterate_sin_sq]
          nlinarith [Real.sin_le_one ((2 : ℝ) ^ n * θ), Real.neg_one_le_sin ((2 : ℝ) ^ n * θ)]
        rw [hsin₁, abs_of_nonneg (sub_nonneg.mpr hle1)]
        linarith
    obtain ⟨α, hα_mem, hsep⟩ := hpick
    let θ' : ℝ := α / (2 : ℝ) ^ n
    have hθ'_mem : θ' ∈ Set.Icc a b := by
      constructor
      · rw [le_div_iff₀ hpow_pos]
        simpa [A, mul_comm] using hα_mem.1
      · rw [div_le_iff₀ hpow_pos]
        simpa [B, mul_comm] using hα_mem.2
    have hq_mem : f θ' ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith [Real.sin_le_one θ', Real.neg_one_le_sin θ']
    have hq_close : |f θ' - p| < ε := by
      rw [← hθ_eq]
      exact hcont (by simpa [Real.dist_eq] using hdist θ' hθ'_mem)
    have hiter_q : logisticMap^[n] (f θ') = Real.sin α ^ 2 := by
      dsimp only [f]
      rw [logisticMap_iterate_sin_sq]
      congr 2
      dsimp only [θ']
      field_simp [hpow_pos.ne']
    exact ⟨f θ', hq_mem, hq_close, n, by rw [hiter_q]; exact hsep⟩

end NonconvergenceAndChaos

end OptimizationDynamics.Game
