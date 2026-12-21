/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Game.FTRLExtensions
import OptimizationDynamics.Convergence.Game.GeneralFTRL
import OptimizationDynamics.Meta.Provenance

/-!
# Stochastic, Composite, and Distributed Network Dual Averaging (`11.12`)

Extends `dualAveraging_regret_le` to stochastic/composite dual averaging (`[xiao2010]`) and
distributed network dual averaging (`[duchi2012]`) on arbitrary real Hilbert spaces `H`:

1. `stochasticDualAveraging_expected_regret_le` and
   `stochasticDualAveraging_anytime_sqrt_regret_le`: Bochner-integral expected regret bounds for
   the actual `anytimeDualAveraging` iterates under an unbiased stochastic gradient oracle and
   bounded second moment `∫ ‖gHat t ω‖² ∂P ≤ G²` (`[xiao2010]`).
2. `compositeRDA_regret_le`: finite-horizon regret bound for Xiao's Regularized Dual Averaging
   (RDA) with an additive convex composite penalty `Ψ : H → ℝ` on arbitrary real Hilbert spaces `H`
   (`[xiao2010]`, Theorem 1).
3. `distributedDualAveragingZ` / `distributedDualAveragingX`,
   `distributedDualAveraging_regret_le`, and `distributedDualAveraging_sqrt_regret_le`:
   actual distributed network dual averaging over a finite network `V` with doubly stochastic mixing
   matrix `W` of spectral gap `ρ ∈ [0, 1)` on arbitrary real Hilbert spaces `H`, proving uniform
   consensus error `O(√|V| L / (1 - ρ))` and node-averaged `O((‖u‖² + L² / (1 - ρ)) √T)` regret
   (`[duchi2012]`, Theorem 1).
-/

@[expose] public section

open Finset Matrix MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section Helpers

private lemma da_sum_inv_sqrt_succ_le (T : ℕ) :
    ∑ t ∈ range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt k := by positivity
    have hrat : Real.sqrt ((k : ℝ) + 1) - Real.sqrt k =
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ := by
      rw [← one_div, eq_div_iff hsum_pos.ne']
      have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hk]; ring
      linarith
    have hden : Real.sqrt ((k : ℝ) + 1) + Real.sqrt k ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
      linarith [Real.sqrt_le_sqrt (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)]
    have hinv : (2 * Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ :=
      inv_anti₀ hsum_pos hden
    have h2 : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ := by
      calc (Real.sqrt ((k : ℝ) + 1))⁻¹ = 2 * (2 * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        _ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
    push_cast; linarith

end Helpers

section StochasticDualAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **Stochastic dual averaging expected regret bound** (`[xiao2010]`):
on an arbitrary real normed space `E` and measure space `(Ω, mΩ, P)`, when the actual dual
averaging iterates `x t ω = anytimeDualAveraging M η (fun k ↦ gHat k ω) t` are driven by an
unbiased stochastic gradient oracle (`∫ (gHat t ω - g t ω) (x t ω - u) ∂P = 0`) with bounded
second moment `∫ ‖gHat t ω‖² ∂P ≤ G²`, the expected regret satisfies
`∑_{t < T} ∫ (g t ω) (x t ω - u) ∂P ≤ F(u, 0) / η T + (G² / (4 * c)) * ∑_{t < T} η t`.
This statement differs from `[xiao2010]` by deriving the expected regret directly via Bochner
integration of `dualAveraging_regret_le` over arbitrary normed and measure spaces. -/
@[main_result, cite xiao2010 "Theorem 1, stochastic dual averaging expected regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem stochasticDualAveraging_expected_regret_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : MirrorMapOn E K} {c G : ℝ} {η : ℕ → ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c)
    (hη_pos : ∀ t, 0 < η t) (hη_anti : ∀ t, η (t + 1) ≤ η t)
    (g gHat : ℕ → Ω → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K)
    (h_unbiased : ∀ t < T,
      ∫ ω, (gHat t ω - g t ω) (anytimeDualAveraging M η (fun k ↦ gHat k ω) t - u) ∂P = 0)
    (h_moment : ∀ t < T, ∫ ω, ‖gHat t ω‖ ^ 2 ∂P ≤ G ^ 2)
    (hg_int : ∀ t < T,
      Integrable (fun ω ↦ g t ω (anytimeDualAveraging M η (fun k ↦ gHat k ω) t - u)) P)
    (hgh_int : ∀ t < T,
      Integrable (fun ω ↦ gHat t ω (anytimeDualAveraging M η (fun k ↦ gHat k ω) t - u)) P)
    (hgn_int : ∀ t < T, Integrable (fun ω ↦ ‖gHat t ω‖ ^ 2) P) :
    let x : ℕ → Ω → E := fun t ω ↦ anytimeDualAveraging M η (fun k ↦ gHat k ω) t
    ∑ t ∈ range T, ∫ ω, g t ω (x t ω - u) ∂P ≤
      M.fenchelCoupling u 0 / η T + (G ^ 2 / (4 * c)) * ∑ t ∈ range T, η t := by
  intro x
  have hpw : ∀ ω, ∑ t ∈ range T, gHat t ω (x t ω - u) ≤
      M.fenchelCoupling u 0 / η T + ∑ t ∈ range T, η t * ‖gHat t ω‖ ^ 2 / (4 * c) :=
    fun ω ↦ dualAveraging_regret_le hM hc hη_pos hη_anti (fun k ↦ gHat k ω) T hu
  have hlhs_int : Integrable (fun ω ↦ ∑ t ∈ range T, gHat t ω (x t ω - u)) P :=
    integrable_finsetSum _ fun t ht ↦ hgh_int t (Finset.mem_range.mp ht)
  have hsum_gn_int : Integrable (fun ω ↦ ∑ t ∈ range T, η t * ‖gHat t ω‖ ^ 2 / (4 * c)) P :=
    integrable_finsetSum _ fun t ht ↦
      ((hgn_int t (Finset.mem_range.mp ht)).const_mul (η t)).div_const (4 * c)
  have hrhs_int : Integrable (fun ω ↦
      M.fenchelCoupling u 0 / η T + ∑ t ∈ range T, η t * ‖gHat t ω‖ ^ 2 / (4 * c)) P :=
    (integrable_const _).add hsum_gn_int
  have hmono := MeasureTheory.integral_mono hlhs_int hrhs_int hpw
  rw [MeasureTheory.integral_finsetSum _ fun t ht ↦ hgh_int t (Finset.mem_range.mp ht),
    MeasureTheory.integral_add (integrable_const _) hsum_gn_int,
    MeasureTheory.integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_finsetSum _ fun t ht ↦
      ((hgn_int t (Finset.mem_range.mp ht)).const_mul (η t)).div_const (4 * c)] at hmono
  have hunb_eq : ∑ t ∈ range T, ∫ ω, gHat t ω (x t ω - u) ∂P =
      ∑ t ∈ range T, ∫ ω, g t ω (x t ω - u) ∂P := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    have hsub := MeasureTheory.integral_sub (hgh_int t ht') (hg_int t ht')
    have hz : ∫ ω, (gHat t ω (x t ω - u) - g t ω (x t ω - u)) ∂P = 0 := by
      simpa [_root_.sub_apply] using h_unbiased t ht'
    linarith
  have hmom_bd : ∑ t ∈ range T, ∫ ω, η t * ‖gHat t ω‖ ^ 2 / (4 * c) ∂P ≤
      (G ^ 2 / (4 * c)) * ∑ t ∈ range T, η t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [MeasureTheory.integral_div, MeasureTheory.integral_const_mul]
    have h1 : η t * ∫ ω, ‖gHat t ω‖ ^ 2 ∂P ≤ η t * G ^ 2 :=
      mul_le_mul_of_nonneg_left (h_moment t ht') (hη_pos t).le
    calc (η t * ∫ ω, ‖gHat t ω‖ ^ 2 ∂P) / (4 * c)
        ≤ (η t * G ^ 2) / (4 * c) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = G ^ 2 / (4 * c) * η t := by ring
  linarith

/-- **Anytime `O(√T)` stochastic dual averaging expected regret** (`[xiao2010]`):
with `η t = α / √(t + 1)` (`α > 0`), stochastic dual averaging achieves anytime expected regret
`∑_{t < T} ∫ (g t ω) (x t ω - u) ∂P ≤ (F(u, 0) / α + α * G² / (2 * c)) * √T` (for `T ≥ 1`).
This statement differs from `[xiao2010]` by establishing the anytime `O(√T)` bound on arbitrary
real normed and probability spaces without advance knowledge of `T`. -/
@[main_result, cite xiao2010 "Corollary, anytime O(sqrt(T)) stochastic dual averaging"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem stochasticDualAveraging_anytime_sqrt_regret_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : MirrorMapOn E K} {c α G : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hα : 0 < α)
    (g gHat : ℕ → Ω → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K)
    (h_unbiased : ∀ t < T,
      ∫ ω, (gHat t ω - g t ω)
        (anytimeDualAveraging M (fun k ↦ α / Real.sqrt ((k : ℝ) + 1)) (fun k ↦ gHat k ω) t - u)
        ∂P = 0)
    (h_moment : ∀ t < T, ∫ ω, ‖gHat t ω‖ ^ 2 ∂P ≤ G ^ 2)
    (hg_int : ∀ t < T,
      Integrable (fun ω ↦ g t ω
        (anytimeDualAveraging M (fun k ↦ α / Real.sqrt ((k : ℝ) + 1)) (fun k ↦ gHat k ω) t - u))
        P)
    (hgh_int : ∀ t < T,
      Integrable (fun ω ↦ gHat t ω
        (anytimeDualAveraging M (fun k ↦ α / Real.sqrt ((k : ℝ) + 1)) (fun k ↦ gHat k ω) t - u))
        P)
    (hgn_int : ∀ t < T, Integrable (fun ω ↦ ‖gHat t ω‖ ^ 2) P) :
    let η : ℕ → ℝ := fun k ↦ α / Real.sqrt ((k : ℝ) + 1)
    let x : ℕ → Ω → E := fun t ω ↦ anytimeDualAveraging M η (fun k ↦ gHat k ω) t
    ∑ t ∈ range T, ∫ ω, g t ω (x t ω - u) ∂P ≤
      (M.fenchelCoupling u 0 / α) * Real.sqrt ((T : ℝ) + 1) +
        (α * G ^ 2 / (2 * c)) * Real.sqrt (T : ℝ) := by
  intro η x
  have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hη_anti : ∀ t, η (t + 1) ≤ η t := fun t ↦
    div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by push_cast; linarith))
  have hbase := stochasticDualAveraging_expected_regret_le hM hc hη_pos hη_anti g gHat T hu
    h_unbiased h_moment hg_int hgh_int hgn_int
  have hterm1 : M.fenchelCoupling u 0 / η T =
      (M.fenchelCoupling u 0 / α) * Real.sqrt ((T : ℝ) + 1) := by
    dsimp only [η]
    field_simp [hα.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < T + 1)).ne']
  have hterm2 : (G ^ 2 / (4 * c)) * ∑ t ∈ range T, η t ≤
      (α * G ^ 2 / (2 * c)) * Real.sqrt (T : ℝ) := by
    have hsum : ∑ t ∈ range T, η t = α * ∑ t ∈ range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [η]; ring
    rw [hsum]
    have hsqrt := da_sum_inv_sqrt_succ_le T
    calc (G ^ 2 / (4 * c)) * (α * ∑ t ∈ range T, (Real.sqrt ((t : ℝ) + 1))⁻¹)
        ≤ (G ^ 2 / (4 * c)) * (α * (2 * Real.sqrt (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hα.le) (by positivity)
      _ = (α * G ^ 2 / (2 * c)) * Real.sqrt (T : ℝ) := by ring
  linarith [hbase, hterm1, hterm2]

end StochasticDualAveraging

section CompositeRDA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Composite Regularized Dual Averaging (RDA) regret bound** (`[xiao2010]`, Theorem 1):
on an arbitrary real Hilbert space `H` and any convex set `K ⊆ H`, let `Ψ : H → ℝ` be a convex
composite regularizer with `0 ≤ Ψ x` on `K` and `Ψ x0 = 0`, and let `β : ℕ → ℝ` be positive and
nondecreasing (`β t ≤ β (t + 1)`). If `x t ∈ K` minimizes the regularized dual averaging objective
`y ↦ ∑_{k < t} (⟪g k, y⟫_ℝ + Ψ y) + (β t / 2) * ‖y - x0‖²` over `K` (with `x 0 = x0`), then for
every `u ∈ K` and every horizon `T : ℕ`:
`∑_{t < T} (⟪g t, x t - u⟫_ℝ + Ψ (x t) - Ψ u) ≤`
`(β T / 2) * ‖u - x0‖² + (1 / 2) * ∑_{t < T} ‖g t‖² / β t`.
This statement differs from `[xiao2010]` by proving the composite RDA regret bound directly from
the exact strong-convexity optimality condition of each RDA iterate on arbitrary real Hilbert
spaces. -/
@[main_result, cite xiao2010 "Theorem 1, composite Regularized Dual Averaging"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem compositeRDA_regret_le {K : Set H} {Ψ : H → ℝ} {x g : ℕ → H} {β : ℕ → ℝ}
    {x0 u : H} {T : ℕ}
    (hK : Convex ℝ K) (hΨ_conv : ConvexOn ℝ K Ψ)
    (hΨ_nn : ∀ y ∈ K, 0 ≤ Ψ y) (hΨ0 : Ψ x0 = 0)
    (hβ_pos : ∀ t, 0 < β t) (hβ_mono : ∀ t, β t ≤ β (t + 1))
    (hx0 : x 0 = x0) (hx_mem : ∀ t ≤ T, x t ∈ K) (hu : u ∈ K)
    (hopt : ∀ t ≤ T, ∀ y ∈ K,
      ∑ k ∈ range t, (⟪g k, x t⟫_ℝ + Ψ (x t)) + (β t / 2) * ‖x t - x0‖ ^ 2 ≤
        ∑ k ∈ range t, (⟪g k, y⟫_ℝ + Ψ y) + (β t / 2) * ‖y - x0‖ ^ 2) :
    ∑ t ∈ range T, (⟪g t, x t - u⟫_ℝ + Ψ (x t) - Ψ u) ≤
      (β T / 2) * ‖u - x0‖ ^ 2 + (1 / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 / β t := by
  let Φ : ℕ → H → ℝ := fun t y ↦ ∑ k ∈ range t, (⟪g k, y⟫_ℝ + Ψ y) + (β t / 2) * ‖y - x0‖ ^ 2
  -- Strong convexity of `Φ t` gives `Φ t (x t) + (β t / 2) * ‖y - x t‖² ≤ Φ t y`.
  have hsc : ∀ t ≤ T, ∀ y ∈ K, Φ t (x t) + (β t / 2) * ‖y - x t‖ ^ 2 ≤ Φ t y := by
    intro t ht y hy
    have hmid : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (β t / 2) * s * (1 - s) * ‖y - x t‖ ^ 2 ≤
          s * (Φ t y - Φ t (x t)) := by
      intro s ⟨hs0, hs1⟩
      set z : H := (1 - s) • x t + s • y
      have hz_mem : z ∈ K := hK (hx_mem t ht) hy (by linarith) hs0.le (by ring)
      have hz_opt : Φ t (x t) ≤ Φ t z := hopt t ht z hz_mem
      have hlin : ∑ k ∈ range t, ⟪g k, z⟫_ℝ =
          (1 - s) * ∑ k ∈ range t, ⟪g k, x t⟫_ℝ + s * ∑ k ∈ range t, ⟪g k, y⟫_ℝ := by
        simp_rw [z, inner_add_right, real_inner_smul_right]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hΨz : Ψ z ≤ (1 - s) * Ψ (x t) + s * Ψ y :=
        hΨ_conv.2 (hx_mem t ht) hy (by linarith) hs0.le (by ring)
      have hnorm : ‖z - x0‖ ^ 2 = (1 - s) * ‖x t - x0‖ ^ 2 + s * ‖y - x0‖ ^ 2 -
          s * (1 - s) * ‖y - x t‖ ^ 2 := by
        have hz0 : z - x0 = (1 - s) • (x t - x0) + s • (y - x0) := by
          dsimp only [z]; rw [sub_smul, one_smul]; module
        have hyx : y - x t = (y - x0) - (x t - x0) := by abel
        rw [hz0, hyx, norm_add_sq_real, norm_sub_sq_real (y - x0) (x t - x0),
          norm_smul, norm_smul,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s), Real.norm_of_nonneg hs0.le,
          real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
          real_inner_comm (y - x0) (x t - x0)]
        ring
      have hΦz : Φ t z ≤ (1 - s) * Φ t (x t) + s * Φ t y -
          (β t / 2) * s * (1 - s) * ‖y - x t‖ ^ 2 := by
        dsimp only [Φ]
        simp_rw [Finset.sum_add_distrib]
        rw [hlin, hnorm]
        have hΨs : ∑ _k ∈ range t, Ψ z ≤
            (1 - s) * ∑ _k ∈ range t, Ψ (x t) + s * ∑ _k ∈ range t, Ψ y := by
          rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
          nlinarith [Nat.cast_nonneg (α := ℝ) t]
        nlinarith [hβ_pos t]
      linarith
    by_contra hlt
    push Not at hlt
    have hpos_d : 0 < ‖y - x t‖ ^ 2 := by
      by_contra h0
      have hzero : ‖y - x t‖ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [hzero, mul_zero, add_zero] at hlt
      exact absurd (hopt t ht y hy) (not_le_of_gt hlt)
    set gap : ℝ := Φ t y - Φ t (x t)
    set eps : ℝ := (β t / 2) * ‖y - x t‖ ^ 2 - gap
    have heps : 0 < eps := by dsimp only [eps, gap]; linarith
    set s : ℝ := min (1 / 2 : ℝ) (eps / ((β t) * ‖y - x t‖ ^ 2))
    have hβt_pos : 0 < β t := hβ_pos t
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos heps (mul_pos hβt_pos hpos_d))
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hms := hmid s ⟨hs0, hs1⟩
    have hcancel : (β t / 2) * (1 - s) * ‖y - x t‖ ^ 2 ≤ gap := by
      have := (mul_le_mul_iff_right₀ hs0).mp (by linarith :
        s * ((β t / 2) * (1 - s) * ‖y - x t‖ ^ 2) ≤ s * gap)
      exact this
    have hs_le : s ≤ eps / (β t * ‖y - x t‖ ^ 2) := min_le_right _ _
    have hprod : s * (β t / 2 * ‖y - x t‖ ^ 2) ≤ eps / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hs_le (by positivity : 0 ≤ (β t / 2) * ‖y - x t‖ ^ 2)
      have hrhs : eps / (β t * ‖y - x t‖ ^ 2) * (β t / 2 * ‖y - x t‖ ^ 2) = eps / 2 := by
        have hne_d : ‖y - x t‖ ≠ 0 := by intro h; simp [h] at hpos_d
        field_simp [hβt_pos.ne', hne_d]
      linarith
    dsimp only [eps] at hprod
    linarith
  have hstep : ∀ t < T,
      ⟪g t, x t⟫_ℝ + Ψ (x (t + 1)) ≤ Φ (t + 1) (x (t + 1)) - Φ t (x t) + ‖g t‖ ^ 2 / (2 * β t) := by
    intro t ht
    have h1 := hsc t ht.le (x (t + 1)) (hx_mem (t + 1) ht)
    have hΦ_diff : Φ (t + 1) (x (t + 1)) = Φ t (x (t + 1)) + ⟪g t, x (t + 1)⟫_ℝ + Ψ (x (t + 1)) +
        ((β (t + 1) - β t) / 2) * ‖x (t + 1) - x0‖ ^ 2 := by
      dsimp only [Φ]; rw [Finset.sum_range_succ]; ring
    have hβ_nn : 0 ≤ ((β (t + 1) - β t) / 2) * ‖x (t + 1) - x0‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (hβ_mono t)) (by norm_num)) (sq_nonneg _)
    have hcs : ⟪g t, x t - x (t + 1)⟫_ℝ ≤
        (β t / 2) * ‖x (t + 1) - x t‖ ^ 2 + ‖g t‖ ^ 2 / (2 * β t) := by
      have h2 := real_inner_le_norm (g t) (x t - x (t + 1))
      rw [norm_sub_rev (x t) (x (t + 1))] at h2
      have hsq : 0 ≤ (β t * ‖x (t + 1) - x t‖ - ‖g t‖) ^ 2 := sq_nonneg _
      have hy : ‖g t‖ * ‖x (t + 1) - x t‖ ≤
          (β t / 2) * ‖x (t + 1) - x t‖ ^ 2 + ‖g t‖ ^ 2 / (2 * β t) := by
        rw [show (β t / 2) * ‖x (t + 1) - x t‖ ^ 2 + ‖g t‖ ^ 2 / (2 * β t) =
            (β t ^ 2 * ‖x (t + 1) - x t‖ ^ 2 + ‖g t‖ ^ 2) / (2 * β t) by
          field_simp [(hβ_pos t).ne']]
        rw [le_div_iff₀ (mul_pos (by norm_num) (hβ_pos t))]
        nlinarith
      exact h2.trans hy
    rw [inner_sub_right] at hcs
    linarith [h1, hΦ_diff, hβ_nn, hcs]
  have htel : ∑ t ∈ range T, (Φ (t + 1) (x (t + 1)) - Φ t (x t)) = Φ T (x T) - Φ 0 (x 0) := by
    clear hstep hsc hopt hΨ_conv hΨ_nn hΨ0 hx_mem hu hK
    induction T with
    | zero => simp only [Finset.range_zero, sum_empty, sub_self]
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hΦ0 : Φ 0 (x 0) = 0 := by simp [Φ, hx0]
  have hΦT : Φ T (x T) ≤ Φ T u := hopt T le_rfl u hu
  have hsum : ∑ t ∈ range T, (⟪g t, x t⟫_ℝ + Ψ (x (t + 1))) ≤
      Φ T (x T) + ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * β t) := by
    have h := Finset.sum_le_sum (s := range T) fun t ht ↦ hstep t (Finset.mem_range.mp ht)
    rw [Finset.sum_add_distrib (f := fun t ↦ Φ (t + 1) (x (t + 1)) - Φ t (x t)),
      htel, hΦ0, sub_zero] at h
    exact h
  have hΨ_shift : ∑ t ∈ range T, Ψ (x t) ≤ ∑ t ∈ range T, Ψ (x (t + 1)) := by
    cases T with
    | zero => simp only [Finset.range_zero, sum_empty, le_refl]
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, hx0, hΨ0, add_zero]
      linarith [hΨ_nn (x (n + 1)) (hx_mem (n + 1) le_rfl)]
  have hsum' : ∑ t ∈ range T, (⟪g t, x t⟫_ℝ + Ψ (x t)) ≤
      Φ T (x T) + ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * β t) := by
    simp_rw [Finset.sum_add_distrib] at hsum ⊢
    linarith [hsum, hΨ_shift]
  have hlhs : ∑ t ∈ range T, (⟪g t, x t - u⟫_ℝ + Ψ (x t) - Ψ u) =
      ∑ t ∈ range T, (⟪g t, x t⟫_ℝ + Ψ (x t)) - ∑ t ∈ range T, (⟪g t, u⟫_ℝ + Ψ u) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [inner_sub_right]; ring
  have hΦT_def : Φ T u = ∑ t ∈ range T, (⟪g t, u⟫_ℝ + Ψ u) + (β T / 2) * ‖u - x0‖ ^ 2 := rfl
  have hrhs_eq : ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * β t) =
      (1 / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 / β t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith [hsum', hΦT, hΦT_def, hlhs, hrhs_eq]

end CompositeRDA

section DistributedDualAveraging

variable {V : Type*} [Fintype V] [Nonempty V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dual-variable trajectory of **distributed network dual averaging** (`[duchi2012]`):
`z 0 i = 0`, `z (t + 1) i = (∑ j, W i j • z t j) + g t i`. -/
noncomputable def distributedDualAveragingZ (W : Matrix V V ℝ) (g : ℕ → V → H)
    (t : ℕ) (i : V) : H :=
  Nat.rec (fun _ ↦ (0 : H)) (fun k prev i' ↦ (∑ j : V, W i' j • prev j) + g k i') t i

omit [Nonempty V] in
private lemma distributedDualAveragingZ_zero (W : Matrix V V ℝ) (g : ℕ → V → H) (i : V) :
    distributedDualAveragingZ W g 0 i = 0 := rfl

omit [Nonempty V] in
private lemma distributedDualAveragingZ_succ (W : Matrix V V ℝ) (g : ℕ → V → H) (t : ℕ) (i : V) :
    distributedDualAveragingZ W g (t + 1) i =
      (∑ j : V, W i j • distributedDualAveragingZ W g t j) + g t i := rfl

/-- Primal-variable trajectory of **distributed network dual averaging** (`[duchi2012]`):
`x t i = proj (-(η t) • z t i)`. -/
noncomputable def distributedDualAveragingX (W : Matrix V V ℝ) (proj : H → H)
    (η : ℕ → ℝ) (g : ℕ → V → H) (t : ℕ) (i : V) : H :=
  proj (-(η t) • distributedDualAveragingZ W g t i)

omit [Nonempty V] in
/-- Network average of dual variables equals the cumulative sum of average gradients whenever `W`
is column-stochastic (`∑ i, W i j = 1`). -/
private lemma distributedDualAveragingZ_avg {W : Matrix V V ℝ}
    (hcol : ∀ j : V, ∑ i : V, W i j = 1) (g : ℕ → V → H) (t : ℕ) :
    ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, distributedDualAveragingZ W g t i =
      ∑ k ∈ range t, ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, g k i := by
  induction t with
  | zero => simp_rw [distributedDualAveragingZ_zero]; simp
  | succ n ih =>
    have hsum : ∑ i : V, distributedDualAveragingZ W g (n + 1) i =
        ∑ j : V, distributedDualAveragingZ W g n j + ∑ i : V, g n i := by
      simp_rw [distributedDualAveragingZ_succ]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, hcol j, one_smul]
    rw [hsum, smul_add, ih, Finset.sum_range_succ]

/-- Uniform-in-time consensus error bound for distributed dual averaging dual variables:
`√(∑ i, ‖z t i - z̄ t‖²) ≤ √|V| * L / (1 - ρ)`. -/
private lemma distributedDualAveragingZ_consensus_le {W : Matrix V V ℝ} {ρ L : ℝ}
    (hcol : ∀ j : V, ∑ i : V, W i j = 1)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hL_nn : 0 ≤ L)
    (hgap : ∀ v : V → H,
      let vBar : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, v i
      ∑ i : V, ‖(∑ j : V, W i j • v j) - vBar‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖v i - vBar‖ ^ 2)
    {g : ℕ → V → H} (hg : ∀ t i, ‖g t i‖ ≤ L) (t : ℕ) :
    let z := distributedDualAveragingZ W g
    let zBar : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, z t i
    Real.sqrt (∑ i : V, ‖z t i - zBar‖ ^ 2) ≤ Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1ρ : 0 < 1 - ρ := by linarith
  induction t with
  | zero =>
    simp_rw [distributedDualAveragingZ_zero]
    simp only [sum_const_zero, smul_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.sqrt_zero]
    positivity
  | succ n ih =>
    let z := distributedDualAveragingZ W g
    let zBar_n : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, z n i
    let gBar_n : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, g n i
    let zBar_n1 : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, z (n + 1) i
    have hmean_succ : zBar_n1 = zBar_n + gBar_n := by
      dsimp only [zBar_n1, zBar_n, gBar_n]
      rw [distributedDualAveragingZ_avg hcol g (n + 1), Finset.sum_range_succ,
        ← distributedDualAveragingZ_avg hcol g n]
    let a : V → ℝ := fun i ↦ ‖(∑ j : V, W i j • z n j) - zBar_n‖
    let b : V → ℝ := fun i ↦ ‖g n i - gBar_n‖
    have htri_pt : ∀ i : V, ‖z (n + 1) i - zBar_n1‖ ≤ a i + b i := fun i ↦ by
      have heq : z (n + 1) i - zBar_n1 =
          ((∑ j : V, W i j • z n j) - zBar_n) + (g n i - gBar_n) := by
        dsimp only [z]; rw [distributedDualAveragingZ_succ, hmean_succ]; abel
      rw [heq]; exact norm_add_le _ _
    have hmink : Real.sqrt (∑ i : V, ‖z (n + 1) i - zBar_n1‖ ^ 2) ≤
        Real.sqrt (∑ i : V, a i ^ 2) + Real.sqrt (∑ i : V, b i ^ 2) := by
      have hsq1 : ∑ i : V, ‖z (n + 1) i - zBar_n1‖ ^ 2 ≤ ∑ i : V, (a i + b i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (htri_pt i) 2
      have hcs : ∑ i : V, a i * b i ≤
          Real.sqrt (∑ i : V, a i ^ 2) * Real.sqrt (∑ i : V, b i ^ 2) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq univ a b
        have hnn_a : 0 ≤ ∑ i : V, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hnn_b : 0 ≤ ∑ i : V, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]; exact this)
          (by positivity)
      have hsq2 : ∑ i : V, (a i + b i) ^ 2 ≤
          (Real.sqrt (∑ i : V, a i ^ 2) + Real.sqrt (∑ i : V, b i ^ 2)) ^ 2 := by
        have hnn_a : 0 ≤ ∑ i : V, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hnn_b : 0 ≤ ∑ i : V, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ i : V, (a i + b i) ^ 2 =
            ∑ i : V, a i ^ 2 + 2 * ∑ i : V, a i * b i + ∑ i : V, b i ^ 2 := by
          simp_rw [add_sq]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1; congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexp, add_sq, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]
        linarith
      exact (Real.sqrt_le_sqrt (hsq1.trans hsq2)).trans_eq (Real.sqrt_sq (by positivity))
    have ha_bd : Real.sqrt (∑ i : V, a i ^ 2) ≤
        ρ * Real.sqrt (∑ i : V, ‖z n i - zBar_n‖ ^ 2) := by
      have hg1 := hgap (z n)
      exact (Real.sqrt_le_sqrt hg1).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ_nn])
    have hb_bd : Real.sqrt (∑ i : V, b i ^ 2) ≤ Real.sqrt (Fintype.card V : ℝ) * L := by
      have hvar : ∑ i : V, ‖g n i - gBar_n‖ ^ 2 ≤ ∑ i : V, ‖g n i‖ ^ 2 := by
        have hsum_g : ∑ i : V, g n i = (Fintype.card V : ℝ) • gBar_n := by
          dsimp only [gBar_n]; rw [smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul]
        have hexp : ∑ i : V, ‖g n i - gBar_n‖ ^ 2 =
            ∑ i : V, ‖g n i‖ ^ 2 - (Fintype.card V : ℝ) * ‖gBar_n‖ ^ 2 := by
          simp_rw [norm_sub_sq_real]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            ← sum_inner, hsum_g, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
        linarith [mul_nonneg hcard_pos.le (sq_nonneg ‖gBar_n‖)]
      have hgn_sq : ∑ i : V, ‖g n i‖ ^ 2 ≤ (Fintype.card V : ℝ) * L ^ 2 := by
        calc ∑ i : V, ‖g n i‖ ^ 2
            ≤ ∑ _i : V, L ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hg n i) 2
          _ = (Fintype.card V : ℝ) * L ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (Real.sqrt_le_sqrt (hvar.trans hgn_sq)).trans_eq (by
        rw [Real.sqrt_mul hcard_pos.le, Real.sqrt_sq hL_nn])
    have hrec : ρ * (Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ)) +
        Real.sqrt (Fintype.card V : ℝ) * L =
        Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ) := by
      field_simp [h1ρ.ne']; ring
    calc Real.sqrt (∑ i : V, ‖z (n + 1) i - zBar_n1‖ ^ 2)
        ≤ Real.sqrt (∑ i : V, a i ^ 2) + Real.sqrt (∑ i : V, b i ^ 2) := hmink
      _ ≤ ρ * Real.sqrt (∑ i : V, ‖z n i - zBar_n‖ ^ 2) +
            Real.sqrt (Fintype.card V : ℝ) * L := add_le_add ha_bd hb_bd
      _ ≤ ρ * (Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ)) +
            Real.sqrt (Fintype.card V : ℝ) * L :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ_nn) le_rfl
      _ = Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ) := hrec

/-- **Distributed network dual averaging regret bound** (`[duchi2012]`, Theorem 1):
on a finite network `V`, an arbitrary real Hilbert space `H`, and any convex set `K ⊆ H` with
metric projection `proj`, suppose `W : Matrix V V ℝ` is column-stochastic (`∑ i, W i j = 1`) with
spectral gap `ρ ∈ [0, 1)`. Under bounded gradients `‖g t i‖ ≤ L` and positive nonincreasing step
sizes `η t`, the actual distributed dual averaging iterates `x t i = proj (-(η t) • z t i)` satisfy
the node-averaged global regret bound
`∑_{t < T} (|V|⁻¹ * ∑ i, ⟪g t i, x t i - u⟫_ℝ) ≤`
`‖u‖² / (2 * η T) + (L² / 2 + L² / (1 - ρ)) * ∑_{t < T} η t`
for every `u ∈ K` — with exact `(1 - ρ)⁻¹` network-scaling dependence!
This statement differs from `[duchi2012]` by combining the centralized `euclidMirrorMap` dual
averaging bound with the uniform-in-time `ℓ₂` consensus bound on arbitrary real Hilbert spaces. -/
@[main_result, cite duchi2012 "Theorem 1, distributed dual averaging regret bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem distributedDualAveraging_regret_le [CompleteSpace H] {W : Matrix V V ℝ} {K : Set H}
    {proj : H → H} {η : ℕ → ℝ} {g : ℕ → V → H} {ρ L : ℝ} {u : H} {T : ℕ}
    (hproj : IsMetricProjection K proj) (hu : u ∈ K)
    (hcol : ∀ j : V, ∑ i : V, W i j = 1)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hL_nn : 0 ≤ L)
    (hgap : ∀ v : V → H,
      let vBar : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, v i
      ∑ i : V, ‖(∑ j : V, W i j • v j) - vBar‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖v i - vBar‖ ^ 2)
    (hη_pos : ∀ t, 0 < η t) (hη_anti : ∀ t, η (t + 1) ≤ η t)
    (hg : ∀ t i, ‖g t i‖ ≤ L) :
    let x := distributedDualAveragingX W proj η g
    ∑ t ∈ range T, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - u⟫_ℝ ≤
      ‖u‖ ^ 2 / (2 * η T) + (L ^ 2 / 2 + L ^ 2 / (1 - ρ)) * ∑ t ∈ range T, η t := by
  intro x
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let gBar : ℕ → H := fun t ↦ (Fintype.card V : ℝ)⁻¹ • ∑ i : V, g t i
  let gBarD : ℕ → StrongDual ℝ H := fun t ↦ innerSL ℝ (gBar t)
  let M := euclidMirrorMap hproj
  let y : ℕ → H := fun t ↦ anytimeDualAveraging M η gBarD t
  have hy_eq : ∀ t, y t =
      proj (-(η t) • ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, distributedDualAveragingZ W g t i)) := by
    intro t
    rw [distributedDualAveragingZ_avg hcol g t]
    change proj ((InnerProductSpace.toDual ℝ H).symm (η t • dualAveragingScore 0 gBarD t)) = _
    apply congrArg proj
    rw [dualAveragingScore, zero_sub, smul_neg, map_neg, map_smul, map_sum, neg_smul]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact ext_inner_right ℝ fun w ↦ by
      simp only [gBarD, gBar, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  have hcent := dualAveraging_regret_le (isQuadraticFenchelCoupling_euclidMirrorMap hproj)
    (by norm_num : (0 : ℝ) < 1 / 2) hη_pos hη_anti gBarD T hu
  have hfc0 : M.fenchelCoupling u 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    change (1 / 2 : ℝ) * ‖u‖ ^ 2 + ((0 : StrongDual ℝ H) (M.choice 0) -
      (1 / 2 : ℝ) * ‖M.choice 0‖ ^ 2) - (0 : StrongDual ℝ H) u ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2
    simp only [_root_.zero_apply]; linarith [sq_nonneg ‖M.choice 0‖]
  have hgBar_bd : ∀ t, ‖gBarD t‖ ≤ L := fun t ↦ by
    have h1 : ‖gBarD t‖ = ‖gBar t‖ := innerSL_apply_norm ℝ (gBar t)
    rw [h1]; dsimp only [gBar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    have hsum : ‖∑ i : V, g t i‖ ≤ (Fintype.card V : ℝ) * L :=
      (norm_sum_le univ (g t)).trans (by
        calc ∑ i : V, ‖g t i‖ ≤ ∑ _i : V, L := Finset.sum_le_sum fun i _ ↦ hg t i
          _ = (Fintype.card V : ℝ) * L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    calc (Fintype.card V : ℝ)⁻¹ * ‖∑ i : V, g t i‖
        ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = L := by field_simp [hcard_pos.ne']
  have hcent_bd : ∑ t ∈ range T, ⟪gBar t, y t - u⟫_ℝ ≤
      ‖u‖ ^ 2 / (2 * η T) + (L ^ 2 / 2) * ∑ t ∈ range T, η t := by
    have h1 : ∑ t ∈ range T, ⟪gBar t, y t - u⟫_ℝ = ∑ t ∈ range T, gBarD t (y t - u) := rfl
    rw [h1]
    have hfc_div : M.fenchelCoupling u 0 / η T ≤ ‖u‖ ^ 2 / (2 * η T) := by
      rw [show ‖u‖ ^ 2 / (2 * η T) = ((1 / 2 : ℝ) * ‖u‖ ^ 2) / η T by ring]
      exact div_le_div_of_nonneg_right hfc0 (hη_pos T).le
    have hgs : ∑ t ∈ range T, η t * ‖gBarD t‖ ^ 2 / (4 * (1 / 2 : ℝ)) ≤
        (L ^ 2 / 2) * ∑ t ∈ range T, η t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hsq : ‖gBarD t‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgBar_bd t) 2
      have := mul_le_mul_of_nonneg_left hsq (hη_pos t).le
      linarith
    linarith
  have hcons_bd : ∀ t, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - y t⟫_ℝ ≤
      (L ^ 2 / (1 - ρ)) * η t := by
    intro t
    have hstep1 : ∑ i : V, ⟪g t i, x t i - y t⟫_ℝ ≤ L * ∑ i : V, ‖x t i - y t‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc ⟪g t i, x t i - y t⟫_ℝ ≤ ‖g t i‖ * ‖x t i - y t‖ := real_inner_le_norm _ _
        _ ≤ L * ‖x t i - y t‖ := mul_le_mul_of_nonneg_right (hg t i) (norm_nonneg _)
    let zBar_t : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, distributedDualAveragingZ W g t i
    have hlip_i : ∀ i : V, ‖x t i - y t‖ ≤ η t * ‖distributedDualAveragingZ W g t i - zBar_t‖ :=
      fun i ↦ by
        dsimp only [x, distributedDualAveragingX]
        rw [hy_eq t]
        have hp := hproj.norm_sub_le (-(η t) • distributedDualAveragingZ W g t i) (-(η t) • zBar_t)
        rw [← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg (hη_pos t).le] at hp
        exact hp
    have hcs_V : ∑ i : V, ‖distributedDualAveragingZ W g t i - zBar_t‖ ≤
        Real.sqrt (Fintype.card V : ℝ) *
          Real.sqrt (∑ i : V, ‖distributedDualAveragingZ W g t i - zBar_t‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ (1 : ℝ))
        (fun i ↦ ‖distributedDualAveragingZ W g t i - zBar_t‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsq
      have hnn : 0 ≤ ∑ i : V, ‖distributedDualAveragingZ W g t i - zBar_t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hcard_pos.le, Real.sq_sqrt hnn]; exact hsq)
        (by positivity)
    have hcons := distributedDualAveragingZ_consensus_le hcol hρ_nn hρ_lt hL_nn hgap hg t
    have hsum_xy : ∑ i : V, ‖x t i - y t‖ ≤
        η t * ((Fintype.card V : ℝ) * L / (1 - ρ)) := by
      calc ∑ i : V, ‖x t i - y t‖
          ≤ η t * ∑ i : V, ‖distributedDualAveragingZ W g t i - zBar_t‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hlip_i i
        _ ≤ η t * (Real.sqrt (Fintype.card V : ℝ) *
              (Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ))) :=
            mul_le_mul_of_nonneg_left (hcs_V.trans (mul_le_mul_of_nonneg_left hcons
              (Real.sqrt_nonneg _))) (hη_pos t).le
        _ = η t * ((Fintype.card V : ℝ) * L / (1 - ρ)) := by
            rw [show Real.sqrt (Fintype.card V : ℝ) *
              (Real.sqrt (Fintype.card V : ℝ) * L / (1 - ρ)) =
              (Real.sqrt (Fintype.card V : ℝ) ^ 2) * L / (1 - ρ) by ring,
              Real.sq_sqrt hcard_pos.le]
    calc (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - y t⟫_ℝ
        ≤ (Fintype.card V : ℝ)⁻¹ * (L * (η t * ((Fintype.card V : ℝ) * L / (1 - ρ)))) :=
          mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hsum_xy hL_nn))
            (by positivity)
      _ = (L ^ 2 / (1 - ρ)) * η t := by field_simp [hcard_pos.ne']
  have hsplit : ∀ t, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - u⟫_ℝ =
      ⟪gBar t, y t - u⟫_ℝ + (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - y t⟫_ℝ := by
    intro t
    have h1 : ⟪gBar t, y t - u⟫_ℝ = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, y t - u⟫_ℝ := by
      dsimp only [gBar]; rw [real_inner_smul_left, sum_inner]
    rw [h1, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_add_right, show (y t - u) + (x t i - y t) = x t i - u by abel]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hcons_sum : ∑ t ∈ range T, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - y t⟫_ℝ ≤
      (L ^ 2 / (1 - ρ)) * ∑ t ∈ range T, η t := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hcons_bd t
  linarith

/-- **Anytime `O(√T)` distributed network dual averaging regret** (`[duchi2012]`):
choosing `η t = α / √(t + 1)` (`α > 0`) achieves anytime `O(√T)` regret with explicit `(1 - ρ)⁻¹`
network-gap scaling on arbitrary finite connected networks and arbitrary real Hilbert spaces `H`.
This statement differs from `[duchi2012]` by stating the explicit anytime `√(T + 1)` / `√T`
constant for the distributed dual averaging iterates. -/
@[main_result, cite duchi2012 "Theorem 1, O(sqrt(T)) distributed dual averaging scaling"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem distributedDualAveraging_sqrt_regret_le [CompleteSpace H] {W : Matrix V V ℝ} {K : Set H}
    {proj : H → H} {α ρ L : ℝ} {g : ℕ → V → H} {u : H} {T : ℕ}
    (hproj : IsMetricProjection K proj) (hu : u ∈ K)
    (hcol : ∀ j : V, ∑ i : V, W i j = 1)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hL_nn : 0 ≤ L) (hα : 0 < α)
    (hgap : ∀ v : V → H,
      let vBar : H := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, v i
      ∑ i : V, ‖(∑ j : V, W i j • v j) - vBar‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖v i - vBar‖ ^ 2)
    (hg : ∀ t i, ‖g t i‖ ≤ L) :
    let η : ℕ → ℝ := fun k ↦ α / Real.sqrt ((k : ℝ) + 1)
    let x := distributedDualAveragingX W proj η g
    ∑ t ∈ range T, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ⟪g t i, x t i - u⟫_ℝ ≤
      (‖u‖ ^ 2 / (2 * α)) * Real.sqrt ((T : ℝ) + 1) +
        (α * L ^ 2 + 2 * α * L ^ 2 / (1 - ρ)) * Real.sqrt (T : ℝ) := by
  intro η x
  have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hη_anti : ∀ t, η (t + 1) ≤ η t := fun t ↦
    div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by push_cast; linarith))
  have hbase := distributedDualAveraging_regret_le hproj hu hcol hρ_nn hρ_lt hL_nn hgap
    hη_pos hη_anti hg (T := T)
  have hterm1 : ‖u‖ ^ 2 / (2 * η T) = (‖u‖ ^ 2 / (2 * α)) * Real.sqrt ((T : ℝ) + 1) := by
    dsimp only [η]
    field_simp [hα.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < T + 1)).ne']
  have hsum : ∑ t ∈ range T, η t ≤ 2 * α * Real.sqrt (T : ℝ) := by
    calc ∑ t ∈ range T, η t
        = α * ∑ t ∈ range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [η]; ring
      _ ≤ α * (2 * Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (da_sum_inv_sqrt_succ_le T) hα.le
      _ = 2 * α * Real.sqrt (T : ℝ) := by ring
  have hcoef_nn : 0 ≤ L ^ 2 / 2 + L ^ 2 / (1 - ρ) := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hterm2 : (L ^ 2 / 2 + L ^ 2 / (1 - ρ)) * ∑ t ∈ range T, η t ≤
      (α * L ^ 2 + 2 * α * L ^ 2 / (1 - ρ)) * Real.sqrt (T : ℝ) := by
    calc (L ^ 2 / 2 + L ^ 2 / (1 - ρ)) * ∑ t ∈ range T, η t
        ≤ (L ^ 2 / 2 + L ^ 2 / (1 - ρ)) * (2 * α * Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hcoef_nn
      _ = (α * L ^ 2 + 2 * α * L ^ 2 / (1 - ρ)) * Real.sqrt (T : ℝ) := by ring
  linarith

end DistributedDualAveraging

end OptimizationDynamics.Game
