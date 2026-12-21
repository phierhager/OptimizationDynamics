/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.StochasticOptimization.ExpectedSGD
import OptimizationDynamics.Convergence.StochasticOptimization.BiasedSGD
import OptimizationDynamics.Convergence.StochasticOptimization.IterateBoundedness
import OptimizationDynamics.Convergence.StochasticOptimization.PolyakRuppert
import OptimizationDynamics.Convergence.StochasticOptimization.HighProbabilitySGD
import Mathlib.Analysis.Convex.Strong

/-!
# Regression tests for stochastic optimization (`Section 8`)

Concrete Bernoulli coin-flip stochastic gradient descent instantiations on `f(x) = x² / 2`
exercising `8.01` (`ExpectedSGD`), `8.02` (`BiasedSGD`), `8.06` (`IterateBoundedness`),
`8.07` (`PolyakRuppert`), and `8.09` (`HighProbabilitySGD`) with genuine non-zero centered noise
`ξ 0 true = 1`, `ξ 0 false = -1`.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set OptimizationDynamics
open OptimizationDynamics.StochasticOptimization
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamicsTest.StochasticOptimization

private def coinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma coinMeasure_isProb : IsProbabilityMeasure coinMeasure := by
  constructor
  simp [coinMeasure, ENNReal.inv_two_add_inv_two]

attribute [local instance] coinMeasure_isProb

private def coinFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      cases k <;> simp
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ _ => exact le_rfl

private def coinNoise : ℕ → Bool → ℝ
  | 0, true => 1
  | 0, false => -1
  | _ + 1, _ => 0

private lemma coinMeasure_integral (g : Bool → ℝ) :
    ∫ b, g b ∂coinMeasure = (2⁻¹ : ℝ) * g true + (2⁻¹ : ℝ) * g false := by
  have hi_t : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi_f : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [coinMeasure, integral_add_measure hi_t hi_f, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma coinNoise_measurable (n : ℕ) :
    StronglyMeasurable[coinFiltration (n + 1)] (coinNoise n) := by
  change StronglyMeasurable[(⊤ : MeasurableSpace Bool)] (coinNoise n)
  exact (measurable_of_countable (coinNoise n)).stronglyMeasurable

private lemma coinNoise_memLp (n : ℕ) : MemLp (coinNoise n) 2 coinMeasure := by
  refine (memLp_const (1 : ℝ) : MemLp (fun _ : Bool ↦ (1 : ℝ)) 2 coinMeasure).of_le
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun b ↦ ?_)
  cases n with
  | zero => cases b <;> simp [coinNoise]
  | succ k => simp [coinNoise]

private lemma coinNoise_norm_le (n : ℕ) : ∀ᵐ b ∂coinMeasure, ‖coinNoise n b‖ ≤ (1 : ℝ) :=
  ae_of_all _ fun b ↦ by
    cases n with
    | zero => cases b <;> simp [coinNoise]
    | succ k => simp [coinNoise]

private lemma coinNoise_condMean (n : ℕ) :
    coinMeasure[coinNoise n | coinFiltration n] =ᵐ[coinMeasure] 0 := by
  cases n with
  | zero =>
    have hc : coinMeasure[coinNoise 0 | ⊥] =
        fun _ ↦ ∫ b, coinNoise 0 b ∂coinMeasure :=
      MeasureTheory.condExp_bot (μ := coinMeasure) (coinNoise 0)
    have hint : ∫ b, coinNoise 0 b ∂coinMeasure = 0 := by
      rw [coinMeasure_integral]; simp [coinNoise]
    refine ae_of_all _ fun b ↦ ?_
    change coinMeasure[coinNoise 0 | ⊥] b = (0 : Bool → ℝ) b
    rw [hc, hint, Pi.zero_apply]
  | succ k =>
    have hz : coinNoise (k + 1) = 0 := by ext b; simp [coinNoise]
    rw [hz, condExp_zero]

private lemma coinNoise_condVar (n : ℕ) :
    coinMeasure[fun b ↦ ‖coinNoise n b‖ ^ 2 | coinFiltration n] ≤ᵐ[coinMeasure]
      fun _ ↦ (1 : ℝ) := by
  have hi : Integrable (fun b ↦ ‖coinNoise n b‖ ^ 2) coinMeasure :=
    (coinNoise_memLp n).norm.integrable_sq
  have hpt : (fun b ↦ ‖coinNoise n b‖ ^ 2) ≤ᵐ[coinMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [coinNoise_norm_le n] with b hb
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num)
  have hm := condExp_mono hi (integrable_const (1 : ℝ)) hpt (m := coinFiltration n)
  filter_upwards [hm] with b hb
  rw [condExp_const (μ := coinMeasure) (coinFiltration.le n) (1 : ℝ)] at hb
  exact hb

private def quadObj (x : ℝ) : ℝ := x ^ 2 / 2

private lemma quadObj_fderiv (x : ℝ) : HasFDerivAt quadObj (innerSL ℝ x) x := by
  have hd : HasDerivAt quadObj x x := by
    have h0 := ((hasDerivAt_id x).pow 2).div_const 2
    change HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x
    refine h0.congr_deriv ?_
    simp only [Nat.cast_ofNat, id_eq]
    ring
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp [innerSL_apply_apply]

private lemma quadObj_lipschitz : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id

private lemma quadObj_strongConvex : StrongConvexOn univ (1 : ℝ) quadObj := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [quadObj, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [show b = 1 - a by linarith]
  nlinarith [sq_nonneg (x - y)]

private lemma quadObj_PL : IsPolyakLojasiewicz (1 : ℝ) quadObj id 0 := by
  intro x
  simp only [quadObj, id_eq, sub_zero, Real.norm_eq_abs, sq_abs]
  linarith

private lemma quadObj_lower (x : ℝ) : (0 : ℝ) ≤ quadObj x := by
  dsimp only [quadObj]; positivity

/-! ### Instantiation tests for 8.01, 8.02, 8.06, 8.07, 8.09 -/

theorem test_expected_sgd_strongly_convex :
    let η : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 2)
    let x := robbinsMonro id η coinNoise (fun _ ↦ (2 : ℝ))
    ∫ b, ‖x 10 b - 0‖ ^ 2 ∂coinMeasure ≤ (8 : ℝ) / 12 := by
  have h := sgd_strongly_convex_diminishing_mean_square_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (μs := 1) (γ := 2) (A := 0) (B := 0) (C := 1) (x₀ := 2) (xStar := 0)
    zero_lt_one quadObj_strongConvex quadObj_fderiv quadObj_lipschitz rfl le_rfl
    le_rfl le_rfl zero_le_one (by norm_num) coinNoise_measurable coinNoise_memLp
    coinNoise_condMean
    (by
      intro n
      filter_upwards [coinNoise_condVar n] with b hb
      simpa using hb)
    10
  dsimp only at h ⊢
  simp only [one_mul] at h
  refine h.trans_eq ?_
  norm_num

theorem test_expected_sgd_pl_const_step :
    let x := robbinsMonro id (fun _ ↦ (1 / 2 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ))
    ∫ b, quadObj (x 4 b) - 0 ∂coinMeasure ≤ (3 / 4 : ℝ) ^ 4 * 2 + 1 / 2 := by
  have h := sgd_polyak_lojasiewicz_const_step_expected_objective_gap_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (x₀ := 2) quadObj_fderiv quadObj_lipschitz (μpl := 1) (fmin := 0)
    zero_lt_one quadObj_PL quadObj_lower (η0 := 1 / 2) (A := 0) (B := 0) (C := 1)
    (by norm_num) le_rfl le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)
    coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (by
      intro n
      filter_upwards [coinNoise_condVar n] with b hb
      simpa using hb)
    4
  dsimp only at h ⊢
  refine h.trans_eq ?_
  simp only [quadObj]
  norm_num

theorem test_biased_sgd_strongly_coercive :
    let bias : ℕ → Bool → ℝ := fun _ _ ↦ (1 / 4 : ℝ)
    let x := robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) (fun n b ↦ bias n b + coinNoise n b)
      (fun _ ↦ (2 : ℝ))
    ∫ b, ‖x 3 b - 0‖ ^ 2 ∂coinMeasure ≤
      (3 / 4 : ℝ) ^ 3 * 4 + (2 + 1 / 2 : ℝ) * (1 / 16) + 1 / 4 := by
  have h := biasedSgd_strongly_coercive_const_step_mean_square_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (b := fun _ _ ↦ (1 / 4 : ℝ)) (ξ := coinNoise) (xStar := 0) (x₀ := 2) (κ := 1) (L_lip := 1)
    zero_lt_one
    (fun v ↦ by simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq, one_mul]; exact le_rfl)
    quadObj_lipschitz (fun v ↦ by simp only [id_eq, sub_zero, one_mul]; exact le_rfl)
    quadObj_fderiv (η0 := 1 / 4) (ζ := 1 / 4) (B := 0) (σ2 := 1)
    (by norm_num) (by norm_num) le_rfl zero_le_one (by norm_num) (by norm_num)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _)
    coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num)
    (by
      intro n
      filter_upwards [coinNoise_condVar n] with b hb
      simpa using hb)
    3
  dsimp only at h ⊢
  refine h.trans_eq ?_
  norm_num

theorem test_iterate_boundedness_almost_sure :
    let η : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    let x := robbinsMonro id η coinNoise (fun _ ↦ (2 : ℝ))
    ∀ᵐ b ∂coinMeasure, (∃ l, Filter.Tendsto (fun n ↦ ‖x n b - 0‖ ^ 2) Filter.atTop (nhds l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n b‖) := by
  refine OptimizationDynamics.StochasticOptimization.sgd_convex_almost_sure_bounded
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (xStar := 0) (x₀ := 2) (η := fun n ↦ ((n : ℝ) + 2)⁻¹) (ξ := coinNoise)
    (A := 1) (B := 0)
    (quadObj_strongConvex.convexOn fun _ ↦ by positivity) quadObj_fderiv quadObj_lipschitz rfl
    (fun n ↦ by positivity) ?_ coinNoise_measurable coinNoise_memLp coinNoise_condMean
    zero_le_one le_rfl (by
      intro n
      filter_upwards [coinNoise_condVar n] with b hb
      have hsq0 : 0 ≤
          ‖robbinsMonro id (fun n ↦ ((n : ℝ) + 2)⁻¹) coinNoise (fun _ ↦ (2 : ℝ)) n b - 0‖ ^ 2 :=
        sq_nonneg _
      linarith)
  have hs : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ ^ 2 := by
    simpa only [← inv_pow] using Real.summable_nat_pow_inv.mpr one_lt_two
  have hshift := (summable_nat_add_iff 2).mpr hs
  refine hshift.congr fun n ↦ ?_
  push_cast
  ring

theorem test_polyak_ruppert_weighted_inv_linear :
    let η : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 4)
    let w : ℕ → ℝ := fun k ↦ (k : ℝ) + 4 - 1
    let x := robbinsMonro id η coinNoise (fun _ ↦ (2 : ℝ))
    ∫ b, quadObj ((range 10).centerMass w (fun t ↦ x t b)) - 0 ∂coinMeasure ≤
      24 / (10 * 15) + 4 / 15 := by
  have h := polyak_ruppert_strongly_convex_weighted_inv_linear_rate
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (μs := 1) (γ := 4) (A := 0) (B := 0) (C := 1) (xStar := 0) (x₀ := 2)
    zero_lt_one quadObj_strongConvex quadObj_fderiv quadObj_lipschitz rfl (by norm_num)
    le_rfl le_rfl zero_le_one (by norm_num) coinNoise_measurable coinNoise_memLp
    coinNoise_condMean
    (by
      intro n
      filter_upwards [coinNoise_condVar n] with b hb
      simpa using hb)
    (T := 10) (by norm_num)
  dsimp only at h ⊢
  simp only [one_mul, show quadObj 0 = 0 by norm_num [quadObj]] at h
  refine h.trans_eq ?_
  norm_num

theorem test_polyak_ruppert_linear_uniform :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let η : ℕ → ℝ := fun k ↦ (Real.sqrt ((k : ℝ) + 4))⁻¹
    let x := robbinsMonro (fun v ↦ A (v - 0)) η coinNoise (fun _ ↦ (2 : ℝ))
    ∫ b, ‖(range 16).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t b) - 0‖ ^ 2 ∂coinMeasure ≤
      2 / 16 + 6 * 4 * 4 / 16 ^ 2 + 6 * 8 * Real.sqrt 20 / 16 ^ 2 + 9 * 8 / (2 * 2 * 16) := by
  have h := polyak_ruppert_linear_uniform_inv_linear_rate
    (μ := coinMeasure) (ℱ := coinFiltration) (A := ContinuousLinearMap.id ℝ ℝ)
    (xStar := 0) (x₀ := 2) (κ := 1) (γ := 4) (σ2 := 1)
    zero_lt_one (fun v ↦ by simp) (by norm_num)
    (by
      have hnorm : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h4 : ‖ContinuousLinearMap.id ℝ ℝ‖ ^ 4 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) hnorm
      linarith)
    zero_le_one coinNoise_measurable coinNoise_memLp coinNoise_condMean coinNoise_condVar
    (T := 16) (by norm_num)
  dsimp only at h ⊢
  simp only [one_mul] at h
  refine h.trans_eq ?_
  have hsg : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hB : max (Real.sqrt 4 * ‖(2 : ℝ) - 0‖ ^ 2) (4 * (1 : ℝ) / 1 ^ 2) = 8 := by
    rw [hsg]; norm_num
  rw [hB, hsg]
  norm_num

private lemma coin_iterate_bound (n : ℕ) (b : Bool) :
    ‖robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) n b‖ ≤ (3 : ℝ) := by
  induction n with
  | zero =>
    rw [robbinsMonro_zero]
    norm_num
  | succ k ih =>
    rw [robbinsMonro_succ]
    have hk : |coinNoise k b| ≤ 1 := by
      cases k with
      | zero => cases b <;> simp [coinNoise]
      | succ m => simp [coinNoise]
    simp only [id_eq, smul_eq_mul, Real.norm_eq_abs] at ih ⊢
    have hcalc : robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) k b -
        1 / 4 * (robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) k b +
          coinNoise k b) =
        (3 / 4 : ℝ) * robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) k b -
          (1 / 4 : ℝ) * coinNoise k b := by ring
    rw [hcalc]
    calc |(3 / 4 : ℝ) * robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) k b -
          (1 / 4 : ℝ) * coinNoise k b|
        ≤ |(3 / 4 : ℝ) * robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) k b| +
            |(1 / 4 : ℝ) * coinNoise k b| := abs_sub _ _
      _ = (3 / 4 : ℝ) * |robbinsMonro id (fun _ ↦ (1 / 4 : ℝ)) coinNoise (fun _ ↦ (2 : ℝ)) k b| +
            (1 / 4 : ℝ) * |coinNoise k b| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ (3 / 4 : ℝ) * 3 + (1 / 4 : ℝ) * 1 := by gcongr
      _ ≤ 3 := by norm_num

theorem test_high_probability_bernstein_convex :
    let η : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let x := robbinsMonro id η coinNoise (fun _ ↦ (2 : ℝ))
    coinMeasure.real {b | (4 + (16 : ℝ) * (1 / 16) + 2) / 4 ≤
        quadObj ((range 16).centerMass η (fun t ↦ x t b)) - 0} ≤
      Real.exp (-4 / (4 * 16 * (8 * (1 / 16) * 9 * 1 + 2 * (1 / 256) * 1 * 1) +
        2 * (2 * (1 / 4) * 3 * 1 + (1 / 16) * 1) * 2)) := by
  have h := OptimizationDynamics.StochasticOptimization.sgd_convex_high_probability_bernstein
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (xStar := 0) (x₀ := 2) (η := fun _ ↦ (1 / 4 : ℝ))
    (ηmax := 1 / 4) (R := 3) (M := 1) (σ2 := 1)
    (quadObj_strongConvex.convexOn fun _ ↦ by positivity) quadObj_fderiv quadObj_lipschitz rfl
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n ↦ ae_of_all _ fun b ↦ by simpa using coin_iterate_bound n b)
    coinNoise_measurable coinNoise_norm_le coinNoise_condMean coinNoise_condVar
    (T := 16) (by norm_num) (ε := 2) (by norm_num)
  dsimp only at h ⊢
  simp only [show quadObj 0 = 0 by norm_num [quadObj], sub_zero, sum_const, card_range,
    nsmul_eq_mul] at h
  norm_num at h ⊢
  exact h

theorem test_time_uniform_freedman_nonconvex :
    let η : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    let x := robbinsMonro id η coinNoise (fun _ ↦ (2 : ℝ))
    (∀ n, ∀ᵐ b ∂coinMeasure, ‖id (x n b)‖ ≤ (3 : ℝ)) →
    coinMeasure.real {b | ∃ N : ℕ, 0 < ∑ n ∈ range N, η n ∧ ∀ n ∈ range N,
        (2 * (quadObj 2 - 0) + 1 * 1 * ∑ k ∈ range N, η k ^ 2 + 2 * 1) /
          (∑ k ∈ range N, η k) ≤ ‖id (x n b)‖ ^ 2} ≤
      Real.exp (-1 ^ 2 / (4 * (2 * 9 * 1 * (1 / 3 : ℝ) + 1 ^ 2 * 1 * 1 * (1 / 15 : ℝ) / 2) +
        2 * ((1 / 2 : ℝ) * 3 * 1 + (1 * (1 / 2 : ℝ) ^ 2 / 2) * 1 ^ 2) * 1)) := by
  dsimp only
  intro hG
  have hη : ∀ n, 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by positivity
  have hηmax : ∀ n, (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) := fun n ↦ by
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']
      _ ≤ (1 / 2 : ℝ) * 1 := by gcongr
      _ = 1 / 2 := mul_one _
  have hstep : ∀ n, (1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := fun n ↦ by
    linarith [hηmax n]
  have hS2 : ∀ N, ∑ n ∈ range N, ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 ≤ (1 / 3 : ℝ) := by
    intro N
    have hsum_eq : ∑ n ∈ range N, ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 =
        (1 / 4 : ℝ) * ∑ n ∈ range N, (1 / 4 : ℝ) ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      calc ((1 / 2 : ℝ) ^ (n + 1)) ^ 2
          = ((1 / 2 : ℝ) ^ 2) ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (1 / 4 : ℝ) ^ (n + 1) := by norm_num
        _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by rw [pow_succ']
    rw [hsum_eq, geom_sum_eq (by norm_num)]
    have heq : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1)) =
        (1 - (1 / 4 : ℝ) ^ N) / 3 := by ring
    rw [heq]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
    have hdiv : (1 - (1 / 4 : ℝ) ^ N) / 3 ≤ 1 / 3 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact hdiv
  have hS4 : ∀ N, ∑ n ∈ range N, ((1 / 2 : ℝ) ^ (n + 1)) ^ 4 ≤ (1 / 15 : ℝ) := by
    intro N
    have hsum_eq : ∑ n ∈ range N, ((1 / 2 : ℝ) ^ (n + 1)) ^ 4 =
        (1 / 16 : ℝ) * ∑ n ∈ range N, (1 / 16 : ℝ) ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      calc ((1 / 2 : ℝ) ^ (n + 1)) ^ 4
          = ((1 / 2 : ℝ) ^ 4) ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (1 / 16 : ℝ) ^ (n + 1) := by norm_num
        _ = (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ n := by rw [pow_succ']
    rw [hsum_eq, geom_sum_eq (by norm_num)]
    have heq : (1 / 16 : ℝ) * (((1 / 16 : ℝ) ^ N - 1) / (1 / 16 - 1)) =
        (1 - (1 / 16 : ℝ) ^ N) / 15 := by ring
    rw [heq]
    have hp : 0 ≤ (1 / 16 : ℝ) ^ N := by positivity
    have hdiv : (1 - (1 / 16 : ℝ) ^ N) / 15 ≤ 1 / 15 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact hdiv
  have hres := OptimizationDynamics.StochasticOptimization.sgd_nonconvex_time_uniform_freedman
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    (fmin := 0) (x₀ := 2) (η := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    (ηmax := 1 / 2) (G := 3) (M := 1) (σ2 := 1) (S2 := 1 / 3) (S4 := 1 / 15)
    quadObj_fderiv quadObj_lipschitz quadObj_lower hη hηmax hstep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS2 hS4 hG coinNoise_measurable coinNoise_norm_le coinNoise_condMean coinNoise_condVar
    (ε := 1) (by norm_num)
  dsimp only at hres ⊢
  refine hres.trans_eq ?_
  norm_num

end OptimizationDynamicsTest.StochasticOptimization
