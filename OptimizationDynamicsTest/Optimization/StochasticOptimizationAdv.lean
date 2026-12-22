/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.StochasticOptimization.MarkovianSA
import OptimizationDynamics.Convergence.StochasticOptimization.AsynchronousSA
import OptimizationDynamics.Convergence.StochasticOptimization.TwoTimescaleSA
import OptimizationDynamics.Convergence.StochasticOptimization.AsymptoticNormality
import OptimizationDynamics.Convergence.StochasticOptimization.AdaGradRMSProp
import OptimizationDynamics.Convergence.StochasticOptimization.Adam
import OptimizationDynamics.Convergence.StochasticOptimization.StochasticMomentum

/-!
# Advanced Stochastic Optimization Convergence Tests (`8.03`–`8.05`, `8.08`, `8.13`–`8.16`)

Self-contained regression tests instantiating the Batch 2 convergence theorems on concrete
Markovian, delayed asynchronous, two-timescale, asymptotic-normality, AdaGrad/RMSProp,
Adam/AMSGrad, and stochastic momentum (Heavy-Ball and Nesterov AC-SA) problems.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology

namespace OptimizationDynamicsTest.StochasticOptimizationAdv

open OptimizationDynamics
open OptimizationDynamics.StochasticOptimization

section Helpers

private noncomputable def coinMeasure : Measure Bool :=
  (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure coinMeasure := by
  dsimp [coinMeasure]
  infer_instance

private noncomputable def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' n := by split_ifs <;> [exact bot_le; exact le_rfl]

private def coinNoise : ℕ → Bool → ℝ
  | 0, true => 1
  | 0, false => -1
  | _ + 1, _ => 0

private lemma coinNoise_measurable (n : ℕ) : StronglyMeasurable (coinNoise n) :=
  .of_discrete

private lemma coinNoise_memLp (n : ℕ) : MemLp (coinNoise n) 2 coinMeasure :=
  MemLp.of_bound (coinNoise_measurable n).aestronglyMeasurable 1 <|
    ae_of_all _ fun b ↦ by cases n <;> cases b <;> norm_num [coinNoise]

private lemma coin_integral_eq (f : Bool → ℝ) :
    ∫ b, f b ∂coinMeasure = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  have ht : coinMeasure.real {true} = 1 / 2 := by
    rw [Measure.real_def, coinMeasure,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  have hf : coinMeasure.real {false} = 1 / 2 := by
    rw [Measure.real_def, coinMeasure,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  simp only [Fintype.sum_bool, smul_eq_mul]
  rw [ht, hf]
  ring

private lemma coinNoise_condMean (n : ℕ) :
    coinMeasure[coinNoise n | coinFiltration n] =ᵐ[coinMeasure] 0 := by
  cases n with
  | zero =>
    change coinMeasure[coinNoise 0 | ⊥] =ᵐ[coinMeasure] 0
    rw [condExp_bot]
    have hmean : ∫ b, coinNoise 0 b ∂coinMeasure = 0 := by
      rw [coin_integral_eq]
      norm_num [coinNoise]
    filter_upwards with b
    exact hmean
  | succ k =>
    have hzero : coinNoise (k + 1) = 0 := by funext b; rfl
    rw [hzero]
    exact Filter.EventuallyEq.of_eq condExp_zero

private lemma coinNoise_condVar (n : ℕ) :
    coinMeasure[fun b ↦ ‖coinNoise n b‖ ^ 2 | coinFiltration n] ≤ᵐ[coinMeasure]
      fun _ ↦ (1 : ℝ) ^ 2 := by
  have hmono : coinMeasure[fun b ↦ ‖coinNoise n b‖ ^ 2 | coinFiltration n] ≤ᵐ[coinMeasure]
      coinMeasure[fun _ : Bool ↦ (1 : ℝ) ^ 2 | coinFiltration n] :=
    condExp_mono Integrable.of_finite Integrable.of_finite <|
      ae_of_all _ fun b ↦ by cases n <;> cases b <;> norm_num [coinNoise]
  filter_upwards [hmono] with b hb
  rwa [condExp_const (coinFiltration.le n) ((1 : ℝ) ^ 2)] at hb

private noncomputable def quadObj (x : ℝ) : ℝ := x ^ 2 / 2

private lemma quadObj_continuous : Continuous quadObj := by
  unfold quadObj; fun_prop

private lemma quadObj_fderiv (x : ℝ) : HasFDerivAt quadObj ((innerSL ℝ) (id x)) x := by
  have hs : HasDerivAt quadObj (id x) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have hval : (2 * x ^ 1) / 2 = id x := by simp [id_eq]
    rw [hval] at hpow
    exact hpow
  refine hs.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  change y • id x = inner ℝ (id x) y
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

private lemma quadObj_lipschitz : LipschitzWith 1 (id : ℝ → ℝ) :=
  LipschitzWith.id

private lemma quadObj_convex (u v : ℝ) :
    quadObj v ≥ quadObj u + inner ℝ (id u) (v - u) := by
  simp only [quadObj, id_eq, RCLike.inner_apply, conj_trivial, mul_comm (v - u) u]
  nlinarith [sq_nonneg (v - u)]

private lemma quadObj_smooth (u v : ℝ) :
    quadObj v ≤ quadObj u + inner ℝ (id u) (v - u) + (1 : ℝ) / 2 * ‖v - u‖ ^ 2 := by
  simp only [quadObj, id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  linarith

private lemma cosObj_smooth (u v : ℝ) :
    (1 - Real.cos v) ≤ (1 - Real.cos u) + Real.sin u * (v - u) +
      (1 : ℝ) / 2 * (v - u) ^ 2 := by
  have hint_eq : ∫ t in u..v, Real.sin t = (1 - Real.cos v) - (1 - Real.cos u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))
      (Real.continuous_sin.intervalIntegrable u v)
  have hsin_lip : ∀ a b : ℝ, |Real.sin a - Real.sin b| ≤ |a - b| := fun a b ↦ by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  have hbound : ∫ t in u..v, (Real.sin t - Real.sin u) ≤ (1 : ℝ) / 2 * (v - u) ^ 2 := by
    rcases le_total u v with huv | hvu
    · calc ∫ t in u..v, (Real.sin t - Real.sin u)
          ≤ ∫ t in u..v, (t - u) := by
            refine intervalIntegral.integral_mono_on huv
              ((Real.continuous_sin.sub continuous_const).intervalIntegrable u v)
              ((continuous_id.sub continuous_const).intervalIntegrable u v) fun t ht ↦ ?_
            have h1 := (abs_le.mp (hsin_lip t u)).2
            rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
        _ = (v - u) ^ 2 / 2 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
              (f := fun t ↦ (t - u) ^ 2 / 2) (f' := fun t ↦ t - u)
              (fun t _ ↦ (((hasDerivAt_id t).sub (hasDerivAt_const t u)).pow 2 |>.div_const
                2).congr_deriv (by simp))
              ((continuous_id.sub continuous_const).intervalIntegrable u v)]
            ring
        _ = (1 : ℝ) / 2 * (v - u) ^ 2 := by ring
    · have hswap : ∫ t in u..v, (Real.sin t - Real.sin u) =
          ∫ t in v..u, -(Real.sin t - Real.sin u) := by
        rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      rw [hswap]
      calc ∫ t in v..u, -(Real.sin t - Real.sin u)
          ≤ ∫ t in v..u, (u - t) := by
            refine intervalIntegral.integral_mono_on hvu
              ((Real.continuous_sin.sub continuous_const).neg.intervalIntegrable v u)
              ((continuous_const.sub continuous_id).intervalIntegrable v u) fun t ht ↦ ?_
            have h1 := (abs_le.mp (hsin_lip t u)).1
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at h1
            linarith
        _ = (v - u) ^ 2 / 2 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := v) (b := u)
              (f := fun t ↦ -(u - t) ^ 2 / 2) (f' := fun t ↦ u - t)
              (fun t _ ↦ ((((hasDerivAt_const t u).sub (hasDerivAt_id t)).pow
                2).neg.div_const 2).congr_deriv (by simp))
              ((continuous_const.sub continuous_id).intervalIntegrable v u)]
            ring
        _ = (1 : ℝ) / 2 * (v - u) ^ 2 := by ring
  have hlin : ∫ t in u..v, (Real.sin t - Real.sin u) =
      (1 - Real.cos v) - (1 - Real.cos u) - Real.sin u * (v - u) := by
    rw [intervalIntegral.integral_sub (Real.continuous_sin.intervalIntegrable u v)
      (continuous_const.intervalIntegrable u v), hint_eq, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (v - u)]
  linarith

end Helpers

/-! ## `8.03` Markovian Stochastic Approximation -/

theorem test_markovian_sa_const_step :
    let K : Kernel Bool Bool := Kernel.const Bool coinMeasure
    let b : ℝ → Bool → ℝ := fun _ s ↦ if s then 1 else -1
    let g : ℝ → Bool → ℝ := fun v s ↦ v + b v s
    let ν := markovTrajectoryMeasure K coinMeasure
    let x := markovianSA g (fun _ ↦ (1 / 8 : ℝ)) (2 : ℝ)
    ∫ ω, ‖x 4 ω - 0‖ ^ 2 ∂ν ≤
      2 * (7 / 8 : ℝ) ^ 4 * (4 + 2 * (1 / 8) * 2 * 1) +
        4 * (1 / 8) * (1 + 1 * 1) / 1 +
      2 * (1 / 8) ^ 2 * (16 * 1 * 1 + 1 * 1 * 1 + 8 * (0 + 1 * 1) / 1) / 1 +
      4 * (1 / 8) ^ 2 * 1 := by
  let K : Kernel Bool Bool := Kernel.const Bool coinMeasure
  let b : ℝ → Bool → ℝ := fun _ s ↦ if s then 1 else -1
  let g : ℝ → Bool → ℝ := fun v s ↦ v + b v s
  have hmean : ∀ v : ℝ, ∫ y, b v y ∂coinMeasure = 0 := fun v ↦ by
    rw [coin_integral_eq]
    norm_num [b]
  have h := markovian_sa_poisson_const_step_mean_square_le
    K coinMeasure (g := g) (F := id) (b := b) (xStar := 0)
    (κ := 1) (L_g := 1) (σ_g := 1) (M_b := 1) (L_b := 0) (η₀ := 1 / 8)
    zero_lt_one zero_le_one zero_le_one zero_le_one le_rfl (by norm_num)
    (measurable_fst.add ((measurable_of_finite fun s : Bool ↦ if s then (1 : ℝ) else -1).comp
      measurable_snd))
    ((measurable_of_finite fun s : Bool ↦ if s then (1 : ℝ) else -1).comp measurable_snd)
    (fun v ↦ by simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq, one_mul]; exact le_rfl)
    (fun v s ↦ by
      have hb : ‖b v s‖ ≤ 1 := by cases s <;> norm_num [b]
      have h1 := norm_add_le v (b v s)
      rw [sub_zero, one_mul]
      linarith [h1, hb])
    (fun v s ↦ by
      dsimp only [K, g]
      rw [Kernel.const_apply, hmean v, sub_zero]
      simp [id_eq])
    (fun v s ↦ by cases s <;> norm_num [b])
    (fun u v s ↦ by simp [b])
    (by norm_num) (by norm_num) (by norm_num) (2 : ℝ) 4
  dsimp only at h ⊢
  refine h.trans_eq ?_
  norm_num

/-! ## `8.04` Asynchronous Stochastic Approximation -/

theorem test_async_sgd_delayed :
    let τ : ℕ → ℕ := fun n ↦ if n = 0 then 0 else n - 1
    let x := delayedSGD id (1 / 2 : ℝ) τ coinNoise (2 : ℝ)
    (∑ n ∈ range 4, ∫ b, ‖id (x n b)‖ ^ 2 ∂coinMeasure) / 4 ≤
      2 * (quadObj 2 - 0) / ((1 / 2 : ℝ) * 4) +
        (1 * (1 / 2) + 1 ^ 2 * 1 ^ 2 * (1 / 2) ^ 2) * 1 ^ 2 := by
  have h := async_sgd_delayed_smooth_nonconvex_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (F := id) (L := 1)
    quadObj_fderiv quadObj_lipschitz (fmin := 0) (fun x ↦ by unfold quadObj; positivity)
    (η₀ := 1 / 2) (σ := 1) (by norm_num) zero_le_one (D := 1)
    (fun n ↦ if n = 0 then 0 else n - 1)
    (fun n ↦ by split_ifs <;> omega)
    (fun n ↦ by split_ifs <;> omega)
    coinNoise coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (fun n ↦ coinNoise_condVar n) (by norm_num) (2 : ℝ) (T := 4) (by norm_num)
  dsimp only at h ⊢
  simpa using h

/-! ## `8.05` Two-Timescale Stochastic Approximation -/

theorem test_two_timescale_const_step :
    let F₁ : ℝ → ℝ → ℝ := fun _ v ↦ v
    let F₂ : ℝ → ℝ → ℝ := fun u v ↦ v - u
    let xy := twoTimescaleSA F₁ F₂ (fun _ ↦ (1 / 100 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      coinNoise coinNoise 2 2
    let γ := 4 * (2 * 1 ^ 2 / 1 + 2 * (1 / 100) * 1 ^ 2) * (1 / 100 : ℝ) / (1 / 2 * 1)
    let r := min (1 * (1 / 100 : ℝ) / 4) (1 / 2 * 1 / 8)
    ∫ b, ‖(xy 3 b).1 - 0‖ ^ 2 ∂coinMeasure +
        γ * ∫ b, ‖(xy 3 b).2 - (xy 3 b).1‖ ^ 2 ∂coinMeasure ≤
      (1 - r) ^ 3 * (‖(2 : ℝ) - 0‖ ^ 2 + γ * ‖(2 : ℝ) - 2‖ ^ 2) +
        (((1 / 100 : ℝ) ^ 2 + 12 * (2 * 1 ^ 2 / 1 + 2 * (1 / 100) * 1 ^ 2) * 1 ^ 2 *
            (1 / 100) ^ 3 / ((1 / 2) ^ 2 * 1 ^ 2)) * 1 ^ 2 +
          8 * (2 * 1 ^ 2 / 1 + 2 * (1 / 100) * 1 ^ 2) * (1 / 100) * (1 / 2) / 1 * 1 ^ 2) / r := by
  have h := two_timescale_const_step_mean_square_le
    (μ := coinMeasure) (ℱ := coinFiltration)
    (F₁ := fun _ v : ℝ ↦ v) (F₂ := fun u v : ℝ ↦ v - u)
    (xStar := 0) (yStar := id) (L₁ := 1) (L₁₂ := 1) (L₂ := 1) (L_y := 1)
    (κ₁ := 1) (κ₂ := 1) (σ₁ := 1) (σ₂ := 1)
    zero_le_one zero_le_one zero_le_one zero_le_one zero_lt_one zero_lt_one
    continuous_snd (continuous_snd.sub continuous_fst)
    (fun u v ↦ by simp only [id_eq, one_mul]; exact le_rfl)
    (fun u ↦ by simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq, one_mul]; exact le_rfl)
    (fun u ↦ by simp only [id_eq, sub_zero, one_mul]; exact le_rfl)
    (fun u v ↦ by simp only [id_eq, one_mul]; exact le_rfl)
    (fun u v ↦ by simp only [id_eq, real_inner_self_eq_norm_sq, one_mul]; exact le_rfl)
    (fun u v ↦ by simp only [id_eq, one_mul]; exact le_rfl)
    (α₀ := 1 / 100) (β₀ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    coinNoise coinNoise 2 2
    coinNoise_measurable coinNoise_measurable coinNoise_memLp coinNoise_memLp
    coinNoise_condMean coinNoise_condMean
    (fun n ↦ coinNoise_condVar n) (fun n ↦ coinNoise_condVar n) 3
  dsimp only at h ⊢
  simpa using h

/-! ## `8.08` Asymptotic Normality -/

theorem test_robbins_monro_asymptotic_normality :
    let η : ℕ → ℝ := fun k ↦ ((k : ℝ) + 4)⁻¹
    let x := robbinsMonro (id : ℝ → ℝ) η coinNoise (fun _ ↦ (1 : ℝ))
    TendstoInDistribution (fun (n : ℕ) b ↦ √(n : ℝ) * (x n b - 0)) atTop id
      (fun _ ↦ coinMeasure) (gaussianReal 0 (((1 : ℝ≥0)) ^ 2 * 0)) := by
  have hpv : TendstoInMeasure coinMeasure
      (fun (n : ℕ) b ↦ predictableVariance coinMeasure coinFiltration coinNoise n b / (n : ℝ))
      atTop (fun _ ↦ ((0 : ℝ≥0) : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((stronglyMeasurable_predictableVariance coinMeasure coinFiltration
        coinNoise n).mono (coinFiltration.le n)).div stronglyMeasurable_const).aestronglyMeasurable)
      ?_
    have hae : ∀ᵐ b ∂coinMeasure, ∀ n : ℕ,
        0 ≤ predictableVariance coinMeasure coinFiltration coinNoise n b ∧
          predictableVariance coinMeasure coinFiltration coinNoise n b ≤ 1 := by
      have hnonneg : ∀ᵐ b ∂coinMeasure, ∀ n,
          0 ≤ predictableVariance coinMeasure coinFiltration coinNoise n b :=
        ae_all_iff.mpr fun n ↦ predictableVariance_nonneg coinMeasure coinFiltration coinNoise n
      have hvar0 : coinMeasure[fun b ↦ (coinNoise 0 b) ^ 2 | coinFiltration 0] ≤ᵐ[coinMeasure]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [coinNoise_condVar 0] with b hb; simpa using hb
      have hvark : ∀ k : ℕ, coinMeasure[fun b ↦ (coinNoise (k + 1) b) ^ 2 |
          coinFiltration (k + 1)] =ᵐ[coinMeasure] 0 := fun k ↦ by
        have hzero : (fun b ↦ (coinNoise (k + 1) b) ^ 2) = 0 := by
          funext b; simp [coinNoise]
        rw [hzero]
        exact Filter.EventuallyEq.of_eq condExp_zero
      have hvk_all : ∀ᵐ b ∂coinMeasure, ∀ k : ℕ,
          coinMeasure[fun b ↦ (coinNoise (k + 1) b) ^ 2 | coinFiltration (k + 1)] b = 0 :=
        ae_all_iff.mpr fun k ↦ hvark k
      filter_upwards [hnonneg, hvar0, hvk_all] with b hnn h0 hk n
      refine ⟨hnn n, ?_⟩
      induction n with
      | zero => simp [predictableVariance]
      | succ k ih =>
        cases k with
        | zero => simpa [predictableVariance] using h0
        | succ m =>
          rw [predictableVariance_succ, hk m, add_zero]
          exact ih
    filter_upwards [hae] with b hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
    · filter_upwards with n
      exact div_nonneg (hb n).1 (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_div_of_nonneg_right (hb n).2 (Nat.cast_nonneg n)
  have h := robbins_monro_asymptotic_normality (μ := coinMeasure) (ℱ := coinFiltration)
    (f := id) (xStar := 0) (a := 1) (μ_f := 1) (L := 1) (M := 0) (γ := 4)
    (1 : ℝ≥0) (0 : ℝ≥0) continuous_id zero_lt_one zero_lt_one zero_le_one le_rfl le_rfl
    (by norm_num) (fun x ↦ by simp only [id_eq, sub_zero, one_mul, sq]; exact le_rfl)
    (fun x ↦ by simp only [id_eq, sub_zero, one_mul]; exact le_rfl)
    (fun x ↦ by simp only [id_eq, sub_zero, one_mul, sub_self, abs_zero, zero_mul]; exact le_rfl)
    coinNoise_measurable coinNoise_condMean
    (fun k ↦ ae_of_all _ fun b ↦ by cases k <;> cases b <;> norm_num [coinNoise])
    hpv (1 : ℝ)
  simpa using h

/-! ## `8.13` & `8.14` AdaGrad and RMSProp -/

theorem test_adagrad_diagonal_regret :
    let g : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let f : ℕ → (Fin 1 → ℝ) → ℝ := fun _ x ↦ x 0
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ 0
    ∑ t ∈ range 3, (f t (adagradDiagonalIter 1 1 1 g x₀ t).1 - f t u) ≤
      (2 * 1 ^ 2 / 1 + 1) * ∑ i : Fin 1, √(1 + ∑ t ∈ range 3, g t i ^ 2) := by
  have h := adagrad_diagonal_online_regret_le (d := 1) (D := 1) (η := 1) (δ := 1)
    zero_le_one zero_lt_one zero_lt_one
    (fun _ x ↦ x 0) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ by norm_num)
    (fun t u ↦ by simp only [Fin.sum_univ_one, one_mul]; exact le_rfl)
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ by norm_num) 3
  simpa using h

theorem test_adagrad_norm_nonconvex :
    let f : ℝ → ℝ := fun x ↦ 1 - Real.cos x
    let G : ℕ → ℝ → Bool → ℝ := fun k z b ↦ Real.sin z + coinNoise k b
    let x := fun t b ↦ (adagradNormIter (1 : ℝ) 1 G 1 t b).1
    (3 : ℝ)⁻¹ * ∑ t ∈ range 3, ∫ b, ‖Real.sin (x t b)‖ ^ 2 ∂coinMeasure ≤
      2 * √(1 ^ 2 + 3 * 2 ^ 2) / (1 * 3) *
        (f 1 - 0 + (1 * 1 ^ 2 / 2 + 1 * 2 ^ 2 / (2 * 1)) *
          Real.log (1 + 3 * 2 ^ 2 / 1 ^ 2)) := by
  have h := adagrad_norm_smooth_nonconvex_expected_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := fun x : ℝ ↦ 1 - Real.cos x)
    (grad := Real.sin) (L := 1) (fInf := 0) (η := 1) (b₀ := 1) (G_max := 2)
    zero_le_one zero_lt_one zero_lt_one (by norm_num)
    (continuous_const.sub Real.continuous_cos)
    (fun u v ↦ by
      simpa only [Real.norm_eq_abs, one_mul, NNReal.coe_one, Real.dist_eq] using
        Real.lipschitzWith_sin.dist_le_mul u v)
    (fun u v ↦ by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm (v - u), Real.norm_eq_abs,
        sq_abs] using cosObj_smooth u v)
    (fun u ↦ sub_nonneg.mpr (Real.cos_le_one u))
    coinNoise_measurable coinNoise_condMean (1 : ℝ)
    (fun t ↦ ae_of_all _ fun b ↦ by
      let z := (adagradNormIter (1 : ℝ) 1 (fun k z ω' ↦ Real.sin z + coinNoise k ω') 1 t b).1
      have h1 : |Real.sin z| ≤ 1 := Real.abs_sin_le_one z
      have h2 : |coinNoise t b| ≤ 1 := by cases t <;> cases b <;> norm_num [coinNoise]
      calc ‖Real.sin z + coinNoise t b‖ ≤ ‖Real.sin z‖ + ‖coinNoise t b‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num)
    3 (by norm_num)
  dsimp only at h ⊢
  simpa using h

theorem test_rmsprop_nonconvex :
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let grad : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ Real.sin (x 0)
    let ξ : ℕ → Bool → Fin 1 → ℝ := fun k b _ ↦ coinNoise k b
    let G : ℕ → (Fin 1 → ℝ) → Bool → Fin 1 → ℝ := fun k z b ↦ grad z + ξ k b
    let x := fun t b ↦ (rmspropIter (1 : ℝ) (1 / 2) 1 1 G (fun _ ↦ 1) t b).1
    let V_max := max (1 : ℝ) (2 ^ 2)
    (3 : ℝ)⁻¹ * ∑ t ∈ range 3, ∫ b, ∑ i : Fin 1, grad (x t b) i ^ 2 ∂coinMeasure ≤
      2 * √(V_max + 1) *
        ((f (fun _ ↦ 1) - 0) / (1 * 3) +
          1 * (1 * 1 * 2 ^ 2 / (2 * 1) + (1 - 1 / 2) ^ 2 * 2 ^ 6 / (2 * 1 ^ 2 * √1))) := by
  have h := rmsprop_smooth_nonconvex_stationarity_le
    (d := 1) (μ := coinMeasure) (ℱ := coinFiltration)
    (f := fun x : Fin 1 → ℝ ↦ 1 - Real.cos (x 0))
    (grad := fun x _ ↦ Real.sin (x 0))
    (L := 1) (fInf := 0) (η := 1) (β₂ := 1 / 2) (ε := 1) (v₀ := 1) (G_max := 2)
    zero_le_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (continuous_const.sub (Real.continuous_cos.comp (continuous_apply 0)))
    (fun u v ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      have h1 : |Real.sin (u 0) - Real.sin (v 0)| ≤ |u 0 - v 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (u 0) (v 0)
      exact h1.trans (norm_le_pi_norm (u - v) 0))
    (fun u v ↦ by
      simp only [Fin.sum_univ_one]
      exact cosObj_smooth (u 0) (v 0))
    (fun u ↦ sub_nonneg.mpr (Real.cos_le_one (u 0)))
    (ξ := fun k b _ ↦ coinNoise k b)
    (fun t ↦ ((measurable_pi_iff).mpr fun _ ↦
      (coinNoise_measurable t).measurable).stronglyMeasurable)
    (fun t _ ↦ coinNoise_condMean t)
    (fun _ ↦ 1)
    (fun t ↦ ae_of_all _ fun b _ ↦ by
      let z : Fin 1 → ℝ := (rmspropIter (1 : ℝ) (1 / 2) 1 1
        (fun k z ω' ↦ (fun _ ↦ Real.sin (z 0)) + fun _ ↦ coinNoise k ω') (fun _ ↦ 1) t b).1
      have h1 : |Real.sin (z 0)| ≤ 1 := Real.abs_sin_le_one (z 0)
      have h2 : |coinNoise t b| ≤ 1 := by cases t <;> cases b <;> norm_num [coinNoise]
      calc |Real.sin (z 0) + coinNoise t b| ≤ |Real.sin (z 0)| + |coinNoise t b| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num)
    3 (by norm_num)
  dsimp only at h ⊢
  simpa using h

theorem test_rmsprop_counterexample :
    ∃ (K : ℕ), ∃ C_grad α g, 3 ≤ K ∧ (K : ℝ) < C_grad ∧ 0 < α ∧
      let η : ℕ → ℝ := fun t ↦ α / √((t : ℝ) + 1)
      let x := fun t ↦ (rmsprop1DProjIter (1 / 2) (1 / 4) 1 η g 1 t).1
      (∀ t : ℕ, 1 / 2 ≤ x t) ∧
        (∀ m : ℕ, ∑ t ∈ range (m * K), (g t * x t - g t * (-1)) ≥ (m : ℝ) * (3 / 2)) :=
  rmsprop_fixed_beta_nonconvergence_counterexample (β₂ := 1 / 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## `8.15` Adam and AMSGrad -/

theorem test_adam_stochastic_counterexample :
    ∃ m k₀ C_grad c₀,
      let M : ℕ := m + 2
      (M : ℝ) - 1 < C_grad ∧ 0 < c₀ ∧
      ∀ T : ℕ, k₀ < T →
        let Ω := Fin T → Fin M
        let μ : Measure Ω := (PMF.uniformOfFintype Ω).toMeasure
        let g : ℕ → Ω → ℝ :=
          fun t ω ↦ if h : t < T then (if ω ⟨t, h⟩ = 0 then C_grad else -1) else -1
        (∀ t < T, 0 < ∫ ω, g t ω ∂μ) ∧
        ∀ η > 0,
          let x := fun t ω ↦ (adam1DUnprojIter (1 / 2) (3 / 4) (1 / 4) 0 1 η (fun k ↦ g k ω) 0 t).1
          let m_it := fun t ω ↦
            (adam1DUnprojIter (1 / 2) (3 / 4) (1 / 4) 0 1 η (fun k ↦ g k ω) 0 t).2.1
          let v := fun t ω ↦
            (adam1DUnprojIter (1 / 2) (3 / 4) (1 / 4) 0 1 η (fun k ↦ g k ω) 0 t).2.2
          (∀ t, k₀ ≤ t → t < T → c₀ ≤ ∫ ω, (-m_it (t + 1) ω) / √(v (t + 1) ω + 1 / 4) ∂μ) ∧
          ((T - k₀ : ℕ) : ℝ) * (η * c₀) ≤ (∫ ω, x T ω ∂μ) - (∫ ω, x k₀ ω ∂μ) :=
  adam_stochastic_nonconvergence_counterexample (β₁ := 1 / 2) (β₂ := 3 / 4) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem test_amsgrad_convex_regret :
    let g : ℕ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let f : ℕ → (Fin 1 → ℝ) → ℝ := fun _ x ↦ x 0
    let η : ℕ → ℝ := fun t ↦ 1 / √((t : ℝ) + 1)
    let state := amsgradBoxIter (1 / 2) (1 / 2) (3 / 4) 1 1 η g (fun _ ↦ 1)
    ∑ t ∈ range 4, (f t (state t).1 - f t (fun _ ↦ 0)) ≤
      2 * 1 ^ 2 * √(4 : ℝ) / (1 * (1 - 1 / 2)) * ∑ i : Fin 1, √((state 4).2.2.2 i + 1) +
      (1 : ℝ) * (1 * 1 * √(4 : ℝ) / ((1 - 1 / 2) ^ 2 * √(1 - 3 / 4) * (1 - (1 / 2) / √(3 / 4))) +
        2 * 1 * 1 * (1 / 2) / ((1 - 1 / 2) * (1 - 1 / 2))) := by
  have h := amsgrad_convex_regret_le (d := 1) (f := fun _ x ↦ x 0) (g := fun _ _ _ ↦ 1)
    (β₁ := 1 / 2) (lam := 1 / 2) (β₂ := 3 / 4) (ε := 1) (D := 1) (G_max := 1) (η₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) zero_lt_one zero_le_one zero_le_one zero_lt_one
    (fun _ x y _ _ ↦ by
      simp only [Fin.sum_univ_one, one_mul]
      linarith)
    (fun _ _ _ _ ↦ by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 4 (by norm_num)
  dsimp only at h ⊢
  simpa using h

theorem test_adam_nonconvex :
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let grad : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ Real.sin (x 0)
    let ξ : ℕ → Bool → Fin 1 → ℝ := fun k b _ ↦ coinNoise k b
    let G : ℕ → (Fin 1 → ℝ) → Bool → Fin 1 → ℝ := fun k z b ↦ grad z + ξ k b
    let x := fun t b ↦ (adamIter (1 / 4) (1 / 2) (3 / 4) 1 1 G (fun _ ↦ 1) t b).1
    let V_max := max (1 : ℝ) (2 ^ 2)
    let C_var :=
      1 * (1 / 4) * 2 ^ 2 / 1 +
      1 * (1 / 4) * (1 / 2 / (1 - 1 / 2)) ^ 2 * 2 ^ 2 * (1 - 3 / 4) ^ 2 * V_max ^ 2 / (4 * 1 ^ 3) +
      (1 * (1 / 4) * (1 / 2) * 2 / ((1 - 1 / 2) * √1)) *
        (2 / √1 + (1 / 2 / (1 - 1 / 2)) * 2 * (1 - 3 / 4) * V_max / (2 * 1 * √1))
    let C_ema :=
      (1 - 3 / 4) ^ 2 * 2 ^ 6 / (1 ^ 2 * √1) +
      (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 - 3 / 4) ^ 2 * 2 ^ 2 * V_max ^ 2 / (4 * 1 ^ 2 * √1)
    (4 : ℝ)⁻¹ * ∑ t ∈ range 4, ∫ b, ∑ i : Fin 1, grad (x t b) i ^ 2 ∂coinMeasure ≤
      2 * √(V_max + 1) * ((f (fun _ ↦ 1) - 0) / (1 / 4 * 4) + 1 * (C_var + C_ema)) := by
  have h := adam_smooth_nonconvex_stationarity_le
    (d := 1) (μ := coinMeasure) (ℱ := coinFiltration)
    (f := fun x : Fin 1 → ℝ ↦ 1 - Real.cos (x 0))
    (grad := fun x _ ↦ Real.sin (x 0))
    (L := 1) (fInf := 0) (η := 1 / 4) (β₁ := 1 / 2) (β₂ := 3 / 4)
    (ε := 1) (v₀ := 1) (G_max := 2)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one zero_lt_one (by norm_num)
    (continuous_const.sub (Real.continuous_cos.comp (continuous_apply 0)))
    (fun u v ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      have h1 : |Real.sin (u 0) - Real.sin (v 0)| ≤ |u 0 - v 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (u 0) (v 0)
      exact h1.trans (norm_le_pi_norm (u - v) 0))
    (fun u v ↦ by
      simp only [Fin.sum_univ_one]
      exact cosObj_smooth (u 0) (v 0))
    (fun u ↦ sub_nonneg.mpr (Real.cos_le_one (u 0)))
    (ξ := fun k b _ ↦ coinNoise k b)
    (fun t ↦ ((measurable_pi_iff).mpr fun _ ↦
      (coinNoise_measurable t).measurable).stronglyMeasurable)
    (fun t _ ↦ coinNoise_condMean t)
    (fun _ ↦ 1)
    (fun t ↦ ae_of_all _ fun b _ ↦ by
      let z : Fin 1 → ℝ := (adamIter (1 / 4) (1 / 2) (3 / 4) 1 1
        (fun k z ω' ↦ (fun _ ↦ Real.sin (z 0)) + fun _ ↦ coinNoise k ω') (fun _ ↦ 1) t b).1
      have h1 : |Real.sin (z 0)| ≤ 1 := Real.abs_sin_le_one (z 0)
      have h2 : |coinNoise t b| ≤ 1 := by cases t <;> cases b <;> norm_num [coinNoise]
      calc |Real.sin (z 0) + coinNoise t b| ≤ |Real.sin (z 0)| + |coinNoise t b| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num)
    4 (by norm_num)
  dsimp only at h ⊢
  simpa using h

/-! ## `8.16` Stochastic Momentum and Acceleration -/

theorem test_shb_nonconvex :
    let G : ℕ → ℝ → Bool → ℝ := fun k z b ↦ id z + coinNoise k b
    let x := fun t b ↦ (stochasticHeavyBallIter (1 / 8 : ℝ) (1 / 2) G 2 t b).1
    (4 : ℝ)⁻¹ * ∑ t ∈ range 4, ∫ b, ‖id (x t b)‖ ^ 2 ∂coinMeasure ≤
      2 * (1 - 1 / 2) * (quadObj 2 - 0) / (1 / 8 * 4) +
        (1 * (1 / 8) / (1 - 1 / 2) + 2 * 1 ^ 2 * (1 / 8) ^ 2 * (1 / 2) ^ 2 / (1 - 1 / 2) ^ 3) *
          1 ^ 2 := by
  have h := stochastic_heavy_ball_nonconvex_expected_gradient_sq_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (grad := id)
    (L := 1) (fInf := 0) (η := 1 / 8) (β := 1 / 2) (σ := 1)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)
    quadObj_continuous (fun u v ↦ by simp only [one_mul, id_eq, le_refl])
    quadObj_smooth (fun u ↦ by unfold quadObj; positivity)
    coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (fun t ↦ coinNoise_condVar t) (2 : ℝ) 4 (by norm_num)
  dsimp only at h ⊢
  simpa using h

theorem test_shb_convex_ergodic :
    let G : ℕ → ℝ → Bool → ℝ := fun k z b ↦ id z + coinNoise k b
    let x := fun t b ↦ (stochasticHeavyBallIter (1 / 4 : ℝ) (1 / 2) G 2 t b).1
    (4 : ℝ)⁻¹ * ∑ t ∈ range 4, (∫ b, quadObj (x t b) ∂coinMeasure - quadObj 0) ≤
      (1 - 1 / 2) * ‖(2 : ℝ) - 0‖ ^ 2 / (1 / 4 * 4) +
        2 * (1 / 2) * (quadObj 2 - quadObj 0) / ((1 - 1 / 2) * 4) +
        (1 / 4) * 1 ^ 2 / (1 - 1 / 2) := by
  have h := stochastic_heavy_ball_convex_ergodic_expected_objective_gap_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (grad := id)
    (L := 1) (η := 1 / 4) (β := 1 / 2) (σ := 1)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)
    quadObj_continuous (fun u v ↦ by simp only [one_mul, id_eq, le_refl])
    quadObj_convex quadObj_smooth (xStar := 0)
    (fun u ↦ by simp only [quadObj]; nlinarith [sq_nonneg u])
    coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (fun t ↦ coinNoise_condVar t) (2 : ℝ) 4 (by norm_num)
  dsimp only at h ⊢
  simpa using h

theorem test_shb_strongly_convex :
    let G : ℕ → ℝ → Bool → ℝ := fun k z b ↦ id z + coinNoise k b
    let x := fun t b ↦ (stochasticHeavyBallIter (1 / 32 : ℝ) (1 / 2) G 2 t b).1
    let ρ : ℝ := (1 / 32 / (1 - 1 / 2)) * 1 / 4
    ∫ b, ‖x 4 b - 0‖ ^ 2 ∂coinMeasure ≤
      2 * (1 - ρ) ^ 4 * ‖(2 : ℝ) - 0‖ ^ 2 +
        2 * (4 * (1 / 32) / ((1 - 1 / 2) * 1) + (1 - 1 / 2) / 1 ^ 2) * 1 ^ 2 := by
  have h := stochastic_heavy_ball_strongly_convex_const_step_mean_square_le
    (μ := coinMeasure) (ℱ := coinFiltration) (grad := id)
    (L := 1) (μ_s := 1) (η := 1 / 32) (β := 1 / 2) (σ := 1)
    zero_lt_one zero_lt_one le_rfl (by norm_num) (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (fun u v ↦ by simp only [one_mul, id_eq, le_refl])
    (xStar := 0) rfl
    (fun u ↦ by simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq, one_mul]; exact le_rfl)
    coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (fun t ↦ coinNoise_condVar t) (2 : ℝ) 4
  dsimp only at h ⊢
  simpa using h

theorem test_snag_convex :
    let G : ℕ → ℝ → Bool → ℝ := fun k z b ↦ id z + coinNoise k b
    let x := fun t b ↦ (stochasticNesterovIter (1 / 2 : ℝ) G 2 t b).1
    ∫ b, quadObj (x 4 b) ∂coinMeasure - quadObj 0 ≤
      ‖(2 : ℝ) - 0‖ ^ 2 / ((1 / 2) * 4 * (4 + 1)) + ((2 * 4 + 1) / 3) * (1 / 2) * 1 ^ 2 := by
  have h := stochastic_nesterov_convex_expected_objective_gap_le
    (μ := coinMeasure) (ℱ := coinFiltration) (f := quadObj) (grad := id)
    (L := 1) (η := 1 / 2) (σ := 1)
    zero_le_one (by norm_num) zero_le_one (by norm_num)
    quadObj_continuous (fun u v ↦ by simp only [one_mul, id_eq, le_refl])
    quadObj_convex quadObj_smooth (xStar := 0)
    (fun u ↦ by simp only [quadObj]; nlinarith [sq_nonneg u])
    coinNoise_measurable coinNoise_memLp coinNoise_condMean
    (fun t ↦ coinNoise_condVar t) (2 : ℝ) 4 (by norm_num)
  dsimp only at h ⊢
  simpa using h

end OptimizationDynamicsTest.StochasticOptimizationAdv
