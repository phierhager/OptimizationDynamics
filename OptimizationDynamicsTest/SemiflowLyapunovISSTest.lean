/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.Lyapunov.InputToStateStability
import OptimizationDynamics.Dynamics.Lyapunov.SemiflowLaSalle
import OptimizationDynamics.Dynamics.Lyapunov.StabilityHierarchy

/-!
# Semiflow LaSalle, stability hierarchy, converse Lyapunov, and ISS tests (`3.12`–`3.14`)

Exercises:
1. Semiflow LaSalle invariance principle on `[-1, 1]` for the dissipative flow `f x = -2 * x`,
   verifying `semiflow_omegaLimit_subset_largestInvariant` and `semiflow_infDist_tendsto_zero`.
2. Direct Lyapunov exponential stability and Banach converse Lyapunov functional for `f x = -2 * x`.
3. Nonlinear nonadditive ISS via `iss_of_lyapunov_dini` and `caratheodory_nonadditive_iss` on the
   globally Lipschitz nonlinear system `y' = -y + (1 / 2) * sin y + u(t)` with discontinuous
   switching input `u(t) = if t < 1 then 1 else -1`.
4. `#print axioms` checks for all `3.12`–`3.14` `@[main_result]` declarations.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace OptimizationDynamicsTest.SemiflowLyapunovISS

private lemma sq_classKInf : OptimizationDynamics.ClassKInf (fun r : ℝ ↦ r ^ 2) where
  continuousOn := (continuous_pow 2).continuousOn
  zero := by norm_num
  strictMonoOn x hx y _ hxy := by
    have h0 : 0 ≤ x := hx
    nlinarith
  tendsto_atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max M 1, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right M 1).trans hr
    have hM : M ≤ r := (le_max_left M 1).trans hr
    nlinarith

private lemma half_sq_classK : OptimizationDynamics.ClassK (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) where
  continuousOn := (continuous_const.mul (continuous_pow 2)).continuousOn
  zero := by norm_num
  strictMonoOn x hx y _ hxy := by
    have h0 : 0 ≤ x := hx
    nlinarith

private lemma lin_classK {c : ℝ} (hc : 0 < c) :
    OptimizationDynamics.ClassK (fun r : ℝ ↦ c * r) where
  continuousOn := (continuous_const.mul continuous_id).continuousOn
  zero := by ring
  strictMonoOn _ _ _ _ hxy := mul_lt_mul_of_pos_left hxy hc

/-! ## Semiflow LaSalle and exponential Lyapunov (`3.12`–`3.13`) -/

private lemma lip_neg_two : LipschitzWith (2 : NNReal) (fun x : ℝ ↦ -2 * x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
  calc |(-2 * x) - (-2 * y)| = 2 * |x - y| := by
        rw [show (-2 * x) - (-2 * y) = -2 * (x - y) by ring, abs_mul]; norm_num
    _ ≤ 2 * |x - y| := le_rfl

private lemma diss_neg_two :
    OptimizationDynamics.DiniOrbitalDissipation (ODE.globalLipschitzSemiflow lip_neg_two)
      (fun y : ℝ ↦ y ^ 2) (fun y : ℝ ↦ 4 * y ^ 2) univ := by
  refine OptimizationDynamics.diniOrbitalDissipation_of_hasFDerivAt lip_neg_two
    (V' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · simpa [show (2 : ℕ) - 1 = 1 by rfl, pow_one, mul_comm] using
      (hasDerivAt_pow 2 x).hasFDerivAt
  · simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring_nf
    exact le_rfl

example : ∃ C > 0, ∃ α > 0,
    let T : ℝ := Real.log (2 * (C ^ 2 + 1)) / (2 * α)
    let V : ℝ → ℝ := fun x ↦
      ∫ t in (0 : ℝ)..T, ‖ODE.globalLipschitzFlow lip_neg_two t x - 0‖ ^ 2
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ K_lip : ℝ≥0,
      (∀ x ∈ ball (0 : ℝ) 1, c₁ * ‖x - 0‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x - 0‖ ^ 2) ∧
      LipschitzOnWith K_lip V (ball (0 : ℝ) 1) ∧
      (∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ V (ODE.globalLipschitzFlow lip_neg_two s x))
        (‖ODE.globalLipschitzFlow lip_neg_two T x - 0‖ ^ 2 - ‖x - 0‖ ^ 2) 0) ∧
      OptimizationDynamics.DiniOrbitalDissipation (ODE.globalLipschitzSemiflow lip_neg_two) V
        (fun y ↦ (1 / (2 * c₂)) * V y) (ball (0 : ℝ) 1) := by
  let ϕ := ODE.globalLipschitzSemiflow lip_neg_two
  let V : ℝ → ℝ := fun y ↦ y ^ 2
  have hVc : Continuous V := continuous_pow 2
  have hVbd : ∀ y : ℝ, 1 * dist y 0 ^ (2 : ℝ) ≤ V y ∧ V y ≤ 1 * dist y 0 ^ (2 : ℝ) := fun y ↦ by
    simp [V, sq_abs]
  have hdiss : OptimizationDynamics.DiniOrbitalDissipation ϕ V
      (fun y ↦ 4 * dist y 0 ^ (2 : ℝ)) univ := by
    intro y hy ε hε δ hδ
    obtain ⟨h, hh, hstep⟩ := diss_neg_two y hy ε hε δ hδ
    refine ⟨h, hh, ?_⟩
    simpa [ϕ, V, Real.rpow_two, Real.dist_eq, sq_abs] using hstep
  obtain ⟨C, hC, α, hα, hexp⟩ := (OptimizationDynamics.lyapunov_direct_stability ϕ V 0).2.2.2
    (c₁ := 1) (c₂ := 1) (c₃ := 4) (p := 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    hVc hVbd hdiss
  exact ⟨C, hC, α, hα, OptimizationDynamics.converse_lyapunov_exponential lip_neg_two (by norm_num)
    zero_lt_one hC hα (fun x _ t ↦ hexp x (mem_univ _) t)⟩

example (x : ℝ) (hx : x ∈ closedBall (0 : ℝ) 1) :
    Tendsto (fun t : NNReal ↦ Metric.infDist (ODE.globalLipschitzSemiflow lip_neg_two t x)
      (OptimizationDynamics.largestSemiflowInvariant (ODE.globalLipschitzSemiflow lip_neg_two)
        {y ∈ closedBall (0 : ℝ) 1 | 4 * y ^ 2 = 0})) atTop (𝓝 0) := by
  have hmap : ∀ t : NNReal, MapsTo (ODE.globalLipschitzSemiflow lip_neg_two t)
      (closedBall (0 : ℝ) 1) (closedBall (0 : ℝ) 1) := fun t y hy ↦ by
    have hdec := OptimizationDynamics.diniOrbital_antitone (K := univ)
      (continuous_pow 2).continuousOn (fun _ _ ↦ by positivity) diss_neg_two
      (fun _ ↦ mem_univ _) (x := y) (a := 0) (b := t) (OrderBot.bot_le _)
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hy ⊢
    have hsq : (ODE.globalLipschitzSemiflow lip_neg_two t y) ^ 2 ≤ 1 := by
      have : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
      exact hdec.trans (by
        simpa [(ODE.globalLipschitzSemiflow lip_neg_two).map_zero' y] using this)
    nlinarith [sq_abs (ODE.globalLipschitzSemiflow lip_neg_two t y), abs_nonneg
      (ODE.globalLipschitzSemiflow lip_neg_two t y)]
  exact OptimizationDynamics.semiflow_infDist_tendsto_zero (isCompact_closedBall 0 1)
    isClosed_closedBall hx hmap (continuous_pow 2).continuousOn (fun _ _ ↦ by positivity)
    (fun y _ ε hε δ hδ ↦ diss_neg_two y (mem_univ _) ε hε δ hδ)

/-! ## Nonadditive Carathéodory ISS with jump control (`3.14`) -/

private noncomputable def issPlant (y w : ℝ) : ℝ :=
  -y + (1 / 2 : ℝ) * Real.sin y + w

private noncomputable def jumpInput (t : ℝ) : ℝ :=
  if t < 1 then 1 else -1

private lemma jumpInput_cara :
    ODE.IsCaratheodoryLipschitzOn (fun t y ↦ issPlant y (jumpInput t)) 0 2 (fun _ ↦ 3 / 2) := by
  refine ⟨by norm_num, continuousOn_const.integrableOn_Icc,
    Eventually.of_forall fun _ ↦ by norm_num, fun y ↦ ?_, ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.add
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  · have hmeas : AEStronglyMeasurable (fun t ↦ issPlant 0 (jumpInput t))
        (volume.restrict (Icc 0 2)) :=
      (measurable_const.add
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable
    refine Integrable.mono (continuousOn_const.integrableOn_Icc (f := fun _ ↦ (1 : ℝ))) hmeas ?_
    filter_upwards with t
    dsimp only [issPlant, jumpInput]
    rw [Real.sin_zero]
    split_ifs <;> norm_num
  · filter_upwards with t x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [issPlant]
    have h_sin : |Real.sin x - Real.sin y| ≤ |x - y| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
    calc |(-x + (1 / 2) * Real.sin x + jumpInput t) - (-y + (1 / 2) * Real.sin y + jumpInput t)|
        = |-(x - y) + (1 / 2) * (Real.sin x - Real.sin y)| := by congr 1; ring
      _ ≤ |-(x - y)| + |(1 / 2) * (Real.sin x - Real.sin y)| := abs_add_le _ _
      _ = |x - y| + (1 / 2) * |Real.sin x - Real.sin y| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ |x - y| + (1 / 2) * |x - y| := by linarith
      _ = (3 / 2) * |x - y| := by ring

example (x₀ : ℝ) :
    let x := jumpInput_cara.forwardSol x₀
    AbsolutelyContinuousOnInterval (fun t ↦ x t ^ 2) 0 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 2,
        ‖x t‖ ≤ max
          (OptimizationDynamics.issDecayKL (fun r ↦ r ^ 2) (fun r ↦ r ^ 2)
            (fun r ↦ (1 / 2 : ℝ) * r ^ 2) ‖x₀‖ t)
          (OptimizationDynamics.issGainK (fun r ↦ r ^ 2) (fun r ↦ r ^ 2)
            (fun r ↦ 4 * r) 1) ∧
        ‖x t‖ ≤ OptimizationDynamics.issDecayKL (fun r ↦ r ^ 2) (fun r ↦ r ^ 2)
            (fun r ↦ (1 / 2 : ℝ) * r ^ 2) ‖x₀‖ t +
          OptimizationDynamics.issGainK (fun r ↦ r ^ 2) (fun r ↦ r ^ 2)
            (fun r ↦ 4 * r) 1 := by
  refine OptimizationDynamics.caratheodory_nonadditive_iss (by norm_num) zero_le_one
    jumpInput_cara (fun t _ ↦ by dsimp only [jumpInput]; split_ifs <;> norm_num)
    (V := fun y : ℝ ↦ y ^ 2)
    (V' := fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * y))
    sq_classKInf sq_classKInf half_sq_classK (lin_classK (by norm_num : (0 : ℝ) < 4))
    (fun y ↦ by
      simpa [show (2 : ℕ) - 1 = 1 by rfl, pow_one, mul_comm] using
        (hasDerivAt_pow 2 y).hasFDerivAt)
    (fun R ↦ ⟨(2 * max R 0).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have hxb : |x| ≤ max R 0 := by
        have := mem_closedBall.mp hx; rw [dist_zero_right, Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hyb : |y| ≤ max R 0 := by
        have := mem_closedBall.mp hy; rw [dist_zero_right, Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)⟩)
    (fun y ↦ ⟨by simp [Real.norm_eq_abs], by simp [Real.norm_eq_abs]⟩)
    (fun y w hyw ↦ by
      dsimp only [issPlant]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        Real.norm_eq_abs] at hyw ⊢
      have h_ysin : y * ((1 / 2 : ℝ) * Real.sin y) ≤ (1 / 2) * |y| * |Real.sin y| := by
        calc y * ((1 / 2) * Real.sin y) ≤ |y * ((1 / 2) * Real.sin y)| := le_abs_self _
          _ = (1 / 2) * |y| * |Real.sin y| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      have h_abs_sin : |Real.sin y| ≤ |y| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul y 0
      have h1 : y * ((1 / 2) * Real.sin y) ≤ (1 / 2) * y ^ 2 := by
        have := mul_le_mul_of_nonneg_left h_abs_sin (by positivity : 0 ≤ (1 / 2 : ℝ) * |y|)
        have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
        linarith
      have h2 : y * w ≤ |y| * |w| := (le_abs_self _).trans_eq (abs_mul y w)
      have h3 : 2 * (y * w) ≤ (1 / 2) * y ^ 2 := by
        have hw_le : |w| ≤ (1 / 4) * |y| := by linarith
        have hmul := mul_le_mul_of_nonneg_left hw_le (abs_nonneg y)
        have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
        linarith
      nlinarith [sq_nonneg y, sq_abs y])
    x₀

/-! ## Axiom checks (`3.12`–`3.14`) -/

#print axioms OptimizationDynamics.semiflow_omegaLimit_isForwardInvariant
#print axioms OptimizationDynamics.semiflow_omegaLimit_subset_largestInvariant
#print axioms OptimizationDynamics.stability_hierarchy
#print axioms OptimizationDynamics.lyapunov_direct_stability
#print axioms OptimizationDynamics.converse_lyapunov_exponential
#print axioms OptimizationDynamics.iss_of_lyapunov_dini
#print axioms OptimizationDynamics.iss_asymptotic_gain_of_lyapunov_dini
#print axioms OptimizationDynamics.caratheodory_nonadditive_iss

end OptimizationDynamicsTest.SemiflowLyapunovISS
