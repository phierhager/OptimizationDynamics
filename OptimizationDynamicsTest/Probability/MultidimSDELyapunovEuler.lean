/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.Multidim.LyapunovFokkerPlanck
import OptimizationDynamics.Probability.Multidim.EulerConvergence
import Mathlib.Tactic.NormNum

/-! # Multidimensional SDE Dynkin, Lyapunov, Fokker–Planck, and Euler tests (`4.23`–`4.25`) -/

open MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.Probability.Multidim
open MathFin.ItoIntegralL2 MathFin.FilteredIto.CommonStopping
open scoped NNReal RealInnerProductSpace

namespace MultidimSDELyapunovEulerTest

private noncomputable def cosShiftData (d : ℕ) (v : MultiState d) : MultiItoSmoothData d where
  f _ x := 2 + Real.cos ⟪v, x⟫
  ft _ _ := 0
  fx _ x := (-Real.sin ⟪v, x⟫) • innerSL ℝ v
  fxx _ x := (-Real.cos ⟪v, x⟫) • ((innerSL ℝ v).smulRight (innerSL ℝ v))
  hasDerivAt_t t x := by simpa using hasDerivAt_const t (2 + Real.cos ⟪v, x⟫)
  hasFDerivAt_x _ x := by
    have hi : HasFDerivAt (fun y : MultiState d ↦ ⟪v, y⟫) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt
    exact ((Real.hasDerivAt_cos ⟪v, x⟫).comp_hasFDerivAt x hi).const_add (2 : ℝ)
  hasFDerivAt_xx _ x := by
    have hi : HasFDerivAt (fun y : MultiState d ↦ ⟪v, y⟫) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt
    have hs : HasFDerivAt (fun y : MultiState d ↦ -Real.sin ⟪v, y⟫)
        ((-Real.cos ⟪v, x⟫) • innerSL ℝ v) x :=
      (((Real.hasDerivAt_sin ⟪v, x⟫).comp_hasFDerivAt x hi).neg).congr_fderiv
        (by ext y; simp)
    exact (hs.smul_const (innerSL ℝ v)).congr_fderiv (by
      ext y z
      simp [ContinuousLinearMap.smulRight_apply]
      ring)
  continuous_ft := continuous_const
  continuous_fx := by
    have hs : Continuous (fun p : ℝ × MultiState d ↦ -Real.sin ⟪v, p.2⟫) :=
      Real.continuous_sin.neg.comp ((innerSL ℝ v).continuous.comp continuous_snd)
    exact hs.smul continuous_const
  continuous_fxx := by
    have hc : Continuous (fun p : ℝ × MultiState d ↦ -Real.cos ⟪v, p.2⟫) :=
      Real.continuous_cos.neg.comp ((innerSL ℝ v).continuous.comp continuous_snd)
    exact hc.smul continuous_const
  bound := max (‖v‖ + 1) (‖v‖ ^ 2 + 1)
  bound_nonneg := le_trans (by positivity) (le_max_left _ _)
  ft_bound _ _ := by
    rw [abs_zero]
    exact le_trans (by positivity) (le_max_left _ _)
  fx_bound _ x := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have h1 : |Real.sin ⟪v, x⟫| ≤ 1 := Real.abs_sin_le_one _
    have h2 : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun y ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v y
    calc |Real.sin ⟪v, x⟫| * ‖innerSL ℝ v‖ ≤ 1 * ‖v‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ‖v‖ + 1 := by linarith
      _ ≤ max (‖v‖ + 1) (‖v‖ ^ 2 + 1) := le_max_left _ _
  fxx_bound _ x := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have h1 : |Real.cos ⟪v, x⟫| ≤ 1 := Real.abs_cos_le_one _
    have h2 : ‖(innerSL ℝ v).smulRight (innerSL ℝ v)‖ ≤ ‖v‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖v‖) fun y ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      have hy : |⟪v, y⟫| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
      have hsl : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v z
      calc |⟪v, y⟫| * ‖innerSL ℝ v‖ ≤ (‖v‖ * ‖y‖) * ‖v‖ :=
            mul_le_mul hy hsl (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖v‖ ^ 2 * ‖y‖ := by ring
    calc |Real.cos ⟪v, x⟫| * ‖(innerSL ℝ v).smulRight (innerSL ℝ v)‖
        ≤ 1 * ‖v‖ ^ 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ‖v‖ ^ 2 + 1 := by linarith
      _ ≤ max (‖v‖ + 1) (‖v‖ ^ 2 + 1) := le_max_right _ _

private noncomputable def dampedAutoEuler : MultiSDEEulerTimeData 2 2 :=
  MultiSDEEulerTimeData.ofAutonomous
    (fun x ↦ (-(1 : ℝ)) • x)
    (fun x _ ↦ ((1 / 2 : ℝ) • x))
    (Lb := 1) (Lσ := 1)
    (by
      refine LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      norm_num)
    (fun _ ↦ by
      refine LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hbd : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
      exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (by simp))

-- Concrete 2D Dynkin, stopped Dynkin, and weak Fokker–Planck identities.
example (T : ℝ≥0) (x₀ v : MultiState 2) {t : ℝ≥0} (htT : t ≤ T) :
    let hW := isOrthogonalFilteredBrownian_multiWiener 2
    let b : ℝ → MultiState 2 → MultiState 2 := fun _ x ↦ (-(1 : ℝ)) • x
    let σ : ℝ → MultiState 2 → Fin 2 → MultiState 2 := fun _ x _ ↦ (1 / 2 : ℝ) • x
    let hb_cont : Continuous (fun p : ℝ × MultiState 2 ↦ b p.1 p.2) :=
      (continuous_const (y := -(1 : ℝ))).smul continuous_snd
    let hσ_cont : ∀ j : Fin 2, Continuous (fun p : ℝ × MultiState 2 ↦ σ p.1 p.2 j) :=
      fun _ ↦ (continuous_const (y := (1 / 2 : ℝ))).smul continuous_snd
    let hb_lip : ∀ r : ℝ, LipschitzWith (1 : ℝ≥0) (b r) := fun _ ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]; norm_num
    let hσ_lip : ∀ r : ℝ, ∀ j : Fin 2, LipschitzWith (1 : ℝ≥0) (fun x ↦ σ r x j) := fun _ _ ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
        have hbd : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
        exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (by simp)
    let S := NonautonomousMultiSDEData.ofDeterministic
      (ℱ := multiWienerFiltration 2) (μ := multiWienerMeasure 2)
      b σ hb_cont hσ_cont hb_lip hσ_lip
    let F := cosShiftData 2 v
    ∃ (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2)
      (bZ : Fin 2 → PredictableL2 (multiWienerMeasure 2) (multiWienerFiltration 2) T)
      (HZ : Fin 2 → Fin 2 → PredictableL2 (multiWienerMeasure 2) (multiWienerFiltration 2) T),
      IsMultiSDESolution hW T S (fun _ ↦ x₀) X bZ HZ ∧
      IsMultiForwardLaw T b σ ((multiWienerMeasure 2).map (fun _ ↦ x₀))
        (multiProcessLaw (multiWienerMeasure 2) X) ∧
      ((∫ ω, F.f (t : ℝ) (X t ω) ∂multiWienerMeasure 2) =
        (∫ _ω, F.f 0 x₀ ∂multiWienerMeasure 2) +
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            (∫ ω, S.generator F s ω (X s ω) ∂multiWienerMeasure 2) ∂timeMeasure) ∧
      ((∫ ω, F.f (min T T : ℝ) (X (min T T) ω) ∂multiWienerMeasure 2) =
        (∫ _ω, F.f 0 x₀ ∂multiWienerMeasure 2) +
          ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) (min T T),
            S.generator F s ω (X s ω) ∂timeMeasure) ∂multiWienerMeasure 2) := by
  intro hW b σ hb_cont hσ_cont hb_lip hσ_lip S F
  obtain ⟨X, bZ, HZ, hX, -, -⟩ := existsUnique_multi_nonautonomous_sde hW T S
    (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration 2 0] (fun _ ↦ x₀))
    (memLp_const x₀)
  have hfp := multi_sde_weak_fokker_planck hW T b σ hb_cont hσ_cont hb_lip hσ_lip
    stronglyMeasurable_const (memLp_const x₀) hX
  have hdyn := multi_sde_dynkin hW F stronglyMeasurable_const (memLp_const x₀) hX htT
  have hstop : IsStop (multiWienerFiltration 2) (fun _ ↦ T) :=
    fun s ↦ by
      by_cases h : T ≤ s
      · simp [h]
      · simp [h]
  have hdyn_s := multi_sde_dynkin_stopped hW F stronglyMeasurable_const (memLp_const x₀) hX hstop
  exact ⟨X, bZ, HZ, hX, hfp, hdyn.2.2, hdyn_s.2.2⟩

-- Concrete 2D Lyapunov decay, exit probability, and trace Fokker–Planck.
example (T : ℝ≥0) (x₀ v : MultiState 2) {t : ℝ≥0} (htT : t ≤ T) :
    let b0 : ℝ → MultiState 2 → MultiState 2 := fun _ _ ↦ 0
    let σ0 : ℝ → MultiState 2 → Fin 2 → MultiState 2 := fun _ _ _ ↦ 0
    let V := cosShiftData 2 v
    ∃ (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2),
      ((∫ ω, V.f (t : ℝ) (X t ω) ∂multiWienerMeasure 2) ≤
        Real.exp (-(1 : ℝ) * t) * (∫ _ω, V.f 0 x₀ ∂multiWienerMeasure 2) +
          (3 / 1 : ℝ) * (1 - Real.exp (-(1 : ℝ) * t))) ∧
      ((multiWienerMeasure 2).real {ω | T ≤ T ∧ (1 : ℝ) ≤ V.f (T : ℝ) (X T ω)} ≤
        (∫ _ω, V.f 0 x₀ ∂multiWienerMeasure 2) / 1) ∧
      ((∫ x, V.f (t : ℝ) x ∂(multiProcessLaw (multiWienerMeasure 2) X t)) =
        (∫ x, V.f 0 x ∂((multiWienerMeasure 2).map (fun _ ↦ x₀))) +
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            (∫ x, (V.ft (s : ℝ) x + V.fx (s : ℝ) x (b0 (s : ℝ) x) +
              (1 / 2 : ℝ) * Matrix.trace (V.hessianMatrix (s : ℝ) x *
                (∑ j : Fin 2, Matrix.of fun a b' ↦
                  σ0 (s : ℝ) x j a * σ0 (s : ℝ) x j b')))
              ∂(multiProcessLaw (multiWienerMeasure 2) X s)) ∂timeMeasure) := by
  intro b0 σ0 V
  let hW := isOrthogonalFilteredBrownian_multiWiener 2
  let S0 := NonautonomousMultiSDEData.ofDeterministic
    (ℱ := multiWienerFiltration 2) (μ := multiWienerMeasure 2)
    b0 σ0 continuous_const (fun _ ↦ continuous_const)
    (fun _ ↦ LipschitzWith.const' (K := 0) 0) (fun _ _ ↦ LipschitzWith.const' (K := 0) 0)
  obtain ⟨X, bZ, HZ, hX, -, -⟩ := existsUnique_multi_nonautonomous_sde hW T S0
    (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration 2 0] (fun _ ↦ x₀))
    (memLp_const x₀)
  have hgen0 : ∀ s ≤ T, ∀ ω, S0.generator V s ω (X s ω) ≤ 0 := fun s _ ω ↦ by
    simp [S0, NonautonomousMultiSDEData.ofDeterministic, NonautonomousMultiSDEData.generator,
      multiGenerator, V, cosShiftData, b0, σ0]
  have hgen_d : ∀ s ≤ T, ∀ ω, S0.generator V s ω (X s ω) ≤ -1 * V.f (s : ℝ) (X s ω) + 3 :=
    fun s _ ω ↦ by
      have h0 : S0.generator V s ω (X s ω) = 0 := by
        simp [S0, NonautonomousMultiSDEData.ofDeterministic, NonautonomousMultiSDEData.generator,
          multiGenerator, V, cosShiftData, b0, σ0]
      rw [h0]
      have hle : V.f (s : ℝ) (X s ω) ≤ 3 := by
        dsimp [V, cosShiftData]
        linarith [Real.cos_le_one ⟪v, X s ω⟫]
      linarith
  have hV_nn : ∀ s ≤ T, ∀ x, 0 ≤ V.f (s : ℝ) x := fun _ _ x ↦ by
    dsimp [V, cosShiftData]
    linarith [Real.neg_one_le_cos ⟪v, x⟫]
  have hstop : IsStop (multiWienerFiltration 2) (fun _ ↦ T) := fun s ↦ by
    by_cases h : T ≤ s
    · simp [h]
    · simp [h]
  have hdec := multi_sde_lyapunov_exp_decay hW V stronglyMeasurable_const (memLp_const x₀) hX
    one_pos hgen_d t htT
  have hexit := multi_sde_lyapunov_exit_prob hW V stronglyMeasurable_const (memLp_const x₀) hX
    hV_nn hgen0 hstop one_pos
  have hfpt := multi_sde_weak_fokker_planck_trace hW T b0 σ0 continuous_const
    (fun _ ↦ continuous_const) (fun _ ↦ LipschitzWith.const' (K := 0) 0)
    (fun _ _ ↦ LipschitzWith.const' (K := 0) 0) stronglyMeasurable_const (memLp_const x₀) hX V htT
  exact ⟨X, hdec, hexit, hfpt⟩

-- Concrete 2D uniform-mesh Euler–Maruyama strong `L²` convergence `O(T / N)`.
example (T : ℝ≥0) (x₀ : MultiState 2) :
    ∃ (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2) (C : ℝ), 0 ≤ C ∧
      ∀ N : ℕ, 0 < N →
        ∫ ω, ‖X T ω - multiEulerState dampedAutoEuler.drift dampedAutoEuler.diff
          (multiWienerCoord 2) (T / (N : ℝ≥0)) (fun _ ↦ x₀) N ω‖ ^ 2
          ∂multiWienerMeasure 2 ≤ C * ((T : ℝ) / (N : ℝ)) := by
  let hW := isOrthogonalFilteredBrownian_multiWiener 2
  obtain ⟨X, bZ, HZ, hX, -, -⟩ := existsUnique_multi_nonautonomous_sde hW T
    (dampedAutoEuler.toSDEData (multiWienerFiltration 2) (multiWienerMeasure 2))
    (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration 2 0] (fun _ ↦ x₀))
    (memLp_const x₀)
  obtain ⟨C, hC_nn, hC⟩ := multi_sde_euler_uniform_grid_error hW T dampedAutoEuler
    stronglyMeasurable_const (memLp_const x₀) hX
  exact ⟨X, C, hC_nn, hC⟩

-- Concrete 2D continuous-time Euler–Maruyama strong `L²` convergence + increment bound.
example (T : ℝ≥0) (x₀ : MultiState 2) :
    let hW := isOrthogonalFilteredBrownian_multiWiener 2
    ∃ (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2)
      (bZ : Fin 2 → PredictableL2 (multiWienerMeasure 2) (multiWienerFiltration 2) T)
      (HZ : Fin 2 → Fin 2 → PredictableL2 (multiWienerMeasure 2) (multiWienerFiltration 2) T)
      (C₁ C₂ : ℝ),
      IsMultiSDESolution hW T
        (dampedAutoEuler.toSDEData (multiWienerFiltration 2) (multiWienerMeasure 2))
        (fun _ ↦ x₀) X bZ HZ ∧
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ {s t : ℝ≥0}, s ≤ t → t ≤ T →
        ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂multiWienerMeasure 2 ≤ C₁ * ((t : ℝ) - s)) ∧
      (∀ (h : ℝ≥0) (N K : ℕ), multiEulerTime h N ≤ T → K ≤ N →
        ∫ ω, ‖X (multiEulerTime h K) ω - multiEulerState dampedAutoEuler.drift
          dampedAutoEuler.diff (multiWienerCoord 2) h (fun _ ↦ x₀) K ω‖ ^ 2
          ∂multiWienerMeasure 2 ≤ C₂ * (h : ℝ)) := by
  intro hW
  obtain ⟨X, bZ, HZ, hX, -, -⟩ := existsUnique_multi_nonautonomous_sde hW T
    (dampedAutoEuler.toSDEData (multiWienerFiltration 2) (multiWienerMeasure 2))
    (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration 2 0] (fun _ ↦ x₀))
    (memLp_const x₀)
  obtain ⟨C₁, hC₁, hinc⟩ := multi_sde_increment_second_moment_le hW T dampedAutoEuler
    stronglyMeasurable_const (memLp_const x₀) hX
  obtain ⟨C₂, hC₂, hgrid⟩ := multi_sde_euler_grid_l2_error hW T dampedAutoEuler
    stronglyMeasurable_const (memLp_const x₀) hX
  exact ⟨X, bZ, HZ, C₁, C₂, hX, hC₁, hC₂, hinc, hgrid⟩

#print axioms multi_sde_dynkin
#print axioms multi_sde_dynkin_stopped
#print axioms multi_sde_lyapunov_exp_decay
#print axioms multi_sde_lyapunov_exit_prob
#print axioms multi_sde_weak_fokker_planck
#print axioms multi_sde_weak_fokker_planck_trace
#print axioms multi_sde_increment_second_moment_le
#print axioms multi_sde_euler_strong_l2_error
#print axioms multi_sde_euler_grid_l2_error
#print axioms multi_sde_euler_uniform_grid_error

end MultidimSDELyapunovEulerTest
