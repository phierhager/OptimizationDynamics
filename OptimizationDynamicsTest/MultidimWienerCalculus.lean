/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.Multidim.ItoFormula
import OptimizationDynamics.Probability.Multidim.NonautonomousSDE
import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE
import Mathlib.Tactic.NormNum

/-! # Multidimensional Wiener calculus and nonautonomous SDE tests (`4.20`, `4.21`) -/

open MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.Probability.Multidim
open MathFin.ItoIntegralL2 MathFin.FilteredIto.CommonContinuous
open scoped NNReal RealInnerProductSpace Matrix

namespace MultidimWienerCalculusTest

private noncomputable def sinProjData (d : ℕ) (v : MultiState d) : MultiItoSmoothData d where
  f _ x := Real.sin ⟪v, x⟫
  ft _ _ := 0
  fx _ x := Real.cos ⟪v, x⟫ • innerSL ℝ v
  fxx _ x := (-Real.sin ⟪v, x⟫) • ((innerSL ℝ v).smulRight (innerSL ℝ v))
  hasDerivAt_t t x := by simpa using (hasDerivAt_const t (Real.sin ⟪v, x⟫))
  hasFDerivAt_x _ x := by
    have hi : HasFDerivAt (fun y : MultiState d ↦ ⟪v, y⟫) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt
    exact (Real.hasDerivAt_sin ⟪v, x⟫).comp_hasFDerivAt x hi
  hasFDerivAt_xx _ x := by
    have hi : HasFDerivAt (fun y : MultiState d ↦ ⟪v, y⟫) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt
    have hcos : HasFDerivAt (fun y : MultiState d ↦ Real.cos ⟪v, y⟫)
        ((-Real.sin ⟪v, x⟫) • innerSL ℝ v) x :=
      ((Real.hasDerivAt_cos ⟪v, x⟫).comp_hasFDerivAt x hi).congr_fderiv
        (by ext y; simp)
    exact (hcos.smul_const (innerSL ℝ v)).congr_fderiv (by
      ext y z
      simp [ContinuousLinearMap.smulRight_apply]
      ring)
  continuous_ft := continuous_const
  continuous_fx := by
    have hc : Continuous (fun p : ℝ × MultiState d ↦ Real.cos ⟪v, p.2⟫) :=
      Real.continuous_cos.comp ((innerSL ℝ v).continuous.comp continuous_snd)
    exact hc.smul continuous_const
  continuous_fxx := by
    have hs : Continuous (fun p : ℝ × MultiState d ↦ -Real.sin ⟪v, p.2⟫) :=
      Real.continuous_sin.neg.comp ((innerSL ℝ v).continuous.comp continuous_snd)
    exact hs.smul continuous_const
  bound := max (‖v‖ + 1) (‖v‖ ^ 2 + 1)
  bound_nonneg := le_trans (by positivity) (le_max_left _ _)
  ft_bound _ _ := by
    rw [abs_zero]
    exact le_trans (by positivity) (le_max_left _ _)
  fx_bound _ x := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |Real.cos ⟪v, x⟫| ≤ 1 := Real.abs_cos_le_one _
    have h2 : ‖innerSL ℝ v‖ ≤ ‖v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun y ↦ ?_
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v y
    calc |Real.cos ⟪v, x⟫| * ‖innerSL ℝ v‖ ≤ 1 * ‖v‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ‖v‖ + 1 := by linarith
      _ ≤ max (‖v‖ + 1) (‖v‖ ^ 2 + 1) := le_max_left _ _
  fxx_bound _ x := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have h1 : |Real.sin ⟪v, x⟫| ≤ 1 := Real.abs_sin_le_one _
    have h2 : ‖(innerSL ℝ v).smulRight (innerSL ℝ v)‖ ≤ ‖v‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖v‖) fun y ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      have hy : |⟪v, y⟫| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
      have hsl : ‖innerSL ℝ v‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
        fun z ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v z
      calc |⟪v, y⟫| * ‖innerSL ℝ v‖ ≤ (‖v‖ * ‖y‖) * ‖v‖ :=
            mul_le_mul hy hsl (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖v‖ ^ 2 * ‖y‖ := by ring
    calc |Real.sin ⟪v, x⟫| * ‖(innerSL ℝ v).smulRight (innerSL ℝ v)‖
        ≤ 1 * ‖v‖ ^ 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ‖v‖ ^ 2 + 1 := by linarith
      _ ≤ max (‖v‖ + 1) (‖v‖ ^ 2 + 1) := le_max_right _ _

-- Concrete 2D state / 2D Brownian Itô formula (trace form) on `multiWienerMeasure 2`.
example (T : ℝ≥0) (x₀ v : MultiState 2)
    (b : Fin 2 → PredictableL2 (multiWienerMeasure 2) (multiWienerFiltration 2) T)
    (H : Fin 2 → Fin 2 → PredictableL2 (multiWienerMeasure 2) (multiWienerFiltration 2) T) :
    let hW := isOrthogonalFilteredBrownian_multiWiener 2
    let X := multiItoProcess hW T (fun _ ↦ x₀) b H
    ∀ᵐ ω ∂multiWienerMeasure 2, ∀ t ≤ T,
      Real.sin ⟪v, X t ω⟫ = Real.sin ⟪v, x₀⟫ +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, (sinProjData 2 v).ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin 2, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (sinProjData 2 v).fx (s : ℝ) (X s ω) (basisVec 2 a) * ⇑(b a) (s, ω) ∂timeMeasure) +
        (∑ j : Fin 2, itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T (multiWienerFiltration 2) (sinProjData 2 v)
            (multiItoProcess_isStronglyPredictable hW T (X₀ := fun _ ↦ x₀)
              stronglyMeasurable_const b H) H j) t ω) +
        (1 / 2 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t,
          Matrix.trace ((sinProjData 2 v).hessianMatrix (s : ℝ) (X s ω) *
            (multiDiffMatrix H s ω * (multiDiffMatrix H s ω)ᵀ)) ∂timeMeasure := by
  exact multi_ito_formula_trace (isOrthogonalFilteredBrownian_multiWiener 2) T (sinProjData 2 v)
    stronglyMeasurable_const b H

-- Nonautonomous 2D time-dependent Lipschitz SDE existence, uniqueness, and global gluing.
private noncomputable def dampedNonautSDE :
    NonautonomousMultiSDEData (multiWienerFiltration 2) (multiWienerMeasure 2) 2 2 :=
  NonautonomousMultiSDEData.ofDeterministic
    (fun t x ↦ (-(Real.cos t + 2)) • x)
    (fun _ x _ ↦ ((1 / 2 : ℝ) • x))
    ((Real.continuous_cos.comp continuous_fst |>.add continuous_const).neg.smul continuous_snd)
    (fun _ ↦ (continuous_const (y := (1 / 2 : ℝ))).smul continuous_snd)
    (fun t ↦ by
      refine LipschitzWith.of_dist_le_mul (K := 3) fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
      have hbd : |Real.cos t + 2| ≤ 3 := by
        rw [abs_le]
        constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]
      exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (by simp))
    (fun _ _ ↦ by
      refine LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hbd : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
      exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (by simp))

example (T : ℝ≥0) (x₀ y₀ : MultiState 2) :
    ∃ X Y : ℝ≥0 → MultiWienerPath 2 → MultiState 2,
      IsGlobalMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener 2) dampedNonautSDE
        (fun _ ↦ x₀) X ∧
      IsGlobalMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener 2) dampedNonautSDE
        (fun _ ↦ y₀) Y ∧
      ∀ t ≤ T, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂multiWienerMeasure 2 ≤
        (3 * ‖x₀ - y₀‖ ^ 2) * Real.exp (3 * ((T : ℝ) * 9 + 2) * t) := by
  have hW := isOrthogonalFilteredBrownian_multiWiener 2
  obtain ⟨X, hX, -⟩ := existsUnique_global_multi_nonautonomous_sde hW dampedNonautSDE
    (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration 2 0] (fun _ ↦ x₀))
    (memLp_const x₀)
  obtain ⟨Y, hY, -⟩ := existsUnique_global_multi_nonautonomous_sde hW dampedNonautSDE
    (stronglyMeasurable_const : StronglyMeasurable[multiWienerFiltration 2 0] (fun _ ↦ y₀))
    (memLp_const y₀)
  refine ⟨X, Y, hX, hY, fun t htT ↦ ?_⟩
  obtain ⟨bX, HX, hXT⟩ := hX.horizon_solution T
  obtain ⟨bY, HY, hYT⟩ := hY.horizon_solution T
  have hdiff := multi_sde_l2_diff_le hW T dampedNonautSDE
    stronglyMeasurable_const (memLp_const x₀)
    stronglyMeasurable_const (memLp_const y₀)
    hXT hYT t htT
  have hint : ∫ _ : MultiWienerPath 2, ‖x₀ - y₀‖ ^ 2 ∂multiWienerMeasure 2 = ‖x₀ - y₀‖ ^ 2 := by
    simp
  rw [hint] at hdiff
  simpa [dampedNonautSDE, NonautonomousMultiSDEData.ofDeterministic, show (3 : ℝ) ^ 2 = 9 by
    norm_num] using hdiff

#print axioms multi_ito_formula
#print axioms multi_ito_formula_trace
#print axioms existsUnique_multi_nonautonomous_sde
#print axioms existsUnique_global_multi_nonautonomous_sde

end MultidimWienerCalculusTest
