/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComplete

/-! # Tests for Complete Reflected Wiener BSDE Existence, Uniqueness & Cauchy Theory

Instantiates:
1. `penalized_cross_term_le` and `penalized_skorokhod_pair_nonpos` on concrete values.
2. `penalized_pointwise_drift_bound` for `f(t, ω, y, z) = 2 y + 3 z`.
3. `skorokhod_flat_of_gap_zero`.
4. `exists_reflected_wiener_bsde_complete` and `reflected_wiener_bsde_unique_lipschitz` for the
   coupled linear driver `f(t, ω, y, z) = 2 y + 3 z`, obstacle `S ≡ 0`, and terminal `ξ ≡ 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory OptimizationDynamics
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComplete
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.ReflectedBSDEComplete

/-- Exact El Karoui cross-term bound at `m = 3, n = 5, S = 2, y_m = 1, y_n = 0`. -/
theorem cross_term_concrete :
    ((1 : ℝ) - 0) * ((3 : ℝ) * max (2 - 1) 0 - (5 : ℝ) * max (2 - 0) 0) ≤
      ((3 : ℝ) + 5) * (max (2 - 1) 0 * max (2 - 0) 0) :=
  penalized_cross_term_le 3 5 2 1 0

/-- Pointwise Skorokhod penalty nonpositivity at `n = 4, S = 3, y = 1`. -/
theorem skorokhod_pair_concrete :
    ((1 : ℝ) - 3) * ((4 : ℝ) * max (3 - 1) 0) = -16 ∧
    ((1 : ℝ) - 3) * ((4 : ℝ) * max (3 - 1) 0) ≤ 0 :=
  ⟨by simpa using (penalized_skorokhod_pair_nonpos 4 3 1).1.trans (by norm_num),
   by simpa using (penalized_skorokhod_pair_nonpos 4 3 1).2⟩

/-- Pointwise Young + El Karoui drift bound for `f(t, ω, y, z) = 2 y + 3 z`. -/
theorem linear_drift_bound_check (m n : ℕ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (S ym yn zm zn : ℝ) :
    2 * (ym - yn) * (penalizedDriver (fun _ _ y z ↦ 2 * y + 3 * z) (fun _ _ ↦ S) m t ω ym zm -
      penalizedDriver (fun _ _ y z ↦ 2 * y + 3 * z) (fun _ _ ↦ S) n t ω yn zn) ≤
      (2 * ((2 : ℝ≥0) : ℝ) + 2 * ((3 : ℝ≥0) : ℝ) ^ 2) * (ym - yn) ^ 2 +
        (1 / 2 : ℝ) * (zm - zn) ^ 2 +
        2 * ((m : ℝ) + (n : ℝ)) * (max (S - ym) 0 * max (S - yn) 0) := by
  have hlip : ∀ (_ : ℝ≥0) (_ : C(ℝ≥0, ℝ)) (a₁ a₂ b₁ b₂ : ℝ),
      |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)| ≤
        ((2 : ℝ≥0) : ℝ) * |a₁ - a₂| + ((3 : ℝ≥0) : ℝ) * |b₁ - b₂| := fun _ _ a₁ a₂ b₁ b₂ ↦ by
    calc |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)|
        = |2 * (a₁ - a₂) + 3 * (b₁ - b₂)| := by congr 1; ring
      _ ≤ |2 * (a₁ - a₂)| + |3 * (b₁ - b₂)| := abs_add_le _ _
      _ = 2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact penalized_pointwise_drift_bound m n hlip t ω S ym yn zm zn

/-- Exact Skorokhod flatness on `[0, 1]` for `Y - S ≡ 2`. -/
theorem skorokhod_flat_const_gap {K : ℝ≥0 → ℝ} (hK : K 0 ≤ K 1)
    (h0 : 2 * (K 1 - K 0) ≤ 0) : K 1 = K 0 :=
  skorokhod_flat_of_gap_zero (S := fun _ ↦ 0) (Y := fun _ ↦ 2) zero_le_one hK
    continuousOn_const (fun _ _ ↦ by norm_num) (fun δ hδ ↦ by
      have hδ_le : δ ≤ 2 := by simpa using hδ 0 ⟨le_rfl, zero_le_one⟩
      nlinarith)

/-- End-to-end existence, supermartingale, and uniqueness check for the coupled linear reflected
Wiener BSDE `f(t, ω, y, z) = 2 y + 3 z`, `S ≡ 0`, `ξ ≡ 1`. -/
theorem linear_reflected_bsde_exists_unique (T : ℝ≥0) :
    ∃ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
      (Z β : PredictableL2 wienerMeasure wienerFiltration T)
      (Y₀ : C(ℝ≥0, ℝ) → ℝ) (K : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ),
      IsReflectedWienerBSDESolution T (fun _ _ y z ↦ 2 * y + 3 * z)
        (fun _ ↦ 1) (fun _ _ ↦ 0) Y Z β Y₀ K ∧
      IsStronglyPredictable wienerFiltration Y ∧
      (∀ Y' Z' β' Y₀' K',
        IsStronglyPredictable wienerFiltration Y' →
        IsReflectedWienerBSDESolution T (fun _ _ y z ↦ 2 * y + 3 * z)
          (fun _ ↦ 1) (fun _ _ ↦ 0) Y' Z' β' Y₀' K' →
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y' t ω = Y t ω) ∧ Z' = Z ∧ β' = β ∧
          Y₀' =ᵐ[wienerMeasure] Y₀ ∧ (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, K' t ω = K t ω)) := by
  have hlip : ∀ (_ : ℝ≥0) (_ : C(ℝ≥0, ℝ)) (a₁ a₂ b₁ b₂ : ℝ),
      |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)| ≤
        ((2 : ℝ≥0) : ℝ) * |a₁ - a₂| + ((3 : ℝ≥0) : ℝ) * |b₁ - b₂| := fun _ _ a₁ a₂ b₁ b₂ ↦ by
    calc |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)|
        = |2 * (a₁ - a₂) + 3 * (b₁ - b₂)| := by congr 1; ring
      _ ≤ |2 * (a₁ - a₂)| + |3 * (b₁ - b₂)| := abs_add_le _ _
      _ = 2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hS_sup : MemLp (supPosOnIic T (fun _ _ ↦ (0 : ℝ)))
      2 wienerMeasure := by
    have h0 : supPosOnIic T (fun _ _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext ω; simp [supPosOnIic]
    rw [h0]; exact memLp_const 0
  have hf0 : MemLp (fun _ : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (2 * (0 : ℝ) + 3 * 0)) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) := by
    simp
  obtain ⟨Y, Z, β, Y₀, K, hsol, hY_sp, _⟩ :=
    exists_reflected_wiener_bsde_complete (T := T) (Ly := 2) (Lz := 3)
      (f := fun _ _ y z ↦ 2 * y + 3 * z) (ξ := fun _ ↦ 1) (S := fun _ _ ↦ 0)
      (fun _ _ ↦ stronglyMeasurable_const) hlip hf0
      stronglyMeasurable_const
      (ae_of_all _ fun _ ↦ continuousOn_const) hS_sup
      stronglyMeasurable_const (memLp_const 1)
      (ae_of_all _ fun _ ↦ by norm_num)
  refine ⟨Y, Z, β, Y₀, K, hsol, hY_sp, fun Y' Z' β' Y₀' K' hY'_sp hsol' ↦ ?_⟩
  exact reflected_wiener_bsde_unique_lipschitz hlip
    (ae_of_all _ fun _ ↦ continuousOn_const) hY'_sp hY_sp hsol' hsol

end OptimizationDynamicsTest.OptimalControl.ReflectedBSDEComplete
