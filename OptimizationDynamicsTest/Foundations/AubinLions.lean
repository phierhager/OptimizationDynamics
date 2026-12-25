/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.AubinLions
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Regressions for Ehrling's lemma and Aubin–Lions–Simon compactness

Exercises `ehrling_lemma`, `aubin_lions_continuous`, and `aubin_lions_lp` on a concrete
finite-dimensional triple `ℝ →[id] ℝ →[id] ℝ` (verifying signatures, injectivity/compactness
instantiation, and Bochner-FTC hypotheses with complete proofs).
-/

open Filter MeasureTheory Set Topology OptimizationDynamics

section FiniteDimChecks

/-- The identity on `ℝ` is a compact operator. -/
private lemma isCompactOperator_id_real :
    IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall (0 : ℝ) 1,
    Metric.closedBall_mem_nhds 0 zero_lt_one⟩

/-- Ehrling's lemma instantiated on `ℝ →[id] ℝ →[id] ℝ`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖u‖ ≤ ε * ‖u‖ + C * ‖u‖ :=
  ehrling_lemma (j := ContinuousLinearMap.id ℝ ℝ)
    isCompactOperator_id_real Function.injective_id hε

/-- `aubin_lions_continuous` on smooth oscillating bounded curves `u_n(t) = (n+1)⁻¹ sin(t)`
in `L^∞(0, 1; ℝ) ∩ W^{1,2}(0, 1; ℝ)`. -/
example :
    ∃ (φ : ℕ → ℕ) (w : C(Icc (0 : ℝ) 1, ℝ)), StrictMono φ ∧
      TendstoUniformlyOn (fun (n : ℕ) t ↦ ((φ n : ℝ) + 1)⁻¹ * Real.sin t)
        (fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then w ⟨t, ht⟩ else 0) atTop (Icc 0 1) := by
  let u : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1)⁻¹ * Real.sin t
  let v : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1)⁻¹ * Real.cos t
  have hinv_le : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact aubin_lions_continuous (i := ContinuousLinearMap.id ℝ ℝ) (j := ContinuousLinearMap.id ℝ ℝ)
    isCompactOperator_id_real Function.injective_id (a := 0) (b := 1) (p := 2) (M₀ := 1) (M₁ := 1)
    zero_le_one (by norm_num) zero_le_one zero_le_one (u := u) (v := v)
    (fun n t _ ↦ by
      dsimp only [u]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by positivity)).trans
        (by rw [mul_one]; exact hinv_le n))
    (fun n ↦ MemLp.of_bound ((continuous_const.mul Real.continuous_cos).aestronglyMeasurable) 1
      (Eventually.of_forall fun t ↦ by
        dsimp only [v]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by positivity)).trans
          (by rw [mul_one]; exact hinv_le n)))
    (fun n ↦ by
      calc ∫ r in Icc (0 : ℝ) 1, ‖v n r‖ ^ (2 : ℝ)
          ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp))
              measurableSet_Icc fun r _ ↦ ?_
            · exact ((continuous_const.mul Real.continuous_cos).norm.rpow_const
                fun _ ↦ Or.inr (by norm_num)).integrableOn_Icc
            · have hv1 : ‖v n r‖ ≤ 1 := by
                dsimp only [v]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
                exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one r) (by positivity)).trans
                  (by rw [mul_one]; exact hinv_le n)
              simpa using Real.rpow_le_rpow (norm_nonneg _) hv1 (by norm_num : (0 : ℝ) ≤ 2)
        _ = 1 ^ (2 : ℝ) := by simp)
    (fun n s _ t _ ↦ by
      have hd : ∀ r ∈ uIcc s t, HasDerivAt (u n) (v n r) r := fun r _ ↦
        (Real.hasDerivAt_sin r).const_mul _
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable s t)).symm)

/-- `aubin_lions_lp` on `L^1(0, 1; ℝ) ∩ W^{1,1}(0, 1; ℝ) ↪↪ L^1(0, 1; ℝ)`. -/
example :
    ∃ (φ : ℕ → ℕ) (w : Lp ℝ (ENNReal.ofReal 1) (volume.restrict (Icc (0 : ℝ) 1))),
      StrictMono φ ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun t ↦ ((φ n : ℝ) + 1)⁻¹ * Real.sin t - w t)
        (ENNReal.ofReal 1) (volume.restrict (Icc 0 1))) atTop (𝓝 0) := by
  let u : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1)⁻¹ * Real.sin t
  let v : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1)⁻¹ * Real.cos t
  have hinv_le : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact aubin_lions_lp (i := ContinuousLinearMap.id ℝ ℝ) (j := ContinuousLinearMap.id ℝ ℝ)
    isCompactOperator_id_real Function.injective_id (T := 1) (p := 1) (M₀ := 1) (M₁ := 1)
    zero_lt_one le_rfl zero_le_one zero_le_one (u := u) (v := v)
    (fun n ↦ MemLp.of_bound ((continuous_const.mul Real.continuous_sin).aestronglyMeasurable) 1
      (Eventually.of_forall fun t ↦ by
        dsimp only [u]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by positivity)).trans
          (by rw [mul_one]; exact hinv_le n)))
    (fun n ↦ by
      calc ∫ t in Icc (0 : ℝ) 1, ‖u n t‖ ^ (1 : ℝ)
          ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp))
              measurableSet_Icc fun t _ ↦ ?_
            · exact ((continuous_const.mul Real.continuous_sin).norm.rpow_const
                fun _ ↦ Or.inr zero_le_one).integrableOn_Icc
            · rw [Real.rpow_one]
              dsimp only [u]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
              exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by positivity)).trans
                (by rw [mul_one]; exact hinv_le n)
        _ = 1 ^ (1 : ℝ) := by simp)
    (fun n ↦ (continuous_const.mul Real.continuous_cos).integrableOn_Icc)
    (fun n ↦ by
      calc ∫ r in Icc (0 : ℝ) 1, ‖v n r‖
          ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on
              (continuous_const.mul Real.continuous_cos).norm.integrableOn_Icc
              (integrableOn_const (by simp)) measurableSet_Icc fun r _ ↦ ?_
            dsimp only [v]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one r) (by positivity)).trans
              (by rw [mul_one]; exact hinv_le n)
        _ = 1 := by simp)
    (fun n s _ t _ ↦ by
      have hd : ∀ r ∈ uIcc s t, HasDerivAt (u n) (v n r) r := fun r _ ↦
        (Real.hasDerivAt_sin r).const_mul _
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable s t)).symm)

end FiniteDimChecks
