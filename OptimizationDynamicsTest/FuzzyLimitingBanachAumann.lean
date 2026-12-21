/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.ForMathlib.Analysis.Calculus.BorweinPreiss
import OptimizationDynamics.ForMathlib.Analysis.Calculus.FuzzyFrechetSum
import OptimizationDynamics.ForMathlib.Analysis.Calculus.WeakStarLimitingCalculus
import OptimizationDynamics.ForMathlib.Analysis.Calculus.WeakStarLimitingChainRule
import OptimizationDynamics.ForMathlib.MeasureTheory.Integral.BanachAumann

/-!
# Regression tests for fuzzy sum rules, weak-star limiting calculus, and Banach Aumann (`2.13`,
`2.14`, `2.19`)

Exercises:
- `2.13`: `borwein_preiss_smooth_variational`, `frechetSubdiff_fuzzy_sum_hilbert`, and
  `frechetSubdiff_fuzzy_sum_finiteDimensional`.
- `2.14`: `weakStarLimitingSubdiff_add_subset`, `limitingNormalCone_inter_subset`,
  `weakStarLimitingNormalCone_inter_subset_of_errorBound`, and
  `weakStarLimitingSubdiff_comp_subset`.
- `2.19`: `aumannIntegral_support_eq_integral_iSup`, `mem_closure_aumannIntegral_iff_support`,
  `filippov_measurable_selection_of_compact`, and `filippov_measurable_selection`.
-/

open OptimizationDynamics OptimizationDynamics.VariationalAnalysis
open OptimizationDynamics.Correspondence Filter MeasureTheory Set Topology
open scoped Pointwise

section FuzzyAndWeakStarTests

/-- Borwein–Preiss smooth variational principle applied to `(x ↦ x^2)` on `ℝ`. -/
example :
    ∃ v : ℝ, ∃ Δ : ℝ → ℝ, ∃ Δ' : StrongDual ℝ ℝ,
      |v - 1| ≤ 1 ∧ ((v ^ 2 : ℝ) : EReal) ≤ (1 : EReal) ∧
      HasFDerivAt Δ Δ' v ∧ ‖Δ'‖ ≤ 22 ∧
      ∀ y : ℝ, ((v ^ 2 : ℝ) : EReal) + ↑(Δ v) ≤ ((y ^ 2 : ℝ) : EReal) + ↑(Δ y) := by
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr (continuous_pow 2)).lowerSemicontinuous
  obtain ⟨v, Δ, Δ', hdist, _, _, hv_val, hderiv, hnorm, _, hmin⟩ :=
    borwein_preiss_smooth_variational (H := ℝ) (φ := fun x ↦ ((x ^ 2 : ℝ) : EReal))
      (x₀ := 1) (ε := (2 : ℝ)) (δ := 1) (by norm_num) zero_lt_one hlsc
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      ⟨0, fun y ↦ EReal.coe_le_coe_iff.mpr (sq_nonneg y)⟩
      (fun y ↦ by
        rw [EReal.toReal_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg y])
  refine ⟨v, Δ, Δ', ?_, ?_, hderiv, ?_, hmin⟩
  · simpa [Real.norm_eq_abs] using hdist
  · simpa using hv_val
  · norm_num at hnorm; exact hnorm

/-- Fuzzy Fréchet sum rule in finite dimensions (`frechetSubdiff_fuzzy_sum_finiteDimensional`). -/
example :
    ∀ ε > 0, ∃ x₁ x₂ : ℝ, ∃ ξ₁ ∈ frechetSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) x₁,
      ∃ ξ₂ ∈ frechetSubdiff (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) x₂,
        ‖x₁ - 0‖ < ε ∧ ‖x₂ - 0‖ < ε ∧
        |((|x₁| : ℝ) : EReal).toReal - ((|(0 : ℝ)| : ℝ) : EReal).toReal| < ε ∧
        |((x₂ ^ 2 : ℝ) : EReal).toReal - (((0 : ℝ) ^ 2 : ℝ) : EReal).toReal| < ε ∧
        ‖(0 : StrongDual ℝ ℝ) - (ξ₁ + ξ₂)‖ < ε := by
  have hφ₁ : LowerSemicontinuous (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_abs).lowerSemicontinuous
  have hφ₂ : LowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr (continuous_pow 2)).lowerSemicontinuous
  have h0 : (0 : StrongDual ℝ ℝ) ∈
      frechetSubdiff (fun y : ℝ ↦ ((|y| : ℝ) : EReal) + ((y ^ 2 : ℝ) : EReal)) 0 := by
    refine ⟨by simp, by simp, fun ε hε ↦ Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩⟩
    intro y _
    simp only [abs_zero, EReal.coe_zero, EReal.toReal_zero,
      zero_apply, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 : 0 ≤ ε * ‖y‖ := mul_nonneg hε.le (norm_nonneg y)
    have h2 : 0 ≤ |y| + y ^ 2 := add_nonneg (abs_nonneg y) (sq_nonneg y)
    linarith
  exact frechetSubdiff_fuzzy_sum_finiteDimensional hφ₁ hφ₂
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) h0

/-- Weak-star limiting subdifferential sum and chain rules on `ℝ`. -/
example (f : ℝ → ℝ) (hf : IsLocallyLipschitzAt f 0) :
    weakStarLimitingSubdiff (fun x ↦ (f x : EReal) + ((x ^ 2 : ℝ) : EReal)) 0 ⊆
      weakStarLimitingSubdiff (fun x ↦ (f x : EReal)) 0 +
        weakStarLimitingSubdiff (fun x ↦ ((x ^ 2 : ℝ) : EReal)) 0 :=
  weakStarLimitingSubdiff_add_subset hf
    (EReal.continuous_coe_iff.mpr (continuous_pow 2)).lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _)

/-- Weak-star limiting chain rule applied to `g = id` on `ℝ`. -/
example {φ : ℝ → EReal} (hφ_lsc : LowerSemicontinuous φ) (hφ_bot : ∀ y, φ y ≠ ⊥) (x₀ : ℝ) :
    weakStarLimitingSubdiff (fun x ↦ φ (id x)) x₀ ⊆
      (fun η : StrongDual ℝ ℝ ↦ η.comp (ContinuousLinearMap.id ℝ ℝ)) ''
        weakStarLimitingSubdiff φ (id x₀) :=
  weakStarLimitingSubdiff_comp_subset (ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt
    Function.surjective_id hφ_lsc hφ_bot

/-- Normal-cone intersection rule under a metric error bound on closed subsets of `ℝ`. -/
example {C₁ C₂ : Set ℝ} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {x₀ : ℝ} (hx₀ : x₀ ∈ C₁ ∩ C₂)
    (hEB : ∃ r > 0, ∃ κ > 0, ∀ x ∈ Metric.ball x₀ r,
      Metric.infDist x (C₁ ∩ C₂) ≤ κ * (Metric.infDist x C₁ + Metric.infDist x C₂)) :
    weakStarLimitingNormalCone (C₁ ∩ C₂) x₀ ⊆
      weakStarLimitingNormalCone C₁ x₀ + weakStarLimitingNormalCone C₂ x₀ :=
  weakStarLimitingNormalCone_inter_subset_of_errorBound hC₁ hC₂ hx₀ hEB

end FuzzyAndWeakStarTests

section BanachAumannAndFilippovTests

private def unitIntervalMap (_ : Unit) : Set ℝ := Set.Icc (0 : ℝ) 1

private lemma unitIntervalMap_closed (ω : Unit) : IsClosed (unitIntervalMap ω) :=
  isClosed_Icc

private lemma unitIntervalMap_ne (ω : Unit) : (unitIntervalMap ω).Nonempty :=
  ⟨0, left_mem_Icc.mpr zero_le_one⟩

private lemma unitIntervalMap_meas : IsEffrosMeasurable unitIntervalMap := by
  intro U _
  by_cases h : (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty
  · simp [unitIntervalMap, h]
  · simp [unitIntervalMap, h]

private lemma unitIntervalMap_bdd :
    IsIntegrablyBounded (Measure.dirac (0 : Unit)) unitIntervalMap := by
  refine (isIntegrablyBounded_iff_exists_integrable_bound unitIntervalMap_meas).mpr ?_
  refine ⟨fun _ ↦ 1, integrable_const 1, Eventually.of_forall fun _ x hx ↦ ?_⟩
  rw [unitIntervalMap, mem_Icc] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

/-- Support-function interchange and closed support characterization for `unitIntervalMap`. -/
example (ξ : StrongDual ℝ ℝ) (y : ℝ) :
    sSup ((fun z ↦ ξ z) '' aumannIntegral (Measure.dirac (0 : Unit)) unitIntervalMap) =
        ∫ ω, sSup ((fun x ↦ ξ x) '' unitIntervalMap ω) ∂Measure.dirac (0 : Unit) ∧
      (y ∈ closure (aumannIntegral (Measure.dirac (0 : Unit)) unitIntervalMap) ↔
        ∀ η : StrongDual ℝ ℝ,
          η y ≤ ∫ ω, sSup ((fun x ↦ η x) '' unitIntervalMap ω) ∂Measure.dirac (0 : Unit)) := by
  refine ⟨(aumannIntegral_support_eq_integral_iSup unitIntervalMap_closed unitIntervalMap_ne
      unitIntervalMap_meas unitIntervalMap_bdd ξ).2, ?_⟩
  exact mem_closure_aumannIntegral_iff_support (Eventually.of_forall fun _ ↦ convex_Icc 0 1)
    unitIntervalMap_closed unitIntervalMap_ne unitIntervalMap_meas unitIntervalMap_bdd y

/-- Filippov measurable selection (both compact-contained and σ-compact versions). -/
example :
    ∃ u : Unit → ℝ, Measurable u ∧ ∀ ω, u ω ∈ unitIntervalMap ω ∧ (u ω) ^ 2 = (1 / 4 : ℝ) := by
  refine filippov_measurable_selection (X := ℝ) (Y := ℝ)
    unitIntervalMap_closed unitIntervalMap_ne unitIntervalMap_meas
    (f := fun _ x ↦ x ^ 2) (fun _ ↦ measurable_const) (fun _ ↦ continuous_pow 2)
    (y := fun _ ↦ (1 / 4 : ℝ)) measurable_const ?_
  intro _
  refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, by norm_num⟩

example :
    ∃ u : Unit → ℝ, Measurable u ∧ ∀ ω, u ω ∈ unitIntervalMap ω ∧ (u ω) ^ 2 = (1 / 4 : ℝ) := by
  refine filippov_measurable_selection_of_compact (X := ℝ) (Y := ℝ)
    unitIntervalMap_closed unitIntervalMap_ne unitIntervalMap_meas isCompact_Icc
    (fun _ ↦ Subset.rfl) (f := fun _ x ↦ x ^ 2) (fun _ ↦ measurable_const)
    (fun _ ↦ continuous_pow 2) (y := fun _ ↦ (1 / 4 : ℝ)) measurable_const ?_
  intro _
  refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, by norm_num⟩

end BanachAumannAndFilippovTests
