/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete

/-!
# Regression tests for complete unconditional Kružkov doubled inequality and uniqueness

Exercises `hasDerivAt_timeCutoff_disjoint`, `kruzkov_doubled_mollified_complete`,
`kruzkov_kato_inequality_complete`, and `kruzkov_l1_contraction_and_uniqueness_complete`.
-/

open MeasureTheory Set Filter
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovTheoremCompleteTests

/-- Exact disjoint-support derivative of `timeCutoff (1 / 2) 1 4`:
positive at `t = 5 / 4`, zero at `t = 2`, negative at `t = 15 / 4`. -/
example :
    HasDerivAt (timeCutoff (1 / 2) 1 4) (-smoothRampDeriv (1 / 2) (1 / 4)) (5 / 4) ∧
    HasDerivAt (timeCutoff (1 / 2) 1 4) 0 2 ∧
    HasDerivAt (timeCutoff (1 / 2) 1 4) (smoothRampDeriv (1 / 2) (1 / 4)) (15 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hasDerivAt_timeCutoff_disjoint (η := 1 / 2) (t₀ := 1) (t₁ := 4) (t := 5 / 4)
      (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [ite_eq_left (by norm_num : (5 / 4 : ℝ) ∈ Set.Icc 1 (1 + 1 / 2))]; norm_num
  · have h := hasDerivAt_timeCutoff_disjoint (η := 1 / 2) (t₀ := 1) (t₁ := 4) (t := 2)
      (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ∈ Set.Icc 1 (1 + 1 / 2)),
      ite_eq_right (by norm_num : ¬ (2 : ℝ) ∈ Set.Icc (4 - 1 / 2) 4)]
  · have h := hasDerivAt_timeCutoff_disjoint (η := 1 / 2) (t₀ := 1) (t₁ := 4) (t := 15 / 4)
      (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [ite_eq_right (by norm_num : ¬ (15 / 4 : ℝ) ∈ Set.Icc 1 (1 + 1 / 2)),
      ite_eq_left (by norm_num : (15 / 4 : ℝ) ∈ Set.Icc (4 - 1 / 2) 4)]; norm_num

/-- Unconditional type-signature smoke test for `kruzkov_l1_contraction_and_uniqueness_complete`
(verifying zero `hkato`, `hflux_drop`, `hG_cont`, or `hint_*` hypotheses). -/
example
    {f : ℝ → ℝ} {T M L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |u t x - u s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |v t x - v s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| :=
  (kruzkov_l1_contraction_and_uniqueness_complete hu hv hu_meas hv_meas hu_slice hv_slice hM
    hu_bd hv_bd hu_cont hv_cont hL hR ht0 ht01 ht1 hf).1

end KruzkovTheoremCompleteTests
