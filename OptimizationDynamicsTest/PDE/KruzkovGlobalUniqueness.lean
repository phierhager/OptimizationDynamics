/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness

/-!
# Regression tests for global Kružkov contraction, uniqueness, and linear-advection solutions

Exercises `kruzkovEntropyFlux_linear`, `linear_advection_isKruzkovEntropySolution` on the
non-constant traveling wave `sin (x - c * t)`, `coneCutoff_eq_one_inside`,
`coneCutoff_eq_zero_outside`, `kruzkov_l1_contraction_and_uniqueness_uncond`, and
`kruzkov_global_l1_contraction_uncond`.
-/

open MeasureTheory Set Filter
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovGlobalUniquenessTests

/-- Non-constant traveling wave `u(t, x) = sin (x - 2 * t)` is a genuine
`IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 u` unconditionally! -/
example :
    IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 (fun t x ↦ Real.sin (x - 2 * t)) :=
  linear_advection_isKruzkovEntropySolution 2 (by norm_num) Real.continuous_sin

/-- Exact Kružkov entropy-flux identity `q(k, u) = -3 * |u - k|` for `f(u) = -3 * u`. -/
example (k u : ℝ) :
    kruzkovEntropyFlux (fun z ↦ -3 * z) k u = -3 * kruzkovEntropy k u :=
  kruzkovEntropyFlux_linear (-3) k u

/-- Exact backward characteristic cone bracket: `β = 1` inside, `β = 0` outside. -/
example :
    coneCutoff 0 1 2 3 (1 / 2) 1 5 = 1 ∧ coneCutoff 0 1 2 3 (1 / 2) 1 6 = 0 :=
  ⟨coneCutoff_eq_one_inside (by norm_num),
   coneCutoff_eq_zero_outside (by norm_num) (by norm_num)⟩

/-- Direct invocation of `kruzkov_global_l1_contraction_uncond` (zero `hkato`, `hG_cont`,
`hint_*`, or vacuous conjunct). -/
example
    {f : ℝ → ℝ} {T M L t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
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
    (hL : 0 ≤ L) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hinit_int : Integrable (fun x ↦ |u t₀ x - v t₀ x|) volume) :
    ∫ x : ℝ, |u t₁ x - v t₁ x| ≤ ∫ x : ℝ, |u t₀ x - v t₀ x| :=
  (kruzkov_global_l1_contraction_uncond hu hv hu_meas hv_meas hu_slice hv_slice hM
    hu_bd hv_bd hu_cont hv_cont hL ht0 ht01 ht1 hf hinit_int).1.2

end KruzkovGlobalUniquenessTests
