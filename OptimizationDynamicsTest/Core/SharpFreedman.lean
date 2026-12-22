/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Martingale.SharpFreedman
import OptimizationDynamics.Foundations.Probability.Martingale.SubexpBernstein

/-! # Regressions for sharp one-sided Freedman, Bennett, and unbounded sub-exponential Bernstein -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset OptimizationDynamics
open scoped NNReal

namespace OptimizationDynamicsTest.SharpFreedman

-- Elementary sharp constants sanity checks.
example : freedmanPhi 0 = 1 / 2 := by simp [freedmanPhi]

example : freedmanPhi 1 ≤ 3 / 4 := by
  have h := freedmanPhi_le_bernstein (c := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : bennettH 0 = 0 := by simp [bennettH]

-- Sharp one-sided Freedman with zero increments handles v = 0, M = 0, and arbitrary t ≥ 0.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M v t : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ ∑ _k ∈ range N, (0 : ℝ) ∧
        predictableVar μ ℱ (fun _ _ ↦ (0 : ℝ)) N ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) :=
  one_sided_freedman_sharp (μ := μ) (ℱ := ℱ) (d := fun _ _ ↦ (0 : ℝ))
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ MemLp.zero)
    (fun n ↦ by
      change μ[(0 : Ω → ℝ) | ℱ n] =ᵐ[μ] 0
      simpa only [condExp_zero] using (Filter.EventuallyEq.rfl : (0 : Ω → ℝ) =ᵐ[μ] 0))
    hM (fun _ ↦ .of_forall fun _ ↦ hM) hv ht

-- Sharp Bennett–Freedman bound applies to arbitrary one-sided bounded L² martingale differences.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ)
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hL2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    {M v t : ℝ} (hM : 0 < M) (hup : ∀ n, ∀ᵐ ω ∂μ, d n ω ≤ M)
    (hv : 0 < v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ≤
      Real.exp (-(v / M ^ 2) * bennettH (M * t / v)) :=
  one_sided_bennett_freedman hd hL2 hc hM hup hv ht

-- Unbounded conditional sub-exponential Freedman bound with zero variance proxies and b ≥ 0.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {b v t : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ ∑ _k ∈ range N, (0 : ℝ) ∧
        predictableSum (fun _ _ ↦ (0 : ℝ)) N ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + b * t))) :=
  conditional_subexp_freedman (μ := μ) (ℱ := ℱ)
    (d := fun _ _ ↦ (0 : ℝ)) (W := fun _ _ ↦ (0 : ℝ))
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ measurable_const)
    (fun _ _ ↦ le_rfl)
    hb
    (fun n lam _ _ ↦ ⟨integrable_const _, by
      have hc := condExp_const (μ := μ) (ℱ.le n) (1 : ℝ)
      filter_upwards with ω
      simp [hc]⟩)
    hv ht

end OptimizationDynamicsTest.SharpFreedman
