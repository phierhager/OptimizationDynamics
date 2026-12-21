/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.HarrisConcentration
import Mathlib.Tactic.NormNum

/-! # Regression tests for general Harris-chain and Doeblin concentration (`4.18`) -/

open MeasureTheory ProbabilityTheory Finset OptimizationDynamics
open scoped ENNReal NNReal

namespace HarrisConcentrationCheckedTest

-- Constant Doeblin kernel on `ℝ`: `K(x, ·) = δ₀`.
private noncomputable def constZeroKernel : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac (0 : ℝ))

private instance : IsMarkovKernel constZeroKernel := by
  dsimp [constZeroKernel]; infer_instance

-- 1. Standard-Borel Doeblin Hoeffding concentration on `ℝ` (non-finite state space).
example :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ constZeroKernel.Invariant π ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (c : ℝ), 0 ≤ c → Measurable f → (∀ x, |f x| ≤ c) →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 ≤ ε →
        (markovTrajectoryMeasure constZeroKernel μ).real
            {ω : ℕ → ℝ | 2 * (C * c) / n + ε ≤ |(∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π|} ≤
          2 * Real.exp (-(n : ℝ) * ε ^ 2 / (8 * (C * c) ^ 2)) := by
  obtain ⟨π, hprob, hinv, -, C, hC, hbound⟩ :=
    markovChain_doeblin_hoeffding_concentration constZeroKernel (α := 1) (ν := Measure.dirac 0)
      zero_lt_one le_rfl (fun _ ↦ by simp [constZeroKernel])
  exact ⟨π, hprob, hinv, C, hC, hbound⟩

-- 2. Sharp time-uniform Freedman concentration on `ℝ`.
example :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ constZeroKernel.Invariant π ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (c : ℝ), 0 ≤ c → Measurable f → (∀ x, |f x| ≤ c) →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {v t : ℝ}, 0 ≤ v → 0 ≤ t →
        let g := Kernel.generalPoissonBias constZeroKernel π f
        let d := poissonDifference constZeroKernel g
        let P := markovTrajectoryMeasure constZeroKernel μ
        let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) := Filtration.piLE
        (∀ ω n, ∑ k ∈ range n, (f (ω k) - ∫ y, f y ∂π) =
          g (ω 0) - g (ω n) + ∑ k ∈ range n, d k ω) ∧
        P.real {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableVar P ℱ d N ω ≤ v} ≤
          2 * Real.exp (-t ^ 2 / (2 * (v + (2 * (C * c)) * t / 3))) :=
  markovChain_doeblin_freedman_sharp constZeroKernel (α := 1) (ν := Measure.dirac 0)
    zero_lt_one le_rfl (fun _ ↦ by simp [constZeroKernel])

-- 3. Discontinuous Harris chain on `ℝ` with unbounded `V(x) = |x|` (`f` unbounded).
private noncomputable def jumpKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x : ℝ ↦ if |x| ≤ 2 then 0 else x / 2)
    (Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      measurable_const (measurable_id.div_const 2))

private instance : IsMarkovKernel jumpKernel := by
  dsimp [jumpKernel]; infer_instance

private lemma jumpKernel_drift (x : ℝ) :
    ∫⁻ y, (Real.toNNReal |y| : ℝ≥0∞) ∂jumpKernel x ≤
      (1 / 2 : ℝ≥0) * (Real.toNNReal |x| : ℝ≥0∞) + (0 : ℝ≥0) := by
  rw [jumpKernel, Kernel.deterministic_apply, lintegral_dirac' _ (by fun_prop),
    ENNReal.coe_zero, add_zero]
  by_cases h : |x| ≤ 2
  · simp [h]
  · simp only [h, ite_false, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ≥0))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (abs_nonneg _)]
    push_cast; linarith

example :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ jumpKernel.Invariant π ∧
      ∫⁻ x, (Real.toNNReal |x| : ℝ≥0∞) ∂π ≤ ((0 / (1 - (1 / 2 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) ∧
      ∃ C : ℝ, 0 < C ∧ True := by
  obtain ⟨π, hprob, hinv, hmom, C, hC, -⟩ :=
    markovChain_harris_subexp_concentration jumpKernel (V := fun x : ℝ ↦ Real.toNNReal |x|)
      (by fun_prop) (γ := 1 / 2) (B := 0) (R := 2) (α := 1)
      (by norm_num) jumpKernel_drift (ν := Measure.dirac 0) zero_lt_one le_rfl (by norm_num)
      (fun x hx ↦ by
        have hle : |x| ≤ 2 := by
          have h1 : (Real.toNNReal |x| : ℝ) ≤ (2 : ℝ≥0) := by exact_mod_cast hx
          rw [Real.coe_toNNReal _ (abs_nonneg x)] at h1
          exact h1
        rw [jumpKernel, Kernel.deterministic_apply]
        simp [hle])
  exact ⟨π, hprob, hinv, hmom, C, hC, trivial⟩

#print axioms markovChain_doeblin_hoeffding_concentration
#print axioms markovChain_doeblin_freedman_sharp
#print axioms markovChain_harris_subexp_concentration
#print axioms markovChain_harris_self_normalized_bound
#print axioms markovChain_harris_vector_self_normalized_bound

end HarrisConcentrationCheckedTest
