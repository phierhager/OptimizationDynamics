/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.HarrisWasserstein
import Mathlib.Tactic.NormNum

/-! # Regression tests for maximal couplings and nonproper/Harris Wasserstein mixing -/

open MeasureTheory ProbabilityTheory Filter Topology OptimizationDynamics
open scoped ENNReal NNReal

namespace CouplingMixingCheckedTest

-- 1. Maximal coupling attains exact TV distance `1/2` between point masses on `Bool`.
example :
    let μ : Measure Bool := Measure.dirac true
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    IsCoupling (maximalCoupling μ ν) μ ν ∧
    maximalCoupling μ ν {p : Bool × Bool | p.1 ≠ p.2} = tvEDist μ ν := by
  intro μ ν
  have : IsProbabilityMeasure ν := ⟨by simp only [ν, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩
  exact ⟨isCoupling_maximalCoupling μ ν,
    maximalCoupling_offdiag_eq_tvEDist μ ν (MeasurableSet.of_discrete)⟩

-- 2. Dobrushin contraction for a constant-law kernel on `ℝ` (`ρ = 0`).
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let K : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac (0 : ℝ))
    tvEDist (K ∘ₘ μ) (K ∘ₘ ν) = 0 := by
  intro K
  have h := dobrushin_tvEDist_comp_le K isClosed_diagonal.measurableSet (ρ := 0)
    (fun _ _ ↦ by simp [K, tvEDist_self]) μ ν
  simpa using h

-- 3. Nonproper / Hilbert-space random map contraction (`F(x, ξ) = (1/2) • x + ξ`).
example (ν : ProbabilityMeasure ℝ) (hb : ∫⁻ ξ : ℝ, edist ξ 0 ∂(ν : Measure ℝ) ≠ ⊤) :
    let F : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 + p.2
    let K := Kernel.randomMap ν F
    have hF : Measurable F := by fun_prop
    have : IsMarkovKernel K := Kernel.isMarkovKernel_randomMap ν hF
    ∃ π : ProbabilityMeasure ℝ,
      K ∘ₘ (π : Measure ℝ) = (π : Measure ℝ) ∧
      ∀ μ : ProbabilityMeasure ℝ, ∫⁻ x, edist x 0 ∂(μ : Measure ℝ) ≠ ⊤ →
        Tendsto (fun n ↦ (Kernel.probabilityPush K)^[n] μ) atTop (𝓝 π) := by
  intro F K hF _
  have hLip : ∀ ξ : ℝ, LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ F (x, ξ)) := fun ξ ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [F, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
        show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      norm_num
  obtain ⟨π, hinv, -, -, hmix⟩ := randomMap_nonproper_invariant_wasserstein_mixing ν hF
    (by norm_num : (1 / 2 : ℝ≥0) < 1) hLip 0 (by simpa [F] using hb)
  exact ⟨π, hinv, fun μ hμ ↦ (hmix μ hμ).2⟩

-- 4. Discontinuous non-Feller Harris chain on `ℝ`: jump to `0` if `|x| ≤ 2`, else `x / 2`.
private noncomputable def jumpKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x : ℝ ↦ if |x| ≤ 2 then 0 else x / 2)
    (Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      measurable_const (measurable_id.div_const 2))

private instance : IsMarkovKernel jumpKernel := by
  dsimp [jumpKernel]; infer_instance

private lemma jumpKernel_drift (x : ℝ) :
    ∫⁻ y, (Real.toNNReal |y| : ℝ≥0∞) ∂jumpKernel x ≤
      ENNReal.ofReal (1 / 2) * (Real.toNNReal |x| : ℝ≥0∞) + ENNReal.ofReal 0 := by
  rw [jumpKernel, Kernel.deterministic_apply, lintegral_dirac' _ (by fun_prop),
    ENNReal.ofReal_zero, add_zero]
  by_cases h : |x| ≤ 2
  · simp [h]
  · simp only [h, ite_false, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (abs_nonneg _)]
    linarith

example :
    ∃ (π : ProbabilityMeasure ℝ) (β : ℝ≥0) (ρ : ℝ),
      0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      jumpKernel ∘ₘ (π : Measure ℝ) = (π : Measure ℝ) ∧
      ∀ (μ : ProbabilityMeasure ℝ) (n : ℕ),
        hmWassersteinEDist (fun x : ℝ ↦ Real.toNNReal |x|) β
          ((Kernel.probabilityPush jumpKernel)^[n] μ : Measure ℝ) (π : Measure ℝ) ≤
        (ENNReal.ofReal ρ) ^ n *
          hmWassersteinEDist (fun x : ℝ ↦ Real.toNNReal |x|) β (μ : Measure ℝ) (π : Measure ℝ) := by
  obtain ⟨π, β, ρ, hβ, hρ0, hρ1, hinv, -, hmix⟩ :=
    harris_wasserstein_mixing (K := jumpKernel) isClosed_diagonal.measurableSet
      (V := fun x : ℝ ↦ Real.toNNReal |x|) (by fun_prop)
      (γ := 1 / 2) (B := 0) (R := 2) (α := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      jumpKernel_drift (Measure.dirac 0)
      (fun x hx A hA ↦ by
        have hle : |x| ≤ 2 := by
          have := Real.coe_toNNReal |x| (abs_nonneg x)
          linarith
        rw [jumpKernel, Kernel.deterministic_apply]
        simp [hle])
  exact ⟨π, β, ρ, hβ, hρ0, hρ1, hinv, hmix⟩

#print axioms tvEDist_le_coupling_offdiag
#print axioms maximalCoupling_offdiag_eq_tvEDist
#print axioms dobrushin_tvEDist_comp_le
#print axioms exists_measurable_optimal_coupling_kernel
#print axioms randomMap_nonproper_invariant_wasserstein_mixing
#print axioms harris_wasserstein_mixing

end CouplingMixingCheckedTest
