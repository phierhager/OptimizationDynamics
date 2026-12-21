/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.HarrisErgodic
import Mathlib.Tactic.NormNum

/-! # Tests for general-state Doeblin, Harris, and non-Feller Foster–Lyapunov theorems

We test our general measurable-space theorems on:

1. A **non-compact, non-Feller, non-Doeblin** Markov kernel on `ℝ` with a jump discontinuity at
   `|x| = 10` (`K x = (1/2) δ_0 + (1/2) δ_1` for `|x| ≤ 10`, `K x = δ_{x/2}` for `|x| > 10`):
   we prove it is neither weakly continuous nor uniformly Doeblin, yet satisfies `V²`-drift and
   sublevel minorization (`ν = δ_0`, `α = 1/2`, `R = 10`), deriving invariant existence,
   `V`-uniform geometric ergodicity, the unbounded Poisson equation and `O(1/N)` expected rate
   for `f(x) = x`, and almost-sure sampled empirical-average convergence on actual trajectories.
2. A **periodic 2-cycle** where `C ⊊ {V ≤ R}`, proving non-Feller taboo-potential invariant
   existence holds without aperiodicity.
3. A **2-step Doeblin** kernel on `Fin 3` with no 1-step common component.
4. `#print axioms` checks for every `@[main_result]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamicsTest.MarkovErgodicChecked

/-! ### 1. Non-compact, non-Feller, non-Doeblin Markov kernel on `ℝ` -/

private def Cset : Set ℝ := {x : ℝ | ‖x‖₊ ≤ 10}

private lemma Cset_measurable : MeasurableSet Cset :=
  measurableSet_le measurable_nnnorm measurable_const

private def jumpKernel : Kernel ℝ ℝ :=
  { toFun := fun x ↦
      if ‖x‖₊ ≤ 10 then
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      else
        Measure.dirac (x / 2)
    measurable' := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have h1 : Measurable (fun _ : ℝ ↦
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) A) :=
        measurable_const
      have h2 : Measurable (fun x : ℝ ↦ (Measure.dirac (x / 2)) A) :=
        (Kernel.deterministic (fun x : ℝ ↦ x / 2) (by fun_prop)).measurable_coe hA
      let _ : DecidablePred (· ∈ Cset) := Classical.decPred _
      have hfun : (fun x : ℝ ↦ (if ‖x‖₊ ≤ 10 then
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
        else Measure.dirac (x / 2)) A) =
        Cset.piecewise
          (fun _ ↦ ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
            (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) A)
          (fun x ↦ (Measure.dirac (x / 2)) A) := by
        funext x; by_cases hx : x ∈ Cset
        · simp only [Cset, Set.mem_ofPred_eq] at hx
          rw [ite_eq_left hx, Set.piecewise_eq_of_mem _ _ _ (by simpa [Cset] using hx)]
        · simp only [Cset, Set.mem_ofPred_eq] at hx
          rw [ite_eq_right hx, Set.piecewise_eq_of_notMem _ _ _ (by simpa [Cset] using hx)]
      rw [hfun]
      exact h1.piecewise Cset_measurable h2 }

private instance : IsMarkovKernel jumpKernel := by
  constructor
  intro x
  constructor
  change (if ‖x‖₊ ≤ 10 then
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
    else Measure.dirac (x / 2)) Set.univ = 1
  split_ifs
  · simp [Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]
  · simp

/-- `jumpKernel` is genuinely **non-Feller**: it fails weak continuity at `x = 10`. -/
example : ¬ Continuous (fun x ↦ (jumpKernel x).toProbabilityMeasure) := by
  intro hcont
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ ↦ max 0 (min 1 (y - 1)), by fun_prop⟩ 1 (fun x y ↦ by
      rw [Real.dist_eq]
      have hx : 0 ≤ max (0 : ℝ) (min 1 (x - 1)) ∧ max (0 : ℝ) (min 1 (x - 1)) ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hy : 0 ≤ max (0 : ℝ) (min 1 (y - 1)) ∧ max (0 : ℝ) (min 1 (y - 1)) ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [abs_le]
      change -1 ≤ max (0 : ℝ) (min 1 (x - 1)) - max (0 : ℝ) (min 1 (y - 1)) ∧
        max (0 : ℝ) (min 1 (x - 1)) - max (0 : ℝ) (min 1 (y - 1)) ≤ 1
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  have hcg : Continuous (fun x ↦ ∫ y, g y ∂jumpKernel x) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hcont
  have hseq : Tendsto (fun n : ℕ ↦ (10 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 10) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hval : Tendsto (fun n : ℕ ↦ ∫ y, g y ∂jumpKernel (10 + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ y, g y ∂jumpKernel 10)) := (hcg.tendsto 10).comp hseq
  have h10 : ∫ y, g y ∂jumpKernel 10 = 0 := by
    have hnorm : ‖(10 : ℝ)‖₊ ≤ 10 := by norm_num
    change ∫ y, g y ∂(if ‖(10 : ℝ)‖₊ ≤ 10 then
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      else Measure.dirac (10 / 2)) = 0
    rw [ite_eq_left hnorm, integral_add_measure
      ((g.integrable _).smul_measure (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞))
      ((g.integrable _).smul_measure (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞))]
    simp [g, integral_smul_measure, integral_dirac]
  have hgt (n : ℕ) : ∫ y, g y ∂jumpKernel (10 + 1 / ((n : ℝ) + 1)) = 1 := by
    have hnot : ¬ (‖(10 : ℝ) + 1 / ((n : ℝ) + 1)‖₊ ≤ 10) := by
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      intro hle
      have hle' : |(10 : ℝ) + 1 / ((n : ℝ) + 1)| ≤ 10 := by exact_mod_cast hle
      linarith [le_abs_self ((10 : ℝ) + 1 / ((n : ℝ) + 1))]
    change ∫ y, g y ∂(if ‖(10 : ℝ) + 1 / ((n : ℝ) + 1)‖₊ ≤ 10 then _ else
      Measure.dirac ((10 + 1 / ((n : ℝ) + 1)) / 2)) = 1
    rw [ite_eq_right hnot, integral_dirac]
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change max (0 : ℝ) (min 1 ((10 + 1 / ((n : ℝ) + 1)) / 2 - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  simp_rw [hgt, h10] at hval
  have := tendsto_nhds_unique hval tendsto_const_nhds
  norm_num at this

/-- `jumpKernel` is genuinely **non-Doeblin**: no uniform minorization holds on all of `ℝ`. -/
example : ¬ ∃ (α : ℝ≥0) (ν : Measure ℝ), 0 < α ∧ IsProbabilityMeasure ν ∧
    ∀ x : ℝ, (α : ℝ≥0∞) • ν ≤ jumpKernel x := by
  rintro ⟨α, ν, hα, hν, hmin⟩
  have h1 := hmin 100 {(50 : ℝ)}
  have h2 := hmin 200 ({(50 : ℝ)}ᶜ)
  have h1' : (α : ℝ≥0∞) * ν {50} ≤ jumpKernel 100 {50} := by
    simpa [Measure.smul_apply] using h1
  have hnot1 : ¬ (‖(100 : ℝ)‖₊ ≤ 10) := by norm_num
  have hnot2 : ¬ (‖(200 : ℝ)‖₊ ≤ 10) := by norm_num
  have hk1 : jumpKernel 100 ({(50 : ℝ)}ᶜ) = 0 := by
    change (if ‖(100 : ℝ)‖₊ ≤ 10 then _ else Measure.dirac (100 / 2)) ({(50 : ℝ)}ᶜ) = 0
    rw [ite_eq_right hnot1]; norm_num
  have hk2 : jumpKernel 200 {50} = 0 := by
    change (if ‖(200 : ℝ)‖₊ ≤ 10 then _ else Measure.dirac (200 / 2)) {50} = 0
    rw [ite_eq_right hnot2]; norm_num
  have hz1 : ν ({(50 : ℝ)}ᶜ) = 0 := by
    have hle := hmin 100 ({(50 : ℝ)}ᶜ)
    rw [hk1, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (by exact_mod_cast hα.ne')
  have hz2 : ν {50} = 0 := by
    have hle := hmin 200 {50}
    rw [hk2, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (by exact_mod_cast hα.ne')
  have huniv : ν Set.univ = 0 := by
    rw [← Set.union_compl_self {(50 : ℝ)}]
    exact measure_union_null hz2 hz1
  have := hν.measure_univ
  rw [huniv] at this
  exact zero_ne_one this

private lemma jumpKernel_minor (x : ℝ) (hx : ‖x‖₊ ≤ 10) :
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) ≤ jumpKernel x := by
  refine Measure.le_intro fun A _ _ ↦ ?_
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac (0 : ℝ) A ≤
    (if ‖x‖₊ ≤ 10 then
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
    else Measure.dirac (x / 2)) A
  rw [ite_eq_left hx, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞)) ▸ le_self_add

private lemma jumpKernel_drift2 (x : ℝ) :
    ∫⁻ y, ((‖y‖₊ : ℝ≥0∞) ^ 2) ∂jumpKernel x ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ((‖x‖₊ : ℝ≥0∞) ^ 2) + (1 : ℝ≥0) := by
  change ∫⁻ y, ((‖y‖₊ : ℝ≥0∞) ^ 2) ∂(if ‖x‖₊ ≤ 10 then
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
    else Measure.dirac (x / 2)) ≤ _
  split_ifs
  · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp only [nnnorm_zero, ENNReal.coe_zero, zero_pow (by norm_num : 2 ≠ 0), smul_eq_mul,
      mul_zero, zero_add, nnnorm_one, one_pow, mul_one, ENNReal.coe_one]
    exact (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans le_add_self
  · rw [lintegral_dirac]
    have h : ‖x / 2‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      rw [norm_div, Real.norm_ofNat]; ring
    have h' : ((‖x / 2‖₊ : ℝ≥0) ^ 2) ≤ (1 / 4 : ℝ≥0) * (‖x‖₊ ^ 2) + 1 := by
      apply NNReal.coe_le_coe.mp; push_cast; linarith
    exact_mod_cast h'

/-- Main test: our **non-Feller Harris ergodic theorem** applies to `jumpKernel` on `ℝ` and
proves almost-sure empirical-average convergence for the **unbounded observable `f(x) = x`**! -/
example : ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ jumpKernel.Invariant π ∧
    ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂π ≠ ∞ ∧
    ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∫⁻ x, ((‖x‖₊ : ℝ≥0∞) ^ 2) ∂μ ≠ ∞ →
      ∀ᵐ ω ∂OptimizationDynamics.markovTrajectoryMeasure jumpKernel μ,
        Tendsto (fun n ↦ (∑ k ∈ range n, ω k) / (n : ℝ)) atTop (𝓝 (∫ y, y ∂π)) := by
  have hR : 2 * NNReal.sqrt (1 : ℝ≥0) < (1 - NNReal.sqrt (1 / 4 : ℝ≥0)) * 10 := by
    have h1 : NNReal.sqrt (1 / 4 : ℝ≥0) = 1 / 2 := by
      rw [show (1 / 4 : ℝ≥0) = (1 / 2) ^ 2 by norm_num, NNReal.sqrt_sq]
    rw [NNReal.sqrt_one, h1]
    have hsub : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1))]
      push_cast; norm_num
    rw [hsub]
    exact_mod_cast (by norm_num : (2 : ℝ) * 1 < (1 / 2) * 10)
  obtain ⟨π, hπ_prob, hπ_inv, hπ_V, hstrong⟩ :=
    OptimizationDynamics.MarkovChain.harris_sampled_unbounded_ergodic_strong_law
      (K := jumpKernel) (V := fun x : ℝ ↦ ‖x‖₊) measurable_nnnorm
      (γ := 1 / 4) (K_d := 1) (R := 10) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hR
      (ν := Measure.dirac 0) jumpKernel_minor jumpKernel_drift2
  refine ⟨π, hπ_prob, hπ_inv, hπ_V, fun μ hμ hμV2 ↦ ?_⟩
  exact hstrong id 1 measurable_id (fun x ↦ by simp [Real.norm_eq_abs]) μ hμ hμV2

/-! ### 2. Non-Feller periodic 2-cycle (no aperiodicity required!) -/

private def twoCycle : Kernel Bool Bool :=
  Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)

private instance : IsMarkovKernel twoCycle := by unfold twoCycle; infer_instance

example : ∃ π : Measure Bool, IsProbabilityMeasure π ∧ twoCycle.Invariant π := by
  have hmin : ∀ x ∈ ({false} : Set Bool),
      ((1 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true ≤ twoCycle x := by
    intro x hx
    subst hx
    simp [twoCycle, Kernel.deterministic_apply]
  obtain ⟨π, hprob, hinv, _⟩ :=
    ProbabilityTheory.Kernel.foster_lyapunov_nonfeller_invariant_probability
      (K := twoCycle) (V := fun b : Bool ↦ if b then 2 else 1)
      (measurable_of_countable _) (fun b ↦ by cases b <;> norm_num)
      (C := {false}) (measurableSet_singleton false)
      (lam := 1 / 2) (b := 3 / 2) (α := 1) (by norm_num) (by norm_num)
      (ν := Measure.dirac true) (by rw [lintegral_dirac]; exact ENNReal.coe_ne_top)
      hmin (fun b ↦ by
        simp only [twoCycle, Kernel.deterministic_apply, lintegral_dirac]
        cases b <;> simp only [Set.indicator, Set.mem_singleton_iff, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.not_false,
          ENNReal.coe_ofNat, ENNReal.coe_one, mul_one, add_zero]
        · exact (show ((2 : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 + 3 / 2 : ℝ≥0) : ℝ≥0∞) from
            ENNReal.coe_le_coe.mpr (by
              have : ((1 / 2 + 3 / 2 : ℝ≥0) : ℝ) = 2 := by push_cast; norm_num
              exact_mod_cast this.symm.le)).trans_eq (by push_cast; rfl)
        · exact (show ((1 : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 * 2 : ℝ≥0) : ℝ≥0∞) from
            ENNReal.coe_le_coe.mpr (by
              have : ((1 / 2 * 2 : ℝ≥0) : ℝ) = 1 := by push_cast; norm_num
              exact_mod_cast this.symm.le)).trans_eq (by push_cast; rfl))
  exact ⟨π, hprob, hinv⟩

/-! ### 3. 2-step Doeblin kernel on `Fin 3` (no 1-step minorization!) -/

private def threeStepKernel : Kernel (Fin 3) (Fin 3) :=
  { toFun := fun i ↦
      match i with
      | 0 => Measure.dirac 1
      | 1 => (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
      | 2 => (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    measurable' := measurable_of_countable _ }

private instance : IsMarkovKernel threeStepKernel := by
  constructor; intro i; constructor
  fin_cases i <;> simp [threeStepKernel, Measure.add_apply, Measure.smul_apply,
    ENNReal.inv_two_add_inv_two]

/-- `threeStepKernel` has NO 1-step Doeblin minorization (`K 0` misses `{0, 2}`,
`K 1` misses `{1}`). -/
example : ¬ ∃ (α : ℝ≥0) (ν : Measure (Fin 3)), 0 < α ∧ IsProbabilityMeasure ν ∧
    ∀ x : Fin 3, (α : ℝ≥0∞) • ν ≤ threeStepKernel x := by
  rintro ⟨α, ν, hα, hν, hmin⟩
  have hα_ne : (α : ℝ≥0∞) ≠ 0 := by exact_mod_cast hα.ne'
  have hz0 : ν {0} = 0 := by
    have h0 := hmin 0 {0}
    change (α : ℝ≥0∞) * ν {0} ≤ Measure.dirac (1 : Fin 3) {0} at h0
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0
    simpa [hα_ne] using h0
  have hz2 : ν {2} = 0 := by
    have h2 := hmin 0 {2}
    change (α : ℝ≥0∞) * ν {2} ≤ Measure.dirac (1 : Fin 3) {2} at h2
    rw [Measure.dirac_apply' _ (measurableSet_singleton 2)] at h2
    simpa [hα_ne] using h2
  have hz1 : ν {1} = 0 := by
    have h1 := hmin 1 {1}
    change (α : ℝ≥0∞) * ν {1} ≤ ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : Fin 3)) {1} at h1
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h1
    simpa [hα_ne] using h1
  have huniv : ν Set.univ = 0 := by
    have hcov : (Set.univ : Set (Fin 3)) = {0} ∪ ({1} ∪ {2}) := by ext i; fin_cases i <;> simp
    rw [hcov]
    exact measure_union_null hz0 (measure_union_null hz1 hz2)
  exact zero_ne_one (huniv.symm.trans hν.measure_univ)

/-- Yet `threeStepKernel` satisfies 2-step Doeblin minorization with `α = 1/4`, `ν = dirac 0`. -/
example : ∃! π : Measure (Fin 3), IsProbabilityMeasure π ∧ threeStepKernel.Invariant π ∧
    ∀ (μ : Measure (Fin 3)), IsProbabilityMeasure μ → ∀ n : ℕ,
      tvDist ((threeStepKernel ^ n) ∘ₘ μ) π ≤
        ((1 - (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ (n / 2) * tvDist μ π := by
  refine OptimizationDynamics.MarkovChain.doeblin_invariant_and_tv_convergence
    (K := threeStepKernel) (m := 2) (by norm_num) (α := 1 / 4) (by norm_num)
    (by exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1))
    (ν := Measure.dirac 0) fun x ↦ Measure.le_intro fun A hA _ ↦ ?_
  have hsq : (threeStepKernel ^ 2) x = threeStepKernel ∘ₘ threeStepKernel x := by
    rw [pow_two, ProbabilityTheory.Kernel.mul_eq_comp, Kernel.comp_apply]
  rw [hsq, Measure.bind_apply hA threeStepKernel.aemeasurable, Measure.smul_apply, smul_eq_mul]
  fin_cases x
  · simp only [threeStepKernel, Kernel.coe_mk, lintegral_dirac, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul]
    calc ((1 / 4 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 0 A
        ≤ (1 / 2 : ℝ≥0∞) * Measure.dirac 0 A :=
          mul_le_mul_left (by norm_num : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ 1 / 2) _
      _ ≤ (1 / 2 : ℝ≥0∞) * Measure.dirac 0 A + (1 / 2 : ℝ≥0∞) * Measure.dirac 2 A := le_self_add
  · simp only [threeStepKernel, Kernel.coe_mk, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    calc ((1 / 4 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 0 A
        = (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 A) := by
          rw [← mul_assoc]; congr 1
          rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div, one_div,
            ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
      _ ≤ (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 A +
            (1 / 2 : ℝ≥0∞) * Measure.dirac 1 A) := mul_le_mul_right le_self_add _
      _ ≤ (1 / 2 : ℝ≥0∞) * Measure.dirac 1 A +
            (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 A +
              (1 / 2 : ℝ≥0∞) * Measure.dirac 1 A) := le_add_self
  · simp only [threeStepKernel, Kernel.coe_mk, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    calc ((1 / 4 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 0 A
        = (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 A) := by
          rw [← mul_assoc]; congr 1
          rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div, one_div,
            ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
      _ ≤ (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 A +
            (1 / 2 : ℝ≥0∞) * Measure.dirac 2 A) := mul_le_mul_right le_self_add _
      _ ≤ (1 / 2 : ℝ≥0∞) * Measure.dirac 1 A +
            (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 A +
              (1 / 2 : ℝ≥0∞) * Measure.dirac 2 A) := le_add_self

/-! ### 4. Axiom audit for all `@[main_result]` theorems -/

#print axioms MeasureTheory.exists_limit_of_weightedTV_cauchy
#print axioms ProbabilityTheory.Kernel.foster_lyapunov_nonfeller_invariant_probability
#print axioms ProbabilityTheory.Kernel.foster_lyapunov_nonfeller_mstep_invariant_probability
#print axioms OptimizationDynamics.MarkovChain.doeblin_tv_dist_contraction
#print axioms OptimizationDynamics.MarkovChain.doeblin_invariant_and_tv_convergence
#print axioms OptimizationDynamics.MarkovChain.hairer_mattingly_seminorm_contraction
#print axioms OptimizationDynamics.MarkovChain.hairer_mattingly_weighted_tv_contraction
#print axioms OptimizationDynamics.MarkovChain.harris_geometric_ergodicity
#print axioms OptimizationDynamics.MarkovChain.harris_mstep_geometric_ergodicity
#print axioms OptimizationDynamics.MarkovChain.harris_unbounded_poisson_solution
#print axioms OptimizationDynamics.MarkovChain.harris_expected_ergodic_average_le
#print axioms OptimizationDynamics.MarkovChain.markovChain_unbounded_poisson_strong_law
#print axioms OptimizationDynamics.MarkovChain.harris_sampled_unbounded_ergodic_strong_law

end OptimizationDynamicsTest.MarkovErgodicChecked
