/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.GeneralPoisson

/-! # Regressions for general-state non-Feller invariant laws and Poisson equations

Tests exercise:
1. A **discontinuous, non-Feller** Markov kernel on `ℝ`:
   - for `|x| ≤ 2`, jump to `dirac 0` (Doeblin minorization on `C = {|x| ≤ 2}`),
   - for `|x| > 2`, contract toward `0` via `dirac (x / 2)`.
   This kernel is discontinuous at `|x| = 2` (so Feller / Krylov–Bogoliubov theorems do not apply),
   yet satisfies `∫⁻ |y| d(K x) ≤ (1/2) |x| + 0` and `(1 : ℝ≥0∞) • dirac 0 ≤ K x` on `{|x| ≤ 2}`.
   We obtain the globally unique invariant law `π = dirac 0`, finite moment, and the centered
   unbounded `V`-norm Poisson solution `g(x) = generalPoissonBias K (dirac 0) |·|` for `f(x) = |x|`,
   together with uniqueness up to additive constants among all linearly bounded solutions.
2. A **Doeblin** constant kernel `Kernel.const ℝ ν` on `ℝ` for an arbitrary probability measure `ν`
   and any measurable observable `f : ℝ → ℝ` with `|f x| ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralInvariantPoisson

section NonFellerReal

/-- A genuinely discontinuous (non-Feller) Markov kernel on `ℝ`: reset to `0` on `{|x| ≤ 2}`
and halve `x` outside `{|x| ≤ 2}`. -/
noncomputable def nonFellerStep (x : ℝ) : ℝ :=
  if |x| ≤ 2 then 0 else x / 2

theorem measurable_nonFellerStep : Measurable nonFellerStep :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_const (measurable_id.div_const 2)

noncomputable def nonFellerKernel : Kernel ℝ ℝ :=
  Kernel.deterministic nonFellerStep measurable_nonFellerStep

instance : IsMarkovKernel nonFellerKernel := by
  unfold nonFellerKernel; infer_instance

/-- The kernel `nonFellerKernel` is NOT weakly continuous at `x = 2` (its jump from `0` to `1⁺`),
yet satisfies a geometric Foster–Lyapunov drift with `γ = 1/2, B = 0` and minorization on
`{|x| ≤ 2}` with `α = 1, ν = dirac 0`. -/
theorem nonFeller_invariant_is_dirac_zero :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ nonFellerKernel.Invariant π ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → nonFellerKernel.Invariant π' → π' = π) ∧
      π = Measure.dirac 0 := by
  let V : ℝ → ℝ≥0 := fun x ↦ ⟨|x|, abs_nonneg x⟩
  have hV : Measurable V := Measurable.subtype_mk measurable_norm
  have hD : ∀ x : ℝ, ∫⁻ y, (V y : ℝ≥0∞) ∂nonFellerKernel x ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (V x : ℝ≥0∞) + (0 : ℝ≥0) := by
    intro x
    rw [nonFellerKernel, Kernel.deterministic_apply, lintegral_dirac' _ hV.coe_nnreal_ennreal]
    simp only [ENNReal.coe_zero, add_zero]
    by_cases hx : |x| ≤ 2
    · have h0 : V (nonFellerStep x) = 0 := by
        apply NNReal.coe_eq_zero.mp
        change |nonFellerStep x| = 0
        simp [nonFellerStep, hx]
      rw [h0]
      exact zero_le
    · have habs : |x / 2| = (1 / 2 : ℝ) * |x| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      have hle : V (nonFellerStep x) ≤ (1 / 2 : ℝ≥0) * V x := by
        apply NNReal.coe_le_coe.mp
        change |nonFellerStep x| ≤ (1 / 2 : ℝ) * |x|
        simp [nonFellerStep, hx, habs]
      exact_mod_cast hle
  have hminor : ∀ x : ℝ, V x ≤ (2 : ℝ≥0) →
      ((1 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 ≤ nonFellerKernel x := by
    intro x hx
    have hx' : |x| ≤ 2 := by exact_mod_cast hx
    rw [nonFellerKernel, Kernel.deterministic_apply]
    simp [nonFellerStep, hx']
  obtain ⟨π, hprob, hinv, _, huniq, _⟩ :=
    Kernel.exists_unique_invariant_of_drift_minorization nonFellerKernel hV
      (γ := 1 / 2) (B := 0) (R := 2) (α := 1) (by norm_num) hD (ν := Measure.dirac 0)
      (by norm_num) le_rfl (by norm_num) hminor
  have hdirac_inv : nonFellerKernel.Invariant (Measure.dirac 0) := by
    rw [Kernel.Invariant]
    ext A hA
    rw [Measure.bind_apply hA nonFellerKernel.aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe nonFellerKernel hA),
      nonFellerKernel, Kernel.deterministic_apply]
    simp [nonFellerStep]
  exact ⟨π, hprob, hinv, huniq, (huniq (Measure.dirac 0) inferInstance hdirac_inv).symm⟩

/-- Unbounded `V`-norm Poisson solution for the discontinuous non-Feller kernel on `ℝ`
with the unbounded observable `f(x) = |x|`. -/
theorem nonFeller_unbounded_poisson_exists_unique :
    ∃ g : ℝ → ℝ, Measurable g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C * (1 + |x|)) ∧
      (∫ x, g x ∂Measure.dirac (0 : ℝ) = 0) ∧
      (∀ x : ℝ, g x - ∫ y, g y ∂nonFellerKernel x = |x|) ∧
      (∀ h : ℝ → ℝ, Measurable h →
        (∃ c' : ℝ, 0 ≤ c' ∧ ∀ x : ℝ, |h x| ≤ c' * (1 + |x|)) →
        (∀ x : ℝ, h x - ∫ y, h y ∂nonFellerKernel x = |x|) →
        ∀ x : ℝ, h x = g x + h 0) := by
  let V : ℝ → ℝ≥0 := fun x ↦ ⟨|x|, abs_nonneg x⟩
  have hV : Measurable V := Measurable.subtype_mk measurable_norm
  have hD : ∀ x : ℝ, ∫⁻ y, (V y : ℝ≥0∞) ∂nonFellerKernel x ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (V x : ℝ≥0∞) + (0 : ℝ≥0) := by
    intro x
    rw [nonFellerKernel, Kernel.deterministic_apply, lintegral_dirac' _ hV.coe_nnreal_ennreal]
    simp only [ENNReal.coe_zero, add_zero]
    by_cases hx : |x| ≤ 2
    · have h0 : V (nonFellerStep x) = 0 := by
        apply NNReal.coe_eq_zero.mp
        change |nonFellerStep x| = 0
        simp [nonFellerStep, hx]
      rw [h0]
      exact zero_le
    · have habs : |x / 2| = (1 / 2 : ℝ) * |x| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      have hle : V (nonFellerStep x) ≤ (1 / 2 : ℝ≥0) * V x := by
        apply NNReal.coe_le_coe.mp
        change |nonFellerStep x| ≤ (1 / 2 : ℝ) * |x|
        simp [nonFellerStep, hx, habs]
      exact_mod_cast hle
  have hminor : ∀ x : ℝ, V x ≤ (2 : ℝ≥0) →
      ((1 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 ≤ nonFellerKernel x := by
    intro x hx
    have hx' : |x| ≤ 2 := by exact_mod_cast hx
    rw [nonFellerKernel, Kernel.deterministic_apply]
    simp [nonFellerStep, hx']
  obtain ⟨π, hprob, hinv, _, huniq, C, hC, hsol⟩ :=
    Kernel.exists_unique_poisson_of_drift_minorization nonFellerKernel hV
      (γ := 1 / 2) (B := 0) (R := 2) (α := 1) (by norm_num) hD (ν := Measure.dirac 0)
      (by norm_num) le_rfl (by norm_num) hminor
  have hdirac_inv : nonFellerKernel.Invariant (Measure.dirac 0) := by
    rw [Kernel.Invariant]
    ext A hA
    rw [Measure.bind_apply hA nonFellerKernel.aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe nonFellerKernel hA),
      nonFellerKernel, Kernel.deterministic_apply]
    simp [nonFellerStep]
  have hπ_eq : π = Measure.dirac 0 := (huniq (Measure.dirac 0) inferInstance hdirac_inv).symm
  rw [hπ_eq] at hsol
  have hV_coe (x : ℝ) : (V x : ℝ) = |x| := rfl
  obtain ⟨hgm, hbd, hcent, heq, hu⟩ := hsol (fun x ↦ |x|) 1 zero_le_one measurable_norm
    (fun x ↦ by rw [hV_coe, abs_of_nonneg (abs_nonneg x), one_mul]; linarith)
  refine ⟨Kernel.generalPoissonBias nonFellerKernel (Measure.dirac 0) (fun x ↦ |x|), hgm,
    ⟨C, hC.le, fun x ↦ by simpa only [mul_one, hV_coe] using hbd x⟩, hcent,
    fun x ↦ by simpa [integral_dirac' _ _ measurable_norm.stronglyMeasurable] using heq x,
    fun h hm ⟨c', hc', hhbd⟩ hheq x ↦ ?_⟩
  have hres := hu h hm ⟨c', hc', fun y ↦ by simpa only [hV_coe] using hhbd y⟩
    (fun y ↦ by simpa [integral_dirac' _ _ measurable_norm.stronglyMeasurable] using hheq y) x
  simpa [integral_dirac' _ _ hm.stronglyMeasurable] using hres

end NonFellerReal

section DoeblinReal

/-- Uniform Doeblin minorization on `ℝ`: constant kernel with any probability measure `ν`
has a unique invariant probability `ν` and bounded unique centered Poisson solutions. -/
theorem doeblin_const_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hfm : Measurable f) (hf : ∀ x : ℝ, |f x| ≤ 1) :
    let K : Kernel ℝ ℝ := Kernel.const ℝ ν
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x : ℝ, g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂ν) ∧
      ∫ x, g x ∂ν = 0 := by
  intro K
  obtain ⟨π, hprob, hinv, huniq, C, hC, hsol⟩ :=
    Kernel.exists_unique_poisson_of_doeblin K (α := 1) (ν := ν) (by norm_num) le_rfl
      (fun x ↦ by simp [K, Kernel.const_apply])
  have hν_inv : K.Invariant ν := by
    rw [Kernel.Invariant]
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable]
    simp [K, Kernel.const_apply]
  have hπ_eq : π = ν := (huniq ν inferInstance hν_inv).symm
  rw [hπ_eq] at hsol
  obtain ⟨hgm, _, hcent, heq, _⟩ := hsol f 1 zero_le_one hfm hf
  exact ⟨Kernel.generalPoissonBias K ν f, hgm, heq, hcent⟩

end DoeblinReal

end OptimizationDynamicsTest.GeneralInvariantPoisson
