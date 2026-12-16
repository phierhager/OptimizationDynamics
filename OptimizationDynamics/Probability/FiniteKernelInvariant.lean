/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module
public import OptimizationDynamics.Probability.FiniteKernel
public import OptimizationDynamics.Probability.FiniteInvariant
public import Mathlib.Probability.Kernel.Invariance

/-!
# Compatibility of finite invariance with mathlib kernels

Converting a finite probability mixture to a PMF agrees with PMF bind. The corresponding
measure bind also agrees exactly, so finite invariant vectors are invariant measures for the
associated mathlib Markov kernel. Invariant probabilities are constructed from finite rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace OptimizationDynamics.FiniteProbability
variable {S T : Type*} [Fintype S] [Fintype T]

/-- Finite mixture and PMF bind represent the same probability law. -/
theorem toPMF_mix {p : S → ℝ} {K : S → T → ℝ} (hp : p ∈ simplex S)
    (hK : ∀ s, K s ∈ simplex T) :
    toPMF (mix_mem_simplex hp hK) = (toPMF hp).bind (fun s ↦ toPMF (hK s)) := by
  ext t
  rw [PMF.bind_apply, tsum_fintype]
  simp only [toPMF_apply, mix]
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ mul_nonneg (hp.1 s) ((hK s).1 t))]
  exact sum_congr rfl fun s _ ↦ ENNReal.ofReal_mul (hp.1 s)

/-- Probability-vector conversion to PMFs is injective. -/
theorem toPMF_eq_toPMF_iff {p q : S → ℝ} (hp : p ∈ simplex S) (hq : q ∈ simplex S) :
    toPMF hp = toPMF hq ↔ p = q := by
  constructor
  · intro h
    funext s
    have hs := congrArg (fun m : PMF S ↦ (m s).toReal) h
    simpa only [toPMF_apply, ENNReal.toReal_ofReal (hp.1 s),
      ENNReal.toReal_ofReal (hq.1 s)] using hs
  · rintro rfl
    rfl

variable [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T]

/-- The measure push-forward by the converted kernel is the converted finite mixture. -/
theorem bind_toKernel {p : S → ℝ} {K : S → T → ℝ} (hp : p ∈ simplex S)
    (hK : ∀ s, K s ∈ simplex T) :
    (toPMF hp).toMeasure.bind (toKernel hK) = (toPMF (mix_mem_simplex hp hK)).toMeasure := by
  rw [toPMF_mix hp hK]
  apply Measure.ext
  intro B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_fintype,
    PMF.toMeasure_bind_apply _ _ _ hB, tsum_fintype]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toKernel, mul_comm]
  rfl

/-- Finite-vector invariance agrees with mathlib measure invariance. -/
theorem toKernel_invariant_iff {p : S → ℝ} {K : S → S → ℝ}
    (hp : p ∈ simplex S) (hK : ∀ s, K s ∈ simplex S) :
    (toKernel hK).Invariant (toPMF hp).toMeasure ↔ IsInvariant K p := by
  rw [Kernel.Invariant, bind_toKernel hp hK]
  constructor
  · intro h
    exact ⟨hp, (toPMF_eq_toPMF_iff _ _).1 (PMF.toMeasure_injective h)⟩
  · intro h
    exact congrArg PMF.toMeasure ((toPMF_eq_toPMF_iff _ _).2 h.2)

/-- The associated measurable finite Markov kernel has an invariant probability measure. -/
theorem exists_invariant_probability_measure [Nonempty S] {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ (toKernel hK).Invariant μ := by
  obtain ⟨p, hp⟩ := exists_invariant_distribution hK
  exact ⟨(toPMF hp.1).toMeasure, inferInstance, (toKernel_invariant_iff hp.1 hK).2 hp⟩

end OptimizationDynamics.FiniteProbability
