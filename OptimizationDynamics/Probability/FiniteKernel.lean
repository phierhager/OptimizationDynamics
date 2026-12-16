/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteControlledProcess
public import OptimizationDynamics.Probability.ControlledProcess
import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite probability vectors as mathlib measures and kernels

This is the bridge between the finite real-valued decision-process API and the measurable
controlled-process API. No new measure or kernel definition is introduced: simplex vectors
are converted to mathlib's `PMF`, and finite transition rows become ordinary Markov kernels.
The integral identity ensures that finite Bellman expectations agree with Bochner integrals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S]

/-- A real probability vector as a mathlib probability mass function. -/
noncomputable def toPMF {p : S → ℝ} (hp : p ∈ simplex S) : PMF S :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (p s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hp.1 s), hp.2]
    simp)

@[simp] theorem toPMF_apply {p : S → ℝ} (hp : p ∈ simplex S) (s : S) :
    toPMF hp s = ENNReal.ofReal (p s) := rfl

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Finite expectations are exactly integrals against the associated probability measure. -/
theorem integral_toPMF {p : S → ℝ} (hp : p ∈ simplex S) (f : S → ℝ) :
    (∫ s, f s ∂(toPMF hp).toMeasure) = expectation p f := by
  rw [PMF.integral_eq_sum]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul, expectation]

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- Stochastic rows on a countable discrete source define a mathlib Markov kernel. -/
noncomputable def toKernel {K : T → S → ℝ} (hK : ∀ t, K t ∈ simplex S) : Kernel T S where
  toFun t := (toPMF (hK t)).toMeasure
  measurable' := measurable_of_countable _

instance {K : T → S → ℝ} (hK : ∀ t, K t ∈ simplex S) : IsMarkovKernel (toKernel hK) :=
  ⟨fun t ↦ by
    change IsProbabilityMeasure (toPMF (hK t)).toMeasure
    infer_instance⟩

theorem integral_toKernel {K : T → S → ℝ} (hK : ∀ t, K t ∈ simplex S) (t : T) (f : S → ℝ) :
    (∫ s, f s ∂toKernel hK t) = expectation (K t) f :=
  integral_toPMF (hK t) f

end OptimizationDynamics.FiniteProbability

namespace OptimizationDynamics.FiniteControlledProcess

variable {S A : Type*} [Fintype S] [Fintype A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A finite controlled process on discrete spaces is a measurable controlled Markov process. -/
noncomputable def toControlledMarkovProcess (P : FiniteControlledProcess S (fun _ ↦ A)) :
    ControlledMarkovProcess S A where
  transition := FiniteProbability.toKernel (fun sa : S × A ↦ P.transition_mem sa.1 sa.2)
  isMarkov_transition := inferInstance

theorem integral_toControlledMarkovProcess (P : FiniteControlledProcess S (fun _ ↦ A))
    (s : S) (a : A) (v : S → ℝ) :
    (∫ t, v t ∂P.toControlledMarkovProcess.transition (s, a)) =
      FiniteProbability.expectation (P.transition s a) v :=
  FiniteProbability.integral_toKernel _ (s, a) v

end OptimizationDynamics.FiniteControlledProcess
