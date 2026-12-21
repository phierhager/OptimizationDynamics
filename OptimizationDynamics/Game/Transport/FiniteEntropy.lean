/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.FiniteMeasure
public import OptimizationDynamics.Geometry.Simplex.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Exact native finite relative entropy

The native measure-theoretic KL divergence agrees with the existing real finite
relative entropy when the reference law has positive atoms. The actual density
is obtained by reweighting the original finite measure; native Radon–Nikodym
uniqueness identifies it. Finite integration then reduces native KL to the
existing scalar KL-function identity. Zero competing atoms are included.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory OptimizationDynamics Finset
open scoped ENNReal
namespace OptimizationDynamics.Transport

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Native KL of the existing finite weighted Dirac measures equals the existing
real relative entropy. Reference weights are strictly positive; competing
probabilities may have zero atoms. Native absolute continuity, density and
Radon–Nikodym identities are derived. -/
@[folklore]
theorem klDiv_weightMeasure {p q : A → ℝ} (hp : p ∈ positiveSimplex A) (hq : q ∈ simplex A) :
    klDiv (Transport.weightMeasure q) (Transport.weightMeasure p) =
      ENNReal.ofReal (relativeEntropy q p) := by
  classical
  let := Transport.isProbabilityMeasure_weightMeasure hq
  let := Transport.isProbabilityMeasure_weightMeasure (positiveSimplex_subset_simplex hp)
  let d (a : A) := ENNReal.ofReal (q a / p a)
  have hd : Measurable d := measurable_of_countable d
  have hw : (Transport.weightMeasure p).withDensity d = Transport.weightMeasure q := by
    simp only [Transport.weightMeasure, ← Measure.sum_fintype, withDensity_sum,
      withDensity_smul_measure, dirac_withDensity, smul_smul]
    congr 1
    funext a
    congr 1
    change ENNReal.ofReal (p a) * ENNReal.ofReal (q a / p a) = ENNReal.ofReal (q a)
    rw [← ENNReal.ofReal_mul (hp.1 a).le]
    congr 1
    field_simp [(hp.1 a).ne']
  have hac : Transport.weightMeasure q ≪ Transport.weightMeasure p := by
    rw [← hw]
    exact withDensity_absolutelyContinuous _ _
  have hrn := Measure.rnDeriv_withDensity (Transport.weightMeasure p) hd
  rw [hw] at hrn
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hac, Integrable.of_finite⟩]
  congr 1
  calc
    (∫ a, klFun (((Transport.weightMeasure q).rnDeriv (Transport.weightMeasure p) a).toReal)
        ∂Transport.weightMeasure p) =
        ∫ a, klFun (q a / p a) ∂Transport.weightMeasure p := by
      apply integral_congr_ae
      filter_upwards [hrn] with a ha
      rw [ha]
      dsimp [d]
      rw [ENNReal.toReal_ofReal (div_nonneg (hq.1 a) (hp.1 a).le)]
    _ = ∑ a, p a * klFun (q a / p a) := by
      rw [Transport.integral_eq_atomWeights]
      simp only [Transport.atomWeights, Transport.weightMeasure_real_singleton p
        (fun a ↦ (hp.1 a).le)]
    _ = relativeEntropy q p := (relativeEntropy_eq_sum_klFun hq.1 hp.1
      (by rw [hq.2, hp.2])).symm

/-- **Exact native finite KL identification.** Native probability KL divergence
is the existing finite relative entropy of the actual singleton masses.
All reference atoms are positive; no density or integrability certificate is supplied. -/
@[main_result, folklore]
theorem klDiv_eq_relativeEntropy {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hP : ∀ x, 0 < atomWeights P x) :
    klDiv Q P = ENNReal.ofReal (relativeEntropy (atomWeights Q) (atomWeights P)) := by
  have h := klDiv_weightMeasure
    ⟨hP, (atomWeights_mem_simplex P).2⟩ (atomWeights_mem_simplex Q)
  simpa only [weightMeasure_atomWeights] using h

end OptimizationDynamics.Transport
