/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import OptimizationDynamics.Foundations.Probability.Kernel.Feller
import OptimizationDynamics.Meta.Provenance

/-! # Kernel couplings and contraction of actual Markov laws

An original joint transition with the prescribed marginal rows propagates actual
couplings. A one-step expected-distance contraction then contracts the existing
Wasserstein-1 cost for every actual marginal iterate. No optimal coupling or
gluing theorem is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- An original joint transition preserves the required marginal transitions,
also when the two coordinates follow different kernels. -/
theorem IsCoupling.comp_kernel {π : Measure (S × T)} {μ : Measure S} {ν : Measure T}
    (hπ : IsCoupling π μ ν) (K : Kernel S S) (L : Kernel T T)
    (C : Kernel (S × T) (S × T))
    (hC : ∀ p, IsCoupling (C p) (K p.1) (L p.2)) :
    IsCoupling (C ∘ₘ π) (K ∘ₘ μ) (L ∘ₘ ν) := by
  have hfst : C.map Prod.fst = K.comap Prod.fst measurable_fst := by
    ext1 p
    rw [Kernel.map_apply _ measurable_fst, Kernel.comap_apply]
    exact (hC p).map_fst
  have hsnd : C.map Prod.snd = L.comap Prod.snd measurable_snd := by
    ext1 p
    rw [Kernel.map_apply _ measurable_snd, Kernel.comap_apply]
    exact (hC p).map_snd
  constructor
  · rw [Measure.map_comp _ _ measurable_fst, hfst,
      ← Kernel.comp_deterministic_eq_comap K measurable_fst, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map measurable_fst, hπ.map_fst]
  · rw [Measure.map_comp _ _ measurable_snd, hsnd,
      ← Kernel.comp_deterministic_eq_comap L measurable_snd, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map measurable_snd, hπ.map_snd]

/-- Actual joint-law iterates couple the actual marginal-law iterates. -/
theorem IsCoupling.iterate_probabilityPush (K : Kernel S S) [IsMarkovKernel K]
    (L : Kernel T T) [IsMarkovKernel L] (C : Kernel (S × T) (S × T)) [IsMarkovKernel C]
    (hC : ∀ p, IsCoupling (C p) (K p.1) (L p.2))
    {π : ProbabilityMeasure (S × T)} {μ : ProbabilityMeasure S} {ν : ProbabilityMeasure T}
    (hπ : IsCoupling (π : Measure (S × T)) (μ : Measure S) (ν : Measure T)) (n : ℕ) :
    IsCoupling ((Kernel.probabilityPush C)^[n] π : Measure (S × T))
      ((Kernel.probabilityPush K)^[n] μ : Measure S)
      ((Kernel.probabilityPush L)^[n] ν : Measure T) := by
  induction n with
  | zero => exact hπ
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact ih.comp_kernel K L C hC

namespace Kernel

variable [PseudoMetricSpace S] [SecondCountableTopology S] [OpensMeasurableSpace S]
  (K : Kernel S S) [IsMarkovKernel K] (C : Kernel (S × S) (S × S)) [IsMarkovKernel C]

/-- A one-step distance bound for the original joint rows bounds the cost of
the actual next joint law. -/
theorem lintegral_edist_probabilityPush_le (q : ℝ≥0)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (π : ProbabilityMeasure (S × S)) :
    ∫⁻ z, edist z.1 z.2 ∂(probabilityPush C π : Measure (S × S)) ≤
      q * ∫⁻ p, edist p.1 p.2 ∂(π : Measure (S × S)) := by
  have hm : Measurable (fun p : S × S ↦ edist p.1 p.2) := by fun_prop
  change ∫⁻ z, edist z.1 z.2 ∂(π : Measure (S × S)).bind C ≤ _
  rw [Measure.lintegral_bind C.aemeasurable hm.aemeasurable]
  exact (lintegral_mono hD).trans_eq (lintegral_const_mul _ hm)

/-- **Wasserstein contraction by a kernel coupling.** A one-step contraction of
the original joint rows contracts the existing Wasserstein-1 cost of actual next
laws. No optimal transport plan is assumed. -/
@[main_result, folklore]
theorem coupling_wasserstein_contraction
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ ν : ProbabilityMeasure S) :
    wassersteinOneEDist (probabilityPush K μ : Measure S) (probabilityPush K ν : Measure S) ≤
      q * wassersteinOneEDist (μ : Measure S) (ν : Measure S) := by
  have hb (π : Measure (S × S)) (hπ : IsCoupling π (μ : Measure S) (ν : Measure S)) :
      wassersteinOneEDist (probabilityPush K μ : Measure S) (probabilityPush K ν : Measure S) ≤
        q * ∫⁻ p, edist p.1 p.2 ∂π := by
    have := hπ.isProbabilityMeasure
    exact (wassersteinOneEDist_le_lintegral (hπ.comp_kernel K K C hC)).trans
      (lintegral_edist_probabilityPush_le C q hD π.toProbabilityMeasure)
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using hb ((μ : Measure S).prod (ν : Measure S)) (isCoupling_prod _ _)
  conv_rhs =>
    rw [wassersteinOneEDist, ENNReal.mul_iInf_of_ne (by exact_mod_cast hq) ENNReal.coe_ne_top]
  refine le_iInf fun π ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hq) ENNReal.coe_ne_top]
  exact le_iInf (hb π)

/-- The actual marginal-law iterates contract at the original joint-row rate. -/
theorem coupling_wasserstein_iterate_bound
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ ν : ProbabilityMeasure S) (n : ℕ) :
    wassersteinOneEDist ((probabilityPush K)^[n] μ : Measure S)
      ((probabilityPush K)^[n] ν : Measure S) ≤
      (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (ν : Measure S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    calc
      _ ≤ q * wassersteinOneEDist ((probabilityPush K)^[n] μ : Measure S)
          ((probabilityPush K)^[n] ν : Measure S) :=
        coupling_wasserstein_contraction K C hC q hD _ _
      _ ≤ q * ((q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (ν : Measure S)) := by
        gcongr
      _ = _ := by rw [pow_succ, mul_assoc, mul_left_comm (q : ℝ≥0∞)]

end Kernel

end ProbabilityTheory
