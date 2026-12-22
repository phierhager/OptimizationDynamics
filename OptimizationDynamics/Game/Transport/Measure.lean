/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Finite
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic

/-!
# Finite couplings as couplings of measures

The finite transport API (`OptimizationDynamics.Transport.IsCoupling`, weight matrices with
prescribed row and column sums) and the measure-theoretic one (`ProbabilityTheory.IsCoupling`,
measures with prescribed marginals) describe the same objects for finitely supported laws. A weight
matrix `π`
coupling the weight vectors `p` and `q` gives the measure `∑ a, ∑ b, π a b • δ (a, b)`, which
couples `∑ a, p a • δ a` and `∑ b, q b • δ b`. Consequently the Wasserstein-1 distance of two
finitely supported laws is at most the transport cost of every finite coupling for the ground cost
`dist`.

## Main definitions

* `OptimizationDynamics.Transport.weightMeasure p`: the measure `∑ a, p a • δ a` of a weight vector.

## Main results

* `OptimizationDynamics.Transport.IsCoupling.isCoupling_weightMeasure`: the bridge.
* `OptimizationDynamics.Transport.IsCoupling.wassersteinOneEDist_le`:
  `W₁ ≤ transportCost dist π`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OptimizationDynamics.Transport

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- The measure `∑ a, p a • δ a` of a (nonnegative) weight vector; negative weights are truncated
to `0`. -/
noncomputable def weightMeasure (p : α → ℝ) : Measure α :=
  ∑ a, ENNReal.ofReal (p a) • Measure.dirac a

theorem weightMeasure_apply (p : α → ℝ) {s : Set α} (hs : MeasurableSet s) :
    weightMeasure p s = ∑ a, s.indicator (fun a ↦ ENNReal.ofReal (p a)) a := by
  classical
  simp [weightMeasure, Measure.dirac_apply' _ hs, Set.indicator_apply]

variable {β : Type*} [Fintype β] [MeasurableSpace β]
  {p : α → ℝ} {q : β → ℝ} {π : α → β → ℝ}

/-- **Finite couplings are couplings of measures.** If the weight matrix `π` couples the weight
vectors `p` and `q`, the measure `∑ a, ∑ b, π a b • δ (a, b)` couples `∑ a, p a • δ a` and
`∑ b, q b • δ b`. -/
theorem IsCoupling.isCoupling_weightMeasure (h : IsCoupling p q π) :
    ProbabilityTheory.IsCoupling (weightMeasure fun x : α × β ↦ π x.1 x.2) (weightMeasure p)
      (weightMeasure q) := by
  classical
  refine ⟨Measure.ext fun s hs ↦ ?_, Measure.ext fun s hs ↦ ?_⟩
  · rw [Measure.map_apply measurable_fst hs, weightMeasure_apply _ (measurable_fst hs),
      weightMeasure_apply _ hs, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ s
    · simp only [Set.indicator_apply, Set.mem_preimage, ha, ite_true]
      rw [← h.2.1 a, ENNReal.ofReal_sum_of_nonneg fun b _ ↦ h.1 a b]
    · simp [ha]
  · rw [Measure.map_apply measurable_snd hs, weightMeasure_apply _ (measurable_snd hs),
      weightMeasure_apply _ hs, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ s
    · simp only [Set.indicator_apply, Set.mem_preimage, hb, ite_true]
      rw [← h.2.2 b, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ h.1 a b]
    · simp [hb]

/-- **Finite transport costs bound the Wasserstein distance.** If `π` couples the weight vectors
`p` and `q` on a finite metric space, then `W₁(∑ p a δ a, ∑ q a δ a)` is at most the transport cost
of `π` for the ground cost `dist`. -/
theorem IsCoupling.wassersteinOneEDist_le {γ : Type*} [Fintype γ] [MetricSpace γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {p q : γ → ℝ} {π : γ → γ → ℝ}
    (h : IsCoupling p q π) :
    wassersteinOneEDist (weightMeasure p) (weightMeasure q) ≤
      ENNReal.ofReal (transportCost (fun a b ↦ dist a b) π) := by
  refine (wassersteinOneEDist_le_lintegral h.isCoupling_weightMeasure).trans_eq ?_
  rw [weightMeasure, lintegral_finsetSum_measure, transportCost,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ sum_nonneg fun b _ ↦
      mul_nonneg (h.1 a b) dist_nonneg, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (h.1 a b) dist_nonneg]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (h.1 a b), edist_dist,
    smul_eq_mul]

end OptimizationDynamics.Transport
