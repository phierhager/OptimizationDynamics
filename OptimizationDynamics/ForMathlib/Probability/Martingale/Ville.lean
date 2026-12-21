/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping

/-! # Ville's inequality from native optional stopping

The native bounded hitting time, optional stopping theorem and integral bounds
control threshold crossing of an original nonnegative supermartingale. Native
continuity from below extends the same bound to all discrete times.
-/

@[expose] public section

open Filter ProbabilityTheory Set Topology

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}

/-- A finite-horizon Ville bound for the original nonnegative supermartingale,
derived from the actual native stopped value at its first threshold crossing. -/
theorem Supermartingale.ville_finite_horizon (hf : Supermartingale f ℱ μ)
    (hnonneg : ∀ n ω, 0 ≤ f n ω) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, a ≤ f n ω} ≤ (∫ ω, f 0 ω ∂μ) / a := by
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn f (Ici a) 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hf.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd (ω : Ω) : τ ω ≤ N := by
    change (↑(hittingBtwn f (Ici a) 0 N ω) : WithTop ℕ) ≤ ↑N
    exact WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hint : Integrable (stoppedValue f τ) μ :=
    integrable_stoppedValue ℕ hτ hf.integrable hbdd
  have hstop : (∫ ω, stoppedValue f τ ω ∂μ) ≤ ∫ ω, f 0 ω ∂μ := by
    have h := hf.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
      (fun _ ↦ bot_le) hbdd
    simpa only [stoppedValue_const, stoppedValue_neg, Pi.neg_apply, integral_neg,
      neg_le_neg_iff] using h
  have hE : MeasurableSet {ω | ∃ n ≤ N, a ≤ f n ω} := by
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : n ≤ N
    · have hmn : MeasurableSet {ω | a ≤ f n ω} :=
        measurableSet_le measurable_const ((hf.stronglyMeasurable n).mono (ℱ.le n)).measurable
      simpa only [hn, true_and] using hmn
    · simp [hn]
  have hhit (ω : Ω) (hω : ∃ n ≤ N, a ≤ f n ω) : a ≤ stoppedValue f τ ω := by
    obtain ⟨n, hn, hω⟩ := hω
    exact stoppedValue_hittingBtwn_mem ⟨n, ⟨Nat.zero_le n, hn⟩, hω⟩
  have hbound : a * μ.real {ω | ∃ n ≤ N, a ≤ f n ω} ≤ ∫ ω, f 0 ω ∂μ :=
    (setIntegral_ge_of_const_le_real hE (measure_ne_top _ _) hhit hint.integrableOn).trans
      ((setIntegral_le_integral hint (.of_forall fun ω ↦ hnonneg _ ω)).trans hstop)
  exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hbound)

/-- **Ville's inequality.** The original nonnegative supermartingale crosses any
positive threshold at any discrete time with probability at most its initial
expectation divided by that threshold. -/
@[main_result, folklore]
theorem Supermartingale.ville_inequality (hf : Supermartingale f ℱ μ)
    (hnonneg : ∀ n ω, 0 ≤ f n ω) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ n, a ≤ f n ω} ≤ (∫ ω, f 0 ω ∂μ) / a := by
  let E (N : ℕ) : Set Ω := {ω | ∃ n ≤ N, a ≤ f n ω}
  have hmono : Monotone E := fun _ _ hNM _ ⟨n, hn, hω⟩ ↦ ⟨n, hn.trans hNM, hω⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ N, E N))).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)
  have hUnion : (⋃ N, E N) = {ω | ∃ n, a ≤ f n ω} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq]
    exact ⟨fun ⟨_N, n, _hn, hω⟩ ↦ ⟨n, hω⟩, fun ⟨n, hω⟩ ↦ ⟨n, n, le_rfl, hω⟩⟩
  have h := le_of_tendsto hlim (.of_forall fun N ↦ hf.ville_finite_horizon hnonneg ha N)
  simpa only [Function.comp_def, hUnion, measureReal_def] using h

end MeasureTheory
