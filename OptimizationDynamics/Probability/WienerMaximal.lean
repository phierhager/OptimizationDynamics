/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Martingale.DoobL2
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.WienerItoProcess
import OptimizationDynamics.Probability.WienerMoments

/-! # Expected path maximum of the original Wiener integral

The actual continuous integral uses the original Wiener probability and natural
filtration. Its genuine path supremum, including the zero horizon, is in L2
and has expected square at most four times the original integrand energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal

namespace OptimizationDynamics

/-- **Original Wiener integral strong L2 maximal inequality.**
This differs from [mathfin2026calculus] by deriving genuine L2 membership of the
actual continuous integral's path supremum and its factor-four bound from the
original predictable class, using the proved scalar Doob inequality.
-/
@[main_result, cite mathfin2026calculus "CommonContinuous: original integral martingale"
  (relation := adapted)]
theorem wienerItoIntegralProcess_doob_l2 (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun ω ↦ ⨆ t : Set.Iic T, |wienerItoIntegralProcess T φ t ω|) 2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic T, |wienerItoIntegralProcess T φ t ω|) ^ 2 ∂wienerMeasure)
        ≤ 4 * ‖φ‖ ^ 2 := by
  have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
    ext t
    simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
  let : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
  have hc : ∀ᵐ ω ∂wienerMeasure,
      Continuous (fun (t : Set.Iic T) ↦ wienerItoIntegralProcess T φ t ω) := by
    filter_upwards [wienerItoIntegralProcess_continuousOn T φ] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t ↦ ⟨zero_le, t.property⟩)
  have h := (wienerItoIntegralProcess_martingale T φ).doob_l2_continuous
    (fun t ↦ wienerItoIntegralProcess_memLp T φ t.property) hc
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
    (wienerItoIntegralProcess_second_moment_le T φ (s := T) le_rfl) (by norm_num))⟩

end OptimizationDynamics
