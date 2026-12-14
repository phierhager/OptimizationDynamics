/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.SharpBarrier
public import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Dynamics.MobiusPricing.Barriers
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Sharpness of the Möbius pricing power rate

The Euclidean power family has an explicit classical lower barrier. Its
uniform size matches the exponent of the last-iterate upper bound.
-/

public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

variable {p α : ℝ}

/-- Matched algebraic last-iterate lower bound for the family of [bichler2026],
Theorem 1(iii). The statement is for the Euclidean member of the metric flow family. -/
@[main_result, cite bichler2026 "Theorem 1(iii), algebraic optimality" (relation := specializes),
  convergence (problem := mobiusPricing) (algorithm := mirrorFlow) (mode := lowerBound)
    (rate := "Ω(t^(-1/(p-1))) for p > 1 in Euclidean geometry")]
theorem mobiusPricing_rate_lower_bound (hp : 1 < p) (hαp : α * p = 1) {β : ℝ → ℝ → ℝ}
    (hβ : (familyGame hp hαp).IsMetricSolution (fun _ _ ↦ 1) (powerSharpInitial α
      (sharpFamilyK α)) β) :
    ∀ t : ℝ, 0 ≤ t → ∃ c ∈ Icc (0 : ℝ) 1,
      sharpFamilyK α * Real.exp (-sharpFamilyC α) * (1 + t) ^ (-1 / (p - 1)) ≤
        β t c - powerCostStationary α c := by
  obtain ⟨hWc, hWd, hρ, hslope, hWμ, hW0, hW1, hsub⟩ := powerFamily_barrier hp hαp
  have hl := hβ.lowerBarrier separableMetric_one
    (W := powerFamilyW α) (Wt := powerFamilyPsiT α) (Wc := powerFamilyWc α)
    (fun T _ ↦ hWc.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩)
    (fun t ht c hc ↦ (hWd t ht.le c hc).1) (fun t ht c hc ↦ (hWd t ht.le c hc).2)
    (fun t ht c hc ↦ (hWμ t ht.le c (Ico_subset_Icc_self hc)).1.trans
      (hWμ t ht.le c (Ico_subset_Icc_self hc)).2)
    (fun t ht c hc ↦ (mul_pos (powerFamily_alpha_pos hp hαp) (powerFamily_k_pos hp hαp)).trans_le
      (hslope t ht.le c hc))
    (fun t ht c hc ↦ by simpa [familyGame] using hsub t ht.le c hc)
    (fun c _ ↦ (hW0 c).le)
    (fun t _ ↦ by rw [hW1 t]; exact ((powerFamily_anchor hp hαp).2.2.1).ge)
  intro t ht
  obtain ⟨c, hc, hpeak⟩ := powerFamily_peak hp hαp ht
  refine ⟨c, Ico_subset_Icc_self hc, hpeak.trans ?_⟩
  have h := hl t ht c (Ico_subset_Icc_self hc)
  have hW : powerFamilyW α t c =
      powerCostStationary α c + powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c := rfl
  linarith

end OptimizationDynamics.Game.MobiusPricing
