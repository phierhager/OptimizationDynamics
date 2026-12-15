/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.LocalWeightedMinty
public import OptimizationDynamics.VI.LpMinty
import OptimizationDynamics.Meta.Provenance

/-!
# The local weighted Minty witness in every Lp pairing

A single continuous compactly supported witness gives a positive dual pairing
for every conjugate pair, including p = 1 and p = ∞.

Mathematical source: Bichler, Hierhager and Höhener,
Global Last-Iterate Convergence of Symmetric Gradient Play in Möbius Pricing Games,
local weighted Minty obstruction. Ported from the companion development.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter MeasureTheory intervalIntegral Metric
open scoped Topology

private theorem memLp_unit_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (p : ENNReal) : MemLp f p (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

/-- The positive integral contradicts the actual `L^p` dual pairing for every
conjugate pair, including both endpoints. The same profile works for all exponents. -/
@[main_result, original]
theorem LocalWeightedMintyWitness.positive_lp_pairing {A B b : ℝ → ℝ} {ω : ℝ × ℝ → ℝ}
    {ε : ℝ} (hw : LocalWeightedMintyWitness A B b ω ε) (hb : ContinuousOn b (Icc 0 1)) :
    let ν := volume.restrict (Icc (0 : ℝ) 1)
    ∃ β : ℝ → ℝ, ∀ {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      [ENNReal.HolderConjugate q p],
      ∃ (hβ : MemLp β p ν) (hb' : MemLp b p ν)
        (hF : MemLp (localWeightedField A B ω β) q ν),
        0 < mintyIntegralMap (hF.toLp _) (hβ.toLp β - hb'.toLp b) := by
  obtain ⟨β, _, _, _, _, _, _, _, _, _, hβcont, _, _, _, _, _, hF, hi⟩ := hw
  intro ν
  refine ⟨β, fun {p q} _ _ _ ↦ ?_⟩
  have hβ : MemLp β p ν := memLp_unit_of_continuousOn hβcont p
  have hb' : MemLp b p ν := memLp_unit_of_continuousOn hb p
  have hF' : MemLp (localWeightedField A B ω β) q ν := (hF q).mono_measure Measure.restrict_le_self
  refine ⟨hβ, hb', hF', ?_⟩
  rw [mintyIntegralMap_apply]
  have he : (∫ x, hF'.toLp _ x * (hβ.toLp β - hb'.toLp b) x ∂ν) =
      ∫ x, localWeightedField A B ω β x * (β x - b x) ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hF'.coeFn_toLp, hβ.coeFn_toLp, hb'.coeFn_toLp,
      Lp.coeFn_sub (hβ.toLp β) (hb'.toLp b)] with x hFx hβx hbx hsub
    rw [hFx, hsub]
    change localWeightedField A B ω β x * (hβ.toLp β x - hb'.toLp b x) = _
    rw [hβx, hbx]
  rw [he]
  change 0 < ∫ x in Icc (0 : ℝ) 1, localWeightedField A B ω β x * (β x - b x)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact hi

end OptimizationDynamics.Game.MobiusPricing
