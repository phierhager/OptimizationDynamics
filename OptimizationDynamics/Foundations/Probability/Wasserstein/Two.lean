/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic

/-!
# Quadratic transport cost

The squared Wasserstein-2 cost is the infimum of quadratic displacement over
couplings. On probabilities with finite second moments, the independent
coupling yields a finite upper bound. General measure gluing is in the opt-in
`Wasserstein.Gluing` module, and the square-root triangle is in
`Wasserstein.TwoTriangle`. General optimal-plan attainment remains separate.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}

/-- The squared Wasserstein-2 cost, in extended nonnegative reals. -/
noncomputable def wassersteinTwoCost (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ p, edist p.1 p.2 ^ 2 ∂π

/-- A coupling yields an upper bound on the quadratic transport cost. -/
theorem wassersteinTwoCost_le_lintegral {π : Measure (X × X)} (hπ : IsCoupling π μ ν) :
    wassersteinTwoCost μ ν ≤ ∫⁻ p, edist p.1 p.2 ^ 2 ∂π := iInf₂_le π hπ

@[simp]
theorem wassersteinTwoCost_self (μ : Measure X) : wassersteinTwoCost μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have hdiag : AEMeasurable (fun x : X ↦ (x, x)) μ := aemeasurable_id.prodMk aemeasurable_id
  have h := wassersteinTwoCost_le_lintegral
    (isCoupling_map_prodMk μ (T := id) aemeasurable_id)
  have hzero : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(μ.map fun x : X ↦ (x, x))) ≤ 0 := by
    calc
      _ ≤ ∫⁻ x : X, edist x x ^ 2 ∂μ :=
        lintegral_map_le (fun p : X × X ↦ edist p.1 p.2 ^ 2) hdiag
      _ = 0 := by simp
  rw [Measure.map_id] at h
  exact h.trans hzero

/-- Quadratic transport cost is symmetric. -/
theorem wassersteinTwoCost_comm (μ ν : Measure X) :
    wassersteinTwoCost μ ν = wassersteinTwoCost ν μ := by
  suffices h : ∀ μ ν : Measure X, wassersteinTwoCost ν μ ≤ wassersteinTwoCost μ ν from
    le_antisymm (h ν μ) (h μ ν)
  intro μ ν
  refine le_iInf₂ fun π hπ ↦ (wassersteinTwoCost_le_lintegral hπ.map_swap).trans_eq ?_
  rw [show (Prod.swap : X × X → X × X) = MeasurableEquiv.prodComm from rfl, lintegral_map_equiv]
  refine lintegral_congr fun p ↦ ?_
  change edist p.2 p.1 ^ 2 = edist p.1 p.2 ^ 2
  rw [edist_comm p.2]

omit [MeasurableSpace X] in
/-- Squared point distance is bounded by twice the two squared distances to a basepoint. -/
theorem edist_sq_le_two_mul (x o y : X) :
    edist x y ^ 2 ≤ 2 * edist x o ^ 2 + 2 * edist y o ^ 2 := by
  simp only [edist_nndist, ← ENNReal.coe_pow, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
    ← ENNReal.coe_add, ENNReal.coe_le_coe]
  have h := pow_le_pow_left₀ (zero_le : 0 ≤ nndist x y)
    ((nndist_triangle x o y).trans_eq (by rw [nndist_comm o y])) 2
  refine h.trans ?_
  exact_mod_cast (show ((nndist x o : ℝ) + nndist y o) ^ 2 ≤
    2 * (nndist x o : ℝ) ^ 2 + 2 * (nndist y o : ℝ) ^ 2 by
      nlinarith only [sq_nonneg ((nndist x o : ℝ) - nndist y o)])

/-- Independent coupling gives a finite quadratic cost when both second moments are finite. -/
theorem wassersteinTwoCost_lt_top [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (o : X) (hμ : ∫⁻ x, edist x o ^ 2 ∂μ < ⊤)
    (hν : ∫⁻ y, edist y o ^ 2 ∂ν < ⊤) : wassersteinTwoCost μ ν < ⊤ := by
  let q := fun x ↦ 2 * edist x o ^ 2
  have hp : Measurable (fun x : X ↦ edist x o ^ 2) := by fun_prop
  have hq : Measurable q := measurable_const.mul hp
  have hmap := isCoupling_prod μ ν
  have hle : wassersteinTwoCost μ ν ≤ (∫⁻ x, q x ∂μ) + ∫⁻ y, q y ∂ν := by
    refine (wassersteinTwoCost_le_lintegral hmap).trans
      ((lintegral_mono (fun p : X × X ↦ edist_sq_le_two_mul p.1 o p.2)).trans_eq ?_)
    change (∫⁻ p, (q ∘ Prod.fst) p + (q ∘ Prod.snd) p ∂μ.prod ν) = _
    rw [lintegral_add_left (hq.comp measurable_fst)]
    simp only [Function.comp_apply, ← lintegral_map hq measurable_fst,
      ← lintegral_map hq measurable_snd, hmap.map_fst, hmap.map_snd]
  apply hle.trans_lt
  dsimp [q]
  rw [lintegral_const_mul _ hp, lintegral_const_mul _ hp]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hμ,
    ENNReal.mul_lt_top (by norm_num) hν⟩

/-- Probability measures of finite second moment about `o`. -/
def secondMomentProbabilities (o : X) : Set (Measure X) :=
  {μ | IsProbabilityMeasure μ ∧ ∫⁻ x, edist x o ^ 2 ∂μ < ⊤}

end ProbabilityTheory
