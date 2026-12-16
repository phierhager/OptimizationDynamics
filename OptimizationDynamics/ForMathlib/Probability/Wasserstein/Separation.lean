/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.ForMathlib.Probability.Wasserstein.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import OptimizationDynamics.Meta.Provenance

/-!
# Separation by the existing extended Wasserstein-1 cost

Zero transport cost makes every bounded Lipschitz expectation agree by the
existing easy Kantorovich-Rubinstein inequality. Native Portmanteau and Hausdorff
uniqueness of weak probability limits then identify the measures. No first moment,
optimal plan, countability, completeness or standard Borel hypothesis is needed.
The real form additionally needs a finite extended cost.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]

/-- The existing extended W1 cost separates Borel probability measures on a
pseudo-extended metric space, without moment or optimal-plan hypotheses. -/
@[main_result, folklore]
theorem wassersteinOneEDist_eq_zero_iff : wassersteinOneEDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    let μ : ProbabilityMeasure X := ⟨p, inferInstance⟩
    let ν : ProbabilityMeasure X := ⟨q, inferInstance⟩
    have hlim : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) := by
      apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
      intro f hfbound hflip
      obtain ⟨L, hL⟩ := hflip
      let f' : BoundedContinuousFunction X ℝ :=
        { toFun := f, continuous_toFun := hL.continuous, map_bounded' := hfbound }
      have hKR := kantorovichRubinstein_lipschitzBound (μ := p) (ν := q) hL
        (f'.integrable p) (f'.integrable q)
      have hzero : edist (∫ x, f x ∂p) (∫ x, f x ∂q) = 0 := by
        apply le_antisymm
        · simpa only [h, mul_zero] using hKR
        · exact zero_le
      have hi := edist_eq_zero.mp hzero
      change Tendsto (fun _ : ℕ ↦ ∫ x, f x ∂p) atTop (𝓝 (∫ x, f x ∂q))
      have hc : Tendsto (fun _ : ℕ ↦ ∫ x, f x ∂p) atTop (𝓝 (∫ x, f x ∂p)) :=
        tendsto_const_nhds
      simpa only [hi] using hc
    have heq : μ = ν := tendsto_nhds_unique tendsto_const_nhds hlim
    exact congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X)) heq
  · rintro rfl
    exact wassersteinOneEDist_self p

/-- Real W1 separates probabilities when its extended cost is finite. -/
theorem wassersteinOneDist_eq_zero_iff (hfinite : wassersteinOneEDist p q ≠ ∞) :
    wassersteinOneDist p q = 0 ↔ p = q := by
  rw [wassersteinOneDist, ENNReal.toReal_eq_zero_iff, or_iff_left hfinite]
  exact wassersteinOneEDist_eq_zero_iff

end ProbabilityTheory

namespace ProbabilityTheory

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [MeasurableSingletonClass X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Transport to a Dirac probability has exactly the first-moment cost, including
infinite moments. The constant transport map attains it and every coupling has that cost. -/
@[main_result, folklore]
theorem wassersteinOneEDist_dirac_right (b : X) :
    wassersteinOneEDist μ (Measure.dirac b) = ∫⁻ x, edist x b ∂μ := by
  apply le_antisymm
  · have h := wassersteinOneEDist_map_le (μ := μ) (T := fun _ ↦ b) aemeasurable_const
    simpa only [Measure.map_const, measure_univ, one_smul] using h
  · refine le_wassersteinOneEDist fun π hπ ↦ ?_
    have hsnd : ∀ᵐ p ∂π, p.2 = b := by
      rw [ae_iff, show {p : X × X | ¬p.2 = b} = Prod.snd ⁻¹' {b}ᶜ from rfl,
        hπ.measure_preimage_snd (measurableSet_singleton b).compl]
      simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl]
    have hmap := lintegral_map (μ := π) (by fun_prop : Measurable (fun x : X ↦ edist x b))
      measurable_fst
    rw [hπ.map_fst] at hmap
    calc
      _ = ∫⁻ p, edist p.1 b ∂π := hmap
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂π := le_of_eq (lintegral_congr_ae (hsnd.mono fun p hp ↦ by
        change edist p.1 b = edist p.1 p.2
        rw [hp]))

/-- The actual constant-map coupling to a Dirac probability attains the existing
extended optimal cost, including infinite moments. -/
theorem isCoupling_optimal_dirac_right (b : X) :
    IsCoupling (μ.map (fun x ↦ (x, b))) μ (Measure.dirac b) ∧
      (∫⁻ p, edist p.1 p.2 ∂μ.map (fun x ↦ (x, b))) =
        wassersteinOneEDist μ (Measure.dirac b) := by
  have hc : IsCoupling (μ.map (fun x ↦ (x, b))) μ (Measure.dirac b) := by
    simpa only [Measure.map_const, measure_univ, one_smul] using
      isCoupling_map_prodMk μ (T := fun _ ↦ b) aemeasurable_const
  refine ⟨hc, le_antisymm ?_ (wassersteinOneEDist_le_lintegral hc)⟩
  exact (lintegral_map_le _ (aemeasurable_id.prodMk aemeasurable_const)).trans_eq
    (wassersteinOneEDist_dirac_right μ b).symm

end ProbabilityTheory
