/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Two
import OptimizationDynamics.Foundations.Probability.Wasserstein.Gluing
import OptimizationDynamics.Foundations.Probability.Wasserstein.Separation
import OptimizationDynamics.Meta.Provenance

/-!
# Quadratic transport geometry from constructed couplings

The existing squared transport cost defines the extended W2 distance by taking
its square root. Native L2 Minkowski on the constructed joint measure and the
actual coupling infima give its triangle, without optimal plans or finite-cost
assumptions. Probability Lp comparison bounds W1 by W2 and proves separation.
Actual constant-map Dirac couplings attain exact second-moment costs. No coupling
or squared-cost infimum is redefined.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The extended W2 distance is the square root of the existing quadratic cost. -/
def wassersteinTwoEDist (μ ν : Measure X) : ℝ≥0∞ := wassersteinTwoCost μ ν ^ (1 / 2 : ℝ)

/-- The new extended distance uses exactly the original squared transport cost. -/
theorem wassersteinTwoEDist_eq_root_cost (μ ν : Measure X) :
    wassersteinTwoEDist μ ν = wassersteinTwoCost μ ν ^ (1 / 2 : ℝ) := rfl

/-- Every measure has zero extended W2 distance from itself. -/
@[simp]
theorem wassersteinTwoEDist_self (μ : Measure X) : wassersteinTwoEDist μ μ = 0 := by
  simp only [wassersteinTwoEDist, wassersteinTwoCost_self,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- The existing quadratic cost gives a symmetric extended W2 distance. -/
theorem wassersteinTwoEDist_comm (μ ν : Measure X) :
    wassersteinTwoEDist μ ν = wassersteinTwoEDist ν μ := by
  unfold wassersteinTwoEDist
  rw [wassersteinTwoCost_comm]

/-- The native L2 norm of point distances is exactly the square root of the
original quadratic displacement integral, including infinite values. -/
theorem eLpNorm_dist_two {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (Γ : Measure Ω) (f g : Ω → X)
    (hf : AEStronglyMeasurable (fun z ↦ dist (f z) (g z)) Γ) :
    eLpNorm (fun z ↦ dist (f z) (g z)) 2 Γ =
      (∫⁻ z, edist (f z) (g z) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp_rw [Real.enorm_of_nonneg dist_nonneg, ← edist_dist]
  norm_num [ENNReal.rpow_two]

private theorem rpow_iInf_half {ι : Sort*} (f : ι → ℝ≥0∞) :
    (⨅ i, f i) ^ (1 / 2 : ℝ) = ⨅ i, (f i) ^ (1 / 2 : ℝ) :=
  (ENNReal.orderIsoRpow (1 / 2) (by norm_num)).map_iInf f

/-- On a probability law, the mean displacement is bounded by the quadratic
mean displacement. The original Lp exponent comparison includes infinite norms. -/
theorem lintegral_edist_le_root_sq {Ω Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]
    (Γ : Measure Ω) [IsProbabilityMeasure Γ] (f g : Ω → Y)
    (hf : AEStronglyMeasurable (fun z ↦ dist (f z) (g z)) Γ) :
    (∫⁻ z, edist (f z) (g z) ∂Γ) ≤ (∫⁻ z, edist (f z) (g z) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by
  have h1 : eLpNorm (fun z ↦ dist (f z) (g z)) 1 Γ =
      ∫⁻ z, edist (f z) (g z) ∂Γ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
    simp_rw [Real.enorm_of_nonneg dist_nonneg, ← edist_dist]
    norm_num
  calc
    _ = eLpNorm (fun z ↦ dist (f z) (g z)) 1 Γ := h1.symm
    _ ≤ eLpNorm (fun z ↦ dist (f z) (g z)) 2 Γ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    _ = _ := eLpNorm_dist_two Γ f g hf

section Borel

variable [BorelSpace X] [SecondCountableTopology X]

/-- Native L2 Minkowski gives the root quadratic displacement triangle on any
joint measure, including infinite integrated costs and zero total mass. -/
theorem lintegral_edist_sq_root_triangle (Γ : Measure ((X × X) × X)) :
    (∫⁻ z, edist z.1.1 z.2 ^ 2 ∂Γ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ z, edist z.1.1 z.1.2 ^ 2 ∂Γ) ^ (1 / 2 : ℝ) +
        (∫⁻ z, edist z.1.2 z.2 ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by
  have hAC : AEStronglyMeasurable (fun z : (X × X) × X ↦ dist z.1.1 z.2) Γ :=
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ dist z.1.1 z.2)).aestronglyMeasurable
  have hAB : AEStronglyMeasurable (fun z : (X × X) × X ↦ dist z.1.1 z.1.2) Γ :=
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ dist z.1.1 z.1.2)).aestronglyMeasurable
  have hBC : AEStronglyMeasurable (fun z : (X × X) × X ↦ dist z.1.2 z.2) Γ :=
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ dist z.1.2 z.2)).aestronglyMeasurable
  calc
    _ = eLpNorm (fun z : (X × X) × X ↦ dist z.1.1 z.2) 2 Γ :=
      (eLpNorm_dist_two Γ (fun z ↦ z.1.1) (fun z ↦ z.2) hAC).symm
    _ ≤ eLpNorm ((fun z : (X × X) × X ↦ dist z.1.1 z.1.2) +
        (fun z ↦ dist z.1.2 z.2)) 2 Γ := eLpNorm_mono_real hAC fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact dist_triangle _ _ _
    _ ≤ eLpNorm (fun z : (X × X) × X ↦ dist z.1.1 z.1.2) 2 Γ +
        eLpNorm (fun z : (X × X) × X ↦ dist z.1.2 z.2) 2 Γ := eLpNorm_add_le (by norm_num)
    _ = _ := by
      rw [eLpNorm_dist_two Γ _ _ hAB, eLpNorm_dist_two Γ _ _ hBC]

section StandardBorel

variable [StandardBorelSpace X]

/-- The extended W2 triangle follows from constructed finite measure gluing,
Minkowski and the actual coupling infima. Only the first two marginals need be
finite. Costs may be infinite and masses may differ; no optimizer is supplied. -/
@[main_result, folklore]
theorem wassersteinTwoEDist_triangle {p q r : Measure X}
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    wassersteinTwoEDist p r ≤ wassersteinTwoEDist p q + wassersteinTwoEDist q r := by
  unfold wassersteinTwoEDist
  simp_rw [wassersteinTwoCost, rpow_iInf_half]
  refine ENNReal.le_iInf_add_iInf fun π ρ ↦ ?_
  refine ENNReal.le_iInf_add_iInf fun hπ hρ ↦ ?_
  have := hπ.isFiniteMeasure
  have := hρ.isFiniteMeasure
  obtain ⟨Γ, hL, hR⟩ := exists_gluingMeasure hπ hρ
  let η := Γ.map (fun x ↦ (x.1.1, x.2))
  have hη : IsCoupling η p r := isCoupling_endpoints_of_pair_marginals hL hR hπ hρ
  have hcost : Measurable (fun z : X × X ↦ edist z.1 z.2 ^ 2) := by fun_prop
  have hleft := lintegral_map (μ := Γ) hcost measurable_fst
  have hright := lintegral_map (μ := Γ) hcost
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ (z.1.2, z.2)))
  have hend := lintegral_map (μ := Γ) hcost
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ (z.1.1, z.2)))
  rw [hL] at hleft
  rw [hR] at hright
  refine (iInf₂_le η hη).trans ?_
  calc
    (∫⁻ z, edist z.1 z.2 ^ 2 ∂η) ^ (1 / 2 : ℝ) =
        (∫⁻ z, edist z.1.1 z.2 ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by rw [hend]
    _ ≤ _ := lintegral_edist_sq_root_triangle Γ
    _ = _ := by rw [← hleft, ← hright]

end StandardBorel

/-- Probability normalization bounds W1 by W2 via the original Lp exponent
comparison on each actual coupling, without moment or optimizer assumptions. -/
@[main_result, folklore]
theorem wassersteinOneEDist_le_wassersteinTwoEDist {μ ν : Measure X} [IsProbabilityMeasure μ] :
    wassersteinOneEDist μ ν ≤ wassersteinTwoEDist μ ν := by
  unfold wassersteinTwoEDist
  simp_rw [wassersteinTwoCost, rpow_iInf_half]
  refine le_iInf₂ fun π hπ ↦ ?_
  have := hπ.isProbabilityMeasure
  have hf : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) π :=
    (by fun_prop : Measurable (fun z : X × X ↦ dist z.1 z.2)).aestronglyMeasurable
  exact (wassersteinOneEDist_le_lintegral hπ).trans
    (lintegral_edist_le_root_sq π Prod.fst Prod.snd hf)

/-- The original squared cost separates Borel probability measures. -/
theorem wassersteinTwoCost_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : wassersteinTwoCost μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    apply wassersteinOneEDist_eq_zero_iff.mp
    apply le_antisymm
    · simpa only [wassersteinTwoEDist, h,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        (wassersteinOneEDist_le_wassersteinTwoEDist (μ := μ) (ν := ν))
    · exact zero_le
  · rintro rfl
    exact wassersteinTwoCost_self μ

/-- Extended W2 separates Borel probabilities, without finite-moment,
standard-Borel, completeness or optimal-plan assumptions. -/
@[main_result, folklore]
theorem wassersteinTwoEDist_eq_zero_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinTwoEDist μ ν = 0 ↔ μ = ν := by
  rw [wassersteinTwoEDist,
    ENNReal.rpow_eq_zero_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact wassersteinTwoCost_eq_zero_iff

end Borel

section Dirac

variable [OpensMeasurableSpace X] [MeasurableSingletonClass X]

/-- The exact quadratic transport cost to a Dirac target is the source's second
moment, including infinite moments. A constant-map coupling attains it. -/
@[main_result, folklore]
theorem wassersteinTwoCost_dirac_right (μ : Measure X) [IsProbabilityMeasure μ] (b : X) :
    wassersteinTwoCost μ (Measure.dirac b) = ∫⁻ x, edist x b ^ 2 ∂μ := by
  have hc : IsCoupling (μ.map (fun x ↦ (x, b))) μ (Measure.dirac b) := by
    simpa only [Measure.map_const, measure_univ, one_smul] using
      isCoupling_map_prodMk μ (T := fun _ ↦ b) aemeasurable_const
  apply le_antisymm
  · exact (wassersteinTwoCost_le_lintegral hc).trans_eq
      (hc.lintegral_eq_of_dirac_right (C := fun z : X × X ↦ edist z.1 z.2 ^ 2)
        (by change Measurable (fun x : X ↦ edist x b ^ 2); fun_prop))
  · exact le_iInf₂ fun π hπ ↦ (hπ.lintegral_eq_of_dirac_right
      (C := fun z : X × X ↦ edist z.1 z.2 ^ 2)
      (by change Measurable (fun x : X ↦ edist x b ^ 2); fun_prop)).ge

/-- Squared transport cost between two Dirac probabilities is squared point distance. -/
theorem wassersteinTwoCost_dirac (a b : X) :
    wassersteinTwoCost (Measure.dirac a) (Measure.dirac b) = edist a b ^ 2 := by
  rw [wassersteinTwoCost_dirac_right, lintegral_dirac]

/-- Extended W2 between actual Dirac probabilities is the point distance. -/
theorem wassersteinTwoEDist_dirac (a b : X) :
    wassersteinTwoEDist (Measure.dirac a) (Measure.dirac b) = edist a b := by
  rw [wassersteinTwoEDist, wassersteinTwoCost_dirac]
  simpa only [one_div, Nat.cast_ofNat] using
    ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) (edist a b)

/-- The actual constant-map measure couples the source to the Dirac target and
attains the original quadratic transport value, including infinite second moments. -/
theorem isCoupling_optimal_two_dirac_right (μ : Measure X) [IsProbabilityMeasure μ] (b : X) :
    IsCoupling (μ.map (fun x ↦ (x, b))) μ (Measure.dirac b) ∧
      (∫⁻ p, edist p.1 p.2 ^ 2 ∂μ.map (fun x ↦ (x, b))) =
        wassersteinTwoCost μ (Measure.dirac b) := by
  have hc : IsCoupling (μ.map (fun x ↦ (x, b))) μ (Measure.dirac b) := by
    simpa only [Measure.map_const, measure_univ, one_smul] using
      isCoupling_map_prodMk μ (T := fun _ ↦ b) aemeasurable_const
  refine ⟨hc, ?_⟩
  rw [hc.lintegral_eq_of_dirac_right (C := fun z ↦ edist z.1 z.2 ^ 2)
    (by change Measurable (fun x : X ↦ edist x b ^ 2); fun_prop), wassersteinTwoCost_dirac_right]

end Dirac

end ProbabilityTheory
