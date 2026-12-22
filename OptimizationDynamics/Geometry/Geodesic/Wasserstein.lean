/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Geodesic
public import OptimizationDynamics.Geometry.Geodesic.Anchored
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed anchored generalized interpolations in W2

Actual optimal plans to and from the anchor are glued into a probability on
triples. Its endpoint marginal is pushed along affine segments. Integrating the
existing Hilbert squared-distance inequality and using the original transport
infimum constructs the compatible anchored geometry on finite-second-moment
probabilities over real separable Hilbert states. The endpoint plan need not be
optimal between the endpoints, so these are generalized interpolations rather
than an assertion of constant-speed W2 geodesics. Finite nonnegative convex
potential integrals have a derived interpolation-closed domain and convexity.
No W2 completeness or minimizer existence is assumed or asserted.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology AffineMap
open scoped ENNReal

namespace ProbabilityTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hilbert_line_sq_le (x y b : H) (t : unitInterval) :
    dist (AffineMap.lineMap x y (t : ℝ)) b ^ 2 ≤
      (1 - (t : ℝ)) * dist x b ^ 2 + (t : ℝ) * dist y b ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2 := by
  have h := (OptimizationDynamics.hilbertGeodesicSpace H).dsq_interp_base_le b x y
    (t : ℝ) t.2.1 t.2.2
  simpa only [OptimizationDynamics.hilbertGeodesicSpace_dsq,
    OptimizationDynamics.hilbertGeodesicSpace_interp, AffineMap.lineMap_apply_module,
    dist_eq_norm] using h

omit [InnerProductSpace ℝ H] in
private theorem real_dist_sq_le_two_mul (x b y : H) :
    dist x y ^ 2 ≤ 2 * dist x b ^ 2 + 2 * dist y b ^ 2 := by
  have h := ENNReal.toReal_mono (by finiteness) (edist_sq_le_two_mul x b y)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
    ← dist_edist] using h

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private theorem integrated_hilbert_line_bound (Γ : Measure ((H × H) × H))
    (hL : Integrable (fun p ↦ dist p.1.1 p.1.2 ^ 2) Γ)
    (hR : Integrable (fun p ↦ dist p.2 p.1.2 ^ 2) Γ) (t : unitInterval) :
    Integrable (fun p ↦ dist p.1.1 p.2 ^ 2) Γ ∧
      Integrable (fun p ↦ dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2 ^ 2) Γ ∧
      (∫ p, dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2 ^ 2 ∂Γ) ≤
        (1 - (t : ℝ)) * (∫ p, dist p.1.1 p.1.2 ^ 2 ∂Γ) +
          (t : ℝ) * (∫ p, dist p.2 p.1.2 ^ 2 ∂Γ) -
            (t : ℝ) * (1 - (t : ℝ)) * (∫ p, dist p.1.1 p.2 ^ 2 ∂Γ) := by
  have hE : Integrable (fun p ↦ dist p.1.1 p.2 ^ 2) Γ :=
    ((hL.const_mul 2).add (hR.const_mul 2)).mono'
      (by fun_prop : Measurable (fun p : (H × H) × H ↦ dist p.1.1 p.2 ^ 2)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact real_dist_sq_le_two_mul _ _ _)
  have hc : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  have hI : Integrable (fun p ↦ dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2 ^ 2) Γ :=
    ((hL.const_mul (1 - (t : ℝ))).add (hR.const_mul (t : ℝ))).mono'
      (by
        simp only [AffineMap.lineMap_apply_module]
        fun_prop : Measurable (fun p : (H × H) × H ↦
          dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2 ^ 2)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        change dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2 ^ 2 ≤
          (1 - (t : ℝ)) * dist p.1.1 p.1.2 ^ 2 + (t : ℝ) * dist p.2 p.1.2 ^ 2
        have h := hilbert_line_sq_le p.1.1 p.2 p.1.2 t
        nlinarith [mul_nonneg hc (sq_nonneg (dist p.1.1 p.2))])
  refine ⟨hE, hI, ?_⟩
  have hbound := integral_mono hI
    (((hL.const_mul (1 - (t : ℝ))).add (hR.const_mul (t : ℝ))).sub
      (hE.const_mul ((t : ℝ) * (1 - (t : ℝ)))))
    (fun p ↦ hilbert_line_sq_le p.1.1 p.2 p.1.2 t)
  rw [integral_sub' ((hL.const_mul (1 - (t : ℝ))).add (hR.const_mul (t : ℝ)))
      (hE.const_mul ((t : ℝ) * (1 - (t : ℝ)))),
    integral_add' (hL.const_mul (1 - (t : ℝ))) (hR.const_mul (t : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hbound
  exact hbound

omit [InnerProductSpace ℝ H] in
private theorem integral_dist_sq_toReal {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Measure Ω) (f g : Ω → H) (hf : Measurable f) (hg : Measurable g) :
    (∫ p, dist (f p) (g p) ^ 2 ∂Γ) = (∫⁻ p, edist (f p) (g p) ^ 2 ∂Γ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((hf.dist hg).pow_const 2).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]

omit [InnerProductSpace ℝ H] in
private theorem integrable_dist_sq {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Measure Ω) (f g : Ω → H) (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ p, edist (f p) (g p) ^ 2 ∂Γ) < ∞) :
    Integrable (fun p ↦ dist (f p) (g p) ^ 2) Γ := by
  refine ⟨((hf.dist hg).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hfin

namespace WassersteinTwoProbability
variable [CompleteSpace H] {o : H}

/-- The actual joint probability obtained by gluing the two proved quadratic-optimal
plans through the anchor. No joint law or optimality certificate is an input. -/
def anchoredJoint (b μ ν : WassersteinTwoProbability o) : ProbabilityMeasure ((H × H) × H) :=
  ⟨gluingMeasure (optimalPlan μ b : Measure (H × H)) (optimalPlan b ν : Measure (H × H)), by
    constructor
    have hm := congrArg (fun m : Measure (H × H) ↦ m univ)
      (gluingMeasure_map_fst (π := (optimalPlan μ b : Measure (H × H)))
        (ρ := (optimalPlan b ν : Measure (H × H))))
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] using hm⟩

omit [InnerProductSpace ℝ H] in
/-- The constructed joint retains the optimal first-to-anchor pair marginal. -/
theorem anchoredJoint_map_fst (b μ ν : WassersteinTwoProbability o) :
    (anchoredJoint b μ ν : Measure ((H × H) × H)).map Prod.fst =
      (optimalPlan μ b : Measure (H × H)) :=
  gluingMeasure_map_fst

omit [InnerProductSpace ℝ H] in
/-- The constructed joint retains the optimal anchor-to-last pair marginal. -/
theorem anchoredJoint_map_right (b μ ν : WassersteinTwoProbability o) :
    (anchoredJoint b μ ν : Measure ((H × H) × H)).map (fun p ↦ (p.1.2, p.2)) =
      (optimalPlan b ν : Measure (H × H)) :=
  gluingMeasure_map_right (isCoupling_optimalPlan μ b) (isCoupling_optimalPlan b ν)

/-- The actual endpoint marginal of the glued optimal anchor plans. It need not
be optimal between the endpoints. -/
def anchoredPlan (b μ ν : WassersteinTwoProbability o) : ProbabilityMeasure (H × H) :=
  (anchoredJoint b μ ν).map (fun p ↦ (p.1.1, p.2))

omit [InnerProductSpace ℝ H] in
/-- The constructed endpoint plan couples exactly the two original probabilities. -/
theorem isCoupling_anchoredPlan (b μ ν : WassersteinTwoProbability o) :
    IsCoupling (anchoredPlan b μ ν : Measure (H × H)) (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H) :=
  isCoupling_endpoints_of_pair_marginals
    (anchoredJoint_map_fst b μ ν) (anchoredJoint_map_right b μ ν)
    (isCoupling_optimalPlan μ b) (isCoupling_optimalPlan b ν)

/-- An actual affine push-forward of the glued endpoint probability. The existing
coupling constructor derives every finite second moment. -/
def anchoredInterpolation (b μ ν : WassersteinTwoProbability o) (t : unitInterval) :
    WassersteinTwoProbability o :=
  couplingInterpolation μ ν (anchoredPlan b μ ν) (isCoupling_anchoredPlan b μ ν) t

omit [InnerProductSpace ℝ H] in
/-- The first leg of the actual joint attains the original quadratic transport cost. -/
theorem anchoredJoint_left_cost (b μ ν : WassersteinTwoProbability o) :
    (∫⁻ p, edist p.1.1 p.1.2 ^ 2 ∂(anchoredJoint b μ ν : Measure ((H × H) × H))) =
      wassersteinTwoCost (μ.toProbabilityMeasure : Measure H) (b.toProbabilityMeasure : Measure H)
      := by
  rw [← optimalPlan_cost μ b, ← anchoredJoint_map_fst b μ ν,
    lintegral_map (by fun_prop) measurable_fst]

omit [InnerProductSpace ℝ H] in
/-- The second leg of the actual joint attains the original quadratic transport cost. -/
theorem anchoredJoint_right_cost (b μ ν : WassersteinTwoProbability o) :
    (∫⁻ p, edist p.2 p.1.2 ^ 2 ∂(anchoredJoint b μ ν : Measure ((H × H) × H))) =
      wassersteinTwoCost (ν.toProbabilityMeasure : Measure H) (b.toProbabilityMeasure : Measure H)
      := by
  rw [wassersteinTwoCost_comm, ← optimalPlan_cost b ν, ← anchoredJoint_map_right b μ ν,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp only [edist_comm]

/-- The actual glued interpolation obeys anchored convexity of the original W2
squared metric, including its endpoint separation defect. The proof integrates the
existing Hilbert inequality and derives all finite-integral requirements. -/
@[main_result, folklore]
theorem anchoredInterpolation_dist_sq_le (b μ ν : WassersteinTwoProbability o)
    (t : unitInterval) :
    dist (anchoredInterpolation b μ ν t) b ^ 2 ≤
      (1 - (t : ℝ)) * dist μ b ^ 2 + (t : ℝ) * dist ν b ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist μ ν ^ 2 := by
  let Γ := (anchoredJoint b μ ν : Measure ((H × H) × H))
  have hL : Integrable (fun p ↦ dist p.1.1 p.1.2 ^ 2) Γ :=
    integrable_dist_sq Γ _ _ (by fun_prop) (by fun_prop) (by
      rw [anchoredJoint_left_cost]
      exact wassersteinTwoCost_lt_top o μ.finiteMoment b.finiteMoment)
  have hR : Integrable (fun p ↦ dist p.2 p.1.2 ^ 2) Γ :=
    integrable_dist_sq Γ _ _ (by fun_prop) (by fun_prop) (by
      rw [anchoredJoint_right_cost]
      exact wassersteinTwoCost_lt_top o ν.finiteMoment b.finiteMoment)
  obtain ⟨hE, hI, hb⟩ := integrated_hilbert_line_bound Γ hL hR t
  have hlegL : (∫ p, dist p.1.1 p.1.2 ^ 2 ∂Γ) = dist μ b ^ 2 := by
    rw [integral_dist_sq_toReal Γ _ _ (by fun_prop) (by fun_prop), anchoredJoint_left_cost,
      dist_sq_eq_cost]
  have hlegR : (∫ p, dist p.2 p.1.2 ^ 2 ∂Γ) = dist ν b ^ 2 := by
    rw [integral_dist_sq_toReal Γ _ _ (by fun_prop) (by fun_prop), anchoredJoint_right_cost,
      dist_sq_eq_cost]
  have hend : dist μ ν ^ 2 ≤ (∫ p, dist p.1.1 p.2 ^ 2 ∂Γ) := by
    rw [dist_sq_eq_cost, integral_dist_sq_toReal Γ _ _ (by fun_prop) (by fun_prop)]
    have he := wassersteinTwoCost_le_lintegral (isCoupling_anchoredPlan b μ ν)
    have hfin : (∫⁻ p, edist p.1.1 p.2 ^ 2 ∂Γ) < ∞ := by
      have h := (hasFiniteIntegral_iff_ofReal
        (.of_forall fun p : (H × H) × H ↦ sq_nonneg (dist p.1.1 p.2))).mp
        hE.hasFiniteIntegral
      simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using h
    apply ENNReal.toReal_mono hfin.ne
    have hmap : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(anchoredPlan b μ ν : Measure (H × H))) =
        ∫⁻ p, edist p.1.1 p.2 ^ 2 ∂Γ := by
      change (∫⁻ p, edist p.1 p.2 ^ 2 ∂Γ.map (fun p ↦ (p.1.1, p.2))) = _
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    rw [hmap] at he
    exact he
  let ζ := Γ.map (fun p ↦ (AffineMap.lineMap p.1.1 p.2 (t : ℝ), p.1.2))
  have hm : Measurable (fun p : (H × H) × H ↦
      (AffineMap.lineMap p.1.1 p.2 (t : ℝ), p.1.2)) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hζ : IsCoupling ζ ((anchoredInterpolation b μ ν t).toProbabilityMeasure : Measure H)
      (b.toProbabilityMeasure : Measure H) := by
    constructor
    · change ζ.map Prod.fst =
        ((Γ.map (fun p ↦ (p.1.1, p.2))).map (fun p ↦ AffineMap.lineMap p.1 p.2 (t : ℝ)))
      rw [Measure.map_map measurable_fst hm,
        Measure.map_map (measurable_lineMap_pair _) (by fun_prop)]
      rfl
    · calc
        ζ.map Prod.snd = (Γ.map Prod.fst).map Prod.snd := by
          rw [Measure.map_map measurable_snd hm,
            Measure.map_map measurable_snd measurable_fst]
          rfl
        _ = _ := by rw [anchoredJoint_map_fst, (isCoupling_optimalPlan μ b).map_snd]
  have hinter : dist (anchoredInterpolation b μ ν t) b ^ 2 ≤
      (∫ p, dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2 ^ 2 ∂Γ) := by
    have h := wassersteinTwoCost_le_lintegral hζ
    rw [lintegral_map (by fun_prop) hm] at h
    rw [dist_sq_eq_cost, integral_dist_sq_toReal Γ
      (fun p ↦ AffineMap.lineMap p.1.1 p.2 (t : ℝ)) (fun p ↦ p.1.2) hm.fst hm.snd]
    apply ENNReal.toReal_mono _ h
    have hf := (hasFiniteIntegral_iff_ofReal (.of_forall fun p : (H × H) × H ↦
      sq_nonneg (dist (AffineMap.lineMap p.1.1 p.2 (t : ℝ)) p.1.2))).mp hI.hasFiniteIntegral
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hf.ne
  rw [hlegL, hlegR] at hb
  have hc : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  nlinarith only [hinter, hb, mul_le_mul_of_nonneg_left hend hc]

/-- The constructed generalized interpolation starts at its first probability. -/
theorem anchoredInterpolation_zero (b μ ν : WassersteinTwoProbability o) :
    anchoredInterpolation b μ ν 0 = μ := couplingInterpolation_zero _ _ _ _

/-- The constructed generalized interpolation ends at its last probability. -/
theorem anchoredInterpolation_one (b μ ν : WassersteinTwoProbability o) :
    anchoredInterpolation b μ ν 1 = ν := couplingInterpolation_one _ _ _ _

/-- An original nonnegative measurable convex potential is integrable along the
constructed generalized interpolation when its endpoint integrals are finite;
its actual real integral obeys the convexity bound. -/
theorem anchoredInterpolation_potential_integrable (b μ ν : WassersteinTwoProbability o)
    {V : H → ℝ} (hV : Measurable V) (hconv : ConvexOn ℝ univ V) (hnonneg : ∀ x, 0 ≤ V x)
    (hμ : Integrable V (μ.toProbabilityMeasure : Measure H))
    (hν : Integrable V (ν.toProbabilityMeasure : Measure H)) (t : unitInterval) :
    Integrable V ((anchoredInterpolation b μ ν t).toProbabilityMeasure : Measure H) ∧
      (∫ x, V x ∂((anchoredInterpolation b μ ν t).toProbabilityMeasure : Measure H)) ≤
        (1 - (t : ℝ)) * (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) +
          (t : ℝ) * (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) :=
  (isCoupling_anchoredPlan b μ ν).integrable_lineMap_convex hV hconv hnonneg hμ hν t.2

end WassersteinTwoProbability
end ProbabilityTheory

namespace OptimizationDynamics
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]

/-- The actual finite-second-moment W2 metric as an anchored geodesic space.
The joint laws, curves, moment bounds and squared-distance inequality are constructed.
Outside the unit interval the parameter is projected to the nearest endpoint. -/
def wassersteinTwoAnchoredGeodesicSpace (o : H) :
    AnchoredGeodesicSpace (WassersteinTwoProbability o) where
  dsq μ ν := dist μ ν ^ 2
  interp b μ ν t := WassersteinTwoProbability.anchoredInterpolation b μ ν
    (projIcc 0 1 zero_le_one t)
  dsq_nonneg _ _ := sq_nonneg _
  dsq_comm _ _ := by rw [dist_comm]
  interp_zero b μ ν := by
    rw [projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact WassersteinTwoProbability.anchoredInterpolation_zero b μ ν
  dsq_interp_base_le b μ ν t ht ht' := by
    rw [projIcc_of_mem zero_le_one ⟨ht, ht'⟩]
    exact WassersteinTwoProbability.anchoredInterpolation_dist_sq_le b μ ν ⟨t, ht, ht'⟩

/-- The compatible squared distance is exactly the constructed W2 squared metric. -/
theorem wassersteinTwoAnchoredGeodesicSpace_dsq (o : H) (μ ν : WassersteinTwoProbability o) :
    (wassersteinTwoAnchoredGeodesicSpace o).dsq μ ν = dist μ ν ^ 2 := rfl

/-- On the unit interval, the anchored structure contains exactly the constructed
glued generalized interpolation. -/
theorem wassersteinTwoAnchoredGeodesicSpace_interp {o : H}
    (b μ ν : WassersteinTwoProbability o) (t : unitInterval) :
    (wassersteinTwoAnchoredGeodesicSpace o).interp b μ ν (t : ℝ) =
      WassersteinTwoProbability.anchoredInterpolation b μ ν t := by
  change WassersteinTwoProbability.anchoredInterpolation b μ ν (projIcc 0 1 zero_le_one (t : ℝ)) = _
  rw [projIcc_of_mem zero_le_one t.2]

/-- The constructed anchored structure also retains its intended last endpoint. -/
theorem wassersteinTwoAnchoredGeodesicSpace_interp_one {o : H}
    (b μ ν : WassersteinTwoProbability o) :
    (wassersteinTwoAnchoredGeodesicSpace o).interp b μ ν 1 = ν := by
  rw [show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl,
    wassersteinTwoAnchoredGeodesicSpace_interp,
    WassersteinTwoProbability.anchoredInterpolation_one]

/-- The actual finite-integral domain of an original nonnegative measurable convex
potential is closed under the constructed W2 generalized interpolations, and its
real potential energy is convex there. No energy convexity witness is supplied. -/
@[main_result, folklore]
theorem wassersteinTwoAnchoredGeodesicSpace_potential_domain (o : H) {V : H → ℝ} (hV : Measurable V)
    (hconv : ConvexOn ℝ univ V) (hnonneg : ∀ x, 0 ≤ V x) :
    (wassersteinTwoAnchoredGeodesicSpace o).InterpClosed
      {μ | Integrable V (μ.toProbabilityMeasure : Measure H)} ∧
      (wassersteinTwoAnchoredGeodesicSpace o).GeodesicConvexOn
        {μ | Integrable V (μ.toProbabilityMeasure : Measure H)}
        (fun μ ↦ ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) := by
  constructor
  · intro b μ hμ ν hν t ht ht'
    change Integrable V ((WassersteinTwoProbability.anchoredInterpolation b μ ν
      (projIcc 0 1 zero_le_one t)).toProbabilityMeasure : Measure H)
    rw [projIcc_of_mem zero_le_one ⟨ht, ht'⟩]
    exact (WassersteinTwoProbability.anchoredInterpolation_potential_integrable b μ ν
      hV hconv hnonneg hμ hν
      ⟨t, ht, ht'⟩).1
  · intro b μ hμ ν hν t ht ht'
    change (∫ x, V x ∂((WassersteinTwoProbability.anchoredInterpolation b μ ν
      (projIcc 0 1 zero_le_one t)).toProbabilityMeasure : Measure H)) ≤ _
    rw [projIcc_of_mem zero_le_one ⟨ht, ht'⟩]
    exact (WassersteinTwoProbability.anchoredInterpolation_potential_integrable b μ ν
      hV hconv hnonneg hμ hν
      ⟨t, ht, ht'⟩).2

end OptimizationDynamics
