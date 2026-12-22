/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed W2 displacement geodesics and convex potential energies

Proved Polish optimal-plan existence selects a quadratic coupling. Its actual
affine push-forwards have derived finite second moments, both original endpoints,
and exact constant W2 speed. The construction works on separable complete real
normed spaces. Integrating pointwise convex potentials proves displacement
convexity for actual extended nonnegative potential energies. These actual
geodesics are distinct from the separate anchored generalized interpolation
required by the minimizing-movement framework. That separate Hilbert realization
is constructed in `Geometry.Geodesic.Wasserstein`; W2 completeness remains separate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology AffineMap
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine interpolation depends continuously on both endpoints. -/
theorem continuous_lineMap_pair (t : ℝ) :
    Continuous (fun p : E × E ↦ AffineMap.lineMap p.1 p.2 t) := by
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Affine interpolation of a pair is a measurable transport map. -/
theorem measurable_lineMap_pair (t : ℝ) :
    Measurable (fun p : E × E ↦ AffineMap.lineMap p.1 p.2 t) :=
  (continuous_lineMap_pair t).measurable

/-- The actual push-forward of any coupling obeys the integrated convex-potential
inequality. The cost is a nonnegative measurable convex real function; its
integrals may be infinite and the measures need not be probabilities or finite. -/
theorem IsCoupling.lintegral_lineMap_convex_le {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) {V : E → ℝ} (hV : Measurable V)
    (hconv : ConvexOn ℝ univ V) (hnonneg : ∀ x, 0 ≤ V x) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫⁻ x, ENNReal.ofReal (V x) ∂π.map (fun p ↦ AffineMap.lineMap p.1 p.2 t)) ≤
      ENNReal.ofReal (1 - t) * (∫⁻ x, ENNReal.ofReal (V x) ∂μ) +
        ENNReal.ofReal t * (∫⁻ y, ENNReal.ofReal (V y) ∂ν) := by
  have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hp (p : E × E) : ENNReal.ofReal (V (AffineMap.lineMap p.1 p.2 t)) ≤
      ENNReal.ofReal (1 - t) * ENNReal.ofReal (V p.1) +
        ENNReal.ofReal t * ENNReal.ofReal (V p.2) := by
    have hc := hconv.2 (mem_univ p.1) (mem_univ p.2) ha ht.1
      (show 1 - t + t = 1 by ring)
    calc
      _ ≤ ENNReal.ofReal ((1 - t) * V p.1 + t * V p.2) :=
        ENNReal.ofReal_le_ofReal (by simpa only [lineMap_apply_module, smul_eq_mul] using hc)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg ha (hnonneg _)) (mul_nonneg ht.1 (hnonneg _)),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul ht.1]
  rw [lintegral_map hV.ennreal_ofReal (measurable_lineMap_pair t)]
  apply (lintegral_mono hp).trans_eq
  rw [lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop),
    ← lintegral_map hV.ennreal_ofReal measurable_fst,
    ← lintegral_map hV.ennreal_ofReal measurable_snd, hπ.map_fst, hπ.map_snd]

/-- A nonnegative measurable convex potential stays integrable along the actual affine
push-forward of a coupling when its two original marginal integrals are finite. Its real
integral satisfies the convexity bound. No probability normalization is needed. -/
theorem IsCoupling.integrable_lineMap_convex {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) {V : E → ℝ} (hV : Measurable V)
    (hconv : ConvexOn ℝ univ V) (hnonneg : ∀ x, 0 ≤ V x)
    (hμ : Integrable V μ) (hν : Integrable V ν) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Integrable V (π.map (fun p ↦ AffineMap.lineMap p.1 p.2 t)) ∧
      (∫ x, V x ∂π.map (fun p ↦ AffineMap.lineMap p.1 p.2 t)) ≤
        (1 - t) * (∫ x, V x ∂μ) + t * (∫ x, V x ∂ν) := by
  have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hb := hπ.lintegral_lineMap_convex_le hV hconv hnonneg ht
  rw [← ofReal_integral_eq_lintegral_ofReal hμ (.of_forall hnonneg),
    ← ofReal_integral_eq_lintegral_ofReal hν (.of_forall hnonneg)] at hb
  have hfin := hb.trans_lt (show ENNReal.ofReal (1 - t) * ENNReal.ofReal (∫ x, V x ∂μ) +
      ENNReal.ofReal t * ENNReal.ofReal (∫ x, V x ∂ν) < ∞ by finiteness)
  have hI : Integrable V (π.map (fun p ↦ AffineMap.lineMap p.1 p.2 t)) :=
    ⟨hV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hnonneg)).mpr hfin⟩
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall hnonneg),
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ht.1,
    ← ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg hnonneg))
      (mul_nonneg ht.1 (integral_nonneg hnonneg))] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg ha (integral_nonneg hnonneg))
    (mul_nonneg ht.1 (integral_nonneg hnonneg)))).mp hb

namespace WassersteinTwoProbability
variable {o : E} (μ ν : WassersteinTwoProbability o)

/-- Push an actual probability coupling along the affine line map.
Convexity of squared point distance derives the finite second moment. -/
def couplingInterpolation (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E)) (t : unitInterval) : WassersteinTwoProbability o :=
  ⟨π.map (fun p ↦ AffineMap.lineMap p.1 p.2 (t : ℝ)), by
    have hc : ConvexOn ℝ univ (fun x : E ↦ dist x o ^ 2) :=
      (convexOn_univ_dist o).pow (fun _ _ ↦ dist_nonneg) 2
    have hb := hπ.lintegral_lineMap_convex_le (by fun_prop) hc (fun _ ↦ sq_nonneg _) t.2
    have heq (x : E) : ENNReal.ofReal (dist x o ^ 2) = edist x o ^ 2 := by
      rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
    simp_rw [heq] at hb
    apply hb.trans_lt
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top μ.finiteMoment,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ν.finiteMoment⟩⟩

/-- The actual coupling interpolation starts at its first marginal. -/
theorem couplingInterpolation_zero (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E)) : couplingInterpolation μ ν π hπ 0 = μ := by
  apply ext
  apply ProbabilityMeasure.toMeasure_injective
  change (π : Measure (E × E)).map (fun p ↦ AffineMap.lineMap p.1 p.2 (0 : ℝ)) = _
  simpa only [AffineMap.lineMap_apply_zero] using hπ.map_fst

/-- The actual coupling interpolation ends at its second marginal. -/
theorem couplingInterpolation_one (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E)) : couplingInterpolation μ ν π hπ 1 = ν := by
  apply ext
  apply ProbabilityMeasure.toMeasure_injective
  change (π : Measure (E × E)).map (fun p ↦ AffineMap.lineMap p.1 p.2 (1 : ℝ)) = _
  simpa only [AffineMap.lineMap_apply_one] using hπ.map_snd

/-- Mapping the same coupling at two times gives a joint law whose quadratic
cost is the squared time distance times the original plan cost. The original
W2 coupling infimum is bounded by that actual joint cost. -/
theorem couplingInterpolation_cost_le (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E)) (s t : unitInterval) :
    wassersteinTwoCost ((couplingInterpolation μ ν π hπ s).toProbabilityMeasure : Measure E)
      ((couplingInterpolation μ ν π hπ t).toProbabilityMeasure : Measure E) ≤
        edist (s : ℝ) (t : ℝ) ^ 2 * (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (E × E))) := by
  let η := (π : Measure (E × E)).map (fun p ↦
    (AffineMap.lineMap p.1 p.2 (s : ℝ), AffineMap.lineMap p.1 p.2 (t : ℝ)))
  have hf : Measurable (fun p : E × E ↦
      (AffineMap.lineMap p.1 p.2 (s : ℝ), AffineMap.lineMap p.1 p.2 (t : ℝ))) :=
    (measurable_lineMap_pair _).prodMk (measurable_lineMap_pair _)
  have hη : IsCoupling η
      ((couplingInterpolation μ ν π hπ s).toProbabilityMeasure : Measure E)
      ((couplingInterpolation μ ν π hπ t).toProbabilityMeasure : Measure E) := by
    constructor
    · change η.map Prod.fst = (π : Measure (E × E)).map _
      dsimp only [η]
      rw [Measure.map_map measurable_fst hf]
      rfl
    · change η.map Prod.snd = (π : Measure (E × E)).map _
      dsimp only [η]
      rw [Measure.map_map measurable_snd hf]
      rfl
  apply (wassersteinTwoCost_le_lintegral hη).trans_eq
  rw [lintegral_map (by fun_prop : Measurable (fun z : E × E ↦ edist z.1 z.2 ^ 2)) hf]
  simp_rw [edist_dist, dist_lineMap_lineMap, ENNReal.ofReal_mul dist_nonneg, mul_pow]
  rw [lintegral_const_mul _ (by fun_prop)]

/-- The interpolation contains exactly the native affine push-forward probability. -/
theorem couplingInterpolation_toProbabilityMeasure (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E)) (t : unitInterval) :
    (couplingInterpolation μ ν π hπ t).toProbabilityMeasure =
      π.map (fun p ↦ AffineMap.lineMap p.1 p.2 (t : ℝ)) := rfl

variable [CompleteSpace E]

/-- Select an actual quadratic optimal plan from the proved Polish existence theorem. -/
def optimalPlan : ProbabilityMeasure (E × E) :=
  optimalProbabilityCoupling μ.toProbabilityMeasure ν.toProbabilityMeasure
    (fun p ↦ edist p.1 p.2 ^ 2)
    ((by fun_prop : Continuous (fun p : E × E ↦ edist p.1 p.2 ^ 2)).lowerSemicontinuous)

omit [NormedSpace ℝ E] in
/-- The selected quadratic plan retains the two original native marginals. -/
theorem isCoupling_optimalPlan :
    IsCoupling (optimalPlan μ ν : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E) :=
  isCoupling_optimalProbabilityCoupling _ _ _ _

omit [NormedSpace ℝ E] in
/-- The selected plan attains exactly the original squared transport cost. -/
theorem optimalPlan_cost :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂(optimalPlan μ ν : Measure (E × E))) =
      wassersteinTwoCost (μ.toProbabilityMeasure : Measure E) (ν.toProbabilityMeasure : Measure E)
        :=
  optimalProbabilityCoupling_cost_eq_iInf _ _ _ _

/-- The actual displacement curve from the two original second-moment probabilities.
Proved optimal-plan existence supplies the plan and all moment bounds are derived. -/
def displacementInterpolation (t : unitInterval) : WassersteinTwoProbability o :=
  couplingInterpolation μ ν (optimalPlan μ ν) (isCoupling_optimalPlan μ ν) t

/-- The constructed displacement curve starts at the given probability. -/
theorem displacementInterpolation_zero : displacementInterpolation μ ν 0 = μ :=
  couplingInterpolation_zero _ _ _ _

/-- The constructed displacement curve ends at the given probability. -/
theorem displacementInterpolation_one : displacementInterpolation μ ν 1 = ν :=
  couplingInterpolation_one _ _ _ _

/-- An actually optimal coupling bounds interpolation distance by time distance
times endpoint W2 distance. Optimality is stated using the original cost infimum. -/
theorem couplingInterpolation_dist_le (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E))
    (hopt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (E × E))) =
      wassersteinTwoCost (μ.toProbabilityMeasure : Measure E) (ν.toProbabilityMeasure : Measure E))
    (s t : unitInterval) :
    dist (couplingInterpolation μ ν π hπ s) (couplingInterpolation μ ν π hπ t) ≤
      dist (s : ℝ) (t : ℝ) * dist μ ν := by
  have hb := couplingInterpolation_cost_le μ ν π hπ s t
  rw [hopt] at hb
  have hR : edist (s : ℝ) (t : ℝ) ^ 2 *
      wassersteinTwoCost (μ.toProbabilityMeasure : Measure E)
        (ν.toProbabilityMeasure : Measure E) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top (edist_lt_top _ _))
      (wassersteinTwoCost_lt_top o μ.finiteMoment ν.finiteMoment)
  have hr := ENNReal.toReal_mono hR.ne hb
  have hsq : dist (couplingInterpolation μ ν π hπ s) (couplingInterpolation μ ν π hπ t) ^ 2 ≤
      dist (s : ℝ) (t : ℝ) ^ 2 * dist μ ν ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ← dist_edist,
      ← dist_sq_eq_cost] using hr
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)).mp
    (by simpa only [mul_pow] using hsq)

/-- Every actually optimal coupling gives an exact constant-speed W2 curve.
The endpoint triangle supplies the lower bound, including coincident endpoints. -/
theorem couplingInterpolation_dist_eq (π : ProbabilityMeasure (E × E))
    (hπ : IsCoupling (π : Measure (E × E)) (μ.toProbabilityMeasure : Measure E)
      (ν.toProbabilityMeasure : Measure E))
    (hopt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (E × E))) =
      wassersteinTwoCost (μ.toProbabilityMeasure : Measure E) (ν.toProbabilityMeasure : Measure E))
    (s t : unitInterval) :
    dist (couplingInterpolation μ ν π hπ s) (couplingInterpolation μ ν π hπ t) =
      dist (s : ℝ) (t : ℝ) * dist μ ν := by
  suffices hh : ∀ s t : unitInterval, (s : ℝ) ≤ t →
      dist (couplingInterpolation μ ν π hπ s) (couplingInterpolation μ ν π hπ t) =
        dist (s : ℝ) (t : ℝ) * dist μ ν by
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · exact hh s t hst
    · simpa only [dist_comm] using hh t s hts
  intro s t hst
  apply le_antisymm (couplingInterpolation_dist_le μ ν π hπ hopt s t)
  have h0 : dist μ (couplingInterpolation μ ν π hπ s) ≤ (s : ℝ) * dist μ ν := by
    simpa only [couplingInterpolation_zero, Set.Icc.coe_zero, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg s.2.1] using couplingInterpolation_dist_le μ ν π hπ hopt 0 s
  have h1 : dist (couplingInterpolation μ ν π hπ t) ν ≤ (1 - (t : ℝ)) * dist μ ν := by
    simpa only [couplingInterpolation_one, Set.Icc.coe_one, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub] using
        couplingInterpolation_dist_le μ ν π hπ hopt t 1
  have hend := dist_triangle4 μ (couplingInterpolation μ ν π hπ s)
    (couplingInterpolation μ ν π hπ t) ν
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
  nlinarith

/-- The constructed displacement curve has exact constant W2 speed on the unit
interval, on complete second-countable real normed Borel states. The curve, its
finite moments and its optimal coupling are constructed from the two marginals. -/
@[main_result, folklore]
theorem displacementInterpolation_dist (s t : unitInterval) :
    dist (displacementInterpolation μ ν s) (displacementInterpolation μ ν t) =
      dist (s : ℝ) (t : ℝ) * dist μ ν :=
  couplingInterpolation_dist_eq μ ν (optimalPlan μ ν) (isCoupling_optimalPlan μ ν)
    (optimalPlan_cost μ ν) s t

/-- Actual extended nonnegative convex potential energies are displacement convex
along the constructed W2 geodesic. Only pointwise convexity, nonnegativity and
measurability of the original potential are inputs; infinite energies are included. -/
@[main_result, folklore]
theorem displacementInterpolation_potential_le {V : E → ℝ} (hV : Measurable V)
    (hconv : ConvexOn ℝ univ V) (hnonneg : ∀ x, 0 ≤ V x) (t : unitInterval) :
    (∫⁻ x, ENNReal.ofReal (V x) ∂((displacementInterpolation μ ν t).toProbabilityMeasure :
      Measure E)) ≤ ENNReal.ofReal (1 - (t : ℝ)) *
        (∫⁻ x, ENNReal.ofReal (V x) ∂(μ.toProbabilityMeasure : Measure E)) +
      ENNReal.ofReal (t : ℝ) *
        (∫⁻ x, ENNReal.ofReal (V x) ∂(ν.toProbabilityMeasure : Measure E)) :=
  (isCoupling_optimalPlan μ ν).lintegral_lineMap_convex_le hV hconv hnonneg t.2

/-- The constructed W2 curve is Lipschitz with its actual endpoint distance as speed. -/
theorem lipschitzWith_displacementInterpolation :
    LipschitzWith (nndist μ ν) (displacementInterpolation μ ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [displacementInterpolation_dist, ← dist_nndist]
  change dist (s : ℝ) (t : ℝ) * dist μ ν ≤ dist μ ν * dist (s : ℝ) (t : ℝ)
  exact (mul_comm _ _).le

/-- The actual displacement curve is weakly continuous as native probabilities. -/
theorem continuous_displacementInterpolation_probability :
    Continuous (fun t : unitInterval ↦ (displacementInterpolation μ ν t).toProbabilityMeasure) :=
  (continuous_toProbabilityMeasure o).comp (lipschitzWith_displacementInterpolation μ ν).continuous

/-- Any two second-moment probabilities on a separable real Banach state space
have an actual constant-speed W2 geodesic with both prescribed endpoints. -/
theorem exists_wassersteinTwoGeodesic :
    ∃ γ : unitInterval → WassersteinTwoProbability o,
      γ 0 = μ ∧ γ 1 = ν ∧ ∀ s t : unitInterval, dist (γ s) (γ t) =
        dist (s : ℝ) (t : ℝ) * dist μ ν :=
  ⟨displacementInterpolation μ ν, displacementInterpolation_zero μ ν,
    displacementInterpolation_one μ ν, displacementInterpolation_dist μ ν⟩

/-- Changing the moment basepoint preserves the actual displacement curve. -/
theorem rebase_displacementInterpolation (z : E) (t : unitInterval) :
    (displacementInterpolation μ ν t).rebase z =
      displacementInterpolation (μ.rebase z) (ν.rebase z) t := by
  apply ext
  rfl

end WassersteinTwoProbability
end ProbabilityTheory
