/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
public import OptimizationDynamics.Dynamics.OptimalTransport.JKO
public import OptimizationDynamics.Prox.Existence
import OptimizationDynamics.Dynamics.OptimalTransport.Variational
import OptimizationDynamics.Dynamics.OptimalTransport.Metric
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed potential-energy JKO minimizers

Existing point-space Hilbert prox existence and monotone-resolvent theory give a
1-Lipschitz measurable map. Its actual push-forward has a derived finite second
moment. Integrating pointwise proximal minimality against constructed optimal
competitor couplings proves original JKO optimality for continuous nonnegative
convex potentials with a quadratic upper bound. The actual anchored W2 discrete
EVI gives uniqueness and the original-step variational estimate. No measure
minimizer or W2 completeness is assumed. The quadratic bound ensures that every
original feasible measure integrates the real potential; no nonintegrable
Bochner default is used as an extended energy. The reusable output-integrability,
finite-competitor comparison and finite-domain EVI below require no growth bound
and support the actual extended-energy construction in `ExtendedJKO`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics Set Filter Topology
open scoped ENNReal

namespace OptimizationDynamics
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {V : H → ℝ} {τ : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Continuity of an original real potential closes its full-space epigraph. -/
theorem potential_epigraph_isClosed (hV : Continuous V) :
    IsClosed {p : H × ℝ | p.1 ∈ (univ : Set H) ∧ V p.1 ≤ p.2} := by
  simpa only [mem_univ, true_and, Function.comp_apply] using
    isClosed_le (hV.comp continuous_fst) continuous_snd

/-- Choose a point from the existing proved Hilbert proximal set. This reuses the
original point-space existence theorem without supplying a minimizer witness. -/
def potentialProxMap (hV : Continuous V) (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ) (x : H) : H :=
  (Prox.proximalPoints_nonempty (z := x) hconv ⟨0, mem_univ 0⟩
    (potential_epigraph_isClosed hV) hτ).choose

/-- The selected point is exactly the witness of the existing proved point-prox
existence theorem, with the original potential and timestep. -/
theorem potentialProxMap_eq_choose (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hτ : 0 < τ) (x : H) :
    potentialProxMap hV hconv hτ x =
      (Prox.proximalPoints_nonempty (z := x) hconv ⟨0, mem_univ 0⟩
        (potential_epigraph_isClosed hV) hτ).choose := rfl

/-- The chosen point belongs to the existing original proximal-minimizer set. -/
theorem potentialProxMap_mem (hV : Continuous V) (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ) (x : H) :
    potentialProxMap hV hconv hτ x ∈ Prox.proximalPoints τ V univ x :=
  (Prox.proximalPoints_nonempty (z := x) hconv ⟨0, mem_univ 0⟩
    (potential_epigraph_isClosed hV) hτ).choose_spec

/-- Existing monotone-resolvent firm nonexpansiveness makes the selected point
prox map 1-Lipschitz, and hence continuously measurable on Borel Hilbert states. -/
theorem lipschitzWith_potentialProxMap (hV : Continuous V)
    (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ) :
    LipschitzWith 1 (potentialProxMap hV hconv hτ) := by
  have hres : (Prox.subdifferentialOn V univ).IsResolvent τ (potentialProxMap hV hconv hτ) := by
    intro x
    rw [← Prox.proximalPoints_eq_resolvent_subdifferentialOn hconv hτ]
    exact potentialProxMap_mem hV hconv hτ x
  exact (hres.firmlyNonexpansive (Prox.isMonotone_subdifferentialOn V univ) hτ.le).lipschitzWith_one

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {o : H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
/-- A proved 1-Lipschitz Borel transport map preserves finite second moments;
the moment at its image of the original basepoint is bounded explicitly. -/
theorem finiteSecondMoment_map_of_lipschitz_one (μ : WassersteinTwoProbability o) (T : H → H)
    (hT : LipschitzWith 1 T) :
    (∫⁻ x, edist x o ^ 2 ∂(μ.toProbabilityMeasure.map T : Measure H)) < ∞ := by
  change (∫⁻ x, edist x o ^ 2 ∂(μ.toProbabilityMeasure : Measure H).map T) < ∞
  rw [lintegral_map (by fun_prop) hT.continuous.measurable]
  have hp (x : H) : edist (T x) o ^ 2 ≤ 2 * edist x o ^ 2 + 2 * edist o (T o) ^ 2 := by
    apply (edist_sq_le_two_mul (T x) (T o) o).trans
    gcongr
    simpa using hT x o
  calc
    _ ≤ ∫⁻ x, 2 * edist x o ^ 2 + 2 * edist o (T o) ^ 2
        ∂(μ.toProbabilityMeasure : Measure H) := lintegral_mono hp
    _ = 2 * (∫⁻ x, edist x o ^ 2 ∂(μ.toProbabilityMeasure : Measure H)) +
        2 * edist o (T o) ^ 2 := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      simp
    _ < ∞ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) μ.finiteMoment,
        ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top (edist_lt_top _ _))⟩

/-- The actual push-forward of the input probability through the existing point
prox map. Its finite second moment is derived from the proved 1-Lipschitz bound. -/
def potentialJKOStep (hV : Continuous V) (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ)
    (μ : WassersteinTwoProbability o) : WassersteinTwoProbability o :=
  ⟨μ.toProbabilityMeasure.map (potentialProxMap hV hconv hτ),
    finiteSecondMoment_map_of_lipschitz_one μ _ (lipschitzWith_potentialProxMap hV hconv hτ)⟩

omit [SecondCountableTopology H] in
/-- The measure constructor contains exactly the native push-forward by the proved
point prox map. -/
theorem potentialJKOStep_toProbabilityMeasure (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    (potentialJKOStep hV hconv hτ μ).toProbabilityMeasure =
      μ.toProbabilityMeasure.map (potentialProxMap hV hconv hτ) := rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
private theorem sq_moment_integrable (μ : WassersteinTwoProbability o) :
    Integrable (fun x ↦ dist x o ^ 2) (μ.toProbabilityMeasure : Measure H) := by
  refine ⟨(by fun_prop : Measurable (fun x ↦ dist x o ^ 2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using μ.finiteMoment

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
/-- An original continuous nonnegative potential with a quadratic upper bound
has a finite actual Bochner integral at every original second-moment probability. -/
theorem integrable_potential_of_quadratic_bound (hV : Continuous V) (hnonneg : ∀ x, 0 ≤ V x)
    (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    (μ : WassersteinTwoProbability o) : Integrable V (μ.toProbabilityMeasure : Measure H) := by
  refine (((integrable_const 1).add (sq_moment_integrable μ)).const_mul C).mono'
    hV.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg x), Pi.add_apply] using hbound x

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem coupling_cost_integrable (μ ν : WassersteinTwoProbability o)
    (π : Measure (H × H))
    (hπ : IsCoupling π (μ.toProbabilityMeasure : Measure H) (ν.toProbabilityMeasure : Measure H)) :
    Integrable (fun p ↦ dist p.1 p.2 ^ 2) π := by
  have hfin : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) < ∞ := by
    have hb := lintegral_mono (μ := π) (fun p : H × H ↦ edist_sq_le_two_mul p.1 o p.2)
    apply hb.trans_lt
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop),
      ← lintegral_map (by fun_prop : Measurable (fun x ↦ edist x o ^ 2)) measurable_fst,
      ← lintegral_map (by fun_prop : Measurable (fun x ↦ edist x o ^ 2)) measurable_snd,
      hπ.map_fst, hπ.map_snd]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) μ.finiteMoment,
      ENNReal.mul_lt_top (by norm_num) ν.finiteMoment⟩
  refine ⟨(by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hfin

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- The existing point prox minimizer bounds its original penalized potential
against every point competitor, with the original positive timestep. -/
theorem potentialProxMap_objective_le (hV : Continuous V) (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ)
    (x y : H) :
    V (potentialProxMap hV hconv hτ x) + dist (potentialProxMap hV hconv hτ x) x ^ 2 / (2 * τ) ≤
      V y + dist y x ^ 2 / (2 * τ) := by
  have h := (potentialProxMap_mem hV hconv hτ x).2 (mem_univ y)
  have halg (d : ℝ) : τ⁻¹ * d / 2 = d / (2 * τ) := by ring
  simpa only [Prox.proximalObjective, ← dist_eq_norm, halg, mem_ofPred_eq] using h

omit [SecondCountableTopology H] in
/-- Point-prox comparison with the original moment basepoint bounds the transported
potential by an integrable quadratic. The actual proximal push-forward therefore
has finite potential integral without any growth bound or input-energy finiteness. -/
theorem integrable_potentialJKOStep (hV : Continuous V) (hc : ConvexOn ℝ univ V)
    (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    Integrable V ((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H) := by
  let T := potentialProxMap hV hc hτ
  have hTc : Continuous T := (lipschitzWith_potentialProxMap hV hc hτ).continuous
  have hQ : Integrable (fun x ↦ dist x o ^ 2) (μ.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound (by fun_prop) (fun _ ↦ sq_nonneg _) 1
      (fun x ↦ by simp only [one_mul]; linarith) μ
  have hi : Integrable (fun x ↦ V (T x)) (μ.toProbabilityMeasure : Measure H) := by
    refine ((integrable_const (V o)).add (hQ.div_const (2 * τ))).mono'
      (hV.comp hTc).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    change V (T x) ≤ V o + dist x o ^ 2 / (2 * τ)
    have hb := potentialProxMap_objective_le hV hc hτ x o
    rw [dist_comm o x] at hb
    exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))).trans hb
  change Integrable V ((μ.toProbabilityMeasure : Measure H).map T)
  exact (integrable_map_measure hV.aestronglyMeasurable hTc.measurable.aemeasurable).mpr hi

private def proxPlan (hV : Continuous V) (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ)
    (μ : WassersteinTwoProbability o) : ProbabilityMeasure (H × H) :=
  μ.toProbabilityMeasure.map (fun x ↦ (potentialProxMap hV hconv hτ x, x))

omit [SecondCountableTopology H] in
private theorem proxPlan_coupling (hV : Continuous V) (hconv : ConvexOn ℝ univ V) (hτ : 0 < τ)
    (μ : WassersteinTwoProbability o) : IsCoupling (proxPlan hV hconv hτ μ : Measure (H × H))
      ((potentialJKOStep hV hconv hτ μ).toProbabilityMeasure : Measure H)
      (μ.toProbabilityMeasure : Measure H) := by
  have hm : Measurable (fun x ↦ (potentialProxMap hV hconv hτ x, x)) :=
    (lipschitzWith_potentialProxMap hV hconv hτ).continuous.measurable.prodMk measurable_id
  constructor
  · change ((μ.toProbabilityMeasure : Measure H).map _).map Prod.fst =
      (μ.toProbabilityMeasure : Measure H).map _
    rw [Measure.map_map measurable_fst hm]
    rfl
  · change ((μ.toProbabilityMeasure : Measure H).map _).map Prod.snd = _
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem cost_toReal_le_integral (μ ν : WassersteinTwoProbability o)
    (π : Measure (H × H))
    (hπ : IsCoupling π (μ.toProbabilityMeasure : Measure H) (ν.toProbabilityMeasure : Measure H)) :
    (wassersteinTwoCost (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H)).toReal ≤ ∫ p, dist p.1 p.2 ^ 2 ∂π := by
  have hi := coupling_cost_integrable μ ν π hπ
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hi.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
  apply ENNReal.toReal_mono _ (wassersteinTwoCost_le_lintegral hπ)
  have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall fun p : H × H ↦
    sq_nonneg (dist p.1 p.2))).mp hi.hasFiniteIntegral
  simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hfin.ne

/-- Integrating original point-prox minimality against an actual optimal competing
plan compares the constructed step to every finite-potential competitor. No growth
bound on the original potential or energy finiteness of the input is assumed. -/
theorem potentialJKOStep_objective_le_of_integrable (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ σ : WassersteinTwoProbability o)
    (hσV : Integrable V (σ.toProbabilityMeasure : Measure H)) :
    (∫ x, V x ∂((potentialJKOStep hV hconv hτ μ).toProbabilityMeasure : Measure H)) +
      (wassersteinTwoCost ((potentialJKOStep hV hconv hτ μ).toProbabilityMeasure : Measure H)
        (μ.toProbabilityMeasure : Measure H)).toReal / (2 * τ) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure H)) +
        (wassersteinTwoCost (σ.toProbabilityMeasure : Measure H)
          (μ.toProbabilityMeasure : Measure H)).toReal / (2 * τ) := by
  let ν := potentialJKOStep hV hconv hτ μ
  let T := potentialProxMap hV hconv hτ
  let η := (proxPlan hV hconv hτ μ : Measure (H × H))
  have hTm : Measurable T := (lipschitzWith_potentialProxMap hV hconv hτ).continuous.measurable
  have hη : IsCoupling η (ν.toProbabilityMeasure : Measure H)
      (μ.toProbabilityMeasure : Measure H) := proxPlan_coupling hV hconv hτ μ
  have hνV := integrable_potentialJKOStep hV hconv hnonneg hτ μ
  have hTV : Integrable (fun x ↦ V (T x)) (μ.toProbabilityMeasure : Measure H) :=
    hνV.comp_measurable hTm
  have hηD := coupling_cost_integrable ν μ η hη
  have hTD : Integrable (fun x ↦ dist (T x) x ^ 2) (μ.toProbabilityMeasure : Measure H) :=
    hηD.comp_measurable (hTm.prodMk measurable_id)
  let Φ := fun x ↦ V (T x) + dist (T x) x ^ 2 / (2 * τ)
  have hΦ : Integrable Φ (μ.toProbabilityMeasure : Measure H) := hTV.add (hTD.div_const _)
  have hEV : (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) =
      ∫ x, V (T x) ∂(μ.toProbabilityMeasure : Measure H) := by
    change (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H).map T) = _
    exact integral_map hTm.aemeasurable hV.aestronglyMeasurable
  have hED : (∫ p, dist p.1 p.2 ^ 2 ∂η) =
      ∫ x, dist (T x) x ^ 2 ∂(μ.toProbabilityMeasure : Measure H) := by
    change (∫ p, dist p.1 p.2 ^ 2
      ∂(μ.toProbabilityMeasure : Measure H).map (fun x ↦ (T x, x))) = _
    exact integral_map (hTm.prodMk measurable_id).aemeasurable
      (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable
  have hn : (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) +
      (wassersteinTwoCost (ν.toProbabilityMeasure : Measure H)
        (μ.toProbabilityMeasure : Measure H)).toReal / (2 * τ) ≤
        ∫ x, Φ x ∂(μ.toProbabilityMeasure : Measure H) := by
    rw [show (∫ x, Φ x ∂(μ.toProbabilityMeasure : Measure H)) =
        (∫ x, V (T x) ∂(μ.toProbabilityMeasure : Measure H)) +
          (∫ x, dist (T x) x ^ 2 ∂(μ.toProbabilityMeasure : Measure H)) / (2 * τ) from by
      rw [integral_add hTV (hTD.div_const _), integral_div]]
    rw [← hEV, ← hED]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (cost_toReal_le_integral ν μ η hη)
      (by positivity : 0 ≤ 2 * τ))
  let π := (WassersteinTwoProbability.optimalPlan σ μ : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_optimalPlan σ μ
  have hπD := coupling_cost_integrable σ μ π hπ
  have hΦm : AEStronglyMeasurable Φ (π.map Prod.snd) := by
    rw [hπ.map_snd]
    exact hΦ.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V (π.map Prod.fst) := by
    rw [hπ.map_fst]
    exact hσV.aestronglyMeasurable
  have hΦsnd : Integrable (fun p : H × H ↦ Φ p.2) π :=
    (show Integrable Φ (π.map Prod.snd) from by rw [hπ.map_snd]; exact hΦ).comp_measurable
      measurable_snd
  have hVfst : Integrable (fun p : H × H ↦ V p.1) π :=
    (show Integrable V (π.map Prod.fst) from by rw [hπ.map_fst]; exact hσV).comp_measurable
      measurable_fst
  have hi := integral_mono hΦsnd (hVfst.add (hπD.div_const (2 * τ)))
    (fun p : H × H ↦ potentialProxMap_objective_le hV hconv hτ p.2 p.1)
  have hOC : (∫ p, dist p.1 p.2 ^ 2 ∂π) =
      (wassersteinTwoCost (σ.toProbabilityMeasure : Measure H)
        (μ.toProbabilityMeasure : Measure H)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hπD.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
    rw [WassersteinTwoProbability.optimalPlan_cost]
  rw [integral_add' hVfst (hπD.div_const (2 * τ)), integral_div,
    ← integral_map measurable_snd.aemeasurable hΦm, hπ.map_snd,
    ← integral_map measurable_fst.aemeasurable hVm, hπ.map_fst, hOC] at hi
  exact hn.trans hi


/-- The constructed proximal push-forward is an actual minimizer of the original
JKO objective against every original feasible second-moment measure. Only original
continuous nonnegative convex potential data and a quadratic upper bound are inputs;
all moment, integrability, measurability and competing-plan bounds are proved. -/
@[main_result, folklore]
theorem isJKOStep_potentialJKOStep (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    IsJKOStep o τ (fun ρ ↦ ∫ x, V x ∂ρ) (μ.toProbabilityMeasure : Measure H)
      ((potentialJKOStep hV hconv hτ μ).toProbabilityMeasure : Measure H) := by
  rw [isJKOStep_iff_isMinOn_wassersteinTwoProbability]
  refine ⟨hτ, fun σ _ ↦ ?_⟩
  change (∫ x, V x ∂((potentialJKOStep hV hconv hτ μ).toProbabilityMeasure : Measure H)) +
    dist (potentialJKOStep hV hconv hτ μ) μ ^ 2 / (2 * τ) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure H)) + dist σ μ ^ 2 / (2 * τ)
  rw [WassersteinTwoProbability.dist_sq_eq_cost, WassersteinTwoProbability.dist_sq_eq_cost]
  exact potentialJKOStep_objective_le_of_integrable hV hconv hnonneg hτ μ σ
    (integrable_potential_of_quadratic_bound hV hnonneg C hbound σ)

/-- Every original JKO minimizer for this potential equals the constructed
proximal push-forward. Uniqueness reuses the actual anchored W2 discrete EVI. -/
theorem eq_potentialJKOStep_of_isJKOStep (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    (hτ : 0 < τ) (μ ν : WassersteinTwoProbability o)
    (hν : IsJKOStep o τ (fun ρ ↦ ∫ x, V x ∂ρ) (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H)) : ν = potentialJKOStep hV hconv hτ μ := by
  let a := potentialJKOStep hV hconv hτ μ
  have ha := isJKOStep_potentialJKOStep hV hconv hnonneg C hbound hτ μ
  have he := ha.discrete_evi_potential hV.measurable hconv hnonneg
    (integrable_potential_of_quadratic_bound hV hnonneg C hbound a) ν
    (integrable_potential_of_quadratic_bound hV hnonneg C hbound ν)
  have hm := (isJKOStep_iff_isMinOn_wassersteinTwoProbability
    (fun ρ ↦ ∫ x, V x ∂ρ) μ ν).mp hν
  have hh := hm.2 (mem_univ a)
  change (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) + dist ν μ ^ 2 / (2 * τ) ≤
    (∫ x, V x ∂(a.toProbabilityMeasure : Measure H)) + dist a μ ^ 2 / (2 * τ) at hh
  change (dist a ν ^ 2 - dist μ ν ^ 2) / (2 * τ) +
    (∫ x, V x ∂(a.toProbabilityMeasure : Measure H)) ≤
      (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) - dist a μ ^ 2 / (2 * τ) at he
  rw [sub_div, dist_comm μ ν] at he
  have hz : dist a ν ^ 2 / (2 * τ) ≤ 0 := by linarith only [he, hh]
  have hs : dist a ν ^ 2 ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ (by positivity : 0 < 2 * τ)).mp hz
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))).symm

/-- Every original second-moment probability has a unique positive-time JKO
minimizer for an original continuous nonnegative convex potential with a quadratic
upper bound. The witness is constructed; W2 completeness is not an input. -/
@[main_result, folklore]
theorem existsUnique_jko_potential (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    ∃! ν : WassersteinTwoProbability o,
      IsJKOStep o τ (fun ρ ↦ ∫ x, V x ∂ρ) (μ.toProbabilityMeasure : Measure H)
        (ν.toProbabilityMeasure : Measure H) :=
  ⟨potentialJKOStep hV hconv hτ μ, isJKOStep_potentialJKOStep hV hconv hnonneg C hbound hτ μ,
    fun ν hν ↦ eq_potentialJKOStep_of_isJKOStep hV hconv hnonneg C hbound hτ μ ν hν⟩

/-- The actual proximal step obeys the discrete EVI on the original finite-potential
domain. Its minimizing step and domain convexity are derived without growth bounds. -/
theorem potentialJKOStep_discrete_evi_of_integrable (hV : Continuous V) (hc : ConvexOn ℝ univ V)
    (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ σ : WassersteinTwoProbability o)
    (hσ : Integrable V (σ.toProbabilityMeasure : Measure H)) :
    (dist (potentialJKOStep hV hc hτ μ) σ ^ 2 - dist μ σ ^ 2) / (2 * τ) +
        (∫ x, V x ∂((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H)) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure H)) -
        dist (potentialJKOStep hV hc hτ μ) μ ^ 2 / (2 * τ) := by
  obtain ⟨hS, hE⟩ := wassersteinTwoAnchoredGeodesicSpace_potential_domain o hV.measurable hc hn
  have hscale (d : ℝ) : τ * (d / (2 * τ)) = d / 2 := by field_simp [hτ.ne']
  have hm : IsMinimizingMovementStep (fun ρ : WassersteinTwoProbability o ↦
      ∫ x, V x ∂(ρ.toProbabilityMeasure : Measure H))
      {ρ | Integrable V (ρ.toProbabilityMeasure : Measure H)} τ μ
      (potentialJKOStep hV hc hτ μ) := by
    refine ⟨integrable_potentialJKOStep hV hc hn hτ μ, fun ρ hρ ↦ ?_⟩
    have hb := mul_le_mul_of_nonneg_left
      (potentialJKOStep_objective_le_of_integrable hV hc hn hτ μ ρ hρ) hτ.le
    simpa only [mem_ofPred_eq, mul_add, hscale, WassersteinTwoProbability.dist_sq_eq_cost] using hb
  have he := hm.discrete_evi (wassersteinTwoAnchoredGeodesicSpace_dsq o) hS
    ((wassersteinTwoAnchoredGeodesicSpace o).strongGeodesicConvexOn_zero.mpr hE) hτ hσ
  simpa only [zero_div, zero_mul, add_zero] using he


/-- The constructed original-potential JKO minimizer obeys the actual W2 discrete
EVI against every original second-moment probability. No minimizer, energy-convexity,
interpolation or integrability witness is an input. -/
theorem potentialJKOStep_discrete_evi (hV : Continuous V) (hconv : ConvexOn ℝ univ V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    (hτ : 0 < τ) (μ σ : WassersteinTwoProbability o) :
    (dist (potentialJKOStep hV hconv hτ μ) σ ^ 2 - dist μ σ ^ 2) / (2 * τ) +
        (∫ x, V x ∂((potentialJKOStep hV hconv hτ μ).toProbabilityMeasure : Measure H)) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure H)) -
        dist (potentialJKOStep hV hconv hτ μ) μ ^ 2 / (2 * τ) :=
  potentialJKOStep_discrete_evi_of_integrable hV hconv hnonneg hτ μ σ
    (integrable_potential_of_quadratic_bound hV hnonneg C hbound σ)

end OptimizationDynamics
