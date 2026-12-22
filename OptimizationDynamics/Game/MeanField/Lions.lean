/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import OptimizationDynamics.Meta.Provenance

/-!
# Actual real probability-law lifts and Lions derivatives

The original native P2 law domain is preserved. Native L² variables construct
actual push-forward probabilities and derive their finite second moments.
The original joint sampled law proves that this law map is one-Lipschitz into
the existing W2 metric. Every original law has a constructed canonical realization.

A coherent scalar law derivative represents the actual native Fréchet derivative
in every L² realization. Original mean, second-moment and variance integrals have
computed derivatives, with almost-everywhere uniqueness, sum and scalar chain
rules. Actual push-forward transport paths retain finite second moments and have
a derived W2 displacement bound and scalar directional derivative.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace OptimizationDynamics.Lions
variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
/-- Native square-integrable real random variables under the original probability. -/
abbrev L2Variable := Lp ℝ 2 (P : Measure Ω)

/-- The actual push-forward probability of a native L² variable, with its second moment derived. -/
def law (X : L2Variable P) : WassersteinTwoProbability (0 : ℝ) where
  toProbabilityMeasure := P.map X
  finiteMoment := by
    change (∫⁻ x : ℝ, edist x 0 ^ 2 ∂(P : Measure Ω).map X) < ∞
    rw [lintegral_map' (by fun_prop) (Lp.aestronglyMeasurable X).aemeasurable]
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Lp.eLpNorm_lt_top X)
    simpa [edist_zero_right, ENNReal.rpow_natCast] using h

/-- The actual real second-moment integral on the existing finite-second-moment law domain. -/
def secondMoment (μ : WassersteinTwoProbability (0 : ℝ)) : ℝ :=
  ∫ x : ℝ, x ^ 2 ∂(μ.toProbabilityMeasure : Measure ℝ)

/-- The actual mean of a native finite-second-moment probability law. -/
def mean (μ : WassersteinTwoProbability (0 : ℝ)) : ℝ :=
  ∫ x : ℝ, x ∂(μ.toProbabilityMeasure : Measure ℝ)

/-- Native L² integration as the inner product with the constant one variable. -/
def meanLinearMap : L2Variable P →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 (P : Measure Ω) (1 : ℝ))

/-- The native bounded mean functional agrees with the actual integral. -/
theorem meanLinearMap_apply (X : L2Variable P) : meanLinearMap P X = ∫ ω, X ω ∂(P : Measure Ω) := by
  rw [meanLinearMap, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) (1 : ℝ)] with ω hω
  rw [hω]
  simp

/-- The original mean of a constructed law is the native bounded L² mean. -/
theorem mean_law (X : L2Variable P) : mean (law P X) = meanLinearMap P X := by
  rw [meanLinearMap_apply]
  exact integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop)

/-- The original second moment of the actual law is the squared native L² norm. -/
theorem secondMoment_law (X : L2Variable P) : secondMoment (law P X) = ‖X‖ ^ 2 := by
  change (∫ x : ℝ, x ^ 2 ∂(P : Measure Ω).map X) = _
  rw [integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop)]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

/-- The actual second-moment law lift has its computed native Fréchet derivative. -/
theorem hasFDerivAt_secondMoment_lift (X : L2Variable P) :
    HasFDerivAt (fun Y : L2Variable P ↦ secondMoment (law P Y)) (2 • innerSL ℝ X) X := by
  simpa only [secondMoment_law] using (hasStrictFDerivAt_norm_sq X).hasFDerivAt

/-- The finite variance functional on original real P2 probability laws. -/
def variance (μ : WassersteinTwoProbability (0 : ℝ)) : ℝ :=
  secondMoment μ - mean μ ^ 2

/-- The actual variance law lift has its computed native Fréchet derivative. -/
theorem hasFDerivAt_variance_lift (X : L2Variable P) :
    HasFDerivAt (fun Y : L2Variable P ↦ variance (law P Y))
      (2 • innerSL ℝ X - (2 * meanLinearMap P X) • meanLinearMap P) X := by
  have h := (hasFDerivAt_secondMoment_lift P X).sub ((meanLinearMap P).hasFDerivAt.pow 2)
  convert! h using 1
  · funext Y
    simp [variance, mean_law]
  · simp [two_smul, two_mul]

/-- The actual centered L² representative of the variance Lions derivative. -/
def varianceGradient (X : L2Variable P) : L2Variable P :=
  2 • (X - Lp.const 2 (P : Measure Ω) (meanLinearMap P X))

/-- The computed variance derivative is represented by its actual centered L² gradient. -/
theorem variance_derivative_eq_innerSL (X : L2Variable P) :
    (2 • innerSL ℝ X - (2 * meanLinearMap P X) • meanLinearMap P) =
      innerSL ℝ (varianceGradient P X) := by
  have hc : Lp.const 2 (P : Measure Ω) (meanLinearMap P X) =
      meanLinearMap P X • Lp.const 2 (P : Measure Ω) (1 : ℝ) := by
    simpa using (Lp.constₗ 2 (P : Measure Ω) ℝ).map_smul (meanLinearMap P X) (1 : ℝ)
  ext H
  simp only [varianceGradient, two_smul, add_apply,
    sub_apply, smul_apply,
    innerSL_apply_apply, inner_add_left, inner_sub_left]
  rw [hc, real_inner_smul_left]
  change (inner ℝ X H) + (inner ℝ X H) - (2 * meanLinearMap P X) * meanLinearMap P H =
    ((inner ℝ X H) - meanLinearMap P X * meanLinearMap P H) +
      ((inner ℝ X H) - meanLinearMap P X * meanLinearMap P H)
  ring


/-- The existing native L² inner product as a bounded real functional. -/
def pairing (G : L2Variable P) : L2Variable P →L[ℝ] ℝ := innerSL ℝ G

/-- The native Fréchet derivative of the actual law lift, represented by an L² gradient. -/
def HasLiftDerivativeAt (U : WassersteinTwoProbability (0 : ℝ) → ℝ) (X G : L2Variable P) : Prop :=
  HasFDerivAt (fun Y : L2Variable P ↦ U (law P Y)) (pairing P G) X

/-- The actual mean lift has constant L² gradient one. -/
theorem hasLiftDerivativeAt_mean (X : L2Variable P) :
    HasLiftDerivativeAt P mean X (Lp.const 2 (P : Measure Ω) (1 : ℝ)) := by
  change HasFDerivAt _ (meanLinearMap P) X
  convert! (meanLinearMap P).hasFDerivAt using 1
  funext Y
  exact mean_law P Y

/-- The actual L² gradient of the second-moment law lift. -/
def secondMomentGradient (X : L2Variable P) : L2Variable P := 2 • X

/-- The constructed L² second-moment gradient is twice the original sampled state. -/
theorem secondMomentGradient_ae (X : L2Variable P) :
    secondMomentGradient P X =ᵐ[(P : Measure Ω)] fun ω ↦ 2 * X ω := by
  filter_upwards [Lp.coeFn_add X X] with ω h
  simp only [secondMomentGradient, two_smul]
  rw [h]
  simp only [Pi.add_apply, two_mul]

/-- The original second-moment law functional has its constructed L² gradient. -/
theorem hasLiftDerivativeAt_secondMoment (X : L2Variable P) :
    HasLiftDerivativeAt P secondMoment X (secondMomentGradient P X) := by
  have he : pairing P (secondMomentGradient P X) = 2 • innerSL ℝ X := by
    simp only [pairing, secondMomentGradient, two_smul, map_add]
  unfold HasLiftDerivativeAt
  rw [he]
  exact hasFDerivAt_secondMoment_lift P X

/-- The actual variance gradient is twice the sampled deviation from its mean. -/
theorem varianceGradient_ae (X : L2Variable P) :
    varianceGradient P X =ᵐ[(P : Measure Ω)] fun ω ↦ 2 * (X ω - meanLinearMap P X) := by
  let C := Lp.const 2 (P : Measure Ω) (meanLinearMap P X)
  filter_upwards [Lp.coeFn_add (X - C) (X - C), Lp.coeFn_sub X C,
    Lp.coeFn_const 2 (P : Measure Ω) (meanLinearMap P X)] with ω hadd hsub hc
  change (2 • (X - C)) ω = _
  rw [two_smul, hadd]
  change (X - C) ω + (X - C) ω = _
  rw [hsub]
  change (X ω - C ω) + (X ω - C ω) = _
  rw [hc]
  simp only [Function.const_apply, two_mul]

/-- The original variance law functional has its constructed L² gradient. -/
theorem hasLiftDerivativeAt_variance (X : L2Variable P) :
    HasLiftDerivativeAt P variance X (varianceGradient P X) := by
  unfold HasLiftDerivativeAt pairing
  rw [← variance_derivative_eq_innerSL]
  exact hasFDerivAt_variance_lift P X

/-- Native inner-product separation makes gradient representatives unique. -/
theorem pairing_injective : Function.Injective (pairing P) := by
  intro G H h
  apply ext_inner_right ℝ
  intro Z
  exact congrArg (fun L : L2Variable P →L[ℝ] ℝ ↦ L Z) h

/-- Probability mass one bounds the original mean by the native L² norm. -/
theorem abs_meanLinearMap_le_norm (X : L2Variable P) : |meanLinearMap P X| ≤ ‖X‖ := by
  simpa [meanLinearMap, Lp.norm_const] using
    norm_inner_le_norm (𝕜 := ℝ) (Lp.const 2 (P : Measure Ω) (1 : ℝ)) X

/-- The actual law variance is nonnegative by the original L² mean bound. -/
theorem variance_law_nonneg (X : L2Variable P) : 0 ≤ variance (law P X) := by
  have h := abs_meanLinearMap_le_norm P X
  have hm := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg X)
    (abs_nonneg (meanLinearMap P X)))
  rw [variance, secondMoment_law, mean_law]
  nlinarith [sq_abs (meanLinearMap P X)]

/-- The actual joint sampled law bounds original quadratic transport by L² displacement. -/
theorem law_edist_le (X Y : L2Variable P) : edist (law P X) (law P Y) ≤ edist X Y := by
  let J := (P : Measure Ω).map (fun ω ↦ (X ω, Y ω))
  have hj : AEMeasurable (fun ω ↦ (X ω, Y ω)) (P : Measure Ω) :=
    (Lp.aestronglyMeasurable X).aemeasurable.prodMk (Lp.aestronglyMeasurable Y).aemeasurable
  have hJ : IsCoupling J ((law P X).toProbabilityMeasure : Measure ℝ)
      ((law P Y).toProbabilityMeasure : Measure ℝ) := by
    constructor <;> dsimp only [J] <;>
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hj] <;> rfl
  have hcost := (wassersteinTwoCost_le_lintegral hJ).trans (lintegral_map_le _ hj)
  change wassersteinTwoCost _ _ ^ (1 / 2 : ℝ) ≤ _
  calc
    _ ≤ (∫⁻ ω, edist (X ω) (Y ω) ^ 2 ∂(P : Measure Ω)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hcost (by norm_num)
    _ = eLpNorm (fun ω ↦ dist (X ω) (Y ω)) 2 (P : Measure Ω) :=
      (eLpNorm_dist_two _ X Y ((Lp.aestronglyMeasurable X).dist
        (Lp.aestronglyMeasurable Y))).symm
    _ = edist X Y := by
      rw [Lp.edist_def]
      rw [← eLpNorm_norm (⇑X - ⇑Y) ((Lp.aestronglyMeasurable X).sub
        (Lp.aestronglyMeasurable Y))]
      congr 1

/-- The original native L² law map is one-Lipschitz into the existing W2 metric. -/
@[main_result, folklore]
theorem lipschitz_law : LipschitzWith 1 (law P) := by
  intro X Y
  simpa only [ENNReal.coe_one, one_mul] using law_edist_le P X Y

/-- An actual affine native L² perturbation of the sampled state. -/
def affineRV (X V : L2Variable P) (t : ℝ) : L2Variable P := X + t • V

/-- The native affine perturbation realizes the original pointwise transport map
almost everywhere. -/
theorem affineRV_ae (X V : L2Variable P) (t : ℝ) :
    affineRV P X V t =ᵐ[(P : Measure Ω)] fun ω ↦ X ω + t * V ω := by
  filter_upwards [Lp.coeFn_add X (t • V), Lp.coeFn_smul t V] with ω ha hs
  change (X + t • V) ω = _
  rw [ha]
  change X ω + (t • V) ω = _
  rw [hs]
  rfl

/-- The actual affine L² path has its original displacement as derivative. -/
theorem affineRV_hasDerivAt (X V : L2Variable P) : HasDerivAt (affineRV P X V) V 0 := by
  have h := (hasDerivAt_const (0 : ℝ) X).add ((hasDerivAt_id (0 : ℝ)).smul_const V)
  simp only [zero_add, one_smul] at h
  convert! h using 1

/-- Native chain calculus differentiates the actual law functional along an affine L² path. -/
theorem HasLiftDerivativeAt.hasDerivAt_affine {U : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {X G : L2Variable P} (h : HasLiftDerivativeAt P U X G) (V : L2Variable P) :
    HasDerivAt (fun t ↦ U (law P (affineRV P X V t))) (pairing P G V) 0 := by
  unfold HasLiftDerivativeAt at h
  have hd := h.comp_hasDerivAt_of_eq 0 (affineRV_hasDerivAt P X V)
    (by simp [affineRV])
  exact hd

/-- The sum of actual law lifts has the sum of their native L² gradients. -/
theorem HasLiftDerivativeAt.add {U W : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {X G H : L2Variable P} (hU : HasLiftDerivativeAt P U X G) (hW : HasLiftDerivativeAt P W X H) :
    HasLiftDerivativeAt P (fun ν ↦ U ν + W ν) X (G + H) := by
  unfold HasLiftDerivativeAt at *
  convert! hU.add hW using 1
  simp only [pairing, map_add]

/-- Scalar postcomposition multiplies the actual L² law-lift gradient by its scalar derivative. -/
theorem HasLiftDerivativeAt.comp {U : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {X G : L2Variable P} (hU : HasLiftDerivativeAt P U X G) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a (U (law P X))) :
    HasLiftDerivativeAt P (fun ν ↦ φ (U ν)) X (a • G) := by
  unfold HasLiftDerivativeAt at *
  convert! hφ.hasFDerivAt.comp X hU using 1
  ext H
  simp [pairing, mul_comm]

variable (μ : WassersteinTwoProbability (0 : ℝ))

/-- The original finite second moment derives native square integrability of the identity. -/
theorem memLp_id : MemLp (id : ℝ → ℝ) 2 (μ.toProbabilityMeasure : Measure ℝ) := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ) (μ.toProbabilityMeasure : Measure ℝ))).mpr
  simpa [edist_zero_right, ENNReal.rpow_natCast] using μ.finiteMoment

/-- The canonical native L² realization of an original real P2 law. -/
def identityVariable : L2Variable μ.toProbabilityMeasure := (memLp_id μ).toLp id

/-- The constructed canonical variable is the original identity almost everywhere. -/
theorem identityVariable_ae : identityVariable μ =ᵐ[(μ.toProbabilityMeasure : Measure ℝ)] id :=
  (memLp_id μ).coeFn_toLp

/-- Every original real P2 law is exactly the law of its constructed canonical L² realization. -/
@[main_result, folklore]
theorem law_identityVariable : law μ.toProbabilityMeasure (identityVariable μ) = μ := by
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.toProbabilityMeasure : Measure ℝ).map (identityVariable μ) = _
  rw [Measure.map_congr (identityVariable_ae μ), Measure.map_id]

/-- A scalar Lions derivative represented coherently in every native L² realization.
The sample spaces range over `Type`, including atomic spaces. The canonical real-line
realization makes this contract nonvacuous for every original P2 law. -/
structure HasLionsDerivativeAt (U : WassersteinTwoProbability (0 : ℝ) → ℝ)
    (ν : WassersteinTwoProbability (0 : ℝ)) (g : ℝ → ℝ) : Prop where
  /-- Every actual L² realization has the same represented native law-lift derivative. -/
  lift : ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (X : L2Variable P),
    law P X = ν → ∃ G : L2Variable P,
      (∀ᵐ ω ∂(P : Measure Ω), G ω = g (X ω)) ∧
      HasLiftDerivativeAt P U X G

/-- The original mean has the coherent Lions derivative one at every real P2 law. -/
@[main_result, folklore]
theorem hasLionsDerivativeAt_mean : HasLionsDerivativeAt mean μ (fun _ ↦ 1) := by
  constructor
  intro Ω _ P X _
  refine ⟨Lp.const 2 (P : Measure Ω) (1 : ℝ), ?_, hasLiftDerivativeAt_mean P X⟩
  exact Lp.coeFn_const 2 (P : Measure Ω) 1

/-- The original second-moment functional has the coherent Lions derivative `x ↦ 2*x`. -/
@[main_result, folklore]
theorem hasLionsDerivativeAt_secondMoment :
    HasLionsDerivativeAt secondMoment μ (fun x ↦ 2 * x) := by
  constructor
  intro Ω _ P X _
  exact ⟨secondMomentGradient P X, secondMomentGradient_ae P X,
    hasLiftDerivativeAt_secondMoment P X⟩

/-- The original variance functional has the coherent Lions derivative `x ↦ 2*(x-mean μ)`. -/
@[main_result, folklore]
theorem hasLionsDerivativeAt_variance :
    HasLionsDerivativeAt variance μ (fun x ↦ 2 * (x - mean μ)) := by
  constructor
  intro Ω _ P X hX
  refine ⟨varianceGradient P X, ?_, hasLiftDerivativeAt_variance P X⟩
  have hm : meanLinearMap P X = mean μ := by rw [← mean_law, hX]
  filter_upwards [varianceGradient_ae P X] with ω h
  rw [hm] at h
  exact h


/-- The original P2 moment hypothesis derives actual first-moment integrability. -/
theorem integrable_id : Integrable (id : ℝ → ℝ) (μ.toProbabilityMeasure : Measure ℝ) :=
  MemLp.integrable (by norm_num) (memLp_id μ)

/-- The original P2 moment hypothesis derives actual squared-state integrability. -/
theorem integrable_sq : Integrable (fun x : ℝ ↦ x ^ 2)
    (μ.toProbabilityMeasure : Measure ℝ) := (memLp_id μ).integrable_sq

/-- Every original real P2 law has finite nonnegative actual variance. -/
theorem variance_nonneg : 0 ≤ variance μ := by
  have h := variance_law_nonneg μ.toProbabilityMeasure (identityVariable μ)
  simpa only [law_identityVariable] using h

/-- A coherent law derivative is natively square integrable under its original law. -/
theorem HasLionsDerivativeAt.memLp {U : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {g : ℝ → ℝ} (h : HasLionsDerivativeAt U μ g) :
    MemLp g 2 (μ.toProbabilityMeasure : Measure ℝ) := by
  obtain ⟨G, hG, _⟩ := h.lift μ.toProbabilityMeasure (identityVariable μ) (law_identityVariable μ)
  have he : G =ᵐ[(μ.toProbabilityMeasure : Measure ℝ)] g := by
    filter_upwards [hG, identityVariable_ae μ] with x hg hx
    simpa only [hx, id_eq] using hg
  exact MemLp.ae_eq he (Lp.memLp G)

/-- Coherent Lions derivatives are unique almost everywhere under the original law. -/
@[main_result, folklore]
theorem HasLionsDerivativeAt.unique_ae {U : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {g h : ℝ → ℝ} (hg : HasLionsDerivativeAt U μ g) (hh : HasLionsDerivativeAt U μ h) :
    g =ᵐ[(μ.toProbabilityMeasure : Measure ℝ)] h := by
  obtain ⟨G, hG, dG⟩ := hg.lift μ.toProbabilityMeasure (identityVariable μ) (law_identityVariable μ)
  obtain ⟨H, hH, dH⟩ := hh.lift μ.toProbabilityMeasure (identityVariable μ) (law_identityVariable μ)
  unfold HasLiftDerivativeAt at dG dH
  have he := pairing_injective μ.toProbabilityMeasure (dG.unique dH)
  subst H
  filter_upwards [hG, hH, identityVariable_ae μ] with x hg hh hx
  rw [hx] at hg hh
  exact hg.symm.trans hh


/-- The actual P2 probability path obtained by transporting the original sampled state. -/
def transportPath (V : L2Variable μ.toProbabilityMeasure) (t : ℝ) :
    WassersteinTwoProbability (0 : ℝ) :=
  law μ.toProbabilityMeasure (affineRV μ.toProbabilityMeasure (identityVariable μ) V t)

/-- The constructed path has exactly the original pointwise push-forward law. -/
theorem transportPath_toMeasure (V : L2Variable μ.toProbabilityMeasure) (t : ℝ) :
    ((transportPath μ V t).toProbabilityMeasure : Measure ℝ) =
      (μ.toProbabilityMeasure : Measure ℝ).map (fun x ↦ x + t * V x) := by
  apply Measure.map_congr
  filter_upwards [affineRV_ae μ.toProbabilityMeasure (identityVariable μ) V t,
    identityVariable_ae μ] with x ha hx
  simpa only [hx, id_eq] using ha

/-- The actual transport path moves at most the L² displacement speed in original W2. -/
theorem transportPath_dist_le (V : L2Variable μ.toProbabilityMeasure) (t : ℝ) :
    dist (transportPath μ V t) μ ≤ |t| * ‖V‖ := by
  have h := (lipschitz_law μ.toProbabilityMeasure).dist_le_mul
    (affineRV μ.toProbabilityMeasure (identityVariable μ) V t) (identityVariable μ)
  simpa [transportPath, affineRV, law_identityVariable, dist_eq_norm, norm_smul,
    Real.norm_eq_abs] using h

/-- The original law functional has the computed directional derivative along its actual
push-forward transport path, for every native square-integrable displacement. -/
@[main_result, folklore]
theorem HasLionsDerivativeAt.hasDerivAt_transport {U : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {g : ℝ → ℝ} (h : HasLionsDerivativeAt U μ g) (V : L2Variable μ.toProbabilityMeasure) :
    HasDerivAt (fun t ↦ U (transportPath μ V t))
      (∫ x, g x * V x ∂(μ.toProbabilityMeasure : Measure ℝ)) 0 := by
  obtain ⟨G, hG, dG⟩ := h.lift μ.toProbabilityMeasure (identityVariable μ) (law_identityVariable μ)
  have he : pairing μ.toProbabilityMeasure G V =
      ∫ x, g x * V x ∂(μ.toProbabilityMeasure : Measure ℝ) := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG, identityVariable_ae μ] with x hg hx
    rw [hx] at hg
    simp only [Real.inner_apply, hg, id_eq]
  rw [← he]
  exact dG.hasDerivAt_affine μ.toProbabilityMeasure V


/-- The sum rule for coherent derivatives of the original law functionals. -/
@[main_result, folklore]
theorem HasLionsDerivativeAt.add {U W : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {g h : ℝ → ℝ} (hU : HasLionsDerivativeAt U μ g) (hW : HasLionsDerivativeAt W μ h) :
    HasLionsDerivativeAt (fun ν ↦ U ν + W ν) μ (fun x ↦ g x + h x) := by
  constructor
  intro Ω _ P X hX
  obtain ⟨G, hG, dG⟩ := hU.lift P X hX
  obtain ⟨H, hH, dH⟩ := hW.lift P X hX
  refine ⟨G + H, ?_, dG.add P dH⟩
  filter_upwards [Lp.coeFn_add G H, hG, hH] with ω ha hg hh
  rw [ha]
  change G ω + H ω = _
  rw [hg, hh]

/-- The scalar chain rule for coherent derivatives of the original law functionals. -/
@[main_result, folklore]
theorem HasLionsDerivativeAt.comp {U : WassersteinTwoProbability (0 : ℝ) → ℝ}
    {g : ℝ → ℝ} (hU : HasLionsDerivativeAt U μ g) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a (U μ)) :
    HasLionsDerivativeAt (fun ν ↦ φ (U ν)) μ (fun x ↦ a * g x) := by
  constructor
  intro Ω _ P X hX
  obtain ⟨G, hG, dG⟩ := hU.lift P X hX
  refine ⟨a • G, ?_, dG.comp P (by simpa only [hX] using hφ)⟩
  filter_upwards [Lp.coeFn_smul a G, hG] with ω ha hg
  rw [ha]
  change a * G ω = _
  rw [hg]

end OptimizationDynamics.Lions
