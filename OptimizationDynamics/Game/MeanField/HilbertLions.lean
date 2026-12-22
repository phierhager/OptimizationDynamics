/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OptimizationDynamics.Foundations.Probability.Quantile.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Hilbert-space Lions derivatives and fixed atomless-reference equivalence

Lifts Lions probability-measure differentiation from scalar `ℝ` (`Lions.lean`) to an
arbitrary separable real Hilbert space `H` (`WassersteinTwoProbability (0 : H)`):

- Native `L²(Ω, P; H) → P₂(H)` pushforward `law`, `1`-Lipschitz contract into `W₂`,
  and canonical identity realization `identityVariable` (`law_identityVariable`).
- Coherent Hilbert Lions derivative `HasHilbertLionsDerivativeAt U μ g` (`g : H → H`
  representing the `L²(Ω, P; H)` Fréchet derivative in every realization `(Ω, P, X)`),
  derived `MemLp g 2 μ` square integrability, a.e. uniqueness, and sum/scalar/chain rules.
- Explicit Lions gradients for mean linear pairings, second moment, variance, `C^{1,1}`
  potential energies `∫ V dμ`, and pairwise `C^{1,1}` interaction energies `∬ W(x - y) dμ dμ`.
- Standard Borel embedding + countable sequence realization + quantile inverse-transform
  sampling establishing exact equivalence between coherent differentiability over all
  probability spaces `(Ω : Type, P)` and differentiability over the single fixed atomless
  reference space `(ℝ, volume.restrict (Ioo (0 : ℝ) 1))`
  (`hasHilbertLionsDerivativeAt_iff_unitInterval`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace OptimizationDynamics.HilbertLions

section Basic

variable {Ω H : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Native square-integrable `H`-valued random variables under `P`. -/
abbrev L2Variable (Ω : Type*) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 (P : Measure Ω)

omit [InnerProductSpace ℝ H] in
/-- The actual push-forward probability of a native `L²(P; H)` variable in `P₂(H)`. -/
def law (X : L2Variable Ω P H) : WassersteinTwoProbability (0 : H) where
  toProbabilityMeasure :=
    ⟨(P : Measure Ω).map X,
      (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable X).aemeasurable).mpr
        inferInstance⟩
  finiteMoment := by
    change (∫⁻ x : H, edist x 0 ^ 2 ∂(P : Measure Ω).map X) < ∞
    rw [lintegral_map' (by fun_prop) (Lp.aestronglyMeasurable X).aemeasurable]
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Lp.eLpNorm_lt_top X)
    simpa [edist_zero_right, ENNReal.rpow_natCast] using h

omit [InnerProductSpace ℝ H] in
theorem law_toMeasure (X : L2Variable Ω P H) :
    ((law P X).toProbabilityMeasure : Measure H) = (P : Measure Ω).map X := rfl

omit [InnerProductSpace ℝ H] in
/-- The actual joint sampled law bounds quadratic `W₂` transport by `L²` displacement. -/
theorem law_edist_le [SecondCountableTopology H] [StandardBorelSpace H]
    (X Y : L2Variable Ω P H) :
    edist (law P X) (law P Y) ≤ edist X Y := by
  let J := (P : Measure Ω).map (fun ω ↦ (X ω, Y ω))
  have hj : AEMeasurable (fun ω ↦ (X ω, Y ω)) (P : Measure Ω) :=
    (Lp.aestronglyMeasurable X).aemeasurable.prodMk (Lp.aestronglyMeasurable Y).aemeasurable
  have hJ : IsCoupling J ((law P X).toProbabilityMeasure : Measure H)
      ((law P Y).toProbabilityMeasure : Measure H) := by
    constructor <;> dsimp only [J] <;> rw [law_toMeasure] <;>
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
      ext ω
      rw [dist_eq_norm]
      rfl

omit [InnerProductSpace ℝ H] in
/-- On an arbitrary separable real Hilbert space, `law : L²(P; H) → P₂(H)` is `1`-Lipschitz.
This differs from `[carmona2018]` by bundling the finite second-moment witness inside
`WassersteinTwoProbability (0 : H)`. -/
@[main_result, cite carmona2018 "Proposition 5.22 (Lipschitz continuity of law lift)"
  (relation := adapted)]
theorem lipschitz_law [SecondCountableTopology H] [StandardBorelSpace H] :
    LipschitzWith 1 (law P (H := H)) := by
  intro X Y
  simpa only [ENNReal.coe_one, one_mul] using law_edist_le P X Y

/-- The native `L²(P; H)` inner-product pairing as a continuous linear functional. -/
def pairing (G : L2Variable Ω P H) : L2Variable Ω P H →L[ℝ] ℝ := innerSL ℝ G

omit [MeasurableSpace H] [BorelSpace H] in
/-- Native inner-product separation makes `L²(P; H)` gradient representatives unique. -/
theorem pairing_injective : Function.Injective (pairing P (H := H)) := by
  intro G H' h
  apply ext_inner_right ℝ
  intro Z
  exact congrArg (fun L : L2Variable Ω P H →L[ℝ] ℝ ↦ L Z) h

/-- The native Fréchet derivative of the `H`-valued law lift, represented by an `L²` gradient. -/
def HasLiftDerivativeAt (U : WassersteinTwoProbability (0 : H) → ℝ)
    (X G : L2Variable Ω P H) : Prop :=
  HasFDerivAt (fun Y : L2Variable Ω P H ↦ U (law P Y)) (pairing P G) X

theorem HasLiftDerivativeAt.add {U W : WassersteinTwoProbability (0 : H) → ℝ}
    {X G G' : L2Variable Ω P H} (hU : HasLiftDerivativeAt P U X G)
    (hW : HasLiftDerivativeAt P W X G') :
    HasLiftDerivativeAt P (fun ν ↦ U ν + W ν) X (G + G') := by
  unfold HasLiftDerivativeAt at *
  convert! hU.add hW using 1
  simp only [pairing, map_add]

theorem HasLiftDerivativeAt.smul {U : WassersteinTwoProbability (0 : H) → ℝ}
    {X G : L2Variable Ω P H} (hU : HasLiftDerivativeAt P U X G) (c : ℝ) :
    HasLiftDerivativeAt P (fun ν ↦ c * U ν) X (c • G) := by
  unfold HasLiftDerivativeAt at *
  convert! hU.const_smul c using 1
  simp only [pairing, map_smul]

end Basic

theorem HasLiftDerivativeAt.comp {Ω H : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {X G : L2Variable Ω P H} (hU : HasLiftDerivativeAt P U X G) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a (U (law P X))) :
    HasLiftDerivativeAt P (fun ν ↦ φ (U ν)) X (a • G) := by
  unfold HasLiftDerivativeAt at *
  convert! hφ.hasFDerivAt.comp X hU using 1
  ext Z
  simp [pairing, mul_comm]

section Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] in
/-- Finite second moment implies native `MemLp id 2` on `H`. -/
theorem memLp_id (μ : WassersteinTwoProbability (0 : H)) :
    MemLp (id : H → H) 2 (μ.toProbabilityMeasure : Measure H) := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    measurable_id.aestronglyMeasurable).mpr
  simpa [edist_zero_right, ENNReal.rpow_natCast] using μ.finiteMoment

omit [InnerProductSpace ℝ H] in
/-- The canonical `L²(μ; H)` identity realization of `μ ∈ P₂(H)`. -/
def identityVariable (μ : WassersteinTwoProbability (0 : H)) :
    L2Variable H μ.toProbabilityMeasure H :=
  (memLp_id μ).toLp id

omit [InnerProductSpace ℝ H] in
theorem identityVariable_ae (μ : WassersteinTwoProbability (0 : H)) :
    identityVariable μ =ᵐ[(μ.toProbabilityMeasure : Measure H)] id :=
  (memLp_id μ).coeFn_toLp

omit [InnerProductSpace ℝ H] in
theorem law_identityVariable (μ : WassersteinTwoProbability (0 : H)) :
    law μ.toProbabilityMeasure (identityVariable μ) = μ := by
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [law_toMeasure, Measure.map_congr (identityVariable_ae μ), Measure.map_id]

end Canonical

section CoherentDefinition

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A Hilbert-space Lions derivative `g : H → H` represented coherently across every
`L²(Ω, P; H)` realization `X` with law `ν` (`20.20`). -/
structure HasHilbertLionsDerivativeAt (U : WassersteinTwoProbability (0 : H) → ℝ)
    (ν : WassersteinTwoProbability (0 : H)) (g : H → H) : Prop where
  /-- Every `L²(Ω, P; H)` realization with law `ν` has Fréchet derivative `⟨g(X), ·⟩`. -/
  lift : ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (X : L2Variable Ω P H),
    law P X = ν → ∃ G : L2Variable Ω P H,
      (∀ᵐ ω ∂(P : Measure Ω), G ω = g (X ω)) ∧
      HasLiftDerivativeAt P U X G

/-- Coherent Hilbert Lions derivatives are automatically square-integrable wrt `ν`. -/
theorem HasHilbertLionsDerivativeAt.memLp {U : WassersteinTwoProbability (0 : H) → ℝ}
    {ν : WassersteinTwoProbability (0 : H)} {g : H → H}
    (h : HasHilbertLionsDerivativeAt U ν g) :
    MemLp g 2 (ν.toProbabilityMeasure : Measure H) := by
  obtain ⟨G, hG, _⟩ := h.lift ν.toProbabilityMeasure (identityVariable ν) (law_identityVariable ν)
  have he : G =ᵐ[(ν.toProbabilityMeasure : Measure H)] g := by
    filter_upwards [hG, identityVariable_ae ν] with x hg hx
    simpa only [hx, id_eq] using hg
  exact MemLp.ae_eq he (Lp.memLp G)

/-- Coherent Hilbert Lions derivatives are unique almost everywhere under `ν`. -/
theorem HasHilbertLionsDerivativeAt.unique_ae {U : WassersteinTwoProbability (0 : H) → ℝ}
    {ν : WassersteinTwoProbability (0 : H)} {g h : H → H}
    (hg : HasHilbertLionsDerivativeAt U ν g) (hh : HasHilbertLionsDerivativeAt U ν h) :
    g =ᵐ[(ν.toProbabilityMeasure : Measure H)] h := by
  obtain ⟨G, hG, dG⟩ :=
    hg.lift ν.toProbabilityMeasure (identityVariable ν) (law_identityVariable ν)
  obtain ⟨G', hG', dG'⟩ :=
    hh.lift ν.toProbabilityMeasure (identityVariable ν) (law_identityVariable ν)
  unfold HasLiftDerivativeAt at dG dG'
  have he := pairing_injective ν.toProbabilityMeasure (dG.unique dG')
  subst G'
  filter_upwards [hG, hG', identityVariable_ae ν] with x hxG hxG' hx
  rw [hx] at hxG hxG'
  exact hxG.symm.trans hxG'

end CoherentDefinition

theorem HasHilbertLionsDerivativeAt.add {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {U W : WassersteinTwoProbability (0 : H) → ℝ}
    {ν : WassersteinTwoProbability (0 : H)} {g h : H → H}
    (hU : HasHilbertLionsDerivativeAt U ν g) (hW : HasHilbertLionsDerivativeAt W ν h) :
    HasHilbertLionsDerivativeAt (fun η ↦ U η + W η) ν (fun x ↦ g x + h x) := by
  constructor
  intro Ω _ P X hX
  obtain ⟨G, hG, dG⟩ := hU.lift P X hX
  obtain ⟨G', hG', dG'⟩ := hW.lift P X hX
  refine ⟨G + G', ?_, dG.add P dG'⟩
  filter_upwards [Lp.coeFn_add G G', hG, hG'] with ω ha hg hh
  rw [ha]
  change G ω + G' ω = _
  rw [hg, hh]

theorem HasHilbertLionsDerivativeAt.smul {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {ν : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hU : HasHilbertLionsDerivativeAt U ν g) (c : ℝ) :
    HasHilbertLionsDerivativeAt (fun η ↦ c * U η) ν (fun x ↦ c • g x) := by
  constructor
  intro Ω _ P X hX
  obtain ⟨G, hG, dG⟩ := hU.lift P X hX
  refine ⟨c • G, ?_, dG.smul P c⟩
  filter_upwards [Lp.coeFn_smul c G, hG] with ω ha hg
  rw [ha]
  change c • G ω = _
  rw [hg]

theorem HasHilbertLionsDerivativeAt.comp {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {ν : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hU : HasHilbertLionsDerivativeAt U ν g) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a (U ν)) :
    HasHilbertLionsDerivativeAt (fun η ↦ φ (U η)) ν (fun x ↦ a • g x) := by
  constructor
  intro Ω _ P X hX
  obtain ⟨G, hG, dG⟩ := hU.lift P X hX
  refine ⟨a • G, ?_, dG.comp P (by simpa only [hX] using hφ)⟩
  filter_upwards [Lp.coeFn_smul a G, hG] with ω ha hg
  rw [ha]
  change a • G ω = _
  rw [hg]

theorem HasHilbertLionsDerivativeAt.sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {U W : WassersteinTwoProbability (0 : H) → ℝ}
    {ν : WassersteinTwoProbability (0 : H)} {g h : H → H}
    (hU : HasHilbertLionsDerivativeAt U ν g) (hW : HasHilbertLionsDerivativeAt W ν h) :
    HasHilbertLionsDerivativeAt (fun η ↦ U η - W η) ν (fun x ↦ g x - h x) := by
  have hneg : HasHilbertLionsDerivativeAt (fun η ↦ (-1 : ℝ) * W η) ν (fun x ↦ (-1 : ℝ) • h x) :=
    hW.smul (-1)
  have hsum := hU.add hneg
  simpa only [neg_one_mul, neg_one_smul, ← sub_eq_add_neg] using hsum

section StandardFunctionals

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma integrable_norm_of_memLp2 {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {f : Ω → H} (hf : MemLp f 2 (P : Measure Ω)) : Integrable f (P : Measure Ω) :=
  hf.integrable (by norm_num)

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma integral_norm_le_L2_norm {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : L2Variable Ω P H) : ∫ ω, ‖X ω‖ ∂(P : Measure Ω) ≤ ‖X‖ := by
  have hle : eLpNorm (⇑X) 1 (P : Measure Ω) ≤ eLpNorm (⇑X) 2 (P : Measure Ω) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h1 : ∫ ω, ‖X ω‖ ∂(P : Measure Ω) = (eLpNorm (⇑X) 1 (P : Measure Ω)).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      (integrable_norm_of_memLp2 P (Lp.memLp X))]
    · rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    · exact Lp.aestronglyMeasurable X
  have h2 : ‖X‖ = (eLpNorm (⇑X) 2 (P : Measure Ω)).toReal := Lp.norm_def X
  rw [h1, h2]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top X).ne hle

/-- Continuous linear expectation operator `L²(Ω, P; H) →L[ℝ] H`. -/
def expectationCLM {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    L2Variable Ω P H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun Y ↦ ∫ ω, Y ω ∂(P : Measure Ω)
      map_add' := fun Y Z ↦ by
        have hadd := integral_add (integrable_norm_of_memLp2 P (Lp.memLp Y))
          (integrable_norm_of_memLp2 P (Lp.memLp Z))
        rw [← hadd]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add Y Z] with ω h
        rw [h]; rfl
      map_smul' := fun c Y ↦ by
        have hsmul : c • (∫ ω, Y ω ∂(P : Measure Ω)) = ∫ ω, c • Y ω ∂(P : Measure Ω) :=
          (integral_smul c (⇑Y)).symm
        rw [RingHom.id_apply, hsmul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c Y] with ω h
        rw [h]; rfl }
    1
    fun Y ↦ by
      rw [one_mul]
      exact (norm_integral_le_integral_norm _).trans (integral_norm_le_L2_norm P Y)

/-- Real second moment `∫ ‖x‖² dμ` on `P₂(H)`. -/
def secondMoment (μ : WassersteinTwoProbability (0 : H)) : ℝ :=
  ∫ x : H, ‖x‖ ^ 2 ∂(μ.toProbabilityMeasure : Measure H)

theorem secondMoment_law {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : L2Variable Ω P H) : secondMoment (law P X) = ‖X‖ ^ 2 := by
  unfold secondMoment
  rw [law_toMeasure, integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop)]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact (real_inner_self_eq_norm_sq (X ω)).symm

/-- The squared-norm energy `∫ ‖x‖² dμ` has coherent Hilbert Lions gradient `x ↦ (2 : ℝ) • x`. -/
theorem hasHilbertLionsDerivativeAt_secondMoment (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt secondMoment μ (fun x ↦ (2 : ℝ) • x) := by
  constructor
  intro Ω _ P X _
  refine ⟨(2 : ℝ) • X, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (2 : ℝ) X] with ω hs
    rw [hs]; rfl
  · unfold HasLiftDerivativeAt pairing
    have heq : innerSL ℝ ((2 : ℝ) • X) = 2 • innerSL ℝ X := by
      simp only [two_smul, map_add]
    rw [heq]
    simpa only [secondMoment_law] using (hasStrictFDerivAt_norm_sq X).hasFDerivAt

/-- Inner product functional `μ ↦ ∫ ⟨a, x⟩ dμ` for any `a : H`. -/
def innerPairingEnergy (a : H) (μ : WassersteinTwoProbability (0 : H)) : ℝ :=
  ∫ x : H, inner ℝ a x ∂(μ.toProbabilityMeasure : Measure H)

theorem innerPairingEnergy_law {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (a : H) (X : L2Variable Ω P H) :
    innerPairingEnergy a (law P X) =
      pairing P (Lp.const 2 (P : Measure Ω) a) X := by
  unfold innerPairingEnergy
  rw [law_toMeasure, integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop)]
  rw [pairing, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) a] with ω hc
  rw [hc]; rfl

/-- The linear functional `μ ↦ ∫ ⟨a, x⟩ dμ` has constant Hilbert Lions derivative `a`. -/
theorem hasHilbertLionsDerivativeAt_innerPairingEnergy (a : H)
    (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt (innerPairingEnergy a) μ (fun _ ↦ a) := by
  constructor
  intro Ω _ P X _
  refine ⟨Lp.const 2 (P : Measure Ω) a, Lp.coeFn_const 2 (P : Measure Ω) a, ?_⟩
  unfold HasLiftDerivativeAt
  have hfun : (fun Y : L2Variable Ω P H ↦ innerPairingEnergy a (law P Y)) =
      pairing P (Lp.const 2 (P : Measure Ω) a) := funext (innerPairingEnergy_law P a)
  rw [hfun]
  exact (pairing P (Lp.const 2 (P : Measure Ω) a)).hasFDerivAt

/-- Bochner mean vector `∫ x dμ` on `P₂(H)`. -/
def meanVec (μ : WassersteinTwoProbability (0 : H)) : H :=
  ∫ x : H, x ∂(μ.toProbabilityMeasure : Measure H)

/-- Scalar variance `∫ ‖x‖² dμ - ‖∫ x dμ‖²` on `P₂(H)`. -/
def variance (μ : WassersteinTwoProbability (0 : H)) : ℝ :=
  secondMoment μ - ‖meanVec μ‖ ^ 2

theorem meanVec_law {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : L2Variable Ω P H) : meanVec (law P X) = expectationCLM P X := by
  unfold meanVec
  rw [law_toMeasure]
  exact integral_map (Lp.aestronglyMeasurable X).aemeasurable
    measurable_id.aestronglyMeasurable

/-- The `H`-valued variance `∫ ‖x‖² dμ - ‖∫ x dμ‖²` has coherent Lions gradient
`x ↦ (2 : ℝ) • (x - meanVec μ)`. -/
@[main_result, folklore]
theorem hasHilbertLionsDerivativeAt_variance [CompleteSpace H]
    (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt variance μ (fun x ↦ (2 : ℝ) • (x - meanVec μ)) := by
  constructor
  intro Ω _ P X hX
  let m : H := meanVec μ
  let Mconst : L2Variable Ω P H := Lp.const 2 (P : Measure Ω) m
  let G : L2Variable Ω P H := (2 : ℝ) • (X - Mconst)
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (2 : ℝ) (X - Mconst), Lp.coeFn_sub X Mconst,
      Lp.coeFn_const 2 (P : Measure Ω) m] with ω hs hsub hc
    change ((2 : ℝ) • (X - Mconst)) ω = _
    rw [hs]; simp only [Pi.smul_apply]
    rw [hsub]; simp only [Pi.sub_apply]
    rw [hc]; rfl
  · unfold HasLiftDerivativeAt
    have hmean_eq : expectationCLM P X = m := by rw [← meanVec_law, hX]
    have hmean_sq : HasFDerivAt (fun Y : L2Variable Ω P H ↦ ‖meanVec (law P Y)‖ ^ 2)
        ((2 : ℝ) • pairing P Mconst) X := by
      have hf := (hasStrictFDerivAt_norm_sq (expectationCLM P X)).hasFDerivAt.comp X
        (expectationCLM P).hasFDerivAt
      convert! hf using 1
      · funext Y
        dsimp only [Function.comp_def]
        rw [meanVec_law]
      · ext Z
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, two_smul,
          add_apply, innerSL_apply_apply, hmean_eq, pairing]
        have hlin : inner ℝ m (expectationCLM P Z) = pairing P Mconst Z := by
          change inner ℝ m (∫ ω, Z ω ∂(P : Measure Ω)) = _
          rw [← integral_inner (integrable_norm_of_memLp2 P (Lp.memLp Z))]
          rw [pairing, innerSL_apply_apply, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) m] with ω hc
          rw [hc]; rfl
        rw [hlin, pairing, innerSL_apply_apply]
    have hsec : HasFDerivAt (fun Y : L2Variable Ω P H ↦ secondMoment (law P Y))
        (pairing P ((2 : ℝ) • X)) X := by
      have hsq := (hasStrictFDerivAt_norm_sq X).hasFDerivAt
      convert! hsq using 1
      · funext Y; exact secondMoment_law P Y
      · ext Z; simp [pairing, two_smul]
    have hsub := hsec.sub hmean_sq
    convert! hsub using 1
    ext Z
    simp only [G, pairing, innerSL_apply_apply, sub_apply, add_apply, two_smul,
      inner_add_left, inner_sub_left]
    ring

end StandardFunctionals

section PotentialAndInteraction

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma abs_sub_linear_le_of_lipschitzGrad {F : H → ℝ} {gradF : H → H} {L : NNReal}
    (hF : ∀ x : H, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hgrad : LipschitzWith L gradF) (x z : H) :
    |F (x + z) - F x - inner ℝ (gradF x) z| ≤ (L : ℝ) * ‖z‖ ^ 2 := by
  let g (t : ℝ) : ℝ := F (x + t • z) - t * inner ℝ (gradF x) z
  have hg (t : ℝ) : HasDerivAt g (inner ℝ (gradF (x + t • z) - gradF x) z) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • z) z t := by
      simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const z).const_add x
    have hf : HasDerivAt (fun s : ℝ ↦ F (x + s • z)) (inner ℝ (gradF (x + t • z)) z) t := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hF (x + t • z)).comp_hasDerivAt t hline
    have hl : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradF x) z) (inner ℝ (gradF x) z) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradF x) z)
    convert! hf.sub hl using 1
    rw [inner_sub_left]
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖inner ℝ (gradF (x + t • z) - gradF x) z‖ ≤ (L : ℝ) * ‖z‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    calc |inner ℝ (gradF (x + t • z) - gradF x) z|
        ≤ ‖gradF (x + t • z) - gradF x‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖(x + t • z) - x‖) * ‖z‖ := by
          gcongr
          simpa [dist_eq_norm] using hgrad.dist_le_mul (x + t • z) x
      _ = (L : ℝ) * (|t| * ‖z‖) * ‖z‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ (L : ℝ) * (1 * ‖z‖) * ‖z‖ := by
          gcongr
          rw [abs_of_nonneg ht.1]
          exact ht.2.le
      _ = (L : ℝ) * ‖z‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hg t).hasDerivWithinAt) hbound 1 (by simp : (1 : ℝ) ∈ Icc 0 1)
  have h1 : g 1 - g 0 = F (x + z) - F x - inner ℝ (gradF x) z := by
    simp only [g, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero]
    ring
  rw [h1, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  exact hmvt

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma grad_norm_le_of_lipschitzGrad {gradF : H → H} {L : NNReal}
    (hgrad : LipschitzWith L gradF) (x : H) :
    ‖gradF x‖ ≤ ‖gradF 0‖ + (L : ℝ) * ‖x‖ := by
  have h := hgrad.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at h
  calc ‖gradF x‖ = ‖(gradF x - gradF 0) + gradF 0‖ := by simp
    _ ≤ ‖gradF x - gradF 0‖ + ‖gradF 0‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖x‖ + ‖gradF 0‖ := by linarith
    _ = ‖gradF 0‖ + (L : ℝ) * ‖x‖ := add_comm _ _

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma abs_val_le_quadratic_of_lipschitzGrad {F : H → ℝ} {gradF : H → H} {L : NNReal}
    (hF : ∀ x : H, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hgrad : LipschitzWith L gradF) (x : H) :
    |F x| ≤ |F 0| + ‖gradF 0‖ * ‖x‖ + (L : ℝ) * ‖x‖ ^ 2 := by
  have hrem := abs_sub_linear_le_of_lipschitzGrad hF hgrad 0 x
  rw [zero_add] at hrem
  have hlin : |inner ℝ (gradF 0) x| ≤ ‖gradF 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
  calc |F x|
      = |(F x - F 0 - inner ℝ (gradF 0) x) + (F 0 + inner ℝ (gradF 0) x)| := by ring_nf
    _ ≤ |F x - F 0 - inner ℝ (gradF 0) x| + |F 0 + inner ℝ (gradF 0) x| := abs_add_le _ _
    _ ≤ (L : ℝ) * ‖x‖ ^ 2 + (|F 0| + |inner ℝ (gradF 0) x|) :=
        add_le_add hrem (abs_add_le _ _)
    _ ≤ |F 0| + ‖gradF 0‖ * ‖x‖ + (L : ℝ) * ‖x‖ ^ 2 := by linarith

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma memLp_comp_of_lipschitz {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {gradF : H → H} {L : NNReal} (hgrad : LipschitzWith L gradF) (X : L2Variable Ω P H) :
    MemLp (fun ω ↦ gradF (X ω)) 2 (P : Measure Ω) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ gradF (X ω)) (P : Measure Ω) :=
    hgrad.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X)
  have hc : MemLp (fun _ : Ω ↦ ‖gradF 0‖) 2 (P : Measure Ω) := memLp_const _
  have hdom : MemLp (fun ω ↦ ‖gradF 0‖ + (L : ℝ) * ‖X ω‖) 2 (P : Measure Ω) :=
    hc.add ((Lp.memLp X).norm.const_mul (L : ℝ))
  refine hdom.mono hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact grad_norm_le_of_lipschitzGrad hgrad (X ω)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma integrable_comp_of_lipschitzGrad {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {F : H → ℝ} {gradF : H → H} {L : NNReal}
    (hF : ∀ x : H, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hgrad : LipschitzWith L gradF) (X : L2Variable Ω P H) :
    Integrable (fun ω ↦ F (X ω)) (P : Measure Ω) := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hmeas : AEStronglyMeasurable (fun ω ↦ F (X ω)) (P : Measure Ω) :=
    hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X)
  have hc : Integrable (fun _ : Ω ↦ |F 0|) (P : Measure Ω) := integrable_const _
  have hdom : Integrable (fun ω ↦ |F 0| + ‖gradF 0‖ * ‖X ω‖ + (L : ℝ) * ‖X ω‖ ^ 2)
      (P : Measure Ω) :=
    (hc.add ((integrable_norm_of_memLp2 P (Lp.memLp X)).norm.const_mul _)).add
      (((Lp.memLp X).norm.integrable_sq).const_mul _)
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_val_le_quadratic_of_lipschitzGrad hF hgrad (X ω)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma integrable_inner_of_memLp2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ inner ℝ (f ω) (g ω)) μ :=
    hf.aestronglyMeasurable.inner hg.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) μ :=
    hf.norm.integrable_sq.add hg.norm.integrable_sq
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |inner ℝ (f ω) (g ω)| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), sq_nonneg (‖f ω‖), sq_nonneg (‖g ω‖)]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma isLittleO_const_norm_sq {E : Type*} [NormedAddCommGroup E] (C : ℝ) :
    (fun Z : E ↦ C * ‖Z‖ ^ 2) =o[𝓝 (0 : E)] fun Z ↦ ‖Z‖ := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨ε / (|C| + 1), div_pos hε hC, fun {Z} hZ ↦ ?_⟩
  rw [dist_zero_right] at hZ
  have hnn : 0 ≤ ‖Z‖ := norm_nonneg Z
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn,
    Real.norm_of_nonneg hnn]
  have hCZ : |C| * ‖Z‖ ≤ (|C| + 1) * ‖Z‖ := by gcongr; linarith
  have hεZ : (|C| + 1) * ‖Z‖ ≤ ε := (le_div_iff₀ hC |>.mp hZ.le).trans_eq' (mul_comm _ _)
  calc |C| * ‖Z‖ ^ 2 = (|C| * ‖Z‖) * ‖Z‖ := by ring
    _ ≤ ε * ‖Z‖ := mul_le_mul_of_nonneg_right (hCZ.trans hεZ) hnn

omit [SecondCountableTopology H] in
/-- Quadratic `L²`-Taylor remainder bound for any `C^{1,1}` potential energy lift
`∫ V d(law P X)`. -/
theorem potentialEnergy_lift_error_le {V : H → ℝ} {gradV : H → H} {L : NNReal}
    (hV : ∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hgradV : LipschitzWith L gradV) {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X G Z : L2Variable Ω P H) (hG : ∀ᵐ ω ∂(P : Measure Ω), G ω = gradV (X ω)) :
    ‖(∫ x, V x ∂((law P (X + Z)).toProbabilityMeasure : Measure H)) -
      (∫ x, V x ∂((law P X).toProbabilityMeasure : Measure H)) -
      pairing P G Z‖ ≤ (L : ℝ) * ‖Z‖ ^ 2 := by
  have hmem : MemLp (fun ω ↦ gradV (X ω)) 2 (P : Measure Ω) :=
    memLp_comp_of_lipschitz P hgradV X
  have hcont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV x).continuousAt
  have hXZ_law : (∫ x, V x ∂((law P (X + Z)).toProbabilityMeasure : Measure H)) =
      ∫ ω, V (X ω + Z ω) ∂(P : Measure Ω) := by
    rw [law_toMeasure, integral_map (Lp.aestronglyMeasurable (X + Z)).aemeasurable
      hcont.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add X Z] with ω h
    rw [h]; rfl
  have hX_law : (∫ x, V x ∂((law P X).toProbabilityMeasure : Measure H)) =
      ∫ ω, V (X ω) ∂(P : Measure Ω) := by
    rw [law_toMeasure]
    exact integral_map (Lp.aestronglyMeasurable X).aemeasurable hcont.aestronglyMeasurable
  have hG_law : pairing P G Z = ∫ ω, inner ℝ (gradV (X ω)) (Z ω) ∂(P : Measure Ω) := by
    rw [pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG] with ω h
    rw [h]
  have hi1 : Integrable (fun ω ↦ V (X ω + Z ω)) (P : Measure Ω) := by
    have := integrable_comp_of_lipschitzGrad P hV hgradV (X + Z)
    refine this.congr ?_
    filter_upwards [Lp.coeFn_add X Z] with ω h
    rw [h]; rfl
  have hi2 : Integrable (fun ω ↦ V (X ω)) (P : Measure Ω) :=
    integrable_comp_of_lipschitzGrad P hV hgradV X
  have hi3 : Integrable (fun ω ↦ inner ℝ (gradV (X ω)) (Z ω)) (P : Measure Ω) :=
    integrable_inner_of_memLp2 (P : Measure Ω) hmem (Lp.memLp Z)
  have hdiff1 : (∫ ω, V (X ω + Z ω) ∂(P : Measure Ω)) - (∫ ω, V (X ω) ∂(P : Measure Ω)) =
      ∫ ω, (V (X ω + Z ω) - V (X ω)) ∂(P : Measure Ω) := (integral_sub hi1 hi2).symm
  have hdiff2 : (∫ ω, (V (X ω + Z ω) - V (X ω)) ∂(P : Measure Ω)) -
        (∫ ω, inner ℝ (gradV (X ω)) (Z ω) ∂(P : Measure Ω)) =
      ∫ ω, ((V (X ω + Z ω) - V (X ω)) - inner ℝ (gradV (X ω)) (Z ω)) ∂(P : Measure Ω) :=
    (integral_sub (hi1.sub hi2) hi3).symm
  rw [hXZ_law, hX_law, hG_law, hdiff1, hdiff2]
  calc ‖∫ ω, ((V (X ω + Z ω) - V (X ω)) - inner ℝ (gradV (X ω)) (Z ω)) ∂(P : Measure Ω)‖
      ≤ ∫ ω, ‖(V (X ω + Z ω) - V (X ω)) - inner ℝ (gradV (X ω)) (Z ω)‖ ∂(P : Measure Ω) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (L : ℝ) * ‖Z ω‖ ^ 2 ∂(P : Measure Ω) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (((Lp.memLp Z).norm.integrable_sq).const_mul _) (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_sub_linear_le_of_lipschitzGrad hV hgradV (X ω) (Z ω)
    _ = (L : ℝ) * ‖Z‖ ^ 2 := by
        rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        exact (real_inner_self_eq_norm_sq (Z ω)).symm

omit [SecondCountableTopology H] in
/-- Any `C^{1,1}` potential energy `∫ V(x) dμ` on an arbitrary separable real Hilbert space `H`
has coherent Hilbert Lions gradient `∇V` (`20.20`). This differs from `[carmona2018]` by
assuming a global Lipschitz gradient on `H` and bundling the second moment in
`WassersteinTwoProbability (0 : H)`. -/
@[main_result, cite carmona2018 "Example 1 / Potential energy Lions derivative"
  (relation := adapted)]
theorem hasHilbertLionsDerivativeAt_potentialEnergy
    {V : H → ℝ} {gradV : H → H} {L : NNReal}
    (hV : ∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hgradV : LipschitzWith L gradV) (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt
      (fun η : WassersteinTwoProbability (0 : H) ↦
        ∫ x : H, V x ∂(η.toProbabilityMeasure : Measure H))
      μ gradV := by
  constructor
  intro Ω _ P X _
  have hmem : MemLp (fun ω ↦ gradV (X ω)) 2 (P : Measure Ω) :=
    memLp_comp_of_lipschitz P hgradV X
  refine ⟨hmem.toLp (fun ω ↦ gradV (X ω)), hmem.coeFn_toLp, ?_⟩
  unfold HasLiftDerivativeAt
  let G : L2Variable Ω P H := hmem.toLp (fun ω ↦ gradV (X ω))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.trans_isBigO ?_ (Asymptotics.isBigO_refl _ _)
  exact Asymptotics.isLittleO_iff.mpr fun c hc ↦
    (Asymptotics.isLittleO_iff.mp (isLittleO_const_norm_sq (L : ℝ)) hc).mono fun Z hZ ↦
      (potentialEnergy_lift_error_le hV hgradV P X G Z hmem.coeFn_toLp).trans (by
        have hnn : 0 ≤ (L : ℝ) * ‖Z‖ ^ 2 := by positivity
        simpa [Real.norm_of_nonneg hnn] using hZ)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma integrable_interaction_kernel {W : H → ℝ} {gradW : H → H} {L : NNReal}
    (hW : ∀ u : H, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW : LipschitzWith L gradW) {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : L2Variable Ω P H) :
    Integrable (fun p : Ω × Ω ↦ W (X p.1 - X p.2)) ((P : Measure Ω).prod (P : Measure Ω)) := by
  have hcont : Continuous W := continuous_iff_continuousAt.mpr fun u ↦ (hW u).continuousAt
  have hmeas : AEStronglyMeasurable (fun p : Ω × Ω ↦ W (X p.1 - X p.2))
      ((P : Measure Ω).prod (P : Measure Ω)) :=
    hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable X).comp_fst.sub (Lp.aestronglyMeasurable X).comp_snd)
  have hx1 : Integrable (fun p : Ω × Ω ↦ ‖X p.1‖) ((P : Measure Ω).prod (P : Measure Ω)) :=
    (integrable_norm_of_memLp2 P (Lp.memLp X)).norm.comp_fst (P : Measure Ω)
  have hx2 : Integrable (fun p : Ω × Ω ↦ ‖X p.2‖) ((P : Measure Ω).prod (P : Measure Ω)) :=
    (integrable_norm_of_memLp2 P (Lp.memLp X)).norm.comp_snd (P : Measure Ω)
  have hx1_sq : Integrable (fun p : Ω × Ω ↦ ‖X p.1‖ ^ 2)
      ((P : Measure Ω).prod (P : Measure Ω)) :=
    ((Lp.memLp X).norm.integrable_sq).comp_fst (P : Measure Ω)
  have hx2_sq : Integrable (fun p : Ω × Ω ↦ ‖X p.2‖ ^ 2)
      ((P : Measure Ω).prod (P : Measure Ω)) :=
    ((Lp.memLp X).norm.integrable_sq).comp_snd (P : Measure Ω)
  have hdom : Integrable (fun p : Ω × Ω ↦
      |W 0| + ‖gradW 0‖ * (‖X p.1‖ + ‖X p.2‖) + (L : ℝ) * (2 * ‖X p.1‖ ^ 2 + 2 * ‖X p.2‖ ^ 2))
      ((P : Measure Ω).prod (P : Measure Ω)) :=
    ((integrable_const _).add ((hx1.add hx2).const_mul _)).add
      (((hx1_sq.const_mul 2).add (hx2_sq.const_mul 2)).const_mul _)
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have h0 := abs_val_le_quadratic_of_lipschitzGrad hW hgradW (X p.1 - X p.2)
  have hn : ‖X p.1 - X p.2‖ ≤ ‖X p.1‖ + ‖X p.2‖ := norm_sub_le _ _
  have hsq : ‖X p.1 - X p.2‖ ^ 2 ≤ 2 * ‖X p.1‖ ^ 2 + 2 * ‖X p.2‖ ^ 2 := by
    have hnn12 : 0 ≤ ‖X p.1 - X p.2‖ := norm_nonneg _
    have hnn1 : 0 ≤ ‖X p.1‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖X p.2‖ := norm_nonneg _
    have h1 := sq_le_sq' (by linarith) hn
    have hdiff := sq_nonneg (‖X p.1‖ - ‖X p.2‖)
    nlinarith [hdiff]
  calc |W (X p.1 - X p.2)|
      ≤ |W 0| + ‖gradW 0‖ * ‖X p.1 - X p.2‖ + (L : ℝ) * ‖X p.1 - X p.2‖ ^ 2 := h0
    _ ≤ |W 0| + ‖gradW 0‖ * (‖X p.1‖ + ‖X p.2‖) +
        (L : ℝ) * (2 * ‖X p.1‖ ^ 2 + 2 * ‖X p.2‖ ^ 2) := by
      have hL : (0 : ℝ) ≤ (L : ℝ) := L.2
      have hg0 : (0 : ℝ) ≤ ‖gradW 0‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hn hg0, mul_le_mul_of_nonneg_left hsq hL]

/-- Pairwise interaction energy `∬ W(x - y) dμ(y) dμ(x)` on `P₂(H)`. -/
def interactionEnergy (W : H → ℝ) (μ : WassersteinTwoProbability (0 : H)) : ℝ :=
  ∫ x : H, ∫ y : H, W (x - y) ∂(μ.toProbabilityMeasure : Measure H)
    ∂(μ.toProbabilityMeasure : Measure H)

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma norm_grad_sub_grad_le {gradW : H → H} {L : NNReal}
    (hgradW : LipschitzWith L gradW) (x y : H) :
    ‖gradW (x - y) - gradW (y - x)‖ ≤ 2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ‖y‖) := by
  have h1 := grad_norm_le_of_lipschitzGrad hgradW (x - y)
  have h2 := grad_norm_le_of_lipschitzGrad hgradW (y - x)
  have hxy : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
  have hyx : ‖y - x‖ ≤ ‖x‖ + ‖y‖ := by rw [norm_sub_rev]; exact norm_sub_le _ _
  have hL : (0 : ℝ) ≤ (L : ℝ) := L.2
  calc ‖gradW (x - y) - gradW (y - x)‖
      ≤ ‖gradW (x - y)‖ + ‖gradW (y - x)‖ := norm_sub_le _ _
    _ ≤ (‖gradW 0‖ + (L : ℝ) * ‖x - y‖) + (‖gradW 0‖ + (L : ℝ) * ‖y - x‖) :=
        add_le_add h1 h2
    _ ≤ (‖gradW 0‖ + (L : ℝ) * (‖x‖ + ‖y‖)) + (‖gradW 0‖ + (L : ℝ) * (‖x‖ + ‖y‖)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hL))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hyx hL))
    _ = 2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ‖y‖) := by ring

private lemma continuous_interactionGrad {gradW : H → H} {L : NNReal}
    (hgradW : LipschitzWith L gradW) (μ : WassersteinTwoProbability (0 : H)) :
    Continuous (fun x : H ↦ ∫ y : H, (gradW (x - y) - gradW (y - x))
      ∂(μ.toProbabilityMeasure : Measure H)) := by
  let μm : Measure H := (μ.toProbabilityMeasure : Measure H)
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hcont_pt : ∀ᵐ y ∂μm, ContinuousAt (fun x ↦ gradW (x - y) - gradW (y - x)) x₀ :=
    ae_of_all _ fun y ↦
      ((hgradW.continuous.comp (continuous_id.sub continuous_const)).sub
        (hgradW.continuous.comp (continuous_const.sub continuous_id))).continuousAt
  have hmeas_near : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun y ↦ gradW (x - y) - gradW (y - x)) μm :=
    Filter.Eventually.of_forall fun x ↦
      ((hgradW.continuous.comp (continuous_const.sub continuous_id)).sub
        (hgradW.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hbound_near : ∀ᶠ x in 𝓝 x₀, ∀ᵐ y ∂μm,
      ‖gradW (x - y) - gradW (y - x)‖ ≤
        2 * ‖gradW 0‖ + 2 * (L : ℝ) * ((‖x₀‖ + 1) + ‖y‖) := by
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine ae_of_all _ fun y ↦ ?_
    have hxnorm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith [mem_ball_iff_norm.mp hx]
        _ = ‖x₀‖ + 1 := add_comm _ _
    exact (norm_grad_sub_grad_le hgradW x y).trans (by gcongr)
  have hdom_int : Integrable (fun y : H ↦ 2 * ‖gradW 0‖ + 2 * (L : ℝ) * ((‖x₀‖ + 1) + ‖y‖))
      μm := (integrable_const _).add
    (((integrable_const _).add ((memLp_id μ).integrable (by norm_num)).norm).const_mul _)
  exact continuousAt_of_dominated hmeas_near hbound_near hdom_int hcont_pt

/-- Quadratic `L²`-Taylor remainder bound for any `C^{1,1}` pairwise interaction energy lift. -/
theorem interactionEnergy_lift_error_le [CompleteSpace H]
    {W : H → ℝ} {gradW : H → H} {L : NNReal}
    (hW : ∀ u : H, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW : LipschitzWith L gradW) (μ : WassersteinTwoProbability (0 : H))
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X G Z : L2Variable Ω P H) (hX : law P X = μ)
    (hG : ∀ᵐ ω ∂(P : Measure Ω), G ω =
      ∫ y : H, (gradW (X ω - y) - gradW (y - X ω)) ∂(μ.toProbabilityMeasure : Measure H)) :
    ‖interactionEnergy W (law P (X + Z)) - interactionEnergy W (law P X) -
      pairing P G Z‖ ≤ 4 * (L : ℝ) * ‖Z‖ ^ 2 := by
  let μm : Measure H := (μ.toProbabilityMeasure : Measure H)
  let g (x : H) : H := ∫ y : H, (gradW (x - y) - gradW (y - x)) ∂μm
  have hmem_int (x : H) :
      Integrable (fun y : H ↦ gradW (x - y) - gradW (y - x)) μm := by
    have hcont : Continuous (fun y : H ↦ gradW (x - y) - gradW (y - x)) :=
      (hgradW.continuous.comp (continuous_const.sub continuous_id)).sub
        (hgradW.continuous.comp (continuous_id.sub continuous_const))
    have hmom1 : Integrable (fun y : H ↦ ‖y‖) μm :=
      ((memLp_id μ).integrable (by norm_num)).norm
    have hdom : Integrable (fun y : H ↦ 2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ‖y‖)) μm :=
      (integrable_const _).add (((integrable_const _).add hmom1).const_mul _)
    exact hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ (norm_grad_sub_grad_le hgradW x))
  let P2 : Measure (Ω × Ω) := (P : Measure Ω).prod (P : Measure Ω)
  have hcontW : Continuous W := continuous_iff_continuousAt.mpr fun u ↦ (hW u).continuousAt
  have hint_law (Y : L2Variable Ω P H) :
      interactionEnergy W (law P Y) = ∫ p : Ω × Ω, W (Y p.1 - Y p.2) ∂P2 := by
    unfold interactionEnergy
    rw [law_toMeasure]
    let Ym : Ω → H := (Lp.aestronglyMeasurable Y).aemeasurable.mk Y
    have hYm_ae : (Y : Ω → H) =ᵐ[(P : Measure Ω)] Ym :=
      (Lp.aestronglyMeasurable Y).aemeasurable.ae_eq_mk
    have hYm_meas : Measurable Ym := (Lp.aestronglyMeasurable Y).aemeasurable.measurable_mk
    have hP2_eq : (((P : Measure Ω).map Y).prod ((P : Measure Ω).map Y)) =
        P2.map (fun p : Ω × Ω ↦ (Ym p.1, Ym p.2)) := by
      rw [Measure.map_congr hYm_ae, Measure.map_prod_map (P : Measure Ω) (P : Measure Ω)
        hYm_meas hYm_meas]
      rfl
    have hP2_ae : P2.map (fun p : Ω × Ω ↦ (Ym p.1, Ym p.2)) =
        P2.map (fun p : Ω × Ω ↦ (Y p.1, Y p.2)) := by
      refine Measure.map_congr ?_
      have h1 := Measure.quasiMeasurePreserving_fst (μ := (P : Measure Ω))
        (ν := (P : Measure Ω)) |>.ae hYm_ae
      have h2 := Measure.quasiMeasurePreserving_snd (μ := (P : Measure Ω))
        (ν := (P : Measure Ω)) |>.ae hYm_ae
      filter_upwards [h1, h2] with p hp1 hp2
      exact Prod.ext hp1.symm hp2.symm
    have hW_int_map : Integrable (fun z : H × H ↦ W (z.1 - z.2))
        (((P : Measure Ω).map Y).prod ((P : Measure Ω).map Y)) := by
      rw [hP2_eq, hP2_ae]
      have hW_comp : Integrable ((fun z : H × H ↦ W (z.1 - z.2)) ∘
          (fun p : Ω × Ω ↦ (Y p.1, Y p.2))) P2 :=
        integrable_interaction_kernel hW hgradW P Y
      exact (integrable_map_measure
        (hcontW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        ((Lp.aestronglyMeasurable Y).aemeasurable.comp_fst.prodMk
          (Lp.aestronglyMeasurable Y).aemeasurable.comp_snd)).mpr hW_comp
    rw [← integral_prod (fun z : H × H ↦ W (z.1 - z.2)) hW_int_map, hP2_eq, hP2_ae]
    exact integral_map ((Lp.aestronglyMeasurable Y).aemeasurable.comp_fst.prodMk
      (Lp.aestronglyMeasurable Y).aemeasurable.comp_snd)
      (hcontW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hi_XZ : Integrable (fun p : Ω × Ω ↦ W ((X p.1 + Z p.1) - (X p.2 + Z p.2))) P2 := by
    refine (integrable_interaction_kernel hW hgradW P (X + Z)).congr ?_
    have h1 := Measure.quasiMeasurePreserving_fst (μ := (P : Measure Ω))
      (ν := (P : Measure Ω)) |>.ae (Lp.coeFn_add X Z)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := (P : Measure Ω))
      (ν := (P : Measure Ω)) |>.ae (Lp.coeFn_add X Z)
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [hp1, hp2]; rfl
  have hi_X : Integrable (fun p : Ω × Ω ↦ W (X p.1 - X p.2)) P2 :=
    integrable_interaction_kernel hW hgradW P X
  have hmem_gradX : MemLp (fun p : Ω × Ω ↦ gradW (X p.1 - X p.2)) 2 P2 := by
    have hmeas : AEStronglyMeasurable (fun p : Ω × Ω ↦ gradW (X p.1 - X p.2)) P2 :=
      hgradW.continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable X).comp_fst.sub (Lp.aestronglyMeasurable X).comp_snd)
    have hc0 : MemLp (fun _ : Ω × Ω ↦ ‖gradW 0‖) 2 P2 := memLp_const _
    have hX1 : MemLp (fun p : Ω × Ω ↦ ‖X p.1‖) 2 P2 :=
      (Lp.memLp X).norm.comp_fst (P : Measure Ω)
    have hX2 : MemLp (fun p : Ω × Ω ↦ ‖X p.2‖) 2 P2 :=
      (Lp.memLp X).norm.comp_snd (P : Measure Ω)
    have hdom : MemLp (fun p : Ω × Ω ↦ ‖gradW 0‖ + (L : ℝ) * (‖X p.1‖ + ‖X p.2‖)) 2 P2 :=
      hc0.add ((hX1.add hX2).const_mul _)
    refine hdom.mono hmeas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖gradW (X p.1 - X p.2)‖ ≤ ‖gradW 0‖ + (L : ℝ) * ‖X p.1 - X p.2‖ :=
          grad_norm_le_of_lipschitzGrad hgradW _
      _ ≤ ‖gradW 0‖ + (L : ℝ) * (‖X p.1‖ + ‖X p.2‖) := by gcongr; exact norm_sub_le _ _
  have hZ1_mem : MemLp (fun p : Ω × Ω ↦ Z p.1) 2 P2 :=
    (Lp.memLp Z).comp_fst (P : Measure Ω)
  have hZ2_mem : MemLp (fun p : Ω × Ω ↦ Z p.2) 2 P2 :=
    (Lp.memLp Z).comp_snd (P : Measure Ω)
  have hi_lin1 : Integrable (fun p : Ω × Ω ↦ inner ℝ (gradW (X p.1 - X p.2)) (Z p.1)) P2 :=
    integrable_inner_of_memLp2 P2 hmem_gradX hZ1_mem
  have hi_lin2 : Integrable (fun p : Ω × Ω ↦ inner ℝ (gradW (X p.1 - X p.2)) (Z p.2)) P2 :=
    integrable_inner_of_memLp2 P2 hmem_gradX hZ2_mem
  have hi_lin : Integrable (fun p : Ω × Ω ↦
      inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2)) P2 := by
    have hd := hi_lin1.sub hi_lin2
    refine hd.congr (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.sub_apply, inner_sub_right]
  have hpair_eq : pairing P G Z =
      ∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2) ∂P2 := by
    have hi_lin2' : Integrable
        (fun p : Ω × Ω ↦ inner ℝ (gradW (X p.2 - X p.1)) (Z p.1)) P2 := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_swap (μ := (P : Measure Ω))
          (ν := (P : Measure Ω))).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mpr hi_lin2
    have hswap : ∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.2) ∂P2 =
        ∫ p : Ω × Ω, inner ℝ (gradW (X p.2 - X p.1)) (Z p.1) ∂P2 := by
      rw [integral_prod _ hi_lin2, integral_prod_symm _ hi_lin2']
    have hlin_split :
        ∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2) ∂P2 =
          ∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2) - gradW (X p.2 - X p.1)) (Z p.1) ∂P2 := by
      simp_rw [inner_sub_right]
      have hd1 : (∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.1) ∂P2) -
          (∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.2) ∂P2) =
          ∫ p : Ω × Ω, (inner ℝ (gradW (X p.1 - X p.2)) (Z p.1) -
            inner ℝ (gradW (X p.1 - X p.2)) (Z p.2)) ∂P2 :=
        (integral_sub hi_lin1 hi_lin2).symm
      have hd2 : (∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.1) ∂P2) -
          (∫ p : Ω × Ω, inner ℝ (gradW (X p.2 - X p.1)) (Z p.1) ∂P2) =
          ∫ p : Ω × Ω, (inner ℝ (gradW (X p.1 - X p.2)) (Z p.1) -
            inner ℝ (gradW (X p.2 - X p.1)) (Z p.1)) ∂P2 :=
        (integral_sub hi_lin1 hi_lin2').symm
      rw [← hd1, hswap, hd2]
      congr 1; ext p; rw [inner_sub_left]
    rw [hlin_split]
    have hmem_gradX_swap : MemLp (fun p : Ω × Ω ↦ gradW (X p.2 - X p.1)) 2 P2 := by
      simpa [Function.comp_def] using
        hmem_gradX.comp_measurePreserving
          (Measure.measurePreserving_swap (μ := (P : Measure Ω)) (ν := (P : Measure Ω)))
    have hker_int : Integrable (fun p : Ω × Ω ↦
        inner ℝ (gradW (X p.1 - X p.2) - gradW (X p.2 - X p.1)) (Z p.1)) P2 :=
      integrable_inner_of_memLp2 P2 (hmem_gradX.sub hmem_gradX_swap) hZ1_mem
    rw [integral_prod _ hker_int]
    have hslice : ∀ᵐ ω₁ ∂(P : Measure Ω),
        (∫ ω₂, inner ℝ (gradW (X ω₁ - X ω₂) - gradW (X ω₂ - X ω₁)) (Z ω₁) ∂(P : Measure Ω)) =
          inner ℝ (g (X ω₁)) (Z ω₁) := by
      filter_upwards with ω₁
      have hslice_int : Integrable
          (fun ω₂ ↦ gradW (X ω₁ - X ω₂) - gradW (X ω₂ - X ω₁)) (P : Measure Ω) := by
        have hmi := hmem_int (X ω₁)
        change Integrable (fun y ↦ gradW (X ω₁ - y) - gradW (y - X ω₁))
          ((μ.toProbabilityMeasure : Measure H)) at hmi
        rw [← hX, law_toMeasure] at hmi
        exact (integrable_map_measure (by
          have hcont : Continuous (fun y : H ↦ gradW (X ω₁ - y) - gradW (y - X ω₁)) :=
            (hgradW.continuous.comp (continuous_const.sub continuous_id)).sub
              (hgradW.continuous.comp (continuous_id.sub continuous_const))
          exact hcont.aestronglyMeasurable)
          (Lp.aestronglyMeasurable X).aemeasurable).mp hmi
      trans ∫ ω₂, inner ℝ (Z ω₁) (gradW (X ω₁ - X ω₂) - gradW (X ω₂ - X ω₁)) ∂(P : Measure Ω)
      · congr 1; ext ω₂; exact real_inner_comm _ _
      · rw [integral_inner hslice_int, real_inner_comm]
        congr 1
        dsimp [g, μm]
        rw [← hX, law_toMeasure, integral_map (Lp.aestronglyMeasurable X).aemeasurable]
        have hcont : Continuous (fun y : H ↦ gradW (X ω₁ - y) - gradW (y - X ω₁)) :=
          (hgradW.continuous.comp (continuous_const.sub continuous_id)).sub
            (hgradW.continuous.comp (continuous_id.sub continuous_const))
        exact hcont.aestronglyMeasurable
    rw [integral_congr_ae hslice, pairing, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG] with ω h
    rw [h]
  rw [hint_law (X + Z), hint_law X, hpair_eq]
  have hXZ_eq : ∫ p : Ω × Ω, W ((X + Z) p.1 - (X + Z) p.2) ∂P2 =
      ∫ p : Ω × Ω, W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) ∂P2 := by
    refine integral_congr_ae ?_
    have h1 := Measure.quasiMeasurePreserving_fst (μ := (P : Measure Ω))
      (ν := (P : Measure Ω)) |>.ae (Lp.coeFn_add X Z)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := (P : Measure Ω))
      (ν := (P : Measure Ω)) |>.ae (Lp.coeFn_add X Z)
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [hp1, hp2]; rfl
  have hd_main1 : (∫ p : Ω × Ω, W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) ∂P2) -
        (∫ p : Ω × Ω, W (X p.1 - X p.2) ∂P2) =
      ∫ p : Ω × Ω, (W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) - W (X p.1 - X p.2)) ∂P2 :=
    (integral_sub hi_XZ hi_X).symm
  have hd_main2 : (∫ p : Ω × Ω, (W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) -
        W (X p.1 - X p.2)) ∂P2) -
        (∫ p : Ω × Ω, inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2) ∂P2) =
      ∫ p : Ω × Ω, ((W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) - W (X p.1 - X p.2)) -
        inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2)) ∂P2 :=
    (integral_sub (hi_XZ.sub hi_X) hi_lin).symm
  rw [hXZ_eq, hd_main1, hd_main2]
  have hZsq : Integrable (fun p : Ω × Ω ↦ 2 * ‖Z p.1‖ ^ 2 + 2 * ‖Z p.2‖ ^ 2) P2 :=
    (((Lp.memLp Z).norm.integrable_sq).comp_fst (P : Measure Ω) |>.const_mul 2).add
      (((Lp.memLp Z).norm.integrable_sq).comp_snd (P : Measure Ω) |>.const_mul 2)
  calc ‖∫ p : Ω × Ω, (W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) - W (X p.1 - X p.2) -
        inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2)) ∂P2‖
      ≤ ∫ p : Ω × Ω, ‖W ((X p.1 + Z p.1) - (X p.2 + Z p.2)) - W (X p.1 - X p.2) -
          inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2)‖ ∂P2 :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : Ω × Ω, (L : ℝ) * (2 * ‖Z p.1‖ ^ 2 + 2 * ‖Z p.2‖ ^ 2) ∂P2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hZsq.const_mul _) (ae_of_all _ fun p ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        have hsub : (X p.1 + Z p.1) - (X p.2 + Z p.2) =
            (X p.1 - X p.2) + (Z p.1 - Z p.2) := by abel
        rw [hsub]
        calc |W ((X p.1 - X p.2) + (Z p.1 - Z p.2)) - W (X p.1 - X p.2) -
              inner ℝ (gradW (X p.1 - X p.2)) (Z p.1 - Z p.2)|
            ≤ (L : ℝ) * ‖Z p.1 - Z p.2‖ ^ 2 :=
              abs_sub_linear_le_of_lipschitzGrad hW hgradW _ _
          _ ≤ (L : ℝ) * (2 * ‖Z p.1‖ ^ 2 + 2 * ‖Z p.2‖ ^ 2) := by
              have hn := norm_sub_le (Z p.1) (Z p.2)
              have hnn12 : 0 ≤ ‖Z p.1 - Z p.2‖ := norm_nonneg _
              have hnn1 : 0 ≤ ‖Z p.1‖ := norm_nonneg _
              have hnn2 : 0 ≤ ‖Z p.2‖ := norm_nonneg _
              have h1 := sq_le_sq' (by linarith) hn
              have hdiff := sq_nonneg (‖Z p.1‖ - ‖Z p.2‖)
              have h2 : ‖Z p.1 - Z p.2‖ ^ 2 ≤ 2 * ‖Z p.1‖ ^ 2 + 2 * ‖Z p.2‖ ^ 2 := by
                nlinarith [hdiff]
              exact mul_le_mul_of_nonneg_left h2 L.2
    _ = 4 * (L : ℝ) * ‖Z‖ ^ 2 := by
        rw [integral_const_mul,
          integral_add (((Lp.memLp Z).norm.integrable_sq).comp_fst (P : Measure Ω) |>.const_mul 2)
            (((Lp.memLp Z).norm.integrable_sq).comp_snd (P : Measure Ω) |>.const_mul 2),
          integral_const_mul, integral_const_mul]
        have hf1 : ∫ p : Ω × Ω, ‖Z p.1‖ ^ 2 ∂P2 = ‖Z‖ ^ 2 := by
          rw [integral_prod _ (((Lp.memLp Z).norm.integrable_sq).comp_fst (P : Measure Ω))]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; ext ω
          exact (real_inner_self_eq_norm_sq (Z ω)).symm
        have hf2 : ∫ p : Ω × Ω, ‖Z p.2‖ ^ 2 ∂P2 = ‖Z‖ ^ 2 := by
          rw [integral_prod_symm _ (((Lp.memLp Z).norm.integrable_sq).comp_snd (P : Measure Ω))]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; ext ω
          exact (real_inner_self_eq_norm_sq (Z ω)).symm
        rw [hf1, hf2]; ring

/-- Any `C^{1,1}` pairwise interaction energy `∬ W(x - y) dμ(y) dμ(x)` on an arbitrary
separable real Hilbert space `H` has coherent Hilbert Lions gradient
`x ↦ ∫ y, (gradW (x - y) - gradW (y - x)) dμ(y)` (`20.20`). This differs from `[carmona2018]`
by assuming global Lipschitz `gradW` on `H` and proving Fubini symmetry in `L²(Ω × Ω; H)`. -/
@[main_result, cite carmona2018 "Example 2 / Pairwise interaction Lions derivative"
  (relation := adapted)]
theorem hasHilbertLionsDerivativeAt_interactionEnergy [CompleteSpace H]
    {W : H → ℝ} {gradW : H → H} {L : NNReal}
    (hW : ∀ u : H, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW : LipschitzWith L gradW) (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt (interactionEnergy W) μ
      (fun x ↦ ∫ y : H, (gradW (x - y) - gradW (y - x))
        ∂(μ.toProbabilityMeasure : Measure H)) := by
  constructor
  intro Ω _ P X hX
  let μm : Measure H := (μ.toProbabilityMeasure : Measure H)
  let g (x : H) : H := ∫ y : H, (gradW (x - y) - gradW (y - x)) ∂μm
  have hg_bound (x : H) : ‖g x‖ ≤ 2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ∫ y : H, ‖y‖ ∂μm) := by
    have hmom1 : Integrable (fun y : H ↦ ‖y‖) μm :=
      ((memLp_id μ).integrable (by norm_num)).norm
    have hdom_int : Integrable (fun y : H ↦ 2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ‖y‖)) μm :=
      (integrable_const _).add (((integrable_const _).add hmom1).const_mul _)
    calc ‖g x‖ ≤ ∫ y : H, ‖gradW (x - y) - gradW (y - x)‖ ∂μm := norm_integral_le_integral_norm _
      _ ≤ ∫ y : H, (2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ‖y‖)) ∂μm :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int
            (ae_of_all _ (norm_grad_sub_grad_le hgradW x))
      _ = 2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖x‖ + ∫ y : H, ‖y‖ ∂μm) := by
          have hc1 : Integrable (fun _ : H ↦ 2 * ‖gradW 0‖) μm := integrable_const _
          have hc2 : Integrable (fun _ : H ↦ ‖x‖) μm := integrable_const _
          have hcL : Integrable (fun y : H ↦ 2 * (L : ℝ) * (‖x‖ + ‖y‖)) μm :=
            (hc2.add hmom1).const_mul _
          have hi_c1 : (∫ _ : H, 2 * ‖gradW 0‖ ∂μm) = 2 * ‖gradW 0‖ := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          have hi_c2 : (∫ _ : H, ‖x‖ ∂μm) = ‖x‖ := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [integral_add hc1 hcL, hi_c1, integral_const_mul, integral_add hc2 hmom1, hi_c2]
  have hg_cont : Continuous g := continuous_interactionGrad hgradW μ
  have hg_mem : MemLp (fun ω ↦ g (X ω)) 2 (P : Measure Ω) := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ g (X ω)) (P : Measure Ω) :=
      hg_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X)
    have hcA : MemLp (fun _ : Ω ↦ 2 * ‖gradW 0‖) 2 (P : Measure Ω) := memLp_const _
    have hcB : MemLp (fun _ : Ω ↦ ∫ y : H, ‖y‖ ∂μm) 2 (P : Measure Ω) := memLp_const _
    have hdom : MemLp (fun ω ↦
        2 * ‖gradW 0‖ + 2 * (L : ℝ) * (‖X ω‖ + ∫ y : H, ‖y‖ ∂μm)) 2 (P : Measure Ω) :=
      hcA.add (((Lp.memLp X).norm.add hcB).const_mul _)
    refine hdom.mono hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hg_bound (X ω)
  let G : L2Variable Ω P H := hg_mem.toLp (fun ω ↦ g (X ω))
  refine ⟨G, hg_mem.coeFn_toLp, ?_⟩
  unfold HasLiftDerivativeAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.trans_isBigO ?_ (Asymptotics.isBigO_refl _ _)
  exact Asymptotics.isLittleO_iff.mpr fun c hc ↦
    (Asymptotics.isLittleO_iff.mp (isLittleO_const_norm_sq (4 * (L : ℝ))) hc).mono fun Z hZ ↦
      (interactionEnergy_lift_error_le hW hgradW μ P X G Z hX hg_mem.coeFn_toLp).trans (by
        simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ) * ‖Z‖ ^ 2)] using hZ)

/-- Even/symmetric `C^{1,1}` pairwise interaction energy (`gradW (-u) = -gradW u`) has coherent
Hilbert Lions gradient `x ↦ (2 : ℝ) • ∫ y, gradW (x - y) dμ(y)`. -/
theorem hasHilbertLionsDerivativeAt_symmetricInteractionEnergy [CompleteSpace H]
    {W : H → ℝ} {gradW : H → H} {L : NNReal}
    (hW : ∀ u : H, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW : LipschitzWith L gradW)
    (hsym : ∀ u : H, gradW (-u) = -gradW u)
    (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt (interactionEnergy W) μ
      (fun x ↦ (2 : ℝ) • ∫ y : H, gradW (x - y) ∂(μ.toProbabilityMeasure : Measure H)) := by
  have h := hasHilbertLionsDerivativeAt_interactionEnergy hW hgradW μ
  have heq : (fun x : H ↦ ∫ y : H, (gradW (x - y) - gradW (y - x))
      ∂(μ.toProbabilityMeasure : Measure H)) =
      fun x ↦ (2 : ℝ) • ∫ y : H, gradW (x - y) ∂(μ.toProbabilityMeasure : Measure H) := by
    funext x
    have hpt (y : H) : gradW (x - y) - gradW (y - x) = (2 : ℝ) • gradW (x - y) := by
      have hneg : y - x = -(x - y) := by abel
      rw [hneg, hsym, sub_neg_eq_add, ← two_smul ℝ]
    simp_rw [hpt]
    exact integral_smul (2 : ℝ) (fun y ↦ gradW (x - y))
  rwa [heq] at h

end PotentialAndInteraction

section AtomlessReferenceEquivalence

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace H]

/-- The canonical fixed atomless probability space `((0, 1), Lebesgue)` modeled as
`(ℝ, volume.restrict (Ioo (0 : ℝ) 1))`. -/
def unitIntervalProb : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ioo (0 : ℝ) 1), ⟨by simp⟩⟩

open scoped Classical in
private noncomputable def borelLeftInv (α : Type) [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] (y : ℝ) : α :=
  if hy : y ∈ Set.range (embeddingReal α) then Classical.choose hy
  else Classical.arbitrary α

private lemma borelLeftInv_embeddingReal (α : Type) [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] (a : α) : borelLeftInv α (embeddingReal α a) = a := by
  classical
  have ha : embeddingReal α a ∈ Set.range (embeddingReal α) := ⟨a, rfl⟩
  simp only [borelLeftInv, ha, ↓reduceDIte]
  exact (measurableEmbedding_embeddingReal α).injective (Classical.choose_spec ha)

private lemma measurable_borelLeftInv (α : Type) [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] : Measurable (borelLeftInv α) := by
  classical
  intro s hs
  have hpre : borelLeftInv α ⁻¹' s =
      (embeddingReal α '' s) ∪ ((Set.range (embeddingReal α))ᶜ ∩
        if Classical.arbitrary α ∈ s then Set.univ else ∅) := by
    ext y
    by_cases hy : y ∈ Set.range (embeddingReal α)
    · obtain ⟨a, rfl⟩ := hy
      simp only [Set.mem_preimage, borelLeftInv_embeddingReal, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_range, exists_apply_eq_apply,
        not_true_eq_false, false_and, or_false]
      exact ⟨fun has ↦ ⟨a, has, rfl⟩, fun ⟨a', ha', heq⟩ ↦
        (measurableEmbedding_embeddingReal α).injective heq ▸ ha'⟩
    · have hb : borelLeftInv α y = Classical.arbitrary α :=
        dite_eq_right_iff.mpr fun h ↦ absurd h hy
      simp only [Set.mem_preimage, hb, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · intro h
        exact Or.inr ⟨hy, by by_cases ha : Classical.arbitrary α ∈ s <;> simp_all⟩
      · rintro (⟨a, _, rfl⟩ | ⟨_, h2⟩)
        · exact absurd ⟨a, rfl⟩ hy
        · by_cases ha : Classical.arbitrary α ∈ s
          · simp [ha]
          · simp only [ha, ↓reduceIte, Set.mem_empty_iff_false] at h2
  rw [hpre]
  refine ((measurableEmbedding_embeddingReal α).measurableSet_image.mpr hs).union ?_
  refine (measurableEmbedding_embeddingReal α).measurableSet_range.compl.inter ?_
  split_ifs <;> simp

omit [InnerProductSpace ℝ H] [BorelSpace H] [SecondCountableTopology H]
  [StandardBorelSpace H] in
private lemma unitIntervalProb_toMeasure :
    (unitIntervalProb : Measure ℝ) = volume.restrict (Ioo (0 : ℝ) 1) := rfl

omit [InnerProductSpace ℝ H] in
/-- Every probability law on an arbitrary separable real Hilbert space `H` admits an explicit
realization in `L²((0, 1), Lebesgue; H)` (`20.20`). -/
theorem exists_unitInterval_realization (μ : WassersteinTwoProbability (0 : H)) :
    ∃ X : L2Variable ℝ unitIntervalProb H, law unitIntervalProb X = μ := by
  let μm : Measure H := (μ.toProbabilityMeasure : Measure H)
  let μR : Measure ℝ := μm.map (embeddingReal H)
  have : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff (measurable_embeddingReal H).aemeasurable).mpr
      inferInstance
  let f : ℝ → H := fun u ↦ borelLeftInv H (quantile μR u)
  have hf_meas : Measurable f :=
    (measurable_borelLeftInv H).comp (measurable_quantile μR)
  have hlaw : (unitIntervalProb : Measure ℝ).map f = μm := by
    rw [unitIntervalProb_toMeasure]
    change (volume.restrict (Ioo (0 : ℝ) 1)).map (borelLeftInv H ∘ quantile μR) = μm
    rw [← Measure.map_map (measurable_borelLeftInv H) (measurable_quantile μR),
      map_quantile_volume μR]
    dsimp [μR]
    rw [Measure.map_map (measurable_borelLeftInv H) (measurable_embeddingReal H)]
    simp_rw [Function.comp_def, borelLeftInv_embeddingReal]
    exact Measure.map_id
  have hf_memLp : MemLp f 2 (unitIntervalProb : Measure ℝ) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hf_meas.aestronglyMeasurable).mpr ?_
    have hpow : (∫⁻ u : ℝ, (‖f u‖ₑ) ^ (2 : ℝ) ∂(unitIntervalProb : Measure ℝ)) =
        ∫⁻ x : H, edist x 0 ^ 2 ∂μm := by
      have htrans := lintegral_map (μ := (unitIntervalProb : Measure ℝ))
        (by fun_prop : Measurable fun x : H ↦ edist x 0 ^ 2) hf_meas
      rw [hlaw] at htrans
      simpa [edist_zero_right, ENNReal.rpow_two] using htrans.symm
    rw [ENNReal.toReal_ofNat, hpow]
    exact μ.finiteMoment
  refine ⟨hf_memLp.toLp f, ?_⟩
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [law_toMeasure, Measure.map_congr hf_memLp.coeFn_toLp]
  exact hlaw

omit [InnerProductSpace ℝ H] in
private lemma exists_unitInterval_sequence_coupling {Ω : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : L2Variable Ω P H) (Z : ℕ → L2Variable Ω P H) :
    ∃ (Xtilde : L2Variable ℝ unitIntervalProb H) (Ztilde : ℕ → L2Variable ℝ unitIntervalProb H),
      law unitIntervalProb Xtilde = law P X ∧
      (∀ n : ℕ, (unitIntervalProb : Measure ℝ).map (fun u ↦ (Xtilde u, Ztilde n u)) =
        (P : Measure Ω).map (fun ω ↦ (X ω, Z n ω))) := by
  let W : Ω → H × (ℕ → H) := fun ω ↦ (X ω, fun n ↦ Z n ω)
  have hW_meas : AEMeasurable W (P : Measure Ω) :=
    (Lp.aestronglyMeasurable X).aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun n ↦ (Lp.aestronglyMeasurable (Z n)).aemeasurable)
  let jointLaw : Measure (H × (ℕ → H)) := (P : Measure Ω).map W
  have : IsProbabilityMeasure jointLaw :=
    (Measure.isProbabilityMeasure_map_iff hW_meas).mpr inferInstance
  let jointR : Measure ℝ := jointLaw.map (embeddingReal (H × (ℕ → H)))
  have : IsProbabilityMeasure jointR :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_embeddingReal (H × (ℕ → H))).aemeasurable).mpr inferInstance
  let φ : ℝ → H × (ℕ → H) := fun u ↦ borelLeftInv (H × (ℕ → H)) (quantile jointR u)
  have hφ_meas : Measurable φ :=
    (measurable_borelLeftInv (H × (ℕ → H))).comp (measurable_quantile jointR)
  have hφ_law : (unitIntervalProb : Measure ℝ).map φ = jointLaw := by
    rw [unitIntervalProb_toMeasure]
    change (volume.restrict (Ioo (0 : ℝ) 1)).map
      (borelLeftInv (H × (ℕ → H)) ∘ quantile jointR) = jointLaw
    rw [← Measure.map_map (measurable_borelLeftInv (H × (ℕ → H))) (measurable_quantile jointR),
      map_quantile_volume jointR]
    dsimp [jointR]
    rw [Measure.map_map (measurable_borelLeftInv (H × (ℕ → H)))
      (measurable_embeddingReal (H × (ℕ → H)))]
    simp_rw [Function.comp_def, borelLeftInv_embeddingReal]
    exact Measure.map_id
  let fx : ℝ → H := fun u ↦ (φ u).1
  let fz (n : ℕ) : ℝ → H := fun u ↦ (φ u).2 n
  have hfx_meas : Measurable fx := measurable_fst.comp hφ_meas
  have hfz_meas (n : ℕ) : Measurable (fz n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp hφ_meas)
  have hjoint (n : ℕ) : (unitIntervalProb : Measure ℝ).map (fun u ↦ (fx u, fz n u)) =
      (P : Measure Ω).map (fun ω ↦ (X ω, Z n ω)) := by
    let proj : H × (ℕ → H) → H × H := fun q ↦ (q.1, q.2 n)
    have hproj : Measurable proj :=
      measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
    have h1 : (unitIntervalProb : Measure ℝ).map (fun u ↦ (fx u, fz n u)) =
        ((unitIntervalProb : Measure ℝ).map φ).map proj := by
      rw [Measure.map_map hproj hφ_meas]; rfl
    have h2 : (P : Measure Ω).map (fun ω ↦ (X ω, Z n ω)) = jointLaw.map proj := by
      dsimp [jointLaw]
      rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hW_meas]; rfl
    rw [h1, hφ_law, ← h2]
  have hfx_law : (unitIntervalProb : Measure ℝ).map fx = (P : Measure Ω).map X := by
    have := congrArg (Measure.map Prod.fst) (hjoint 0)
    rw [Measure.map_map measurable_fst (hfx_meas.prodMk (hfz_meas 0)),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((Lp.aestronglyMeasurable X).aemeasurable.prodMk
          (Lp.aestronglyMeasurable (Z 0)).aemeasurable)] at this
    exact this
  have hfx_mem : MemLp fx 2 (unitIntervalProb : Measure ℝ) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hfx_meas.aestronglyMeasurable).mpr ?_
    have htr := lintegral_map (μ := (unitIntervalProb : Measure ℝ))
      (by fun_prop : Measurable fun x : H ↦ (‖x‖ₑ) ^ (2 : ℝ)) hfx_meas
    rw [hfx_law, lintegral_map' (by fun_prop) (Lp.aestronglyMeasurable X).aemeasurable] at htr
    rw [ENNReal.toReal_ofNat, ← htr]
    exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      (Lp.eLpNorm_lt_top X)
  have hfz_mem (n : ℕ) : MemLp (fz n) 2 (unitIntervalProb : Measure ℝ) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (hfz_meas n).aestronglyMeasurable).mpr ?_
    have hfz_law : (unitIntervalProb : Measure ℝ).map (fz n) = (P : Measure Ω).map (Z n) := by
      have := congrArg (Measure.map Prod.snd) (hjoint n)
      rw [Measure.map_map measurable_snd (hfx_meas.prodMk (hfz_meas n)),
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
          ((Lp.aestronglyMeasurable X).aemeasurable.prodMk
            (Lp.aestronglyMeasurable (Z n)).aemeasurable)] at this
      exact this
    have htr := lintegral_map (μ := (unitIntervalProb : Measure ℝ))
      (by fun_prop : Measurable fun x : H ↦ (‖x‖ₑ) ^ (2 : ℝ)) (hfz_meas n)
    rw [hfz_law, lintegral_map' (by fun_prop) (Lp.aestronglyMeasurable (Z n)).aemeasurable] at htr
    rw [ENNReal.toReal_ofNat, ← htr]
    exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      (Lp.eLpNorm_lt_top (Z n))
  refine ⟨hfx_mem.toLp fx, fun n ↦ (hfz_mem n).toLp (fz n), ?_, fun n ↦ ?_⟩
  · apply WassersteinTwoProbability.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [law_toMeasure, law_toMeasure, Measure.map_congr hfx_mem.coeFn_toLp]
    exact hfx_law
  · have hae : (fun u ↦ ((hfx_mem.toLp fx) u, ((hfz_mem n).toLp (fz n)) u)) =ᵐ[
        (unitIntervalProb : Measure ℝ)] fun u ↦ (fx u, fz n u) := by
      filter_upwards [hfx_mem.coeFn_toLp, (hfz_mem n).coeFn_toLp] with u h1 h2
      rw [h1, h2]
    rw [Measure.map_congr hae]
    exact hjoint n

/-- **Fixed atomless-reference equivalence (`20.20`, `[carmona2018]`).**
Coherent Hilbert Lions differentiability of `U` at `μ ∈ P₂(H)` across all sample spaces
`(Ω : Type, P)` holds if and only if it holds on the single fixed atomless probability space
`((0, 1), Lebesgue)`. This differs from `[carmona2018]` by explicitly realizing countable
perturbation sequences via standard Borel `ℝ`-embedding and quantile sampling. -/
@[main_result, cite carmona2018 "Proposition 5.25 (Law-invariance across atomless spaces)"
  (relation := adapted)]
theorem hasHilbertLionsDerivativeAt_iff_unitInterval
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {μ : WassersteinTwoProbability (0 : H)} {g : H → H}
    (hg_mem : MemLp g 2 (μ.toProbabilityMeasure : Measure H)) :
    HasHilbertLionsDerivativeAt U μ g ↔
      ∀ X : L2Variable ℝ unitIntervalProb H, law unitIntervalProb X = μ →
        ∃ G : L2Variable ℝ unitIntervalProb H,
          (∀ᵐ u ∂(unitIntervalProb : Measure ℝ), G u = g (X u)) ∧
          HasLiftDerivativeAt unitIntervalProb U X G := by
  constructor
  · intro h X hX
    exact h.lift unitIntervalProb X hX
  · intro hunit
    constructor
    intro Ω _ P X hX
    let μm : Measure H := (μ.toProbabilityMeasure : Measure H)
    have hlaw_eq : (P : Measure Ω).map X = μm := by
      dsimp [μm]; rw [← hX, law_toMeasure]
    let Xm : Ω → H := (Lp.aestronglyMeasurable X).aemeasurable.mk X
    have hXm_ae : (X : Ω → H) =ᵐ[(P : Measure Ω)] Xm :=
      (Lp.aestronglyMeasurable X).aemeasurable.ae_eq_mk
    have hXm_meas : Measurable Xm := (Lp.aestronglyMeasurable X).aemeasurable.measurable_mk
    have hMP_Xm : MeasurePreserving Xm (P : Measure Ω) μm :=
      ⟨hXm_meas, by rw [← Measure.map_congr hXm_ae, hlaw_eq]⟩
    have hG_mem : MemLp (fun ω ↦ g (X ω)) 2 (P : Measure Ω) :=
      (hg_mem.comp_measurePreserving hMP_Xm).ae_eq (hXm_ae.symm.fun_comp g)
    let G : L2Variable Ω P H := hG_mem.toLp (fun ω ↦ g (X ω))
    refine ⟨G, hG_mem.coeFn_toLp, ?_⟩
    by_contra hnot
    unfold HasLiftDerivativeAt at hnot
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc_pos, hc_wit⟩ := hnot
    have hex : ∀ n : ℕ, ∃ Z : L2Variable Ω P H, ‖Z‖ < 1 / ((n : ℝ) + 1) ∧
        c * ‖Z‖ < ‖U (law P (X + Z)) - U (law P X) - pairing P G Z‖ := by
      intro n
      have hnhds : ∀ᶠ x in 𝓝 (0 : L2Variable Ω P H), x ∈ Metric.ball (0 : L2Variable Ω P H)
          (1 / ((n : ℝ) + 1)) :=
        Metric.ball_mem_nhds (0 : L2Variable Ω P H) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      obtain ⟨Z, hZgt, hZball⟩ := (hc_wit.and_eventually hnhds).exists
      exact ⟨Z, by simpa [Metric.mem_ball, dist_zero_right] using hZball,
        by simpa [Real.norm_eq_abs] using hZgt⟩
    choose Z hZ_norm hZ_err using hex
    obtain ⟨Xtilde, Ztilde, hXtilde_law, hjoint⟩ :=
      exists_unitInterval_sequence_coupling P X Z
    obtain ⟨Gtilde, hGtilde_ae, dGtilde⟩ := hunit Xtilde (hXtilde_law.trans hX)
    let gm : H → H := hg_mem.aestronglyMeasurable.mk g
    have hgm_ae : g =ᵐ[μm] gm := hg_mem.aestronglyMeasurable.ae_eq_mk
    have hgm_meas : Measurable gm := hg_mem.aestronglyMeasurable.measurable_mk
    have hlaw_add (n : ℕ) :
        law unitIntervalProb (Xtilde + Ztilde n) = law P (X + Z n) := by
      apply WassersteinTwoProbability.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [law_toMeasure, law_toMeasure]
      have hadd1 : (⇑(Xtilde + Ztilde n) : ℝ → H) =ᵐ[(unitIntervalProb : Measure ℝ)]
          fun u ↦ Xtilde u + Ztilde n u := Lp.coeFn_add Xtilde (Ztilde n)
      have hadd2 : (⇑(X + Z n) : Ω → H) =ᵐ[(P : Measure Ω)]
          fun ω ↦ X ω + Z n ω := Lp.coeFn_add X (Z n)
      rw [Measure.map_congr hadd1, Measure.map_congr hadd2]
      have h1 : (unitIntervalProb : Measure ℝ).map (fun u ↦ Xtilde u + Ztilde n u) =
          ((unitIntervalProb : Measure ℝ).map (fun u ↦ (Xtilde u, Ztilde n u))).map
            (fun q : H × H ↦ q.1 + q.2) := by
        rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          ((Lp.aestronglyMeasurable Xtilde).aemeasurable.prodMk
            (Lp.aestronglyMeasurable (Ztilde n)).aemeasurable)]; rfl
      have h2 : (P : Measure Ω).map (fun ω ↦ X ω + Z n ω) =
          ((P : Measure Ω).map (fun ω ↦ (X ω, Z n ω))).map (fun q : H × H ↦ q.1 + q.2) := by
        rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          ((Lp.aestronglyMeasurable X).aemeasurable.prodMk
            (Lp.aestronglyMeasurable (Z n)).aemeasurable)]; rfl
      rw [h1, h2, hjoint n]
    have hnorm_eq (n : ℕ) : ‖Ztilde n‖ = ‖Z n‖ := by
      have hsq : ‖Ztilde n‖ ^ 2 = ‖Z n‖ ^ 2 := by
        rw [← secondMoment_law unitIntervalProb (Ztilde n), ← secondMoment_law P (Z n)]
        unfold secondMoment
        rw [law_toMeasure, law_toMeasure]
        have hmz1 : (unitIntervalProb : Measure ℝ).map (Ztilde n) =
            ((unitIntervalProb : Measure ℝ).map (fun u ↦ (Xtilde u, Ztilde n u))).map Prod.snd := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
            ((Lp.aestronglyMeasurable Xtilde).aemeasurable.prodMk
              (Lp.aestronglyMeasurable (Ztilde n)).aemeasurable)]; rfl
        have hmz2 : (P : Measure Ω).map (Z n) =
            ((P : Measure Ω).map (fun ω ↦ (X ω, Z n ω))).map Prod.snd := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
            ((Lp.aestronglyMeasurable X).aemeasurable.prodMk
              (Lp.aestronglyMeasurable (Z n)).aemeasurable)]; rfl
        rw [hmz1, hmz2, hjoint n]
      nlinarith [norm_nonneg (Ztilde n), norm_nonneg (Z n)]
    have hpair_eq (n : ℕ) :
        pairing unitIntervalProb Gtilde (Ztilde n) = pairing P G (Z n) := by
      have hgx_eq : (fun ω ↦ g (X ω)) =ᵐ[(P : Measure Ω)] fun ω ↦ gm (X ω) := by
        have hmap_gm : ∀ᵐ ω ∂(P : Measure Ω), g (Xm ω) = gm (Xm ω) :=
          ae_of_ae_map hXm_meas.aemeasurable (hMP_Xm.map_eq ▸ hgm_ae)
        filter_upwards [hXm_ae, hmap_gm] with ω h1 h2
        rw [h1]; exact h2
      let Xtm : ℝ → H := (Lp.aestronglyMeasurable Xtilde).aemeasurable.mk Xtilde
      have hXtm_ae : (Xtilde : ℝ → H) =ᵐ[(unitIntervalProb : Measure ℝ)] Xtm :=
        (Lp.aestronglyMeasurable Xtilde).aemeasurable.ae_eq_mk
      have hXtm_meas : Measurable Xtm :=
        (Lp.aestronglyMeasurable Xtilde).aemeasurable.measurable_mk
      have hXtilde_law_m : (unitIntervalProb : Measure ℝ).map Xtilde = μm := by
        rw [← law_toMeasure, hXtilde_law, hX]
      have hMP_Xtm : MeasurePreserving Xtm (unitIntervalProb : Measure ℝ) μm :=
        ⟨hXtm_meas, by rw [← Measure.map_congr hXtm_ae, hXtilde_law_m]⟩
      have hgx_tilde_eq : (fun u ↦ g (Xtilde u)) =ᵐ[(unitIntervalProb : Measure ℝ)]
          fun u ↦ gm (Xtilde u) := by
        have hmap_gm : ∀ᵐ u ∂(unitIntervalProb : Measure ℝ), g (Xtm u) = gm (Xtm u) :=
          ae_of_ae_map hXtm_meas.aemeasurable (hMP_Xtm.map_eq ▸ hgm_ae)
        filter_upwards [hXtm_ae, hmap_gm] with u h1 h2
        rw [h1]; exact h2
      have hp1 : pairing unitIntervalProb Gtilde (Ztilde n) =
          ∫ u, inner ℝ (gm (Xtilde u)) (Ztilde n u) ∂(unitIntervalProb : Measure ℝ) := by
        rw [pairing, innerSL_apply_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hGtilde_ae, hgx_tilde_eq] with u h1 h2
        rw [h1, h2]
      have hp2 : pairing P G (Z n) =
          ∫ ω, inner ℝ (gm (X ω)) (Z n ω) ∂(P : Measure Ω) := by
        rw [pairing, innerSL_apply_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hG_mem.coeFn_toLp, hgx_eq] with ω h1 h2
        rw [h1, h2]
      rw [hp1, hp2]
      have hf_meas : StronglyMeasurable (fun q : H × H ↦ inner ℝ (gm q.1) q.2) :=
        (continuous_inner.measurable.comp
          ((hgm_meas.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
      have tr1_eq : (∫ u, inner ℝ (gm (Xtilde u)) (Ztilde n u) ∂(unitIntervalProb : Measure ℝ)) =
          ∫ q : H × H, inner ℝ (gm q.1) q.2 ∂
            ((unitIntervalProb : Measure ℝ).map (fun u ↦ (Xtilde u, Ztilde n u))) := by
        rw [integral_map ((Lp.aestronglyMeasurable Xtilde).aemeasurable.prodMk
          (Lp.aestronglyMeasurable (Ztilde n)).aemeasurable) hf_meas.aestronglyMeasurable]
      have tr2_eq : (∫ ω, inner ℝ (gm (X ω)) (Z n ω) ∂(P : Measure Ω)) =
          ∫ q : H × H, inner ℝ (gm q.1) q.2 ∂((P : Measure Ω).map (fun ω ↦ (X ω, Z n ω))) := by
        rw [integral_map ((Lp.aestronglyMeasurable X).aemeasurable.prodMk
          (Lp.aestronglyMeasurable (Z n)).aemeasurable) hf_meas.aestronglyMeasurable]
      rw [tr1_eq, tr2_eq, hjoint n]
    unfold HasLiftDerivativeAt at dGtilde
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at dGtilde
    have hc2_pos : 0 < c / 2 := half_pos hc_pos
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.eventually_nhds_iff.mp (dGtilde hc2_pos)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    have hZ_lt : dist (Ztilde N) 0 < δ := by
      rw [dist_zero_right, hnorm_eq N]
      exact (hZ_norm N).trans hN
    have hup := hδ_bound hZ_lt
    have hlow : c * ‖Ztilde N‖ < ‖U (law unitIntervalProb (Xtilde + Ztilde N)) -
        U (law unitIntervalProb Xtilde) - pairing unitIntervalProb Gtilde (Ztilde N)‖ := by
      rw [hlaw_add N, hXtilde_law, hpair_eq N, hnorm_eq N]
      exact hZ_err N
    have hnorm_nonneg : 0 ≤ ‖Ztilde N‖ := norm_nonneg _
    have hnorm_id : ‖(‖Ztilde N‖)‖ = ‖Ztilde N‖ := Real.norm_of_nonneg hnorm_nonneg
    have hup' : ‖U (law unitIntervalProb (Xtilde + Ztilde N)) -
        U (law unitIntervalProb Xtilde) - pairing unitIntervalProb Gtilde (Ztilde N)‖ ≤
        c / 2 * ‖Ztilde N‖ := by
      simpa only [hnorm_id] using hup
    have hpos : 0 < ‖Ztilde N‖ := by
      by_contra hle
      have h0 : ‖Ztilde N‖ = 0 := le_antisymm (not_lt.mp hle) hnorm_nonneg
      rw [h0, mul_zero] at hlow
      have hZZ : Z N = 0 := norm_eq_zero.mp (by rw [← hnorm_eq N, h0])
      have herr := hZ_err N
      simp [hZZ] at herr
    linarith [mul_pos hc_pos hpos, hup']

end AtomlessReferenceEquivalence

end OptimizationDynamics.HilbertLions
