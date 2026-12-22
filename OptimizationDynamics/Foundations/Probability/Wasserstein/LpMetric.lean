/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.One
import OptimizationDynamics.Foundations.Probability.Wasserstein.CountableGluing
import OptimizationDynamics.Foundations.Probability.Wasserstein.Separation
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import Mathlib.Analysis.Normed.Group.Completeness
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Wasserstein.OneComplete

/-!
# General Wasserstein-`p` (`1 ≤ p < ∞`) Metric Spaces and Completeness (`23.01`)

This module constructs the general extended `L^p`-Wasserstein distance `wassersteinPEDist p μ ν` and
the finite-`p`-th-moment metric space `WassersteinPProbability p o` for every `1 ≤ p < ∞` on
second-countable Borel metric spaces (`[panaretos2019]`, `[villani2009]`).

## Main definitions and results

* `wassersteinPCost p μ ν` and `wassersteinPEDist p μ ν`: infimum coupling cost and its `(1/p)`-th
  root for arbitrary real exponent `p`.
* `wassersteinPEDist_triangle`: general Minkowski triangle inequality for all `1 ≤ p` from
  measure gluing and `eLpNorm_add_le`.
* `wassersteinPEDist_le_of_le` & `wassersteinOneEDist_le_wassersteinPEDist`: monotonicity in `p`
  for probability measures.
* `WassersteinPProbability p o`: genuine `MetricSpace` on Borel probabilities with finite `p`-th
  moment, isometric basepoint `rebaseIsometryEquiv`, isometric `dirac`, and weakly continuous
  `toProbabilityMeasure`.
* `WassersteinPProbability.instCompleteSpace`: `CompleteSpace (WassersteinPProbability p o)` on
  complete second-countable Borel metric states (the weak-plus-`p`-th-moment convergence equivalence
  is completed in `LpConvergence.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal

namespace ProbabilityTheory

section GeneralWp

variable {α : Type*} [MeasurableSpace α] [PseudoEMetricSpace α]

/-- The unnormalized `L^p`-transport cost `⨅ π coupling, ∫⁻ d(x, y)^p dπ` for `p : ℝ`. -/
def wassersteinPCost (p : ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν), ∫⁻ z, edist z.1 z.2 ^ p ∂π

/-- The extended Wasserstein-`p` distance `(wassersteinPCost p μ ν) ^ (1 / p)`. -/
def wassersteinPEDist (p : ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  wassersteinPCost p μ ν ^ (1 / p)

theorem wassersteinPCost_le_lintegral {p : ℝ} {π : Measure (α × α)} {μ ν : Measure α}
    (hπ : IsCoupling π μ ν) :
    wassersteinPCost p μ ν ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π :=
  iInf₂_le π hπ

theorem wassersteinPEDist_le_lintegral_rpow {p : ℝ} (hp : 0 < p)
    {π : Measure (α × α)} {μ ν : Measure α} (hπ : IsCoupling π μ ν) :
    wassersteinPEDist p μ ν ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p) :=
  ENNReal.rpow_le_rpow (wassersteinPCost_le_lintegral hπ) (one_div_nonneg.mpr hp.le)

theorem wassersteinPCost_self {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    wassersteinPCost p μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have hdiag : AEMeasurable (fun x : α ↦ (x, x)) μ := aemeasurable_id.prodMk aemeasurable_id
  have h := wassersteinPCost_le_lintegral (p := p)
    (isCoupling_map_prodMk μ (T := id) aemeasurable_id)
  have hzero : (∫⁻ z, edist z.1 z.2 ^ p ∂(μ.map fun x : α ↦ (x, x))) ≤ 0 := by
    calc
      _ ≤ ∫⁻ x : α, edist x x ^ p ∂μ :=
        lintegral_map_le (fun z : α × α ↦ edist z.1 z.2 ^ p) hdiag
      _ = 0 := by simp [hp]
  rw [Measure.map_id] at h
  exact h.trans hzero

@[simp]
theorem wassersteinPEDist_self {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    wassersteinPEDist p μ μ = 0 := by
  simp only [wassersteinPEDist, wassersteinPCost_self hp,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

theorem wassersteinPCost_comm (p : ℝ) (μ ν : Measure α) :
    wassersteinPCost p μ ν = wassersteinPCost p ν μ := by
  suffices h : ∀ a b : Measure α, wassersteinPCost p a b ≤ wassersteinPCost p b a from
    le_antisymm (h μ ν) (h ν μ)
  intro a b
  refine le_iInf₂ fun π hπ ↦ ?_
  refine (wassersteinPCost_le_lintegral hπ.map_swap).trans_eq ?_
  rw [show (Prod.swap : α × α → α × α) = MeasurableEquiv.prodComm from rfl, lintegral_map_equiv]
  exact lintegral_congr fun z ↦ by change edist z.2 z.1 ^ p = edist z.1 z.2 ^ p; rw [edist_comm]

theorem wassersteinPEDist_comm (p : ℝ) (μ ν : Measure α) :
    wassersteinPEDist p μ ν = wassersteinPEDist p ν μ := by
  unfold wassersteinPEDist
  rw [wassersteinPCost_comm]

private theorem rpow_iInf_one_div {ι : Sort*} {p : ℝ} (hp : 0 < p) (f : ι → ℝ≥0∞) :
    (⨅ i, f i) ^ (1 / p) = ⨅ i, (f i) ^ (1 / p) :=
  (ENNReal.orderIsoRpow (1 / p) (one_div_pos.mpr hp)).map_iInf f

omit [MeasurableSpace α] in
theorem edist_rpow_le_two_rpow_mul {p : ℝ} (hp : 0 ≤ p) (x o z : α) :
    edist x z ^ p ≤ (2 : ℝ≥0∞) ^ p * (edist x o ^ p + edist o z ^ p) := by
  have htri : edist x z ≤ edist x o + edist o z := edist_triangle x o z
  have h2max : edist x o + edist o z ≤ 2 * max (edist x o) (edist o z) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc edist x z ^ p
      ≤ (2 * max (edist x o) (edist o z)) ^ p :=
        ENNReal.rpow_le_rpow (htri.trans h2max) hp
    _ = (2 : ℝ≥0∞) ^ p * max (edist x o) (edist o z) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (edist x o ^ p + edist o z ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total (edist x o) (edist o z) with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

end GeneralWp

section MetricSpaceWp

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Native `L^p` norm of point distances equals the `(1/p)`-th power of `∫⁻ edist^p`. -/
theorem eLpNorm_dist_p {Ω Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]
    {p : ℝ} (hp : 0 < p) (Γ : Measure Ω) (f g : Ω → Y)
    (hf : AEStronglyMeasurable (fun z ↦ dist (f z) (g z)) Γ) :
    eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) Γ =
      (∫⁻ z, edist (f z) (g z) ^ p ∂Γ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf, ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.enorm_of_nonneg dist_nonneg, ← edist_dist]

section Borel

variable [BorelSpace X] [SecondCountableTopology X]

theorem lintegral_edist_p_rpow_triangle {p : ℝ} (hp : 1 ≤ p) (Γ : Measure ((X × X) × X)) :
    (∫⁻ z, edist z.1.1 z.2 ^ p ∂Γ) ^ (1 / p) ≤
      (∫⁻ z, edist z.1.1 z.1.2 ^ p ∂Γ) ^ (1 / p) +
        (∫⁻ z, edist z.1.2 z.2 ^ p ∂Γ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hAC : AEStronglyMeasurable (fun z : (X × X) × X ↦ dist z.1.1 z.2) Γ :=
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ dist z.1.1 z.2)).aestronglyMeasurable
  have hAB : AEStronglyMeasurable (fun z : (X × X) × X ↦ dist z.1.1 z.1.2) Γ :=
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ dist z.1.1 z.1.2)).aestronglyMeasurable
  have hBC : AEStronglyMeasurable (fun z : (X × X) × X ↦ dist z.1.2 z.2) Γ :=
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ dist z.1.2 z.2)).aestronglyMeasurable
  have hq : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  calc
    _ = eLpNorm (fun z : (X × X) × X ↦ dist z.1.1 z.2) (ENNReal.ofReal p) Γ :=
      (eLpNorm_dist_p hp0 Γ (fun z ↦ z.1.1) (fun z ↦ z.2) hAC).symm
    _ ≤ eLpNorm ((fun z : (X × X) × X ↦ dist z.1.1 z.1.2) +
        (fun z ↦ dist z.1.2 z.2)) (ENNReal.ofReal p) Γ := eLpNorm_mono_real hAC fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact dist_triangle _ _ _
    _ ≤ eLpNorm (fun z : (X × X) × X ↦ dist z.1.1 z.1.2) (ENNReal.ofReal p) Γ +
        eLpNorm (fun z : (X × X) × X ↦ dist z.1.2 z.2) (ENNReal.ofReal p) Γ := eLpNorm_add_le hq
    _ = _ := by
      rw [eLpNorm_dist_p hp0 Γ _ _ hAB, eLpNorm_dist_p hp0 Γ _ _ hBC]

/-- **Triangle inequality for `wassersteinPEDist p` (`23.01`).** For every real `1 ≤ p`,
extended `W_p` satisfies the triangle inequality for finite first two marginals via measure
gluing and `L^p` Minkowski ([villani2009], Definition 6.1). -/
@[main_result, cite villani2009 "Definition 6.1 / Triangle inequality for Wp" (relation := exact)]
theorem wassersteinPEDist_triangle [StandardBorelSpace X] {p : ℝ} (hp : 1 ≤ p)
    {μ ν ρ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    wassersteinPEDist p μ ρ ≤ wassersteinPEDist p μ ν + wassersteinPEDist p ν ρ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  unfold wassersteinPEDist
  simp_rw [wassersteinPCost, rpow_iInf_one_div hp0]
  refine ENNReal.le_iInf_add_iInf fun π σ ↦ ?_
  refine ENNReal.le_iInf_add_iInf fun hπ hσ ↦ ?_
  have := hπ.isFiniteMeasure
  have := hσ.isFiniteMeasure
  obtain ⟨Γ, hL, hR⟩ := exists_gluingMeasure hπ hσ
  let η := Γ.map (fun x ↦ (x.1.1, x.2))
  have hη : IsCoupling η μ ρ := isCoupling_endpoints_of_pair_marginals hL hR hπ hσ
  have hcost : Measurable (fun z : X × X ↦ edist z.1 z.2 ^ p) := by fun_prop
  have hleft := lintegral_map (μ := Γ) hcost measurable_fst
  have hright := lintegral_map (μ := Γ) hcost
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ (z.1.2, z.2)))
  have hend := lintegral_map (μ := Γ) hcost
    (by fun_prop : Measurable (fun z : (X × X) × X ↦ (z.1.1, z.2)))
  rw [hL] at hleft
  rw [hR] at hright
  refine (iInf₂_le η hη).trans ?_
  calc
    (∫⁻ z, edist z.1 z.2 ^ p ∂η) ^ (1 / p) =
        (∫⁻ z, edist z.1.1 z.2 ^ p ∂Γ) ^ (1 / p) := by rw [hend]
    _ ≤ _ := lintegral_edist_p_rpow_triangle hp Γ
    _ = _ := by rw [← hleft, ← hright]

/-- Monotonicity of `W_p` in the exponent `p ≤ r` for probability measures (`1 ≤ p ≤ r`). -/
theorem wassersteinPEDist_le_of_le {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r)
    {μ ν : Measure X} [IsProbabilityMeasure μ] :
    wassersteinPEDist p μ ν ≤ wassersteinPEDist r μ ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr0 : 0 < r := hp0.trans_le hpr
  unfold wassersteinPEDist
  simp_rw [wassersteinPCost, rpow_iInf_one_div hr0]
  refine le_iInf₂ fun π hπ ↦ ?_
  have := hπ.isProbabilityMeasure
  have hf : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) π :=
    (by fun_prop : Measurable (fun z : X × X ↦ dist z.1 z.2)).aestronglyMeasurable
  have hle : eLpNorm (fun z : X × X ↦ dist z.1 z.2) (ENNReal.ofReal p) π ≤
      eLpNorm (fun z : X × X ↦ dist z.1 z.2) (ENNReal.ofReal r) π :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpr)
  rw [eLpNorm_dist_p hp0 π Prod.fst Prod.snd hf, eLpNorm_dist_p hr0 π Prod.fst Prod.snd hf] at hle
  exact (wassersteinPEDist_le_lintegral_rpow hp0 hπ).trans hle

/-- Probability `L^p` comparison bounds `W_1 ≤ W_p` for every `1 ≤ p`. -/
theorem wassersteinOneEDist_le_wassersteinPEDist {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Measure X} [IsProbabilityMeasure μ] :
    wassersteinOneEDist μ ν ≤ wassersteinPEDist p μ ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  unfold wassersteinPEDist
  simp_rw [wassersteinPCost, rpow_iInf_one_div hp0]
  refine le_iInf₂ fun π hπ ↦ ?_
  have := hπ.isProbabilityMeasure
  have hf : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 z.2) π :=
    (by fun_prop : Measurable (fun z : X × X ↦ dist z.1 z.2)).aestronglyMeasurable
  have h1 : eLpNorm (fun z : X × X ↦ dist z.1 z.2) (ENNReal.ofReal 1) π =
      ∫⁻ z, edist z.1 z.2 ∂π := by
    rw [eLpNorm_dist_p one_pos π Prod.fst Prod.snd hf]
    norm_num
  have hle : eLpNorm (fun z : X × X ↦ dist z.1 z.2) (ENNReal.ofReal 1) π ≤
      eLpNorm (fun z : X × X ↦ dist z.1 z.2) (ENNReal.ofReal p) π :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp)
  rw [h1, eLpNorm_dist_p hp0 π Prod.fst Prod.snd hf] at hle
  exact (wassersteinOneEDist_le_lintegral hπ).trans hle

end Borel

end MetricSpaceWp

section SeparationWp

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Extended `W_p` separates Borel probability measures for every `1 ≤ p`. -/
theorem wassersteinPEDist_eq_zero_iff {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinPEDist p μ ν = 0 ↔ μ = ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  constructor
  · intro h
    apply wassersteinOneEDist_eq_zero_iff.mp
    apply le_antisymm _ zero_le
    simpa [h] using (wassersteinOneEDist_le_wassersteinPEDist hp (μ := μ) (ν := ν))
  · rintro rfl
    exact wassersteinPEDist_self hp0 μ

end SeparationWp

section MetricSpaceBundle

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A native Borel probability measure with finite `p`-th moment about basepoint `o` (`23.01`). -/
structure WassersteinPProbability (p : ℝ) (o : X) where
  /-- The underlying native probability measure. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- Its `p`-th moment about the chosen basepoint is finite. -/
  finiteMoment : (∫⁻ x, edist x o ^ p ∂(toProbabilityMeasure : Measure X)) < ∞

namespace WassersteinPProbability

variable {p : ℝ} {o z : X} {μ ν : WassersteinPProbability p o}

omit [BorelSpace X] in
@[ext]
theorem ext (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

theorem pMoment_le {p : ℝ} (hp : 0 ≤ p) (μ : ProbabilityMeasure X) (o z : X) :
    (∫⁻ x, edist x z ^ p ∂(μ : Measure X)) ≤
      (2 : ℝ≥0∞) ^ p * ((∫⁻ x, edist x o ^ p ∂(μ : Measure X)) + edist o z ^ p) := by
  calc (∫⁻ x, edist x z ^ p ∂(μ : Measure X))
      ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ p * (edist x o ^ p + edist o z ^ p) ∂(μ : Measure X) :=
        lintegral_mono fun x ↦ edist_rpow_le_two_rpow_mul hp x o z
    _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ x, edist x o ^ p ∂(μ : Measure X)) + edist o z ^ p) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ (by fun_prop)]
        simp

theorem pMoment_lt_top_iff {p : ℝ} (hp : 0 ≤ p) (μ : ProbabilityMeasure X) (o z : X) :
    (∫⁻ x, edist x o ^ p ∂(μ : Measure X)) < ∞ ↔
      (∫⁻ x, edist x z ^ p ∂(μ : Measure X)) < ∞ := by
  suffices h : ∀ o z : X, (∫⁻ x, edist x o ^ p ∂(μ : Measure X)) < ∞ →
      (∫⁻ x, edist x z ^ p ∂(μ : Measure X)) < ∞ from ⟨h o z, h z o⟩
  intro a b h
  refine (pMoment_le hp μ a b).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨h, ENNReal.rpow_lt_top_of_nonneg hp (edist_lt_top a b).ne⟩)

/-- Change the moment basepoint of a `WassersteinPProbability`. -/
def rebase {p : ℝ} (hp : 0 ≤ p) (z : X) (μ : WassersteinPProbability p o) :
    WassersteinPProbability p z :=
  ⟨μ.toProbabilityMeasure, (pMoment_lt_top_iff hp μ.toProbabilityMeasure o z).mp μ.finiteMoment⟩

/-- The Dirac mass `δ_x` as a `WassersteinPProbability p o`. -/
def dirac {p : ℝ} (hp : 0 ≤ p) (o x : X) : WassersteinPProbability p o :=
  ⟨(Measure.dirac x).toProbabilityMeasure, by
    simpa using ENNReal.rpow_lt_top_of_nonneg hp (edist_lt_top x o).ne⟩

theorem wassersteinPCost_lt_top {p : ℝ} (hp : 0 ≤ p) {o : X} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : (∫⁻ x, edist x o ^ p ∂μ) < ∞) (hν : (∫⁻ y, edist y o ^ p ∂ν) < ∞) :
    wassersteinPCost p μ ν < ∞ := by
  have hprod : IsCoupling (μ.prod ν) μ ν := isCoupling_prod μ ν
  refine (wassersteinPCost_le_lintegral hprod).trans_lt ?_
  calc (∫⁻ z, edist z.1 z.2 ^ p ∂(μ.prod ν))
      ≤ ∫⁻ z, (2 : ℝ≥0∞) ^ p * (edist z.1 o ^ p + edist o z.2 ^ p) ∂(μ.prod ν) :=
        lintegral_mono fun z ↦ edist_rpow_le_two_rpow_mul hp z.1 o z.2
    _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ x, edist x o ^ p ∂μ) + (∫⁻ y, edist y o ^ p ∂ν)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          MeasureTheory.lintegral_prod _ (by fun_prop),
          MeasureTheory.lintegral_prod_symm _ (by fun_prop)]
        simp [edist_comm o]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp (by norm_num))
        (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩)

/-- Every `W_p` probability (`1 ≤ p`) has finite first moment about `o`. -/
theorem firstMoment_lt_top [hp : Fact (1 ≤ p)] (μ : WassersteinPProbability p o) :
    (∫⁻ x, edist x o ∂(μ.toProbabilityMeasure : Measure X)) < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hf : AEStronglyMeasurable (fun x : X ↦ dist o x)
      (μ.toProbabilityMeasure : Measure X) :=
    (by fun_prop : Measurable (fun x : X ↦ dist o x)).aestronglyMeasurable
  have hc := eLpNorm_le_eLpNorm_of_exponent_le (μ := (μ.toProbabilityMeasure : Measure X))
    (f := fun x ↦ dist o x) (ENNReal.ofReal_le_ofReal hp.out)
  rw [eLpNorm_dist_p one_pos _ (fun _ ↦ o) (fun x ↦ x) hf,
    eLpNorm_dist_p hp0 _ (fun _ ↦ o) (fun x ↦ x) hf] at hc
  have hle : (∫⁻ x, edist x o ∂(μ.toProbabilityMeasure : Measure X)) ≤
      (∫⁻ x, edist x o ^ p ∂(μ.toProbabilityMeasure : Measure X)) ^ (1 / p) := by
    simpa only [ENNReal.ofReal_one, ENNReal.rpow_one, one_div, ENNReal.toReal_one, inv_one,
      edist_comm o] using hc
  exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) μ.finiteMoment.ne)

/-- Inclusion of `WassersteinPProbability p o` into `WassersteinOneProbability o` (`1 ≤ p`). -/
def toWassersteinOneProbability [Fact (1 ≤ p)] (o : X) (μ : WassersteinPProbability p o) :
    WassersteinOneProbability o :=
  ⟨μ.toProbabilityMeasure, (WassersteinOneProbability.firstMoment_lt_top_iff _ o o).mpr
    (firstMoment_lt_top μ)⟩

section SecondCountable

variable [SecondCountableTopology X]

theorem wassersteinPEDist_dirac_right {p : ℝ} (hp : 0 < p) (μ : Measure X) (x : X)
    [IsProbabilityMeasure μ] :
    wassersteinPEDist p μ (Measure.dirac x) = (∫⁻ y, edist y x ^ p ∂μ) ^ (1 / p) := by
  unfold wassersteinPEDist wassersteinPCost
  refine le_antisymm ?_ ?_
  · refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
    refine (iInf₂_le (μ.prod (Measure.dirac x)) (isCoupling_prod μ (Measure.dirac x))).trans_eq ?_
    rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
    simp
  · simp_rw [rpow_iInf_one_div hp]
    refine le_iInf₂ fun π hπ ↦ ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
    rw [hπ.lintegral_eq_of_dirac_right (by fun_prop)]

theorem wassersteinPEDist_dirac_left {p : ℝ} (hp : 0 < p) (x : X) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    wassersteinPEDist p (Measure.dirac x) μ = (∫⁻ y, edist x y ^ p ∂μ) ^ (1 / p) := by
  rw [wassersteinPEDist_comm, wassersteinPEDist_dirac_right hp μ x]
  simp only [edist_comm x]

theorem wassersteinPEDist_dirac {p : ℝ} (hp : 0 < p) (x y : X) :
    wassersteinPEDist p (Measure.dirac x) (Measure.dirac y) = edist x y := by
  rw [wassersteinPEDist_dirac_left hp x (Measure.dirac y), lintegral_dirac' _ (by fun_prop)]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

section BorelMetricSpace

variable [StandardBorelSpace X]

/-- Extended Wasserstein-`p` metric on `WassersteinPProbability p o` (`1 ≤ p`). -/
instance instEMetricSpace [hp : Fact (1 ≤ p)] : EMetricSpace (WassersteinPProbability p o) where
  edist μ ν := wassersteinPEDist p (μ.toProbabilityMeasure : Measure X)
    (ν.toProbabilityMeasure : Measure X)
  edist_self _ := wassersteinPEDist_self (zero_lt_one.trans_le hp.out) _
  edist_comm _ _ := wassersteinPEDist_comm p _ _
  edist_triangle _ _ _ := wassersteinPEDist_triangle hp.out
  eq_of_edist_eq_zero {μ ν} h := by
    have heq : (μ.toProbabilityMeasure : Measure X) = (ν.toProbabilityMeasure : Measure X) :=
      (wassersteinPEDist_eq_zero_iff hp.out).mp h
    exact ext (ProbabilityMeasure.toMeasure_injective heq)

/-- Finite `p`-th moments make `WassersteinPProbability p o` a genuine `MetricSpace` (`23.01`;
[panaretos2019], Section 1.2). -/
@[main_result, cite panaretos2019 "Section 1.2 (General Wp metric space)" (relation := exact)]
instance instMetricSpace [hp : Fact (1 ≤ p)] : MetricSpace (WassersteinPProbability p o) :=
  EMetricSpace.toMetricSpace fun μ ν ↦ by
    have hp0 : 0 < p := zero_lt_one.trans_le hp.out
    change wassersteinPEDist p (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X) ≠ ⊤
    exact (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
      (wassersteinPCost_lt_top hp0.le μ.finiteMoment ν.finiteMoment).ne).ne

theorem edist_eq (μ ν : WassersteinPProbability p o) [Fact (1 ≤ p)] :
    edist μ ν = wassersteinPEDist p (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X) := rfl

theorem dist_eq (μ ν : WassersteinPProbability p o) [Fact (1 ≤ p)] :
    dist μ ν = (wassersteinPEDist p (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X)).toReal := rfl

theorem dist_rpow_eq_cost (μ ν : WassersteinPProbability p o) [hp : Fact (1 ≤ p)] :
    dist μ ν ^ p = (wassersteinPCost p (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X)).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [dist_eq]
  change (wassersteinPEDist p (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X)).toReal ^ p = _
  rw [ENNReal.toReal_rpow]
  congr 1
  unfold wassersteinPEDist
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- Exact isometric equivalence under changing the `p`-th moment basepoint. -/
def rebaseIsometryEquiv [hp : Fact (1 ≤ p)] (o z : X) :
    WassersteinPProbability p o ≃ᵢ WassersteinPProbability p z where
  toFun := rebase (zero_le_one.trans hp.out) z
  invFun := rebase (zero_le_one.trans hp.out) o
  left_inv _ := ext rfl
  right_inv _ := ext rfl
  isometry_toFun _ _ := rfl

/-- The Dirac embedding `x ↦ δ_x` is an isometric embedding into `WassersteinPProbability p o`. -/
theorem isometry_dirac [hp : Fact (1 ≤ p)] (o : X) :
    Isometry (dirac (zero_le_one.trans hp.out) o) := by
  intro x y
  exact wassersteinPEDist_dirac (zero_lt_one.trans_le hp.out) x y

/-- The inclusion `W_p → W_1` is 1-Lipschitz for all `1 ≤ p`. -/
theorem lipschitzWith_toWassersteinOne [hp : Fact (1 ≤ p)] (o : X) :
    LipschitzWith 1 (toWassersteinOneProbability (p := p) o) := by
  intro μ ν
  rw [WassersteinOneProbability.edist_eq, edist_eq, ENNReal.coe_one, one_mul]
  exact wassersteinOneEDist_le_wassersteinPEDist hp.out

/-- The native probability projection `WassersteinPProbability p o → ProbabilityMeasure X` is
weakly continuous for every `1 ≤ p` (`23.01`). -/
theorem continuous_toProbabilityMeasure [Fact (1 ≤ p)] (o : X) :
    Continuous (fun μ : WassersteinPProbability p o ↦ μ.toProbabilityMeasure) :=
  (WassersteinOneProbability.continuous_toProbabilityMeasure o).comp
    (lipschitzWith_toWassersteinOne (p := p) o).continuous

/-- Distance to Dirac `δ_o` equals the `p`-th root of the real `p`-th moment about `o`. -/
theorem dist_dirac_self [hp : Fact (1 ≤ p)] (μ : WassersteinPProbability p o) :
    dist μ (dirac (zero_le_one.trans hp.out) o o) =
      (∫ x, dist x o ^ p ∂(μ.toProbabilityMeasure : Measure X)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [dist_eq, wassersteinPEDist_comm, dirac]
  change (wassersteinPEDist p (Measure.dirac o) (μ.toProbabilityMeasure : Measure X)).toReal = _
  rw [wassersteinPEDist_dirac_left hp0 o, ← ENNReal.toReal_rpow]
  congr 1
  have hint : Integrable (fun x : X ↦ dist x o ^ p) (μ.toProbabilityMeasure : Measure X) := by
    refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o ^ p)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Real.rpow_nonneg dist_nonneg _)]
    have heq : (fun x : X ↦ ENNReal.ofReal (dist x o ^ p)) = fun x ↦ edist x o ^ p := by
      funext x
      rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, edist_dist]
    rw [heq]
    exact μ.finiteMoment
  rw [show (fun y : X ↦ edist o y ^ p) = fun x ↦ ENNReal.ofReal (dist x o ^ p) from by
    funext x; rw [edist_comm o, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _)
    hint.aestronglyMeasurable]

/-- Forward direction of `23.01`: `W_p`-convergence implies both weak convergence and convergence
of the `p`-th moments about `o`. -/
theorem tendsto_weak_and_moment_of_tendsto [hp : Fact (1 ≤ p)] {ι : Type*} {l : Filter ι}
    {μs : ι → WassersteinPProbability p o} {μ : WassersteinPProbability p o}
    (hW : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ (μs i).toProbabilityMeasure) l (𝓝 μ.toProbabilityMeasure) ∧
      Tendsto (fun i ↦ ∫ x, dist x o ^ p ∂((μs i).toProbabilityMeasure : Measure X)) l
        (𝓝 (∫ x, dist x o ^ p ∂(μ.toProbabilityMeasure : Measure X))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  refine ⟨(continuous_toProbabilityMeasure o).continuousAt.tendsto.comp hW, ?_⟩
  have hmom_root : Tendsto (fun i ↦ (∫ x, dist x o ^ p
      ∂((μs i).toProbabilityMeasure : Measure X)) ^ (1 / p)) l
      (𝓝 ((∫ x, dist x o ^ p ∂(μ.toProbabilityMeasure : Measure X)) ^ (1 / p))) := by
    have ht := (continuous_id.dist
      (continuous_const (y := dirac (zero_le_one.trans hp.out) o o))).continuousAt.tendsto.comp hW
    simpa only [Function.comp_def, id_eq, dist_dirac_self] using ht
  have hpow := hmom_root.rpow_const (Or.inr hp0.le)
  have heq : ∀ ν : WassersteinPProbability p o,
      ((∫ x, dist x o ^ p ∂(ν.toProbabilityMeasure : Measure X)) ^ (1 / p)) ^ p =
        ∫ x, dist x o ^ p ∂(ν.toProbabilityMeasure : Measure X) := fun ν ↦ by
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  simpa only [heq] using hpow

section Completeness

omit [StandardBorelSpace X] in
private theorem root_tail_p {p : ℝ} (hp : 1 ≤ p) (Γ : Measure (ℕ → X)) (L : (ℕ → X) → X)
    (hL : Measurable L) (hlim : ∀ᵐ ω ∂Γ, Tendsto ω atTop (𝓝 (L ω))) (n : ℕ) :
    (∫⁻ ω, edist (ω n) (L ω) ^ p ∂Γ) ^ (1 / p) ≤
      ∑' m, (∫⁻ ω, edist (ω (n + m)) (ω (n + m + 1)) ^ p ∂Γ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm (m : ℕ) : AEStronglyMeasurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + m))) Γ :=
    (by fun_prop : Measurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + m)))).aestronglyMeasurable
  have hl : AEStronglyMeasurable (fun ω : ℕ → X ↦ dist (ω n) (L ω)) Γ :=
    ((measurable_pi_apply n).dist hL).aestronglyMeasurable
  rw [← eLpNorm_dist_p hp0 Γ _ _ hl]
  have hq : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hb (m : ℕ) : eLpNorm (fun ω : ℕ → X ↦ dist (ω n) (ω (n + m))) (ENNReal.ofReal p) Γ ≤
      ∑' k, (∫⁻ ω, edist (ω (n + k)) (ω (n + k + 1)) ^ p ∂Γ) ^ (1 / p) := by
    calc
      _ ≤ eLpNorm (∑ k ∈ range m, fun ω : ℕ → X ↦
          dist (ω (n + k)) (ω (n + k + 1))) (ENNReal.ofReal p) Γ := by
        apply eLpNorm_mono_real (hm m)
        intro ω
        simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Finset.sum_apply]
        simpa only [Nat.add_zero, Nat.add_assoc] using
          dist_le_range_sum_dist (fun k ↦ ω (n + k)) m
      _ ≤ ∑ k ∈ range m, eLpNorm (fun ω : ℕ → X ↦
          dist (ω (n + k)) (ω (n + k + 1))) (ENNReal.ofReal p) Γ := eLpNorm_sum_le hq
      _ ≤ ∑' k, eLpNorm (fun ω : ℕ → X ↦
          dist (ω (n + k)) (ω (n + k + 1))) (ENNReal.ofReal p) Γ := ENNReal.sum_le_tsum _
      _ = _ := by
        congr 1
        funext k
        exact eLpNorm_dist_p hp0 Γ _ _ ((by fun_prop : Measurable
          (fun ω : ℕ → X ↦ dist (ω (n + k)) (ω (n + k + 1)))).aestronglyMeasurable)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Filter.Eventually.of_forall hb) hm hl
  filter_upwards [hlim] with ω hω
  have ht : Tendsto (fun m ↦ ω (n + m)) atTop (𝓝 (L ω)) := by
    simpa only [Function.comp_def, Nat.add_comm] using hω.comp (tendsto_add_atTop_nat n)
  exact tendsto_const_nhds.dist ht

variable [CompleteSpace X]

omit [StandardBorelSpace X] in
/-- Optimal `W_p` couplings exist on complete second-countable Borel metric spaces (`23.01`). -/
theorem exists_optimal_wassersteinPCoupling (p : ℝ) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), IsCoupling π μ ν ∧
      (∫⁻ z, edist z.1 z.2 ^ p ∂π) = wassersteinPCost p μ ν := by
  have hC : Continuous (fun z : X × X ↦ edist z.1 z.2 ^ p) := by fun_prop
  obtain ⟨π, hπ, hmin⟩ :=
    ProbabilityTheory.exists_isCoupling_minimal_cost μ.toProbabilityMeasure ν.toProbabilityMeasure
      hC.lowerSemicontinuous
  change IsCoupling π μ ν at hπ
  change ∀ ρ : Measure (X × X), IsCoupling ρ μ ν →
    (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂ρ at hmin
  exact ⟨π, hπ, le_antisymm (le_iInf₂ hmin) (wassersteinPCost_le_lintegral hπ)⟩

/-- Summable `L^p`-coupling jumps construct an actual limit probability with `W_p` tail bounds. -/
theorem exists_wassersteinP_limit_of_summable_couplings {p : ℝ} (hp : 1 ≤ p)
    (μ : ℕ → Measure X) (π : ℕ → Measure (X × X))
    [∀ n, IsProbabilityMeasure (μ n)] (hπ : ∀ n, IsCoupling (π n) (μ n) (μ (n + 1)))
    (hcost : (∑' n, (∫⁻ z, edist z.1 z.2 ^ p ∂π n) ^ (1 / p)) < ∞) :
    ∃ ν : ProbabilityMeasure X,
      (∀ n, wassersteinPEDist p (μ n) (ν : Measure X) ≤
        ∑' m, (∫⁻ z, edist z.1 z.2 ^ p ∂π (n + m)) ^ (1 / p)) ∧
      Tendsto (fun n ↦ wassersteinPEDist p (μ n) (ν : Measure X)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop (𝓝 ν) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨Γ, hprob, h₁, h₂⟩ := exists_measure_chain_coupling μ π hπ
  let : IsProbabilityMeasure Γ := hprob
  have he (n : ℕ) : (∫⁻ ω, edist (ω n) (ω (n + 1)) ^ p ∂Γ) =
      ∫⁻ z, edist z.1 z.2 ^ p ∂π n := by
    have hh := lintegral_map (μ := Γ)
      (by fun_prop : Measurable (fun z : X × X ↦ edist z.1 z.2 ^ p))
      (by fun_prop : Measurable (fun ω : ℕ → X ↦ (ω n, ω (n + 1))))
    rw [h₂ n] at hh
    exact hh.symm
  have hE : (∑' n, ∫⁻ ω, edist (ω n) (ω (n + 1)) ∂Γ) < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n ↦ ?_) hcost
    rw [← he]
    have hf : AEStronglyMeasurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + 1))) Γ :=
      (by fun_prop : Measurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + 1)))).aestronglyMeasurable
    have h1 : eLpNorm (fun ω : ℕ → X ↦ dist (ω n) (ω (n + 1))) (ENNReal.ofReal 1) Γ =
        ∫⁻ ω, edist (ω n) (ω (n + 1)) ∂Γ := by
      rw [eLpNorm_dist_p one_pos Γ _ _ hf]
      norm_num
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := Γ)
      (f := fun ω : ℕ → X ↦ dist (ω n) (ω (n + 1))) (ENNReal.ofReal_le_ofReal hp)
    rw [h1, eLpNorm_dist_p hp0 Γ _ _ hf] at hle
    exact hle
  let o : X := Classical.choice (nonempty_of_isProbabilityMeasure (μ 0))
  obtain ⟨L, hL, hlim, _⟩ := exists_measurable_path_limit_of_summable_expected_jumps o Γ hE
  let ν : ProbabilityMeasure X := ⟨Γ.map L, inferInstance⟩
  have hb (n : ℕ) : wassersteinPEDist p (μ n) (ν : Measure X) ≤
      ∑' m, (∫⁻ z, edist z.1 z.2 ^ p ∂π (n + m)) ^ (1 / p) := by
    have hm : Measurable (fun ω : ℕ → X ↦ (ω n, L ω)) := (measurable_pi_apply n).prodMk hL
    have hγ : IsCoupling (Γ.map (fun ω ↦ (ω n, L ω))) (μ n) (ν : Measure X) := by
      constructor
      · rw [Measure.map_map measurable_fst hm]; exact h₁ n
      · rw [Measure.map_map measurable_snd hm]; rfl
    calc
      _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂Γ.map (fun ω ↦ (ω n, L ω))) ^ (1 / p) :=
        wassersteinPEDist_le_lintegral_rpow hp0 hγ
      _ = (∫⁻ ω, edist (ω n) (L ω) ^ p ∂Γ) ^ (1 / p) := by rw [lintegral_map (by fun_prop) hm]
      _ ≤ ∑' m, (∫⁻ ω, edist (ω (n + m)) (ω (n + m + 1)) ^ p ∂Γ) ^ (1 / p) :=
        root_tail_p hp Γ L hL hlim n
      _ = _ := by simp only [he]
  have ht : Tendsto (fun n ↦ ∑' m,
      (∫⁻ z, edist z.1 z.2 ^ p ∂π (n + m)) ^ (1 / p)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using ENNReal.tendsto_sum_nat_add
      (fun n ↦ (∫⁻ z, edist z.1 z.2 ^ p ∂π n) ^ (1 / p)) hcost.ne
  have hW := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hb
  have hOne : Tendsto (fun n ↦ wassersteinOneEDist (μ n) (ν : Measure X)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun _ ↦ zero_le)
      (fun _ ↦ wassersteinOneEDist_le_wassersteinPEDist hp)
  exact ⟨ν, hb, hW, ProbabilityMeasure.tendsto_of_wassersteinOneEDist hOne⟩

/-- **Completeness of the general `W_p` metric (`1 ≤ p < ∞`) (`23.01`).** On any complete
second-countable Borel metric space, `WassersteinPProbability p o` is a complete metric space
([villani2009], Theorem 6.18; [panaretos2019]). -/
@[main_result,
  cite villani2009 "Theorem 6.18 (Completeness of Wp metric space)" (relation := exact)]
instance instCompleteSpace [hp : Fact (1 ≤ p)] (o : X) :
    CompleteSpace (WassersteinPProbability p o) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨φ, hφ, hsum⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq u hu
  let μ n : Measure X := ((u (φ n)).toProbabilityMeasure : Measure X)
  let (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp [μ]; infer_instance
  choose π hπ hc using fun n ↦ exists_optimal_wassersteinPCoupling p (μ n) (μ (n + 1))
  have hcost : (∑' n, (∫⁻ z, edist z.1 z.2 ^ p ∂π n) ^ (1 / p)) < ∞ := by
    simp_rw [hc]
    change (∑' n, edist (u (φ n)) (u (φ (n + 1)))) < ∞
    have hs : Summable (fun n ↦ dist (u (φ n)) (u (φ (n + 1)))) :=
      hsum.congr (fun n ↦ dist_comm _ _)
    simp_rw [edist_dist]
    exact hs.tsum_ofReal_lt_top
  obtain ⟨ν, hb, hlim, _⟩ := exists_wassersteinP_limit_of_summable_couplings hp.out μ π hπ hcost
  have hroot : wassersteinPEDist p (μ 0) (ν : Measure X) < ∞ :=
    (hb 0).trans_lt (by simpa using hcost)
  have hfin : wassersteinPCost p (μ 0) (ν : Measure X) < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hroot
  obtain ⟨γ, hγ, he⟩ := exists_optimal_wassersteinPCoupling p (μ 0) (ν : Measure X)
  have hswap : (∫⁻ z, edist z.1 z.2 ^ p ∂γ.map Prod.swap) =
      wassersteinPCost p (μ 0) (ν : Measure X) := by
    rw [lintegral_map (by fun_prop) measurable_swap]
    change (∫⁻ z, edist z.2 z.1 ^ p ∂γ) = _
    simpa only [edist_comm] using he
  have hν_fin : (∫⁻ x, edist x o ^ p ∂(ν : Measure X)) < ∞ := by
    have hs : Measurable (fun x : X ↦ edist x o ^ p) := by fun_prop
    have hm : (∫⁻ z, edist z.2 o ^ p ∂γ.map Prod.swap) = ∫⁻ x, edist x o ^ p ∂μ 0 := by
      rw [← hγ.map_swap.map_snd, lintegral_map hs measurable_snd]
    have hl : (∫⁻ x, edist x o ^ p ∂(ν : Measure X)) =
        ∫⁻ z, edist z.1 o ^ p ∂γ.map Prod.swap := by
      rw [← hγ.map_swap.map_fst, lintegral_map hs measurable_fst]
    rw [hl]
    calc (∫⁻ z, edist z.1 o ^ p ∂γ.map Prod.swap)
        ≤ ∫⁻ z, (2 : ℝ≥0∞) ^ p * (edist z.1 z.2 ^ p + edist z.2 o ^ p) ∂γ.map Prod.swap :=
          lintegral_mono fun z ↦ edist_rpow_le_two_rpow_mul hp0.le z.1 z.2 o
      _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ z, edist z.1 z.2 ^ p ∂γ.map Prod.swap) +
            (∫⁻ z, edist z.2 o ^ p ∂γ.map Prod.swap)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ = (2 : ℝ≥0∞) ^ p * (wassersteinPCost p (μ 0) (ν : Measure X) +
            ∫⁻ x, edist x o ^ p ∂μ 0) := by rw [hswap, hm]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le (by norm_num))
          (ENNReal.add_lt_top.mpr ⟨hfin, (u (φ 0)).finiteMoment⟩)
  refine ⟨⟨ν, hν_fin⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  exact hlim

end Completeness

end BorelMetricSpace

end SecondCountable

end WassersteinPProbability

end MetricSpaceBundle

end ProbabilityTheory
