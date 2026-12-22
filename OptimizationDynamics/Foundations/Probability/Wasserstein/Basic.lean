/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Couplings and the Wasserstein-1 distance

A *coupling* (transport plan) of two measures `μ` on `α` and `ν` on `β` is a measure on `α × β`
whose marginals are `μ` and `ν`. On a pseudo-extended metric space, the *Wasserstein-1*
(Kantorovich–Rubinstein) distance of two measures is the least expected displacement of a
coupling,

`wassersteinOneEDist μ ν = ⨅ π coupling of μ and ν, ∫⁻ p, edist p.1 p.2 ∂π`.

It is valued in `ℝ≥0∞`, so no integrability conditions are needed in the definition: it is `∞`
when no coupling of finite cost exists (in particular when `μ` and `ν` have different masses).

## Main definitions

* `ProbabilityTheory.IsCoupling π μ ν`: `π` has marginals `μ` and `ν`.
* `ProbabilityTheory.wassersteinOneEDist μ ν`: the Wasserstein-1 distance, in `ℝ≥0∞`.
* `ProbabilityTheory.wassersteinOneDist μ ν`: its real part.

## Main results

* `ProbabilityTheory.wassersteinOneEDist_self`, `ProbabilityTheory.wassersteinOneEDist_comm`.
* `ProbabilityTheory.wassersteinOneEDist_map_le`: a transport map bounds the distance by its
  expected displacement; `ProbabilityTheory.wassersteinOneEDist_map_add_const_le`: translations;
  `ProbabilityTheory.wassersteinOneEDist_dirac`: Dirac masses.
* `ProbabilityTheory.wassersteinOneEDist_lt_top`: probability measures with finite first moments
  are at finite distance.
* `ProbabilityTheory.wassersteinOneEDist_prod_le`: the distance of product measures is at most
  the sum of the distances of the factors.
* `ProbabilityTheory.edist_integral_le_wassersteinOneEDist`: the easy direction of
  Kantorovich–Rubinstein duality, `|∫ f dμ - ∫ f dν| ≤ L W₁(μ, ν)` for `L`-Lipschitz `f`.

## Implementation notes

The gluing construction and triangle inequalities are in the opt-in module
`OptimizationDynamics.Foundations.Probability.Wasserstein.Gluing`.

## References

* [V. M. Panaretos and Y. Zemel, *Statistical aspects of Wasserstein distances*][panaretos2019],
  Section 1.2 (definition) and Section 2.3 (the Kantorovich–Rubinstein representation).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Coupling

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `π` is a *coupling* (transport plan) of `μ` and `ν`: its marginals are `μ` and `ν`. -/
structure IsCoupling (π : Measure (α × β)) (μ : Measure α) (ν : Measure β) : Prop where
  /-- The first marginal of `π` is `μ`. -/
  map_fst : π.map Prod.fst = μ
  /-- The second marginal of `π` is `ν`. -/
  map_snd : π.map Prod.snd = ν

variable {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}

/-- The first marginal of a coupling evaluated on a measurable set. -/
theorem IsCoupling.measure_preimage_fst (h : IsCoupling π μ ν) {s : Set α}
    (hs : MeasurableSet s) : π (Prod.fst ⁻¹' s) = μ s := by
  rw [← h.map_fst, Measure.map_apply measurable_fst hs]

/-- The second marginal of a coupling evaluated on a measurable set. -/
theorem IsCoupling.measure_preimage_snd (h : IsCoupling π μ ν) {s : Set β}
    (hs : MeasurableSet s) : π (Prod.snd ⁻¹' s) = ν s := by
  rw [← h.map_snd, Measure.map_apply measurable_snd hs]

theorem IsCoupling.measure_univ (h : IsCoupling π μ ν) : π univ = μ univ := by
  simpa using h.measure_preimage_fst MeasurableSet.univ

/-- The two marginals of a coupling have the same total mass. -/
theorem IsCoupling.measure_univ_eq (hπ : IsCoupling π μ ν) : μ univ = ν univ := by
  rw [← hπ.map_fst, ← hπ.map_snd, Measure.map_apply measurable_fst MeasurableSet.univ,
    Measure.map_apply measurable_snd MeasurableSet.univ]
  rfl

/-- A coupling to a Dirac measure integrates every measurable cost slice exactly
against its first marginal. No metric, probability normalization or finite-cost
hypothesis is needed. Measurability is required only on the occupied slice. -/
theorem IsCoupling.lintegral_eq_of_dirac_right [MeasurableSingletonClass β] {b : β}
    (hπ : IsCoupling π μ (Measure.dirac b))
    {C : α × β → ℝ≥0∞} (hC : Measurable (fun x ↦ C (x, b))) :
    (∫⁻ p, C p ∂π) = ∫⁻ x, C (x, b) ∂μ := by
  have hsnd : ∀ᵐ p ∂π, p.2 = b := by
    rw [ae_iff, show {p : α × β | ¬p.2 = b} = Prod.snd ⁻¹' {b}ᶜ from rfl,
      hπ.measure_preimage_snd (measurableSet_singleton b).compl]
    simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl]
  have hmap := lintegral_map (μ := π) hC measurable_fst
  rw [hπ.map_fst] at hmap
  calc
    _ = ∫⁻ p, C (p.1, b) ∂π := lintegral_congr_ae (hsnd.mono fun ⟨a, y⟩ hy ↦ by
      change y = b at hy
      change C (a, y) = C (a, b)
      rw [hy])
    _ = _ := hmap.symm

/-- A coupling of a finite measure is a finite measure. -/
theorem IsCoupling.isFiniteMeasure (h : IsCoupling π μ ν) [IsFiniteMeasure μ] :
    IsFiniteMeasure π :=
  ⟨by rw [h.measure_univ]; exact measure_lt_top _ _⟩

/-- A coupling of a probability measure is a probability measure. -/
theorem IsCoupling.isProbabilityMeasure (h : IsCoupling π μ ν) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure π :=
  ⟨by rw [h.measure_univ]; exact MeasureTheory.measure_univ⟩

/-- Swapping the coordinates of a coupling of `μ` and `ν` gives a coupling of `ν` and `μ`. -/
theorem IsCoupling.map_swap (h : IsCoupling π μ ν) : IsCoupling (π.map Prod.swap) ν μ :=
  ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact h.map_snd,
    by rw [Measure.map_map measurable_snd measurable_swap]; exact h.map_fst⟩

/-- The independent coupling of two probability measures. -/
theorem isCoupling_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsCoupling (μ.prod ν) μ ν :=
  ⟨by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩

/-- The coupling induced by a transport map `T`: the law of `(X, T X)` for `X ∼ μ` is a coupling
of `μ` and the push-forward `μ.map T`. -/
theorem isCoupling_map_prodMk (μ : Measure α) {T : α → β} (hT : AEMeasurable T μ) :
    IsCoupling (μ.map fun x ↦ (x, T x)) μ (μ.map T) := by
  have hpair : AEMeasurable (fun x ↦ (x, T x)) μ := aemeasurable_id.prodMk hT
  refine ⟨?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    exact Measure.map_id
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl

/-- **Product couplings.** Couplings `π₁` of `μ₁` and `ν₁` and `π₂` of `μ₂` and `ν₂` give a
coupling of `μ₁ ⊗ μ₂` and `ν₁ ⊗ ν₂`: sample both independently and regroup the coordinates. -/
theorem IsCoupling.prod {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {π₂ : Measure (γ × δ)} {μ₂ : Measure γ} {ν₂ : Measure δ} [SFinite π] [SFinite π₂]
    (h₁ : IsCoupling π μ ν) (h₂ : IsCoupling π₂ μ₂ ν₂) :
    IsCoupling ((π.prod π₂).map fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) (μ.prod μ₂)
      (ν.prod ν₂) := by
  have hs : Measurable fun z : (α × β) × (γ × δ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by
    fun_prop
  refine ⟨?_, ?_⟩
  · rw [Measure.map_map measurable_fst hs, ← h₁.map_fst, ← h₂.map_fst,
      Measure.map_prod_map _ _ measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hs, ← h₁.map_snd, ← h₂.map_snd,
      Measure.map_prod_map _ _ measurable_snd measurable_snd]
    rfl

end Coupling

section Wasserstein

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α] {μ ν : Measure α}

/-- The *Wasserstein-1* (Kantorovich–Rubinstein) distance between two measures: the infimum over
all couplings `π` of `μ` and `ν` of the expected displacement `∫⁻ p, edist p.1 p.2 ∂π`. It is `∞`
if there is no coupling of finite cost.

The intended setting is a separable metric space with its Borel σ-algebra
(`[SecondCountableTopology α] [OpensMeasurableSpace α]`), where `edist` is measurable on `α × α`
and this is the textbook distance. The definition makes sense for any measurable structure; if
`edist` is not measurable, `∫⁻` is the lower integral, and the results of this file (which only use
monotonicity and pointwise bounds) remain valid. -/
noncomputable def wassersteinOneEDist (μ ν : Measure α) : ℝ≥0∞ :=
  ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν), ∫⁻ p, edist p.1 p.2 ∂π

/-- The real-valued Wasserstein-1 distance; it is `0` when `wassersteinOneEDist μ ν = ∞`. -/
noncomputable def wassersteinOneDist (μ ν : Measure α) : ℝ :=
  (wassersteinOneEDist μ ν).toReal

/-- Every coupling bounds the Wasserstein-1 distance by its expected displacement. -/
theorem wassersteinOneEDist_le_lintegral {π : Measure (α × α)} (hπ : IsCoupling π μ ν) :
    wassersteinOneEDist μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂π :=
  iInf₂_le π hπ

/-- A lower bound on the expected displacement of every coupling bounds the Wasserstein-1
distance from below. -/
theorem le_wassersteinOneEDist {c : ℝ≥0∞}
    (h : ∀ π : Measure (α × α), IsCoupling π μ ν → c ≤ ∫⁻ p, edist p.1 p.2 ∂π) :
    c ≤ wassersteinOneEDist μ ν :=
  le_iInf₂ h

/-- **A transport map bounds the Wasserstein distance.** If `T` pushes `μ` forward to `ν`, then
`W₁(μ, ν) ≤ ∫⁻ edist x (T x) dμ`. -/
theorem wassersteinOneEDist_map_le {T : α → α} (hT : AEMeasurable T μ) :
    wassersteinOneEDist μ (μ.map T) ≤ ∫⁻ x, edist x (T x) ∂μ := by
  exact (wassersteinOneEDist_le_lintegral (isCoupling_map_prodMk μ hT)).trans
    (lintegral_map_le _ (aemeasurable_id.prodMk hT))

@[simp]
theorem wassersteinOneEDist_self (μ : Measure α) : wassersteinOneEDist μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have := wassersteinOneEDist_map_le (μ := μ) aemeasurable_id
  simpa using this

theorem wassersteinOneEDist_comm (μ ν : Measure α) :
    wassersteinOneEDist μ ν = wassersteinOneEDist ν μ := by
  suffices h : ∀ μ ν : Measure α, wassersteinOneEDist ν μ ≤ wassersteinOneEDist μ ν from
    le_antisymm (h ν μ) (h μ ν)
  intro μ ν
  refine le_wassersteinOneEDist fun π hπ ↦ ?_
  refine (wassersteinOneEDist_le_lintegral hπ.map_swap).trans_eq ?_
  rw [show (Prod.swap : α × α → α × α) = MeasurableEquiv.prodComm from rfl,
    lintegral_map_equiv]
  exact lintegral_congr fun p ↦ edist_comm _ _

/-- The independent coupling bounds the Wasserstein distance by the sum of the first moments about
any point `x₀`. -/
theorem wassersteinOneEDist_le_lintegral_add [OpensMeasurableSpace α] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x₀ : α) :
    wassersteinOneEDist μ ν ≤ ∫⁻ x, edist x x₀ ∂μ + ∫⁻ y, edist y x₀ ∂ν := by
  have hm : Measurable fun x : α ↦ edist x x₀ := (continuous_id.edist continuous_const).measurable
  refine (wassersteinOneEDist_le_lintegral (isCoupling_prod μ ν)).trans ?_
  calc ∫⁻ p, edist p.1 p.2 ∂μ.prod ν
      ≤ ∫⁻ p, (edist p.1 x₀ + edist p.2 x₀) ∂μ.prod ν :=
        lintegral_mono fun p ↦ (edist_triangle _ x₀ _).trans_eq (by rw [edist_comm x₀])
    _ = ∫⁻ p, edist p.1 x₀ ∂μ.prod ν + ∫⁻ p, edist p.2 x₀ ∂μ.prod ν :=
        lintegral_add_left (hm.comp measurable_fst) _
    _ = ∫⁻ x, edist x x₀ ∂μ + ∫⁻ y, edist y x₀ ∂ν := by
        rw [← lintegral_map hm measurable_fst, ← lintegral_map hm measurable_snd,
          (isCoupling_prod μ ν).map_fst, (isCoupling_prod μ ν).map_snd]

/-- Probability measures with finite first moments are at finite Wasserstein-1 distance. -/
theorem wassersteinOneEDist_lt_top [OpensMeasurableSpace α] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x₀ : α) (hμ : ∫⁻ x, edist x x₀ ∂μ < ∞)
    (hν : ∫⁻ y, edist y x₀ ∂ν < ∞) : wassersteinOneEDist μ ν < ∞ :=
  (wassersteinOneEDist_le_lintegral_add x₀).trans_lt (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)

/-- **Lipschitz test functions along a coupling.** If `π` couples `μ` and `ν` and `f` is
`L`-Lipschitz and integrable for both, then `‖∫ f dμ - ∫ f dν‖ ≤ L ∫⁻ edist p.1 p.2 dπ`. -/
theorem edist_integral_le_mul_lintegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {L : ℝ≥0} (hf : LipschitzWith L f) (hμ : Integrable f μ) (hν : Integrable f ν)
    {π : Measure (α × α)} (hπ : IsCoupling π μ ν) :
    edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ L * ∫⁻ p, edist p.1 p.2 ∂π := by
  rw [← hπ.map_fst] at hμ ⊢
  rw [← hπ.map_snd] at hν ⊢
  have h1 : Integrable (fun p : α × α ↦ f p.1) π := hμ.comp_measurable measurable_fst
  have h2 : Integrable (fun p : α × α ↦ f p.2) π := hν.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable hμ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hν.aestronglyMeasurable, edist_eq_enorm_sub,
    ← integral_sub h1 h2,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun p ↦ ?_)
  rw [← edist_eq_enorm_sub]
  exact hf.edist_le_mul _ _

/-- **Kantorovich–Rubinstein, easy direction.** For probability measures `μ`, `ν` and an
`L`-Lipschitz function `f` integrable for both, `‖∫ f dμ - ∫ f dν‖ ≤ L W₁(μ, ν)`. This is the
inequality `≤` in the Kantorovich–Rubinstein representation of `W₁` stated in [panaretos2019],
Section 2.3. It differs from the source, which states the equality on separable metric spaces for
real test functions, by proving only this inequality, on every pseudo-extended metric space, for
test functions with values in a normed space. -/
@[main_result, cite panaretos2019 "Section 2.3 (arXiv v3)" (relation := adapted)]
theorem kantorovichRubinstein_lipschitzBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ L * wassersteinOneEDist μ ν := by
  rcases eq_or_ne L 0 with rfl | hL
  · simpa using edist_integral_le_mul_lintegral hf hμ hν (isCoupling_prod μ ν)
  rw [wassersteinOneEDist, ENNReal.mul_iInf_of_ne (by simpa using hL) ENNReal.coe_ne_top]
  refine le_iInf fun π ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hL) ENNReal.coe_ne_top]
  exact le_iInf fun hπ ↦ edist_integral_le_mul_lintegral hf hμ hν hπ

/-- **Kantorovich–Rubinstein, easy direction, real form.** If `μ` and `ν` are probability
measures at finite Wasserstein-1 distance and `f` is `L`-Lipschitz and integrable for both, then
`‖∫ f dμ - ∫ f dν‖ ≤ L W₁(μ, ν)`. -/
theorem norm_integral_sub_le_mul_wassersteinOneDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : wassersteinOneEDist μ ν ≠ ∞) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ L * wassersteinOneDist μ ν := by
  have hfin : (L : ℝ≥0∞) * wassersteinOneEDist μ ν ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hW
  have := ENNReal.toReal_mono hfin (kantorovichRubinstein_lipschitzBound hf hμ hν)
  rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm, ENNReal.toReal_mul,
    ENNReal.coe_toReal] at this

/-- **Dirac masses.** The Wasserstein-1 distance of two Dirac masses is the distance of the
points: the only coupling is the Dirac mass at the pair. -/
theorem wassersteinOneEDist_dirac [MeasurableSingletonClass α] (a b : α) :
    wassersteinOneEDist (Measure.dirac a) (Measure.dirac b) = edist a b := by
  apply le_antisymm
  · have h := wassersteinOneEDist_map_le (μ := Measure.dirac a) (T := fun _ ↦ b)
      aemeasurable_const
    rwa [Measure.map_const, measure_univ, one_smul, lintegral_dirac] at h
  · refine le_wassersteinOneEDist fun π hπ ↦ ?_
    have := hπ.isProbabilityMeasure
    have h1 : ∀ᵐ p ∂π, p.1 = a := by
      rw [ae_iff, show {p : α × α | ¬p.1 = a} = Prod.fst ⁻¹' {a}ᶜ from rfl,
        hπ.measure_preimage_fst (measurableSet_singleton a).compl]
      simp [Measure.dirac_apply' _ (measurableSet_singleton a).compl]
    have h2 : ∀ᵐ p ∂π, p.2 = b := by
      rw [ae_iff, show {p : α × α | ¬p.2 = b} = Prod.snd ⁻¹' {b}ᶜ from rfl,
        hπ.measure_preimage_snd (measurableSet_singleton b).compl]
      simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl]
    rw [lintegral_congr_ae ((h1.and h2).mono fun p hp ↦ by rw [hp.1, hp.2])]
    simp

/-- **Translations.** Translating a probability measure on a normed group by `d` moves it by at
most `‖d‖` in the Wasserstein-1 distance. -/
theorem wassersteinOneEDist_map_add_const_le {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd E] (μ : Measure E) [IsProbabilityMeasure μ] (d : E) :
    wassersteinOneEDist μ (μ.map (· + d)) ≤ ‖d‖ₑ := by
  refine (wassersteinOneEDist_map_le (measurable_add_const d).aemeasurable).trans_eq ?_
  simp [edist_eq_enorm_sub]

/-- **Wasserstein distance of products.** For the product (maximum) metric,
`W₁(μ₁ ⊗ μ₂, ν₁ ⊗ ν₂) ≤ W₁(μ₁, ν₁) + W₁(μ₂, ν₂)`. -/
theorem wassersteinOneEDist_prod_le [SecondCountableTopology α] [OpensMeasurableSpace α]
    {β : Type*} [PseudoEMetricSpace β] [MeasurableSpace β] [SecondCountableTopology β]
    [OpensMeasurableSpace β] (μ ν : Measure α) (μ₂ ν₂ : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ₂] :
    wassersteinOneEDist (μ.prod μ₂) (ν.prod ν₂) ≤
      wassersteinOneEDist μ ν + wassersteinOneEDist μ₂ ν₂ := by
  simp only [wassersteinOneEDist, iInf_subtype']
  refine ENNReal.le_iInf_add_iInf fun ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ ↦ ?_
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  have hs : Measurable fun z : (α × α) × (β × β) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by
    fun_prop
  refine (iInf_le _ ⟨_, h₁.prod h₂⟩).trans ?_
  simp only
  rw [lintegral_map (measurable_edist) hs]
  calc ∫⁻ z, edist (z.1.1, z.2.1) (z.1.2, z.2.2) ∂π₁.prod π₂
      ≤ ∫⁻ z, (edist z.1.1 z.1.2 + edist z.2.1 z.2.2) ∂π₁.prod π₂ :=
        lintegral_mono fun z ↦ by rw [Prod.edist_eq]; exact max_le_add_of_nonneg zero_le zero_le
    _ = ∫⁻ p, edist p.1 p.2 ∂π₁ + ∫⁻ p, edist p.1 p.2 ∂π₂ := by
        have h1 : ∫⁻ z, edist z.1.1 z.1.2 ∂π₁.prod π₂ = ∫⁻ p, edist p.1 p.2 ∂π₁ := by
          have := (lintegral_map (μ := π₁.prod π₂) measurable_edist measurable_fst).symm
          rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
        have h2 : ∫⁻ z, edist z.2.1 z.2.2 ∂π₁.prod π₂ = ∫⁻ p, edist p.1 p.2 ∂π₂ := by
          have := (lintegral_map (μ := π₁.prod π₂) measurable_edist measurable_snd).symm
          rwa [Measure.map_snd_prod, measure_univ, one_smul] at this
        rw [lintegral_add_left (f := fun z : (α × α) × (β × β) ↦ edist z.1.1 z.1.2)
          (measurable_edist.comp measurable_fst), h1, h2]

end Wasserstein

end ProbabilityTheory

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias _root_.ProbabilityTheory.edist_integral_le_mul_wassersteinOneEDist :=
  ProbabilityTheory.kantorovichRubinstein_lipschitzBound

end OptimizationDynamics
