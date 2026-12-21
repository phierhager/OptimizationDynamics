/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.LasryLionsMonotonicity
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Variational mean-field games, weak-compact existence, and equilibrium uniqueness

Formalizes general measure-space variational mean-field games (`20.12`) and mean-field
equilibrium uniqueness (`20.10`) on arbitrary measurable and compact topological spaces:

- Measure-space Nash equilibrium `IsMeasureMFGEquilibrium` and variational inequality
  `IsMeasureMFGVI` (`measure_mfg_equilibrium_iff_vi`).
- First-order optimality (`measure_mfg_equilibrium_of_isMinOn_potential`, requiring no
  convexity) and full equilibrium vs. potential-minimizer equivalence under Lasry-Lions
  monotonicity (`measure_mfg_equilibrium_iff_potential_minimizer`).
- Weak-compact variational existence (`exists_measure_mfg_equilibrium_of_compact` on
  arbitrary compact sets `𝒞 ⊆ ProbabilityMeasure X`, and Prokhorov specialization
  `exists_measure_mfg_equilibrium_compact_space` on compact Hausdorff Borel spaces).
- Measure-space equilibrium uniqueness under strict Lasry-Lions monotonicity
  (`measure_mfg_unique_of_strict_lasry_lions_monotone`).
- Continuous-time HJB-Fokker-Planck MFG uniqueness via the Lasry-Lions Hamiltonian-Bregman
  duality identity (`hjb_fokker_planck_mfg_unique`), yielding both distribution uniqueness
  (`hjb_fokker_planck_mfg_unique_measures`) and gradient/control collapse under strictly convex
  Hamiltonians (`hjb_fokker_planck_mfg_unique_gradients`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace OptimizationDynamics.VariationalMFG

open OptimizationDynamics.LasryLionsMonotonicity

section MeasureVariationalMFG

variable {X : Type*} [MeasurableSpace X]

/-- Measure-space MFG equilibrium: `m ∈ 𝒞` minimizes the expected linear cost
`∫ (c₀ + F m) dμ` over all `μ ∈ 𝒞`. -/
def IsMeasureMFGEquilibrium (c₀ : X → ℝ) (F : ProbabilityMeasure X → X → ℝ)
    (𝒞 : Set (ProbabilityMeasure X)) (m : ProbabilityMeasure X) : Prop :=
  m ∈ 𝒞 ∧ ∀ μ ∈ 𝒞,
    ∫ x, (c₀ x + F m x) ∂(m : Measure X) ≤ ∫ x, (c₀ x + F m x) ∂(μ : Measure X)

/-- Measure-space MFG variational inequality: `0 ≤ ∫ (c₀ + F m) dμ - ∫ (c₀ + F m) dm`
for all `μ ∈ 𝒞`. -/
def IsMeasureMFGVI (c₀ : X → ℝ) (F : ProbabilityMeasure X → X → ℝ)
    (𝒞 : Set (ProbabilityMeasure X)) (m : ProbabilityMeasure X) : Prop :=
  m ∈ 𝒞 ∧ ∀ μ ∈ 𝒞,
    0 ≤ ∫ x, (c₀ x + F m x) ∂(μ : Measure X) - ∫ x, (c₀ x + F m x) ∂(m : Measure X)

theorem measure_mfg_equilibrium_iff_vi (c₀ : X → ℝ) (F : ProbabilityMeasure X → X → ℝ)
    (𝒞 : Set (ProbabilityMeasure X)) (m : ProbabilityMeasure X) :
    IsMeasureMFGEquilibrium c₀ F 𝒞 m ↔ IsMeasureMFGVI c₀ F 𝒞 m := by
  simp only [IsMeasureMFGEquilibrium, IsMeasureMFGVI, sub_nonneg]

private lemma hasDerivWithinAt_potential_mix
    {c₀ : X → ℝ} {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    {𝒞 : Set (ProbabilityMeasure X)} (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ μ ∈ 𝒞, Integrable c₀ (μ : Measure X))
    {m μ : ProbabilityMeasure X} (hm : m ∈ 𝒞) (hμ : μ ∈ 𝒞) :
    HasDerivWithinAt (fun t : ℝ ↦ E (probMix m μ t) + ∫ x, c₀ x ∂(probMix m μ t : Measure X))
      (∫ x, (c₀ x + F m x) ∂(μ : Measure X) - ∫ x, (c₀ x + F m x) ∂(m : Measure X))
      (Icc (0 : ℝ) 1) 0 := by
  obtain ⟨hint, hderiv⟩ := hE hm hμ
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ x, c₀ x ∂(probMix m μ t : Measure X) =
        (1 - t) * ∫ x, c₀ x ∂(m : Measure X) + t * ∫ x, c₀ x ∂(μ : Measure X) :=
    fun t ht ↦ integral_probMix ht (hc₀ m hm) (hc₀ μ hμ)
  have hd_lin : HasDerivWithinAt (fun t ↦ ∫ x, c₀ x ∂(probMix m μ t : Measure X))
      (∫ x, c₀ x ∂(μ : Measure X) - ∫ x, c₀ x ∂(m : Measure X)) (Icc (0 : ℝ) 1) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦
        (1 - t) * ∫ x, c₀ x ∂(m : Measure X) + t * ∫ x, c₀ x ∂(μ : Measure X))
        (∫ x, c₀ x ∂(μ : Measure X) - ∫ x, c₀ x ∂(m : Measure X)) 0 := by
      have hm_d : HasDerivAt (fun t : ℝ ↦ (1 - t) * ∫ x, c₀ x ∂(m : Measure X))
          ((-1) * ∫ x, c₀ x ∂(m : Measure X)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (∫ x, c₀ x ∂(m : Measure X))
      have hμ_d : HasDerivAt (fun t : ℝ ↦ t * ∫ x, c₀ x ∂(μ : Measure X))
          (1 * ∫ x, c₀ x ∂(μ : Measure X)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (∫ x, c₀ x ∂(μ : Measure X))
      convert hm_d.add hμ_d using 1
      ring
    exact haff.hasDerivWithinAt.congr hlin (hlin 0 (by simp))
  have hd_E : HasDerivWithinAt (fun t ↦ E (probMix m μ t))
      (∫ x, F m x ∂(μ : Measure X) - ∫ x, F m x ∂(m : Measure X)) (Icc (0 : ℝ) 1) 0 := by
    simpa only [probMix_zero] using hderiv 0 (by simp)
  have hsum := hd_E.add hd_lin
  have hdm : ∫ x, (c₀ x + F m x) ∂(m : Measure X) =
      ∫ x, c₀ x ∂(m : Measure X) + ∫ x, F m x ∂(m : Measure X) :=
    integral_add (hc₀ m hm) (by simpa only [probMix_zero] using (hint 0 (by simp)).1)
  have hdμ : ∫ x, (c₀ x + F m x) ∂(μ : Measure X) =
      ∫ x, c₀ x ∂(μ : Measure X) + ∫ x, F m x ∂(μ : Measure X) :=
    integral_add (hc₀ μ hμ) (by simpa only [probMix_zero] using (hint 0 (by simp)).2)
  have hdeq : ∫ x, (c₀ x + F m x) ∂(μ : Measure X) - ∫ x, (c₀ x + F m x) ∂(m : Measure X) =
      (∫ x, F m x ∂(μ : Measure X) - ∫ x, F m x ∂(m : Measure X)) +
        (∫ x, c₀ x ∂(μ : Measure X) - ∫ x, c₀ x ∂(m : Measure X)) := by
    rw [hdm, hdμ]; ring
  rwa [hdeq]

/-- Global minimizers of a differentiable potential `E μ + ∫ c₀ dμ` on a mixture-convex set
`𝒞` are always measure-MFG equilibria, without requiring convexity or monotonicity (`20.12`). -/
theorem measure_mfg_equilibrium_of_isMinOn_potential
    {c₀ : X → ℝ} {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    {𝒞 : Set (ProbabilityMeasure X)}
    (h𝒞 : IsMixtureConvex 𝒞) (hE : HasMixtureDerivative E F 𝒞)
    (hc₀ : ∀ μ ∈ 𝒞, Integrable c₀ (μ : Measure X))
    {m : ProbabilityMeasure X} (hm : m ∈ 𝒞)
    (hmin : IsMinOn (fun μ ↦ E μ + ∫ x, c₀ x ∂(μ : Measure X)) 𝒞 m) :
    IsMeasureMFGEquilibrium c₀ F 𝒞 m := by
  refine ⟨hm, fun μ hμ ↦ ?_⟩
  let φ (t : ℝ) : ℝ := E (probMix m μ t) + ∫ x, c₀ x ∂(probMix m μ t : Measure X)
  let d0 : ℝ := ∫ x, (c₀ x + F m x) ∂(μ : Measure X) - ∫ x, (c₀ x + F m x) ∂(m : Measure X)
  have hd_φ : HasDerivWithinAt φ d0 (Icc (0 : ℝ) 1) 0 :=
    hasDerivWithinAt_potential_mix hE hc₀ hm hμ
  have hslope : Tendsto (slope φ 0) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 d0) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd_φ).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩))
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ slope φ 0 t := by
    intro t ht
    rw [slope_def_field, sub_zero]
    have hmem : probMix m μ t ∈ 𝒞 := h𝒞 hm hμ t ⟨ht.1.le, ht.2.le⟩
    have hle : E m + ∫ x, c₀ x ∂(m : Measure X) ≤
        E (probMix m μ t) + ∫ x, c₀ x ∂(probMix m μ t : Measure X) := hmin hmem
    have hle' : φ 0 ≤ φ t := by dsimp only [φ]; rwa [probMix_zero]
    exact div_nonneg (sub_nonneg.mpr hle') ht.1.le
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm]
    exact closure_Ioo (by norm_num : (0 : ℝ) ≠ 1) ▸ (by simp : (0 : ℝ) ∈ Icc 0 1)
  have hd0_nonneg : 0 ≤ d0 := ge_of_tendsto hslope (eventually_nhdsWithin_of_forall hnonneg)
  exact sub_nonneg.mp hd0_nonneg

/-- **Variational characterization of monotone measure MFGs (`20.12`, `[lasry2007]`).**
On a mixture-convex set `𝒞 ⊆ ProbabilityMeasure X`, if `E` has mixture derivative `F` and `F`
is Lasry-Lions monotone on `𝒞`, then `m ∈ 𝒞` is a measure-MFG equilibrium if and only if it is
a global minimizer of the MFG potential `μ ↦ E μ + ∫ c₀ dμ` over `𝒞`.
This differs from `[lasry2007]` by working on arbitrary measurable spaces `(X, ℱ)` via
mixture convexity (`mixture_convex_iff_lasry_lions_monotone`). -/
@[main_result, cite lasry2007 "Section 2.4 (Variational characterization of monotone MFGs)"
  (relation := adapted)]
theorem measure_mfg_equilibrium_iff_potential_minimizer
    {c₀ : X → ℝ} {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    {𝒞 : Set (ProbabilityMeasure X)}
    (h𝒞 : IsMixtureConvex 𝒞) (hE : HasMixtureDerivative E F 𝒞)
    (hmono : IsLasryLionsMonotone F 𝒞)
    (hc₀ : ∀ μ ∈ 𝒞, Integrable c₀ (μ : Measure X))
    {m : ProbabilityMeasure X} (hm : m ∈ 𝒞) :
    IsMeasureMFGEquilibrium c₀ F 𝒞 m ↔
      IsMinOn (fun μ ↦ E μ + ∫ x, c₀ x ∂(μ : Measure X)) 𝒞 m := by
  constructor
  · intro heq μ hμ
    have hE_conv : IsMixtureConvexFunctional E 𝒞 :=
      (mixture_convex_iff_lasry_lions_monotone h𝒞 hE).mpr hmono
    let φ (t : ℝ) : ℝ := E (probMix m μ t) + ∫ x, c₀ x ∂(probMix m μ t : Measure X)
    let d0 : ℝ := ∫ x, (c₀ x + F m x) ∂(μ : Measure X) - ∫ x, (c₀ x + F m x) ∂(m : Measure X)
    have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
      refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv ↦ ?_⟩
      have hEc := (hE_conv hm hμ).2 ha hb hu hv huv
      have h1a := integral_probMix ha (hc₀ m hm) (hc₀ μ hμ)
      have h1b := integral_probMix hb (hc₀ m hm) (hc₀ μ hμ)
      have hcIcc : u • a + v • b ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) ha hb hu hv huv
      have h1c := integral_probMix hcIcc (hc₀ m hm) (hc₀ μ hμ)
      have hlin_comb : ∫ x, c₀ x ∂(probMix m μ (u • a + v • b) : Measure X) =
          u • ∫ x, c₀ x ∂(probMix m μ a : Measure X) +
            v • ∫ x, c₀ x ∂(probMix m μ b : Measure X) := by
        rw [h1c, h1a, h1b]
        simp only [smul_eq_mul]
        calc (1 - (u * a + v * b)) * ∫ x, c₀ x ∂(m : Measure X) +
              (u * a + v * b) * ∫ x, c₀ x ∂(μ : Measure X)
            = ((u + v) - (u * a + v * b)) * ∫ x, c₀ x ∂(m : Measure X) +
                (u * a + v * b) * ∫ x, c₀ x ∂(μ : Measure X) := by rw [huv]
          _ = u * ((1 - a) * ∫ x, c₀ x ∂(m : Measure X) + a * ∫ x, c₀ x ∂(μ : Measure X)) +
                v * ((1 - b) * ∫ x, c₀ x ∂(m : Measure X) + b * ∫ x, c₀ x ∂(μ : Measure X)) := by
              ring
      have hEc' : E (probMix m μ (u • a + v • b)) ≤
          u • E (probMix m μ a) + v • E (probMix m μ b) := hEc
      dsimp only [φ]
      rw [hlin_comb]
      simp only [smul_eq_mul] at hEc' ⊢
      linarith
    have hd_φ : HasDerivWithinAt φ d0 (Icc (0 : ℝ) 1) 0 :=
      hasDerivWithinAt_potential_mix hE hc₀ hm hμ
    have hslope : Tendsto (slope φ 0) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 d0) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd_φ).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩))
    have hle_chord : ∀ t ∈ Ioo (0 : ℝ) 1, slope φ 0 t ≤ φ 1 - φ 0 := by
      intro t ht
      have hc := hφ_conv.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
        (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
      rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
      linarith
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm]
      exact closure_Ioo (by norm_num : (0 : ℝ) ≠ 1) ▸ (by simp : (0 : ℝ) ∈ Icc 0 1)
    have hd_le : d0 ≤ φ 1 - φ 0 := le_of_tendsto hslope (eventually_nhdsWithin_of_forall hle_chord)
    have hd0_nn : 0 ≤ d0 := sub_nonneg.mpr (heq.2 μ hμ)
    have hφ01 : φ 0 ≤ φ 1 := by linarith
    dsimp only [φ] at hφ01
    rwa [probMix_zero, probMix_one] at hφ01
  · exact fun hmin ↦ measure_mfg_equilibrium_of_isMinOn_potential h𝒞 hE hc₀ hm hmin

end MeasureVariationalMFG

section WeakCompactExistence

private lemma continuous_integral_of_bounded_continuous {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {c₀ : X → ℝ} (hc₀_cont : Continuous c₀) {C : ℝ} (hc₀_bdd : ∀ x, |c₀ x| ≤ C) :
    Continuous (fun μ : ProbabilityMeasure X ↦ ∫ x, c₀ x ∂(μ : Measure X)) := by
  let f : X →ᵇ ℝ := ⟨⟨c₀, hc₀_cont⟩, 2 * C, fun x y ↦ by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hc₀_bdd x, hc₀_bdd y])⟩
  simpa [f] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma integrable_of_bounded_continuous {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {c₀ : X → ℝ} (hc₀_cont : Continuous c₀) {C : ℝ} (hc₀_bdd : ∀ x, |c₀ x| ≤ C)
    (μ : ProbabilityMeasure X) : Integrable c₀ (μ : Measure X) :=
  (integrable_const C).mono' hc₀_cont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hc₀_bdd x)

/-- **Weak-compact existence for variational measure MFGs (`20.12`, `[lasry2007]`).**
On any topological space `X` with `[OpensMeasurableSpace X]`, any nonempty mixture-convex
weakly compact set `𝒞 ⊆ ProbabilityMeasure X` admits a measure-MFG equilibrium whenever `E`
is weakly continuous on `𝒞` with mixture derivative `F` and `c₀` is bounded continuous
(no monotonicity or convexity required).
This differs from `[lasry2007]` by extracting the minimizer abstractly via weak compactness
of `ProbabilityMeasure X` rather than Sobolev-space PDE compactness. -/
@[main_result, cite lasry2007 "Theorem 2.5 (Variational MFG existence)"
  (relation := adapted)]
theorem exists_measure_mfg_equilibrium_of_compact {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {c₀ : X → ℝ} (hc₀_cont : Continuous c₀) {C : ℝ} (hc₀_bdd : ∀ x, |c₀ x| ≤ C)
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    {𝒞 : Set (ProbabilityMeasure X)}
    (h𝒞_ne : 𝒞.Nonempty) (h𝒞_comp : IsCompact 𝒞) (h𝒞_conv : IsMixtureConvex 𝒞)
    (hE_cont : ContinuousOn E 𝒞) (hE_deriv : HasMixtureDerivative E F 𝒞) :
    ∃ m ∈ 𝒞, IsMeasureMFGEquilibrium c₀ F 𝒞 m := by
  have hcont_pot : ContinuousOn (fun μ : ProbabilityMeasure X ↦
      E μ + ∫ x, c₀ x ∂(μ : Measure X)) 𝒞 :=
    hE_cont.add (continuous_integral_of_bounded_continuous hc₀_cont hc₀_bdd).continuousOn
  obtain ⟨m, hm, hmin⟩ := h𝒞_comp.exists_isMinOn h𝒞_ne hcont_pot
  refine ⟨m, hm, measure_mfg_equilibrium_of_isMinOn_potential h𝒞_conv hE_deriv
    (fun μ _ ↦ integrable_of_bounded_continuous hc₀_cont hc₀_bdd μ) hm hmin⟩

/-- Prokhorov compact-space corollary (`20.12`): on any nonempty compact Hausdorff Borel space
`X`, every continuous differentiable potential `E` + continuous `c₀` admits a global MFG
equilibrium over all probability measures on `X`. -/
theorem exists_measure_mfg_equilibrium_compact_space {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {c₀ : X → ℝ} (hc₀_cont : Continuous c₀)
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    (hE_cont : Continuous E) (hE_deriv : HasMixtureDerivative E F Set.univ) :
    ∃ m : ProbabilityMeasure X, IsMeasureMFGEquilibrium c₀ F Set.univ m := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hc₀_cont.continuousOn
  have hc₀_bdd : ∀ x : X, |c₀ x| ≤ C := fun x ↦ by
    simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x)
  have hconv : IsMixtureConvex (Set.univ : Set (ProbabilityMeasure X)) :=
    fun _ _ _ _ _ _ ↦ Set.mem_univ _
  have hne : (Set.univ : Set (ProbabilityMeasure X)).Nonempty :=
    ⟨(Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure, Set.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := exists_measure_mfg_equilibrium_of_compact hc₀_cont hc₀_bdd
    hne isCompact_univ hconv hE_cont.continuousOn hE_deriv
  exact ⟨m, hm⟩

end WeakCompactExistence

section EquilibriumUniqueness

variable {X : Type*} [MeasurableSpace X]

/-- **Uniqueness of strictly Lasry-Lions monotone measure MFGs (`20.10`, `[lasry2007]`).**
On any measurable space `X` and feasible set `𝒞 ⊆ ProbabilityMeasure X`, if `F` is strictly
Lasry-Lions monotone on `𝒞`, then a measure-MFG equilibrium is unique.
This differs from `[lasry2007]` by stating the duality cancellation abstractly for
`IsMeasureMFGEquilibrium` over any measurable space `X`. -/
@[main_result, cite lasry2007 "Theorem 2.4 (Lasry-Lions uniqueness for measure MFGs)"
  (relation := adapted)]
theorem measure_mfg_unique_of_strict_lasry_lions_monotone
    {c₀ : X → ℝ} {F : ProbabilityMeasure X → X → ℝ} {𝒞 : Set (ProbabilityMeasure X)}
    (hstrict : IsStrictLasryLionsMonotone F 𝒞)
    (hi : ∀ μ ∈ 𝒞, ∀ ν ∈ 𝒞, Integrable c₀ (ν : Measure X) ∧ Integrable (F μ) (ν : Measure X))
    {m₁ m₂ : ProbabilityMeasure X}
    (hm₁ : IsMeasureMFGEquilibrium c₀ F 𝒞 m₁)
    (hm₂ : IsMeasureMFGEquilibrium c₀ F 𝒞 m₂) : m₁ = m₂ := by
  by_contra hne
  have h1 := hm₁.2 m₂ hm₂.1
  have h2 := hm₂.2 m₁ hm₁.1
  have hadd1 : ∫ x, (c₀ x + F m₁ x) ∂(m₁ : Measure X) =
      ∫ x, c₀ x ∂(m₁ : Measure X) + ∫ x, F m₁ x ∂(m₁ : Measure X) :=
    integral_add (hi m₁ hm₁.1 m₁ hm₁.1).1 (hi m₁ hm₁.1 m₁ hm₁.1).2
  have hadd2 : ∫ x, (c₀ x + F m₁ x) ∂(m₂ : Measure X) =
      ∫ x, c₀ x ∂(m₂ : Measure X) + ∫ x, F m₁ x ∂(m₂ : Measure X) :=
    integral_add (hi m₂ hm₂.1 m₂ hm₂.1).1 (hi m₁ hm₁.1 m₂ hm₂.1).2
  have hadd3 : ∫ x, (c₀ x + F m₂ x) ∂(m₂ : Measure X) =
      ∫ x, c₀ x ∂(m₂ : Measure X) + ∫ x, F m₂ x ∂(m₂ : Measure X) :=
    integral_add (hi m₂ hm₂.1 m₂ hm₂.1).1 (hi m₂ hm₂.1 m₂ hm₂.1).2
  have hadd4 : ∫ x, (c₀ x + F m₂ x) ∂(m₁ : Measure X) =
      ∫ x, c₀ x ∂(m₁ : Measure X) + ∫ x, F m₂ x ∂(m₁ : Measure X) :=
    integral_add (hi m₁ hm₁.1 m₁ hm₁.1).1 (hi m₂ hm₂.1 m₁ hm₁.1).2
  rw [hadd1, hadd2] at h1
  rw [hadd3, hadd4] at h2
  have hll_le : llPairing F m₁ m₂ ≤ 0 := by
    unfold llPairing; linarith
  have hll_pos : 0 < llPairing F m₁ m₂ := hstrict hm₁.1 hm₂.1 hne
  linarith

end EquilibriumUniqueness

section HJBFokkerPlanckUniqueness

/-- Hamiltonian Bregman divergence `H(t, x, q) - H(t, x, p) - ⟨∇_p H(t, x, p), q - p⟩`. -/
def bregmanHam {X P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (Ham : ℝ → X → P → ℝ) (gradHam : ℝ → X → P → P) (t : ℝ) (x : X) (p q : P) : ℝ :=
  Ham t x q - Ham t x p - inner ℝ (gradHam t x p) (q - p)

theorem bregmanHam_quadratic {X P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (t : ℝ) (x : X) (p q : P) :
    bregmanHam (fun (_ : ℝ) (_ : X) (v : P) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
      (fun (_ : ℝ) (_ : X) v ↦ v) t x p q =
      (1 / 2 : ℝ) * ‖p - q‖ ^ 2 := by
  unfold bregmanHam
  dsimp only
  have h1 : ‖q‖ ^ 2 = inner ℝ q q := (real_inner_self_eq_norm_sq q).symm
  have h2 : ‖p‖ ^ 2 = inner ℝ p p := (real_inner_self_eq_norm_sq p).symm
  have h3 : ‖p - q‖ ^ 2 = inner ℝ (p - q) (p - q) := (real_inner_self_eq_norm_sq (p - q)).symm
  rw [h1, h2, h3, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
    real_inner_comm q p]
  ring

/-- **Continuous-time HJB-Fokker-Planck MFG uniqueness identity (`20.10`, `[lasry2007]`).**
Given two weak solutions `(u₁, p₁, m₁)` and `(u₂, p₂, m₂)` on `[0, T]` solving the weak
HJB-Fokker-Planck integration-by-parts duality identity with shared initial distribution
`m₁ 0 = m₂ 0`, terminal condition `uᵢ T = G (mᵢ T)`, Lasry-Lions monotone couplings `G, F t`,
and convex Hamiltonian `Ham`, every nonnegative term in the Lasry-Lions duality sum collapses
to zero: `llPairing G (m₁ T) (m₂ T) = 0`, `llPairing (F t) (m₁ t) (m₂ t) = 0` for a.e. `t ∈ (0, T]`,
and the Hamiltonian Bregman divergences `∫ bregmanHam(p₁, p₂) dm₁` and
`∫ bregmanHam(p₂, p₁) dm₂` vanish for a.e. `t ∈ (0, T]`.
This differs from `[lasry2007]` by stating the weak PDE duality pairing on an arbitrary
measurable state space `X` and inner-product momentum space `P`. -/
@[main_result, cite lasry2007 "Theorem 2.4 (HJB-Fokker-Planck MFG uniqueness)"
  (relation := adapted)]
theorem hjb_fokker_planck_mfg_unique {X P : Type*} [MeasurableSpace X]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    {T : ℝ} {𝒟 : Set (ProbabilityMeasure X)}
    {G : ProbabilityMeasure X → X → ℝ} {F : ℝ → ProbabilityMeasure X → X → ℝ}
    {Ham : ℝ → X → P → ℝ} {gradHam : ℝ → X → P → P}
    {u₁ u₂ : ℝ → X → ℝ} {p₁ p₂ : ℝ → X → P} {m₁ m₂ : ℝ → ProbabilityMeasure X}
    (hm₁_mem : ∀ t ∈ Icc (0 : ℝ) T, m₁ t ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc (0 : ℝ) T, m₂ t ∈ 𝒟)
    (hinit : m₁ 0 = m₂ 0)
    (hterm₁ : ∀ x, u₁ T x = G (m₁ T) x)
    (hterm₂ : ∀ x, u₂ T x = G (m₂ T) x)
    (hT_nn : 0 ≤ T)
    (hG_mono : IsLasryLionsMonotone G 𝒟)
    (hF_mono : ∀ t ∈ Ioc (0 : ℝ) T, IsLasryLionsMonotone (F t) 𝒟)
    (hHam_conv : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x p q, 0 ≤ bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G (m₁ T)) (m₁ T : Measure X) ∧
      Integrable (G (m₁ T)) (m₂ T : Measure X))
    (hi_G2 : Integrable (G (m₂ T)) (m₁ T : Measure X) ∧
      Integrable (G (m₂ T)) (m₂ T : Measure X))
    (hi_H1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (fun x ↦ Ham t x (p₁ t x)) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ Ham t x (p₁ t x)) (m₂ t : Measure X))
    (hi_H2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (fun x ↦ Ham t x (p₂ t x)) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ Ham t x (p₂ t x)) (m₂ t : Measure X))
    (hi_F1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₁ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₁ t)) (m₂ t : Measure X))
    (hi_F2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₂ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₂ t)) (m₂ t : Measure X))
    (hi_g1 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x))
        (m₁ t : Measure X))
    (hi_g2 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x))
        (m₂ t : Measure X))
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F t) (m₁ t) (m₂ t) +
        (∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X)) +
        (∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X))) (Ioc 0 T))
    (hduality :
      (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure X) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure X)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure X) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure X)) =
      ∫ t in Ioc (0 : ℝ) T,
        (∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure X) -
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure X) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) +
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X))) :
    llPairing G (m₁ T) (m₂ T) = 0 ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), llPairing (F t) (m₁ t) (m₂ t) = 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
        (∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X)) = 0 ∧
        (∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X)) = 0) := by
  have hLHS :
      (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure X) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure X)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure X) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure X)) =
      llPairing G (m₁ T) (m₂ T) := by
    rw [hinit, sub_self, sub_zero]
    simp_rw [hterm₁, hterm₂]
    exact (llPairing_eq_integral_sub hi_G1.1 hi_G2.1 hi_G1.2 hi_G2.2).symm
  let Φ (t : ℝ) : ℝ :=
    llPairing (F t) (m₁ t) (m₂ t) +
      (∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X)) +
      (∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X))
  have hRHS_eq : ∀ t ∈ Ioc (0 : ℝ) T,
      (∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
          ∂(m₁ t : Measure X) -
        ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
          ∂(m₂ t : Measure X) -
        ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) +
        ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X)) = -Φ t := by
    intro t ht
    have hH1 := hi_H1 t ht
    have hH2 := hi_H2 t ht
    have hF1 := hi_F1 t ht
    have hF2 := hi_F2 t ht
    have hg1 := hi_g1 t ht
    have hg2 := hi_g2 t ht
    have hm1_split :
        ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure X) =
          (∫ x, Ham t x (p₁ t x) ∂(m₁ t : Measure X) -
            ∫ x, Ham t x (p₂ t x) ∂(m₁ t : Measure X)) -
          (∫ x, F t (m₁ t) x ∂(m₁ t : Measure X) -
            ∫ x, F t (m₂ t) x ∂(m₁ t : Measure X)) := by
      have hs1 : ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x)) ∂(m₁ t : Measure X) =
          ∫ x, Ham t x (p₁ t x) ∂(m₁ t : Measure X) -
            ∫ x, Ham t x (p₂ t x) ∂(m₁ t : Measure X) := integral_sub hH1.1 hH2.1
      have hs2 : ∫ x, (F t (m₁ t) x - F t (m₂ t) x) ∂(m₁ t : Measure X) =
          ∫ x, F t (m₁ t) x ∂(m₁ t : Measure X) -
            ∫ x, F t (m₂ t) x ∂(m₁ t : Measure X) := integral_sub hF1.1 hF2.1
      have hs3 :
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
              ∂(m₁ t : Measure X) =
            ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x)) ∂(m₁ t : Measure X) -
              ∫ x, (F t (m₁ t) x - F t (m₂ t) x) ∂(m₁ t : Measure X) :=
        integral_sub (hH1.1.sub hH2.1) (hF1.1.sub hF2.1)
      rw [hs3, hs1, hs2]
    have hm2_split :
        ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure X) =
          (∫ x, Ham t x (p₁ t x) ∂(m₂ t : Measure X) -
            ∫ x, Ham t x (p₂ t x) ∂(m₂ t : Measure X)) -
          (∫ x, F t (m₁ t) x ∂(m₂ t : Measure X) -
            ∫ x, F t (m₂ t) x ∂(m₂ t : Measure X)) := by
      have hs1 : ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x)) ∂(m₂ t : Measure X) =
          ∫ x, Ham t x (p₁ t x) ∂(m₂ t : Measure X) -
            ∫ x, Ham t x (p₂ t x) ∂(m₂ t : Measure X) := integral_sub hH1.2 hH2.2
      have hs2 : ∫ x, (F t (m₁ t) x - F t (m₂ t) x) ∂(m₂ t : Measure X) =
          ∫ x, F t (m₁ t) x ∂(m₂ t : Measure X) -
            ∫ x, F t (m₂ t) x ∂(m₂ t : Measure X) := integral_sub hF1.2 hF2.2
      have hs3 :
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
              ∂(m₂ t : Measure X) =
            ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x)) ∂(m₂ t : Measure X) -
              ∫ x, (F t (m₁ t) x - F t (m₂ t) x) ∂(m₂ t : Measure X) :=
        integral_sub (hH1.2.sub hH2.2) (hF1.2.sub hF2.2)
      rw [hs3, hs1, hs2]
    have hb1_split :
        ∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X) =
          (∫ x, Ham t x (p₂ t x) ∂(m₁ t : Measure X) -
            ∫ x, Ham t x (p₁ t x) ∂(m₁ t : Measure X)) +
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) := by
      have heq : (fun x ↦ bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x)) =
          fun x ↦ (Ham t x (p₂ t x) - Ham t x (p₁ t x)) +
            inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) := by
        ext x; unfold bregmanHam
        rw [← neg_sub (p₁ t x) (p₂ t x), inner_neg_right]
        ring
      have hs1 : ∫ x, (Ham t x (p₂ t x) - Ham t x (p₁ t x)) ∂(m₁ t : Measure X) =
          ∫ x, Ham t x (p₂ t x) ∂(m₁ t : Measure X) -
            ∫ x, Ham t x (p₁ t x) ∂(m₁ t : Measure X) := integral_sub hH2.1 hH1.1
      have hs2 :
          ∫ x, ((Ham t x (p₂ t x) - Ham t x (p₁ t x)) +
              inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x)) ∂(m₁ t : Measure X) =
            ∫ x, (Ham t x (p₂ t x) - Ham t x (p₁ t x)) ∂(m₁ t : Measure X) +
              ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) :=
        integral_add (hH2.1.sub hH1.1) hg1
      rw [heq, hs2, hs1]
    have hb2_split :
        ∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X) =
          (∫ x, Ham t x (p₁ t x) ∂(m₂ t : Measure X) -
            ∫ x, Ham t x (p₂ t x) ∂(m₂ t : Measure X)) -
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X) := by
      unfold bregmanHam
      have hs1 : ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x)) ∂(m₂ t : Measure X) =
          ∫ x, Ham t x (p₁ t x) ∂(m₂ t : Measure X) -
            ∫ x, Ham t x (p₂ t x) ∂(m₂ t : Measure X) := integral_sub hH1.2 hH2.2
      have hs2 :
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) -
              inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x)) ∂(m₂ t : Measure X) =
            ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x)) ∂(m₂ t : Measure X) -
              ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X) :=
        integral_sub (hH1.2.sub hH2.2) hg2
      rw [hs2, hs1]
    dsimp only [Φ]
    unfold llPairing
    rw [hm1_split, hm2_split, hb1_split, hb2_split]
    ring
  have hint_eq :
      (∫ t in Ioc (0 : ℝ) T,
        (∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure X) -
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure X) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) +
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X))) =
      -(∫ t in Ioc (0 : ℝ) T, Φ t) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hRHS_eq t ht
  rw [hLHS, hint_eq] at hduality
  have hsum_zero : llPairing G (m₁ T) (m₂ T) + ∫ t in Ioc (0 : ℝ) T, Φ t = 0 := by linarith
  have hG_nn : 0 ≤ llPairing G (m₁ T) (m₂ T) :=
    hG_mono (hm₁_mem T ⟨hT_nn, le_rfl⟩) (hm₂_mem T ⟨hT_nn, le_rfl⟩)
  have hF_nn : ∀ t ∈ Ioc (0 : ℝ) T, 0 ≤ llPairing (F t) (m₁ t) (m₂ t) := fun t ht ↦
    hF_mono t ht (hm₁_mem t ⟨ht.1.le, ht.2⟩) (hm₂_mem t ⟨ht.1.le, ht.2⟩)
  have hb1_nn : ∀ t ∈ Ioc (0 : ℝ) T,
      0 ≤ ∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X) :=
    fun t ht ↦ integral_nonneg fun x ↦ hHam_conv t ht x (p₁ t x) (p₂ t x)
  have hb2_nn : ∀ t ∈ Ioc (0 : ℝ) T,
      0 ≤ ∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X) :=
    fun t ht ↦ integral_nonneg fun x ↦ hHam_conv t ht x (p₂ t x) (p₁ t x)
  have hΦ_nn : ∀ t ∈ Ioc (0 : ℝ) T, 0 ≤ Φ t := fun t ht ↦
    add_nonneg (add_nonneg (hF_nn t ht) (hb1_nn t ht)) (hb2_nn t ht)
  have hint_nn : 0 ≤ ∫ t in Ioc (0 : ℝ) T, Φ t :=
    setIntegral_nonneg measurableSet_Ioc hΦ_nn
  have hG_zero : llPairing G (m₁ T) (m₂ T) = 0 := by linarith
  have hint_zero : ∫ t in Ioc (0 : ℝ) T, Φ t = 0 := by linarith
  have hΦ_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), Φ t = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc hΦ_nn) hi_breg_t).mp hint_zero
  have hmem_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), t ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  refine ⟨hG_zero, ?_, ?_⟩
  · filter_upwards [hΦ_ae, hmem_ae] with t hΦ0 ht
    have h1 := hF_nn t ht
    have h2 := hb1_nn t ht
    have h3 := hb2_nn t ht
    dsimp only [Φ] at hΦ0
    linarith
  · filter_upwards [hΦ_ae, hmem_ae] with t hΦ0 ht
    have h1 := hF_nn t ht
    have h2 := hb1_nn t ht
    have h3 := hb2_nn t ht
    dsimp only [Φ] at hΦ0
    exact ⟨by linarith, by linarith⟩

/-- Continuous-time HJB-Fokker-Planck density uniqueness (`20.10`): if `G` and `F t` are
strictly Lasry-Lions monotone and the distribution curves `m₁, m₂` are continuous on `[0, T]`
for `T > 0`, then `m₁ t = m₂ t` for every `t ∈ [0, T]`. -/
theorem hjb_fokker_planck_mfg_unique_measures {X P : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [T2Space (ProbabilityMeasure X)]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    {T : ℝ} (hT_pos : 0 < T) {𝒟 : Set (ProbabilityMeasure X)}
    {G : ProbabilityMeasure X → X → ℝ} {F : ℝ → ProbabilityMeasure X → X → ℝ}
    {Ham : ℝ → X → P → ℝ} {gradHam : ℝ → X → P → P}
    {u₁ u₂ : ℝ → X → ℝ} {p₁ p₂ : ℝ → X → P} {m₁ m₂ : ℝ → ProbabilityMeasure X}
    (hm₁_mem : ∀ t ∈ Icc (0 : ℝ) T, m₁ t ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc (0 : ℝ) T, m₂ t ∈ 𝒟)
    (hm₁_cont : ContinuousOn m₁ (Icc (0 : ℝ) T))
    (hm₂_cont : ContinuousOn m₂ (Icc (0 : ℝ) T))
    (hinit : m₁ 0 = m₂ 0)
    (hterm₁ : ∀ x, u₁ T x = G (m₁ T) x)
    (hterm₂ : ∀ x, u₂ T x = G (m₂ T) x)
    (hG_strict : IsStrictLasryLionsMonotone G 𝒟)
    (hF_strict : ∀ t ∈ Ioc (0 : ℝ) T, IsStrictLasryLionsMonotone (F t) 𝒟)
    (hHam_conv : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x p q, 0 ≤ bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G (m₁ T)) (m₁ T : Measure X) ∧
      Integrable (G (m₁ T)) (m₂ T : Measure X))
    (hi_G2 : Integrable (G (m₂ T)) (m₁ T : Measure X) ∧
      Integrable (G (m₂ T)) (m₂ T : Measure X))
    (hi_H1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (fun x ↦ Ham t x (p₁ t x)) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ Ham t x (p₁ t x)) (m₂ t : Measure X))
    (hi_H2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (fun x ↦ Ham t x (p₂ t x)) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ Ham t x (p₂ t x)) (m₂ t : Measure X))
    (hi_F1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₁ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₁ t)) (m₂ t : Measure X))
    (hi_F2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₂ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₂ t)) (m₂ t : Measure X))
    (hi_g1 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x))
        (m₁ t : Measure X))
    (hi_g2 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x))
        (m₂ t : Measure X))
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F t) (m₁ t) (m₂ t) +
        (∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X)) +
        (∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X))) (Ioc 0 T))
    (hduality :
      (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure X) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure X)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure X) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure X)) =
      ∫ t in Ioc (0 : ℝ) T,
        (∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure X) -
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure X) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) +
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X))) :
    ∀ t ∈ Icc (0 : ℝ) T, m₁ t = m₂ t := by
  have ⟨_, hF_ae, _⟩ := hjb_fokker_planck_mfg_unique hm₁_mem hm₂_mem hinit hterm₁ hterm₂ hT_pos.le
    hG_strict.isLasryLionsMonotone (fun t ht ↦ (hF_strict t ht).isLasryLionsMonotone)
    hHam_conv hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_breg_t hduality
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), m₁ t = m₂ t := by
    filter_upwards [hF_ae, ae_restrict_mem measurableSet_Ioc] with t hFt ht
    by_contra hne
    have hpos := hF_strict t ht (hm₁_mem t ⟨ht.1.le, ht.2⟩) (hm₂_mem t ⟨ht.1.le, ht.2⟩) hne
    linarith
  intro t₀ ht₀
  have hfreq : ∃ᶠ t in 𝓝[Ioc (0 : ℝ) T] t₀, m₁ t = m₂ t := by
    rw [Filter.Frequently]
    intro hev
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    let a : ℝ := max 0 (t₀ - r / 2)
    let b : ℝ := min T (t₀ + r / 2)
    have hab : a < b := by
      dsimp only [a, b]
      have h1 : 0 < T := hT_pos
      have h2 : 0 < t₀ + r / 2 := by linarith [ht₀.1]
      have h3 : t₀ - r / 2 < T := by linarith [ht₀.2]
      have h4 : t₀ - r / 2 < t₀ + r / 2 := by linarith
      exact max_lt (lt_min h1 h2) (lt_min h3 h4)
    have hsub : Ioo a b ⊆ Metric.ball t₀ r ∩ Ioc (0 : ℝ) T := by
      intro s hs
      refine ⟨?_, ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
        (hs.2.trans_le (min_le_left _ _)).le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hlo : t₀ - r / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
      have hhi : s < t₀ + r / 2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      constructor <;> linarith
    have hnull : (volume.restrict (Ioc (0 : ℝ) T)) (Ioo a b) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hsub_null : Ioo a b ∩ Ioc (0 : ℝ) T ⊆ {t | ¬(t ∈ Ioc (0 : ℝ) T → m₁ t = m₂ t)} :=
        fun t ht hmem ↦ hr (hsub ht.1).1 ht.2 (hmem ht.2)
      exact measure_mono_null hsub_null
        (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp hae_eq))
    have hpos_vol : 0 < (volume.restrict (Ioc (0 : ℝ) T)) (Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (fun s hs ↦ (hsub hs).2), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact absurd hnull hpos_vol.ne'
  have hm1_t : Tendsto m₁ (𝓝[Ioc (0 : ℝ) T] t₀) (𝓝 (m₁ t₀)) :=
    (hm₁_cont t₀ ht₀).mono_left (nhdsWithin_mono t₀ Ioc_subset_Icc_self)
  have hm2_t : Tendsto m₂ (𝓝[Ioc (0 : ℝ) T] t₀) (𝓝 (m₂ t₀)) :=
    (hm₂_cont t₀ ht₀).mono_left (nhdsWithin_mono t₀ Ioc_subset_Icc_self)
  exact tendsto_nhds_unique_of_frequently_eq hm1_t hm2_t hfreq

/-- Continuous-time HJB-Fokker-Planck optimal-control / gradient collapse (`20.10`): if `Ham`
is strictly convex in `p`, then any two solutions satisfying the weak duality identity must
have identical control fields `p₁ t x = p₂ t x` a.e. under `m₁ t` and `m₂ t` for a.e.
`t ∈ (0, T]`. -/
theorem hjb_fokker_planck_mfg_unique_gradients {X P : Type*} [MeasurableSpace X]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    {T : ℝ} {𝒟 : Set (ProbabilityMeasure X)}
    {G : ProbabilityMeasure X → X → ℝ} {F : ℝ → ProbabilityMeasure X → X → ℝ}
    {Ham : ℝ → X → P → ℝ} {gradHam : ℝ → X → P → P}
    {u₁ u₂ : ℝ → X → ℝ} {p₁ p₂ : ℝ → X → P} {m₁ m₂ : ℝ → ProbabilityMeasure X}
    (hm₁_mem : ∀ t ∈ Icc (0 : ℝ) T, m₁ t ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc (0 : ℝ) T, m₂ t ∈ 𝒟)
    (hinit : m₁ 0 = m₂ 0)
    (hterm₁ : ∀ x, u₁ T x = G (m₁ T) x)
    (hterm₂ : ∀ x, u₂ T x = G (m₂ T) x)
    (hT_nn : 0 ≤ T)
    (hG_mono : IsLasryLionsMonotone G 𝒟)
    (hF_mono : ∀ t ∈ Ioc (0 : ℝ) T, IsLasryLionsMonotone (F t) 𝒟)
    (hHam_strict : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x p q, p ≠ q → 0 < bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G (m₁ T)) (m₁ T : Measure X) ∧
      Integrable (G (m₁ T)) (m₂ T : Measure X))
    (hi_G2 : Integrable (G (m₂ T)) (m₁ T : Measure X) ∧
      Integrable (G (m₂ T)) (m₂ T : Measure X))
    (hi_H1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (fun x ↦ Ham t x (p₁ t x)) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ Ham t x (p₁ t x)) (m₂ t : Measure X))
    (hi_H2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (fun x ↦ Ham t x (p₂ t x)) (m₁ t : Measure X) ∧
      Integrable (fun x ↦ Ham t x (p₂ t x)) (m₂ t : Measure X))
    (hi_F1 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₁ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₁ t)) (m₂ t : Measure X))
    (hi_F2 : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (F t (m₂ t)) (m₁ t : Measure X) ∧
      Integrable (F t (m₂ t)) (m₂ t : Measure X))
    (hi_g1 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x))
        (m₁ t : Measure X))
    (hi_g2 : ∀ t ∈ Ioc (0 : ℝ) T,
      Integrable (fun x ↦ inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x))
        (m₂ t : Measure X))
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F t) (m₁ t) (m₂ t) +
        (∫ x, bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) ∂(m₁ t : Measure X)) +
        (∫ x, bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) ∂(m₂ t : Measure X))) (Ioc 0 T))
    (hduality :
      (∫ x, (u₁ T x - u₂ T x) ∂(m₁ T : Measure X) -
          ∫ x, (u₁ T x - u₂ T x) ∂(m₂ T : Measure X)) -
        (∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₁ 0 : Measure X) -
          ∫ x, (u₁ 0 x - u₂ 0 x) ∂(m₂ 0 : Measure X)) =
      ∫ t in Ioc (0 : ℝ) T,
        (∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₁ t : Measure X) -
          ∫ x, (Ham t x (p₁ t x) - Ham t x (p₂ t x) - (F t (m₁ t) x - F t (m₂ t) x))
            ∂(m₂ t : Measure X) -
          ∫ x, inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) ∂(m₁ t : Measure X) +
          ∫ x, inner ℝ (gradHam t x (p₂ t x)) (p₁ t x - p₂ t x) ∂(m₂ t : Measure X))) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      (∀ᵐ x ∂(m₁ t : Measure X), p₁ t x = p₂ t x) ∧
      (∀ᵐ x ∂(m₂ t : Measure X), p₁ t x = p₂ t x) := by
  have hHam_conv : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x p q, 0 ≤ bregmanHam Ham gradHam t x p q := by
    intro t ht x p q
    by_cases heq : p = q
    · subst heq; simp [bregmanHam]
    · exact (hHam_strict t ht x p q heq).le
  have ⟨_, _, hb_ae⟩ := hjb_fokker_planck_mfg_unique hm₁_mem hm₂_mem hinit hterm₁ hterm₂ hT_nn
    hG_mono hF_mono hHam_conv hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_breg_t hduality
  filter_upwards [hb_ae, ae_restrict_mem measurableSet_Ioc] with t ⟨hb1, hb2⟩ ht
  have hint1 : Integrable (fun x ↦ bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x))
      (m₁ t : Measure X) := by
    have heq : (fun x ↦ bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x)) =
        fun x ↦ (Ham t x (p₂ t x) - Ham t x (p₁ t x)) +
          inner ℝ (gradHam t x (p₁ t x)) (p₁ t x - p₂ t x) := by
      ext x; unfold bregmanHam; rw [← neg_sub (p₁ t x) (p₂ t x), inner_neg_right]; ring
    rw [heq]
    exact ((hi_H2 t ht).1.sub (hi_H1 t ht).1).add (hi_g1 t ht)
  have hint2 : Integrable (fun x ↦ bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x))
      (m₂ t : Measure X) :=
    ((hi_H1 t ht).2.sub (hi_H2 t ht).2).sub (hi_g2 t ht)
  have hae1 : ∀ᵐ x ∂(m₁ t : Measure X),
      bregmanHam Ham gradHam t x (p₁ t x) (p₂ t x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ hHam_conv t ht x (p₁ t x) (p₂ t x)) hint1).mp hb1
  have hae2 : ∀ᵐ x ∂(m₂ t : Measure X),
      bregmanHam Ham gradHam t x (p₂ t x) (p₁ t x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ hHam_conv t ht x (p₂ t x) (p₁ t x)) hint2).mp hb2
  refine ⟨?_, ?_⟩
  · filter_upwards [hae1] with x hx
    by_contra hne
    linarith [hHam_strict t ht x (p₁ t x) (p₂ t x) hne]
  · filter_upwards [hae2] with x hx
    by_contra hne
    linarith [hHam_strict t ht x (p₂ t x) (p₁ t x) (Ne.symm hne)]

end HJBFokkerPlanckUniqueness

end OptimizationDynamics.VariationalMFG

