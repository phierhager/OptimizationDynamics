/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GeneralInvariant
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.GeneralIrreducibility

/-!
# General-state Poisson equations for Markov kernels

On an arbitrary measurable state space `(S, 𝒮)` — with no topology, Feller continuity,
compactness, or countably generated σ-algebra assumed — this module proves existence,
`V`-norm regularity (`|g x| ≤ C * (1 + V x)`), centering (`∫ g dπ = 0`), exact pointwise
solution (`g x - ∫ g d(K x) = f x - ∫ f dπ`), expected occupation-sum telescoping, and
uniqueness up to additive constants for the Poisson equation of unbounded `V`-bounded
observables `f : S → ℝ` satisfying `|f x| ≤ c * (1 + V x)`.

The proof uses the Hairer–Mattingly geometric contraction from
`OptimizationDynamics.Probability.GeneralInvariant` ([hairer2011], Theorem 1.3;
[meyntweedie2009], Theorem 17.4.2):

* **Aperiodic (one-step minorization)**: the centered Green series
  `generalPoissonBias K π f x = ∑' n, (∫ f d((K ^ n) x) - ∫ f dπ)` converges absolutely at
  every state with a `V`-weighted geometric bound, allowing interchange of `∫ d(K x)` and
  `∫ dπ` with the infinite sum by dominated convergence.
* **Doeblin corollary**: bounded measurable observables under uniform one-step minorization
  yield bounded unique centered Poisson solutions.
* **`m`-step (possibly periodic) minorization**: a finite orbit `∑ j ∈ range m, K^j g_m`
  of the powered-chain Green-series solution solves the original one-step Poisson equation
  without requiring summability of the original Green series.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

private lemma pow_succ_eq_comp (K : Kernel S S) (n : ℕ) : K ^ (n + 1) = (K ^ n) ∘ₖ K := by
  rw [pow_succ]; rfl

private lemma pow_succ_eq_comp' (K : Kernel S S) (n : ℕ) : K ^ (n + 1) = K ∘ₖ (K ^ n) := by
  rw [pow_succ']; rfl

/-- The centered Green series for a Markov kernel `K`, invariant measure `π`, and observable
`f : S → ℝ`. -/
noncomputable def generalPoissonBias (K : Kernel S S) (π : Measure S) (f : S → ℝ) (x : S) : ℝ :=
  ∑' n : ℕ, ((∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π)

/-- A measurable observable with `|f x| ≤ c * (1 + V x)` satisfies an explicit `(V, β)`
oscillation bound when rescaled. -/
theorem isHMTest_of_growth_bound {V : S → ℝ≥0} {β c : ℝ} (hβ : 0 < β) (_hc : 0 ≤ c)
    {f : S → ℝ} (_hfm : Measurable f) (hf : ∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) :
    ∀ x y : S, |f x - f y| ≤ (c * max 1 β⁻¹) * (2 + β * (V x : ℝ) + β * (V y : ℝ)) := by
  have h1 : ∀ z : S, |f z| ≤ (c * max 1 β⁻¹) * (1 + β * (V z : ℝ)) := fun z ↦ by
    have hm1 : 1 ≤ max 1 β⁻¹ := le_max_left _ _
    have hm2 : β⁻¹ ≤ max 1 β⁻¹ := le_max_right _ _
    have hV_le : (V z : ℝ) ≤ max 1 β⁻¹ * (β * (V z : ℝ)) := by
      calc (V z : ℝ) = β⁻¹ * (β * (V z : ℝ)) := by field_simp
        _ ≤ max 1 β⁻¹ * (β * (V z : ℝ)) :=
            mul_le_mul_of_nonneg_right hm2 (mul_nonneg hβ.le (V z).coe_nonneg)
    calc |f z| ≤ c * (1 + (V z : ℝ)) := hf z
      _ ≤ c * (max 1 β⁻¹ * 1 + max 1 β⁻¹ * (β * (V z : ℝ))) := by
          gcongr
          linarith
      _ = (c * max 1 β⁻¹) * (1 + β * (V z : ℝ)) := by ring
  intro x y
  calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ (c * max 1 β⁻¹) * (1 + β * (V x : ℝ)) + (c * max 1 β⁻¹) * (1 + β * (V y : ℝ)) :=
        add_le_add (h1 x) (h1 y)
    _ = (c * max 1 β⁻¹) * (2 + β * (V x : ℝ) + β * (V y : ℝ)) := by ring

/-- Pointwise geometric convergence of `(K ^ n) f` to `π(f)` for every `V`-bounded measurable
observable `f`. -/
theorem abs_pow_integral_sub_invariant_le [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα1 : α ≤ 1)
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (p : HMParams (γ : ℝ) (B : ℝ) (R : ℝ) (α : ℝ))
    {π : Measure S} [IsProbabilityMeasure π] (hπ_inv : K.Invariant π)
    (hπV : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0))
    {f : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hfm : Measurable f)
    (hf : ∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) (n : ℕ) (x : S) :
    |(∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π| ≤
      (c * max 1 p.β⁻¹) * p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))) := by
  let cf : ℝ := c * max 1 p.β⁻¹
  have hcf_nonneg : 0 ≤ cf := mul_nonneg hc (le_trans zero_le_one (le_max_left _ _))
  by_cases hcf0 : cf = 0
  · have hc0 : c = 0 := by
      have hmpos : 0 < max (1 : ℝ) p.β⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact (mul_eq_zero.mp hcf0).resolve_right hmpos.ne'
    have hf0 : f = 0 := funext fun z ↦
      abs_eq_zero.mp (le_antisymm (by simpa [hc0] using hf z) (abs_nonneg _))
    rw [hf0, hc0]; simp
  · have hcf_pos : 0 < cf := lt_of_le_of_ne hcf_nonneg (Ne.symm hcf0)
    have hosc := isHMTest_of_growth_bound p.β_pos hc hfm hf
    have htest : IsHMTest V p.β (fun z ↦ cf⁻¹ * f z) := by
      refine ⟨hfm.const_mul _, fun a b ↦ ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcf_pos)]
      calc cf⁻¹ * |f a - f b|
          ≤ cf⁻¹ * (cf * (2 + p.β * (V a : ℝ) + p.β * (V b : ℝ))) :=
            mul_le_mul_of_nonneg_left (hosc a b) (inv_nonneg.mpr hcf_pos.le)
        _ = 2 + p.β * (V a : ℝ) + p.β * (V b : ℝ) := by field_simp
    have hπV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂π ≠ ∞ := (hπV.trans_lt ENNReal.coe_lt_top).ne
    have hμV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ n) x ≠ ∞ :=
      ((lintegral_pow_drift_le_const hV hγ hD n x).trans_lt ENNReal.coe_lt_top).ne
    have hbd := abs_integral_sub_le_hairerMattinglyDist hV p.β_pos.le hμV_top hπV_top htest
    have h1 : (K ^ n) x = (K ^ n) ∘ₘ Measure.dirac x := by
      ext A hA
      rw [Measure.bind_apply hA (K ^ n).aemeasurable,
        lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
    have h2 : π = (K ^ n) ∘ₘ π := (hπ_inv.pow n).def.symm
    have hdirV : ∫⁻ y, (V y : ℝ≥0∞) ∂Measure.dirac x ≠ ∞ := by
      rw [lintegral_dirac' _ hV.coe_nnreal_ennreal]; exact ENNReal.coe_ne_top
    have hcontr : hairerMattinglyDist V p.β ((K ^ n) x) π ≤
        p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))) := by
      conv_lhs => rw [h1, h2]
      refine (hairerMattinglyDist_pow_le hV hD hα1 hminor p hdirV hπV_top n).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.r_nonneg n)
      have hmom := hairerMattinglyDist_le_moment hV p.β_pos.le hdirV hπV_top
      have hVπ_real : ∫ y, (V y : ℝ) ∂π ≤ ((B / (1 - γ) : ℝ≥0) : ℝ) := by
        rw [integral_coe_nnreal_eq_toReal hV]
        exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top hπV
      rw [integral_dirac' _ _ hV.coe_nnreal_real.stronglyMeasurable] at hmom
      nlinarith [hmom, hVπ_real, p.β_pos]
    simp only [integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcf_pos)] at hbd
    have hmul := mul_le_mul_of_nonneg_left (hbd.trans hcontr) hcf_pos.le
    calc |(∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π|
        = cf * (cf⁻¹ * |(∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π|) := by field_simp
      _ ≤ cf * (p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)))) := hmul
      _ = cf * p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))) := by ring

/-- Exact expected occupation-sum telescoping identity for any measurable `V`-bounded solution
of the general-state Poisson equation. -/
theorem general_poisson_expected_sum_identity
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {π : Measure S}
    {f g : S → ℝ} {cf cg : ℝ} (_hcf : 0 ≤ cf) (_hcg : 0 ≤ cg)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ x : S, |f x| ≤ cf * (1 + (V x : ℝ)))
    (hg : ∀ x : S, |g x| ≤ cg * (1 + (V x : ℝ)))
    (_hpi_f : Integrable f π)
    (heq : ∀ x : S, g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂π) (N : ℕ) (x : S) :
    (∑ n ∈ range N, ∫ y, f y ∂(K ^ n) x) - (N : ℝ) * ∫ y, f y ∂π =
      g x - ∫ y, g y ∂(K ^ N) x := by
  have hμV_top (n : ℕ) : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x ≠ ∞ :=
    ((lintegral_pow_drift_le_const hV hγ hD n x).trans_lt ENNReal.coe_lt_top).ne
  have hf_int (n : ℕ) : Integrable f ((K ^ n) x) :=
    integrable_of_bound_one_add_mul hV (β := 1) (C := cf) hfm
      (fun z ↦ by simpa using hf z) (hμV_top n)
  have hg_int (n : ℕ) : Integrable g ((K ^ n) x) :=
    integrable_of_bound_one_add_mul hV (β := 1) (C := cg) hgm
      (fun z ↦ by simpa using hg z) (hμV_top n)
  have hstep (n : ℕ) : (∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π =
      (∫ y, g y ∂(K ^ n) x) - (∫ y, g y ∂(K ^ (n + 1)) x) := by
    have hcomp_eq : (K ^ (n + 1)) x = (K ∘ₖ (K ^ n)) x := by rw [pow_succ_eq_comp']
    have hgn1 : Integrable g ((K ∘ₖ (K ^ n)) x) := by rw [← hcomp_eq]; exact hg_int (n + 1)
    have hcomp : ∫ y, g y ∂(K ^ (n + 1)) x = ∫ y, (∫ z, g z ∂K y) ∂(K ^ n) x := by
      rw [hcomp_eq]
      exact Kernel.integral_comp hgn1
    have hKg_int : Integrable (fun y ↦ ∫ z, g z ∂K y) ((K ^ n) x) := hgn1.integral_comp
    rw [hcomp, ← integral_sub (hg_int n) hKg_int]
    have hcongr : (fun y ↦ g y - ∫ z, g z ∂K y) = fun y ↦ f y - ∫ z, f z ∂π := funext heq
    rw [hcongr, integral_sub (hf_int n) (integrable_const _)]
    simp [integral_const]
  calc (∑ n ∈ range N, ∫ y, f y ∂(K ^ n) x) - (N : ℝ) * ∫ y, f y ∂π
      = ∑ n ∈ range N, ((∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π) := by
          rw [sum_sub_distrib]; simp
    _ = ∑ n ∈ range N, ((∫ y, g y ∂(K ^ n) x) - ∫ y, g y ∂(K ^ (n + 1)) x) :=
          sum_congr rfl fun n _ ↦ hstep n
    _ = g x - ∫ y, g y ∂(K ^ N) x := by
          have := sum_range_sub' (fun n ↦ ∫ y, g y ∂(K ^ n) x) N
          rw [pow_zero_apply, integral_dirac' _ _ hgm.stronglyMeasurable] at this
          exact this

/-- **General-state Foster–Lyapunov / Harris Poisson equation: existence, `V`-norm regularity,
centering, and uniqueness up to additive constants** ([meyntweedie2009], Theorem 17.4.2;
[hairer2011], Theorem 1.3).

On an arbitrary measurable space `(S, 𝒮)` with no topology or Feller assumption, given a
geometric drift `∫⁻ V d(K x) ≤ γ * V x + B` (`γ < 1`) and a minorization `α • ν ≤ K x` on
`{x | V x ≤ R}` with `2 * B < (1 - γ) * R`:
1. There exist a globally unique invariant probability `π` with `∫⁻ V dπ ≤ B / (1 - γ)` and a
   constant `C > 0` such that for **every** measurable `f : S → ℝ` with `|f x| ≤ c * (1 + V x)`
   (`c ≥ 0`):
   * `g := generalPoissonBias K π f` is measurable,
   * `|g x| ≤ C * c * (1 + V x)` for all `x : S` (`V`-norm regularity),
   * `∫ g dπ = 0` (centering),
   * `g x - ∫ g d(K x) = f x - ∫ f dπ` for every `x : S` (exact pointwise Poisson equation),
   * **Uniqueness up to additive constants**: any measurable `h : S → ℝ` with
     `∃ c', ∀ x, |h x| ≤ c' * (1 + V x)` solving `h x - ∫ h d(K x) = f x - ∫ f dπ` satisfies
     `∀ x, h x = g x + ∫ h dπ` (hence `h = g` whenever `∫ h dπ = 0`). -/
@[main_result, cite meyntweedie2009 "Theorem 17.4.2" (relation := generalizes)]
theorem exists_unique_poisson_of_drift_minorization [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (B : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f →
        (∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) →
        let g := generalPoissonBias K π f
        Measurable g ∧
        (∀ x : S, |g x| ≤ C * c * (1 + (V x : ℝ))) ∧
        (∫ x, g x ∂π = 0) ∧
        (∀ x : S, g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂π) ∧
        (∀ h : S → ℝ, Measurable h → (∃ c' : ℝ, 0 ≤ c' ∧ ∀ x : S, |h x| ≤ c' * (1 + (V x : ℝ))) →
          (∀ x : S, h x - ∫ y, h y ∂K x = f x - ∫ y, f y ∂π) →
          ∀ x : S, h x = g x + ∫ y, h y ∂π) := by
  obtain ⟨π, hprob, hinv, hπV, huniq, p, _⟩ :=
    exists_unique_invariant_of_drift_minorization K hV hγ hD hα0 hα1 hR hminor
  have : IsProbabilityMeasure π := hprob
  have hπV_top : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := (hπV.trans_lt ENNReal.coe_lt_top).ne
  let Kconst : ℝ := max 1 p.β⁻¹ * (2 + p.β * ((B / (1 - γ) : ℝ≥0) : ℝ) + p.β)
  let C : ℝ := Kconst / (1 - p.r)
  have hKconst_pos : 0 < Kconst := by
    have h1 : (0 : ℝ) < max 1 p.β⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : 0 < 2 + p.β * ((B / (1 - γ) : ℝ≥0) : ℝ) + p.β := by
      have := p.β_pos; positivity
    exact mul_pos h1 h2
  have hC_pos : 0 < C := div_pos hKconst_pos (sub_pos.mpr p.r_lt_one)
  refine ⟨π, hprob, hinv, hπV, huniq, C, hC_pos, fun f c hc hfm hf ↦ ?_⟩
  let g := generalPoissonBias K π f
  let a (n : ℕ) (x : S) : ℝ := (∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π
  let M (x : S) : ℝ := (c * max 1 p.β⁻¹) * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)))
  have hM_le (x : S) : M x ≤ Kconst * c * (1 + (V x : ℝ)) := by
    have h1 : 2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)) ≤
        (2 + p.β * ((B / (1 - γ) : ℝ≥0) : ℝ) + p.β) * (1 + (V x : ℝ)) := by
      have hβ := p.β_pos.le
      have hVx := (V x).coe_nonneg
      have hBnn : 0 ≤ ((B / (1 - γ) : ℝ≥0) : ℝ) := (B / (1 - γ)).coe_nonneg
      nlinarith [mul_nonneg hβ hVx, mul_nonneg hβ hBnn]
    have hcf : 0 ≤ c * max (1 : ℝ) p.β⁻¹ :=
      mul_nonneg hc (le_trans zero_le_one (le_max_left _ _))
    calc M x ≤ (c * max 1 p.β⁻¹) *
            ((2 + p.β * ((B / (1 - γ) : ℝ≥0) : ℝ) + p.β) * (1 + (V x : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hcf
      _ = Kconst * c * (1 + (V x : ℝ)) := by dsimp [Kconst]; ring
  have hM_nonneg (x : S) : 0 ≤ M x := by
    have := p.β_pos.le; have := (V x).coe_nonneg; have := (B / (1 - γ)).coe_nonneg
    have := le_trans zero_le_one (le_max_left (1 : ℝ) p.β⁻¹)
    positivity
  have ha_bd (n : ℕ) (x : S) : |a n x| ≤ M x * p.r ^ n := by
    have := abs_pow_integral_sub_invariant_le K hV hγ hD hα1 hminor p hinv hπV hc hfm hf n x
    simpa [a, M, mul_assoc, mul_left_comm, mul_comm] using this
  have ha_meas (n : ℕ) : Measurable (a n) :=
    (hfm.stronglyMeasurable.integral_kernel.measurable).sub measurable_const
  have hsum_geom (x : S) : HasSum (fun n : ℕ ↦ M x * p.r ^ n) (M x / (1 - p.r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one p.r_nonneg p.r_lt_one).mul_left (M x)
  have ha_summable (x : S) : Summable (fun n : ℕ ↦ a n x) :=
    (hsum_geom x).summable.of_norm_bounded fun n ↦ by simpa [Real.norm_eq_abs] using ha_bd n x
  have hpart_bd (N : ℕ) (x : S) : |∑ n ∈ range N, a n x| ≤ C * c * (1 + (V x : ℝ)) := by
    calc |∑ n ∈ range N, a n x|
        ≤ ∑ n ∈ range N, |a n x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range N, M x * p.r ^ n := sum_le_sum fun n _ ↦ ha_bd n x
      _ ≤ M x / (1 - p.r) :=
          (hsum_geom x).tsum_eq ▸ (hsum_geom x).summable.sum_le_tsum (range N) fun n _ ↦ by
            exact mul_nonneg (hM_nonneg x) (pow_nonneg p.r_nonneg n)
      _ ≤ (Kconst * c * (1 + (V x : ℝ))) / (1 - p.r) :=
          div_le_div_of_nonneg_right (hM_le x) (sub_pos.mpr p.r_lt_one).le
      _ = C * c * (1 + (V x : ℝ)) := by dsimp [C]; ring
  have hpart_tendsto (x : S) : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n x) atTop (𝓝 (g x)) :=
    (ha_summable x).hasSum.tendsto_sum_nat
  -- 1. Measurability of g.
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (range N) fun n _ ↦ ha_meas n)
      (tendsto_pi_nhds.mpr hpart_tendsto)
  -- 2. V-norm regularity bound.
  have hg_bd (x : S) : |g x| ≤ C * c * (1 + (V x : ℝ)) :=
    le_of_tendsto (hpart_tendsto x).abs (Eventually.of_forall fun N ↦ hpart_bd N x)
  have hf_int_π : Integrable f π :=
    integrable_of_bound_one_add_mul hV (β := 1) (C := c) hfm
      (fun z ↦ by simpa using hf z) hπV_top
  have hdom_int (μ : Measure S) [IsFiniteMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
      Integrable (fun x : S ↦ C * c * (1 + (V x : ℝ))) μ :=
    integrable_of_bound_one_add_mul hV (β := 1) (C := C * c)
      (by fun_prop)
      (fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hC_pos.le hc) (by linarith [(V x).coe_nonneg]))]
        simp) hμV
  -- 3. Centering: ∫ g dπ = 0 via dominated convergence.
  have hg_center : ∫ x, g x ∂π = 0 := by
    have ha_int_π (n : ℕ) : Integrable (a n) π := by
      have hcomp_eq : ((K ^ n) ∘ₖ Kernel.const S π) (Classical.arbitrary S) = (K ^ n) ∘ₘ π := by
        rw [Kernel.comp_apply, Kernel.const_apply]
      have hfn_int : Integrable f (((K ^ n) ∘ₖ Kernel.const S π) (Classical.arbitrary S)) := by
        rw [hcomp_eq, (hinv.pow n).def]; exact hf_int_π
      have h1 : Integrable (fun x ↦ ∫ y, f y ∂(K ^ n) x) π := by
        simpa [Kernel.const_apply] using hfn_int.integral_comp
      exact h1.sub (integrable_const _)
    have ha_zero (n : ℕ) : ∫ x, a n x ∂π = 0 := by
      have hcomp_eq : ((K ^ n) ∘ₖ Kernel.const S π) (Classical.arbitrary S) = (K ^ n) ∘ₘ π := by
        rw [Kernel.comp_apply, Kernel.const_apply]
      have hfn_int : Integrable f (((K ^ n) ∘ₖ Kernel.const S π) (Classical.arbitrary S)) := by
        rw [hcomp_eq, (hinv.pow n).def]; exact hf_int_π
      have h1 : Integrable (fun x ↦ ∫ y, f y ∂(K ^ n) x) π := by
        simpa [Kernel.const_apply] using hfn_int.integral_comp
      have hcomp : ∫ x, (∫ y, f y ∂(K ^ n) x) ∂π = ∫ y, f y ∂π := by
        have h := Kernel.integral_comp hfn_int
        rw [hcomp_eq, (hinv.pow n).def] at h
        simpa [Kernel.const_apply] using h.symm
      rw [show a n = fun x ↦ (∫ y, f y ∂(K ^ n) x) - ∫ y, f y ∂π from rfl,
        integral_sub h1 (integrable_const _), hcomp]
      simp [integral_const]
    have hdom := tendsto_integral_of_dominated_convergence
      (fun x ↦ C * c * (1 + (V x : ℝ)))
      (fun N ↦ (Finset.measurable_sum (range N) fun n _ ↦ ha_meas n).aestronglyMeasurable)
      (hdom_int π hπV_top)
      (fun N ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hpart_bd N x)
      (ae_of_all _ hpart_tendsto)
    have hsum0 (N : ℕ) : ∫ x, (∑ n ∈ range N, a n x) ∂π = 0 := by
      rw [integral_finsetSum _ fun n _ ↦ ha_int_π n]
      simp [ha_zero]
    simp_rw [hsum0] at hdom
    exact (tendsto_nhds_unique hdom tendsto_const_nhds)
  -- 4. Exact pointwise Poisson equation: g x - ∫ g d(K x) = f x - ∫ f dπ.
  have hg_eq (x : S) : g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂π := by
    have hKxV_top : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≠ ∞ := ((hD x).trans_lt (by finiteness)).ne
    have hdom := tendsto_integral_of_dominated_convergence
      (fun y ↦ C * c * (1 + (V y : ℝ)))
      (fun N ↦ (Finset.measurable_sum (range N) fun n _ ↦ ha_meas n).aestronglyMeasurable)
      (hdom_int (K x) hKxV_top)
      (fun N ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hpart_bd N y)
      (ae_of_all _ hpart_tendsto)
    have hterm_int (n : ℕ) : Integrable (a n) (K x) := by
      have hμV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ (n + 1)) x ≠ ∞ :=
        ((lintegral_pow_drift_le_const hV hγ hD (n + 1) x).trans_lt ENNReal.coe_lt_top).ne
      have hf_n1 : Integrable f (((K ^ n) ∘ₖ K) x) := by
        rw [← pow_succ_eq_comp]
        exact integrable_of_bound_one_add_mul hV (β := 1) (C := c) hfm
          (fun z ↦ by simpa using hf z) hμV_top
      exact hf_n1.integral_comp.sub (integrable_const _)
    have hterm_eq (n : ℕ) : ∫ y, a n y ∂K x = a (n + 1) x := by
      have hμV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ (n + 1)) x ≠ ∞ :=
        ((lintegral_pow_drift_le_const hV hγ hD (n + 1) x).trans_lt ENNReal.coe_lt_top).ne
      have hf_n1 : Integrable f (((K ^ n) ∘ₖ K) x) := by
        rw [← pow_succ_eq_comp]
        exact integrable_of_bound_one_add_mul hV (β := 1) (C := c) hfm
          (fun z ↦ by simpa using hf z) hμV_top
      have hcomp : ∫ y, (∫ z, f z ∂(K ^ n) y) ∂K x = ∫ z, f z ∂(K ^ (n + 1)) x := by
        rw [pow_succ_eq_comp]
        exact (Kernel.integral_comp hf_n1).symm
      rw [show a n = fun y ↦ (∫ z, f z ∂(K ^ n) y) - ∫ z, f z ∂π from rfl,
        integral_sub hf_n1.integral_comp (integrable_const _), hcomp]
      simp [a, integral_const]
    have hshift_sum (N : ℕ) : ∫ y, (∑ n ∈ range N, a n y) ∂K x = ∑ n ∈ range N, a (n + 1) x := by
      rw [integral_finsetSum _ fun n _ ↦ hterm_int n]
      exact sum_congr rfl fun n _ ↦ hterm_eq n
    simp_rw [hshift_sum] at hdom
    have htail : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a (n + 1) x) atTop
        (𝓝 (∑' n : ℕ, a (n + 1) x)) :=
      ((summable_nat_add_iff 1).mpr (ha_summable x)).hasSum.tendsto_sum_nat
    have hKg_eq : ∫ y, g y ∂K x = ∑' n : ℕ, a (n + 1) x := tendsto_nhds_unique hdom htail
    have hsplit : g x = a 0 x + ∑' n : ℕ, a (n + 1) x :=
      (ha_summable x).tsum_eq_zero_add
    rw [hsplit, hKg_eq]
    rw [show a 0 x = f x - ∫ y, f y ∂π by
      dsimp [a]; rw [pow_zero_apply, integral_dirac' _ _ hfm.stronglyMeasurable]]
    ring
  -- 5. Uniqueness up to additive constants among all V-bounded measurable solutions.
  have huniq_sol : ∀ h : S → ℝ, Measurable h →
      (∃ c' : ℝ, 0 ≤ c' ∧ ∀ x : S, |h x| ≤ c' * (1 + (V x : ℝ))) →
      (∀ x : S, h x - ∫ y, h y ∂K x = f x - ∫ y, f y ∂π) →
      ∀ x : S, h x = g x + ∫ y, h y ∂π := by
    intro h hm ⟨c', hc', hbd⟩ hheq
    let u : S → ℝ := fun x ↦ h x - g x
    have hu_meas : Measurable u := hm.sub hg_meas
    have hu_bd (x : S) : |u x| ≤ (c' + C * c) * (1 + (V x : ℝ)) := by
      calc |h x - g x| ≤ |h x| + |g x| := abs_sub _ _
        _ ≤ c' * (1 + (V x : ℝ)) + C * c * (1 + (V x : ℝ)) := add_le_add (hbd x) (hg_bd x)
        _ = (c' + C * c) * (1 + (V x : ℝ)) := by ring
    have hK_fix (x : S) : ∫ y, u y ∂K x = u x := by
      have hKxV_top : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≠ ∞ := ((hD x).trans_lt (by finiteness)).ne
      have hh_int : Integrable h (K x) :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := c') hm
          (fun z ↦ by simpa using hbd z) hKxV_top
      have hg_int : Integrable g (K x) :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := C * c) hg_meas
          (fun z ↦ by simpa using hg_bd z) hKxV_top
      rw [show u = fun y ↦ h y - g y from rfl, integral_sub hh_int hg_int]
      linarith [hheq x, hg_eq x]
    have hpow_fix (n : ℕ) (x : S) : ∫ y, u y ∂(K ^ n) x = u x := by
      induction n generalizing x with
      | zero => rw [pow_zero_apply, integral_dirac' _ _ hu_meas.stronglyMeasurable]
      | succ n ih =>
        have hμV_top : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ (n + 1)) x ≠ ∞ :=
          ((lintegral_pow_drift_le_const hV hγ hD (n + 1) x).trans_lt ENNReal.coe_lt_top).ne
        have hu_int : Integrable u ((K ∘ₖ (K ^ n)) x) := by
          rw [← pow_succ_eq_comp']
          exact integrable_of_bound_one_add_mul hV (β := 1) (C := c' + C * c)
            hu_meas (fun z ↦ by simpa using hu_bd z) hμV_top
        rw [pow_succ_eq_comp', Kernel.integral_comp hu_int]
        simp_rw [hK_fix]
        exact ih x
    have hu_mean : ∫ y, u y ∂π = ∫ y, h y ∂π := by
      have hh_int : Integrable h π :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := c') hm
          (fun z ↦ by simpa using hbd z) hπV_top
      have hg_int : Integrable g π :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := C * c) hg_meas
          (fun z ↦ by simpa using hg_bd z) hπV_top
      rw [show u = fun y ↦ h y - g y from rfl, integral_sub hh_int hg_int, hg_center, sub_zero]
    intro x
    have hlim : Tendsto (fun n : ℕ ↦ ((c' + C * c) * max 1 p.β⁻¹) * p.r ^ n *
        (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)))) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one p.r_nonneg p.r_lt_one).const_mul
        ((c' + C * c) * max 1 p.β⁻¹)).mul_const
        (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)))
      simpa using this
    have hle (n : ℕ) : |u x - ∫ y, h y ∂π| ≤ ((c' + C * c) * max 1 p.β⁻¹) * p.r ^ n *
        (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))) := by
      have := abs_pow_integral_sub_invariant_le K hV hγ hD hα1 hminor p hinv hπV
        (by linarith [mul_nonneg hC_pos.le hc]) hu_meas hu_bd n x
      simpa [hpow_fix n x, hu_mean] using this
    have h0 : u x = ∫ y, h y ∂π :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        (ge_of_tendsto hlim (Eventually.of_forall hle)) (abs_nonneg _)))
    dsimp [u] at h0
    linarith
  exact ⟨hg_meas, hg_bd, hg_center, hg_eq, huniq_sol⟩

/-- **Doeblin bounded Poisson equation on arbitrary measurable spaces**
([meyntweedie2009], Theorem 17.4.2).
Under uniform one-step minorization `α • ν ≤ K x`, every bounded measurable observable has a
unique centered bounded Poisson solution with a uniform norm bound `‖g‖_∞ ≤ C * ‖f‖_∞`. -/
@[main_result, cite meyntweedie2009 "Theorem 17.4.2" (relation := specializes)]
theorem exists_unique_poisson_of_doeblin [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hminor : ∀ x : S, (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f → (∀ x : S, |f x| ≤ c) →
        let g := generalPoissonBias K π f
        Measurable g ∧
        (∀ x : S, |g x| ≤ C * c) ∧
        (∫ x, g x ∂π = 0) ∧
        (∀ x : S, g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂π) ∧
        (∀ h : S → ℝ, Measurable h → (∃ c' : ℝ, 0 ≤ c' ∧ ∀ x : S, |h x| ≤ c') →
          (∀ x : S, h x - ∫ y, h y ∂K x = f x - ∫ y, f y ∂π) →
          ∀ x : S, h x = g x + ∫ y, h y ∂π) := by
  have hD : ∀ x : S, ∫⁻ y, ((0 : ℝ≥0) : ℝ≥0∞) ∂K x ≤ (0 : ℝ≥0) * ((0 : ℝ≥0) : ℝ≥0∞) + (0 : ℝ≥0) :=
    fun _ ↦ by simp
  obtain ⟨π, hprob, hinv, _, huniq, C, hC, hsol⟩ :=
    exists_unique_poisson_of_drift_minorization K (V := fun _ ↦ 0) measurable_const
      (γ := 0) (B := 0) (R := 1) (by norm_num) hD hα0 hα1 (by norm_num) (fun x _ ↦ hminor x)
  refine ⟨π, hprob, hinv, huniq, C, hC, fun f c hc hfm hf ↦ ?_⟩
  obtain ⟨hm, hbd, hcent, heq, hu⟩ := hsol f c hc hfm (fun x ↦ by simpa using hf x)
  exact ⟨hm, fun x ↦ by simpa using hbd x, hcent, heq,
    fun h hhm ⟨c', hc', hhbd⟩ hheq ↦ hu h hhm ⟨c', hc', fun x ↦ by simpa using hhbd x⟩ hheq⟩

/-- **General-state Poisson equation under `m`-step (possibly periodic) minorization**
([meyntweedie2009], Theorem 17.4.2).
A finite orbit `g(x) = ∑ j ∈ range m, ∫ y, g_m y ∂(K ^ j) x` of the powered-chain Green-series
solution constructs a measurable `V`-bounded centered solution of the original one-step
Poisson equation, unique up to additive constants among all `V`-bounded measurable solutions. -/
@[main_result, cite meyntweedie2009 "Theorem 17.4.2" (relation := generalizes)]
theorem exists_unique_poisson_of_drift_pow_minorization [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1) {m : ℕ} (hm : 0 < m)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * ((B / (1 - γ) : ℝ≥0) : ℝ) < (1 - ((γ ^ m : ℝ≥0) : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ (K ^ m) x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f →
        (∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) →
        ∃ g : S → ℝ, Measurable g ∧
          (∀ x : S, |g x| ≤ C * c * (1 + (V x : ℝ))) ∧
          (∫ x, g x ∂π = 0) ∧
          (∀ x : S, g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂π) ∧
          (∀ h : S → ℝ, Measurable h → (∃ c' : ℝ, 0 ≤ c' ∧ ∀ x : S, |h x| ≤ c' * (1 + (V x : ℝ))) →
            (∀ x : S, h x - ∫ y, h y ∂K x = f x - ∫ y, f y ∂π) →
            ∀ x : S, h x = g x + ∫ y, h y ∂π) := by
  have hγm : γ ^ m < 1 := pow_lt_one₀ zero_le hγ hm.ne'
  have hDm := drift_pow hV hγ hD m
  obtain ⟨π, hprob, hinv_m, hmom_m, huniq_m, Cm, hCm, hsol_m⟩ :=
    exists_unique_poisson_of_drift_minorization (K ^ m) hV hγm hDm hα0 hα1 hR hminor
  have : IsProbabilityMeasure π := hprob
  have hinv_K : K.Invariant π := by
    refine huniq_m (K ∘ₘ π) inferInstance ?_
    rw [Invariant, Measure.comp_assoc]
    have hcomm : (K ^ m) ∘ₖ K = K ∘ₖ (K ^ m) := by
      change K ^ m * K = K * K ^ m
      rw [← pow_succ, ← pow_succ']
    rw [hcomm, ← Measure.comp_assoc, hinv_m.def]
  have huniq_K (π' : Measure S) (hprob' : IsProbabilityMeasure π') (hinv' : K.Invariant π') :
      π' = π := huniq_m π' hprob' (hinv'.pow m)
  have hπV_top : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := (hmom_m.trans_lt ENNReal.coe_lt_top).ne
  have hπV : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) := by
    have hstep : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ γ * ∫⁻ x, (V x : ℝ≥0∞) ∂π + B := by
      simpa [hinv_K.def] using lintegral_comp_drift hV hD π
    have hreal : (∫⁻ x, (V x : ℝ≥0∞) ∂π).toReal ≤
        (γ : ℝ) * (∫⁻ x, (V x : ℝ≥0∞) ∂π).toReal + (B : ℝ) := by
      have h1 := ENNReal.toReal_mono (by finiteness) hstep
      rw [ENNReal.toReal_add (by finiteness) ENNReal.coe_ne_top,
        ENNReal.toReal_mul] at h1
      simpa [ENNReal.coe_toReal] using h1
    have hγ' : (γ : ℝ) < 1 := by exact_mod_cast hγ
    have hbound : (∫⁻ x, (V x : ℝ≥0∞) ∂π).toReal ≤ ((B / (1 - γ) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_div, NNReal.coe_sub hγ.le, NNReal.coe_one, le_div_iff₀ (by linarith)]
      nlinarith [hreal]
    rw [← ENNReal.ofReal_toReal hπV_top, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hbound
  let C : ℝ := (m : ℝ) * (Cm * (1 + ((B / (1 - γ) : ℝ≥0) : ℝ)))
  have hC_pos : 0 < C := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hBnn : 0 ≤ ((B / (1 - γ) : ℝ≥0) : ℝ) := (B / (1 - γ)).coe_nonneg
    positivity
  refine ⟨π, hprob, hinv_K, hπV, huniq_K, C, hC_pos, fun f c hc hfm hf ↦ ?_⟩
  let gm := generalPoissonBias (K ^ m) π f
  obtain ⟨hgm_meas, hgm_bd, hgm_cent, hgm_eq, hgm_uniq⟩ := hsol_m f c hc hfm hf
  let g : S → ℝ := fun x ↦ ∑ j ∈ range m, ∫ y, gm y ∂(K ^ j) x
  have hgm_j_meas (j : ℕ) : Measurable (fun x ↦ ∫ y, gm y ∂(K ^ j) x) :=
    hgm_meas.stronglyMeasurable.integral_kernel.measurable
  have hgm_j_bd (j : ℕ) (x : S) :
      |∫ y, gm y ∂(K ^ j) x| ≤ Cm * (1 + ((B / (1 - γ) : ℝ≥0) : ℝ)) * c * (1 + (V x : ℝ)) := by
    have hμV_top : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ j) x ≠ ∞ :=
      ((lintegral_pow_drift_le_const hV hγ hD j x).trans_lt ENNReal.coe_lt_top).ne
    have hgm_int : Integrable gm ((K ^ j) x) :=
      integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
        (fun z ↦ by simpa using hgm_bd z) hμV_top
    have hV_int : Integrable (fun y ↦ (V y : ℝ)) ((K ^ j) x) :=
      ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ (V y).coe_nonneg)]
        simpa [ENNReal.ofReal_coe_nnreal] using hμV_top.lt_top⟩
    have hVj : ∫ y, (V y : ℝ) ∂(K ^ j) x ≤ (V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ) := by
      rw [integral_coe_nnreal_eq_toReal hV]
      exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top
        (lintegral_pow_drift_le_const hV hγ hD j x)
    calc |∫ y, gm y ∂(K ^ j) x|
        ≤ ∫ y, |gm y| ∂(K ^ j) x := abs_integral_le_integral_abs
      _ ≤ ∫ y, (Cm * c * (1 + (V y : ℝ))) ∂(K ^ j) x :=
          integral_mono hgm_int.abs (((integrable_const 1).add hV_int).const_mul (Cm * c)) hgm_bd
      _ = Cm * c * (1 + ∫ y, (V y : ℝ) ∂(K ^ j) x) := by
          rw [integral_const_mul, integral_add (integrable_const 1) hV_int]
          simp [integral_const]
      _ ≤ Cm * c * (1 + (V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)) := by
          have := mul_nonneg hCm.le hc
          nlinarith
      _ ≤ Cm * c * ((1 + ((B / (1 - γ) : ℝ≥0) : ℝ)) * (1 + (V x : ℝ))) := by
          have h1 := mul_nonneg hCm.le hc
          have h2 := (V x).coe_nonneg
          have h3 := (B / (1 - γ)).coe_nonneg
          nlinarith [mul_nonneg h2 h3]
      _ = Cm * (1 + ((B / (1 - γ) : ℝ≥0) : ℝ)) * c * (1 + (V x : ℝ)) := by ring
  have hg_meas : Measurable g := Finset.measurable_sum (range m) fun j _ ↦ hgm_j_meas j
  have hg_bd (x : S) : |g x| ≤ C * c * (1 + (V x : ℝ)) := by
    calc |∑ j ∈ range m, ∫ y, gm y ∂(K ^ j) x|
        ≤ ∑ j ∈ range m, |∫ y, gm y ∂(K ^ j) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range m, (Cm * (1 + ((B / (1 - γ) : ℝ≥0) : ℝ)) * c * (1 + (V x : ℝ))) :=
          sum_le_sum fun j _ ↦ hgm_j_bd j x
      _ = C * c * (1 + (V x : ℝ)) := by simp [C]; ring
  have hg_cent : ∫ x, g x ∂π = 0 := by
    have hgm_j_int (j : ℕ) : Integrable (fun x ↦ ∫ y, gm y ∂(K ^ j) x) π := by
      have hcomp_eq : ((K ^ j) ∘ₖ Kernel.const S π) (Classical.arbitrary S) = (K ^ j) ∘ₘ π := by
        rw [Kernel.comp_apply, Kernel.const_apply]
      have hgm_π : Integrable gm (((K ^ j) ∘ₖ Kernel.const S π) (Classical.arbitrary S)) := by
        rw [hcomp_eq, (hinv_K.pow j).def]
        exact integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
          (fun z ↦ by simpa using hgm_bd z) hπV_top
      simpa [Kernel.const_apply] using hgm_π.integral_comp
    rw [show g = fun x ↦ ∑ j ∈ range m, ∫ y, gm y ∂(K ^ j) x from rfl,
      integral_finsetSum _ fun j _ ↦ hgm_j_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcomp_eq : ((K ^ j) ∘ₖ Kernel.const S π) (Classical.arbitrary S) = (K ^ j) ∘ₘ π := by
      rw [Kernel.comp_apply, Kernel.const_apply]
    have hgm_π : Integrable gm (((K ^ j) ∘ₖ Kernel.const S π) (Classical.arbitrary S)) := by
      rw [hcomp_eq, (hinv_K.pow j).def]
      exact integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
        (fun z ↦ by simpa using hgm_bd z) hπV_top
    have hcomp := Kernel.integral_comp hgm_π
    rw [hcomp_eq, (hinv_K.pow j).def, hgm_cent] at hcomp
    simpa [Kernel.const_apply] using hcomp.symm
  have hg_eq (x : S) : g x - ∫ y, g y ∂K x = f x - ∫ y, f y ∂π := by
    have hterm_int (j : ℕ) : Integrable (fun y ↦ ∫ z, gm z ∂(K ^ j) y) (K x) := by
      have hμV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ (j + 1)) x ≠ ∞ :=
        ((lintegral_pow_drift_le_const hV hγ hD (j + 1) x).trans_lt ENNReal.coe_lt_top).ne
      have hgm_j1 : Integrable gm (((K ^ j) ∘ₖ K) x) := by
        rw [← pow_succ_eq_comp]
        exact integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
          (fun z ↦ by simpa using hgm_bd z) hμV_top
      exact hgm_j1.integral_comp
    have hterm_eq (j : ℕ) : ∫ y, (∫ z, gm z ∂(K ^ j) y) ∂K x = ∫ z, gm z ∂(K ^ (j + 1)) x := by
      have hμV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ (j + 1)) x ≠ ∞ :=
        ((lintegral_pow_drift_le_const hV hγ hD (j + 1) x).trans_lt ENNReal.coe_lt_top).ne
      have hgm_j1 : Integrable gm (((K ^ j) ∘ₖ K) x) := by
        rw [← pow_succ_eq_comp]
        exact integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
          (fun z ↦ by simpa using hgm_bd z) hμV_top
      rw [pow_succ_eq_comp]
      exact (Kernel.integral_comp hgm_j1).symm
    have hKg : ∫ y, g y ∂K x = ∑ j ∈ range m, ∫ z, gm z ∂(K ^ (j + 1)) x := by
      rw [show g = fun y ↦ ∑ j ∈ range m, ∫ z, gm z ∂(K ^ j) y from rfl,
        integral_finsetSum _ fun j _ ↦ hterm_int j]
      exact sum_congr rfl fun j _ ↦ hterm_eq j
    rw [show g x = ∑ j ∈ range m, ∫ y, gm y ∂(K ^ j) x from rfl, hKg, ← sum_sub_distrib]
    have htel := sum_range_sub' (fun j ↦ ∫ y, gm y ∂(K ^ j) x) m
    rw [htel, pow_zero_apply, integral_dirac' _ _ hgm_meas.stronglyMeasurable]
    exact hgm_eq x
  have huniq_sol : ∀ h : S → ℝ, Measurable h →
      (∃ c' : ℝ, 0 ≤ c' ∧ ∀ x : S, |h x| ≤ c' * (1 + (V x : ℝ))) →
      (∀ x : S, h x - ∫ y, h y ∂K x = f x - ∫ y, f y ∂π) →
      ∀ x : S, h x = g x + ∫ y, h y ∂π := by
    intro h hhm ⟨c', hc', hhbd⟩ hheq
    let u : S → ℝ := fun x ↦ h x - g x
    have hu_meas : Measurable u := hhm.sub hg_meas
    have hu_bd (x : S) : |u x| ≤ (c' + C * c) * (1 + (V x : ℝ)) := by
      calc |h x - g x| ≤ |h x| + |g x| := abs_sub _ _
        _ ≤ c' * (1 + (V x : ℝ)) + C * c * (1 + (V x : ℝ)) := add_le_add (hhbd x) (hg_bd x)
        _ = (c' + C * c) * (1 + (V x : ℝ)) := by ring
    have hK_fix (x : S) : ∫ y, u y ∂K x = u x := by
      have hKxV_top : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≠ ∞ := ((hD x).trans_lt (by finiteness)).ne
      have hh_int : Integrable h (K x) :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := c') hhm
          (fun z ↦ by simpa using hhbd z) hKxV_top
      have hg_int : Integrable g (K x) :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := C * c) hg_meas
          (fun z ↦ by simpa using hg_bd z) hKxV_top
      rw [show u = fun y ↦ h y - g y from rfl, integral_sub hh_int hg_int]
      linarith [hheq x, hg_eq x]
    have hKm_fix (x : S) : ∫ y, u y ∂(K ^ m) x = u x := by
      have hall (k : ℕ) : ∀ y : S, ∫ z, u z ∂(K ^ k) y = u y := by
        induction k with
        | zero => intro y; rw [pow_zero_apply, integral_dirac' _ _ hu_meas.stronglyMeasurable]
        | succ k ih =>
          intro y
          have hμV_top : ∫⁻ z, (V z : ℝ≥0∞) ∂(K ^ (k + 1)) y ≠ ∞ :=
            ((lintegral_pow_drift_le_const hV hγ hD (k + 1) y).trans_lt ENNReal.coe_lt_top).ne
          have hu_int : Integrable u ((K ∘ₖ (K ^ k)) y) := by
            rw [← pow_succ_eq_comp']
            exact integrable_of_bound_one_add_mul hV (β := 1) (C := c' + C * c)
              hu_meas (fun z ↦ by simpa using hu_bd z) hμV_top
          rw [pow_succ_eq_comp', Kernel.integral_comp hu_int]
          simp_rw [hK_fix]
          exact ih y
      exact hall m x
    have hu_eq_const := hgm_uniq (fun x ↦ gm x + u x) (hgm_meas.add hu_meas)
      ⟨Cm * c + (c' + C * c), by linarith [mul_nonneg hCm.le hc, mul_nonneg hC_pos.le hc],
        fun x ↦ by
          calc |gm x + u x| ≤ |gm x| + |u x| := abs_add_le _ _
            _ ≤ Cm * c * (1 + (V x : ℝ)) + (c' + C * c) * (1 + (V x : ℝ)) :=
                add_le_add (hgm_bd x) (hu_bd x)
            _ = _ := by ring⟩
      (fun x ↦ by
        have hμV_top : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ m) x ≠ ∞ :=
          ((lintegral_pow_drift_le_const hV hγ hD m x).trans_lt ENNReal.coe_lt_top).ne
        have hgm_int : Integrable gm ((K ^ m) x) :=
          integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
            (fun z ↦ by simpa using hgm_bd z) hμV_top
        have hu_int : Integrable u ((K ^ m) x) :=
          integrable_of_bound_one_add_mul hV (β := 1) (C := c' + C * c)
            hu_meas (fun z ↦ by simpa using hu_bd z) hμV_top
        rw [integral_add hgm_int hu_int, hKm_fix x]
        linarith [hgm_eq x])
    have hu_mean : ∫ y, (gm y + u y) ∂π = ∫ y, h y ∂π := by
      have hgm_int : Integrable gm π :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := Cm * c) hgm_meas
          (fun z ↦ by simpa using hgm_bd z) hπV_top
      have hu_int : Integrable u π :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := c' + C * c)
          hu_meas (fun z ↦ by simpa using hu_bd z) hπV_top
      have hh_int : Integrable h π :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := c') hhm
          (fun z ↦ by simpa using hhbd z) hπV_top
      have hg_int : Integrable g π :=
        integrable_of_bound_one_add_mul hV (β := 1) (C := C * c) hg_meas
          (fun z ↦ by simpa using hg_bd z) hπV_top
      rw [integral_add hgm_int hu_int, hgm_cent, zero_add,
        show u = fun y ↦ h y - g y from rfl, integral_sub hh_int hg_int, hg_cent, sub_zero]
    intro x
    have hx := hu_eq_const x
    rw [hu_mean] at hx
    dsimp [u] at hx
    linarith
  exact ⟨g, hg_meas, hg_bd, hg_cent, hg_eq, huniq_sol⟩

end ProbabilityTheory.Kernel
