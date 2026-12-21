/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Kernel.Invariance
import OptimizationDynamics.Probability.GeneralIrreducibility

/-!
# General-state non-Feller invariant probabilities via Hairer–Mattingly contraction

On an arbitrary measurable space `(S, 𝒮)` — with no topology, Feller continuity, compactness,
separability, or countably generated σ-algebra assumed — this module proves existence, finite
`V`-moment bounds, global uniqueness among *all* invariant probability measures, and geometric
weighted-norm convergence under:

* a geometric Foster–Lyapunov drift `∫⁻ V d(K x) ≤ γ * V x + B` with `0 ≤ γ < 1`, `B ≥ 0`, and
* a minorization `α • ν ≤ K x` on a sublevel set `{x | V x ≤ R}` with `R > 2 B / (1 - γ)` and
  `α ∈ (0, 1]`.

The proof follows [hairer2011]: we define the weighted oscillation pseudometric / metric
`hairerMattinglyDist V β` on probability measures with finite `V`-moment, prove explicit
one-step contraction `r < 1` (covering both `B > 0` and `B = 0`, and both `α < 1` and `α = 1`),
construct the invariant probability `π` as the total-variation limit of `K^n ∘ₘ δ_{x₀}` using
`L¹(λ)` completeness against the dominating measure `λ = ∑' n, 2^{-(n+1)} μ_n`, and establish
global uniqueness among all invariant probability measures via dominated convergence.

Corollaries cover:
* the standard `P V ≤ λ V + b 1_C` Foster–Lyapunov drift condition,
* one-step Doeblin minorization (`V = 0`, `C = univ`), and
* `m`-step (possibly periodic) minorization via `K ^ m` and uniqueness-driven invariance for `K`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-! ### Weighted Hairer–Mattingly test functions and distance -/

/-- `(K ∘ₘ Measure.dirac x) = K x` on any measurable space (no `MeasurableSingletonClass`). -/
private lemma comp_dirac_eq (K : Kernel S S) (x : S) : K ∘ₘ Measure.dirac x = K x := by
  ext A hA
  rw [Measure.bind_apply hA K.aemeasurable, lintegral_dirac' _ (Kernel.measurable_coe K hA)]

private lemma integrable_toReal_rnDeriv' (μ ν : Measure S) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := by
  refine ⟨(Measure.measurable_rnDeriv μ ν).ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  calc ∫⁻ x, ENNReal.ofReal (μ.rnDeriv ν x).toReal ∂ν
      ≤ ∫⁻ x, μ.rnDeriv ν x ∂ν := lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
    _ ≤ μ univ := Measure.lintegral_rnDeriv_le
    _ < ∞ := measure_lt_top μ univ

private lemma isProbabilityMeasure_midpoint (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (μ + ν)) := by
  constructor
  simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- A measurable observable `φ : S → ℝ` is `(V, β)`-oscillation-bounded if
`|φ x - φ y| ≤ 2 + β * V x + β * V y` for all `x, y : S`. -/
def IsHMTest (V : S → ℝ≥0) (β : ℝ) (φ : S → ℝ) : Prop :=
  Measurable φ ∧ ∀ x y : S, |φ x - φ y| ≤ 2 + β * (V x : ℝ) + β * (V y : ℝ)

/-- Every `(V, β)`-oscillation-bounded function can be shifted by a constant so that
`|φ x - c| ≤ 1 + β * V x` everywhere on `S`. -/
theorem IsHMTest.exists_shift_bound [Nonempty S] {V : S → ℝ≥0} {β : ℝ}
    {φ : S → ℝ} (hφ : IsHMTest V β φ) :
    ∃ c : ℝ, ∀ x : S, |φ x - c| ≤ 1 + β * (V x : ℝ) := by
  let x₀ := Classical.arbitrary S
  let A : Set ℝ := range fun x : S ↦ φ x - (1 + β * (V x : ℝ))
  have hbdd : BddAbove A := ⟨φ x₀ + (1 + β * (V x₀ : ℝ)), by
    rintro _ ⟨x, rfl⟩
    have h := (abs_le.mp (hφ.2 x x₀)).2
    linarith⟩
  have hne : A.Nonempty := ⟨φ x₀ - (1 + β * (V x₀ : ℝ)), x₀, rfl⟩
  refine ⟨sSup A, fun x ↦ ?_⟩
  rw [abs_le]
  constructor
  · have hle : sSup A ≤ φ x + (1 + β * (V x : ℝ)) :=
      csSup_le hne <| by
        rintro _ ⟨y, rfl⟩
        have h := (abs_le.mp (hφ.2 y x)).2
        linarith
    linarith
  · have hge : φ x - (1 + β * (V x : ℝ)) ≤ sSup A := le_csSup hbdd ⟨x, rfl⟩
    linarith

/-- A measurable function with `|φ x| ≤ C * (1 + β * V x)` is integrable whenever
`∫⁻ V dμ < ∞` and `μ` is finite. -/
theorem integrable_of_bound_one_add_mul {V : S → ℝ≥0} (hV : Measurable V) {β C : ℝ}
    {φ : S → ℝ} (hφm : Measurable φ)
    (hφ : ∀ x : S, |φ x| ≤ C * (1 + β * (V x : ℝ)))
    {μ : Measure S} [IsFiniteMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
    Integrable φ μ := by
  have hV_int : Integrable (fun x : S ↦ (V x : ℝ)) μ := by
    refine ⟨hV.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (V x).coe_nonneg)]
    simpa [ENNReal.ofReal_coe_nnreal] using hμV.lt_top
  have hdom : Integrable (fun x : S ↦ C * (1 + β * (V x : ℝ))) μ :=
    ((integrable_const (1 : ℝ)).add (hV_int.const_mul β)).const_mul C
  exact hdom.mono' hφm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ x)

/-- The `V`-weighted Bochner integral equals the toReal of the `lintegral`. -/
theorem integral_coe_nnreal_eq_toReal {V : S → ℝ≥0} (hV : Measurable V)
    {μ : Measure S} :
    ∫ x, (V x : ℝ) ∂μ = (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (V x).coe_nonneg)
    hV.coe_nnreal_real.aestronglyMeasurable]
  simp [ENNReal.ofReal_coe_nnreal]

/-- The Hairer–Mattingly weighted distance between two measures. -/
noncomputable def hairerMattinglyDist (V : S → ℝ≥0) (β : ℝ) (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ φ : S → ℝ, IsHMTest V β φ ∧ r = (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)}

theorem hairerMattinglyDist_nonneg {V : S → ℝ≥0} {β : ℝ} (_hβ : 0 ≤ β) (μ ν : Measure S) :
    0 ≤ hairerMattinglyDist V β μ ν := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ φ : S → ℝ, IsHMTest V β φ ∧
      r = (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)}
  · refine le_csSup hbdd ⟨fun _ ↦ 0, ⟨measurable_const, fun x y ↦ ?_⟩, by simp⟩
    simp only [sub_self, abs_zero]
    positivity
  · simp only [hairerMattinglyDist, Real.sSup_of_not_bddAbove hbdd, le_refl]

theorem hairerMattinglyDist_bddAbove [Nonempty S] {V : S → ℝ≥0} (hV : Measurable V)
    {β : ℝ} (_hβ : 0 ≤ β) {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞) :
    BddAbove {r : ℝ | ∃ φ : S → ℝ, IsHMTest V β φ ∧ r = (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)} := by
  refine ⟨2 + β * (∫ x, (V x : ℝ) ∂μ + ∫ x, (V x : ℝ) ∂ν), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨c, hc⟩ := hφ.exists_shift_bound
  have hψ_μ : Integrable (fun x ↦ φ x - c) μ :=
    integrable_of_bound_one_add_mul hV (β := β) (C := 1) (hφ.1.sub measurable_const)
      (fun x ↦ by simpa using hc x) hμV
  have hψ_ν : Integrable (fun x ↦ φ x - c) ν :=
    integrable_of_bound_one_add_mul hV (β := β) (C := 1) (hφ.1.sub measurable_const)
      (fun x ↦ by simpa using hc x) hνV
  have hφ_μ : Integrable φ μ :=
    (hψ_μ.add (integrable_const c)).congr (ae_of_all _ fun x ↦ sub_add_cancel (φ x) c)
  have hφ_ν : Integrable φ ν :=
    (hψ_ν.add (integrable_const c)).congr (ae_of_all _ fun x ↦ sub_add_cancel (φ x) c)
  have hV_μ : Integrable (fun x ↦ (V x : ℝ)) μ :=
    ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (V x).coe_nonneg)]
      simpa [ENNReal.ofReal_coe_nnreal] using hμV.lt_top⟩
  have hV_ν : Integrable (fun x ↦ (V x : ℝ)) ν :=
    ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (V x).coe_nonneg)]
      simpa [ENNReal.ofReal_coe_nnreal] using hνV.lt_top⟩
  have hshift : (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) =
      (∫ x, (φ x - c) ∂μ) - (∫ x, (φ x - c) ∂ν) := by
    rw [integral_sub hφ_μ (integrable_const c), integral_sub hφ_ν (integrable_const c)]
    simp [integral_const]
  rw [hshift]
  have hb1 : ∫ x, (φ x - c) ∂μ ≤ 1 + β * ∫ x, (V x : ℝ) ∂μ := by
    calc ∫ x, (φ x - c) ∂μ
        ≤ ∫ x, (1 + β * (V x : ℝ)) ∂μ :=
          integral_mono hψ_μ ((integrable_const 1).add (hV_μ.const_mul β))
            fun x ↦ (abs_le.mp (hc x)).2
      _ = 1 + β * ∫ x, (V x : ℝ) ∂μ := by
          rw [integral_add (integrable_const 1) (hV_μ.const_mul β), integral_const_mul]
          simp [integral_const]
  have hb2 : -(1 + β * ∫ x, (V x : ℝ) ∂ν) ≤ ∫ x, (φ x - c) ∂ν := by
    calc -(1 + β * ∫ x, (V x : ℝ) ∂ν)
        = ∫ x, -(1 + β * (V x : ℝ)) ∂ν := by
          rw [integral_neg, integral_add (integrable_const 1) (hV_ν.const_mul β),
            integral_const_mul]
          simp [integral_const]
      _ ≤ ∫ x, (φ x - c) ∂ν :=
          integral_mono (((integrable_const 1).add (hV_ν.const_mul β)).neg) hψ_ν
            fun x ↦ (abs_le.mp (hc x)).1
  linarith

theorem hairerMattinglyDist_le_moment [Nonempty S] {V : S → ℝ≥0} (hV : Measurable V)
    {β : ℝ} (hβ : 0 ≤ β) {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞) :
    hairerMattinglyDist V β μ ν ≤ 2 + β * (∫ x, (V x : ℝ) ∂μ + ∫ x, (V x : ℝ) ∂ν) := by
  refine csSup_le ⟨0, fun _ ↦ 0, ⟨measurable_const, fun x y ↦ by
    simp only [sub_self, abs_zero]; positivity⟩, by simp⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨c, hc⟩ := hφ.exists_shift_bound
  have hψ_μ : Integrable (fun x ↦ φ x - c) μ :=
    integrable_of_bound_one_add_mul hV (β := β) (C := 1) (hφ.1.sub measurable_const)
      (fun x ↦ by simpa using hc x) hμV
  have hψ_ν : Integrable (fun x ↦ φ x - c) ν :=
    integrable_of_bound_one_add_mul hV (β := β) (C := 1) (hφ.1.sub measurable_const)
      (fun x ↦ by simpa using hc x) hνV
  have hφ_μ : Integrable φ μ :=
    (hψ_μ.add (integrable_const c)).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
  have hφ_ν : Integrable φ ν :=
    (hψ_ν.add (integrable_const c)).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
  have hV_μ : Integrable (fun x ↦ (V x : ℝ)) μ :=
    ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (V x).coe_nonneg)]
      simpa [ENNReal.ofReal_coe_nnreal] using hμV.lt_top⟩
  have hV_ν : Integrable (fun x ↦ (V x : ℝ)) ν :=
    ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (V x).coe_nonneg)]
      simpa [ENNReal.ofReal_coe_nnreal] using hνV.lt_top⟩
  have hshift : (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) =
      (∫ x, (φ x - c) ∂μ) - (∫ x, (φ x - c) ∂ν) := by
    rw [integral_sub hφ_μ (integrable_const c), integral_sub hφ_ν (integrable_const c)]
    simp [integral_const]
  rw [hshift]
  have hb1 : ∫ x, (φ x - c) ∂μ ≤ 1 + β * ∫ x, (V x : ℝ) ∂μ := by
    calc ∫ x, (φ x - c) ∂μ
        ≤ ∫ x, (1 + β * (V x : ℝ)) ∂μ :=
          integral_mono hψ_μ ((integrable_const 1).add (hV_μ.const_mul β))
            fun x ↦ (abs_le.mp (hc x)).2
      _ = 1 + β * ∫ x, (V x : ℝ) ∂μ := by
          rw [integral_add (integrable_const 1) (hV_μ.const_mul β), integral_const_mul]
          simp [integral_const]
  have hb2 : -(1 + β * ∫ x, (V x : ℝ) ∂ν) ≤ ∫ x, (φ x - c) ∂ν := by
    calc -(1 + β * ∫ x, (V x : ℝ) ∂ν)
        = ∫ x, -(1 + β * (V x : ℝ)) ∂ν := by
          rw [integral_neg, integral_add (integrable_const 1) (hV_ν.const_mul β),
            integral_const_mul]
          simp [integral_const]
      _ ≤ ∫ x, (φ x - c) ∂ν :=
          integral_mono (((integrable_const 1).add (hV_ν.const_mul β)).neg) hψ_ν
            fun x ↦ (abs_le.mp (hc x)).1
  linarith

theorem abs_integral_sub_le_hairerMattinglyDist [Nonempty S] {V : S → ℝ≥0} (hV : Measurable V)
    {β : ℝ} (hβ : 0 ≤ β) {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞)
    {φ : S → ℝ} (hφ : IsHMTest V β φ) :
    |(∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)| ≤ hairerMattinglyDist V β μ ν := by
  have hbdd := hairerMattinglyDist_bddAbove hV hβ hμV hνV
  rw [abs_le]
  constructor
  · have hneg : IsHMTest V β (fun x ↦ -φ x) :=
      ⟨hφ.1.neg, fun x y ↦ by
        rw [show -φ x - -φ y = -(φ x - φ y) by ring, abs_neg]
        exact hφ.2 x y⟩
    have hle := le_csSup hbdd ⟨fun x ↦ -φ x, hneg, rfl⟩
    simp only [integral_neg] at hle
    have : -(∫ x, φ x ∂μ - ∫ x, φ x ∂ν) ≤ hairerMattinglyDist V β μ ν := by
      rw [show -(∫ x, φ x ∂μ - ∫ x, φ x ∂ν) = -∫ x, φ x ∂μ - -∫ x, φ x ∂ν by ring]
      exact hle
    linarith
  · exact le_csSup hbdd ⟨φ, hφ, rfl⟩

/-- The Hairer–Mattingly distance dominates setwise total variation on every measurable set. -/
theorem abs_measureReal_sub_le_hairerMattinglyDist [Nonempty S] {V : S → ℝ≥0} (hV : Measurable V)
    {β : ℝ} (hβ : 0 ≤ β) {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) (hνV : ∫⁻ x, (V x : ℝ≥0∞) ∂ν ≠ ∞)
    {A : Set S} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ hairerMattinglyDist V β μ ν := by
  let φ : S → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hφ : IsHMTest V β φ := by
    refine ⟨measurable_const.indicator hA, fun x y ↦ ?_⟩
    have hnonneg : 0 ≤ β * (V x : ℝ) + β * (V y : ℝ) := by positivity
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [φ, hx, hy] <;> linarith
  have h := abs_integral_sub_le_hairerMattinglyDist hV hβ hμV hνV hφ
  simpa [φ, integral_indicator_const _ hA] using h

/-! ### Moment propagation under Foster–Lyapunov drift -/

/-- One-step drift bound propagated to a measure push-forward. -/
theorem lintegral_comp_drift {K : Kernel S S} {V : S → ℝ≥0}
    (hV : Measurable V) {γ B : ℝ≥0}
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∫⁻ y, (V y : ℝ≥0∞) ∂(K ∘ₘ μ) ≤ γ * (∫⁻ x, (V x : ℝ≥0∞) ∂μ) + B := by
  rw [Measure.lintegral_bind K.aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ∂μ
      ≤ ∫⁻ x, (γ : ℝ≥0∞) * (V x : ℝ≥0∞) + B ∂μ := lintegral_mono hD
    _ = γ * (∫⁻ x, (V x : ℝ≥0∞) ∂μ) + B := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ hV.coe_nnreal_ennreal, MeasureTheory.lintegral_const,
          measure_univ, mul_one]

/-- Iterated drift bound on `K ^ n` applied to any state `x`. -/
theorem lintegral_pow_drift_le {K : Kernel S S} [IsMarkovKernel K] {V : S → ℝ≥0}
    (hV : Measurable V) {γ B : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    (n : ℕ) (x : S) :
    ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x ≤
      ((γ : ℝ≥0∞) ^ n * (V x : ℝ≥0∞) + (B / (1 - γ) : ℝ≥0)) := by
  have hM : γ * (B / (1 - γ)) + B ≤ B / (1 - γ) := by
    apply NNReal.coe_le_coe.mp
    have hγ' : (γ : ℝ) < 1 := by exact_mod_cast hγ
    change (γ : ℝ) * ↑(B / (1 - γ)) + B ≤ ↑(B / (1 - γ))
    rw [NNReal.coe_div, NNReal.coe_sub hγ.le, NNReal.coe_one]
    have heq : (1 - (γ : ℝ)) * ((B : ℝ) / (1 - γ)) = B :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr hγ'.ne')
    linarith
  induction n with
  | zero =>
    rw [pow_zero_apply, lintegral_dirac' _ hV.coe_nnreal_ennreal, pow_zero, one_mul]
    exact le_self_add
  | succ n ih =>
    rw [Kernel.pow_apply_eq_iterate_comp, iterate_succ_apply']
    have := (by
      rw [← Kernel.pow_apply_eq_iterate_comp]
      infer_instance : IsProbabilityMeasure ((fun μ : Measure S ↦ K ∘ₘ μ)^[n] (Measure.dirac x)))
    refine (lintegral_comp_drift hV hD _).trans ?_
    rw [← Kernel.pow_apply_eq_iterate_comp]
    calc (γ : ℝ≥0∞) * ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x + B
        ≤ γ * ((γ : ℝ≥0∞) ^ n * V x + (B / (1 - γ) : ℝ≥0)) + B := by gcongr
      _ = (γ : ℝ≥0∞) ^ (n + 1) * V x + ((γ : ℝ≥0∞) * (B / (1 - γ) : ℝ≥0) + B) := by
          rw [mul_add, ← mul_assoc, pow_succ', add_assoc]
      _ ≤ (γ : ℝ≥0∞) ^ (n + 1) * V x + (B / (1 - γ) : ℝ≥0) := by
          gcongr
          exact_mod_cast hM

/-- Uniform finite moment bound for `(K ^ n) x`. -/
theorem lintegral_pow_drift_le_const {K : Kernel S S} [IsMarkovKernel K] {V : S → ℝ≥0}
    (hV : Measurable V) {γ B : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    (n : ℕ) (x : S) :
    ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x ≤ (V x + B / (1 - γ) : ℝ≥0) := by
  refine (lintegral_pow_drift_le hV hγ hD n x).trans ?_
  have hpow : (γ : ℝ≥0∞) ^ n ≤ 1 := by
    calc (γ : ℝ≥0∞) ^ n ≤ (1 : ℝ≥0∞) ^ n := by gcongr; exact_mod_cast hγ.le
      _ = 1 := one_pow n
  calc (γ : ℝ≥0∞) ^ n * V x + (B / (1 - γ) : ℝ≥0)
      ≤ 1 * V x + (B / (1 - γ) : ℝ≥0) := by gcongr
    _ = (V x + B / (1 - γ) : ℝ≥0) := by simp [ENNReal.coe_add]

/-- Iterating `P V ≤ γ V + B` yields geometric drift for `K ^ m`. -/
theorem drift_pow {K : Kernel S S} [IsMarkovKernel K] {V : S → ℝ≥0}
    (hV : Measurable V) {γ B : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B) (m : ℕ) :
    ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ m) x ≤
      ((γ ^ m : ℝ≥0) : ℝ≥0∞) * (V x : ℝ≥0∞) + (B / (1 - γ) : ℝ≥0) := by
  intro x
  simpa [ENNReal.coe_pow] using lintegral_pow_drift_le hV hγ hD m x

/-! ### Hairer–Mattingly one-step contraction -/

/-- Explicit Hairer–Mattingly parameters `(β, r)` with `0 < β` and `0 < r < 1`. -/
structure HMParams (γ B R α : ℝ) where
  /-- Weight parameter `β > 0`. -/
  β : ℝ
  /-- Contraction factor `r ∈ (0, 1)`. -/
  r : ℝ
  β_pos : 0 < β
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1
  /-- Small-set contraction inequality. -/
  small_bound : ∀ u : ℝ, 0 ≤ u → 2 * (1 - α) + 2 * β * B + β * γ * u ≤ r * (2 + β * u)
  /-- Drift contraction inequality outside the small set (`u ≥ R`). -/
  large_bound : ∀ u : ℝ, R ≤ u → 2 + 2 * β * B + β * γ * u ≤ r * (2 + β * u)

/-- Existence of explicit Hairer–Mattingly contraction parameters whenever `0 ≤ γ < 1`,
`0 ≤ B`, `0 < α ≤ 1`, and `2 * B < (1 - γ) * R`. -/
theorem exists_hmParams {γ B R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB0 : 0 ≤ B)
    (hα0 : 0 < α) (_hα1 : α ≤ 1) (hR : 2 * B < (1 - γ) * R) :
    Nonempty (HMParams γ B R α) := by
  have hRpos : 0 < R := by
    by_contra hle
    have : (1 - γ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hle)
    linarith
  by_cases hBpos : 0 < B
  · let α₀ : ℝ := α / 2
    have hα₀_pos : 0 < α₀ := half_pos hα0
    let β : ℝ := α₀ / B
    have hβ_pos : 0 < β := div_pos hα₀_pos hBpos
    let δ : ℝ := (1 - γ) * R - 2 * B
    have hδ_pos : 0 < δ := by linarith
    let ε : ℝ := min ((1 - γ) / 2) (α₀ * δ / (2 * B + α₀ * R))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (mul_pos hα₀_pos hδ_pos) (by positivity))
    let γ₁ : ℝ := 1 - ε
    have hγ₁_gt : γ < γ₁ := by
      have : ε ≤ (1 - γ) / 2 := min_le_left _ _
      linarith
    have hγ₁_lt : γ₁ < 1 := by linarith
    let r : ℝ := max (1 - α₀) γ₁
    have hr_lt : r < 1 := max_lt (by linarith) hγ₁_lt
    have hr_nonneg : 0 ≤ r := le_trans (by linarith) (le_max_right _ _)
    have hβB : β * B = α₀ := div_mul_cancel₀ α₀ hBpos.ne'
    have hε_le : (2 * B + α₀ * R) * ε ≤ α₀ * δ := by
      have h1 : ε ≤ α₀ * δ / (2 * B + α₀ * R) := min_le_right _ _
      have hd : 0 < 2 * B + α₀ * R := by positivity
      calc (2 * B + α₀ * R) * ε
          ≤ (2 * B + α₀ * R) * (α₀ * δ / (2 * B + α₀ * R)) :=
            mul_le_mul_of_nonneg_left h1 hd.le
        _ = α₀ * δ := mul_div_cancel₀ _ hd.ne'
    refine ⟨⟨β, r, hβ_pos, hr_nonneg, hr_lt, ?_, ?_⟩⟩
    · intro u hu
      have h1 : 1 - α₀ ≤ r := le_max_left _ _
      have h2 : γ ≤ r := hγ₁_gt.le.trans (le_max_right _ _)
      have hα_eq : 1 - α + α₀ = 1 - α₀ := by dsimp [α₀]; ring
      nlinarith [mul_nonneg hβ_pos.le hu]
    · intro u hu
      have h1 : γ₁ ≤ r := le_max_right _ _
      have hkey : 2 * (1 - γ₁) + 2 * α₀ ≤ β * (γ₁ - γ) * R := by
        rw [show 1 - γ₁ = ε by dsimp [γ₁]; ring]
        have hsub : γ₁ - γ = (1 - γ) - ε := by dsimp [γ₁]; ring
        rw [hsub]
        have hmul : 2 * B * ε + 2 * α₀ * B ≤ α₀ * ((1 - γ) - ε) * R := by
          dsimp [δ] at hε_le
          linarith
        have hdiv : (2 * ε + 2 * α₀) * B ≤ (α₀ * ((1 - γ) - ε) * R) := by linarith
        dsimp [β]
        calc 2 * ε + 2 * α₀ = (2 * ε + 2 * α₀) * B / B := (mul_div_cancel_right₀ _ hBpos.ne').symm
          _ ≤ α₀ * ((1 - γ) - ε) * R / B := div_le_div_of_nonneg_right hdiv hBpos.le
          _ = α₀ / B * ((1 - γ) - ε) * R := by ring
      have hstep : 2 + 2 * β * B + β * γ * u ≤ γ₁ * (2 + β * u) := by
        have hpos_coef : 0 ≤ β * (γ₁ - γ) := mul_nonneg hβ_pos.le (by linarith)
        have hmono : β * (γ₁ - γ) * R ≤ β * (γ₁ - γ) * u :=
          mul_le_mul_of_nonneg_left hu hpos_coef
        nlinarith [hβB]
      nlinarith [mul_nonneg hβ_pos.le (le_trans hRpos.le hu)]
  · have hBzero : B = 0 := le_antisymm (not_lt.mp hBpos) hB0
    subst hBzero
    let β : ℝ := 1
    let ε : ℝ := min ((1 - γ) / 2) ((1 - γ) * R / (2 + R))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    let γ₁ : ℝ := 1 - ε
    have hγ₁_gt : γ < γ₁ := by have : ε ≤ (1 - γ) / 2 := min_le_left _ _; linarith
    have hγ₁_lt : γ₁ < 1 := by linarith
    let r : ℝ := max (1 - α) γ₁
    have hr_lt : r < 1 := max_lt (by linarith) hγ₁_lt
    have hr_nonneg : 0 ≤ r := le_trans (by linarith) (le_max_right _ _)
    have hε_le : (2 + R) * ε ≤ (1 - γ) * R := by
      have h1 : ε ≤ (1 - γ) * R / (2 + R) := min_le_right _ _
      calc (2 + R) * ε ≤ (2 + R) * ((1 - γ) * R / (2 + R)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 - γ) * R := mul_div_cancel₀ _ (by linarith)
    refine ⟨⟨β, r, zero_lt_one, hr_nonneg, hr_lt, ?_, ?_⟩⟩
    · intro u hu
      have h1 : 1 - α ≤ r := le_max_left _ _
      have h2 : γ ≤ r := hγ₁_gt.le.trans (le_max_right _ _)
      dsimp [β]
      nlinarith
    · intro u hu
      have h1 : γ₁ ≤ r := le_max_right _ _
      have hstep : 2 + γ * u ≤ γ₁ * (2 + u) := by
        dsimp [γ₁] at *
        have hkey : 2 * ε ≤ ((1 - γ) - ε) * R := by linarith
        nlinarith
      dsimp [β]
      nlinarith [le_trans hRpos.le hu]

/-- Pointwise Hairer–Mattingly contraction for the Markov operator `x ↦ ∫ y, φ y ∂K x`. -/
theorem hm_pointwise_contraction [Nonempty S] {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0}
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα1 : α ≤ 1)
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (p : HMParams (γ : ℝ) (B : ℝ) (R : ℝ) (α : ℝ))
    {φ : S → ℝ} (hφ : IsHMTest V p.β φ) :
    ∀ x y : S, |(∫ z, φ z ∂K x) - (∫ z, φ z ∂K y)| ≤
      p.r * (2 + p.β * (V x : ℝ) + p.β * (V y : ℝ)) := by
  obtain ⟨c, hc⟩ := hφ.exists_shift_bound
  let ψ : S → ℝ := fun z ↦ φ z - c
  have hψm : Measurable ψ := hφ.1.sub measurable_const
  have hV_top (x : S) : ∫⁻ z, (V z : ℝ≥0∞) ∂K x ≠ ∞ :=
    ((hD x).trans_lt (by finiteness)).ne
  have hV_int (x : S) : Integrable (fun z ↦ (V z : ℝ)) (K x) :=
    ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ (V z).coe_nonneg)]
      simpa [ENNReal.ofReal_coe_nnreal] using (hV_top x).lt_top⟩
  have hψ_int (x : S) : Integrable ψ (K x) :=
    integrable_of_bound_one_add_mul hV (β := p.β) (C := 1) hψm
      (fun z ↦ by simpa [ψ] using hc z) (hV_top x)
  have hφ_int (x : S) : Integrable φ (K x) :=
    ((hψ_int x).add (integrable_const c)).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _)
  have hshift (x y : S) : (∫ z, φ z ∂K x) - (∫ z, φ z ∂K y) =
      (∫ z, ψ z ∂K x) - (∫ z, ψ z ∂K y) := by
    change _ = (∫ z, (φ z - c) ∂K x) - (∫ z, (φ z - c) ∂K y)
    rw [integral_sub (hφ_int x) (integrable_const c),
      integral_sub (hφ_int y) (integrable_const c)]
    simp [integral_const]
  have hVK (x : S) : ∫ z, (V z : ℝ) ∂K x ≤ (γ : ℝ) * (V x : ℝ) + (B : ℝ) := by
    rw [integral_coe_nnreal_eq_toReal hV]
    have hle := ENNReal.toReal_mono (by finiteness) (hD x)
    rw [ENNReal.toReal_add (by finiteness) ENNReal.coe_ne_top,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hle
    exact hle
  intro x y
  rw [hshift x y]
  by_cases hlarge : (R : ℝ) ≤ (V x : ℝ) + (V y : ℝ)
  · -- Case 1: drift dominates when V x + V y ≥ R.
    have hbd (w : S) : |∫ z, ψ z ∂K w| ≤ 1 + p.β * ((γ : ℝ) * (V w : ℝ) + (B : ℝ)) := by
      calc |∫ z, ψ z ∂K w|
          ≤ ∫ z, |ψ z| ∂K w := abs_integral_le_integral_abs
        _ ≤ ∫ z, (1 + p.β * (V z : ℝ)) ∂K w :=
            integral_mono (hψ_int w).abs ((integrable_const 1).add ((hV_int w).const_mul p.β))
              fun z ↦ hc z
        _ = 1 + p.β * ∫ z, (V z : ℝ) ∂K w := by
            rw [integral_add (integrable_const 1) ((hV_int w).const_mul p.β),
              integral_const_mul]
            simp [integral_const]
        _ ≤ 1 + p.β * ((γ : ℝ) * (V w : ℝ) + (B : ℝ)) := by
            nlinarith [hVK w, p.β_pos]
    calc |(∫ z, ψ z ∂K x) - (∫ z, ψ z ∂K y)|
        ≤ |∫ z, ψ z ∂K x| + |∫ z, ψ z ∂K y| := abs_sub _ _
      _ ≤ 2 + 2 * p.β * (B : ℝ) + p.β * (γ : ℝ) * ((V x : ℝ) + (V y : ℝ)) := by
          linarith [hbd x, hbd y]
      _ ≤ p.r * (2 + p.β * ((V x : ℝ) + (V y : ℝ))) := p.large_bound _ hlarge
      _ = p.r * (2 + p.β * (V x : ℝ) + p.β * (V y : ℝ)) := by ring
  · -- Case 2: minorization cancels α • ν when V x + V y < R.
    have hVx : V x ≤ R := by
      exact_mod_cast (by linarith [(V y).coe_nonneg] : (V x : ℝ) ≤ (R : ℝ))
    have hVy : V y ≤ R := by
      exact_mod_cast (by linarith [(V x).coe_nonneg] : (V y : ℝ) ≤ (R : ℝ))
    have hmx : (α : ℝ≥0∞) • ν ≤ K x := hminor x hVx
    have hmy : (α : ℝ≥0∞) • ν ≤ K y := hminor y hVy
    -- Decompose K w = (α : ℝ≥0∞) • ν + (K w - (α : ℝ≥0∞) • ν).
    let μr (w : S) : Measure S := K w - (α : ℝ≥0∞) • ν
    have hdecomp (w : S) (hmw : (α : ℝ≥0∞) • ν ≤ K w) : K w = (α : ℝ≥0∞) • ν + μr w := by
      have : IsFiniteMeasure ((α : ℝ≥0∞) • ν) := ⟨by simp [Measure.smul_apply]⟩
      rw [add_comm]
      exact (Measure.sub_add_cancel_of_le hmw).symm
    have hα_top : (α : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hμr_univ (w : S) (hmw : (α : ℝ≥0∞) • ν ≤ K w) :
        μr w univ = 1 - (α : ℝ≥0∞) := by
      have h1 : ((α : ℝ≥0∞) • ν + μr w) univ = 1 := by
        rw [← hdecomp w hmw]; exact measure_univ
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
      have := congrArg (· - (α : ℝ≥0∞)) h1
      simpa [ENNReal.add_sub_cancel_left hα_top] using this
    have hα_le : (α : ℝ≥0∞) ≤ 1 := by exact_mod_cast hα1
    have hμr_real (w : S) (hmw : (α : ℝ≥0∞) • ν ≤ K w) :
        (μr w).real univ = 1 - (α : ℝ) := by
      rw [Measure.real, hμr_univ w hmw, ENNReal.toReal_sub_of_le hα_le ENNReal.one_ne_top]
      simp
    have hμr_fin (w : S) : IsFiniteMeasure (μr w) :=
      ⟨lt_of_le_of_lt (Measure.sub_le univ) (measure_lt_top (K w) univ)⟩
    have hν_int (w : S) (hmw : (α : ℝ≥0∞) • ν ≤ K w) : Integrable ψ ((α : ℝ≥0∞) • ν) :=
      (hψ_int w).mono_measure hmw
    have hμr_int (w : S) : Integrable ψ (μr w) :=
      (hψ_int w).mono_measure Measure.sub_le
    have hμr_V_int (w : S) : Integrable (fun z ↦ (V z : ℝ)) (μr w) :=
      (hV_int w).mono_measure Measure.sub_le
    have hsplit (w : S) (hmw : (α : ℝ≥0∞) • ν ≤ K w) :
        ∫ z, ψ z ∂K w = (∫ z, ψ z ∂((α : ℝ≥0∞) • ν)) + (∫ z, ψ z ∂μr w) := by
      conv_lhs => rw [hdecomp w hmw]
      exact integral_add_measure (hν_int w hmw) (hμr_int w)
    have hcancel : (∫ z, ψ z ∂K x) - (∫ z, ψ z ∂K y) =
        (∫ z, ψ z ∂μr x) - (∫ z, ψ z ∂μr y) := by
      rw [hsplit x hmx, hsplit y hmy]
      ring
    have hbd_r (w : S) (hmw : (α : ℝ≥0∞) • ν ≤ K w) :
        |∫ z, ψ z ∂μr w| ≤ (1 - (α : ℝ)) + p.β * ((γ : ℝ) * (V w : ℝ) + (B : ℝ)) := by
      have hV_le : ∫ z, (V z : ℝ) ∂μr w ≤ ∫ z, (V z : ℝ) ∂K w :=
        integral_mono_measure Measure.sub_le (ae_of_all _ fun z ↦ (V z).coe_nonneg) (hV_int w)
      calc |∫ z, ψ z ∂μr w|
          ≤ ∫ z, |ψ z| ∂μr w := abs_integral_le_integral_abs
        _ ≤ ∫ z, (1 + p.β * (V z : ℝ)) ∂μr w :=
            integral_mono (hμr_int w).abs ((integrable_const 1).add ((hμr_V_int w).const_mul p.β))
              fun z ↦ hc z
        _ = (μr w).real univ + p.β * ∫ z, (V z : ℝ) ∂μr w := by
            rw [integral_add (integrable_const 1) ((hμr_V_int w).const_mul p.β),
              integral_const_mul, integral_const, smul_eq_mul, mul_one]
        _ ≤ (1 - (α : ℝ)) + p.β * ((γ : ℝ) * (V w : ℝ) + (B : ℝ)) := by
            rw [hμr_real w hmw]
            nlinarith [hV_le, hVK w, p.β_pos]
    rw [hcancel]
    calc |(∫ z, ψ z ∂μr x) - (∫ z, ψ z ∂μr y)|
        ≤ |∫ z, ψ z ∂μr x| + |∫ z, ψ z ∂μr y| := abs_sub _ _
      _ ≤ 2 * (1 - (α : ℝ)) + 2 * p.β * (B : ℝ) + p.β * (γ : ℝ) * ((V x : ℝ) + (V y : ℝ)) := by
          linarith [hbd_r x hmx, hbd_r y hmy]
      _ ≤ p.r * (2 + p.β * ((V x : ℝ) + (V y : ℝ))) :=
          p.small_bound _ (add_nonneg (V x).coe_nonneg (V y).coe_nonneg)
      _ = p.r * (2 + p.β * (V x : ℝ) + p.β * (V y : ℝ)) := by ring

/-- **Hairer–Mattingly one-step contraction of `hairerMattinglyDist`**
([hairer2011], Theorem 1.3). -/
theorem hairerMattinglyDist_comp_le [Nonempty S] {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0}
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα1 : α ≤ 1)
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (p : HMParams (γ : ℝ) (B : ℝ) (R : ℝ) (α : ℝ))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁V : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₁ ≠ ∞) (hμ₂V : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₂ ≠ ∞) :
    hairerMattinglyDist V p.β (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≤
      p.r * hairerMattinglyDist V p.β μ₁ μ₂ := by
  by_cases hr0 : p.r = 0
  · refine csSup_le ⟨0, fun _ ↦ 0, ⟨measurable_const, fun x y ↦ by
      simp only [sub_self, abs_zero]; have := p.β_pos.le; positivity⟩, by simp⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hconst : ∀ x y : S, ∫ z, φ z ∂K x = ∫ z, φ z ∂K y := fun x y ↦ by
      have h := hm_pointwise_contraction hV hD hα1 hminor p hφ x y
      rw [hr0, zero_mul] at h
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
    let x₀ := Classical.arbitrary S
    have hKμ_top (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        ∫⁻ y, (V y : ℝ≥0∞) ∂(K ∘ₘ μ) ≠ ∞ :=
      ((lintegral_comp_drift hV hD μ).trans_lt (by finiteness)).ne
    have hφ_int (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        Integrable φ (K ∘ₘ μ) := by
      obtain ⟨c, hc⟩ := hφ.exists_shift_bound
      have hψ := integrable_of_bound_one_add_mul hV (β := p.β) (C := 1)
        (hφ.1.sub measurable_const) (fun z ↦ by simpa using hc z) (hKμ_top μ hμV)
      exact (hψ.add (integrable_const c)).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _)
    have heq (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        ∫ z, φ z ∂(K ∘ₘ μ) = ∫ z, φ z ∂K x₀ := by
      have hcomp_eq : (K ∘ₖ Kernel.const S μ) x₀ = K ∘ₘ μ := by
        rw [Kernel.comp_apply, Kernel.const_apply]
      rw [← hcomp_eq, Kernel.integral_comp (by rw [hcomp_eq]; exact hφ_int μ hμV)]
      simp only [Kernel.const_apply]
      have : (fun x ↦ ∫ z, φ z ∂K x) = fun _ ↦ ∫ z, φ z ∂K x₀ := funext fun x ↦ hconst x x₀
      simp [this, integral_const]
    rw [heq μ₁ hμ₁V, heq μ₂ hμ₂V, sub_self, hr0, zero_mul]
  · have hr_pos : 0 < p.r := lt_of_le_of_ne p.r_nonneg (Ne.symm hr0)
    refine csSup_le ⟨0, fun _ ↦ 0, ⟨measurable_const, fun x y ↦ by
      simp only [sub_self, abs_zero]; have := p.β_pos.le; positivity⟩, by simp⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    let Kφ : S → ℝ := fun x ↦ ∫ z, φ z ∂K x
    have hKφ_meas : Measurable Kφ := hφ.1.stronglyMeasurable.integral_kernel.measurable
    have hKφ_test : IsHMTest V p.β (fun x ↦ p.r⁻¹ * Kφ x) := by
      refine ⟨hKφ_meas.const_mul _, fun x y ↦ ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      calc p.r⁻¹ * |Kφ x - Kφ y|
          ≤ p.r⁻¹ * (p.r * (2 + p.β * (V x : ℝ) + p.β * (V y : ℝ))) :=
            mul_le_mul_of_nonneg_left (hm_pointwise_contraction hV hD hα1 hminor p hφ x y)
              (inv_nonneg.mpr hr_pos.le)
        _ = 2 + p.β * (V x : ℝ) + p.β * (V y : ℝ) := by field_simp
    have hKμ_top (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        ∫⁻ y, (V y : ℝ≥0∞) ∂(K ∘ₘ μ) ≠ ∞ :=
      ((lintegral_comp_drift hV hD μ).trans_lt (by finiteness)).ne
    have hφ_int (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        Integrable φ (K ∘ₘ μ) := by
      obtain ⟨c, hc⟩ := hφ.exists_shift_bound
      have hψ := integrable_of_bound_one_add_mul hV (β := p.β) (C := 1)
        (hφ.1.sub measurable_const) (fun z ↦ by simpa using hc z) (hKμ_top μ hμV)
      exact (hψ.add (integrable_const c)).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _)
    have hbind (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        ∫ z, φ z ∂(K ∘ₘ μ) = ∫ x, Kφ x ∂μ := by
      let x₀ := Classical.arbitrary S
      have hcomp_eq : (K ∘ₖ Kernel.const S μ) x₀ = K ∘ₘ μ := by
        rw [Kernel.comp_apply, Kernel.const_apply]
      rw [← hcomp_eq]
      exact Kernel.integral_comp (by rw [hcomp_eq]; exact hφ_int μ hμV)
    rw [hbind μ₁ hμ₁V, hbind μ₂ hμ₂V]
    have hscale := le_csSup (hairerMattinglyDist_bddAbove hV p.β_pos.le hμ₁V hμ₂V)
      ⟨fun x ↦ p.r⁻¹ * Kφ x, hKφ_test, rfl⟩
    simp only [integral_const_mul, ← mul_sub] at hscale
    have := mul_le_mul_of_nonneg_left hscale hr_pos.le
    calc (∫ x, Kφ x ∂μ₁) - ∫ x, Kφ x ∂μ₂
        = p.r * (p.r⁻¹ * ((∫ x, Kφ x ∂μ₁) - ∫ x, Kφ x ∂μ₂)) := by field_simp
      _ ≤ p.r * hairerMattinglyDist V p.β μ₁ μ₂ := this

/-- Iterated Hairer–Mattingly contraction for `K ^ n`. -/
theorem hairerMattinglyDist_pow_le [Nonempty S] {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0}
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα1 : α ≤ 1)
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (p : HMParams (γ : ℝ) (B : ℝ) (R : ℝ) (α : ℝ))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁V : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₁ ≠ ∞) (hμ₂V : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₂ ≠ ∞) (n : ℕ) :
    hairerMattinglyDist V p.β ((K ^ n : Kernel S S) ∘ₘ μ₁) ((K ^ n : Kernel S S) ∘ₘ μ₂) ≤
      p.r ^ n * hairerMattinglyDist V p.β μ₁ μ₂ := by
  have htop (μ : Measure S) [IsProbabilityMeasure μ] (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞)
      (k : ℕ) : ∫⁻ x, (V x : ℝ≥0∞) ∂((K ^ k : Kernel S S) ∘ₘ μ) ≠ ∞ := by
    induction k with
    | zero =>
      rw [pow_zero]
      change ∫⁻ x, (V x : ℝ≥0∞) ∂((Kernel.id : Kernel S S) ∘ₘ μ) ≠ ∞
      rwa [show (Kernel.id : Kernel S S) ∘ₘ μ = μ from Measure.id_comp]
    | succ k ih =>
      rw [pow_succ']
      change ∫⁻ x, (V x : ℝ≥0∞) ∂((K ∘ₖ (K ^ k)) ∘ₘ μ) ≠ ∞
      rw [← Measure.comp_assoc]
      exact ((lintegral_comp_drift hV hD _).trans_lt (by finiteness)).ne
  induction n with
  | zero =>
    rw [pow_zero]
    change hairerMattinglyDist V p.β ((Kernel.id : Kernel S S) ∘ₘ μ₁)
      ((Kernel.id : Kernel S S) ∘ₘ μ₂) ≤ _
    rw [show (Kernel.id : Kernel S S) ∘ₘ μ₁ = μ₁ from Measure.id_comp,
      show (Kernel.id : Kernel S S) ∘ₘ μ₂ = μ₂ from Measure.id_comp]
    simp
  | succ n ih =>
    rw [pow_succ']
    change hairerMattinglyDist V p.β ((K ∘ₖ (K ^ n)) ∘ₘ μ₁) ((K ∘ₖ (K ^ n)) ∘ₘ μ₂) ≤ _
    rw [← Measure.comp_assoc, ← Measure.comp_assoc]
    calc hairerMattinglyDist V p.β (K ∘ₘ ((K ^ n : Kernel S S) ∘ₘ μ₁))
          (K ∘ₘ ((K ^ n : Kernel S S) ∘ₘ μ₂))
        ≤ p.r * hairerMattinglyDist V p.β ((K ^ n : Kernel S S) ∘ₘ μ₁)
            ((K ^ n : Kernel S S) ∘ₘ μ₂) :=
          hairerMattinglyDist_comp_le hV hD hα1 hminor p (htop μ₁ hμ₁V n) (htop μ₂ hμ₂V n)
      _ ≤ p.r * (p.r ^ n * hairerMattinglyDist V p.β μ₁ μ₂) :=
          mul_le_mul_of_nonneg_left ih p.r_nonneg
      _ = p.r ^ (n + 1) * hairerMattinglyDist V p.β μ₁ μ₂ := by ring

/-! ### Total-variation completeness of probability measures via `L¹(λ)` -/

/-- The `L¹` norm of the difference of two Radon–Nikodym densities is at most twice the
supremum of setwise total variation differences. -/
private lemma l1_rnDeriv_sub_le_two_mul {μ ν lam : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) {ε : ℝ} (_hε : 0 ≤ ε)
    (htv : ∀ A : Set S, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) :
    ∫ x, |(μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal| ∂lam ≤ 2 * ε := by
  let f : S → ℝ := fun x ↦ (μ.rnDeriv lam x).toReal
  let g : S → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ lam).ennreal_toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν lam).ennreal_toReal
  have hf_int : Integrable f lam := integrable_toReal_rnDeriv' μ lam
  have hg_int : Integrable g lam := integrable_toReal_rnDeriv' ν lam
  have hset (A : Set S) (hA : MeasurableSet A) :
      ∫ x in A, (f x - g x) ∂lam = μ.real A - ν.real A := by
    rw [integral_sub hf_int.integrableOn hg_int.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hμ A, Measure.setIntegral_toReal_rnDeriv hν A]
  let P : Set S := {x : S | g x ≤ f x}
  have hP : MeasurableSet P := measurableSet_le hg_meas hf_meas
  have hsplit : ∫ x, |f x - g x| ∂lam =
      (∫ x in P, (f x - g x) ∂lam) + (∫ x in Pᶜ, (g x - f x) ∂lam) := by
    have hint_abs : Integrable (fun x ↦ |f x - g x|) lam := (hf_int.sub hg_int).norm
    rw [← integral_add_compl hP hint_abs]
    congr 1
    · exact setIntegral_congr_fun hP fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr hx)
    · exact setIntegral_congr_fun hP.compl fun x hx ↦ by
        have hlt : f x < g x := lt_of_not_ge (show ¬ g x ≤ f x from hx)
        rw [abs_of_neg (sub_neg.mpr hlt)]; ring
  rw [hsplit, hset P hP,
    show ∫ x in Pᶜ, (g x - f x) ∂lam = -(∫ x in Pᶜ, (f x - g x) ∂lam) by
      rw [← integral_neg]; exact setIntegral_congr_fun hP.compl fun x _ ↦ by ring,
    hset Pᶜ hP.compl]
  have h1 := (abs_le.mp (htv P hP)).2
  have h2 := (abs_le.mp (htv Pᶜ hP.compl)).1
  linarith

/-- Any sequence of probability measures that is geometrically Cauchy in setwise total variation
converges uniformly in setwise total variation to a probability measure `π`. -/
theorem exists_probabilityMeasure_of_tv_cauchy (μ : ℕ → Measure S)
    [∀ n, IsProbabilityMeasure (μ n)] {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcauchy : ∀ n m : ℕ, n ≤ m → ∀ A : Set S, MeasurableSet A →
      |(μ n).real A - (μ m).real A| ≤ C * r ^ n) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧
      ∀ n : ℕ, ∀ A : Set S, MeasurableSet A →
        |(μ n).real A - π.real A| ≤ 2 * C * r ^ n := by
  let lam : Measure S := Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • μ n)
  have : IsProbabilityMeasure lam := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (n : ℕ) : (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • μ n) univ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      simp [ENNReal.inv_pow]
    simp_rw [hterm]
    have hsum : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) =
        (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
      simp_rw [pow_succ']
      exact ENNReal.tsum_mul_left
    rw [hsum, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.add_sub_cancel_right (a := (2 : ℝ≥0∞)⁻¹) (b := 2⁻¹) (by simp)]
      simp [ENNReal.inv_two_add_inv_two]
    rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hμ_ac (n : ℕ) : μ n ≪ lam := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hlamA ↦ ?_
    have hle : (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • μ n) A ≤ lam A := by
      rw [Measure.sum_apply _ hA]
      exact ENNReal.le_tsum (f := fun i : ℕ ↦ (((2 : ℝ≥0∞) ^ (i + 1))⁻¹ • μ i) A) n
    have h0 : (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • μ n) A = 0 := le_antisymm (hle.trans_eq hlamA) zero_le
    simp only [Measure.smul_apply, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with hc | hz
    · simp at hc
    · exact hz
  let fn (n : ℕ) : S → ℝ := fun x ↦ ((μ n).rnDeriv lam x).toReal
  have hfn_int (n : ℕ) : Integrable (fn n) lam := integrable_toReal_rnDeriv' (μ n) lam
  let F (n : ℕ) : Lp ℝ 1 lam := (hfn_int n).toL1 (fn n)
  have hF_dist (n m : ℕ) (hnm : n ≤ m) : ‖F n - F m‖ ≤ 2 * C * r ^ n := by
    rw [show ‖F n - F m‖ = ∫ x, |fn n x - fn m x| ∂lam from by
      have hsub := L1.norm_eq_integral_norm (F n - F m)
      rw [hsub]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F n) (F m), (hfn_int n).coeFn_toL1, (hfn_int m).coeFn_toL1]
        with x hxs hxn hxm
      change ‖((F n - F m : Lp ℝ 1 lam) : S → ℝ) x‖ = |fn n x - fn m x|
      rw [hxs, Pi.sub_apply, hxn, hxm, Real.norm_eq_abs]]
    have h := l1_rnDeriv_sub_le_two_mul (hμ_ac n) (hμ_ac m) (mul_nonneg hC (pow_nonneg hr0 n))
      (hcauchy n m hnm)
    linarith
  have hF_cauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ 2 * C * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * C)
    obtain ⟨N, hN⟩ := (ht.eventually (eventually_lt_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · exact (hF_dist m n hmn).trans_lt (hN m hm)
    · rw [norm_sub_rev]
      exact (hF_dist n m hnm).trans_lt (hN n hn)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  let g : S → ℝ := fun x ↦ max 0 (G x)
  have hG_int : Integrable (G : S → ℝ) lam := L1.integrable_coeFn G
  have hg_int : Integrable g lam := (integrable_const 0).sup hG_int
  have hfn_tendsto_g : Tendsto (fun n ↦ ∫ x, |fn n x - g x| ∂lam) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∫ x, |fn n x - G x| ∂lam) atTop (𝓝 0) := by
      have heq (n : ℕ) : ∫ x, |fn n x - G x| ∂lam = ‖F n - G‖ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (F n) G, (hfn_int n).coeFn_toL1] with x hxs hxn
        change |fn n x - G x| = ‖((F n - G : Lp ℝ 1 lam) : S → ℝ) x‖
        rw [hxs, Pi.sub_apply, hxn, Real.norm_eq_abs]
      simp_rw [heq]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hG
    have hG_nonneg : ∀ᵐ x ∂lam, 0 ≤ G x := by
      have h0 : ∫ x, max 0 (-(G x)) ∂lam = 0 := by
        have hle (n : ℕ) : ∫ x, max 0 (-(G x)) ∂lam ≤ ∫ x, |fn n x - G x| ∂lam :=
          integral_mono ((integrable_const 0).sup hG_int.neg) ((hfn_int n).sub hG_int).abs
            fun x ↦ by
              have hnn : 0 ≤ fn n x := ENNReal.toReal_nonneg
              refine max_le (abs_nonneg _) ?_
              have habs := le_abs_self (fn n x - G x)
              linarith
        exact le_antisymm (ge_of_tendsto h1 (Eventually.of_forall hle))
          (integral_nonneg fun x ↦ le_max_left _ _)
      have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ le_max_left _ _)
        ((integrable_const 0).sup hG_int.neg)).mp h0
      filter_upwards [hae] with x hx
      have : -(G x) ≤ 0 := le_of_le_of_eq (le_max_right _ _) hx
      linarith
    have hge : ∀ᵐ x ∂lam, g x = G x := hG_nonneg.mono fun x hx ↦ max_eq_right hx
    refine h1.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [hge] with x hx
    rw [hx]
  let π : Measure S := lam.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hπ_real (A : Set S) (hA : MeasurableSet A) : π.real A = ∫ x in A, g x ∂lam := by
    rw [Measure.real, withDensity_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ le_max_left _ _)
      hg_int.aestronglyMeasurable.restrict).symm
  have hπ_tv (n : ℕ) (A : Set S) (hA : MeasurableSet A) :
      |(μ n).real A - π.real A| ≤ ∫ x, |fn n x - g x| ∂lam := by
    rw [← Measure.setIntegral_toReal_rnDeriv (hμ_ac n) A, hπ_real A hA,
      ← integral_sub (hfn_int n).integrableOn hg_int.integrableOn]
    calc |∫ x in A, (fn n x - g x) ∂lam|
        ≤ ∫ x in A, |fn n x - g x| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ x, |fn n x - g x| ∂lam :=
          setIntegral_le_integral ((hfn_int n).sub hg_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hπ_prob : IsProbabilityMeasure π := by
    constructor
    have hlt : π univ < ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ le_max_left _ _)).mp
        hg_int.hasFiniteIntegral
    have hlim : Tendsto (fun n ↦ (μ n).real univ) atTop (𝓝 (π.real univ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using hπ_tv n univ MeasurableSet.univ) hfn_tendsto_g
    have h1 : π.real univ = 1 := tendsto_nhds_unique hlim (by simp)
    rw [Measure.real] at h1
    exact (ENNReal.toReal_eq_one_iff (π univ)).mp h1
  have hrate (n : ℕ) (A : Set S) (hA : MeasurableSet A) :
      |(μ n).real A - π.real A| ≤ 2 * C * r ^ n := by
    have hlim : Tendsto (fun m ↦ |(μ n).real A - (μ m).real A|) atTop
        (𝓝 |(μ n).real A - π.real A|) := by
      refine Tendsto.abs (tendsto_const_nhds.sub ?_)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa [Real.norm_eq_abs, abs_sub_comm] using hπ_tv m A hA) hfn_tendsto_g
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hcauchy n m hm A hA).trans (by nlinarith [pow_nonneg hr0 n])
  exact ⟨π, hπ_prob, hrate⟩

/-! ### Main general-state existence and uniqueness theorems (`4.07`) -/

/-- **General-state non-Feller invariant probability existence, moment bound, and uniqueness**
([hairer2011], Theorem 1.3; [meyntweedie2009], Theorem 15.0.1).

On an arbitrary measurable space `(S, 𝒮)` — with no topology, Feller continuity, compactness,
or countably generated σ-algebra assumed — if `K` satisfies a geometric Foster–Lyapunov drift
`∫⁻ V d(K x) ≤ γ * V x + B` (`γ < 1`) and a minorization `α • ν ≤ K x` on `{x | V x ≤ R}`
with `2 * B < (1 - γ) * R`, then:
1. `K` admits an invariant probability measure `π`,
2. `π` has finite `V`-moment `∫⁻ V dπ ≤ B / (1 - γ)`,
3. `π` is **globally unique** among *all* invariant probability measures (with no moment
   assumption on competing measures), and
4. for every `x : S`, `n : ℕ`, and measurable `A`, `|(K ^ n) x A - π A| ≤ C * (1 + V x) * r ^ n`
   for explicit constants `C ≥ 0` and `r ∈ [0, 1)`. -/
@[main_result, cite hairer2011 "Theorem 1.3" (relation := generalizes)]
theorem exists_unique_invariant_of_drift_minorization [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (B : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      ∃ p : HMParams (γ : ℝ) (B : ℝ) (R : ℝ) (α : ℝ),
        ∀ x : S, ∀ n : ℕ,
          hairerMattinglyDist V p.β ((K ^ n) x) π ≤
            p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))) := by
  obtain ⟨p⟩ := exists_hmParams γ.coe_nonneg (by exact_mod_cast hγ) B.coe_nonneg
    (by exact_mod_cast hα0) (by exact_mod_cast hα1) hR
  let x₀ := Classical.arbitrary S
  let μ (n : ℕ) : Measure S := (K ^ n) x₀
  let M : ℝ≥0 := V x₀ + B / (1 - γ)
  have hμV (n : ℕ) : ∫⁻ y, (V y : ℝ≥0∞) ∂μ n ≤ M := lintegral_pow_drift_le_const hV hγ hD n x₀
  have hμV_top (n : ℕ) : ∫⁻ y, (V y : ℝ≥0∞) ∂μ n ≠ ∞ :=
    ((hμV n).trans_lt ENNReal.coe_lt_top).ne
  let C₀ : ℝ := 2 + 2 * p.β * (M : ℝ)
  have hC₀_nonneg : 0 ≤ C₀ := by have := p.β_pos.le; positivity
  have hcauchy : ∀ n m : ℕ, n ≤ m → ∀ A : Set S, MeasurableSet A →
      |(μ n).real A - (μ m).real A| ≤ C₀ * p.r ^ n := by
    intro n m hnm A hA
    have hcomp : μ m = (K ^ n) ∘ₘ μ (m - n) := by
      have hm : m = n + (m - n) := (Nat.add_sub_cancel' hnm).symm
      change (K ^ m) x₀ = _
      conv_lhs => rw [hm, pow_add]
      rw [Kernel.comp_apply]
    have hcomp_n : μ n = (K ^ n) ∘ₘ Measure.dirac x₀ := (comp_dirac_eq (K ^ n) x₀).symm
    have htv := abs_measureReal_sub_le_hairerMattinglyDist hV p.β_pos.le
      (hμV_top n) (hμV_top m) hA
    refine htv.trans ?_
    conv_lhs => rw [hcomp_n, hcomp]
    have hdirV : ∫⁻ y, (V y : ℝ≥0∞) ∂Measure.dirac x₀ ≠ ∞ := by
      rw [lintegral_dirac' _ hV.coe_nnreal_ennreal]; exact ENNReal.coe_ne_top
    have hcontr := hairerMattinglyDist_pow_le hV hD hα1 hminor p hdirV (hμV_top (m - n)) n
    refine hcontr.trans ?_
    have hmom := hairerMattinglyDist_le_moment hV p.β_pos.le hdirV (hμV_top (m - n))
    have h1 : ∫ y, (V y : ℝ) ∂Measure.dirac x₀ ≤ (M : ℝ) := by
      rw [integral_dirac' _ _ hV.coe_nnreal_real.stronglyMeasurable]
      exact_mod_cast (le_add_right (le_refl (V x₀)) : V x₀ ≤ M)
    have h2 : ∫ y, (V y : ℝ) ∂μ (m - n) ≤ (M : ℝ) := by
      rw [integral_coe_nnreal_eq_toReal hV]
      exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top (hμV (m - n))
    have hd_le : hairerMattinglyDist V p.β (Measure.dirac x₀) (μ (m - n)) ≤ C₀ := by
      dsimp [C₀]; nlinarith [hmom, h1, h2, p.β_pos]
    calc p.r ^ n * hairerMattinglyDist V p.β (Measure.dirac x₀) (μ (m - n))
        ≤ p.r ^ n * C₀ := mul_le_mul_of_nonneg_left hd_le (pow_nonneg p.r_nonneg n)
      _ = C₀ * p.r ^ n := by ring
  obtain ⟨π, hπ_prob, hπ_tv⟩ := exists_probabilityMeasure_of_tv_cauchy μ hC₀_nonneg
    p.r_nonneg p.r_lt_one hcauchy
  have : IsProbabilityMeasure π := hπ_prob
  -- 1. Invariance of π: |((K ∘ₘ π).real A) - π.real A| → 0.
  have hπ_inv : K.Invariant π := by
    rw [Invariant]
    ext A hA
    have hlim_zero : Tendsto (fun n : ℕ ↦ 4 * C₀ * p.r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one p.r_nonneg p.r_lt_one).const_mul (4 * C₀)
    have hle (n : ℕ) : |(K ∘ₘ π).real A - π.real A| ≤ 4 * C₀ * p.r ^ n := by
      have hpush : (K ∘ₘ μ n).real A = (μ (n + 1)).real A := by
        congr 1
        have heq : (K ^ (n + 1)) x₀ = (K ∘ₖ (K ^ n)) x₀ := by
          rw [pow_succ']
          rfl
        rw [show μ (n + 1) = (K ^ (n + 1)) x₀ from rfl, heq, Kernel.comp_apply]
      have h1 : |(K ∘ₘ π).real A - (K ∘ₘ μ n).real A| ≤ 2 * C₀ * p.r ^ n := by
        have hrepr (ρ : Measure S) [IsProbabilityMeasure ρ] :
            (K ∘ₘ ρ).real A = ∫ x, (K x).real A ∂ρ := by
          rw [Measure.real, Measure.bind_apply hA K.aemeasurable,
            integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ measureReal_nonneg)
              ((Kernel.measurable_coe K hA).ennreal_toReal.aestronglyMeasurable)]
          congr 1
          refine lintegral_congr fun x ↦ ?_
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hφ_hm : IsHMTest V p.β (fun x ↦ (K x).real A) := by
          refine ⟨(Kernel.measurable_coe K hA).ennreal_toReal, fun x y ↦ ?_⟩
          have hx : 0 ≤ (K x).real A ∧ (K x).real A ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
          have hy : 0 ≤ (K y).real A ∧ (K y).real A ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
          have hnn : 0 ≤ p.β * (V x : ℝ) + p.β * (V y : ℝ) := by
            have := p.β_pos.le; positivity
          rw [abs_le]; constructor <;> linarith
        -- Use simple TV transfer via Radon–Nikodym: K x A ∈ [0, 1].
        rw [hrepr π, hrepr (μ n)]
        let φ := fun x ↦ (K x).real A
        have hsup_le (ε : ℝ) (hε : ∀ B : Set S, MeasurableSet B → |π.real B - (μ n).real B| ≤ ε) :
            |∫ x, φ x ∂π - ∫ x, φ x ∂μ n| ≤ ε := by
          -- Layer-cake: φ x ∈ [0, 1], split into positive and negative parts.
          let lam : Measure S := (2 : ℝ≥0∞)⁻¹ • (π + μ n)
          have : IsProbabilityMeasure lam := isProbabilityMeasure_midpoint π (μ n)
          have hπ_ac : π ≪ lam := Measure.AbsolutelyContinuous.mk fun B _ h0 ↦ by
            simp only [lam, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at h0
            have := (mul_eq_zero.mp h0).resolve_left (by simp)
            exact le_antisymm ((le_self_add (b := μ n B)).trans_eq this) zero_le
          have hμ_ac : μ n ≪ lam := Measure.AbsolutelyContinuous.mk fun B _ h0 ↦ by
            simp only [lam, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at h0
            have hadd0 := (mul_eq_zero.mp h0).resolve_left (by simp)
            rw [add_comm] at hadd0
            exact le_antisymm ((le_self_add (b := π B)).trans_eq hadd0) zero_le
          let f := fun x ↦ (π.rnDeriv lam x).toReal
          let g := fun x ↦ ((μ n).rnDeriv lam x).toReal
          have hf : Integrable f lam := integrable_toReal_rnDeriv' π lam
          have hg : Integrable g lam := integrable_toReal_rnDeriv' (μ n) lam
          have hrew (ρ : Measure S) [IsFiniteMeasure ρ] (hρ : ρ ≪ lam) :
              ∫ x, φ x ∂ρ = ∫ x, φ x * (ρ.rnDeriv lam x).toReal ∂lam := by
            conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ lam hρ]
            rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ρ lam)
              (Measure.rnDeriv_lt_top ρ lam)]
            simp [smul_eq_mul, mul_comm]
          have hφ_aem : AEStronglyMeasurable φ lam :=
            (Kernel.measurable_coe K hA).ennreal_toReal.aestronglyMeasurable
          have hφ_bd : ∀ᵐ x ∂lam, ‖φ x‖ ≤ (1 : ℝ) :=
            ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
              exact measureReal_le_one
          have hφf_int : Integrable (fun x ↦ φ x * f x) lam := hf.bdd_mul hφ_aem hφ_bd
          have hφg_int : Integrable (fun x ↦ φ x * g x) lam := hg.bdd_mul hφ_aem hφ_bd
          have hφfg_int : Integrable (fun x ↦ φ x * (f x - g x)) lam :=
            (hf.sub hg).bdd_mul hφ_aem hφ_bd
          rw [hrew π hπ_ac, hrew (μ n) hμ_ac, ← integral_sub hφf_int hφg_int]
          have hdiff_eq : (fun x ↦ φ x * f x - φ x * g x) = fun x ↦ φ x * (f x - g x) := by
            ext x; ring
          rw [hdiff_eq]
          let P := {x : S | g x ≤ f x}
          have hP : MeasurableSet P :=
            measurableSet_le (Measure.measurable_rnDeriv _ _).ennreal_toReal
              (Measure.measurable_rnDeriv _ _).ennreal_toReal
          rw [← integral_add_compl hP hφfg_int]
          have hhi : (∫ x in P, φ x * (f x - g x) ∂lam) ≤ ∫ x in P, (f x - g x) ∂lam :=
            setIntegral_mono_on hφfg_int.integrableOn (hf.sub hg).integrableOn hP fun x hx ↦
              mul_le_of_le_one_left (sub_nonneg.mpr hx) measureReal_le_one
          have hlo : (∫ x in Pᶜ, (f x - g x) ∂lam) ≤ ∫ x in Pᶜ, φ x * (f x - g x) ∂lam :=
            setIntegral_mono_on (hf.sub hg).integrableOn hφfg_int.integrableOn hP.compl
              fun x hx ↦ by
                have hneg : f x - g x ≤ 0 :=
                  sub_nonpos.mpr (lt_of_not_ge (show ¬ g x ≤ f x from hx)).le
                have h1 : φ x ≤ 1 := measureReal_le_one
                nlinarith
          have hhi0 : 0 ≤ ∫ x in P, φ x * (f x - g x) ∂lam :=
            setIntegral_nonneg hP fun x hx ↦ mul_nonneg measureReal_nonneg (sub_nonneg.mpr hx)
          have hlo0 : ∫ x in Pᶜ, φ x * (f x - g x) ∂lam ≤ 0 :=
            setIntegral_nonpos hP.compl fun x hx ↦
              mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
                (sub_nonpos.mpr (lt_of_not_ge (show ¬ g x ≤ f x from hx)).le)
          have hIP : ∫ x in P, (f x - g x) ∂lam = π.real P - (μ n).real P := by
            rw [integral_sub hf.integrableOn hg.integrableOn,
              Measure.setIntegral_toReal_rnDeriv hπ_ac P,
              Measure.setIntegral_toReal_rnDeriv hμ_ac P]
          have hIPc : ∫ x in Pᶜ, (f x - g x) ∂lam = π.real Pᶜ - (μ n).real Pᶜ := by
            rw [integral_sub hf.integrableOn hg.integrableOn,
              Measure.setIntegral_toReal_rnDeriv hπ_ac Pᶜ,
              Measure.setIntegral_toReal_rnDeriv hμ_ac Pᶜ]
          rw [abs_le]
          constructor
          · linarith [(abs_le.mp (hε Pᶜ hP.compl)).1, hlo, hhi0, hIPc]
          · linarith [(abs_le.mp (hε P hP)).2, hhi, hlo0, hIP]
        exact hsup_le (2 * C₀ * p.r ^ n) fun B hB ↦ by
          rw [abs_sub_comm]; exact hπ_tv n B hB
      have h2 : |(μ (n + 1)).real A - π.real A| ≤ 2 * C₀ * p.r ^ (n + 1) := hπ_tv (n + 1) A hA
      have hpow : p.r ^ (n + 1) ≤ p.r ^ n := by
        rw [pow_succ]; nlinarith [pow_nonneg p.r_nonneg n, p.r_lt_one]
      calc |(K ∘ₘ π).real A - π.real A|
          ≤ |(K ∘ₘ π).real A - (K ∘ₘ μ n).real A| + |(K ∘ₘ μ n).real A - π.real A| := by
            simpa using abs_add_le ((K ∘ₘ π).real A - (K ∘ₘ μ n).real A)
              ((K ∘ₘ μ n).real A - π.real A)
        _ ≤ 2 * C₀ * p.r ^ n + 2 * C₀ * p.r ^ (n + 1) := by
          have h1' : |(K ∘ₘ π).real A - (μ (n + 1)).real A| ≤ 2 * C₀ * p.r ^ n := by
            simpa [hpush] using h1
          rw [hpush]
          exact add_le_add h1' h2
        _ ≤ 4 * C₀ * p.r ^ n := by nlinarith [hC₀_nonneg]
    have h0 : (K ∘ₘ π).real A = π.real A :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        (ge_of_tendsto hlim_zero (Eventually.of_forall hle)) (abs_nonneg _)))
    rw [Measure.real, Measure.real] at h0
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0
  -- 2. Finite V-moment of π by monotone truncation.
  have hπV : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) := by
    have htrunc (k : ℕ) : ∫⁻ x, min (V x : ℝ≥0∞) k ∂π ≤ (B / (1 - γ) : ℝ≥0) := by
      let φk : S → ℝ := fun x ↦ min (V x : ℝ) (k : ℝ)
      have hφk_meas : Measurable φk := hV.coe_nnreal_real.min measurable_const
      have hφk_bd (x : S) : 0 ≤ φk x ∧ φk x ≤ (k : ℝ) :=
        ⟨le_min (V x).coe_nonneg (Nat.cast_nonneg k), min_le_right _ _⟩
      have hlim_k : Tendsto (fun n ↦ ∫ x, φk x ∂μ n) atTop (𝓝 (∫ x, φk x ∂π)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hle (n : ℕ) : |∫ x, φk x ∂μ n - ∫ x, φk x ∂π| ≤ 2 * (k : ℝ) * (2 * C₀ * p.r ^ n) := by
          let lam : Measure S := (2 : ℝ≥0∞)⁻¹ • (μ n + π)
          have : IsProbabilityMeasure lam := isProbabilityMeasure_midpoint (μ n) π
          have hμ_ac : μ n ≪ lam := Measure.AbsolutelyContinuous.mk fun A _ h0 ↦ by
            simp only [lam, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at h0
            have := (mul_eq_zero.mp h0).resolve_left (by simp)
            exact le_antisymm ((le_self_add (b := π A)).trans_eq this) zero_le
          have hπ_ac : π ≪ lam := Measure.AbsolutelyContinuous.mk fun A _ h0 ↦ by
            simp only [lam, Measure.smul_apply, smul_eq_mul, Measure.add_apply] at h0
            have hadd0 := (mul_eq_zero.mp h0).resolve_left (by simp)
            rw [add_comm] at hadd0
            exact le_antisymm ((le_self_add (b := μ n A)).trans_eq hadd0) zero_le
          let f := fun x ↦ ((μ n).rnDeriv lam x).toReal
          let g := fun x ↦ (π.rnDeriv lam x).toReal
          have hf : Integrable f lam := integrable_toReal_rnDeriv' (μ n) lam
          have hg : Integrable g lam := integrable_toReal_rnDeriv' π lam
          have hrew (ρ : Measure S) [IsFiniteMeasure ρ] (hρ : ρ ≪ lam) :
              ∫ x, φk x ∂ρ = ∫ x, φk x * (ρ.rnDeriv lam x).toReal ∂lam := by
            conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ lam hρ]
            rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ρ lam)
              (Measure.rnDeriv_lt_top ρ lam)]
            simp [smul_eq_mul, mul_comm]
          have hφk_norm : ∀ x : S, ‖φk x‖ ≤ (k : ℝ) := fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφk_bd x).1]; exact (hφk_bd x).2
          rw [hrew (μ n) hμ_ac, hrew π hπ_ac,
            ← integral_sub
              (hf.bdd_mul hφk_meas.aestronglyMeasurable (ae_of_all _ hφk_norm))
              (hg.bdd_mul hφk_meas.aestronglyMeasurable (ae_of_all _ hφk_norm))]
          have hdiff : (fun x ↦ φk x * f x - φk x * g x) = fun x ↦ φk x * (f x - g x) := by
            ext x; ring
          rw [hdiff]
          calc |∫ x, φk x * (f x - g x) ∂lam|
              ≤ ∫ x, |φk x * (f x - g x)| ∂lam := abs_integral_le_integral_abs
            _ ≤ ∫ x, (k : ℝ) * |f x - g x| ∂lam := by
                refine integral_mono
                  (((hf.sub hg).bdd_mul hφk_meas.aestronglyMeasurable (ae_of_all _ hφk_norm)).abs)
                  ((hf.sub hg).abs.const_mul (k : ℝ)) fun x ↦ ?_
                rw [abs_mul, abs_of_nonneg (hφk_bd x).1]
                exact mul_le_mul_of_nonneg_right (hφk_bd x).2 (abs_nonneg _)
            _ = (k : ℝ) * ∫ x, |f x - g x| ∂lam := integral_const_mul _ _
            _ ≤ (k : ℝ) * (2 * (2 * C₀ * p.r ^ n)) := by
                gcongr
                exact l1_rnDeriv_sub_le_two_mul hμ_ac hπ_ac
                  (mul_nonneg (mul_nonneg (by norm_num) hC₀_nonneg) (pow_nonneg p.r_nonneg n))
                  (hπ_tv n)
            _ = 2 * (k : ℝ) * (2 * C₀ * p.r ^ n) := by ring
        refine squeeze_zero (g := fun n : ℕ ↦ 2 * (k : ℝ) * (2 * C₀ * p.r ^ n))
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
        · simpa [Real.norm_eq_abs] using hle n
        · have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one p.r_nonneg p.r_lt_one).const_mul
            (2 * (k : ℝ) * (2 * C₀))
          simpa [mul_assoc] using hlim
      have hlim_drift : Tendsto (fun n : ℕ ↦ (γ : ℝ) ^ n * (V x₀ : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))
          atTop (𝓝 ((B / (1 - γ) : ℝ≥0) : ℝ)) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg
          (by exact_mod_cast hγ)).mul_const (V x₀ : ℝ)).add tendsto_const_nhds
      have hle_n (n : ℕ) :
          ∫ x, φk x ∂μ n ≤ (γ : ℝ) ^ n * (V x₀ : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ) := by
        have h1 : ∫ x, φk x ∂μ n ≤ ∫ x, (V x : ℝ) ∂μ n :=
          integral_mono (Integrable.of_bound hφk_meas.aestronglyMeasurable k
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hφk_bd x).1]; exact (hφk_bd x).2))
            ⟨hV.coe_nnreal_real.aestronglyMeasurable, by
              rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (V x).coe_nonneg)]
              simpa [ENNReal.ofReal_coe_nnreal] using (hμV_top n).lt_top⟩
            fun x ↦ min_le_left _ _
        refine h1.trans ?_
        rw [integral_coe_nnreal_eq_toReal hV]
        have h2 := ENNReal.toReal_mono (by finiteness) (lintegral_pow_drift_le hV hγ hD n x₀)
        rw [ENNReal.toReal_add (by finiteness) ENNReal.coe_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_pow] at h2
        simpa [ENNReal.coe_toReal] using h2
      have hreal : ∫ x, φk x ∂π ≤ ((B / (1 - γ) : ℝ≥0) : ℝ) :=
        le_of_tendsto_of_tendsto hlim_k hlim_drift (Eventually.of_forall hle_n)
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hφk_bd x).1)
        hφk_meas.aestronglyMeasurable] at hreal
      have heq_fn : (fun x ↦ ENNReal.ofReal (φk x)) = fun x ↦ min (V x : ℝ≥0∞) k := by
        ext x
        simp [φk, ENNReal.ofReal_min (V x).coe_nonneg (Nat.cast_nonneg k),
          ENNReal.ofReal_coe_nnreal]
      rw [heq_fn] at hreal
      have hfin : ∫⁻ x, min (V x : ℝ≥0∞) k ∂π ≠ ∞ := by
        refine (lt_of_le_of_lt (lintegral_mono fun x ↦ min_le_right _ _) ?_).ne
        simp
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsup : ∫⁻ x, (V x : ℝ≥0∞) ∂π = ⨆ k : ℕ, ∫⁻ x, min (V x : ℝ≥0∞) k ∂π := by
      rw [← lintegral_iSup (fun k ↦ hV.coe_nnreal_ennreal.min measurable_const)
        (fun i j hij x ↦ min_le_min_left _ (by exact_mod_cast hij))]
      refine lintegral_congr fun x ↦ le_antisymm ?_ (iSup_le fun k ↦ min_le_left _ _)
      obtain ⟨k, hk⟩ := exists_nat_ge (V x : ℝ)
      refine le_iSup_of_le k (le_min le_rfl ?_)
      exact_mod_cast hk
    rw [hsup]
    exact iSup_le htrunc
  have hπV_top : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ :=
    (hπV.trans_lt ENNReal.coe_lt_top).ne
  -- 3. Explicit geometric convergence to π from every starting state x.
  have hconv (x : S) (n : ℕ) :
      hairerMattinglyDist V p.β ((K ^ n) x) π ≤
        p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))) := by
    have h1 : (K ^ n) x = (K ^ n) ∘ₘ Measure.dirac x := (comp_dirac_eq (K ^ n) x).symm
    have h2 : π = (K ^ n) ∘ₘ π := (hπ_inv.pow n).def.symm
    have hdirV : ∫⁻ y, (V y : ℝ≥0∞) ∂Measure.dirac x ≠ ∞ := by
      rw [lintegral_dirac' _ hV.coe_nnreal_ennreal]; exact ENNReal.coe_ne_top
    conv_lhs => rw [h1, h2]
    refine (hairerMattinglyDist_pow_le hV hD hα1 hminor p hdirV hπV_top n).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.r_nonneg n)
    have hmom := hairerMattinglyDist_le_moment hV p.β_pos.le hdirV hπV_top
    have hVπ_real : ∫ y, (V y : ℝ) ∂π ≤ ((B / (1 - γ) : ℝ≥0) : ℝ) := by
      rw [integral_coe_nnreal_eq_toReal hV]
      exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top hπV
    rw [integral_dirac' _ _ hV.coe_nnreal_real.stronglyMeasurable] at hmom
    nlinarith [hmom, hVπ_real, p.β_pos]
  -- 4. Global uniqueness among ALL invariant probability measures (no moment assumption!).
  have hunique (π' : Measure S) [IsProbabilityMeasure π'] (hπ' : K.Invariant π') : π' = π := by
    ext A hA
    have hlim_zero (x : S) : Tendsto (fun n : ℕ ↦ ((K ^ n) x).real A) atTop (𝓝 (π.real A)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero
        (g := fun n : ℕ ↦ p.r ^ n * (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ))))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        exact (abs_measureReal_sub_le_hairerMattinglyDist hV p.β_pos.le
          ((lintegral_pow_drift_le_const hV hγ hD n x).trans_lt ENNReal.coe_lt_top).ne
          hπV_top hA).trans (hconv x n)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one p.r_nonneg p.r_lt_one).mul_const
          (2 + p.β * ((V x : ℝ) + ((B / (1 - γ) : ℝ≥0) : ℝ)))
    have hdom : Tendsto (fun n : ℕ ↦ ∫ x, ((K ^ n) x).real A ∂π') atTop
        (𝓝 (∫ _, π.real A ∂π')) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Kernel.measurable_coe (K ^ n) hA).ennreal_toReal.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
        (ae_of_all _ hlim_zero)
    have hconst (n : ℕ) : ∫ x, ((K ^ n) x).real A ∂π' = π'.real A := by
      have hinv := (hπ'.pow n).def
      have : π'.real A = ((K ^ n) ∘ₘ π').real A := by rw [hinv]
      rw [this, Measure.real, Measure.bind_apply hA (K ^ n).aemeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ measureReal_nonneg)
          (Kernel.measurable_coe (K ^ n) hA).ennreal_toReal.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hconst, integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul] at hdom
    have hreal : π'.real A = π.real A := tendsto_nhds_unique tendsto_const_nhds hdom
    rw [Measure.real, Measure.real] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  exact ⟨π, hπ_prob, hπ_inv, hπV, fun π' hprob hinv ↦ @hunique π' hprob hinv, p, hconv⟩

/-- **Standard indicator-form Foster–Lyapunov existence and uniqueness.**
If `∫⁻ V d(K x) ≤ γ * V x + b * 1_C(x)` with `γ < 1` and `C` is a minorized set containing
`{x | V x ≤ R}` with `2 * b < (1 - γ) * R`, then `K` has a globally unique invariant
probability with finite `V`-moment. -/
theorem exists_unique_invariant_of_indicator_drift [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {C : Set S} {γ b R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      γ * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (b : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (b / (1 - γ) : ℝ≥0) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) := by
  have hD' : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + b := fun x ↦
    (hD x).trans (add_le_add_right (indicator_le_self _ _ _) _)
  obtain ⟨π, hprob, hinv, hmom, huniq, _⟩ :=
    exists_unique_invariant_of_drift_minorization K hV hγ hD' hα0 hα1 hR hminor
  exact ⟨π, hprob, hinv, hmom, huniq⟩

/-- **Doeblin invariant probability existence and uniqueness on arbitrary measurable spaces**
([meyntweedie2009], Theorem 16.0.2).
Under uniform one-step minorization `α • ν ≤ K x` (`0 < α ≤ 1`), `K` has a globally unique
invariant probability measure `π` with uniform geometric convergence in total variation. -/
@[main_result, cite meyntweedie2009 "Theorem 16.0.2" (relation := generalizes)]
theorem exists_unique_invariant_of_doeblin [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hminor : ∀ x : S, (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x : S, ∀ n : ℕ, ∀ A : Set S, MeasurableSet A →
        |((K ^ n) x).real A - π.real A| ≤ 2 * r ^ n := by
  have hD : ∀ x : S, ∫⁻ y, ((0 : ℝ≥0) : ℝ≥0∞) ∂K x ≤ (0 : ℝ≥0) * ((0 : ℝ≥0) : ℝ≥0∞) + (0 : ℝ≥0) :=
    fun _ ↦ by simp
  obtain ⟨π, hprob, hinv, _, huniq, p, hconv⟩ :=
    exists_unique_invariant_of_drift_minorization K (V := fun _ ↦ 0) measurable_const
      (γ := 0) (B := 0) (R := 1) (by norm_num) hD hα0 hα1 (by norm_num)
      (fun x _ ↦ hminor x)
  have := hprob
  refine ⟨π, hprob, hinv, huniq, p.r, p.r_nonneg, p.r_lt_one, fun x n A hA ↦ ?_⟩
  have htv := abs_measureReal_sub_le_hairerMattinglyDist (V := fun _ ↦ 0) measurable_const
    p.β_pos.le (μ := (K ^ n) x) (ν := π) (by simp) (by simp) hA
  have h := hconv x n
  simp only [NNReal.coe_zero, zero_div, add_zero, mul_zero] at h
  linarith

/-- **`m`-step (possibly periodic) Foster–Lyapunov existence and uniqueness.**
If `K` satisfies a one-step geometric drift `∫⁻ V d(K x) ≤ γ * V x + B` (`γ < 1`) and its
`m`-th power `K ^ m` satisfies a minorization on `{x | V x ≤ R}` with
`2 * (B / (1 - γ)) < (1 - γ ^ m) * R`, then `K` itself admits a globally unique invariant
probability measure `π` with finite `V`-moment. -/
theorem exists_unique_invariant_of_drift_pow_minorization [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1) {m : ℕ} (hm : 0 < m)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * ((B / (1 - γ) : ℝ≥0) : ℝ) < (1 - ((γ ^ m : ℝ≥0) : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ (K ^ m) x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) := by
  have hγm : γ ^ m < 1 := pow_lt_one₀ zero_le hγ hm.ne'
  have hDm := drift_pow hV hγ hD m
  obtain ⟨π, hprob, hinv_m, hmom_m, huniq_m, _⟩ :=
    exists_unique_invariant_of_drift_minorization (K ^ m) hV hγm hDm hα0 hα1 hR hminor
  have := hprob
  -- Push-forward K ∘ₘ π is also (K ^ m)-invariant, hence equals π by uniqueness!
  have hinv_K : K.Invariant π := by
    refine huniq_m (K ∘ₘ π) inferInstance ?_
    rw [Invariant, Measure.comp_assoc]
    have hcomm : (K ^ m) ∘ₖ K = K ∘ₖ (K ^ m) := by
      change K ^ m * K = K * K ^ m
      rw [← pow_succ, ← pow_succ']
    rw [hcomm, ← Measure.comp_assoc, hinv_m.def]
  have huniq_K (π' : Measure S) (hprob' : IsProbabilityMeasure π') (hinv' : K.Invariant π') :
      π' = π := huniq_m π' hprob' (hinv'.pow m)
  -- Tighten the finite V-moment bound using one-step invariance of π!
  have hπV_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := (hmom_m.trans_lt ENNReal.coe_lt_top).ne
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
    rw [← ENNReal.ofReal_toReal hπV_fin, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hbound
  exact ⟨π, hprob, hinv_K, hπV, huniq_K⟩

end ProbabilityTheory.Kernel
