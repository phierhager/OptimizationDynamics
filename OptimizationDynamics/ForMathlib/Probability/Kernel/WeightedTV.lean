/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureComp
import OptimizationDynamics.Meta.Provenance

/-! # Weighted total variation distance on arbitrary measurable spaces

For a nonnegative measurable weight `W : S → ℝ≥0` and finite measures `μ, ν` on an arbitrary
measurable space `S`, the `W`-weighted total variation distance is
```
  weightedTV W μ ν = ∫⁻ x, W x * ennrealDist (dμ/d(μ+ν) x) (dν/d(μ+ν) x) ∂(μ+ν),
```
where `ennrealDist a b = (a - b) + (b - a)` is the symmetric truncated difference on `ℝ≥0∞`.
Setting `W ≡ 1` gives the total variation (`L¹`) distance `tvDist μ ν` (equal to twice the
classical supremum distance `sup_A |μ(A) - ν(A)|` for probability measures, matching the finite
`l1Distance`). This module establishes:

* domination invariance for any `σ`-finite measure `ρ` with `μ ≪ ρ` and `ν ≪ ρ`;
* metric axioms (symmetry, triangle inequality, definiteness when `0 < W`), Dirac formula,
  weight scaling, and equivalence of `1 + β • V` and `1 + V` for `β > 0`;
* positive/negative Hahn–Jordan decomposition `μ = (μ ∧ ν) + μ⁺`, `ν = (μ ∧ ν) + ν⁺` with
  `weightedTV W μ ν = ∫⁻ W dμ⁺ + ∫⁻ W dν⁺` and exact integral duality;
* data processing under Markov kernels (`tvDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ tvDist μ ν`);
* completeness of `weightedTV W` on finite-`W`-moment probability measures via a dominating
  series `ρ = ∑ 2^{-(n+1)} μ_n` and completeness of `L¹(ρ)`, yielding a Banach fixed-point theorem
  on arbitrary measurable spaces without topology, compactness, or standard-Borel assumptions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Symmetric truncated difference `(a - b) + (b - a)` on `ℝ≥0∞`. Equals `|a - b|` for finite
arguments. -/
noncomputable def ennrealDist (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

@[simp] lemma ennrealDist_self (a : ℝ≥0∞) : ennrealDist a a = 0 := by simp [ennrealDist]

lemma ennrealDist_comm (a b : ℝ≥0∞) : ennrealDist a b = ennrealDist b a := add_comm _ _

lemma ennrealDist_eq_zero_iff {a b : ℝ≥0∞} : ennrealDist a b = 0 ↔ a = b := by
  simp only [ennrealDist, add_eq_zero, tsub_eq_zero_iff_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩⟩

lemma ennrealDist_triangle (a b c : ℝ≥0∞) :
    ennrealDist a c ≤ ennrealDist a b + ennrealDist b c := by
  have h1 : a - c ≤ (a - b) + (b - c) := tsub_le_tsub_add_tsub
  have h2 : c - a ≤ (c - b) + (b - a) := tsub_le_tsub_add_tsub
  calc (a - c) + (c - a)
      ≤ ((a - b) + (b - c)) + ((c - b) + (b - a)) := add_le_add h1 h2
    _ = ((a - b) + (b - a)) + ((b - c) + (c - b)) := by ac_rfl

lemma ennrealDist_le_add (a b : ℝ≥0∞) : ennrealDist a b ≤ a + b :=
  add_le_add tsub_le_self tsub_le_self

lemma ennrealDist_mul_right_of_ne_top {c : ℝ≥0∞} (hc : c ≠ ∞) (a b : ℝ≥0∞) :
    ennrealDist (a * c) (b * c) = ennrealDist a b * c := by
  simp only [ennrealDist, add_mul]
  congr 1 <;> exact (ENNReal.sub_mul (fun _ _ ↦ hc)).symm

lemma ennrealDist_add_left_of_ne_top {c : ℝ≥0∞} (hc : c ≠ ∞) (a b : ℝ≥0∞) :
    ennrealDist (c + a) (c + b) = ennrealDist a b := by
  have hs (x y : ℝ≥0∞) : c + x - (c + y) = x - y := by
    rcases le_total x y with h | h
    · rw [tsub_eq_zero_of_le (add_le_add_right h c), tsub_eq_zero_of_le h]
    · rcases eq_or_ne y ∞ with rfl | hy
      · have hx : x = ∞ := top_unique h
        subst hx
        simp
      · refine ENNReal.sub_eq_of_eq_add (ENNReal.add_ne_top.mpr ⟨hc, hy⟩) ?_
        calc c + x = c + (x - y + y) := by rw [tsub_add_cancel_of_le h]
          _ = x - y + (c + y) := by ac_rfl
  simp only [ennrealDist, hs]

lemma ennrealDist_ofReal_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ennrealDist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rcases le_total a b with h | h
  · simp [ennrealDist, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h),
      ← ENNReal.ofReal_sub _ ha, abs_of_nonpos (sub_nonpos.mpr h)]
  · simp [ennrealDist, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h),
      ← ENNReal.ofReal_sub _ hb, abs_of_nonneg (sub_nonneg.mpr h)]

lemma ennrealDist_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ennrealDist a b = ENNReal.ofReal |a.toReal - b.toReal| := by
  conv_lhs => rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  exact ennrealDist_ofReal_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma measurable_ennrealDist {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ ennrealDist (f x) (g x)) :=
  (hf.sub hg).add (hg.sub hf)

variable {S : Type*} [MeasurableSpace S]

/-- Weighted total variation distance between two measures with weight `W : S → ℝ≥0`, defined
via Radon–Nikodym derivatives against `μ + ν`. For `W ≡ 1` this equals `‖μ - ν‖_TV` (the `L¹`
distance, twice `sup_A |μ(A) - ν(A)|`). -/
noncomputable def weightedTV (W : S → ℝ≥0) (μ ν : Measure S) : ℝ≥0∞ :=
  ∫⁻ x, (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x) ∂(μ + ν)

/-- Total variation (`L¹`) distance between two measures on an arbitrary measurable space. -/
noncomputable def tvDist (μ ν : Measure S) : ℝ≥0∞ :=
  weightedTV (fun _ ↦ 1) μ ν

lemma weightedTV_def (W : S → ℝ≥0) (μ ν : Measure S) :
    weightedTV W μ ν =
      ∫⁻ x, (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x) ∂(μ + ν) := rfl

lemma tvDist_def (μ ν : Measure S) :
    tvDist μ ν = ∫⁻ x, ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x) ∂(μ + ν) := by
  simp [tvDist, weightedTV]

/-- Weighted total variation is invariant under changing the dominating `σ`-finite measure. -/
theorem weightedTV_eq_lintegral_of_ac {W : S → ℝ≥0} (hW : Measurable W)
    {μ ν ρ : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    weightedTV W μ ν =
      ∫⁻ x, (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv ρ x) (ν.rnDeriv ρ x) ∂ρ := by
  have hsum : μ + ν ≪ ρ := hμ.add_left hν
  have hmeas_d : Measurable (fun x ↦
      (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)) :=
    hW.coe_nnreal_ennreal.mul
      (measurable_ennrealDist (Measure.measurable_rnDeriv μ (μ + ν))
        (Measure.measurable_rnDeriv ν (μ + ν)))
  rw [weightedTV]
  conv_lhs => arg 1; rw [← Measure.withDensity_rnDeriv_eq (μ + ν) ρ hsum]
  rw [lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv (μ + ν) ρ) hmeas_d]
  refine lintegral_congr_ae ?_
  have h1 := Measure.rnDeriv_mul_rnDeriv (μ := μ) (ν := μ + ν) (κ := ρ)
    (Measure.AbsolutelyContinuous.rfl.add_right ν)
  have h2 := Measure.rnDeriv_mul_rnDeriv (μ := ν) (ν := μ + ν) (κ := ρ)
    (Measure.AbsolutelyContinuous.mk fun A _ hA ↦
      nonpos_iff_eq_zero.mp ((le_add_self : ν A ≤ μ A + ν A).trans hA.le))
  filter_upwards [h1, h2, Measure.rnDeriv_lt_top (μ + ν) ρ] with x hx1 hx2 htop
  change ((μ + ν).rnDeriv ρ x) *
      ((W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)) =
    (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv ρ x) (ν.rnDeriv ρ x)
  rw [← hx1, ← hx2]
  change ((μ + ν).rnDeriv ρ x) *
      ((W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)) =
    (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x * (μ + ν).rnDeriv ρ x)
      (ν.rnDeriv (μ + ν) x * (μ + ν).rnDeriv ρ x)
  rw [ennrealDist_mul_right_of_ne_top htop.ne]
  ring

/-- Representation of `weightedTV` using arbitrary measurable densities against a `σ`-finite
dominating measure `ρ`. -/
theorem weightedTV_withDensity {W : S → ℝ≥0} (hW : Measurable W) {ρ : Measure S} [SigmaFinite ρ]
    {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (ρ.withDensity f)] [IsFiniteMeasure (ρ.withDensity g)] :
    weightedTV W (ρ.withDensity f) (ρ.withDensity g) =
      ∫⁻ x, (W x : ℝ≥0∞) * ennrealDist (f x) (g x) ∂ρ := by
  rw [weightedTV_eq_lintegral_of_ac hW (withDensity_absolutelyContinuous ρ f)
    (withDensity_absolutelyContinuous ρ g)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ρ hf, Measure.rnDeriv_withDensity ρ hg] with x hfx hgx
  rw [hfx, hgx]

/-- Symmetry of weighted total variation distance. -/
theorem weightedTV_symm (W : S → ℝ≥0) (μ ν : Measure S) :
    weightedTV W μ ν = weightedTV W ν μ := by
  unfold weightedTV
  rw [add_comm μ ν]
  exact lintegral_congr fun x ↦ by rw [ennrealDist_comm]

theorem tvDist_symm (μ ν : Measure S) : tvDist μ ν = tvDist ν μ :=
  weightedTV_symm _ μ ν

@[simp]
theorem weightedTV_self (W : S → ℝ≥0) (μ : Measure S) : weightedTV W μ μ = 0 := by
  simp [weightedTV]

@[simp]
theorem tvDist_self (μ : Measure S) : tvDist μ μ = 0 :=
  weightedTV_self _ μ

/-- Triangle inequality for weighted total variation distance. -/
theorem weightedTV_triangle {W : S → ℝ≥0} (hW : Measurable W)
    (μ₁ μ₂ μ₃ : Measure S) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    weightedTV W μ₁ μ₃ ≤ weightedTV W μ₁ μ₂ + weightedTV W μ₂ μ₃ := by
  let ρ := μ₁ + μ₂ + μ₃
  have h1 : μ₁ ≪ ρ := (Measure.AbsolutelyContinuous.rfl.add_right μ₂).add_right μ₃
  have h2 : μ₂ ≪ ρ := ((Measure.AbsolutelyContinuous.rfl (μ := μ₂)).add_right μ₃).trans
    (Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have : (μ₂ + μ₃) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply, add_assoc]
        exact le_add_self
      exact nonpos_iff_eq_zero.mp (this.trans hA.le))
  have h3 : μ₃ ≪ ρ := Measure.AbsolutelyContinuous.mk fun A _ hA ↦
    nonpos_iff_eq_zero.mp ((le_add_self : μ₃ A ≤ (μ₁ + μ₂) A + μ₃ A).trans hA.le)
  rw [weightedTV_eq_lintegral_of_ac hW h1 h3,
    weightedTV_eq_lintegral_of_ac hW h1 h2,
    weightedTV_eq_lintegral_of_ac hW h2 h3]
  have hm12 : Measurable (fun x ↦
      (W x : ℝ≥0∞) * ennrealDist (μ₁.rnDeriv ρ x) (μ₂.rnDeriv ρ x)) :=
    hW.coe_nnreal_ennreal.mul
      (measurable_ennrealDist (Measure.measurable_rnDeriv μ₁ ρ) (Measure.measurable_rnDeriv μ₂ ρ))
  rw [← lintegral_add_left hm12]
  refine lintegral_mono fun x ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_right (ennrealDist_triangle _ _ _) _

theorem tvDist_triangle (μ₁ μ₂ μ₃ : Measure S)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    tvDist μ₁ μ₃ ≤ tvDist μ₁ μ₂ + tvDist μ₂ μ₃ :=
  weightedTV_triangle measurable_const μ₁ μ₂ μ₃

/-- Monotonicity of `weightedTV` in the weight function. -/
theorem weightedTV_mono {W₁ W₂ : S → ℝ≥0} (h : ∀ x, W₁ x ≤ W₂ x) (μ ν : Measure S) :
    weightedTV W₁ μ ν ≤ weightedTV W₂ μ ν :=
  lintegral_mono fun x ↦ mul_le_mul_left (ENNReal.coe_le_coe.mpr (h x)) _

/-- Positive scalar homogeneity in the weight function. -/
theorem weightedTV_const_mul {W : S → ℝ≥0} (hW : Measurable W) (c : ℝ≥0) (μ ν : Measure S) :
    weightedTV (fun x ↦ c * W x) μ ν = (c : ℝ≥0∞) * weightedTV W μ ν := by
  unfold weightedTV
  simp_rw [ENNReal.coe_mul, mul_assoc]
  exact lintegral_const_mul _ (hW.coe_nnreal_ennreal.mul
    (measurable_ennrealDist (Measure.measurable_rnDeriv μ (μ + ν))
      (Measure.measurable_rnDeriv ν (μ + ν))))

private lemma ac_add_left {μ ν : Measure S} : ν ≪ μ + ν :=
  Measure.AbsolutelyContinuous.mk fun A _ hA ↦
    nonpos_iff_eq_zero.mp ((le_add_self : ν A ≤ μ A + ν A).trans hA.le)

/-- Upper bound `weightedTV W μ ν ≤ ∫⁻ W dμ + ∫⁻ W dν`. -/
theorem weightedTV_le_add_lintegral {W : S → ℝ≥0} (hW : Measurable W)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    weightedTV W μ ν ≤ ∫⁻ x, (W x : ℝ≥0∞) ∂μ + ∫⁻ x, (W x : ℝ≥0∞) ∂ν := by
  let ρ := μ + ν
  have hμ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ ρ := ac_add_left
  have hmμ : Measurable (fun x ↦ (W x : ℝ≥0∞) * μ.rnDeriv ρ x) :=
    hW.coe_nnreal_ennreal.mul (Measure.measurable_rnDeriv μ ρ)
  have heqμ : ∫⁻ x, (W x : ℝ≥0∞) ∂μ = ∫⁻ x, (W x : ℝ≥0∞) * μ.rnDeriv ρ x ∂ρ := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ρ hμ]
    rw [lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv μ ρ)
      hW.coe_nnreal_ennreal]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have heqν : ∫⁻ x, (W x : ℝ≥0∞) ∂ν = ∫⁻ x, (W x : ℝ≥0∞) * ν.rnDeriv ρ x ∂ρ := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν ρ hν]
    rw [lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv ν ρ)
      hW.coe_nnreal_ennreal]
    exact lintegral_congr fun x ↦ mul_comm _ _
  rw [weightedTV_eq_lintegral_of_ac hW hμ hν, heqμ, heqν, ← lintegral_add_left hmμ]
  refine lintegral_mono fun x ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_right (ennrealDist_le_add _ _) _

/-- For finite measures, `tvDist μ ν ≤ μ univ + ν univ`. -/
theorem tvDist_le_add_univ (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν ≤ μ univ + ν univ := by
  simpa [tvDist] using weightedTV_le_add_lintegral (W := fun _ ↦ 1) measurable_const μ ν

/-- If `W` is strictly positive everywhere, `weightedTV W μ ν = 0` iff `μ = ν`. -/
theorem weightedTV_eq_zero_iff {W : S → ℝ≥0} (hW : Measurable W) (hpos : ∀ x, 0 < W x)
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    weightedTV W μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have hm : Measurable (fun x ↦
        (W x : ℝ≥0∞) * ennrealDist (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)) :=
      hW.coe_nnreal_ennreal.mul
        (measurable_ennrealDist (Measure.measurable_rnDeriv μ (μ + ν))
          (Measure.measurable_rnDeriv ν (μ + ν)))
    have hae := (lintegral_eq_zero_iff hm).mp h
    have hrn : μ.rnDeriv (μ + ν) =ᵐ[μ + ν] ν.rnDeriv (μ + ν) := by
      filter_upwards [hae] with x hx
      rcases mul_eq_zero.mp hx with hw | hd
      · exact absurd (by exact_mod_cast hw : W x = 0) (hpos x).ne'
      · exact ennrealDist_eq_zero_iff.mp hd
    calc μ = (μ + ν).withDensity (μ.rnDeriv (μ + ν)) :=
            (Measure.withDensity_rnDeriv_eq μ (μ + ν)
              (Measure.AbsolutelyContinuous.rfl.add_right ν)).symm
      _ = (μ + ν).withDensity (ν.rnDeriv (μ + ν)) := withDensity_congr_ae hrn
      _ = ν := Measure.withDensity_rnDeriv_eq ν (μ + ν) ac_add_left
  · rintro rfl; exact weightedTV_self W μ

theorem tvDist_eq_zero_iff {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = 0 ↔ μ = ν :=
  weightedTV_eq_zero_iff measurable_const (fun _ ↦ zero_lt_one)

/-- Equivalence of `weightedTV (1 + β V)` and `weightedTV (1 + V)` for `β > 0`. -/
theorem weightedTV_one_add_mul_le {V : S → ℝ≥0} {β : ℝ≥0} (μ ν : Measure S) :
    weightedTV (fun x ↦ 1 + β * V x) μ ν ≤
      ((max 1 β : ℝ≥0) : ℝ≥0∞) * weightedTV (fun x ↦ 1 + V x) μ ν := by
  calc weightedTV (fun x ↦ 1 + β * V x) μ ν
      ≤ weightedTV (fun x ↦ max 1 β * (1 + V x)) μ ν :=
        weightedTV_mono (fun x ↦ by
          rw [mul_add, mul_one]
          exact add_le_add (le_max_left 1 β) (by gcongr; exact le_max_right 1 β)) μ ν
    _ = ((max 1 β : ℝ≥0) : ℝ≥0∞) * weightedTV (fun x ↦ 1 + V x) μ ν := by
        unfold weightedTV
        simp_rw [ENNReal.coe_mul, mul_assoc]
        exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

theorem le_weightedTV_one_add_mul {V : S → ℝ≥0} {β : ℝ≥0} (μ ν : Measure S) :
    ((min 1 β : ℝ≥0) : ℝ≥0∞) * weightedTV (fun x ↦ 1 + V x) μ ν ≤
      weightedTV (fun x ↦ 1 + β * V x) μ ν := by
  calc ((min 1 β : ℝ≥0) : ℝ≥0∞) * weightedTV (fun x ↦ 1 + V x) μ ν
      = weightedTV (fun x ↦ min 1 β * (1 + V x)) μ ν := by
        unfold weightedTV
        simp_rw [ENNReal.coe_mul, mul_assoc]
        exact (lintegral_const_mul' _ _ ENNReal.coe_ne_top).symm
    _ ≤ weightedTV (fun x ↦ 1 + β * V x) μ ν :=
        weightedTV_mono (fun x ↦ by
          rw [mul_add, mul_one]
          exact add_le_add (min_le_left 1 β) (by gcongr; exact min_le_right 1 β)) μ ν

/-! ### Hahn–Jordan split of two finite measures -/

/-- The positive part `(μ - ν)⁺ = (dμ/d(μ+ν) - dν/d(μ+ν))⁺ · (μ + ν)`. -/
noncomputable def measurePosPart (μ ν : Measure S) : Measure S :=
  (μ + ν).withDensity (fun x ↦ μ.rnDeriv (μ + ν) x - ν.rnDeriv (μ + ν) x)

/-- The common part `μ ∧ ν = min(dμ/d(μ+ν), dν/d(μ+ν)) · (μ + ν)`. -/
noncomputable def measureInf (μ ν : Measure S) : Measure S :=
  (μ + ν).withDensity (fun x ↦ min (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x))

instance isFiniteMeasure_measurePosPart (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (measurePosPart μ ν) := by
  constructor
  rw [measurePosPart, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ tsub_le_self) ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    Measure.withDensity_rnDeriv_eq μ (μ + ν) (Measure.AbsolutelyContinuous.rfl.add_right ν)]
  exact measure_lt_top μ univ

instance isFiniteMeasure_measureInf (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (measureInf μ ν) := by
  constructor
  rw [measureInf, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ min_le_left _ _) ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    Measure.withDensity_rnDeriv_eq μ (μ + ν) (Measure.AbsolutelyContinuous.rfl.add_right ν)]
  exact measure_lt_top μ univ

theorem measureInf_comm (μ ν : Measure S) : measureInf μ ν = measureInf ν μ := by
  simp only [measureInf, add_comm μ ν, min_comm]

theorem measureInf_add_posPart (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureInf μ ν + measurePosPart μ ν = μ := by
  rw [measureInf, measurePosPart,
    ← withDensity_add_left ((Measure.measurable_rnDeriv μ (μ + ν)).min
      (Measure.measurable_rnDeriv ν (μ + ν)))]
  have heq : ((fun x ↦ min (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)) +
      (fun x ↦ μ.rnDeriv (μ + ν) x - ν.rnDeriv (μ + ν) x)) = μ.rnDeriv (μ + ν) := by
    funext x
    change min (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x) +
      (μ.rnDeriv (μ + ν) x - ν.rnDeriv (μ + ν) x) = μ.rnDeriv (μ + ν) x
    rcases le_total (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x) with h | h
    · simp [min_eq_left h, tsub_eq_zero_of_le h]
    · simp [min_eq_right h, add_tsub_cancel_of_le h]
  rw [heq]
  exact Measure.withDensity_rnDeriv_eq μ (μ + ν) (Measure.AbsolutelyContinuous.rfl.add_right ν)

theorem measureInf_add_negPart (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureInf μ ν + measurePosPart ν μ = ν := by
  rw [measureInf_comm, measureInf_add_posPart]

/-- For measures of equal total mass, the positive and negative parts have equal mass. -/
theorem measurePosPart_univ_eq {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) :
    measurePosPart μ ν univ = measurePosPart ν μ univ := by
  have h1 : measureInf μ ν univ + measurePosPart μ ν univ = μ univ := by
    simpa [Measure.add_apply] using congrArg (fun m ↦ m univ) (measureInf_add_posPart μ ν)
  have h2 : measureInf μ ν univ + measurePosPart ν μ univ = ν univ := by
    simpa [Measure.add_apply] using congrArg (fun m ↦ m univ) (measureInf_add_negPart μ ν)
  rw [hmass, ← h2] at h1
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp h1

/-- Exact weighted-TV formula in terms of the positive and negative parts. -/
theorem weightedTV_eq_lintegral_posPart {W : S → ℝ≥0} (hW : Measurable W)
    (μ ν : Measure S) :
    weightedTV W μ ν =
      ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν + ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ := by
  have h1 : ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν =
      ∫⁻ x, (W x : ℝ≥0∞) * (μ.rnDeriv (μ + ν) x - ν.rnDeriv (μ + ν) x) ∂(μ + ν) := by
    change ∫⁻ x, (W x : ℝ≥0∞) ∂(μ + ν).withDensity (μ.rnDeriv (μ + ν) - ν.rnDeriv (μ + ν)) = _
    rw [lintegral_withDensity_eq_lintegral_mul (μ + ν)
        ((Measure.measurable_rnDeriv μ (μ + ν)).sub (Measure.measurable_rnDeriv ν (μ + ν)))
        hW.coe_nnreal_ennreal]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have h2 : ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ =
      ∫⁻ x, (W x : ℝ≥0∞) * (ν.rnDeriv (μ + ν) x - μ.rnDeriv (μ + ν) x) ∂(μ + ν) := by
    change ∫⁻ x, (W x : ℝ≥0∞) ∂(ν + μ).withDensity (ν.rnDeriv (ν + μ) - μ.rnDeriv (ν + μ)) = _
    rw [add_comm ν μ, lintegral_withDensity_eq_lintegral_mul (μ + ν)
        ((Measure.measurable_rnDeriv ν (μ + ν)).sub (Measure.measurable_rnDeriv μ (μ + ν)))
        hW.coe_nnreal_ennreal]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have hm1 : Measurable (fun x ↦ (W x : ℝ≥0∞) * (μ.rnDeriv (μ + ν) x - ν.rnDeriv (μ + ν) x)) :=
    hW.coe_nnreal_ennreal.mul
      ((Measure.measurable_rnDeriv μ (μ + ν)).sub (Measure.measurable_rnDeriv ν (μ + ν)))
  rw [h1, h2, ← lintegral_add_left hm1, weightedTV]
  exact lintegral_congr fun x ↦ by rw [← mul_add]; rfl

/-- For measures of equal mass, `tvDist μ ν = 2 * measurePosPart μ ν univ`. -/
theorem tvDist_eq_two_mul_posPart {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) :
    tvDist μ ν = 2 * measurePosPart μ ν univ := by
  have h := weightedTV_eq_lintegral_posPart (W := fun _ ↦ 1) measurable_const μ ν
  rw [tvDist, h]
  simp only [ENNReal.coe_one, MeasureTheory.lintegral_const, one_mul,
    ← measurePosPart_univ_eq hmass, two_mul]

lemma measureInf_le_left (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureInf μ ν ≤ μ :=
  Measure.le_intro fun A _ _ ↦ by
    have h := congrArg (fun m ↦ m A) (measureInf_add_posPart μ ν)
    simpa [Measure.add_apply] using (le_self_add : measureInf μ ν A ≤
      measureInf μ ν A + measurePosPart μ ν A).trans h.le

lemma measurePosPart_le_left (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measurePosPart μ ν ≤ μ :=
  Measure.le_intro fun A _ _ ↦ by
    have h := congrArg (fun m ↦ m A) (measureInf_add_posPart μ ν)
    simpa [Measure.add_apply] using (le_add_self : measurePosPart μ ν A ≤
      measureInf μ ν A + measurePosPart μ ν A).trans h.le

/-- Integral difference equals the difference over the positive and negative parts. -/
theorem integral_sub_eq_posPart {f : S → ℝ} {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, f x ∂measurePosPart μ ν - ∫ x, f x ∂measurePosPart ν μ := by
  have hμ := measureInf_add_posPart μ ν
  have hν := measureInf_add_negPart μ ν
  have hinf_le_μ : measureInf μ ν ≤ μ := measureInf_le_left μ ν
  have hpos_le_μ : measurePosPart μ ν ≤ μ := measurePosPart_le_left μ ν
  have hneg_le_ν : measurePosPart ν μ ≤ ν := measurePosPart_le_left ν μ
  have h1 : ∫ x, f x ∂μ = ∫ x, f x ∂measureInf μ ν + ∫ x, f x ∂measurePosPart μ ν := by
    conv_lhs => rw [← hμ]
    exact integral_add_measure (hfμ.mono_measure hinf_le_μ) (hfμ.mono_measure hpos_le_μ)
  have h2 : ∫ x, f x ∂ν = ∫ x, f x ∂measureInf μ ν + ∫ x, f x ∂measurePosPart ν μ := by
    conv_lhs => rw [← hν]
    exact integral_add_measure (hfμ.mono_measure hinf_le_μ) (hfν.mono_measure hneg_le_ν)
  linarith

/-- Duality bound: for any measurable `f` with `|f x| ≤ W x`,
`|∫ f dμ - ∫ f dν| ≤ (weightedTV W μ ν).toReal`. -/
theorem abs_integral_sub_le_weightedTV {W : S → ℝ≥0} (hW : Measurable W)
    {f : S → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ W x)
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hWμ : ∫⁻ x, (W x : ℝ≥0∞) ∂μ ≠ ∞) (hWν : ∫⁻ x, (W x : ℝ≥0∞) ∂ν ≠ ∞) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (weightedTV W μ ν).toReal := by
  have hfiμ : Integrable f μ := ⟨hf.aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hb x)) hWμ.lt_top⟩
  have hfiν : Integrable f ν := ⟨hf.aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hb x)) hWν.lt_top⟩
  have hpos_le : ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν ≠ ∞ :=
    ne_top_of_le_ne_top hWμ (lintegral_mono' (measurePosPart_le_left μ ν) le_rfl)
  have hneg_le : ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ ≠ ∞ :=
    ne_top_of_le_ne_top hWν (lintegral_mono' (measurePosPart_le_left ν μ) le_rfl)
  have h1 : |∫ x, f x ∂measurePosPart μ ν| ≤ (∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν).toReal := by
    calc |∫ x, f x ∂measurePosPart μ ν|
        ≤ ∫ x, |f x| ∂measurePosPart μ ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, (W x : ℝ) ∂measurePosPart μ ν :=
          integral_mono (hfiμ.mono_measure (measurePosPart_le_left μ ν)).abs
            (integrable_toReal_of_lintegral_ne_top hW.coe_nnreal_ennreal.aemeasurable hpos_le) hb
      _ = (∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (W x).coe_nonneg)
            (NNReal.continuous_coe.measurable.comp hW).aestronglyMeasurable]
          simp [ENNReal.ofReal_coe_nnreal]
  have h2 : |∫ x, f x ∂measurePosPart ν μ| ≤ (∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ).toReal := by
    calc |∫ x, f x ∂measurePosPart ν μ|
        ≤ ∫ x, |f x| ∂measurePosPart ν μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (W x : ℝ) ∂measurePosPart ν μ :=
          integral_mono (hfiν.mono_measure (measurePosPart_le_left ν μ)).abs
            (integrable_toReal_of_lintegral_ne_top hW.coe_nnreal_ennreal.aemeasurable hneg_le) hb
      _ = (∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (W x).coe_nonneg)
            (NNReal.continuous_coe.measurable.comp hW).aestronglyMeasurable]
          simp [ENNReal.ofReal_coe_nnreal]
  rw [integral_sub_eq_posPart hfiμ hfiν, weightedTV_eq_lintegral_posPart hW,
    ENNReal.toReal_add hpos_le hneg_le]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Attained duality: there exists a measurable witness `f` with `|f x| ≤ W x` achieving
`∫ f dμ - ∫ f dν = (weightedTV W μ ν).toReal`. -/
theorem exists_weightedTV_achieving {W : S → ℝ≥0} (hW : Measurable W)
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hWμ : ∫⁻ x, (W x : ℝ≥0∞) ∂μ ≠ ∞) (hWν : ∫⁻ x, (W x : ℝ≥0∞) ∂ν ≠ ∞) :
    ∃ f : S → ℝ, Measurable f ∧ (∀ x, |f x| ≤ W x) ∧
      ∫ x, f x ∂μ - ∫ x, f x ∂ν = (weightedTV W μ ν).toReal := by
  let p := μ.rnDeriv (μ + ν)
  let q := ν.rnDeriv (μ + ν)
  let A := {x | q x ≤ p x}
  have hA : MeasurableSet A :=
    measurableSet_le (Measure.measurable_rnDeriv ν (μ + ν)) (Measure.measurable_rnDeriv μ (μ + ν))
  let f : S → ℝ := fun x ↦ if x ∈ A then (W x : ℝ) else -(W x : ℝ)
  have hf : Measurable f :=
    (NNReal.continuous_coe.measurable.comp hW).piecewise hA
      (NNReal.continuous_coe.measurable.comp hW).neg
  have hfb : ∀ x, |f x| ≤ W x := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]
  refine ⟨f, hf, hfb, ?_⟩
  have hfiμ : Integrable f μ := ⟨hf.aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hfb x)) hWμ.lt_top⟩
  have hfiν : Integrable f ν := ⟨hf.aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hfb x)) hWν.lt_top⟩
  have hpos_le : ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν ≠ ∞ :=
    ne_top_of_le_ne_top hWμ (lintegral_mono' (measurePosPart_le_left μ ν) le_rfl)
  have hneg_le : ∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ ≠ ∞ :=
    ne_top_of_le_ne_top hWν (lintegral_mono' (measurePosPart_le_left ν μ) le_rfl)
  have h1 : ∫ x, f x ∂measurePosPart μ ν = (∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart μ ν).toReal := by
    have hae : f =ᵐ[measurePosPart μ ν] fun x ↦ (W x : ℝ) := by
      refine ae_iff.mpr ?_
      change ((μ + ν).withDensity (μ.rnDeriv (μ + ν) - ν.rnDeriv (μ + ν))) _ = 0
      rw [withDensity_apply_eq_zero'
        ((Measure.measurable_rnDeriv μ (μ + ν)).sub
          (Measure.measurable_rnDeriv ν (μ + ν))).aemeasurable]
      refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      simp only [mem_inter_iff, mem_ofPred_eq, f] at hx ⊢
      by_contra hne
      have hqp : p x < q x := by
        by_contra hle; push Not at hle
        exact hx.2 (by simp [A, hle])
      exact hx.1 (tsub_eq_zero_of_le hqp.le)
    rw [integral_congr_ae hae,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (W x).coe_nonneg)
        (NNReal.continuous_coe.measurable.comp hW).aestronglyMeasurable]
    simp [ENNReal.ofReal_coe_nnreal]
  have h2 : ∫ x, f x ∂measurePosPart ν μ = -(∫⁻ x, (W x : ℝ≥0∞) ∂measurePosPart ν μ).toReal := by
    have hae : f =ᵐ[measurePosPart ν μ] fun x ↦ -(W x : ℝ) := by
      refine ae_iff.mpr ?_
      change ((ν + μ).withDensity (ν.rnDeriv (ν + μ) - μ.rnDeriv (ν + μ))) _ = 0
      rw [add_comm ν μ, withDensity_apply_eq_zero'
        ((Measure.measurable_rnDeriv ν (μ + ν)).sub
          (Measure.measurable_rnDeriv μ (μ + ν))).aemeasurable]
      refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      simp only [mem_inter_iff, mem_ofPred_eq, f] at hx ⊢
      by_contra hne
      have hpq : q x < p x := by
        by_contra hle; push Not at hle
        have hlt : p x < q x := lt_of_le_of_ne hle (fun heq ↦
          hx.1 (by dsimp only [Pi.sub_apply, p, q] at heq ⊢; rw [heq, tsub_self]))
        exact hx.2 (by simp [A, hlt.not_ge])
      exact hx.1 (tsub_eq_zero_of_le hpq.le)
    rw [integral_congr_ae hae, integral_neg,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (W x).coe_nonneg)
        (NNReal.continuous_coe.measurable.comp hW).aestronglyMeasurable]
    simp [ENNReal.ofReal_coe_nnreal]
  rw [integral_sub_eq_posPart hfiμ hfiν, h1, h2, sub_neg_eq_add,
    weightedTV_eq_lintegral_posPart hW, ENNReal.toReal_add hpos_le hneg_le]

/-- **Kernel data-processing inequality** for weighted total variation. -/
theorem weightedTV_comp_le {W : S → ℝ≥0} (hW : Measurable W) (K : Kernel S S) [IsMarkovKernel K]
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    weightedTV W (K ∘ₘ μ) (K ∘ₘ ν) ≤
      ∫⁻ x, (∫⁻ y, (W y : ℝ≥0∞) ∂K x) ∂measurePosPart μ ν +
      ∫⁻ x, (∫⁻ y, (W y : ℝ≥0∞) ∂K x) ∂measurePosPart ν μ := by
  have h1 : K ∘ₘ μ = K ∘ₘ measureInf μ ν + K ∘ₘ measurePosPart μ ν := by
    conv_lhs => rw [← measureInf_add_posPart μ ν]
    exact Measure.comp_add
  have h2 : K ∘ₘ ν = K ∘ₘ measureInf μ ν + K ∘ₘ measurePosPart ν μ := by
    conv_lhs => rw [← measureInf_add_negPart μ ν]
    exact Measure.comp_add
  let ρ := K ∘ₘ measureInf μ ν + K ∘ₘ measurePosPart μ ν + K ∘ₘ measurePosPart ν μ
  have hμρ : K ∘ₘ μ ≪ ρ := by
    rw [h1]
    exact Measure.AbsolutelyContinuous.rfl.add_right _
  have hνρ : K ∘ₘ ν ≪ ρ := by
    rw [h2]
    exact Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (K ∘ₘ measureInf μ ν + K ∘ₘ measurePosPart ν μ) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]
        exact add_le_add_left (le_self_add (a := (K ∘ₘ measureInf μ ν) A)
          (b := (K ∘ₘ measurePosPart μ ν) A)) _
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  have hposρ : K ∘ₘ measurePosPart μ ν ≪ ρ :=
    Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (K ∘ₘ measurePosPart μ ν) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]
        exact le_add_self.trans le_self_add
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  have hnegρ : K ∘ₘ measurePosPart ν μ ≪ ρ :=
    Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (K ∘ₘ measurePosPart ν μ) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]; exact le_add_self
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  rw [weightedTV_eq_lintegral_of_ac hW hμρ hνρ]
  have hd1 := Measure.rnDeriv_add (K ∘ₘ measureInf μ ν) (K ∘ₘ measurePosPart μ ν) ρ
  have hd2 := Measure.rnDeriv_add (K ∘ₘ measureInf μ ν) (K ∘ₘ measurePosPart ν μ) ρ
  have heq : (∫⁻ y, (W y : ℝ≥0∞) * ennrealDist ((K ∘ₘ μ).rnDeriv ρ y) ((K ∘ₘ ν).rnDeriv ρ y) ∂ρ) ≤
      ∫⁻ y, (W y : ℝ≥0∞) ∂(K ∘ₘ measurePosPart μ ν) +
      ∫⁻ y, (W y : ℝ≥0∞) ∂(K ∘ₘ measurePosPart ν μ) := by
    have hμp : ∫⁻ y, (W y : ℝ≥0∞) ∂(K ∘ₘ measurePosPart μ ν) =
        ∫⁻ y, (W y : ℝ≥0∞) * (K ∘ₘ measurePosPart μ ν).rnDeriv ρ y ∂ρ := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ ρ hposρ]
      rw [lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv _ ρ)
          hW.coe_nnreal_ennreal]
      exact lintegral_congr fun y ↦ mul_comm _ _
    have hνp : ∫⁻ y, (W y : ℝ≥0∞) ∂(K ∘ₘ measurePosPart ν μ) =
        ∫⁻ y, (W y : ℝ≥0∞) * (K ∘ₘ measurePosPart ν μ).rnDeriv ρ y ∂ρ := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ ρ hnegρ]
      rw [lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv _ ρ)
          hW.coe_nnreal_ennreal]
      exact lintegral_congr fun y ↦ mul_comm _ _
    have hmμp : Measurable (fun y ↦ (W y : ℝ≥0∞) * (K ∘ₘ measurePosPart μ ν).rnDeriv ρ y) :=
      hW.coe_nnreal_ennreal.mul (Measure.measurable_rnDeriv _ ρ)
    rw [hμp, hνp, ← lintegral_add_left hmμp]
    refine lintegral_mono_ae ?_
    filter_upwards [hd1, hd2, Measure.rnDeriv_lt_top (K ∘ₘ measureInf μ ν) ρ] with y hy1 hy2 htop
    rw [h1, h2, hy1, hy2, Pi.add_apply, Pi.add_apply,
      ennrealDist_add_left_of_ne_top htop.ne, ← mul_add]
    exact mul_le_mul_right (ennrealDist_le_add _ _) _
  refine heq.trans_eq ?_
  rw [Measure.lintegral_bind K.aemeasurable hW.coe_nnreal_ennreal.aemeasurable,
    Measure.lintegral_bind K.aemeasurable hW.coe_nnreal_ennreal.aemeasurable]

/-- Markov kernels are nonexpansive in total variation distance. -/
theorem tvDist_comp_le (K : Kernel S S) [IsMarkovKernel K]
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ tvDist μ ν := by
  have h := weightedTV_comp_le (W := fun _ ↦ 1) measurable_const K μ ν
  simp only [ENNReal.coe_one, MeasureTheory.lintegral_const, measure_univ, mul_one] at h
  exact h.trans_eq (by
    simpa [tvDist] using
      (weightedTV_eq_lintegral_posPart (W := fun _ ↦ 1) measurable_const μ ν).symm)

/-! ### Completeness of `weightedTV` on finite-`W`-moment probability measures -/

/-- **Completeness of weighted total variation.** On an arbitrary measurable space `S`, any
sequence of probability measures with uniformly bounded `W`-moments that is Cauchy in
`weightedTV W` (with `W ≥ 1`) converges in `weightedTV W` to a probability measure with the
same `W`-moment bound. -/
@[main_result, folklore]
theorem exists_limit_of_weightedTV_cauchy {W : S → ℝ≥0} (hW : Measurable W) (hW1 : ∀ x, 1 ≤ W x)
    (μ : ℕ → Measure S) [∀ n, IsProbabilityMeasure (μ n)] {M : ℝ≥0}
    (hM : ∀ n, ∫⁻ x, (W x : ℝ≥0∞) ∂μ n ≤ M)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, weightedTV W (μ m) (μ n) ≤ ε) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ ∫⁻ x, (W x : ℝ≥0∞) ∂π ≤ M ∧
      Tendsto (fun n ↦ weightedTV W (μ n) π) atTop (𝓝 0) := by
  let w : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  let ρ : Measure S := Measure.sum (fun n ↦ w n • μ n)
  have hw_sum : ∑' n, w n = 1 := by
    calc ∑' n, (2⁻¹ : ℝ≥0∞) ^ (n + 1)
        = (2⁻¹ : ℝ≥0∞) * ∑' n, (2⁻¹ : ℝ≥0∞) ^ n := by
          simp_rw [pow_succ', ENNReal.tsum_mul_left]
      _ = (2⁻¹ : ℝ≥0∞) * (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = 1 := by
          have hs : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add (by norm_num)
            (by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
          rw [hs, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, hw_sum]
  have hw_pos (n : ℕ) : w n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hac (n : ℕ) : μ n ≪ ρ :=
    Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : w n * μ n A ≤ ρ A := by
        simpa [ρ, Measure.smul_apply] using Measure.le_sum (fun k ↦ w k • μ k) n A
      rw [hA, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (hw_pos n)
  let f : ℕ → S → ℝ≥0∞ := fun n ↦ (μ n).rnDeriv ρ
  let g : ℕ → S → ℝ := fun n x ↦ (W x : ℝ) * (f n x).toReal
  have hf_meas (n : ℕ) : Measurable (f n) := Measure.measurable_rnDeriv (μ n) ρ
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (NNReal.continuous_coe.measurable.comp hW).mul (hf_meas n).ennreal_toReal
  have hg_int (n : ℕ) : ∫⁻ x, ‖g n x‖ₑ ∂ρ ≤ M := by
    calc ∫⁻ x, ‖g n x‖ₑ ∂ρ
        = ∫⁻ x, (W x : ℝ≥0∞) * ENNReal.ofReal (f n x).toReal ∂ρ := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, Real.norm_of_nonneg
            (mul_nonneg (W x).coe_nonneg ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul (W x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ ∫⁻ x, (W x : ℝ≥0∞) * f n x ∂ρ :=
          lintegral_mono fun x ↦ mul_le_mul_right ENNReal.ofReal_toReal_le _
      _ = ∫⁻ x, (W x : ℝ≥0∞) ∂μ n := by
          rw [← Measure.withDensity_rnDeriv_eq (μ n) ρ (hac n),
            lintegral_withDensity_eq_lintegral_mul ρ (hf_meas n) hW.coe_nnreal_ennreal]
          exact lintegral_congr fun x ↦ mul_comm _ _
      _ ≤ M := hM n
  have hg_mem (n : ℕ) : MemLp (g n) 1 ρ := by
    rw [memLp_one_iff_integrable]
    exact ⟨(hg_meas n).aestronglyMeasurable, lt_of_le_of_lt (hg_int n) ENNReal.coe_lt_top⟩
  let G : ℕ → Lp ℝ 1 ρ := fun n ↦ (hg_mem n).toLp (g n)
  have hG_edist (m n : ℕ) : edist (G m) (G n) = weightedTV W (μ m) (μ n) := by
    rw [Lp.edist_def, weightedTV_eq_lintegral_of_ac hW (hac m) (hac n),
      eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable (G m)).sub
        (Lp.aestronglyMeasurable (G n)))]
    refine lintegral_congr_ae ?_
    filter_upwards [(hg_mem m).coeFn_toLp, (hg_mem n).coeFn_toLp,
      Measure.rnDeriv_lt_top (μ m) ρ, Measure.rnDeriv_lt_top (μ n) ρ] with x hm hn htm htn
    change ‖G m x - G n x‖ₑ = (W x : ℝ≥0∞) * ennrealDist (f m x) (f n x)
    rw [hm, hn]
    dsimp only [g]
    rw [← mul_sub, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (W x).coe_nonneg, ENNReal.ofReal_mul (W x).coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ennrealDist_toReal htm.ne htn.ne]
  have hGcauchy : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by linarith))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_edist, hG_edist m n]
    calc (weightedTV W (μ m) (μ n)).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN m hm n hn)
      _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
      _ < ε := by linarith
  obtain ⟨Glim, hGlim⟩ := cauchySeq_tendsto_of_complete hGcauchy
  let h : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (Glim x) 0 / (W x : ℝ))
  let π : Measure S := ρ.withDensity h
  have hW_pos (x : S) : (0 : ℝ) < W x := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hW1 x)
  have hh_meas : AEMeasurable h ρ :=
    ((Lp.aestronglyMeasurable Glim).aemeasurable.max aemeasurable_const).div
      (NNReal.continuous_coe.measurable.comp hW).aemeasurable |>.ennreal_ofReal
  have hW_Glim_nonneg : ∀ᵐ x ∂ρ, 0 ≤ Glim x := by
    have htm : TendstoInMeasure ρ (fun n ↦ (G n : S → ℝ)) atTop (Glim : S → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp hGlim
    obtain ⟨φ, _, hφ_ae⟩ := htm.exists_seq_tendsto_ae
    filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ (hg_mem (φ k)).coeFn_toLp] with x hx hgk
    exact ge_of_tendsto hx (.of_forall fun k ↦ by
      rw [hgk k]; exact mul_nonneg (W x).coe_nonneg ENNReal.toReal_nonneg)
  have hWh_ae : (fun x ↦ (W x : ℝ≥0∞) * h x) =ᵐ[ρ] fun x ↦ ENNReal.ofReal (Glim x) := by
    filter_upwards [hW_Glim_nonneg] with x hx
    simp only [h, max_eq_left hx, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (W x).coe_nonneg, mul_div_cancel₀ _ (hW_pos x).ne']
  have hπ_W_fin : ∫⁻ x, (W x : ℝ≥0∞) ∂π < ∞ := by
    calc ∫⁻ x, (W x : ℝ≥0∞) ∂π
        = ∫⁻ x, h x * (W x : ℝ≥0∞) ∂ρ :=
          lintegral_withDensity_eq_lintegral_mul₀ hh_meas hW.coe_nnreal_ennreal.aemeasurable
      _ = ∫⁻ x, (W x : ℝ≥0∞) * h x ∂ρ := lintegral_congr fun x ↦ mul_comm _ _
      _ = ∫⁻ x, ENNReal.ofReal (Glim x) ∂ρ := lintegral_congr_ae hWh_ae
      _ ≤ ∫⁻ x, ‖Glim x‖ₑ ∂ρ :=
          lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ < ∞ := by
          have hlt := (Lp.memLp Glim).eLpNorm_lt_top
          rwa [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable Glim)] at hlt
  have hπ_fin_meas : IsFiniteMeasure π := ⟨lt_of_le_of_lt
    (calc π univ = ∫⁻ _x, (1 : ℝ≥0∞) ∂π := by simp [MeasureTheory.lintegral_const]
      _ ≤ ∫⁻ x, (W x : ℝ≥0∞) ∂π := lintegral_mono fun x ↦ by
          simpa using (ENNReal.coe_le_coe.mpr (hW1 x) : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (W x : ℝ≥0∞)))
    hπ_W_fin⟩
  have hdist_lim (n : ℕ) : weightedTV W (μ n) π = edist (G n) Glim := by
    rw [weightedTV_eq_lintegral_of_ac hW (hac n) (withDensity_absolutelyContinuous ρ h),
      Lp.edist_def, eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable (G n)).sub
        (Lp.aestronglyMeasurable Glim))]
    refine lintegral_congr_ae ?_
    filter_upwards [(hg_mem n).coeFn_toLp,
      Measure.rnDeriv_lt_top (μ n) ρ, Measure.rnDeriv_withDensity₀ ρ hh_meas,
      hW_Glim_nonneg] with x hn htn hhx hgx
    change (W x : ℝ≥0∞) * ennrealDist ((μ n).rnDeriv ρ x) ((ρ.withDensity h).rnDeriv ρ x) =
      ‖G n x - Glim x‖ₑ
    rw [hn, hhx]
    dsimp only [g, h]
    have hf_eq : (μ n).rnDeriv ρ x = ENNReal.ofReal ((μ n).rnDeriv ρ x).toReal :=
      (ENNReal.ofReal_toReal htn.ne).symm
    have hG_eq : Glim x = (W x : ℝ) * (max (Glim x) 0 / (W x : ℝ)) := by
      rw [max_eq_left hgx, mul_div_cancel₀ _ (hW_pos x).ne']
    conv_lhs => rw [hf_eq, ennrealDist_ofReal_of_nonneg ENNReal.toReal_nonneg
      (div_nonneg (le_max_right _ _) (W x).coe_nonneg)]
    conv_rhs => rw [hG_eq, ← mul_sub, ← ofReal_norm, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (W x).coe_nonneg, ENNReal.ofReal_mul (W x).coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  have hlim_zero : Tendsto (fun n ↦ weightedTV W (μ n) π) atTop (𝓝 0) := by
    simp_rw [hdist_lim]
    have ht : Tendsto (fun n ↦ dist (G n) Glim) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hGlim
    have ht' := ENNReal.tendsto_ofReal ht
    simpa [edist_dist] using ht'
  have hπ_prob : IsProbabilityMeasure π := by
    have htv_zero : Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_zero
        (fun _ ↦ zero_le) (fun n ↦ weightedTV_mono hW1 _ _)
    have hmass_lim : Tendsto (fun n ↦ |(μ n univ).toReal - (π univ).toReal|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htv_zero)
      have := abs_integral_sub_le_weightedTV (W := fun _ ↦ 1) measurable_const
        (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by norm_num)
        (μ := μ n) (ν := π) (by simp) (by simp)
      simpa [tvDist, measureReal_def] using this
    have hconst : Tendsto (fun _ : ℕ ↦ |1 - (π univ).toReal|) atTop (𝓝 0) := by
      simpa [measure_univ] using hmass_lim
    have htoReal : (π univ).toReal = 1 := by
      have hz := tendsto_nhds_unique hconst tendsto_const_nhds
      linarith [abs_eq_zero.mp hz.symm]
    exact ⟨(ENNReal.toReal_eq_one_iff (π univ)).mp htoReal⟩
  have hπ_M : ∫⁻ x, (W x : ℝ≥0∞) ∂π ≤ M := by
    have hnorm_lim : Tendsto (fun n ↦ ‖G n‖) atTop (𝓝 ‖Glim‖) := hGlim.norm
    have hle_M : ‖Glim‖ ≤ (M : ℝ) := by
      refine le_of_tendsto hnorm_lim (.of_forall fun n ↦ ?_)
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (G n))]
      refine ENNReal.toReal_le_of_le_ofReal M.coe_nonneg ?_
      exact (lintegral_congr_ae ((hg_mem n).coeFn_toLp.mono fun x hx ↦ by rw [hx])).le.trans
        (by simpa [ENNReal.ofReal_coe_nnreal] using hg_int n)
    calc ∫⁻ x, (W x : ℝ≥0∞) ∂π
        = ∫⁻ x, h x * (W x : ℝ≥0∞) ∂ρ :=
          lintegral_withDensity_eq_lintegral_mul₀ hh_meas hW.coe_nnreal_ennreal.aemeasurable
      _ = ∫⁻ x, (W x : ℝ≥0∞) * h x ∂ρ := lintegral_congr fun x ↦ mul_comm _ _
      _ = ∫⁻ x, ENNReal.ofReal (Glim x) ∂ρ := lintegral_congr_ae hWh_ae
      _ ≤ ∫⁻ x, ‖Glim x‖ₑ ∂ρ :=
          lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ = ENNReal.ofReal ‖Glim‖ := by
          have hlt := (Lp.memLp Glim).eLpNorm_lt_top.ne
          rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable Glim)] at hlt
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable Glim),
            ENNReal.ofReal_toReal hlt]
      _ ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal hle_M
      _ = M := ENNReal.ofReal_coe_nnreal
  exact ⟨π, hπ_prob, hπ_M, hlim_zero⟩

end MeasureTheory
