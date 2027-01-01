/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.SpectralStability
public import OptimizationDynamics.Operator.Accretive
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OptimizationDynamics.Meta.Provenance

/-! # Hille–Yosida and Lumer–Phillips generation theorems for `C₀`-semigroups

For a densely defined linear operator `A : D →ₗ[𝕜] E` (`D : Submodule 𝕜 E`) on a Banach
space `E` over `𝕜` (`ℝ` or `ℂ`, uniformly via `[RCLike 𝕜]`), this module formalizes:

1. **Infinitesimal generators** of strongly continuous semigroups `C0Semigroup 𝕜 E`
   (`C0Semigroup.generatorDomain`, `C0Semigroup.generator`), density of `D(A)`, the Bochner
   integral identity `T(t) x - x = ∫₀ᵗ T(s) (A x) ds`, uniqueness of a `C₀`-semigroup with a
   given generator (`C0Semigroup.op_eq_of_generator_eq`), and the Laplace-transform resolvent
   identity `laplaceResolvent T z x = (z • I - A)⁻¹ x` for `Re z > ω` on complex Hilbert spaces.
2. **Yosida approximations** `A_λ = λ (λ R(λ) - I) ∈ B(E)` for any Hille–Yosida operator
   `IsHYGenerator D A M ω`, proving commutativity, the uniform exponential bound
   `‖exp (t • A_λ)‖ ≤ M exp (t λ ω / (λ - ω))`, and strong convergence `A_λ x → A x` on `D`.
3. **The Hille–Yosida generation theorem** (`hille_yosida` and `hille_yosida_contractive`):
   both the contractive case `(M, ω) = (1, 0)` and the general case with arbitrary `M > 0`,
   `ω : ℝ`.
4. **The Lumer–Phillips theorem** (`lumer_phillips` and `lumer_phillips_iff`) on real Banach
   spaces, bridging dissipativity directly to `SetValuedOperator.IsAccretive` and reusing
   `SetValuedOperator.IsAccretive.isMAccretive_of_surjective` from
   `OptimizationDynamics.Operator.Accretive` for range invariance.

## References

* [pazy1983]
* [engel2000]
* [brezis2011]
-/

set_option linter.style.longFile 2000

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal InnerProductSpace

namespace OptimizationDynamics

/-! ### 1. Infinitesimal generator of a `C₀`-semigroup -/

namespace C0Semigroup

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Predicate asserting that `y` is the right-hand derivative of `t ↦ T(t) x` at `t = 0`. -/
def HasGeneratorValue (T : C0Semigroup 𝕜 E) (x y : E) : Prop :=
  Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : 𝕜) • (T.op h x - x)) (𝓝[>] 0) (𝓝 y)

/-- The domain `D(A)` of the infinitesimal generator of a `C₀`-semigroup. -/
def generatorDomain (T : C0Semigroup 𝕜 E) : Submodule 𝕜 E where
  carrier := {x : E | ∃ y : E, T.HasGeneratorValue x y}
  zero_mem' := ⟨0, by simp [HasGeneratorValue]⟩
  add_mem' {x₁ x₂} hx₁ hx₂ := by
    rcases hx₁ with ⟨y₁, hy₁⟩
    rcases hx₂ with ⟨y₂, hy₂⟩
    refine ⟨y₁ + y₂, (hy₁.add hy₂).congr fun h ↦ ?_⟩
    simp [smul_add, add_sub_add_comm]
  smul_mem' c {x} hx := by
    rcases hx with ⟨y, hy⟩
    refine ⟨c • y, (hy.const_smul c).congr fun h ↦ ?_⟩
    simp only [map_smul, ← smul_sub]
    exact smul_comm c ((h⁻¹ : ℝ) : 𝕜) (T.op h x - x)

/-- Uniqueness of the generator value at a point `x`. -/
lemma HasGeneratorValue.unique {T : C0Semigroup 𝕜 E} {x y₁ y₂ : E}
    (h₁ : T.HasGeneratorValue x y₁) (h₂ : T.HasGeneratorValue x y₂) : y₁ = y₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The infinitesimal generator `A : D(A) →ₗ[𝕜] E` of a `C₀`-semigroup. -/
noncomputable def generator (T : C0Semigroup 𝕜 E) : T.generatorDomain →ₗ[𝕜] E where
  toFun x := x.property.choose
  map_add' x₁ x₂ := by
    have h₁ : T.HasGeneratorValue x₁.val x₁.property.choose := x₁.property.choose_spec
    have h₂ : T.HasGeneratorValue x₂.val x₂.property.choose := x₂.property.choose_spec
    have hsum : T.HasGeneratorValue (x₁ + x₂).val (x₁.property.choose + x₂.property.choose) := by
      refine (h₁.add h₂).congr fun h ↦ ?_
      simp [smul_add, add_sub_add_comm]
    exact (x₁ + x₂).property.choose_spec.unique hsum
  map_smul' c x := by
    have h : T.HasGeneratorValue x.val x.property.choose := x.property.choose_spec
    have hsm : T.HasGeneratorValue (c • x).val (c • x.property.choose) := by
      refine (h.const_smul c).congr fun h ↦ ?_
      change c • (((h⁻¹ : ℝ) : 𝕜) • (T.op h x.val - x.val)) =
        ((h⁻¹ : ℝ) : 𝕜) • (T.op h (c • x.val) - c • x.val)
      rw [map_smul, ← smul_sub, smul_comm]
    exact (c • x).property.choose_spec.unique hsm

lemma hasGeneratorValue_generator (T : C0Semigroup 𝕜 E) (x : T.generatorDomain) :
    T.HasGeneratorValue x.val (T.generator x) :=
  x.property.choose_spec

lemma generator_eq_of_hasGeneratorValue {T : C0Semigroup 𝕜 E} {x y : E}
    (h : T.HasGeneratorValue x y) :
    T.generator ⟨x, ⟨y, h⟩⟩ = y :=
  (T.hasGeneratorValue_generator ⟨x, ⟨y, h⟩⟩).unique h

/-- Commutation `T(t) (A x) = A (T(t) x)` and invariance `T(t) x ∈ D(A)` for `t ≥ 0`. -/
theorem hasGeneratorValue_op (T : C0Semigroup 𝕜 E) {x y : E}
    (h : T.HasGeneratorValue x y) {t : ℝ} (ht : 0 ≤ t) :
    T.HasGeneratorValue (T.op t x) (T.op t y) := by
  have hcont := ((T.op t).continuous.tendsto y).comp h
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_def, map_smul, map_sub]
  congr 2
  have h1 : T.op t (T.op s x) = T.op (t + s) x := by
    rw [T.op_add t s ht hs.le]; rfl
  have h2 : T.op s (T.op t x) = T.op (s + t) x := by
    rw [T.op_add s t hs.le ht]; rfl
  rw [h1, h2, add_comm]

theorem op_mem_generatorDomain (T : C0Semigroup 𝕜 E) {x : E} (hx : x ∈ T.generatorDomain)
    {t : ℝ} (ht : 0 ≤ t) : T.op t x ∈ T.generatorDomain :=
  ⟨T.op t (T.generator ⟨x, hx⟩), T.hasGeneratorValue_op (T.hasGeneratorValue_generator ⟨x, hx⟩) ht⟩

theorem generator_op (T : C0Semigroup 𝕜 E) (x : T.generatorDomain) {t : ℝ} (ht : 0 ≤ t) :
    T.generator ⟨T.op t x.val, T.op_mem_generatorDomain x.property ht⟩ =
      T.op t (T.generator x) :=
  T.generator_eq_of_hasGeneratorValue (T.hasGeneratorValue_op (T.hasGeneratorValue_generator x) ht)

/-- For `x ∈ D(A)`, the orbit `t ↦ T(t) x` is right-differentiable on `[0, ∞)` with
right derivative `T(t) (A x)`. -/
theorem hasDerivWithinAt_Ici_of_hasGeneratorValue [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) {x y : E}
    (h : T.HasGeneratorValue x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ T.op s x) (T.op t y) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim := T.hasGeneratorValue_op h ht
  have hshift : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0) := by
          simpa only [sub_self] using (continuous_sub_right t).continuousAt.tendsto (x := t)
        exact hc.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s); exact sub_pos.mpr hs)
  have hcomp : Tendsto (fun s : ℝ ↦ (((s - t)⁻¹ : ℝ) : 𝕜) • (T.op (s - t) (T.op t x) - T.op t x))
      (𝓝[>] t) (𝓝 (T.op t y)) := hlim.comp hshift
  rw [show Ici t \ {t} = Ioi t by ext s; simp [lt_iff_le_and_ne]]
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have hst : 0 ≤ s - t := (sub_pos.mpr hs).le
  have hadd : T.op (s - t) (T.op t x) = T.op s x := by
    have := T.op_add (s - t) t hst ht
    rw [sub_add_cancel] at this
    exact (congrFun (congrArg DFunLike.coe this) x).symm
  rw [slope_def_module, hadd]
  exact algebraMap_smul 𝕜 (s - t)⁻¹ (T.op s x - T.op t x)

/-- For `x ∈ D(A)` and `t > 0`, the orbit `s ↦ T(s) x` is two-sided differentiable at `t`
with derivative `T(t) (A x)` ([engel2000], Lemma II.1.3). -/
theorem hasDerivAt_of_hasGeneratorValue [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0Semigroup 𝕜 E) {x y : E}
    (h : T.HasGeneratorValue x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ T.op s x) (T.op t y) t := by
  have hright : HasDerivWithinAt (fun s : ℝ ↦ T.op s x) (T.op t y) (Ioi t) t :=
    (T.hasDerivWithinAt_Ici_of_hasGeneratorValue h ht.le).mono Ioi_subset_Ici_self
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ T.op s x) (T.op t y) (Iio t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    obtain ⟨M, a, hM, hgb⟩ := T.exists_growthBound
    have hshift : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc : Continuous (fun s : ℝ ↦ t - s) := by fun_prop
          have h0 : Tendsto (fun s : ℝ ↦ t - s) (𝓝 t) (𝓝 0) := by
            simpa only [sub_self] using hc.continuousAt.tendsto (x := t)
          exact h0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s (hs : s < t); exact sub_pos.mpr hs)
    have hdiff_lim : Tendsto (fun s : ℝ ↦
        T.op s ((((t - s)⁻¹ : ℝ) : 𝕜) • (T.op (t - s) x - x) - y)) (𝓝[<] t) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let B : ℝ := M * Real.exp (max a 0 * t)
      have hB : ∀ s ∈ Icc (0 : ℝ) t, ‖T.op s‖ ≤ B := fun s hs ↦
        (hgb s hs.1).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by
            calc a * s ≤ max a 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1
              _ ≤ max a 0 * t := mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _)))
          hM.le)
      have hcomp_h : Tendsto (fun s : ℝ ↦ (((t - s)⁻¹ : ℝ) : 𝕜) • (T.op (t - s) x - x))
          (𝓝[<] t) (𝓝 y) := h.comp hshift
      have hnorm0 : Tendsto (fun s : ℝ ↦ B * ‖(((t - s)⁻¹ : ℝ) : 𝕜) • (T.op (t - s) x - x) - y‖)
          (𝓝[<] t) (𝓝 0) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (hcomp_h.sub (tendsto_const_nhds (x := y))).norm.const_mul B
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm0
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact ((T.op s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB s ⟨hs.1.le, hs.2.le⟩) (norm_nonneg _))
    have hcont_y : Tendsto (fun s : ℝ ↦ T.op s y) (𝓝[<] t) (𝓝 (T.op t y)) :=
      (T.strong_continuous y t ht.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT ht] with s hs; exact hs.1.le))
    have hsum := hdiff_lim.add hcont_y
    rw [zero_add] at hsum
    have hcongr_eq :
      (fun s : ℝ ↦ T.op s ((((t - s)⁻¹ : ℝ) : 𝕜) • (T.op (t - s) x - x) - y) + T.op s y)
        =ᶠ[𝓝[<] t] slope (fun s : ℝ ↦ T.op s x) t := by
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
      have hadd : T.op s (T.op (t - s) x) = T.op t x := by
        have := T.op_add s (t - s) hs.1.le hts
        rw [add_sub_cancel] at this
        exact (congrFun (congrArg DFunLike.coe this) x).symm
      rw [slope_def_module, map_sub, map_smul, sub_add_cancel, map_sub, hadd,
        show (((t - s)⁻¹ : ℝ) : 𝕜) • (T.op t x - T.op s x) = (t - s)⁻¹ • (T.op t x - T.op s x)
          from algebraMap_smul 𝕜 _ _,
        show (s - t)⁻¹ = -(t - s)⁻¹ by rw [← neg_sub t s, inv_neg], neg_smul, ← smul_neg, neg_sub]
    have hleft_lim : Tendsto (slope (fun s : ℝ ↦ T.op s x) t) (𝓝[<] t) (𝓝 (T.op t y)) :=
      hsum.congr' hcongr_eq
    have heq_set : Iio t \ {t} = Iio t := sdiff_singleton_eq_self (by simp)
    exact (tendsto_congr' (Eventually.of_forall fun _ ↦ rfl)).mpr
      (by rw [heq_set]; exact hleft_lim)
  rw [hasDerivAt_iff_tendsto_slope]
  have hunion : Iio t ∪ Ioi t = ({t}ᶜ : Set ℝ) := by
    ext s; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff];
      exact lt_or_lt_iff_ne
  rw [← hunion, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have := hasDerivWithinAt_iff_tendsto_slope.mp hleft
    rwa [show Iio t \ {t} = Iio t by ext s; simp] at this
  · have := hasDerivWithinAt_iff_tendsto_slope.mp hright
    rwa [show Ioi t \ {t} = Ioi t by ext s; simp] at this

/-- Fundamental integral identity for a `C₀`-semigroup on its generator domain:
`T(t) x - x = ∫ s in 0..t, T(s) (A x)` for all `t ≥ 0`. -/
theorem op_sub_eq_integral [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {x y : E}
    (h : T.HasGeneratorValue x y) {t : ℝ} (ht : 0 ≤ t) :
    T.op t x - x = ∫ s in (0 : ℝ)..t, T.op s y := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [T.op_zero]
  have hcont_x : ContinuousOn (fun s ↦ T.op s x) (Icc 0 t) :=
    (T.strong_continuous x).mono Icc_subset_Ici_self
  have hcont_y : ContinuousOn (fun s ↦ T.op s y) (Icc 0 t) :=
    (T.strong_continuous y).mono Icc_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpos
    (fun s hs ↦ T.hasDerivAt_of_hasGeneratorValue h hs.1)
    (hcont_y.intervalIntegrable_of_Icc ht)
    ((hcont_x 0 (left_mem_Icc.mpr ht)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hpos)))
    ((hcont_x t (right_mem_Icc.mpr ht)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hpos)))
  simpa only [T.op_zero, one_apply_eq_self] using hftc.symm

/-- Short-time average convergence: `h⁻¹ • ∫₀ʰ T(s) x ds → x` as `h → 0⁺`. -/
@[nolint unusedArguments]
theorem tendsto_intervalAverage [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) (x : E) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in (0 : ℝ)..h, T.op s x) (𝓝[>] 0) (𝓝 x) := by
  have hcont : ContinuousOn (fun s ↦ T.op s x) (Ici 0) := T.strong_continuous x
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 le_rfl) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hint : IntervalIntegrable (fun s ↦ T.op s x) volume 0 h :=
    (hcont.mono fun _ hs ↦ (uIcc_of_le hh.1.le ▸ hs).1).intervalIntegrable
  have hsub : h⁻¹ • (∫ s in (0 : ℝ)..h, T.op s x) - x =
      h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op s x - x) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub,
      smul_smul, inv_mul_cancel₀ hh.1.ne', one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le)]
  have hbound : ‖∫ s in (0 : ℝ)..h, (T.op s x - x)‖ ≤ (ε / 2) * |h - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hs_mem : s ∈ Ioc 0 h := uIoc_of_le hh.1.le ▸ hs
      have hdist_s : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_mem.1]
        exact hs_mem.2.trans_lt hh.2
      have hdx := hball hs_mem.1.le hdist_s
      rw [T.op_zero, one_apply_eq_self, dist_eq_norm] at hdx
      exact hdx.le
  rw [sub_zero, abs_of_pos hh.1] at hbound
  have hle : h⁻¹ * ‖∫ s in (0 : ℝ)..h, (T.op s x - x)‖ ≤ ε / 2 := by
    calc h⁻¹ * ‖∫ s in (0 : ℝ)..h, (T.op s x - x)‖
        ≤ h⁻¹ * ((ε / 2) * h) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hh.1.le)
      _ = ε / 2 := by field_simp [hh.1.ne']
  linarith

/-- For every `x : E` and `t > 0`, the time average `t⁻¹ • ∫₀ᵗ T(s) x ds` lies in `D(A)`. -/
theorem hasGeneratorValue_intervalAverage [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0Semigroup 𝕜 E)
    (x : E) {t : ℝ} (ht : 0 < t) :
    T.HasGeneratorValue (t⁻¹ • ∫ s in (0 : ℝ)..t, T.op s x) (t⁻¹ • (T.op t x - x)) := by
  have hcont : ContinuousOn (fun s ↦ T.op s x) (Ici 0) := T.strong_continuous x
  have hftc_0 := T.tendsto_intervalAverage x
  have hftc_t : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in t..(t + h), T.op s x) (𝓝[>] 0) (𝓝 (T.op t x)) :=
    by
    have hderiv := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
      ((hcont.mono fun _ hs ↦ (uIcc_of_le ht.le ▸ hs).1).intervalIntegrable)
      ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      ((hcont.mono Ioi_subset_Ici_self t ht).continuousAt (Ioi_mem_nhds ht))
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (hh : 0 < _) ↦ ne_of_gt hh)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have h1 : IntervalIntegrable (fun s ↦ T.op s x) volume 0 t :=
      (hcont.mono fun _ hs ↦ (uIcc_of_le ht.le ▸ hs).1).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ T.op s x) volume t (t + h) :=
      (hcont.mono fun _ hs ↦ by
        have hm := (uIcc_of_le (by linarith : t ≤ t + h) ▸ hs).1
        change (0 : ℝ) ≤ _; linarith [ht, hm]).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  refine ((hftc_t.sub hftc_0).const_smul t⁻¹).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with h hh
  have hcomm : T.op h (∫ s in (0 : ℝ)..t, T.op s x) = ∫ s in (0 : ℝ)..t, T.op (h + s) x := by
    have h1 : IntervalIntegrable (fun s ↦ T.op s x) volume 0 t :=
      (hcont.mono fun _ hs ↦ (uIcc_of_le ht.le ▸ hs).1).intervalIntegrable
    rw [← (T.op h).intervalIntegral_comp_comm h1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [T.op_add h s hh.1.le (uIcc_of_le ht.le ▸ hs).1]; rfl
  have hshift_int : ∫ s in (0 : ℝ)..t, T.op (h + s) x = ∫ s in h..(t + h), T.op s x := by
    have := intervalIntegral.integral_comp_add_left (fun s ↦ T.op s x) h (a := 0) (b := t)
    rwa [add_zero, add_comm h t] at this
  have h0h : IntervalIntegrable (fun s ↦ T.op s x) volume 0 h :=
    (hcont.mono fun _ hs ↦ (uIcc_of_le hh.1.le ▸ hs).1).intervalIntegrable
  have hht : IntervalIntegrable (fun s ↦ T.op s x) volume h t :=
    (hcont.mono fun _ hs ↦ by
      have hm := (uIcc_of_le hh.2.le ▸ hs).1
      change (0 : ℝ) ≤ _; linarith [hh.1, hm]).intervalIntegrable
  have hth : IntervalIntegrable (fun s ↦ T.op s x) volume t (t + h) :=
    (hcont.mono fun _ hs ↦ by
      have hm := (uIcc_of_le (by linarith [hh.1] : t ≤ t + h) ▸ hs).1
      change (0 : ℝ) ≤ _; linarith [ht, hm]).intervalIntegrable
  have h_id : (∫ s in h..(t + h), T.op s x) - (∫ s in (0 : ℝ)..t, T.op s x) =
      (∫ s in t..(t + h), T.op s x) - (∫ s in (0 : ℝ)..h, T.op s x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hht hth,
        ← intervalIntegral.integral_add_adjacent_intervals h0h hht]
    abel
  rw [show (((h⁻¹ : ℝ) : 𝕜) • (T.op h (t⁻¹ • ∫ s in (0 : ℝ)..t, T.op s x) -
        t⁻¹ • ∫ s in (0 : ℝ)..t, T.op s x)) =
      h⁻¹ • (T.op h (t⁻¹ • ∫ s in (0 : ℝ)..t, T.op s x) -
        t⁻¹ • ∫ s in (0 : ℝ)..t, T.op s x) from algebraMap_smul 𝕜 _ _]
  have hT_smul : T.op h (t⁻¹ • ∫ s in (0 : ℝ)..t, T.op s x) =
      t⁻¹ • T.op h (∫ s in (0 : ℝ)..t, T.op s x) := by
    rw [← algebraMap_smul 𝕜 t⁻¹ (∫ s in (0 : ℝ)..t, T.op s x),
        map_smul,
        algebraMap_smul 𝕜 t⁻¹ (T.op h (∫ s in (0 : ℝ)..t, T.op s x))]
  rw [hT_smul, ← smul_sub, hcomm, hshift_int, ← smul_sub, smul_comm t⁻¹ h⁻¹, h_id, smul_sub]

/-- **Density of the generator domain** for every `C₀`-semigroup on a Banach space
([pazy1983], Corollary 1.2.5). -/
theorem dense_generatorDomain [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) :
    Dense (T.generatorDomain : Set E) := by
  intro x
  refine mem_closure_of_tendsto (T.tendsto_intervalAverage x) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ⟨t⁻¹ • (T.op t x - x), T.hasGeneratorValue_intervalAverage x ht⟩

/-- **Uniqueness of `C₀`-semigroups with a given generator** ([pazy1983], Theorem 1.2.6).
Adapted; differs from [pazy1983] in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1, Theorem 2.6, uniqueness of C0-semigroups"
  (relation := adapted)]
theorem op_eq_of_generator_eq [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {S T : C0Semigroup 𝕜 E}
    (hdom : S.generatorDomain = T.generatorDomain)
    (hgen : ∀ x : S.generatorDomain, S.generator x = T.generator ⟨x.val, hdom ▸ x.property⟩)
    {t : ℝ} (ht : 0 ≤ t) : S.op t = T.op t := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [S.op_zero, T.op_zero]
  have hdense : Dense (S.generatorDomain : Set E) := S.dense_generatorDomain
  have hD : ∀ x ∈ S.generatorDomain, S.op t x = T.op t x := fun x hx ↦ by
    let y : E := S.generator ⟨x, hx⟩
    have hSx : S.HasGeneratorValue x y := S.hasGeneratorValue_generator ⟨x, hx⟩
    have hTx : T.HasGeneratorValue x y := by
      rw [show y = T.generator ⟨x, hdom ▸ hx⟩ from hgen ⟨x, hx⟩]
      exact T.hasGeneratorValue_generator ⟨x, hdom ▸ hx⟩
    obtain ⟨M, a, hM, hgb⟩ := S.exists_growthBound
    let B : ℝ := M * Real.exp (max a 0 * t)
    have hB : ∀ r ∈ Icc (0 : ℝ) t, ‖S.op r‖ ≤ B := fun r hr ↦
      (hgb r hr.1).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          calc a * r ≤ max a 0 * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1
            _ ≤ max a 0 * t := mul_le_mul_of_nonneg_left hr.2 (le_max_right _ _)))
        hM.le)
    let g : ℝ → E := fun s ↦ S.op (t - s) (T.op s x)
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      intro s hs
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun r ↦ B * ‖T.op r x - T.op s x‖) (𝓝[Icc 0 t] s) (𝓝 0) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (((T.strong_continuous x).mono Icc_subset_Ici_self s hs).tendsto.sub
            (tendsto_const_nhds (x := T.op s x))).norm.const_mul B
      have h2 : Tendsto (fun r ↦ ‖S.op (t - r) (T.op s x) - S.op (t - s) (T.op s x)‖)
          (𝓝[Icc 0 t] s) (𝓝 0) := by
        have hsub_t : Tendsto (fun r ↦ t - r) (𝓝[Icc 0 t] s) (𝓝[Ici 0] (t - s)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_const.sub continuous_id).continuousAt.tendsto (x := s)).mono_left
              nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_nonneg.mpr hr.2)
        simpa only [sub_self, norm_zero, Function.comp_def] using
          (((S.strong_continuous (T.op s x) (t - s) (sub_nonneg.mpr hs.2)).tendsto.comp hsub_t).sub
            (tendsto_const_nhds (x := S.op (t - s) (T.op s x)))).norm
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [zero_add] using h1.add h2)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hsplit : g r - g s =
          S.op (t - r) (T.op r x - T.op s x) +
            (S.op (t - r) (T.op s x) - S.op (t - s) (T.op s x)) := by
        simp only [g, map_sub]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact ((S.op (t - r)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB (t - r) ⟨sub_nonneg.mpr hr.2, sub_le_self t hr.1⟩)
          (norm_nonneg _))
    have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g 0 s := fun s hs ↦ by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hTs := T.hasDerivAt_of_hasGeneratorValue hTx hs.1
      have hterm1 : Tendsto (fun h : ℝ ↦
          S.op (t - (s + h)) (h⁻¹ • (T.op (s + h) x - T.op s x)) -
            S.op (t - s) (T.op s y)) (𝓝[≠] 0) (𝓝 0) := by
        have hTslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (T.op (s + h) x - T.op s x))
            (𝓝[≠] 0) (𝓝 (T.op s y)) := by
          simpa only [slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp hTs
        have hsub1 : Tendsto (fun h : ℝ ↦
            B * ‖h⁻¹ • (T.op (s + h) x - T.op s x) - T.op s y‖) (𝓝[≠] 0) (𝓝 0) := by
          simpa only [sub_self, norm_zero, mul_zero] using
            (hTslope.sub (tendsto_const_nhds (x := T.op s y))).norm.const_mul B
        have hsub2 : Tendsto (fun h : ℝ ↦
            ‖S.op (t - (s + h)) (T.op s y) - S.op (t - s) (T.op s y)‖) (𝓝[≠] 0) (𝓝 0) := by
          have hlin0 : Tendsto (fun h : ℝ ↦ t - (s + h)) (𝓝 (0 : ℝ)) (𝓝 (t - s)) := by
            have hc : Continuous (fun h : ℝ ↦ t - (s + h)) := by fun_prop
            simpa only [add_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))
          have hlin : Tendsto (fun h : ℝ ↦ t - (s + h)) (𝓝[≠] 0) (𝓝[Ici 0] (t - s)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hlin0.mono_left nhdsWithin_le_nhds)
              (by
                filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds
                  (show -s < (0 : ℝ) by linarith [hs.1])
                  (show (0 : ℝ) < t - s by linarith [hs.2]))] with h hh
                change (0 : ℝ) ≤ t - (s + h)
                linarith [hh.2])
          simpa only [sub_self, norm_zero, Function.comp_def] using
            (((S.strong_continuous (T.op s y) (t - s) (sub_nonneg.mpr hs.2.le)).tendsto.comp
              hlin).sub
              (tendsto_const_nhds (x := S.op (t - s) (T.op s y)))).norm
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [zero_add] using hsub1.add hsub2)
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds
          (show -s < (0 : ℝ) by linarith [hs.1])
          (show (0 : ℝ) < t - s by linarith [hs.2]))] with h hh
        have hrew : S.op (t - (s + h)) (h⁻¹ • (T.op (s + h) x - T.op s x)) -
            S.op (t - s) (T.op s y) =
            S.op (t - (s + h)) (h⁻¹ • (T.op (s + h) x - T.op s x) - T.op s y) +
              (S.op (t - (s + h)) (T.op s y) - S.op (t - s) (T.op s y)) := by
          rw [map_sub]; abel
        rw [hrew]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact ((S.op (t - (s + h))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (hB (t - (s + h)) ⟨by linarith [hh.2], by linarith [hh.1, hs.1]⟩) (norm_nonneg _))
      have hterm2 : Tendsto (fun h : ℝ ↦
          h⁻¹ • (S.op (t - (s + h)) (T.op s x) - S.op (t - s) (T.op s x)) +
            S.op (t - s) (T.op s y)) (𝓝[≠] 0) (𝓝 0) := by
        have hT_dom : T.op s x ∈ S.generatorDomain :=
          hdom ▸ T.op_mem_generatorDomain (hdom ▸ hx) hs.1.le
        have hS_Tx : S.HasGeneratorValue (T.op s x) (T.op s y) := by
          have := S.hasGeneratorValue_generator ⟨T.op s x, hT_dom⟩
          rwa [hgen ⟨T.op s x, hT_dom⟩,
            T.generator_op ⟨x, hdom ▸ hx⟩ hs.1.le,
            T.generator_eq_of_hasGeneratorValue hTx] at this
        have hSd := S.hasDerivAt_of_hasGeneratorValue hS_Tx (sub_pos.mpr hs.2)
        have hcomp : HasDerivAt (fun r ↦ S.op (t - r) (T.op s x))
            (-S.op (t - s) (T.op s y)) s := by
          have hsub_d : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
            (hasDerivAt_id s).const_sub t
          have hsc : HasDerivAt (fun r : ℝ ↦ S.op (t - r) (T.op s x))
              ((-1 : ℝ) • S.op (t - s) (T.op s y)) s := hSd.scomp s hsub_d
          simpa only [neg_one_smul] using hsc
        have hadd_lim := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).add
          (tendsto_const_nhds (x := S.op (t - s) (T.op s y)))
        simpa only [neg_add_cancel, slope_def_module] using hadd_lim
      refine ((hterm1.add hterm2).congr fun h ↦ ?_).trans (by rw [zero_add])
      change (S.op (t - (s + h)) (h⁻¹ • (T.op (s + h) x - T.op s x)) - S.op (t - s) (T.op s y)) +
          (h⁻¹ • (S.op (t - (s + h)) (T.op s x) - S.op (t - s) (T.op s x)) + S.op (t - s)
            (T.op s y)) =
        h⁻¹ • (S.op (t - (s + h)) (T.op (s + h) x) - S.op (t - s) (T.op s x))
      rw [← algebraMap_smul 𝕜 h⁻¹, map_smul, algebraMap_smul, map_sub, smul_sub, smul_sub]
      generalize S.op (t - (s + h)) (T.op (s + h) x) = u
      generalize S.op (t - (s + h)) (T.op s x) = v
      generalize S.op (t - s) (T.op s x) = w
      generalize S.op (t - s) (T.op s y) = z
      module
    have h0t : g t = g 0 := by
      have hsub : ∀ a b, 0 < a → a ≤ b → b < t → g b = g a := fun a b ha hab hb ↦ by
        have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := 0)
          (s := Ioo 0 t)
          (fun r hr ↦ (hg_deriv r hr).hasDerivWithinAt)
          (fun r _ ↦ by simp)
          (convex_Ioo 0 t)
          ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩
        simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
        exact this
      have hL : Tendsto (fun n : ℕ ↦ g (t / (n + 2 : ℝ))) atTop (𝓝 (g 0)) := by
        have harg : Tendsto (fun n : ℕ ↦ t / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        exact (hg_cont 0 (left_mem_Icc.mpr ht)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
            (Eventually.of_forall fun n ↦
              ⟨by positivity, div_le_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩))
      have hR : Tendsto (fun n : ℕ ↦ g (t - t / (n + 2 : ℝ))) atTop (𝓝 (g t)) := by
        have harg : Tendsto (fun n : ℕ ↦ t - t / (n + 2 : ℝ)) atTop (𝓝 t) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
            (tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
        exact (hg_cont t (right_mem_Icc.mpr ht)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
            (Eventually.of_forall fun n ↦
              ⟨sub_nonneg.mpr (div_le_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])),
               sub_le_self t (by positivity)⟩))
      have heq_n : ∀ n : ℕ, g (t - t / (n + 2 : ℝ)) = g (t / (n + 2 : ℝ)) := fun n ↦
        hsub _ _ (by positivity)
          (by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hle : t / ((n : ℝ) + 2) ≤ t / 2 :=
              div_le_div_of_nonneg_left ht (by norm_num) hn2
            linarith)
          (by linarith [div_pos hpos (show (0 : ℝ) < (n : ℝ) + 2 by positivity)])
      exact tendsto_nhds_unique (hR.congr heq_n) hL
    simpa only [g, sub_self, sub_zero, S.op_zero, T.op_zero, one_apply_eq_self] using h0t.symm
  exact ContinuousLinearMap.ext fun x ↦
    hdense.induction (fun y hy ↦ hD y hy) (isClosed_eq (S.op t).continuous (T.op t).continuous) x

/-- For a `C₀`-semigroup with growth bound `(M, ω)`, `λ I - A` is injective for every `λ > ω`. -/
theorem eq_zero_of_generator_eq_smul [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0Semigroup 𝕜 E) {M ω lam : ℝ}
    (hgb : T.HasGrowthBound M ω) (hlam : ω < lam) {x : E}
    (hx : T.HasGeneratorValue x ((lam : 𝕜) • x)) : x = 0 := by
  have heq : ∀ t : ℝ, 0 ≤ t → T.op t x = Real.exp (lam * t) • x := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hpos
    · simp [T.op_zero]
    let g : ℝ → E := fun s ↦ Real.exp (-lam * s) • T.op s x
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
        ((T.strong_continuous x).mono Icc_subset_Ici_self)
    have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g 0 s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s := by
        simpa only [mul_one, id_eq, mul_comm (Real.exp (-lam * s)) (-lam)] using
          ((hasDerivAt_id s).const_mul (-lam)).exp
      have hd2 := T.hasDerivAt_of_hasGeneratorValue hx hs.1
      have hprod := hd1.smul hd2
      have hzero : Real.exp (-lam * s) • T.op s ((lam : 𝕜) • x) +
          (-lam * Real.exp (-lam * s)) • T.op s x = 0 := by
        rw [map_smul, show ((lam : 𝕜) • T.op s x) = lam • T.op s x from algebraMap_smul 𝕜 lam _,
          smul_smul, ← add_smul]
        have : Real.exp (-lam * s) * lam + -lam * Real.exp (-lam * s) = 0 := by ring
        rw [this, zero_smul]
      rwa [hzero] at hprod
    have hsub : ∀ a b, 0 < a → a ≤ b → b < t → g b = g a := fun a b ha hab hb ↦ by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := 0) (s := Ioo 0 t)
        (fun r hr ↦ (hg_deriv r hr).hasDerivWithinAt) (fun _ _ ↦ by simp) (convex_Ioo 0 t)
        ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      exact this
    have hL : Tendsto (fun n : ℕ ↦ g (t / (n + 2 : ℝ))) atTop (𝓝 (g 0)) := by
      have harg : Tendsto (fun n : ℕ ↦ t / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      exact (hg_cont 0 (left_mem_Icc.mpr ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun n ↦
            ⟨by positivity, div_le_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩))
    have hR : Tendsto (fun n : ℕ ↦ g (t - t / (n + 2 : ℝ))) atTop (𝓝 (g t)) := by
      have harg : Tendsto (fun n : ℕ ↦ t - t / (n + 2 : ℝ)) atTop (𝓝 t) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
          (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
      exact (hg_cont t (right_mem_Icc.mpr ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun n ↦
            ⟨sub_nonneg.mpr (div_le_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])),
             sub_le_self t (by positivity)⟩))
    have hgt : g t = g 0 := tendsto_nhds_unique
      (hR.congr fun n ↦ hsub _ _ (by positivity)
        (by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv := div_le_div_of_nonneg_left ht (by norm_num : (0 : ℝ) < 2) hn2
          linarith)
        (by linarith [div_pos hpos (show (0 : ℝ) < (n : ℝ) + 2 by positivity)])) hL
    have := congrArg (Real.exp (lam * t) • ·) hgt
    simpa only [g, mul_zero, Real.exp_zero, one_smul, T.op_zero, one_apply_eq_self,
      smul_smul, ← Real.exp_add, show lam * t + -lam * t = 0 by ring] using this
  by_contra hx0
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hbound : ∀ t : ℝ, 0 ≤ t → Real.exp ((lam - ω) * t) ≤ M := fun t ht ↦ by
    have h1 :=
      ((T.op t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hgb.2 t ht) (norm_nonneg x))
    rw [heq t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 : Real.exp (lam * t) ≤ M * Real.exp (ω * t) := by nlinarith only [h1, hnorm_pos]
    rw [show (lam - ω) * t = lam * t - ω * t by ring, Real.exp_sub]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h2
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((lam - ω) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hlam))
  obtain ⟨t, ht0, htM⟩ := (eventually_ge_atTop (0 : ℝ) |>.and (hlim.eventually_gt_atTop M)).exists
  linarith [hbound t ht0]

end C0Semigroup

/-! ### 2. Laplace-transform resolvent identity on complex Hilbert spaces -/

section LaplaceResolventLink

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Integrability of `t ↦ e^{-z t} T(t) x` on `(0, ∞)` when `Re z > ω`. -/
lemma integrableOn_laplace_integrand (T : C0Semigroup ℂ H) {M ω : ℝ}
    (hgb : T.HasGrowthBound M ω) {z : ℂ} (hz : ω < z.re) (x : H) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • T.op t x) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * t) • T.op t x)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun t : ℝ ↦ Complex.exp (-z * t) • T.op t x) (Ioi 0) :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
        ((T.strong_continuous x).mono Ioi_subset_Ici_self)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun t : ℝ ↦ M * ‖x‖ * Real.exp (-(z.re - ω) * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(z.re - ω) < 0) 0).const_mul (M * ‖x‖)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Complex.norm_exp,
    show (-z * (t : ℂ)).re = -z.re * t by simp [Complex.mul_re]]
  calc Real.exp (-z.re * t) * ‖T.op t x‖
      ≤ Real.exp (-z.re * t) * (M * Real.exp (ω * t) * ‖x‖) := by
        gcongr
        exact ((T.op t).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hgb.2 t ht.le) (norm_nonneg x))
    _ = M * ‖x‖ * (Real.exp (-z.re * t) * Real.exp (ω * t)) := by ring
    _ = M * ‖x‖ * Real.exp (-(z.re - ω) * t) := by rw [← Real.exp_add]; ring_nf

/-- For `Re z > ω`, `laplaceResolvent T z` is a left inverse of `z • I - A` on `D(A)`. -/
theorem laplaceResolvent_sub_generator (T : C0Semigroup ℂ H) {M ω : ℝ}
    (hgb : T.HasGrowthBound M ω) {z : ℂ} (hz : ω < z.re) (x : T.generatorDomain) :
    laplaceResolvent T z (z • x.val - T.generator x) = x.val := by
  have hint := integrableOn_laplace_integrand T hgb hz (z • x.val - T.generator x)
  have hR_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
      Complex.exp (-z * t) • T.op t (z • x.val - T.generator x))
      atTop (𝓝 (laplaceResolvent T z (z • x.val - T.generator x))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hcalc : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, Complex.exp (-z * t) • T.op t (z • x.val - T.generator x) =
        x.val - Complex.exp (-z * R) • T.op R x.val := fun R hR ↦ by
    rcases hR.eq_or_lt with rfl | hpos
    · simp [T.op_zero]
    let g : ℝ → H := fun t ↦ -(Complex.exp (-z * t) • T.op t x.val)
    have hcont_g : ContinuousOn g (Icc 0 R) :=
      (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
          ((T.strong_continuous x.val).mono Icc_subset_Ici_self)).neg
    have hcont_f : ContinuousOn (fun t : ℝ ↦
        Complex.exp (-z * t) • T.op t (z • x.val - T.generator x)) (Icc 0 R) :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
          ((T.strong_continuous _).mono Icc_subset_Ici_self)
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) R,
        HasDerivAt g (Complex.exp (-z * t) • T.op t (z • x.val - T.generator x)) t := fun t ht ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * s)) (-z * Complex.exp (-z * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
          have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
            Complex.ofRealCLM.hasDerivAt (x := t)
          simpa only [mul_one] using hof.const_mul (-z)
        simpa only [mul_comm (Complex.exp (-z * t)) (-z)] using hlin.cexp
      have hd2 := T.hasDerivAt_of_hasGeneratorValue (T.hasGeneratorValue_generator x) ht.1
      have hprod := (hd1.smul hd2).neg
      convert hprod using 1
      simp only [map_sub, map_smul, smul_sub, neg_add_rev, smul_smul,
        mul_comm (Complex.exp _) z, neg_mul, neg_smul, neg_neg]
      abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpos hderiv
      (hcont_f.intervalIntegrable_of_Icc hR)
      ((hcont_g 0 (left_mem_Icc.mpr hR)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hpos)))
      ((hcont_g R (right_mem_Icc.mpr hR)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hpos)))
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, T.op_zero,
      one_apply_eq_self, sub_neg_eq_add] at hftc
    rw [hftc]; abel
  have htail : Tendsto (fun R : ℝ ↦ x.val - Complex.exp (-z * R) • T.op R x.val) atTop (𝓝 x.val)
    := by
    have h0 : Tendsto (fun R : ℝ ↦ Complex.exp (-z * R) • T.op R x.val) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun R : ℝ ↦ M * ‖x.val‖ * Real.exp (-(z.re - ω) * R)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun R : ℝ ↦ -(z.re - ω) * R) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith : -(z.re - ω) < 0)
        simpa only [mul_zero, Function.comp_def] using
          (Real.tendsto_exp_atBot.comp hlin).const_mul (M * ‖x.val‖)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [norm_smul, Complex.norm_exp, show (-z * (R : ℂ)).re = -z.re * R by simp [Complex.mul_re]]
      calc Real.exp (-z.re * R) * ‖T.op R x.val‖
          ≤ Real.exp (-z.re * R) * (M * Real.exp (ω * R) * ‖x.val‖) := by
            gcongr
            exact ((T.op R).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hgb.2 R hR) (norm_nonneg _))
        _ = M * ‖x.val‖ * (Real.exp (-z.re * R) * Real.exp (ω * R)) := by ring
        _ = M * ‖x.val‖ * Real.exp (-(z.re - ω) * R) := by rw [← Real.exp_add]; ring_nf
    simpa only [sub_zero] using (tendsto_const_nhds (x := x.val)).sub h0
  exact tendsto_nhds_unique hR_lim
    (htail.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ (hcalc R hR).symm))

/-- For `Re z > ω`, `laplaceResolvent T z x` belongs to `D(A)` and satisfies
`(z • I - A) (laplaceResolvent T z x) = x`, linking `laplaceResolvent` in
`SpectralStability.lean` directly to the infinitesimal generator.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II, Theorem 1.10, Laplace transform is the resolvent"
  (relation := adapted)]
theorem hasGeneratorValue_laplaceResolvent (T : C0Semigroup ℂ H) {M ω : ℝ}
    (hgb : T.HasGrowthBound M ω) {z : ℂ} (hz : ω < z.re) (x : H) :
    T.HasGeneratorValue (laplaceResolvent T z x) (z • laplaceResolvent T z x - x) := by
  have hint := integrableOn_laplace_integrand T hgb hz x
  have h1 : Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : ℂ) * (Complex.exp (z * h) - 1))
      (𝓝[>] 0) (𝓝 z) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * s)) z 0 := by
      have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
      have hlin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z 0 := by
        simpa only [mul_one] using hof.const_mul z
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hlin.cexp
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun _ hh ↦ ne_of_gt hh)
    refine hlim.congr fun h ↦ ?_
    simp [Complex.real_smul]
  have h2 : Tendsto (fun h : ℝ ↦ Complex.exp (z * h) •
      (h⁻¹ • ∫ s in (0 : ℝ)..h, Complex.exp (-z * s) • T.op s x)) (𝓝[>] 0) (𝓝 x) := by
    have hexp : Tendsto (fun h : ℝ ↦ Complex.exp (z * h)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun h : ℝ ↦ Complex.exp (z * (h : ℂ))) := by fun_prop
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
        (hc.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have havg : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in (0 : ℝ)..h,
        Complex.exp (-z * s) • T.op s x) (𝓝[>] 0) (𝓝 x) := by
      have hcont : ContinuousOn (fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x) (Ici 0) :=
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
            (T.strong_continuous x)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont 0 le_rfl) (ε / 2) (half_pos hε)
      filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
      have hih : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x) volume 0 h :=
        (hcont.mono fun _ hs ↦ (uIcc_of_le hh.1.le ▸ hs).1).intervalIntegrable
      have hsub : h⁻¹ • (∫ s in (0 : ℝ)..h, Complex.exp (-z * s) • T.op s x) - x =
          h⁻¹ • ∫ s in (0 : ℝ)..h, (Complex.exp (-z * s) • T.op s x - x) := by
        rw [intervalIntegral.integral_sub hih intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_sub,
          smul_smul, inv_mul_cancel₀ hh.1.ne', one_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le)]
      have hbd : ‖∫ s in (0 : ℝ)..h, (Complex.exp (-z * s) • T.op s x - x)‖ ≤ (ε / 2) * |h - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          have hm : s ∈ Ioc 0 h := uIoc_of_le hh.1.le ▸ hs
          have hdx :=
            hball hm.1.le (by
              rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]; exact hm.2.trans_lt hh.2)
          simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, T.op_zero,
            one_apply_eq_self, dist_eq_norm] using hdx.le
      rw [sub_zero, abs_of_pos hh.1] at hbd
      have : h⁻¹ * ‖∫ s in (0 : ℝ)..h, (Complex.exp (-z * s) • T.op s x - x)‖ ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh.1.le)).trans_eq (by field_simp [hh.1.ne'])
      linarith
    simpa only [one_smul] using hexp.smul havg
  have hcomb := (h1.smul_const (laplaceResolvent T z x)).sub h2
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hcomm : T.op h (laplaceResolvent T z x) =
      Complex.exp (z * h) • (laplaceResolvent T z x -
        ∫ s in (0 : ℝ)..h, Complex.exp (-z * s) • T.op s x) := by
    have hpull : T.op h (laplaceResolvent T z x) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • T.op (t + h) x := by
      dsimp only [laplaceResolvent]
      rw [← (T.op h).integral_comp_comm hint]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [map_smul]
      congr 1
      have := T.op_add h t hh.le ht.le
      rw [add_comm] at this
      exact (congrFun (congrArg DFunLike.coe this) x).symm
    have hshift : ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • T.op (t + h) x =
        Complex.exp (z * h) • ∫ s in Ioi h, Complex.exp (-z * s) • T.op s x := by
      have hmp_h : MeasurePreserving (fun t : ℝ ↦ t + h)
          (volume.restrict (Ioi 0)) (volume.restrict (Ioi h)) := by
        have hvol := measurePreserving_add_right (volume : Measure ℝ) h
        refine ⟨measurable_add_const h, ?_⟩
        ext s hs
        rw [Measure.map_apply (measurable_add_const h) hs,
          Measure.restrict_apply ((measurable_add_const h) hs), Measure.restrict_apply hs]
        have hset : (fun t : ℝ ↦ t + h) ⁻¹' s ∩ Ioi 0 = (fun t : ℝ ↦ t + h) ⁻¹' (Ioi h ∩ s) := by
          ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
          exact ⟨fun ⟨hs', ht'⟩ ↦ ⟨by linarith, hs'⟩, fun ⟨ht', hs'⟩ ↦ ⟨hs', by linarith⟩⟩
        rw [hset, hvol.measure_preimage_emb (measurableEmbedding_addRight h), inter_comm]
      have hcomp := hmp_h.integral_comp (measurableEmbedding_addRight h)
        (fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x)
      rw [← hcomp, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hsplit : laplaceResolvent T z x =
        (∫ s in (0 : ℝ)..h, Complex.exp (-z * s) • T.op s x) +
          ∫ s in Ioi h, Complex.exp (-z * s) • T.op s x := by
      have hIoc : Ioc (0 : ℝ) h ∪ Ioi h = Ioi 0 := Ioc_union_Ioi_eq_Ioi hh.le
      have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Ioc_disjoint_Ioi_same
      have h1' : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x) (Ioc 0 h) volume :=
        hint.mono_set Ioc_subset_Ioi_self
      have h2' : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x) (Ioi h) volume :=
        hint.mono_set (Ioi_subset_Ioi hh.le)
      dsimp only [laplaceResolvent]
      rw [← hIoc, setIntegral_union hdisj measurableSet_Ioi h1' h2',
        intervalIntegral.integral_of_le hh.le]
    rw [hpull, hshift, hsplit, add_sub_cancel_left]
  rw [hcomm, ← Complex.real_smul, smul_sub, smul_sub]
  simp only [Complex.real_smul, sub_smul, smul_smul, mul_one, mul_comm]
  module

end LaplaceResolventLink

/-! ### 3. Hille–Yosida operators, Yosida approximations, and generation -/

section HilleYosida

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)]

omit [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Helper: `HasDerivAt (fun r : ℝ ↦ exp (r • B)) (exp (s • B) * B) s` without `SMul` diamonds. -/
private lemma hasDerivAt_exp_smul_clm [CompleteSpace E] (B : E →L[𝕜] E) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B)) (NormedSpace.exp (s • B) * B) s := by
  let algR : NormedAlgebra ℝ (E →L[𝕜] E) := NormedAlgebra.restrictScalars ℝ 𝕜 (E →L[𝕜] E)
  have hsmul : ∀ (r : ℝ) (f : E →L[𝕜] E),
      @HSMul.hSMul ℝ (E →L[𝕜] E) (E →L[𝕜] E)
        (@instHSMul ℝ _ algR.toNormedSpace.toSMul) r f = r • f := fun r f ↦ by
    ext v; exact algebraMap_smul 𝕜 r (f v)
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) (𝔸 := E →L[𝕜] E) B s
  have hlo : (fun h : ℝ ↦
      NormedSpace.exp ((s + h) • B) - NormedSpace.exp (s • B) -
        h • (NormedSpace.exp (s • B) * B)) =o[𝓝 0] (fun h : ℝ ↦ h) := by
    have h0 := (@hasDerivAt_iff_isLittleO_nhds_zero ℝ _ (E →L[𝕜] E)
      inferInstance algR.toNormedSpace
      (fun u ↦ NormedSpace.exp (@HSMul.hSMul ℝ (E →L[𝕜] E) (E →L[𝕜] E)
        (@instHSMul ℝ _ algR.toNormedSpace.toSMul) u B))
      (NormedSpace.exp (@HSMul.hSMul ℝ (E →L[𝕜] E) (E →L[𝕜] E)
        (@instHSMul ℝ _ algR.toNormedSpace.toSMul) s B) * B) s).mp hd
    simpa only [hsmul] using h0
  exact hasDerivAt_iff_isLittleO_nhds_zero.mpr hlo

omit [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Helper: `Commute (exp (t • B)) C` whenever `Commute B C`. -/
@[nolint unusedArguments]
private lemma commute_exp_smul_of_commute [CompleteSpace E] {B C : E →L[𝕜] E}
    (hBC : Commute B C) (t : ℝ) :
    Commute (NormedSpace.exp (t • B)) C :=
  ((hBC.smul_left t).symm.exp_right).symm

omit [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Helper: `exp (s • (1 : E →L[𝕜] E)) = Real.exp s • 1`. -/
@[nolint unusedArguments]
private lemma exp_smul_one [CompleteSpace E] (s : ℝ) :
    NormedSpace.exp (s • (1 : E →L[𝕜] E)) = Real.exp s • (1 : E →L[𝕜] E) := by
  rw [NormedSpace.exp_eq_tsum ℝ (𝔸 := E →L[𝕜] E)]
  have h1 : ∀ n : ℕ, ((n.factorial : ℕ) : ℝ)⁻¹ • (s • (1 : E →L[𝕜] E)) ^ n =
      (((n.factorial : ℕ) : ℝ)⁻¹ * s ^ n) • (1 : E →L[𝕜] E) := fun n ↦ by
    rw [smul_pow, one_pow, smul_smul]
  simp_rw [h1]
  have hs : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℝ)⁻¹ * s ^ n) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simpa only [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) s).hasSum
  exact (hs.smul_const (1 : E →L[𝕜] E)).tsum_eq

/-- A densely defined linear operator `A : D →ₗ[𝕜] E` satisfies the **Hille–Yosida resolvent
conditions** with growth parameters `(M, ω)` if `M > 0`, `D` is dense, `(λ I - A)` is bijective
for every real `λ > ω`, and every iterate of the algebraic inverse `R(λ) = (λ I - A)⁻¹`
satisfies `‖R(λ)^[n] z‖ ≤ M / (λ - ω)^n * ‖z‖`. -/
structure IsHYGenerator (D : Submodule 𝕜 E) (A : D →ₗ[𝕜] E) (M ω : ℝ) : Prop where
  /-- Uniform growth constant is strictly positive. -/
  pos_const : 0 < M
  /-- The domain `D` is dense in `E`. -/
  dense_domain : Dense (D : Set E)
  /-- `λ I - A : D → E` is bijective for every real `λ > ω`. -/
  bijective_sub : ∀ lam : ℝ, ω < lam →
    Function.Bijective (fun x : D ↦ (lam : 𝕜) • (x : E) - A x)
  /-- Uniform bound on all powers of the resolvent. -/
  norm_iter_resolvent_le : ∀ (lam : ℝ) (_h : ω < lam) (R : E →ₗ[𝕜] E),
    (∀ z : E, ∃ x : D, R z = x.val ∧ (lam : 𝕜) • (x : E) - A x = z) →
    ∀ (n : ℕ) (z : E), ‖(R^[n]) z‖ ≤ M / (lam - ω) ^ n * ‖z‖

/-- Contractive Hille–Yosida condition (`M = 1, ω = 0`). -/
abbrev IsContractiveHY (D : Submodule 𝕜 E) (A : D →ₗ[𝕜] E) : Prop :=
  IsHYGenerator D A 1 0

namespace IsHYGenerator

variable {D : Submodule 𝕜 E} {A : D →ₗ[𝕜] E} {M ω : ℝ}

/-- The algebraic linear equivalence `λ I - A : D ≃ₗ[𝕜] E`. -/
noncomputable def subLinearEquiv (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) :
    D ≃ₗ[𝕜] E :=
  LinearEquiv.ofBijective
    ({ toFun := fun x : D ↦ (lam : 𝕜) • (x : E) - A x
       map_add' := fun x y ↦ by rw [Submodule.coe_add, smul_add, map_add]; abel
       map_smul' := fun c x ↦ by
         rw [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_sub,
           smul_comm c (lam : 𝕜)] } :
      D →ₗ[𝕜] E)
    (hA.bijective_sub lam h)

/-- The bounded linear resolvent `R(λ) = (λ I - A)⁻¹ : E →L[𝕜] E`. -/
noncomputable def resolvent (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) :
    E →L[𝕜] E :=
  let e := hA.subLinearEquiv lam h
  let Rlin : E →ₗ[𝕜] E := D.subtype.comp e.symm.toLinearMap
  have hspec : ∀ z : E, ∃ x : D, Rlin z = x.val ∧ (lam : 𝕜) • (x : E) - A x = z := fun z ↦
    ⟨e.symm z, rfl, by
      have happ := e.apply_symm_apply z
      exact happ⟩
  LinearMap.mkContinuous Rlin (M / (lam - ω)) fun z ↦ by
    have h1 := hA.norm_iter_resolvent_le lam h Rlin hspec 1 z
    simpa only [Function.iterate_one, pow_one] using h1

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NormedAlgebra ℝ (E →L[𝕜] E)]
  [NormedAlgebra ℚ (E →L[𝕜] E)] in
lemma resolvent_mem_domain (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) (z : E) :
    hA.resolvent lam h z ∈ D :=
  ((hA.subLinearEquiv lam h).symm z).property

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
lemma sub_generator_resolvent (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) (z : E) :
    (lam : 𝕜) • hA.resolvent lam h z - A ⟨hA.resolvent lam h z, hA.resolvent_mem_domain lam h z⟩ =
      z :=
  (hA.subLinearEquiv lam h).apply_symm_apply z

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NormedAlgebra ℝ (E →L[𝕜] E)]
  [NormedAlgebra ℚ (E →L[𝕜] E)] in
lemma resolvent_sub_generator (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) (x : D) :
    hA.resolvent lam h ((lam : 𝕜) • (x : E) - A x) = x.val :=
  congrArg Subtype.val ((hA.subLinearEquiv lam h).symm_apply_apply x)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
lemma norm_resolvent_pow_le (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) (n : ℕ) :
    ‖(hA.resolvent lam h) ^ n‖ ≤ M / (lam - ω) ^ n := by
  refine ((hA.resolvent lam h) ^ n).opNorm_le_bound
    (div_nonneg hA.pos_const.le (pow_nonneg (sub_pos.mpr h).le n)) fun z ↦ ?_
  have hspec : ∀ w : E, ∃ x : D, (hA.resolvent lam h).toLinearMap w = x.val ∧
      (lam : 𝕜) • (x : E) - A x = w := fun w ↦
    ⟨⟨hA.resolvent lam h w, hA.resolvent_mem_domain lam h w⟩, rfl,
      hA.sub_generator_resolvent lam h w⟩
  have hiter := hA.norm_iter_resolvent_le lam h (hA.resolvent lam h).toLinearMap hspec n z
  have hpow : ∀ k : ℕ, ((hA.resolvent lam h) ^ k) z =
    (((hA.resolvent lam h).toLinearMap)^[k]) z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      rfl
  rwa [hpow n]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
lemma norm_resolvent_le (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) :
    ‖hA.resolvent lam h‖ ≤ M / (lam - ω) := by
  simpa only [pow_one] using hA.norm_resolvent_pow_le lam h 1

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Resolvent identity: `R(λ) - R(μ) = (μ - λ) R(λ) R(μ)`. -/
lemma resolvent_identity (hA : IsHYGenerator D A M ω)
    {lam mu : ℝ} (hlam : ω < lam) (hmu : ω < mu) :
    hA.resolvent lam hlam - hA.resolvent mu hmu =
      ((mu - lam : ℝ) : 𝕜) • (hA.resolvent lam hlam * hA.resolvent mu hmu) := by
  ext z
  simp only [sub_apply, smul_apply, mul_apply_eq_comp]
  let y : D := ⟨hA.resolvent mu hmu z, hA.resolvent_mem_domain mu hmu z⟩
  have hmu_y : (mu : 𝕜) • (y : E) - A y = z := hA.sub_generator_resolvent mu hmu z
  have heq : z = ((lam : 𝕜) • (y : E) - A y) + ((mu - lam : ℝ) : 𝕜) • (y : E) := by
    rw [← hmu_y]; push_cast; rw [sub_smul]; abel
  conv_lhs => rw [heq]
  rw [map_add, map_smul, hA.resolvent_sub_generator lam hlam y]
  have hy_eq : hA.resolvent mu hmu (((lam : 𝕜) • (y : E) - A y) + ((mu - lam : ℝ) : 𝕜) • (y : E)) =
      y.val := by rw [← heq]
  rw [hy_eq]
  abel

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Resolvents commute: `R(λ) R(μ) = R(μ) R(λ)`. -/
lemma resolvent_comm (hA : IsHYGenerator D A M ω)
    {lam mu : ℝ} (hlam : ω < lam) (hmu : ω < mu) :
    Commute (hA.resolvent lam hlam) (hA.resolvent mu hmu) := by
  by_cases hne : lam = mu
  · subst hne; rfl
  have h1 := hA.resolvent_identity hlam hmu
  have h2 := hA.resolvent_identity hmu hlam
  have hsum : ((mu - lam : ℝ) : 𝕜) • (hA.resolvent lam hlam * hA.resolvent mu hmu -
      hA.resolvent mu hmu * hA.resolvent lam hlam) = 0 := by
    rw [smul_sub, ← h1, show ((mu - lam : ℝ) : 𝕜) = -((lam - mu : ℝ) : 𝕜) by push_cast; ring,
      neg_smul, ← h2]
    abel
  have hsc : ((mu - lam : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left hsc)

/-- The **Yosida approximation** `A_λ = λ (λ R(λ) - I) ∈ B(E)`. -/
noncomputable def yosidaCLM (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) :
    E →L[𝕜] E :=
  (lam : 𝕜) • ((lam : 𝕜) • hA.resolvent lam h - 1)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
lemma yosidaCLM_comm (hA : IsHYGenerator D A M ω)
    {lam mu : ℝ} (hlam : ω < lam) (hmu : ω < mu) :
    Commute (hA.yosidaCLM lam hlam) (hA.yosidaCLM mu hmu) := by
  dsimp only [yosidaCLM]
  have hR : hA.resolvent lam hlam * hA.resolvent mu hmu =
      hA.resolvent mu hmu * hA.resolvent lam hlam := (hA.resolvent_comm hlam hmu).eq
  rw [Commute, SemiconjBy]
  simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, one_mul, mul_one, hR]
  rw [smul_comm (lam : 𝕜) (mu : 𝕜)]
  simp only [smul_sub, smul_smul, mul_left_comm (lam : 𝕜) (mu : 𝕜),
    mul_comm (lam : 𝕜) (mu : 𝕜)]
  abel

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- On `D`, `A_λ x = λ R(λ) (A x)`. -/
lemma yosidaCLM_apply_eq (hA : IsHYGenerator D A M ω) (lam : ℝ) (h : ω < lam) (x : D) :
    hA.yosidaCLM lam h x.val = (lam : 𝕜) • hA.resolvent lam h (A x) := by
  dsimp only [yosidaCLM]
  simp only [smul_apply, sub_apply, one_apply_eq_self]
  congr 1
  have h1 := hA.resolvent_sub_generator lam h x
  rw [map_sub, map_smul] at h1
  have h3 : (lam : 𝕜) • hA.resolvent lam h x.val = x.val + hA.resolvent lam h (A x) :=
    eq_add_of_sub_eq h1
  rw [h3, add_sub_cancel_left]

omit [NormedAlgebra ℝ (E →L[𝕜] E)] in
/-- Exact exponential bound for the Yosida approximation semigroup:
`‖exp (t • A_λ)‖ ≤ M * exp (t * λ * ω / (λ - ω))` for all `t ≥ 0` and `λ > max ω 0`. -/
theorem norm_exp_yosidaCLM_le [CompleteSpace E] (hA : IsHYGenerator D A M ω)
    {lam : ℝ} (hlam0 : 0 < lam) (hlamω : ω < lam) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • hA.yosidaCLM lam hlamω)‖ ≤
      M * Real.exp (t * lam * ω / (lam - ω)) := by
  by_cases hsub : Subsingleton E
  · have : Subsingleton (E →L[𝕜] E) := inferInstance
    rw [Subsingleton.elim (NormedSpace.exp (t • hA.yosidaCLM lam hlamω)) 0, norm_zero]
    exact mul_nonneg hA.pos_const.le (Real.exp_pos _).le
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have : Nontrivial (E →L[𝕜] E) := inferInstance
  have hsplit : t • hA.yosidaCLM lam hlamω =
      (-(t * lam)) • (1 : E →L[𝕜] E) + (t * lam ^ 2) • hA.resolvent lam hlamω := by
    dsimp only [yosidaCLM]
    ext x
    simp only [smul_apply, add_apply,
      sub_apply, one_apply_eq_self, smul_sub,
      ← algebraMap_smul 𝕜 t, ← algebraMap_smul 𝕜 (-(t * lam)),
      ← algebraMap_smul 𝕜 (t * lam ^ 2), smul_smul]
    push_cast
    module
  have hcomm : Commute ((-(t * lam)) • (1 : E →L[𝕜] E)) ((t * lam ^ 2) • hA.resolvent lam hlamω) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_one, smul_mul_assoc, one_mul,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_bound : ‖NormedSpace.exp ((t * lam ^ 2) • hA.resolvent lam hlamω)‖ ≤
      M * Real.exp (t * lam ^ 2 / (lam - ω)) := by
    have hts : NormedSpace.exp ((t * lam ^ 2) • hA.resolvent lam hlamω) =
        ∑' n : ℕ, ((n.factorial : ℕ) : ℝ)⁻¹ • ((t * lam ^ 2) • hA.resolvent lam hlamω) ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := E →L[𝕜] E)) _
    rw [hts]
    have hterm_le : ∀ n : ℕ,
        ‖((n.factorial : ℕ) : ℝ)⁻¹ • ((t * lam ^ 2) • hA.resolvent lam hlamω) ^ n‖ ≤
          M * ((t * lam ^ 2 / (lam - ω)) ^ n / (n.factorial : ℕ)) := fun n ↦ by
      rw [smul_pow, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      calc ((n.factorial : ℕ) : ℝ)⁻¹ * ((t * lam ^ 2) ^ n * ‖(hA.resolvent lam hlamω) ^ n‖)
          ≤ ((n.factorial : ℕ) : ℝ)⁻¹ * ((t * lam ^ 2) ^ n * (M / (lam - ω) ^ n)) := by
            gcongr; exact hA.norm_resolvent_pow_le lam hlamω n
        _ = M * ((t * lam ^ 2 / (lam - ω)) ^ n / (n.factorial : ℕ)) := by
            rw [div_pow]; ring
    have hsum_maj : Summable (fun n : ℕ ↦ M * ((t * lam ^ 2 / (lam - ω)) ^ n / (n.factorial : ℕ)))
      :=
      (Real.summable_pow_div_factorial _).mul_left M
    have hsum_norm : Summable (fun n : ℕ ↦
        ‖((n.factorial : ℕ) : ℝ)⁻¹ • ((t * lam ^ 2) • hA.resolvent lam hlamω) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj
    calc ‖∑' n : ℕ, ((n.factorial : ℕ) : ℝ)⁻¹ • ((t * lam ^ 2) • hA.resolvent lam hlamω) ^ n‖
        ≤ ∑' n : ℕ, ‖((n.factorial : ℕ) : ℝ)⁻¹ • ((t * lam ^ 2) • hA.resolvent lam hlamω) ^ n‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, M * ((t * lam ^ 2 / (lam - ω)) ^ n / (n.factorial : ℕ)) :=
          hsum_norm.tsum_le_tsum hterm_le hsum_maj
      _ = M * ∑' n : ℕ, (t * lam ^ 2 / (lam - ω)) ^ n / (n.factorial : ℕ) := tsum_mul_left
      _ = M * Real.exp (t * lam ^ 2 / (lam - ω)) := by
          rw [Real.exp_eq_exp_ℝ, ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _]
  calc Real.exp (-(t * lam)) * ‖NormedSpace.exp ((t * lam ^ 2) • hA.resolvent lam hlamω)‖
      ≤ Real.exp (-(t * lam)) * (M * Real.exp (t * lam ^ 2 / (lam - ω))) :=
        mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
    _ = M * (Real.exp (-(t * lam)) * Real.exp (t * lam ^ 2 / (lam - ω))) := by ring
    _ = M * Real.exp (t * lam * ω / (lam - ω)) := by
        rw [← Real.exp_add]
        congr 2
        field_simp [(sub_pos.mpr hlamω).ne']
        ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Strong convergence `λ R(λ) x → x` as `λ → +∞` along any sequence diverging to `+∞`. -/
theorem tendsto_smul_resolvent (hA : IsHYGenerator D A M ω)
    {lam : ℕ → ℝ} (hω : ∀ n, ω < lam n) (hlim : Tendsto lam atTop atTop) (x : E) :
    Tendsto (fun n : ℕ ↦ (lam n : 𝕜) • hA.resolvent (lam n) (hω n) x) atTop (𝓝 x) := by
  have hpos_ev : ∀ᶠ n : ℕ in atTop, max (2 * ω) 1 ≤ lam n :=
    hlim.eventually_ge_atTop (max (2 * ω) 1)
  have hB : ∀ᶠ n : ℕ in atTop, ‖(lam n : 𝕜) • hA.resolvent (lam n) (hω n)‖ ≤ 2 * M := by
    filter_upwards [hpos_ev] with n hn
    have hlam0 : 0 < lam n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
    have h2ω : 2 * ω ≤ lam n := (le_max_left _ _).trans hn
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hlam0]
    have hsub_ge : lam n / 2 ≤ lam n - ω := by linarith
    calc lam n * ‖hA.resolvent (lam n) (hω n)‖
        ≤ lam n * (M / (lam n - ω)) :=
          mul_le_mul_of_nonneg_left (hA.norm_resolvent_le (lam n) (hω n)) hlam0.le
      _ ≤ lam n * (M / (lam n / 2)) := by
          gcongr; exact hA.pos_const.le
      _ = 2 * M := by field_simp [hlam0.ne']
  have hdom : ∀ y ∈ D, Tendsto (fun n : ℕ ↦ (lam n : 𝕜) • hA.resolvent (lam n) (hω n) y)
      atTop (𝓝 y) := fun y hy ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun n : ℕ ↦ M / (lam n - ω) * ‖A ⟨y, hy⟩‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ lam n - ω) atTop atTop :=
        hlim.atTop_add tendsto_const_nhds
      simpa only [zero_mul] using (tendsto_const_nhds.div_atTop hsub).mul_const ‖A ⟨y, hy⟩‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
    filter_upwards with n
    have h1 := hA.resolvent_sub_generator (lam n) (hω n) ⟨y, hy⟩
    rw [map_sub, map_smul] at h1
    have hdiff : (lam n : 𝕜) • hA.resolvent (lam n) (hω n) y - y =
        hA.resolvent (lam n) (hω n) (A ⟨y, hy⟩) := by
      rw [sub_eq_iff_eq_add]
      have := sub_eq_iff_eq_add.mp h1
      rw [add_comm] at this
      exact this
    rw [hdiff]
    exact ((hA.resolvent (lam n) (hω n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hA.norm_resolvent_le (lam n) (hω n)) (norm_nonneg _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hA.dense_domain x)
    (ε / (3 * (2 * M + 1))) (by have := hA.pos_const; positivity)
  rw [dist_eq_norm] at hxy
  have hev_y := Metric.tendsto_atTop.mp (hdom y hy) (ε / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hev_y
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hB
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : ‖(lam n : 𝕜) • hA.resolvent (lam n) (hω n) (x - y)‖ ≤ 2 * M * ‖x - y‖ :=
    (((lam n : 𝕜) • hA.resolvent (lam n) (hω n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hN₂ n ((le_max_right _ _).trans hn)) (norm_nonneg _))
  have h2 : ‖(lam n : 𝕜) • hA.resolvent (lam n) (hω n) y - y‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
  rw [dist_eq_norm]
  have htri : ‖(lam n : 𝕜) • hA.resolvent (lam n) (hω n) x - x‖ ≤
      ‖(lam n : 𝕜) • hA.resolvent (lam n) (hω n) (x - y)‖ +
        ‖(lam n : 𝕜) • hA.resolvent (lam n) (hω n) y - y‖ + ‖x - y‖ := by
    have : (lam n : 𝕜) • hA.resolvent (lam n) (hω n) x - x =
        (lam n : 𝕜) • hA.resolvent (lam n) (hω n) (x - y) +
          ((lam n : 𝕜) • hA.resolvent (lam n) (hω n) y - y) + (y - x) := by
      simp only [map_sub, smul_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    rw [norm_sub_rev]
  have hMpos : 0 < 2 * M + 1 := by linarith [hA.pos_const]
  have h3 : (2 * M + 1) * ‖x - y‖ < ε / 3 := by
    have := mul_lt_mul_of_pos_left hxy hMpos
    calc (2 * M + 1) * ‖x - y‖
        < (2 * M + 1) * (ε / (3 * (2 * M + 1))) := this
      _ = ε / 3 := by field_simp [hMpos.ne']
  linarith

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAlgebra ℝ (E →L[𝕜] E)] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- Strong convergence `A_λ x → A x` for every `x ∈ D`. -/
theorem tendsto_yosidaCLM_apply (hA : IsHYGenerator D A M ω)
    {lam : ℕ → ℝ} (hω : ∀ n, ω < lam n) (hlim : Tendsto lam atTop atTop) (x : D) :
    Tendsto (fun n : ℕ ↦ hA.yosidaCLM (lam n) (hω n) x.val) atTop (𝓝 (A x)) :=
  (hA.tendsto_smul_resolvent hω hlim (A x)).congr
    fun n ↦ (hA.yosidaCLM_apply_eq (lam n) (hω n) x).symm

omit [NormedAlgebra ℝ (E →L[𝕜] E)] in
/-- Difference estimate between commuting Yosida approximation semigroups via the mean value
inequality (no interval integral required). -/
lemma norm_exp_yosidaCLM_sub_le [CompleteSpace E] (hA : IsHYGenerator D A M ω)
    {lam mu : ℝ} (hlam : max (2 * ω) 1 ≤ lam) (hmu : max (2 * ω) 1 ≤ mu)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖NormedSpace.exp (t • hA.yosidaCLM lam (by
      linarith [le_max_left (2 * ω) 1, le_max_right (2 * ω) 1])) x -
      NormedSpace.exp (t • hA.yosidaCLM mu (by
        linarith [le_max_left (2 * ω) 1, le_max_right (2 * ω) 1])) x‖ ≤
      t * M ^ 2 * Real.exp (max (2 * ω) 0 * t) *
        ‖hA.yosidaCLM lam (by linarith [le_max_left (2 * ω) 1, le_max_right (2 * ω) 1]) x -
          hA.yosidaCLM mu (by linarith [le_max_left (2 * ω) 1, le_max_right (2 * ω) 1]) x‖ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hlam)
  have hmu0 : 0 < mu := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hmu)
  have hlamω : ω < lam := by linarith [le_max_left (2 * ω) 1, le_max_right (2 * ω) 1]
  have hmuω : ω < mu := by linarith [le_max_left (2 * ω) 1, le_max_right (2 * ω) 1]
  let A₁ := hA.yosidaCLM lam hlamω
  let A₂ := hA.yosidaCLM mu hmuω
  let γ : ℝ := max (2 * ω) 0
  have hbd : ∀ (r : ℝ), max (2 * ω) 1 ≤ r → ∀ (h : ω < r) (s : ℝ), 0 ≤ s →
      ‖NormedSpace.exp (s • hA.yosidaCLM r h)‖ ≤ M * Real.exp (γ * s) := by
    intro r hr h s hs
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hr)
    refine (hA.norm_exp_yosidaCLM_le hr0 h hs).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.pos_const.le
    have hfrac : r * ω / (r - ω) ≤ γ := by
      by_cases hω0 : 0 ≤ ω
      · have hsub : r / 2 ≤ r - ω := by linarith [le_max_left (2 * ω) 1]
        have hmul_nn : 0 ≤ r * ω := mul_nonneg hr0.le hω0
        have h1 : r * ω / (r - ω) ≤ r * ω / (r / 2) := by gcongr
        have h2 : r * ω / (r / 2) = 2 * ω := by field_simp [hr0.ne']
        rw [h2] at h1
        exact h1.trans (le_max_left _ _)
      · push Not at hω0
        have : r * ω / (r - ω) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hr0.le hω0.le) (sub_pos.mpr h).le
        exact this.trans (le_max_right _ _)
    rw [show s * r * ω / (r - ω) = (r * ω / (r - ω)) * s by ring]
    exact mul_le_mul_of_nonneg_right hfrac hs
  let g : ℝ → E := fun s ↦ (NormedSpace.exp ((t - s) • A₂) * NormedSpace.exp (s • A₁)) x
  have hcomm : Commute A₁ A₂ := hA.yosidaCLM_comm hlamω hmuω
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt g
        ((NormedSpace.exp ((t - s) • A₂) * NormedSpace.exp (s • A₁)) ((A₁ - A₂) x)) (Icc 0 t) s :=
          by
    intro s _
    have hd1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A₁))
        (NormedSpace.exp (s • A₁) * A₁) s := hasDerivAt_exp_smul_clm A₁ s
    have hd2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A₂))
        (-(NormedSpace.exp ((t - s) • A₂) * A₂)) s := by
      have hcomp := (hasDerivAt_exp_smul_clm A₂ (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      have hcomp' : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A₂))
          ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A₂) * A₂)) s := hcomp
      simpa only [neg_one_smul] using hcomp'
    let ev : (E →L[𝕜] E) →L[ℝ] E := (ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ
    have hmul_op : HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A₂) * NormedSpace.exp (r • A₁))
        (-(NormedSpace.exp ((t - s) • A₂) * A₂) * NormedSpace.exp (s • A₁) +
          NormedSpace.exp ((t - s) • A₂) * (NormedSpace.exp (s • A₁) * A₁)) s := by
      have hprod := hd2.prodMk hd1
      have hbilin := (ContinuousLinearMap.mul ℝ (E →L[𝕜] E)).isBoundedBilinearMap.hasFDerivAt
        (NormedSpace.exp ((t - s) • A₂), NormedSpace.exp (s • A₁))
      have hcomp := (hbilin.comp s hprod.hasFDerivAt).hasDerivAt
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, IsBoundedBilinearMap.deriv_apply, Function.comp_def,
        ContinuousLinearMap.mul_apply', add_comm] using hcomp
    have hmul : HasDerivAt
      (fun r : ℝ ↦ ev (NormedSpace.exp ((t - r) • A₂) * NormedSpace.exp (r • A₁)))
        (ev (-(NormedSpace.exp ((t - s) • A₂) * A₂) * NormedSpace.exp (s • A₁) +
          NormedSpace.exp ((t - s) • A₂) * (NormedSpace.exp (s • A₁) * A₁))) s := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, Function.comp_def] using (ev.hasFDerivAt.comp s hmul_op.hasFDerivAt).hasDerivAt
    have hval : ev (-(NormedSpace.exp ((t - s) • A₂) * A₂) * NormedSpace.exp (s • A₁) +
        NormedSpace.exp ((t - s) • A₂) * (NormedSpace.exp (s • A₁) * A₁)) =
        (NormedSpace.exp ((t - s) • A₂) * NormedSpace.exp (s • A₁)) ((A₁ - A₂) x) := by
      change (-(NormedSpace.exp ((t - s) • A₂) * A₂) * NormedSpace.exp (s • A₁) +
        NormedSpace.exp ((t - s) • A₂) * (NormedSpace.exp (s • A₁) * A₁)) x = _
      simp only [add_apply, neg_apply, sub_apply, mul_apply_eq_comp, map_sub]
      have hce : Commute (NormedSpace.exp (s • A₁)) A₂ :=
        commute_exp_smul_of_commute hcomm s
      have heq : A₂ (NormedSpace.exp (s • A₁) x) = NormedSpace.exp (s • A₁) (A₂ x) :=
        congrFun (congrArg DFunLike.coe hce.symm.eq) x
      rw [heq]; abel
    rw [hval] at hmul
    exact hmul.hasDerivWithinAt
  have hnorm_d : ∀ s ∈ Icc (0 : ℝ) t,
      ‖(NormedSpace.exp ((t - s) • A₂) * NormedSpace.exp (s • A₁)) ((A₁ - A₂) x)‖ ≤
        M ^ 2 * Real.exp (γ * t) * ‖(A₁ - A₂) x‖ := fun s hs ↦ by
    have hM0 : 0 ≤ M := hA.pos_const.le
    calc ‖(NormedSpace.exp ((t - s) • A₂) * NormedSpace.exp (s • A₁)) ((A₁ - A₂) x)‖
        ≤ ‖NormedSpace.exp ((t - s) • A₂) * NormedSpace.exp (s • A₁)‖ * ‖(A₁ - A₂) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖NormedSpace.exp ((t - s) • A₂)‖ * ‖NormedSpace.exp (s • A₁)‖) * ‖(A₁ - A₂) x‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((M * Real.exp (γ * (t - s))) * (M * Real.exp (γ * s))) * ‖(A₁ - A₂) x‖ := by
          have := hbd mu hmu hmuω (t - s) (sub_nonneg.mpr hs.2)
          have := hbd lam hlam hlamω s hs.1
          gcongr
      _ = M ^ 2 * (Real.exp (γ * (t - s)) * Real.exp (γ * s)) * ‖(A₁ - A₂) x‖ := by ring
      _ = M ^ 2 * Real.exp (γ * t) * ‖(A₁ - A₂) x‖ := by rw [← Real.exp_add]; ring_nf
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm_d
    (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  dsimp only [g, γ, A₁, A₂] at hmvt
  simpa only [sub_self, sub_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
    Real.norm_of_nonneg ht, sub_apply, mul_comm, mul_left_comm, mul_assoc] using hmvt

end IsHYGenerator

/-! ### 4. The Hille–Yosida generation theorem -/

/-- **General Hille–Yosida generation theorem** ([pazy1983], Theorem 1.5.3; [engel2000],
Theorem II.3.8) on an arbitrary real or complex Banach space `E`. Every operator satisfying
`IsHYGenerator D A M ω` is the exact infinitesimal generator of a unique `C₀`-semigroup `T`
with growth bound `‖T(t)‖ ≤ M * exp (ω * t)`.
Adapted; differs from [pazy1983] in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1, Theorem 5.3, Hille-Yosida theorem" (relation := adapted)]
theorem hille_yosida {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] {D : Submodule 𝕜 E} {A : D →ₗ[𝕜] E} {M ω : ℝ}
    (hA : IsHYGenerator D A M ω) :
    ∃ T : C0Semigroup 𝕜 E,
      T.HasGrowthBound M ω ∧
      T.generatorDomain = D ∧
      ∀ x : T.generatorDomain, ∃ hx : x.val ∈ D, T.generator x = A ⟨x.val, hx⟩ := by
  let +nondep : NormedAlgebra ℝ (E →L[𝕜] E) := .restrictScalars ℝ 𝕜 (E →L[𝕜] E)
  let +nondep : NormedAlgebra ℚ (E →L[𝕜] E) := .restrictScalars ℚ 𝕜 (E →L[𝕜] E)
  let lam₀ : ℝ := max (2 * ω) 1
  let lam : ℕ → ℝ := fun n ↦ lam₀ + n
  have hlam_ge : ∀ n, lam₀ ≤ lam n := fun n ↦ by
    dsimp [lam]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (hlam_ge n))
  have hlam_gt : ∀ n, ω < lam n := fun n ↦ by
    have := (le_max_left (2 * ω) 1).trans (hlam_ge n)
    have := (le_max_right (2 * ω) 1).trans (hlam_ge n)
    linarith
  have hlam_lim : Tendsto lam atTop atTop :=
    (tendsto_atTop_add_const_left atTop lam₀ tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
  let An : ℕ → E →L[𝕜] E := fun n ↦ hA.yosidaCLM (lam n) (hlam_gt n)
  let Sn : ℕ → ℝ → E →L[𝕜] E := fun n t ↦ NormedSpace.exp (t • An n)
  let γ : ℝ := max (2 * ω) 0
  have hSn_bound : ∀ n t, 0 ≤ t → ‖Sn n t‖ ≤ M * Real.exp (γ * t) := fun n t ht ↦ by
    refine (hA.norm_exp_yosidaCLM_le (hlam_pos n) (hlam_gt n) ht).trans ?_
    have hM0 : 0 ≤ M := hA.pos_const.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM0
    have hfrac : lam n * ω / (lam n - ω) ≤ γ := by
      by_cases hω0 : 0 ≤ ω
      · have hsub : lam n / 2 ≤ lam n - ω := by linarith [(le_max_left (2 * ω) 1).trans (hlam_ge n)]
        have hmul_nn : 0 ≤ lam n * ω := mul_nonneg (hlam_pos n).le hω0
        have h1 : lam n * ω / (lam n - ω) ≤ lam n * ω / (lam n / 2) := by gcongr
        have h2 : lam n * ω / (lam n / 2) = 2 * ω := by field_simp [(hlam_pos n).ne']
        rw [h2] at h1
        exact h1.trans (le_max_left _ _)
      · push Not at hω0
        exact (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hlam_pos n).le hω0.le)
          (sub_pos.mpr (hlam_gt n)).le).trans (le_max_right _ _)
    rw [show t * lam n * ω / (lam n - ω) = (lam n * ω / (lam n - ω)) * t by ring]
    exact mul_le_mul_of_nonneg_right hfrac ht
  -- Uniform Cauchy on `[0, T₀]` for every `x ∈ D`.
  have hcauchy_dom : ∀ (x : D) (T₀ : ℝ), 0 ≤ T₀ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ∀ t ∈ Icc (0 : ℝ) T₀,
        ‖Sn m t x.val - Sn n t x.val‖ < ε := fun x T₀ hT₀ ε hε ↦ by
    have hconv := hA.tendsto_yosidaCLM_apply hlam_gt hlam_lim x
    have hK_pos : 0 < T₀ * M ^ 2 * Real.exp (γ * T₀) + 1 := by
      have := hA.pos_const; positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hconv.cauchySeq
      (ε / (T₀ * M ^ 2 * Real.exp (γ * T₀) + 1)) (by positivity)
    refine ⟨N, fun m n hm hn t ht ↦ ?_⟩
    have hdiff := hA.norm_exp_yosidaCLM_sub_le (hlam_ge m) (hlam_ge n) ht.1 x.val
    have hK : t * M ^ 2 * Real.exp (γ * t) ≤ T₀ * M ^ 2 * Real.exp (γ * T₀) := by
      have hγ : 0 ≤ γ := le_max_right _ _
      gcongr
      · exact ht.2
      · exact ht.2
    have hAn : ‖An m x.val - An n x.val‖ < ε / (T₀ * M ^ 2 * Real.exp (γ * T₀) + 1) := by
      simpa only [dist_eq_norm] using hN m hm n hn
    calc ‖Sn m t x.val - Sn n t x.val‖
        ≤ t * M ^ 2 * Real.exp (γ * t) * ‖An m x.val - An n x.val‖ := hdiff
      _ ≤ (T₀ * M ^ 2 * Real.exp (γ * T₀) + 1) * ‖An m x.val - An n x.val‖ := by
          gcongr; linarith
      _ < (T₀ * M ^ 2 * Real.exp (γ * T₀) + 1) *
            (ε / (T₀ * M ^ 2 * Real.exp (γ * T₀) + 1)) := by
          exact mul_lt_mul_of_pos_left hAn hK_pos
      _ = ε := by field_simp [hK_pos.ne']
  -- Uniform Cauchy on `[0, T₀]` for ALL `x ∈ E` by density of `D` and uniform bound on `Sn`.
  have hcauchy_all : ∀ (x : E) (T₀ : ℝ), 0 ≤ T₀ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ∀ t ∈ Icc (0 : ℝ) T₀,
        ‖Sn m t x - Sn n t x‖ < ε := fun x T₀ hT₀ ε hε ↦ by
    let B : ℝ := M * Real.exp (γ * T₀)
    have hB_pos : 0 < B := mul_pos hA.pos_const (Real.exp_pos _)
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hA.dense_domain x)
      (ε / (3 * B)) (by positivity)
    rw [dist_eq_norm] at hxy
    obtain ⟨N, hN⟩ := hcauchy_dom ⟨y, hy⟩ T₀ hT₀ (ε / 3) (by positivity)
    refine ⟨N, fun m n hm hn t ht ↦ ?_⟩
    have hγ : 0 ≤ γ := le_max_right _ _
    have hM0 : 0 ≤ M := hA.pos_const.le
    have hbm : ‖Sn m t (x - y)‖ ≤ B * ‖x - y‖ :=
      ((Sn m t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hSn_bound m t ht.1).trans (by dsimp [B]; gcongr; exact ht.2)) (norm_nonneg _))
    have hbn : ‖Sn n t (x - y)‖ ≤ B * ‖x - y‖ :=
      ((Sn n t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hSn_bound n t ht.1).trans (by dsimp [B]; gcongr; exact ht.2)) (norm_nonneg _))
    have htri : ‖Sn m t x - Sn n t x‖ ≤
        ‖Sn m t (x - y)‖ + ‖Sn m t y - Sn n t y‖ + ‖Sn n t (x - y)‖ := by
      have : Sn m t x - Sn n t x = Sn m t (x - y) + (Sn m t y - Sn n t y) - Sn n t (x - y) := by
        simp only [map_sub]; abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hBxy : B * ‖x - y‖ < ε / 3 := by
      have := mul_lt_mul_of_pos_left hxy hB_pos
      calc B * ‖x - y‖ < B * (ε / (3 * B)) := this
        _ = ε / 3 := by field_simp [hB_pos.ne']
    linarith [hN m n hm hn t ht]
  let Tfun : ℝ → E → E := fun t x ↦ if 0 ≤ t then limUnder atTop fun n ↦ Sn n t x else x
  have hconv_all : ∀ {t : ℝ}, 0 ≤ t → ∀ x : E,
      Tendsto (fun n : ℕ ↦ Sn n t x) atTop (𝓝 (Tfun t x)) := fun {t} ht x ↦ by
    have hc : CauchySeq (fun n : ℕ ↦ Sn n t x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_all x t ht ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [dist_eq_norm]; exact hN m n hm hn t (right_mem_Icc.mpr ht)⟩
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
    have heq : Tfun t x = w := by simp only [Tfun, ite_eq_left ht]; exact hw.limUnder_eq
    rwa [heq]
  have hunif : ∀ (x : E) (T₀ : ℝ), 0 ≤ T₀ →
      TendstoUniformlyOn (fun n t ↦ Sn n t x) (fun t ↦ Tfun t x) atTop (Icc 0 T₀) :=
    fun x T₀ hT₀ ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_all x T₀ hT₀ (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop N] with n hn t ht
      have hlim := ((tendsto_const_nhds (x := Sn n t x)).sub (hconv_all ht.1 x)).norm
      have hle : ‖Sn n t x - Tfun t x‖ ≤ ε / 2 :=
        le_of_tendsto hlim (by
          filter_upwards [eventually_ge_atTop N] with m hm
          exact (hN n m hn hm t ht).le)
      rw [dist_comm, dist_eq_norm]
      linarith
  have hT_bound : ∀ {t : ℝ}, 0 ≤ t → ∀ x : E,
      ‖Tfun t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ := fun {t} ht x ↦ by
    have hlhs : Tendsto (fun n : ℕ ↦ ‖Sn n t x‖) atTop (𝓝 ‖Tfun t x‖) :=
      (hconv_all ht x).norm
    have hfrac_lim : Tendsto (fun n : ℕ ↦ lam n * ω / (lam n - ω)) atTop (𝓝 ω) := by
      have hrew : (fun n : ℕ ↦ lam n * ω / (lam n - ω)) =ᶠ[atTop]
          fun n : ℕ ↦ ω / (1 - ω / lam n) := by
        filter_upwards with n
        field_simp [(hlam_pos n).ne', (sub_pos.mpr (hlam_gt n)).ne']
      refine (tendsto_congr' hrew).mpr ?_
      have h0 : Tendsto (fun n : ℕ ↦ ω / lam n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlam_lim
      have hdiv : Tendsto (fun n : ℕ ↦ ω / (1 - ω / lam n)) atTop (𝓝 (ω / (1 - 0))) :=
        (tendsto_const_nhds (x := ω)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h0) (by norm_num)
      simpa only [sub_zero, div_one] using hdiv
    have hrhs : Tendsto (fun n : ℕ ↦ M * Real.exp (t * lam n * ω / (lam n - ω)) * ‖x‖)
        atTop (𝓝 (M * Real.exp (ω * t) * ‖x‖)) := by
      have hmul : Tendsto (fun n : ℕ ↦ t * lam n * ω / (lam n - ω)) atTop (𝓝 (ω * t)) := by
        have := hfrac_lim.const_mul t
        rw [mul_comm t ω] at this
        exact this.congr fun n ↦ by ring
      exact ((Real.continuous_exp.tendsto _).comp hmul).const_mul M |>.mul_const ‖x‖
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ ?_)
    exact ((Sn n t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hA.norm_exp_yosidaCLM_le (hlam_pos n) (hlam_gt n) ht)
        (norm_nonneg x))
  let Top : ℝ → E →L[𝕜] E := fun t ↦
    if ht : 0 ≤ t then
      LinearMap.mkContinuous
        { toFun := Tfun t
          map_add' := fun x y ↦ tendsto_nhds_unique (hconv_all ht (x + y))
            (((hconv_all ht x).add (hconv_all ht y)).congr fun n ↦ (map_add (Sn n t) x y).symm)
          map_smul' := fun c x ↦ tendsto_nhds_unique (hconv_all ht (c • x))
            (((hconv_all ht x).const_smul c).congr fun n ↦ (map_smul (Sn n t) c x).symm) }
        (M * Real.exp (ω * t)) (hT_bound ht)
    else 1
  have hTop_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ x : E, Top t x = Tfun t x := fun {t} ht x ↦ by
    simp [Top, ht]
  let T : C0Semigroup 𝕜 E :=
    { op := Top
      op_zero := by
        ext x
        rw [hTop_eq le_rfl]
        have h1 : Tendsto (fun n : ℕ ↦ Sn n 0 x) atTop (𝓝 x) := by
          simp [Sn, NormedSpace.exp_zero]
        exact tendsto_nhds_unique (hconv_all le_rfl x) h1
      op_add := fun s t hs ht ↦ by
        ext x
        rw [hTop_eq (add_nonneg hs ht)]
        change Tfun (s + t) x = Top s (Top t x)
        rw [hTop_eq ht x, hTop_eq hs (Tfun t x)]
        have hL := hconv_all (add_nonneg hs ht) x
        have hR : Tendsto (fun n : ℕ ↦ Sn n s (Sn n t x)) atTop (𝓝 (Tfun s (Tfun t x))) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have h1 : Tendsto (fun n : ℕ ↦ (M * Real.exp (γ * s)) * ‖Sn n t x - Tfun t x‖)
              atTop (𝓝 0) := by
            simpa only [sub_self, norm_zero, mul_zero] using
              ((hconv_all ht x).sub (tendsto_const_nhds (x := Tfun t x))).norm.const_mul
                (M * Real.exp (γ * s))
          have h2 : Tendsto (fun n : ℕ ↦ ‖Sn n s (Tfun t x) - Tfun s (Tfun t x)‖)
              atTop (𝓝 0) := by
            simpa only [sub_self, norm_zero] using
              ((hconv_all hs (Tfun t x)).sub (tendsto_const_nhds (x := Tfun s (Tfun t x)))).norm
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa only [zero_add] using h1.add h2)
          have hrew : Sn n s (Sn n t x) - Tfun s (Tfun t x) =
              Sn n s (Sn n t x - Tfun t x) + (Sn n s (Tfun t x) - Tfun s (Tfun t x)) := by
            rw [map_sub]; abel
          rw [hrew]
          exact (norm_add_le _ _).trans (add_le_add
            (((Sn n s).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hSn_bound n s hs) (norm_nonneg _)))
            le_rfl)
        have hsem : ∀ n : ℕ, Sn n (s + t) x = Sn n s (Sn n t x) := fun n ↦ by
          dsimp only [Sn]
          have hc : Commute (s • An n) (t • An n) :=
            ((Commute.refl (An n)).smul_left s).smul_right t
          rw [add_smul, NormedSpace.exp_add_of_commute hc]; rfl
        exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hsem n).symm)
      strong_continuous := fun x t ht ↦ by
        have ht0 : 0 ≤ t := ht
        have hT0 : 0 ≤ t + 1 := by linarith
        have hu := hunif x (t + 1) hT0
        have hc : ContinuousOn (fun s ↦ Tfun s x) (Icc 0 (t + 1)) :=
          hu.continuousOn ((Eventually.of_forall fun n ↦
            (((ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ).continuous.comp
              (NormedSpace.exp_continuous.comp
                (continuous_id.smul continuous_const))).continuousOn).frequently)
        have hcw : ContinuousWithinAt (fun s ↦ Top s x) (Ici 0) t := by
          have hsub : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))]
              with s hs1 hs2
            exact ⟨hs1, hs2.le⟩
          exact ((hc t ⟨ht, by linarith⟩).congr (fun s hs ↦ hTop_eq hs.1 x)
            (hTop_eq ht x)).mono_of_mem_nhdsWithin hsub
        exact hcw }
  have hTgb : T.HasGrowthBound M ω :=
    ⟨hA.pos_const, fun t ht ↦ (Top t).opNorm_le_bound (by have := hA.pos_const; positivity)
      (fun x ↦ by rw [hTop_eq ht]; exact hT_bound ht x)⟩
  -- Show `D ⊆ T.generatorDomain` and `T.generator = A` on `D`.
  have hgen_on_D : ∀ x : D, T.HasGeneratorValue x.val (A x) := fun x ↦ by
    have hint_eq : ∀ t : ℝ, 0 ≤ t → T.op t x.val - x.val = ∫ s in (0 : ℝ)..t, T.op s (A x) :=
      fun t ht ↦ by
        rcases ht.eq_or_lt with rfl | hpos
        · simp [T.op_zero]
        have hL : Tendsto (fun n : ℕ ↦ Sn n t x.val - x.val) atTop (𝓝 (T.op t x.val - x.val)) := by
          rw [show T.op t x.val = Tfun t x.val from hTop_eq ht x.val]
          exact (hconv_all ht x.val).sub (tendsto_const_nhds (x := x.val))
        have hR : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, Sn n s (An n x.val))
            atTop (𝓝 (∫ s in (0 : ℝ)..t, T.op s (A x))) := by
          have hu_Ax := hunif (A x) t ht
          have hAn_lim := hA.tendsto_yosidaCLM_apply hlam_gt hlam_lim x
          have hdiff_unif : TendstoUniformlyOn (fun n s ↦ Sn n s (An n x.val))
              (fun s ↦ T.op s (A x)) atTop (Icc 0 t) := by
            rw [Metric.tendstoUniformlyOn_iff]
            intro ε hε
            let B : ℝ := M * Real.exp (γ * t)
            have hB_pos : 0 < B := mul_pos hA.pos_const (Real.exp_pos _)
            filter_upwards
              [eventually_atTop.mpr (Metric.tendsto_atTop.mp hAn_lim (ε / (2 * B)) (by positivity)),
              Metric.tendstoUniformlyOn_iff.mp hu_Ax (ε / 2) (half_pos hε)] with n hn1 hn2 s hs
            have hγ : 0 ≤ γ := le_max_right _ _
            have hM0 : 0 ≤ M := hA.pos_const.le
            have h1 : ‖Sn n s (An n x.val - A x)‖ ≤ B * ‖An n x.val - A x‖ :=
              ((Sn n s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
                ((hSn_bound n s hs.1).trans (by dsimp [B]; gcongr; exact hs.2)) (norm_nonneg _))
            have h2 : ‖Sn n s (A x) - T.op s (A x)‖ < ε / 2 := by
              have := hn2 s hs
              rw [dist_comm, dist_eq_norm, ← hTop_eq hs.1] at this
              exact this
            have hB1 : B * ‖An n x.val - A x‖ < ε / 2 := by
              rw [← dist_eq_norm]
              calc B * dist (An n x.val) (A x) < B * (ε / (2 * B)) :=
                    mul_lt_mul_of_pos_left hn1 hB_pos
                _ = ε / 2 := by field_simp [hB_pos.ne']
            rw [dist_comm, dist_eq_norm]
            have : Sn n s (An n x.val) - T.op s (A x) =
                Sn n s (An n x.val - A x) + (Sn n s (A x) - T.op s (A x)) := by
              rw [map_sub]; abel
            rw [this]
            exact (norm_add_le _ _).trans_lt (by linarith)
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp
            (Metric.tendstoUniformlyOn_iff.mp hdiff_unif (ε / (2 * t)) (by positivity))
          refine ⟨N, fun n hn ↦ ?_⟩
          have hi1 : IntervalIntegrable (fun s ↦ Sn n s (An n x.val)) volume 0 t :=
            ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply
              continuous_const).intervalIntegrable 0 t
          have hi2 : IntervalIntegrable (fun s ↦ T.op s (A x)) volume 0 t :=
            ((T.strong_continuous (A x)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
          rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * t))
            (fun s hs ↦ by
              have hm : s ∈ Icc 0 t := ⟨(uIoc_of_le ht ▸ hs).1.le, (uIoc_of_le ht ▸ hs).2⟩
              have := hN n hn s hm
              rw [dist_comm, dist_eq_norm] at this
              exact this.le)
          rw [sub_zero, abs_of_pos hpos] at hbd
          have : ε / (2 * t) * t = ε / 2 := by field_simp [hpos.ne']
          linarith
        have hftc_n : ∀ n : ℕ, Sn n t x.val - x.val = ∫ s in (0 : ℝ)..t, Sn n s (An n x.val) :=
          fun n ↦ by
            have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
                HasDerivAt (fun r : ℝ ↦ Sn n r x.val) (Sn n s (An n x.val)) s := fun s _ ↦ by
              have h1 := hasDerivAt_exp_smul_clm (An n) s
              let ev : (E →L[𝕜] E) →L[ℝ] E :=
                (ContinuousLinearMap.apply 𝕜 E x.val).restrictScalars ℝ
              have hd := (ev.hasFDerivAt.comp s h1.hasFDerivAt).hasDerivAt
              simpa only [ev, Sn, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.toSpanSingleton_apply, one_smul,
                ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_restrictScalars',
                mul_apply_eq_comp, Function.comp_def] using hd
            have hi : IntervalIntegrable (fun s ↦ Sn n s (An n x.val)) volume 0 t :=
              ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply
                continuous_const).intervalIntegrable 0 t
            simpa [Sn, NormedSpace.exp_zero] using
              (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi).symm
        exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hftc_n n).symm)
    -- Divide the integral equation by `h > 0` and let `h → 0⁺`.
    have hcont : ContinuousOn (fun s ↦ T.op s (A x)) (Ici 0) := T.strong_continuous (A x)
    rw [C0Semigroup.HasGeneratorValue, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 le_rfl) (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hi : IntervalIntegrable (fun s ↦ T.op s (A x)) volume 0 h :=
      (hcont.mono fun _ hs ↦ (uIcc_of_le hh.1.le ▸ hs).1).intervalIntegrable
    rw [dist_eq_norm, hint_eq h hh.1.le, algebraMap_smul 𝕜 h⁻¹]
    have hsub : h⁻¹ • (∫ s in (0 : ℝ)..h, T.op s (A x)) - A x =
        h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op s (A x) - A x) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
        inv_mul_cancel₀ hh.1.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs ↦ by
      have hm : s ∈ Ioc 0 h := uIoc_of_le hh.1.le ▸ hs
      have hdx :=
        hball hm.1.le (by rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]; exact hm.2.trans_lt hh.2)
      simpa only [T.op_zero, one_apply_eq_self, dist_eq_norm] using hdx.le
    rw [sub_zero, abs_of_pos hh.1] at hbd
    have : h⁻¹ * ‖∫ s in (0 : ℝ)..h, (T.op s (A x) - A x)‖ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh.1.le)).trans_eq (by field_simp [hh.1.ne'])
    linarith
  -- Show exact domain equality `T.generatorDomain = D` via surjectivity of `λ I - A` and
  -- injectivity of `λ I - T.generator`.
  have hdom_eq : T.generatorDomain = D := by
    refine le_antisymm ?_ (fun x hx ↦ ⟨A ⟨x, hx⟩, hgen_on_D ⟨x, hx⟩⟩)
    intro x hx
    let lam1 : ℝ := ω + 1
    have hlam1 : ω < lam1 := by dsimp [lam1]; linarith
    let z : E := (lam1 : 𝕜) • x - T.generator ⟨x, hx⟩
    let y : D := ⟨hA.resolvent lam1 hlam1 z, hA.resolvent_mem_domain lam1 hlam1 z⟩
    have hy_gen : T.HasGeneratorValue y.val (A y) := hgen_on_D y
    have hy_eq : (lam1 : 𝕜) • y.val - A y = z := hA.sub_generator_resolvent lam1 hlam1 z
    have hdiff_gen : T.HasGeneratorValue (x - y.val) ((lam1 : 𝕜) • (x - y.val)) := by
      have h1 := (T.hasGeneratorValue_generator ⟨x, hx⟩).sub hy_gen
      have hval : T.generator ⟨x, hx⟩ - A y = (lam1 : 𝕜) • (x - y.val) := by
        dsimp only [z] at hy_eq
        rw [smul_sub, ← sub_eq_zero]
        have h0 : ((lam1 : 𝕜) • y.val - A y) - ((lam1 : 𝕜) • x - T.generator ⟨x, hx⟩) = 0 :=
          sub_eq_zero.mpr hy_eq
        have heq_ab : T.generator ⟨x, hx⟩ - A y - ((lam1 : 𝕜) • x - (lam1 : 𝕜) • y.val) =
            ((lam1 : 𝕜) • y.val - A y) - ((lam1 : 𝕜) • x - T.generator ⟨x, hx⟩) := by abel
        exact heq_ab.trans h0
      rw [hval] at h1
      exact h1.congr fun h ↦ by simp only [map_sub, smul_sub]; abel
    have hxy : x - y.val = 0 := T.eq_zero_of_generator_eq_smul hTgb hlam1 hdiff_gen
    exact (sub_eq_zero.mp hxy) ▸ y.property
  refine ⟨T, hTgb, hdom_eq, fun x ↦ ⟨hdom_eq ▸ x.property, ?_⟩⟩
  exact T.generator_eq_of_hasGeneratorValue (hgen_on_D ⟨x.val, hdom_eq ▸ x.property⟩)

/-- **Contractive Hille–Yosida theorem** (`M = 1, ω = 0`) ([pazy1983], Theorem 1.3.1).
Adapted; differs from [pazy1983] in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1, Theorem 3.1, contractive Hille-Yosida theorem"
  (relation := adapted)]
theorem hille_yosida_contractive {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] {D : Submodule 𝕜 E} {A : D →ₗ[𝕜] E}
    (hA : IsContractiveHY D A) :
    ∃ T : C0Semigroup 𝕜 E,
      (∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1) ∧
      T.generatorDomain = D ∧
      ∀ x : T.generatorDomain, ∃ hx : x.val ∈ D, T.generator x = A ⟨x.val, hx⟩ := by
  obtain ⟨T, ⟨_, hgb⟩, hdom, hgen⟩ := hille_yosida hA
  exact ⟨T, fun t ht ↦ by simpa only [zero_mul, Real.exp_zero, mul_one, one_mul] using hgb t ht,
    hdom, hgen⟩

end HilleYosida

/-! ### 5. The Lumer–Phillips theorem on real Banach spaces -/

section LumerPhillips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Graph of `-A` as a set-valued operator on `E`, bridging linear dissipativity to
`SetValuedOperator.IsAccretive`. -/
def toNegSetValued (D : Submodule ℝ E) (A : D →ₗ[ℝ] E) : SetValuedOperator E :=
  fun x ↦ {y : E | ∃ hx : x ∈ D, -A ⟨x, hx⟩ = y}

/-- A densely/partially defined linear operator `A : D →ₗ[ℝ] E` is **dissipative** if for
every `x ∈ D` there exists a duality-map element `f ∈ J(x)` with `f (A x) ≤ 0`. -/
def IsDissipative (D : Submodule ℝ E) (A : D →ₗ[ℝ] E) : Prop :=
  ∀ x : D, ∃ f ∈ SetValuedOperator.dualityMap (x : E), f (A x) ≤ 0

/-- Equivalence of linear dissipativity and accretivity of `-A`, via Hahn–Banach duality maps
(`SetValuedOperator.isAccretive_iff_dualityMap`). -/
theorem isDissipative_iff_isAccretive (D : Submodule ℝ E) (A : D →ₗ[ℝ] E) :
    IsDissipative D A ↔ (toNegSetValued D A).IsAccretive := by
  rw [SetValuedOperator.isAccretive_iff_dualityMap]
  constructor
  · intro h x y u v hu hv
    rcases hu with ⟨hx, rfl⟩
    rcases hv with ⟨hy, rfl⟩
    obtain ⟨f, hf, hle⟩ := h ⟨x - y, D.sub_mem hx hy⟩
    refine ⟨f, hf, ?_⟩
    have hval : (-A ⟨x, hx⟩) - (-A ⟨y, hy⟩) = -A ⟨x - y, D.sub_mem hx hy⟩ := by
      have : (⟨x, hx⟩ : D) - ⟨y, hy⟩ = ⟨x - y, D.sub_mem hx hy⟩ := rfl
      rw [← this, map_sub]; abel
    rw [hval, map_neg]
    linarith
  · intro h x
    obtain ⟨f, hf, hge⟩ := h (x := x.val) (y := 0) (u := -A x) (v := 0)
      ⟨x.property, rfl⟩ ⟨D.zero_mem, by change -A 0 = 0; simp⟩
    refine ⟨f, ?_, ?_⟩
    · simpa only [sub_zero] using hf
    · rw [sub_zero, map_neg] at hge
      linarith

/-- Metric characterization of dissipativity: `λ ‖x‖ ≤ ‖λ x - A x‖` for all `x ∈ D`, `λ > 0`. -/
theorem isDissipative_iff_norm_le (D : Submodule ℝ E) (A : D →ₗ[ℝ] E) :
    IsDissipative D A ↔ ∀ (x : D) (lam : ℝ), 0 < lam → lam * ‖(x : E)‖ ≤ ‖lam • (x : E) - A x‖ := by
  rw [isDissipative_iff_isAccretive]
  constructor
  · intro h x lam hlam
    have h1 := h (x := x.val) (y := 0) (u := -A x) (v := 0)
      ⟨x.property, rfl⟩ ⟨D.zero_mem, by change -A 0 = 0; simp⟩ lam⁻¹ (inv_pos.mpr hlam)
    simp only [sub_zero, smul_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
    rw [← norm_smul_of_nonneg hlam.le] at h2
    calc lam * ‖x.val‖ = ‖lam • x.val‖ := (norm_smul_of_nonneg hlam.le _).symm
      _ ≤ lam * ‖x.val + -(lam⁻¹ • A x)‖ := h2
      _ = ‖lam • (x.val + -(lam⁻¹ • A x))‖ := (norm_smul_of_nonneg hlam.le _).symm
      _ = ‖lam • x.val - A x‖ := by
          congr 1;
            rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, sub_eq_add_neg]
  · intro h x y u v hu hv lam hlam
    rcases hu with ⟨hx, rfl⟩
    rcases hv with ⟨hy, rfl⟩
    have h1 := h ⟨x - y, D.sub_mem hx hy⟩ lam⁻¹ (inv_pos.mpr hlam)
    have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h2
    have hrew : lam • (lam⁻¹ • (x - y) - A ⟨x - y, D.sub_mem hx hy⟩) =
        (x - y) + lam • ((-A ⟨x, hx⟩) - (-A ⟨y, hy⟩)) := by
      have : (⟨x - y, D.sub_mem hx hy⟩ : D) = ⟨x, hx⟩ - ⟨y, hy⟩ := rfl
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, this, map_sub,
        smul_sub, smul_sub, smul_neg, smul_neg]
      abel
    calc ‖x - y‖ ≤ lam * ‖lam⁻¹ • (x - y) - A ⟨x - y, D.sub_mem hx hy⟩‖ := h2
      _ = ‖lam • (lam⁻¹ • (x - y) - A ⟨x - y, D.sub_mem hx hy⟩)‖ :=
          (norm_smul_of_nonneg hlam.le _).symm
      _ = ‖(x - y) + lam • ((-A ⟨x, hx⟩) - (-A ⟨y, hy⟩))‖ := by rw [hrew]

/-- Necessity direction of Lumer–Phillips: the generator of any contraction `C₀`-semigroup
is dissipative. -/
theorem isDissipative_of_contractive_semigroup (T : C0Semigroup ℝ E)
    (hcont : ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1) :
    IsDissipative T.generatorDomain T.generator := fun x ↦ by
  obtain ⟨f, hf_norm, hf_eq⟩ := SetValuedOperator.dualityMap_nonempty x.val
  refine ⟨f, ⟨hf_norm, hf_eq⟩, ?_⟩
  have hlim : Tendsto (fun h : ℝ ↦ f (h⁻¹ • (T.op h x.val - x.val))) (𝓝[>] 0)
    (𝓝 (f (T.generator x))) :=
    (f.continuous.tendsto _).comp (T.hasGeneratorValue_generator x)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [map_smul, smul_eq_mul, map_sub, hf_eq]
  have hle : f (T.op h x.val) ≤ ‖x.val‖ ^ 2 := by
    calc f (T.op h x.val) ≤ ‖f (T.op h x.val)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖T.op h x.val‖ := f.le_opNorm _
      _ = ‖x.val‖ * ‖T.op h x.val‖ := by rw [hf_norm]
      _ ≤ ‖x.val‖ * (‖T.op h‖ * ‖x.val‖) := by gcongr; exact (T.op h).le_opNorm _
      _ ≤ ‖x.val‖ * (1 * ‖x.val‖) := by gcongr; exact hcont h hh.le
      _ = ‖x.val‖ ^ 2 := by ring
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) (sub_nonpos.mpr hle)

/-- **Lumer–Phillips generation theorem** ([pazy1983], Theorem 1.4.3; [engel2000],
Theorem II.3.15) on an arbitrary real Banach space. Reuses
`SetValuedOperator.IsAccretive.isMAccretive_of_surjective` for range invariance from a single
`λ₀ > 0` and delegates semigroup construction to `hille_yosida_contractive`.
Adapted; differs from [pazy1983] in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 1, Theorem 4.3, Lumer-Phillips theorem" (relation := adapted)]
theorem lumer_phillips [CompleteSpace E] {D : Submodule ℝ E} {A : D →ₗ[ℝ] E}
    (hdense : Dense (D : Set E)) (hdiss : IsDissipative D A)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (hsurj : ∀ z : E, ∃ x : D, lam0 • (x : E) - A x = z) :
    ∃ T : C0Semigroup ℝ E,
      (∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1) ∧
      T.generatorDomain = D ∧
      ∀ x : T.generatorDomain, ∃ hx : x.val ∈ D, T.generator x = A ⟨x.val, hx⟩ := by
  have hacc : (toNegSetValued D A).IsAccretive := (isDissipative_iff_isAccretive D A).mp hdiss
  have hsurj_acc : ∀ z : E, ∃ x u : E, u ∈ toNegSetValued D A x ∧ x + lam0⁻¹ • u = z := fun z ↦ by
    obtain ⟨x, hx⟩ := hsurj (lam0 • z)
    refine ⟨x.val, -A x, ⟨x.property, rfl⟩, ?_⟩
    have := congrArg (lam0⁻¹ • ·) hx
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul] at this
    rwa [smul_neg, ← sub_eq_add_neg]
  have hmacc : (toNegSetValued D A).IsMAccretive :=
    hacc.isMAccretive_of_surjective (inv_pos.mpr hlam0) hsurj_acc
  have hnorm_diss := (isDissipative_iff_norm_le D A).mp hdiss
  have hHY : IsContractiveHY D A :=
    { pos_const := zero_lt_one
      dense_domain := hdense
      bijective_sub := fun lam hlam ↦ by
        constructor
        · intro x y hxy
          dsimp only at hxy
          have hsub : lam • (x - y).val - A (x - y) = 0 := by
            change lam • (x.val - y.val) - A (x - y) = 0
            simp only [map_sub, smul_sub]
            have : (lam • x.val - A x) - (lam • y.val - A y) = 0 := sub_eq_zero.mpr hxy
            convert this using 1; abel
          have hle := hnorm_diss (x - y) lam hlam
          rw [hsub, norm_zero] at hle
          have h0 : ‖(x - y : D).val‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hlam
          exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h0))
        · intro z
          obtain ⟨x, u, ⟨hx, rfl⟩, heq⟩ := hmacc.2 lam⁻¹ (inv_pos.mpr hlam) (lam⁻¹ • z)
          refine ⟨⟨x, hx⟩, ?_⟩
          have := congrArg (lam • ·) heq
          simp only [smul_add, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, smul_neg] at this
          change lam • x - A ⟨x, hx⟩ = z
          rwa [sub_eq_add_neg]
      norm_iter_resolvent_le := fun lam hlam R hR n z ↦ by
        have hstep : ∀ w : E, ‖R w‖ ≤ lam⁻¹ * ‖w‖ := fun w ↦ by
          obtain ⟨x, hRx, hx⟩ := hR w
          have h1 := hnorm_diss x lam hlam
          change lam • x.val - A x = w at hx
          rw [hx, ← hRx] at h1
          have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
        have hiter : ∀ k : ℕ, ‖(R^[k]) z‖ ≤ (lam⁻¹) ^ k * ‖z‖ := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', pow_succ']
            exact (hstep _).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hlam.le)
              |>.trans_eq (by ring))
        simpa only [sub_zero, one_div, inv_pow] using hiter n }
  exact hille_yosida_contractive hHY

/-- **Lumer–Phillips equivalence**: a densely defined linear operator on a real Banach space
generates a contraction `C₀`-semigroup if and only if it is dissipative and `λ₀ I - A` is
surjective for some `λ₀ > 0`. -/
theorem lumer_phillips_iff [CompleteSpace E] {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} :
    (∃ T : C0Semigroup ℝ E,
      (∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1) ∧
      T.generatorDomain = D ∧
      ∀ x : T.generatorDomain, ∃ hx : x.val ∈ D, T.generator x = A ⟨x.val, hx⟩) ↔
    Dense (D : Set E) ∧ IsDissipative D A ∧
      ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ z : E, ∃ x : D, lam0 • (x : E) - A x = z := by
  constructor
  · rintro ⟨T, hcont, hdom, hgen⟩
    refine ⟨hdom ▸ T.dense_generatorDomain, ?_, 1, zero_lt_one, fun z ↦ ?_⟩
    · intro x
      have hx : x.val ∈ T.generatorDomain := hdom.symm ▸ x.property
      obtain ⟨hxD, heq⟩ := hgen ⟨x.val, hx⟩
      rw [← heq]
      exact isDissipative_of_contractive_semigroup T hcont ⟨x.val, hx⟩
    · -- Construct `x = ∫₀^∞ e^{-t} T(t) z dt ∈ D(A)` solving `x - A x = z`.
      have hgb : T.HasGrowthBound 1 0 :=
        ⟨zero_lt_one, fun t ht ↦ by
          simpa only [zero_mul, Real.exp_zero, mul_one, one_mul] using hcont t ht⟩
      have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) • T.op t z) (Ioi 0) volume := by
        have hc : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) • T.op t z) (Ioi 0) :=
          ((Real.continuous_exp.comp continuous_neg).continuousOn).smul
            ((T.strong_continuous z).mono Ioi_subset_Ici_self)
        refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul ‖z‖).mono'
          (hc.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
        have : ‖T.op t z‖ ≤ ‖z‖ := ((T.op t).le_opNorm z).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcont t ht.le) (norm_nonneg z))
        calc Real.exp (-t) * ‖T.op t z‖ ≤ Real.exp (-t) * ‖z‖ := by gcongr
          _ = ‖z‖ * Real.exp (-t) := by ring
      let w : E := ∫ t in Ioi (0 : ℝ), Real.exp (-t) • T.op t z
      have hw_gen : T.HasGeneratorValue w (w - z) := by
        have hexp : Tendsto (fun h : ℝ ↦ Real.exp h) (𝓝[>] 0) (𝓝 1) := by
          have hc : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
            simpa only [Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto (x := (0 : ℝ))
          exact hc.mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp h - 1)) (𝓝[>] 0) (𝓝 1) := by
          have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).mono_left
            (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun _ hh ↦ ne_of_gt hh)
          simpa [slope_def_module] using hd
        have h2 : Tendsto (fun h : ℝ ↦ Real.exp h •
            (h⁻¹ • ∫ s in (0 : ℝ)..h, Real.exp (-s) • T.op s z)) (𝓝[>] 0) (𝓝 z) := by
          have hc : ContinuousOn (fun s : ℝ ↦ Real.exp (-s) • T.op s z) (Ici 0) :=
            ((Real.continuous_exp.comp continuous_neg).continuousOn).smul (T.strong_continuous z)
          have havg : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in (0 : ℝ)..h,
              Real.exp (-s) • T.op s z) (𝓝[>] 0) (𝓝 z) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            obtain ⟨δ, hδ, hball⟩ :=
              Metric.continuousWithinAt_iff.mp (hc 0 le_rfl) (ε / 2) (half_pos hε)
            filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
            have hih : IntervalIntegrable (fun s ↦ Real.exp (-s) • T.op s z) volume 0 h :=
              (hc.mono fun _ hs ↦ (uIcc_of_le hh.1.le ▸ hs).1).intervalIntegrable
            have hsub : h⁻¹ • (∫ s in (0 : ℝ)..h, Real.exp (-s) • T.op s z) - z =
                h⁻¹ • ∫ s in (0 : ℝ)..h, (Real.exp (-s) • T.op s z - z) := by
              rw [intervalIntegral.integral_sub hih intervalIntegrable_const,
                intervalIntegral.integral_const, sub_zero, smul_sub,
                smul_smul, inv_mul_cancel₀ hh.1.ne', one_smul]
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le)]
            have hbd :=
              intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs ↦ by
              have hm : s ∈ Ioc 0 h := uIoc_of_le hh.1.le ▸ hs
              have hdx := hball hm.1.le
                (by rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]; exact hm.2.trans_lt hh.2)
              simpa only [neg_zero, Real.exp_zero, one_smul, T.op_zero,
                one_apply_eq_self, dist_eq_norm] using hdx.le
            rw [sub_zero, abs_of_pos hh.1] at hbd
            have : h⁻¹ * ‖∫ s in (0 : ℝ)..h, (Real.exp (-s) • T.op s z - z)‖ ≤ ε / 2 :=
              (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh.1.le)).trans_eq (by
                field_simp [hh.1.ne'])
            linarith
          simpa only [one_smul] using hexp.smul havg
        have hcomb : Tendsto (fun h : ℝ ↦
            (h⁻¹ * (Real.exp h - 1)) • w -
              Real.exp h • (h⁻¹ • ∫ s in (0 : ℝ)..h, Real.exp (-s) • T.op s z))
            (𝓝[>] 0) (𝓝 (w - z)) := by
          simpa only [one_smul] using (h1.smul_const w).sub h2
        refine hcomb.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        have hcomm : T.op h w =
            Real.exp h • (w - ∫ s in (0 : ℝ)..h, Real.exp (-s) • T.op s z) := by
          have hpull : T.op h w = ∫ t in Ioi (0 : ℝ), Real.exp (-t) • T.op (t + h) z := by
            rw [← (T.op h).integral_comp_comm hint]
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            rw [map_smul]; congr 1
            have := T.op_add h t hh.le ht.le; rw [add_comm] at this
            exact (congrFun (congrArg DFunLike.coe this) z).symm
          have hshift : ∫ t in Ioi (0 : ℝ), Real.exp (-t) • T.op (t + h) z =
              Real.exp h • ∫ s in Ioi h, Real.exp (-s) • T.op s z := by
            have hmp_h : MeasurePreserving (fun t : ℝ ↦ t + h)
                (volume.restrict (Ioi 0)) (volume.restrict (Ioi h)) := by
              have hvol := measurePreserving_add_right (volume : Measure ℝ) h
              refine ⟨measurable_add_const h, ?_⟩
              ext s hs
              rw [Measure.map_apply (measurable_add_const h) hs,
                Measure.restrict_apply ((measurable_add_const h) hs), Measure.restrict_apply hs]
              have hset : (fun t : ℝ ↦ t + h) ⁻¹' s ∩ Ioi 0 =
                  (fun t : ℝ ↦ t + h) ⁻¹' (Ioi h ∩ s) := by
                ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
                exact ⟨fun ⟨hs', ht'⟩ ↦ ⟨by linarith, hs'⟩, fun ⟨ht', hs'⟩ ↦ ⟨hs', by linarith⟩⟩
              rw [hset, hvol.measure_preimage_emb (measurableEmbedding_addRight h), inter_comm]
            have hcomp := hmp_h.integral_comp (measurableEmbedding_addRight h)
              (fun s : ℝ ↦ Real.exp (-s) • T.op s z)
            rw [← hcomp, ← integral_smul]
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            rw [smul_smul, ← Real.exp_add]; congr 2; ring
          have hsplit : w = (∫ s in (0 : ℝ)..h, Real.exp (-s) • T.op s z) +
              ∫ s in Ioi h, Real.exp (-s) • T.op s z := by
            have h1' := hint.mono_set Ioc_subset_Ioi_self (s := Ioc 0 h)
            have h2' := hint.mono_set (Ioi_subset_Ioi hh.le)
            dsimp only [w]
            rw [← Ioc_union_Ioi_eq_Ioi hh.le,
              setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1' h2',
              intervalIntegral.integral_of_le hh.le]
          rw [hpull, hshift, hsplit, add_sub_cancel_left]
        rw [hcomm, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul]
        module
      have hw_dom : w ∈ T.generatorDomain := ⟨w - z, hw_gen⟩
      refine ⟨⟨w, hdom ▸ hw_dom⟩, ?_⟩
      obtain ⟨_, heq⟩ := hgen ⟨w, hw_dom⟩
      rw [one_smul, ← heq, T.generator_eq_of_hasGeneratorValue hw_gen]
      abel
  · rintro ⟨hdense, hdiss, lam0, hlam0, hsurj⟩
    exact lumer_phillips hdense hdiss hlam0 hsurj

end LumerPhillips

end OptimizationDynamics
