/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Two
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Transport.MultidimBrenier

/-!
# Multidimensional Weak Continuity Equations (`23.17`)

Defines `BoundedC2Test` test functions (covering `SchwartzMap` and compactly supported `C²`
functions), the Fokker–Planck generator `fpGenerator`, and weak solutions `IsWeakFokkerPlanck`
on `EuclideanSpace ℝ (Fin d)` using Mathlib's `gradient` and `Laplacian.laplacian` (`Δ`).

Main results (`23.17`, zero diffusion `ν = 0`):
- `multidim_characteristic_continuity`: zero-diffusion continuity PDE for pushforwards along
  locally dominated measurable characteristic flows in arbitrary dimension `d`.
- `multidim_brenier_geodesic_continuity`: Eulerian continuity PDE for multidimensional
  Brenier–McCann `W₂` displacement interpolations constructed via `brenier_mccann_existence`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Gradient Laplacian

namespace OptimizationDynamics

section TestFunctions

/-- Bounded `C²` test functions on a normed real vector space `E`, providing uniform bounds on
values, first derivatives, and second derivatives. Captures both `SchwartzMap E ℝ` and compactly
supported `C²` test functions (`HasCompactSupport`). -/
structure BoundedC2Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying real-valued test function. -/
  toFun : E → ℝ
  /-- `C²` smoothness on `E`. -/
  contDiff : ContDiff ℝ 2 toFun
  /-- Uniform bound on `|toFun x|`. -/
  bound₀ : ℝ
  /-- Uniform bound on `‖fderiv ℝ toFun x‖`. -/
  bound₁ : ℝ
  /-- Uniform bound on `‖fderiv ℝ (fderiv ℝ toFun) x‖`. -/
  bound₂ : ℝ
  nonneg₀ : 0 ≤ bound₀
  nonneg₁ : 0 ≤ bound₁
  nonneg₂ : 0 ≤ bound₂
  le_bound₀ : ∀ x, |toFun x| ≤ bound₀
  le_bound₁ : ∀ x, ‖fderiv ℝ toFun x‖ ≤ bound₁
  le_bound₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ toFun) x‖ ≤ bound₂

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CoeFun (BoundedC2Test E) (fun _ ↦ E → ℝ) where
  coe := BoundedC2Test.toFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma BoundedC2Test.continuous (φ : BoundedC2Test E) : Continuous φ :=
  φ.contDiff.continuous

lemma BoundedC2Test.differentiable (φ : BoundedC2Test E) : Differentiable ℝ φ :=
  φ.contDiff.differentiable (by decide)

lemma BoundedC2Test.continuous_fderiv (φ : BoundedC2Test E) : Continuous (fderiv ℝ φ) :=
  φ.contDiff.continuous_fderiv (by decide)

lemma BoundedC2Test.differentiable_fderiv (φ : BoundedC2Test E) :
    Differentiable ℝ (fderiv ℝ φ) :=
  (φ.contDiff.fderiv_right (m := 1) (by decide)).differentiable (by decide)

lemma BoundedC2Test.continuous_fderiv_two (φ : BoundedC2Test E) :
    Continuous (fderiv ℝ (fderiv ℝ φ)) :=
  (φ.contDiff.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)

/-- Every real-valued Schwartz function defines a `BoundedC2Test` via its Schwartz seminorms. -/
def BoundedC2Test.ofSchwartz (φ : SchwartzMap E ℝ) : BoundedC2Test E where
  toFun := φ
  contDiff := φ.smooth 2
  bound₀ := (SchwartzMap.seminorm ℝ 0 0) φ
  bound₁ := (SchwartzMap.seminorm ℝ 0 1) φ
  bound₂ := (SchwartzMap.seminorm ℝ 0 2) φ
  nonneg₀ := apply_nonneg _ _
  nonneg₁ := apply_nonneg _ _
  nonneg₂ := apply_nonneg _ _
  le_bound₀ x := by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ φ x
  le_bound₁ x := by
    have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 1 x
    rwa [norm_iteratedFDeriv_one] at h
  le_bound₂ x := by
    refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg _ _) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (apply_nonneg _ _) (norm_nonneg _)) fun w ↦ ?_
    have h_app : ((fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x v) w) =
        iteratedFDeriv ℝ 2 (φ : E → ℝ) x ![v, w] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [h_app]
    have h_op := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 (φ : E → ℝ) x) ![v, w]
    have h_sem := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 2 x
    calc ‖iteratedFDeriv ℝ 2 (φ : E → ℝ) x ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 (φ : E → ℝ) x‖ * ∏ i : Fin 2, ‖![v, w] i‖ := h_op
      _ ≤ (SchwartzMap.seminorm ℝ 0 2) φ * (‖v‖ * ‖w‖) := by
          refine mul_le_mul h_sem ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (apply_nonneg _ _)
          simp [Fin.prod_univ_two]
      _ = (SchwartzMap.seminorm ℝ 0 2) φ * ‖v‖ * ‖w‖ := by ring

/-- Every compactly supported `C²` function on `E` defines a `BoundedC2Test`. -/
def BoundedC2Test.ofHasCompactSupport (φ : E → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) : BoundedC2Test E where
  toFun := φ
  contDiff := hφ
  bound₀ := max 0 (⨆ x, ‖φ x‖)
  bound₁ := max 0 (⨆ x, ‖fderiv ℝ φ x‖)
  bound₂ := max 0 (⨆ x, ‖fderiv ℝ (fderiv ℝ φ) x‖)
  nonneg₀ := le_max_left _ _
  nonneg₁ := le_max_left _ _
  nonneg₂ := le_max_left _ _
  le_bound₀ x := by
    have hbdd : BddAbove (Set.range fun y ↦ ‖φ y‖) :=
      hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
    rw [← Real.norm_eq_abs]
    exact (le_ciSup hbdd x).trans (le_max_right _ _)
  le_bound₁ x := by
    have hc₁ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by decide)
    have hsupp₁ : HasCompactSupport (fderiv ℝ φ) := hsupp.fderiv ℝ
    have hbdd : BddAbove (Set.range fun y ↦ ‖fderiv ℝ φ y‖) :=
      hc₁.norm.bddAbove_range_of_hasCompactSupport hsupp₁.norm
    exact (le_ciSup hbdd x).trans (le_max_right _ _)
  le_bound₂ x := by
    have hφ₁ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by decide)
    have hc₂ : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ₁.continuous_fderiv (by decide)
    have hsupp₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := (hsupp.fderiv ℝ).fderiv ℝ
    have hbdd : BddAbove (Set.range fun y ↦ ‖fderiv ℝ (fderiv ℝ φ) y‖) :=
      hc₂.norm.bddAbove_range_of_hasCompactSupport hsupp₂.norm
    exact (le_ciSup hbdd x).trans (le_max_right _ _)

end TestFunctions

section GeneratorAndWeakPDE

/-- Pointwise Fokker–Planck generator `inner ℝ (∇ φ(x)) (v(t, x)) + ν Δ φ(x)` on
`EuclideanSpace ℝ (Fin d)`. -/
def fpGenerator {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (gradient φ x) (v t x) + ν * Δ φ x

/-- Weak-form Fokker–Planck PDE on a time set `I ⊆ ℝ`: for every `φ : BoundedC2Test E` and
every `t ∈ I`, `fpGenerator v ν φ t` is integrable under `μ t` and
`d/dt ∫ φ dμ_t = ∫ (⟪∇ φ, v_t⟫ + ν Δ φ) dμ_t` at `t`. -/
def IsWeakFokkerPlanck {d : ℕ}
    (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ) (I : Set ℝ) : Prop :=
  ∀ (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) (t : ℝ), t ∈ I →
    Integrable (fun x ↦ fpGenerator v ν φ t x) (μ t : Measure (EuclideanSpace ℝ (Fin d))) ∧
    HasDerivAt (fun s ↦ ∫ x, φ x ∂(μ s : Measure (EuclideanSpace ℝ (Fin d))))
      (∫ x, fpGenerator v ν φ t x ∂(μ t : Measure (EuclideanSpace ℝ (Fin d)))) t

/-- Integrated weak-form Fokker–Planck identity over any time interval `a..b`. -/
theorem IsWeakFokkerPlanck.integral_sub {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν a b : ℝ} (hfp : IsWeakFokkerPlanck μ v ν (Set.uIcc a b))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hint : IntervalIntegrable
      (fun t ↦ ∫ x, fpGenerator v ν φ t x ∂(μ t : Measure (EuclideanSpace ℝ (Fin d))))
      volume a b) :
    (∫ x, φ x ∂(μ b : Measure (EuclideanSpace ℝ (Fin d)))) -
      (∫ x, φ x ∂(μ a : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ t in a..b, ∫ x, fpGenerator v ν φ t x ∂(μ t : Measure (EuclideanSpace ℝ (Fin d))) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ (hfp φ t ht).2) hint

lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x w : E) :
    inner ℝ (gradient φ x) w = fderiv ℝ φ x w := by
  rw [← InnerProductSpace.toDual_apply_apply, gradient,
    (InnerProductSpace.toDual ℝ E).apply_symm_apply]

lemma continuous_gradient_of_boundedC2Test {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : BoundedC2Test E) :
    Continuous (gradient (φ : E → ℝ)) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp φ.continuous_fderiv

lemma laplacian_eq_sum_fderiv_two {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ φ x = ∑ i : Fin d,
      (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  rfl

lemma BoundedC2Test.integrable_of_finiteMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ : BoundedC2Test E) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable φ μ := by
  refine (integrable_const φ.bound₀).mono' φ.continuous.aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using φ.le_bound₀ x

lemma BoundedC2Test.norm_laplacian_le {d : ℕ} (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ (d : ℝ) * φ.bound₂ := by
  rw [laplacian_eq_sum_fderiv_two, Real.norm_eq_abs]
  calc |∑ i : Fin d, (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i)|
      ≤ ∑ i : Fin d, |(fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i))
          (EuclideanSpace.basisFun (Fin d) ℝ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, φ.bound₂ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbi : ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 :=
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
        have h1 : |(fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i))
            (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤
            ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i)‖ * 1 := by
          rw [← hbi, ← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ≤
            ‖fderiv ℝ (fderiv ℝ φ) x‖ * 1 := by
          rw [← hbi]
          exact ContinuousLinearMap.le_opNorm _ _
        rw [mul_one] at h1 h2
        exact h1.trans (h2.trans (φ.le_bound₂ x))
    _ = (d : ℝ) * φ.bound₂ := by simp

lemma BoundedC2Test.continuous_laplacian {d : ℕ} (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    Continuous (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
  have heq : Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ ∑ i : Fin d,
      (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) :=
    funext fun x ↦ laplacian_eq_sum_fderiv_two φ x
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h1 : Continuous fun x ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.basisFun (Fin d) ℝ i) :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.comp
      φ.continuous_fderiv_two
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.comp h1

lemma BoundedC2Test.integrable_laplacian {d : ℕ}
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    Integrable (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) μ := by
  refine (integrable_const ((d : ℝ) * φ.bound₂)).mono'
    φ.continuous_laplacian.aestronglyMeasurable ?_
  filter_upwards with x
  exact φ.norm_laplacian_le x

end GeneratorAndWeakPDE

section ZeroDiffusionContinuity

/-- Pushforward flow `(μ₀).map (T t)` packaged as a `ProbabilityMeasure` curve. -/
def characteristicFlow {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : ∀ t, Measurable (T t)) (t : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨(μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (T t),
    (Measure.isProbabilityMeasure_map_iff (hT t).aemeasurable).mpr inferInstance⟩

@[simp]
lemma coe_characteristicFlow {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : ∀ t, Measurable (T t)) (t : ℝ) :
    (characteristicFlow μ₀ T hT t : Measure (EuclideanSpace ℝ (Fin d))) =
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (T t) := rfl

/-- **Multidimensional zero-diffusion continuity equation (`23.17`).**
For any dimension `d`, initial probability measure `μ₀`, and measurable flow `T : ℝ → E → E`
generated by a velocity field `v` (`∂_t T(t, x) = v(t, T(t, x))`) with locally integrable
domination around each `t ∈ I`, the pushforward curve `μ_t = (T t)_# μ₀` solves the weak-form
continuity PDE `IsWeakFokkerPlanck μ v 0 I`. This differs from the classical smooth-data
formulation of `[ambrosio2008]` by working with locally dominated measurable trajectories and
explicitly bounded `C²` test functions. -/
@[main_result, cite ambrosio2008
  "Multidimensional weak continuity equation along characteristic flows"
  (relation := adapted)]
theorem multidim_characteristic_continuity {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (T : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ)
    (hT_meas : ∀ t, Measurable (T t))
    (hv_meas : ∀ t ∈ I, Measurable (v t))
    (h_loc : ∀ t ∈ I, ∃ s ∈ 𝓝 t, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable b (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (∀ r ∈ s, ∀ x, HasDerivAt (fun τ ↦ T τ x) (v r (T r x)) r) ∧
      (∀ r ∈ s, ∀ x, ‖v r (T r x)‖ ≤ b x)) :
    IsWeakFokkerPlanck (characteristicFlow μ₀ T hT_meas) v 0 I := by
  intro φ t ht
  obtain ⟨s, hs, b, hb_int, h_deriv, h_bound⟩ := h_loc t ht
  let μ0 : Measure (EuclideanSpace ℝ (Fin d)) := μ₀
  have h_ae_deriv : ∀ᵐ x ∂μ0, ∀ r ∈ s,
      HasDerivAt (fun τ ↦ φ (T τ x)) (inner ℝ (gradient φ (T r x)) (v r (T r x))) r := by
    refine ae_of_all _ fun x r hr ↦ ?_
    have hfd := (φ.differentiable (T r x)).hasFDerivAt
    have hd := hfd.comp_hasDerivAt r (h_deriv r hr x)
    rwa [← inner_gradient_eq_fderiv] at hd
  have h_ae_bound : ∀ᵐ x ∂μ0, ∀ r ∈ s,
      ‖inner ℝ (gradient φ (T r x)) (v r (T r x))‖ ≤ φ.bound₁ * b x := by
    refine ae_of_all _ fun x r hr ↦ ?_
    rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ φ (T r x) (v r (T r x))‖
        ≤ ‖fderiv ℝ φ (T r x)‖ * ‖v r (T r x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ φ.bound₁ * b x :=
        mul_le_mul (φ.le_bound₁ _) (h_bound r hr x) (norm_nonneg _) φ.nonneg₁
  have h_meas_F : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x ↦ φ (T r x)) μ0 :=
    Filter.Eventually.of_forall fun r ↦
      (φ.continuous.measurable.comp (hT_meas r)).aestronglyMeasurable
  have h_int_F : Integrable (fun x ↦ φ (T t x)) μ0 := by
    refine (integrable_const φ.bound₀).mono'
      (φ.continuous.measurable.comp (hT_meas t)).aestronglyMeasurable ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using φ.le_bound₀ (T t x)
  have h_grad_meas : Measurable (gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (continuous_gradient_of_boundedC2Test φ).measurable
  have h_meas_y : AEStronglyMeasurable
      (fun y ↦ inner ℝ (gradient φ y) (v t y))
      ((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (T t)) :=
    (continuous_inner.measurable.comp (h_grad_meas.prodMk (hv_meas t ht))).aestronglyMeasurable
  have h_meas_F' : AEStronglyMeasurable
      (fun x ↦ inner ℝ (gradient φ (T t x)) (v t (T t x))) μ0 :=
    (continuous_inner.measurable.comp ((h_grad_meas.comp (hT_meas t)).prodMk
      ((hv_meas t ht).comp (hT_meas t)))).aestronglyMeasurable
  have h_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h_meas_F h_int_F
    h_meas_F' h_ae_bound (hb_int.const_mul φ.bound₁) h_ae_deriv
  have h_fp_eq : fpGenerator v 0 φ t = fun y ↦ inner ℝ (gradient φ y) (v t y) := by
    funext y
    simp [fpGenerator]
  have h_int_push : Integrable (fun y ↦ fpGenerator v 0 φ t y)
      ((characteristicFlow μ₀ T hT_meas t : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [coe_characteristicFlow, integrable_map_measure]
    · simp only [Function.comp_def, h_fp_eq]
      exact h_param.1
    · rw [h_fp_eq]
      exact h_meas_y
    · exact (hT_meas t).aemeasurable
  refine ⟨h_int_push, ?_⟩
  have h_lhs : (fun r ↦ ∫ y, φ y ∂(characteristicFlow μ₀ T hT_meas r :
      Measure (EuclideanSpace ℝ (Fin d)))) = fun r ↦ ∫ x, φ (T r x) ∂μ0 := by
    funext r
    rw [coe_characteristicFlow, integral_map (hT_meas r).aemeasurable
      φ.continuous.aestronglyMeasurable]
  have h_rhs : ∫ y, fpGenerator v 0 φ t y ∂(characteristicFlow μ₀ T hT_meas t :
      Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ x, inner ℝ (gradient φ (T t x)) (v t (T t x)) ∂μ0 := by
    rw [coe_characteristicFlow, integral_map (hT_meas t).aemeasurable]
    · simp only [h_fp_eq]
      rfl
    · rw [h_fp_eq]
      exact h_meas_y
  rw [h_lhs, h_rhs]
  exact h_param.2

private lemma isFiniteMeasure_withDensity_ofReal_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal |f x| := ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ = ‖f x‖ₑ := (Real.enorm_eq_ofReal_abs (f x)).symm
  exact hle.trans_lt hf.hasFiniteIntegral

private lemma rnDeriv_pushforward_integral {d : ℕ}
    (μ0 : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ0]
    (γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hγ : Measurable γ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_meas : Measurable w) (hw_int : Integrable w μ0)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_meas : Measurable g) :
    let ν := (μ0.withDensity fun x ↦ ENNReal.ofReal (w x)).map γ
    ∫ y, g y * (ν.rnDeriv (μ0.map γ) y).toReal ∂(μ0.map γ) =
      ∫ x, g (γ x) * w x ∂μ0 := by
  dsimp only
  let μt := μ0.map γ
  let W : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
  let ν := (μ0.withDensity W).map γ
  have hW_meas : Measurable W := ENNReal.continuous_ofReal.measurable.comp hw_meas
  have : IsFiniteMeasure (μ0.withDensity W) :=
    isFiniteMeasure_withDensity_ofReal_integrable hw_int
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (μ := μ0.withDensity W) (f := γ)
  have : IsFiniteMeasure μt := inferInstance
  have h_ac : ν ≪ μt := (withDensity_absolutelyContinuous μ0 W).map hγ
  have h_lhs : ∫ y, g y * (ν.rnDeriv μt y).toReal ∂μt =
      ∫ y, g y ∂(μt.withDensity (ν.rnDeriv μt)) := by
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
  change ∫ y, g y * (ν.rnDeriv μt y).toReal ∂μt = ∫ x, g (γ x) * w x ∂μ0
  rw [h_lhs, @Measure.withDensity_rnDeriv_eq _ _ ν μt
    (@Measure.haveLebesgueDecomposition_of_sigmaFinite _ _ ν μt
      inferInstance inferInstance) h_ac]
  dsimp only [ν]
  rw [integral_map hγ.aemeasurable hg_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hW_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [W, ENNReal.toReal_ofReal (hw_nonneg x), smul_eq_mul, mul_comm]

private lemma barycentric_velocity_exists {d : ℕ}
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hγ : ∀ t, Measurable (γ t)) (hu_meas : Measurable u)
    (hu_int : Integrable u (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ t, Measurable (v t)) ∧
      (∀ t (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))),
        Integrable (fun y ↦ inner ℝ (gradient φ y) (v t y))
          ((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (γ t)) ∧
        ∫ y, inner ℝ (gradient φ y) (v t y)
            ∂((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map (γ t)) =
          ∫ x, inner ℝ (gradient φ (γ t x)) (u x)
            ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let μ0 : Measure (EuclideanSpace ℝ (Fin d)) := μ₀
  let posW : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ max (u x i) 0
  let negW : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ max (-u x i) 0
  let νpos : ℝ → Fin d → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun t i ↦ (μ0.withDensity fun x ↦ ENNReal.ofReal (posW i x)).map (γ t)
  let νneg : ℝ → Fin d → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun t i ↦ (μ0.withDensity fun x ↦ ENNReal.ofReal (negW i x)).map (γ t)
  let v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t y ↦ WithLp.toLp 2 fun i ↦
      ((νpos t i).rnDeriv (μ0.map (γ t)) y).toReal -
        ((νneg t i).rnDeriv (μ0.map (γ t)) y).toReal
  have hu_coord_meas : ∀ i : Fin d, Measurable (fun x ↦ u x i) := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hu_meas
  have hu_coord : ∀ i : Fin d, Integrable (fun x ↦ u x i) μ0 := fun i ↦ by
    refine hu_int.norm.mono' (hu_coord_meas i).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact PiLp.norm_apply_le (u x) i
  have hpos_int : ∀ i : Fin d, Integrable (posW i) μ0 := fun i ↦ (hu_coord i).pos_part
  have hneg_int : ∀ i : Fin d, Integrable (negW i) μ0 := fun i ↦ (hu_coord i).neg.pos_part
  have hpos_meas : ∀ i : Fin d, Measurable (posW i) := fun i ↦
    (Continuous.max continuous_id continuous_const).measurable.comp (hu_coord_meas i)
  have hneg_meas : ∀ i : Fin d, Measurable (negW i) := fun i ↦
    (Continuous.max continuous_id continuous_const).measurable.comp (hu_coord_meas i).neg
  have hv_meas : ∀ t, Measurable (v t) := fun t ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  refine ⟨v, hv_meas, fun t φ ↦ ?_⟩
  let μt : Measure (EuclideanSpace ℝ (Fin d)) := μ0.map (γ t)
  have hg_meas : ∀ i : Fin d,
      Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ (gradient φ y) i) := fun i ↦ by
    have heq : (fun y ↦ (gradient φ y) i) =
        fun y ↦ fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i) := by
      funext y
      rw [← inner_gradient_eq_fderiv, PiLp.inner_apply]
      simp [EuclideanSpace.basisFun_apply]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous.measurable.comp
      φ.continuous_fderiv.measurable
  have hg_bound : ∀ i : Fin d, ∀ y : EuclideanSpace ℝ (Fin d), |(gradient φ y) i| ≤ φ.bound₁ := by
    intro i y
    have hnorm : |(gradient φ y) i| ≤ ‖gradient φ y‖ := PiLp.norm_apply_le (gradient φ y) i
    have hgr : ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    exact hnorm.trans (hgr ▸ φ.le_bound₁ y)
  have hterm_int : ∀ i : Fin d, Integrable (fun y ↦ (gradient φ y) i * v t y i) μt := by
    intro i
    have hfp : IsFiniteMeasure (μ0.withDensity fun x ↦ ENNReal.ofReal (posW i x)) :=
      isFiniteMeasure_withDensity_ofReal_integrable (hpos_int i)
    have hfn : IsFiniteMeasure (μ0.withDensity fun x ↦ ENNReal.ofReal (negW i x)) :=
      isFiniteMeasure_withDensity_ofReal_integrable (hneg_int i)
    have hv_i_int : Integrable (fun y ↦ v t y i) μt := by
      have h_fin_p : IsFiniteMeasure (νpos t i) :=
        Measure.isFiniteMeasure_map (μ := μ0.withDensity fun x ↦ ENNReal.ofReal (posW i x))
          (f := γ t)
      have h_fin_n : IsFiniteMeasure (νneg t i) :=
        Measure.isFiniteMeasure_map (μ := μ0.withDensity fun x ↦ ENNReal.ofReal (negW i x))
          (f := γ t)
      have hp : Integrable (fun y ↦ ((νpos t i).rnDeriv μt y).toReal) μt := by
        rw [← integrableOn_univ]
        exact Measure.integrableOn_toReal_rnDeriv h_fin_p.measure_univ_lt_top.ne
      have hn : Integrable (fun y ↦ ((νneg t i).rnDeriv μt y).toReal) μt := by
        rw [← integrableOn_univ]
        exact Measure.integrableOn_toReal_rnDeriv h_fin_n.measure_univ_lt_top.ne
      change Integrable
        (fun y ↦ ((νpos t i).rnDeriv μt y).toReal - ((νneg t i).rnDeriv μt y).toReal) μt
      exact hp.sub hn
    refine (hv_i_int.norm.const_mul φ.bound₁).mono' ?_ ?_
    · exact ((hg_meas i).mul
        ((EuclideanSpace.proj i).continuous.measurable.comp (hv_meas t))).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_bound i y) (abs_nonneg _)
  have hint_full : Integrable (fun y ↦ inner ℝ (gradient φ y) (v t y)) μt := by
    have heq : (fun y ↦ inner ℝ (gradient φ y) (v t y)) =
        fun y ↦ ∑ i : Fin d, (gradient φ y) i * v t y i := by
      funext y
      rw [PiLp.inner_apply]
      simp [mul_comm]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ hterm_int i
  refine ⟨hint_full, ?_⟩
  have hterm_eq : ∀ i : Fin d,
      ∫ y, (gradient φ y) i * v t y i ∂μt =
        ∫ x, (gradient φ (γ t x)) i * u x i ∂μ0 := fun i ↦ by
    have hfp : IsFiniteMeasure (μ0.withDensity fun x ↦ ENNReal.ofReal (posW i x)) :=
      isFiniteMeasure_withDensity_ofReal_integrable (hpos_int i)
    have hfn : IsFiniteMeasure (μ0.withDensity fun x ↦ ENNReal.ofReal (negW i x)) :=
      isFiniteMeasure_withDensity_ofReal_integrable (hneg_int i)
    have h_fin_p : IsFiniteMeasure (νpos t i) :=
      Measure.isFiniteMeasure_map (μ := μ0.withDensity fun x ↦ ENNReal.ofReal (posW i x))
        (f := γ t)
    have h_fin_n : IsFiniteMeasure (νneg t i) :=
      Measure.isFiniteMeasure_map (μ := μ0.withDensity fun x ↦ ENNReal.ofReal (negW i x))
        (f := γ t)
    have hp_rn : Integrable (fun y ↦ ((νpos t i).rnDeriv μt y).toReal) μt := by
      rw [← integrableOn_univ]
      exact Measure.integrableOn_toReal_rnDeriv h_fin_p.measure_univ_lt_top.ne
    have hn_rn : Integrable (fun y ↦ ((νneg t i).rnDeriv μt y).toReal) μt := by
      rw [← integrableOn_univ]
      exact Measure.integrableOn_toReal_rnDeriv h_fin_n.measure_univ_lt_top.ne
    have h_p_int : Integrable
        (fun y ↦ (gradient φ y) i * ((νpos t i).rnDeriv μt y).toReal) μt := by
      refine (hp_rn.norm.const_mul φ.bound₁).mono' ?_ ?_
      · exact ((hg_meas i).mul
          (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bound i y) (abs_nonneg _)
    have h_n_int : Integrable
        (fun y ↦ (gradient φ y) i * ((νneg t i).rnDeriv μt y).toReal) μt := by
      refine (hn_rn.norm.const_mul φ.bound₁).mono' ?_ ?_
      · exact ((hg_meas i).mul
          (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bound i y) (abs_nonneg _)
    have h_split : (fun y ↦ (gradient φ y) i * v t y i) =
        fun y ↦ (gradient φ y) i * ((νpos t i).rnDeriv μt y).toReal -
          (gradient φ y) i * ((νneg t i).rnDeriv μt y).toReal := by
      funext y
      simp only [v]
      ring
    rw [h_split, integral_sub h_p_int h_n_int]
    have h_pos_rn := rnDeriv_pushforward_integral μ0 (γ t) (hγ t) (posW i)
      (fun _ ↦ le_max_right _ _) (hpos_meas i) (hpos_int i) (fun y ↦ (gradient φ y) i)
      (hg_meas i)
    have h_neg_rn := rnDeriv_pushforward_integral μ0 (γ t) (hγ t) (negW i)
      (fun _ ↦ le_max_right _ _) (hneg_meas i) (hneg_int i) (fun y ↦ (gradient φ y) i)
      (hg_meas i)
    have h_xp : Integrable (fun x ↦ (gradient φ (γ t x)) i * posW i x) μ0 := by
      refine ((hpos_int i).norm.const_mul φ.bound₁).mono'
        (((hg_meas i).comp (hγ t)).mul (hpos_meas i)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_bound i _) (abs_nonneg _)
    have h_xn : Integrable (fun x ↦ (gradient φ (γ t x)) i * negW i x) μ0 := by
      refine ((hneg_int i).norm.const_mul φ.bound₁).mono'
        (((hg_meas i).comp (hγ t)).mul (hneg_meas i)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_bound i _) (abs_nonneg _)
    rw [h_pos_rn, h_neg_rn, ← integral_sub h_xp h_xn]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h_max : posW i x - negW i x = u x i := by
      dsimp only [posW, negW]
      rcases le_total (u x i) 0 with hle | hge
      · simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
      · simp [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]
    calc (gradient φ (γ t x)) i * posW i x - (gradient φ (γ t x)) i * negW i x
        = (gradient φ (γ t x)) i * (posW i x - negW i x) := by ring
      _ = (gradient φ (γ t x)) i * u x i := by rw [h_max]
  have h_sum_lhs : ∫ y, inner ℝ (gradient φ y) (v t y) ∂μt =
      ∑ i : Fin d, ∫ y, (gradient φ y) i * v t y i ∂μt := by
    have heq : (fun y ↦ inner ℝ (gradient φ y) (v t y)) =
        fun y ↦ ∑ i : Fin d, (gradient φ y) i * v t y i := by
      funext y
      rw [PiLp.inner_apply]
      simp [mul_comm]
    rw [heq, integral_finsetSum _ fun i _ ↦ hterm_int i]
  have h_sum_rhs : ∫ x, inner ℝ (gradient φ (γ t x)) (u x) ∂μ0 =
      ∑ i : Fin d, ∫ x, (gradient φ (γ t x)) i * u x i ∂μ0 := by
    have heq : (fun x ↦ inner ℝ (gradient φ (γ t x)) (u x)) =
        fun x ↦ ∑ i : Fin d, (gradient φ (γ t x)) i * u x i := by
      funext x
      rw [PiLp.inner_apply]
      simp [mul_comm]
    rw [heq]
    refine integral_finsetSum _ fun i _ ↦ ?_
    refine ((hu_coord i).norm.const_mul φ.bound₁).mono'
      (((hg_meas i).comp (hγ t)).mul (hu_coord_meas i)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg_bound i _) (abs_nonneg _)
  rw [h_sum_lhs, h_sum_rhs]
  exact Finset.sum_congr rfl fun i _ ↦ hterm_eq i

/-- **Multidimensional Brenier–McCann geodesic continuity equation (`23.17`).**
For any dimension `d` and `μ₀, ν ∈ secondMomentProbabilities (0 : E)` with `μ₀ ≪ volume`, let
`T` be the `W₂`-optimal Brenier–McCann Monge map from `brenier_mccann_existence` pushing `μ₀` to
`ν`. Then the displacement interpolation `μ_t = ((1 - t) • id + t • T)_# μ₀` connects `μ₀` to
`ν` and solves the weak-form Eulerian continuity PDE `IsWeakFokkerPlanck μ v 0 Set.univ` with a
measurable Eulerian velocity field `v` constructed by Radon–Nikodym barycentric projection of
`T - id`. This differs from `[ambrosio2008]` (which establishes continuity equations along general
absolutely continuous Wasserstein curves) by specializing to `d`-dimensional Brenier–McCann
geodesics from `brenier_mccann_existence` and constructing `v` by Radon–Nikodym disintegration. -/
@[main_result, cite ambrosio2008 "Eulerian continuity PDE for multidimensional Brenier geodesics"
  (relation := adapted)]
theorem multidim_brenier_geodesic_continuity {d : ℕ}
    {μ₀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ∈
      secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin d))) ∈
      secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hμ₀_ac : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume) :
    ∃ (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hT : Measurable T)
      (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      let γ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun t x ↦ (1 - t) • x + t • T x
      have hγ : ∀ t, Measurable (γ t) := fun t ↦
        (measurable_id.const_smul (1 - t)).add (hT.const_smul t)
      let μ_geo : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
        characteristicFlow μ₀ γ hγ
      (μ_geo 0 = μ₀ ∧ μ_geo 1 = ν) ∧
      ((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map T = ν) ∧
      ((∫⁻ x, edist x (T x) ^ 2 ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) =
        wassersteinTwoCost (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
          (ν : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      IsWeakFokkerPlanck μ_geo v 0 Set.univ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ0 : Measure E := μ₀
  let ν0 : Measure E := ν
  obtain ⟨D, ψ, _, _, _, _, hT_meas, h_map, h_uniq, h_det, _⟩ :=
    brenier_mccann_existence hμ₀ hν hμ₀_ac
  let T : E → E := gradient ψ
  let γ : ℝ → E → E := fun t x ↦ (1 - t) • x + t • T x
  have hγ : ∀ t, Measurable (γ t) := fun t ↦
    (measurable_id.const_smul (1 - t)).add (hT_meas.const_smul t)
  have hu_meas : Measurable (fun x ↦ T x - x) := hT_meas.sub measurable_id
  have h_norm_le_one_add_sq : ∀ x : E, ‖x‖ₑ ≤ 1 + edist x 0 ^ 2 := fun x ↦ by
    have h_real : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    calc ‖x‖ₑ = ENNReal.ofReal ‖x‖ := (ofReal_norm x).symm
      _ ≤ ENNReal.ofReal (1 + ‖x‖ ^ 2) := ENNReal.ofReal_le_ofReal h_real
      _ = 1 + ENNReal.ofReal ‖x‖ ^ 2 := by
          rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
            ENNReal.ofReal_pow (norm_nonneg _)]
      _ = 1 + edist x 0 ^ 2 := by rw [edist_zero_right, ofReal_norm]
  have h_id_int : Integrable (id : E → E) μ0 := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    have h_fin : (∫⁻ x : E, ‖x‖ₑ ∂μ0) < ∞ := by
      calc (∫⁻ x : E, ‖x‖ₑ ∂μ0) ≤ ∫⁻ x : E, (1 + edist x 0 ^ 2) ∂μ0 :=
            lintegral_mono h_norm_le_one_add_sq
        _ = (∫⁻ _ : E, (1 : ℝ≥0∞) ∂μ0) + ∫⁻ x : E, edist x 0 ^ 2 ∂μ0 :=
            lintegral_add_left measurable_const _
        _ = 1 + ∫⁻ x : E, edist x 0 ^ 2 ∂μ0 := by simp [measure_univ]
        _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hμ₀.2⟩
    exact h_fin
  have h_T_int : Integrable T μ0 := by
    refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
    have h_fin : (∫⁻ x : E, ‖T x‖ₑ ∂μ0) < ∞ := by
      calc (∫⁻ x : E, ‖T x‖ₑ ∂μ0) ≤ ∫⁻ x : E, (1 + edist (T x) 0 ^ 2) ∂μ0 :=
            lintegral_mono fun x ↦ h_norm_le_one_add_sq (T x)
        _ = (∫⁻ _ : E, (1 : ℝ≥0∞) ∂μ0) + ∫⁻ x : E, edist (T x) 0 ^ 2 ∂μ0 :=
            lintegral_add_left measurable_const _
        _ = 1 + ∫⁻ y : E, edist y 0 ^ 2 ∂ν0 := by
            simp only [lintegral_const, measure_univ, one_mul]
            congr 1
            change ∫⁻ x, edist (gradient ψ x) 0 ^ 2 ∂(μ₀ : Measure E) =
              ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure E)
            rw [← h_map, lintegral_map (f := fun y : E ↦ edist y 0 ^ 2) (by fun_prop) hT_meas]
        _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hν.2⟩
    exact h_fin
  have hu_int : Integrable (fun x ↦ T x - x) μ0 := h_T_int.sub h_id_int
  obtain ⟨v, _, hv_eq⟩ := barycentric_velocity_exists μ₀ γ (fun x ↦ T x - x) hγ hu_meas hu_int
  have h_opt_cost : (∫⁻ x, edist x (T x) ^ 2 ∂μ0) = wassersteinTwoCost μ0 ν0 := by
    obtain ⟨π, hπ, _⟩ := h_uniq
    have hdet := h_det π hπ.1 hπ.2
    have hprod_meas : Measurable (fun x : E ↦ (x, gradient ψ x)) :=
      measurable_id.prodMk hT_meas
    change ∫⁻ x, edist x (gradient ψ x) ^ 2 ∂(μ₀ : Measure E) = wassersteinTwoCost μ0 ν0
    rw [← hπ.2, hdet.2, lintegral_map (f := fun p : E × E ↦ edist p.1 p.2 ^ 2)
      (by fun_prop) hprod_meas]
  have h_endpoints : characteristicFlow μ₀ γ hγ 0 = μ₀ ∧
      characteristicFlow μ₀ γ hγ 1 = ν := by
    constructor
    · apply Subtype.ext
      have h0 : γ 0 = id := by
        funext x
        simp [γ]
      simp [coe_characteristicFlow, h0]
    · apply Subtype.ext
      have h1 : γ 1 = T := by
        funext x
        simp [γ]
      change (characteristicFlow μ₀ γ hγ 1 : Measure E) = (ν : Measure E)
      rw [coe_characteristicFlow, h1]
      exact h_map
  refine ⟨T, hT_meas, v, h_endpoints, h_map, h_opt_cost, ?_⟩
  intro φ t _
  have h_fp_eq : fpGenerator v 0 φ t = fun y ↦ inner ℝ (gradient φ y) (v t y) := by
    funext y
    simp [fpGenerator]
  obtain ⟨hv_int, hv_integral⟩ := hv_eq t φ
  have h_int_fp : Integrable (fun y ↦ fpGenerator v 0 φ t y)
      ((characteristicFlow μ₀ γ hγ t : Measure E)) := by
    simpa [coe_characteristicFlow, h_fp_eq] using hv_int
  refine ⟨h_int_fp, ?_⟩
  have h_lhs : (fun r ↦ ∫ y, φ y ∂(characteristicFlow μ₀ γ hγ r : Measure E)) =
      fun r ↦ ∫ x, φ (γ r x) ∂μ0 := by
    funext r
    rw [coe_characteristicFlow, integral_map (hγ r).aemeasurable φ.continuous.aestronglyMeasurable]
  have h_rhs : ∫ y, fpGenerator v 0 φ t y ∂(characteristicFlow μ₀ γ hγ t : Measure E) =
      ∫ x, inner ℝ (gradient φ (γ t x)) (T x - x) ∂μ0 := by
    rw [coe_characteristicFlow, h_fp_eq]
    exact hv_integral
  rw [h_lhs, h_rhs]
  have h_deriv : ∀ᵐ x ∂μ0, ∀ r ∈ Set.univ,
      HasDerivAt (fun τ ↦ φ (γ τ x)) (inner ℝ (gradient φ (γ r x)) (T x - x)) r := by
    refine ae_of_all _ fun x r _ ↦ ?_
    have hγ_d : HasDerivAt (fun τ ↦ γ τ x) (T x - x) r := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • x) ((-1 : ℝ) • x) r := by
        simpa using ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).smul_const x
      have h2 : HasDerivAt (fun τ : ℝ ↦ τ • T x) ((1 : ℝ) • T x) r :=
        (hasDerivAt_id r).smul_const (T x)
      convert h1.add h2 using 1
      module
    have hd := (φ.differentiable (γ r x)).hasFDerivAt.comp_hasDerivAt r hγ_d
    rwa [← inner_gradient_eq_fderiv] at hd
  have h_bound : ∀ᵐ x ∂μ0, ∀ r ∈ Set.univ,
      ‖inner ℝ (gradient φ (γ r x)) (T x - x)‖ ≤ φ.bound₁ * ‖T x - x‖ := by
    refine ae_of_all _ fun x r _ ↦ ?_
    rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ φ (γ r x) (T x - x)‖
        ≤ ‖fderiv ℝ φ (γ r x)‖ * ‖T x - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ φ.bound₁ * ‖T x - x‖ :=
        mul_le_mul_of_nonneg_right (φ.le_bound₁ _) (norm_nonneg _)
  have h_grad_meas : Measurable (gradient (φ : E → ℝ)) :=
    (continuous_gradient_of_boundedC2Test φ).measurable
  have h_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun r ↦
      (φ.continuous.measurable.comp (hγ r)).aestronglyMeasurable)
    (by
      refine (integrable_const φ.bound₀).mono'
        (φ.continuous.measurable.comp (hγ t)).aestronglyMeasurable ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using φ.le_bound₀ (γ t x))
    (continuous_inner.measurable.comp
      ((h_grad_meas.comp (hγ t)).prodMk hu_meas)).aestronglyMeasurable
    h_bound (hu_int.norm.const_mul φ.bound₁) h_deriv
  exact h_param.2

end ZeroDiffusionContinuity

end OptimizationDynamics
