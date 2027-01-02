/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Pi
import OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
public import OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness -- shake: keep
public import Mathlib.Analysis.Calculus.ContDiff.Operations -- shake: keep

/-!
# Full `d`-Dimensional Kružkov (1970) Theorem 1 and Monolithic 1D Uniqueness

This module proves:
1. **Unconditional 1D Kružkov–Kato inequality and monolithic uniqueness**
   (`kruzkov_kato_uncond`, `kruzkov_uniqueness_monolithic`): zero `hG_cont`, zero `hint_t_α`,
   zero `hint_t_kato`, zero `hkato`, zero `hflux_drop`, using genuine `L^∞ ∩ C([0, T]; L¹_loc)`
   hypotheses for all `0 ≤ t₀ ≤ t₁ ≤ T`, `0 ≤ R`.
2. **Full `d`-dimensional Kružkov (1970) Theorem 1 on `EuclideanSpace ℝ (Fin d)`** for all
   `d : ℕ`:
   - `TestFunctionND d T`: compactly supported `C¹` test functions on `(0, T) × ℝ^d`.
   - `kruzkovEntropyFluxND`: `q(k, u) = sgn(u - k) • (f u - f k) ∈ ℝ^d` with exact symmetry
     and `L`-Lipschitz norm bounds.
   - `IsKruzkovEntropySolutionND`: standard `d`-D Kružkov entropy inequality.
   - `mollifierND d δ`: `d`-D product biweight mollifier with unit mass, evenness, compact
     support, and `L¹` shift-error bound.
   - `kruzkov_doubled_mollified_nd`: genuine `(2 + 2d)`-D doubling-of-variables inequality
     derived directly from `IsKruzkovEntropySolutionND`.
   - `kruzkov_kato_nd`: genuine `d`-D diagonal Kato inequality via `L¹(ℝ × ℝ^d)` translation
     continuity.
   - `timeRem`, `coneCutoffND`, `coneTimeTestND`: globally `C¹` Euclidean-ball backward cone
     test function satisfying exact Cauchy–Schwarz flux elimination.
   - `kruzkov_l1_contraction_nd`: exact Euclidean-ball domain-of-dependence `L¹` contraction
     `∫_{B̄(x₀, R)} |u(t₁) - v(t₁)| ≤ ∫_{B̄(x₀, R + L(t₁ - t₀))} |u(t₀) - v(t₀)|` and a.e.
     uniqueness for all `d : ℕ`, `0 < R`, `0 ≤ t₀ ≤ t₁ ≤ T`.
   - `kruzkov_global_l1_contraction_nd`: global `L¹(ℝ^d)` contraction and uniqueness.
   - `kruzkov_nd_linear_advection_isEntropySolution`: genuine non-constant `d`-D traveling waves
     `u(t, x) = g(x - t • c)`.

Background references: [evans2010], [kruzkov1970], and [bressan2000].
-/

set_option linter.style.longFile 3500

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology RealInnerProductSpace
open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
open OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic

section Unconditional1D

/-- **Unconditional 1D Diagonal Kružkov–Kato Inequality** ([kruzkov1970]):
directly from `IsKruzkovEntropySolution f T u`, `IsKruzkovEntropySolution f T v`,
`AEStronglyMeasurable`, and a.e. `L^∞` bounds on `(0, T) × ℝ`.
Adapted; differs from [kruzkov1970] in formalization scope. -/
@[main_result, cite kruzkov1970 "Section 3, proof of Thm. 1 (Kato)" (relation := adapted)]
theorem kruzkov_kato_uncond {f : ℝ → ℝ} {T M L δ₀ R₀ : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
    (hL : 0 ≤ L) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (ψ : TestFunction1D T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hδ₀ : 0 < δ₀) (hT_big : 2 * δ₀ ≤ T) (hR₀ : 0 < R₀)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0) :
    let hR := R₀ + 3
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
      (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
        kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) :=
  kruzkov_kato_inequality_complete hu hv hu_meas hv_meas hM hu_bd hv_bd hL hf ψ hψ_nn
    hδ₀ hT_big hR₀ hψ_t hψ_x

/-- **Monolithic Unconditional 1D Kružkov (1970) Local `L¹`-Contraction & Uniqueness**
([kruzkov1970]): zero `hu_step`, `hv_step`, `hsupp_int`, `hint1`, `hint2`, `hkato`, `hflux_drop`,
`hineq`, `hcontr`, `hG_cont`, `hint_t_α`, `hint_t_kato`, or vacuous conjunct. Valid for all
`0 ≤ t₀ ≤ t₁ ≤ T`, `0 ≤ R`, `x₀ : ℝ`. -/
@[main_result, cite kruzkov1970 "Theorem 1 (1D autonomous)" (relation := specializes)]
theorem kruzkov_uniqueness_monolithic
    {f : ℝ → ℝ} {T M L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |u t x - u s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |v t x - v s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 →
      u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) :=
  kruzkov_l1_contraction_and_uniqueness_complete hu hv hu_meas hv_meas hu_slice hv_slice hM
    hu_bd hv_bd hu_cont hv_cont hL hR ht0 ht01 ht1 hf

end Unconditional1D

section KruzkovND

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev SpaceND (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Compactly supported `C¹` test function on `(0, T) × ℝ^d`, vanishing for `t ≤ 0`, `T ≤ t`,
and `R ≤ ‖x‖`. -/
structure TestFunctionND (d : ℕ) (T : ℝ) where
  /-- Underlying scalar function `(t, x) ↦ φ(t, x)`. -/
  toFun : ℝ → SpaceND d → ℝ
  /-- Spatial support radius. -/
  R : ℝ
  /-- Positivity of `R`. -/
  hR_pos : 0 < R
  /-- Joint `C¹` regularity on `ℝ × ℝ^d`. -/
  contDiff : ContDiff ℝ 1 (fun p : ℝ × SpaceND d ↦ toFun p.1 p.2)
  /-- Vanishing at and outside `t ≤ 0` and `T ≤ t`. -/
  supp_time : ∀ t x, (t ≤ 0 ∨ T ≤ t) → toFun t x = 0
  /-- Vanishing outside `ball 0 R` in space. -/
  supp_space : ∀ t x, R ≤ ‖x‖ → toFun t x = 0

/-- Time partial derivative `∂_t φ(t, x)`. -/
def TestFunctionND.dt {d : ℕ} {T : ℝ} (φ : TestFunctionND d T) (t : ℝ) (x : SpaceND d) : ℝ :=
  deriv (fun s ↦ φ.toFun s x) t

/-- Spatial Fréchet derivative `D_x φ(t, x) ∈ (ℝ^d)*`. -/
def TestFunctionND.dx {d : ℕ} {T : ℝ} (φ : TestFunctionND d T) (t : ℝ) (x : SpaceND d) :
    SpaceND d →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ φ.toFun t y) x

lemma TestFunctionND.hasDerivAt_time {d : ℕ} {T : ℝ} (φ : TestFunctionND d T)
    (t : ℝ) (x : SpaceND d) :
    HasDerivAt (fun s ↦ φ.toFun s x) (φ.dt t x) t := by
  have hcd := φ.contDiff.differentiable (by decide) (t, x)
  have hp : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  exact (hcd.comp t hp).hasDerivAt

lemma TestFunctionND.hasFDerivAt_space {d : ℕ} {T : ℝ} (φ : TestFunctionND d T)
    (t : ℝ) (x : SpaceND d) :
    HasFDerivAt (fun y ↦ φ.toFun t y) (φ.dx t x) x := by
  have hcd := φ.contDiff.differentiable (by decide) (t, x)
  have hp : DifferentiableAt ℝ (fun y : SpaceND d ↦ (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact (hcd.comp x hp).hasFDerivAt

lemma TestFunctionND.dt_eq_fderiv {d : ℕ} {T : ℝ} (φ : TestFunctionND d T)
    (t : ℝ) (x : SpaceND d) :
    φ.dt t x = fderiv ℝ (fun q : ℝ × SpaceND d ↦ φ.toFun q.1 q.2) (t, x) (1, 0) := by
  have hfd := (φ.contDiff.differentiable (by decide) (t, x)).hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : SpaceND d)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hfd.comp_hasDerivAt t hp).deriv

lemma TestFunctionND.dx_eq_fderiv {d : ℕ} {T : ℝ} (φ : TestFunctionND d T)
    (t : ℝ) (x : SpaceND d) (v : SpaceND d) :
    φ.dx t x v = fderiv ℝ (fun q : ℝ × SpaceND d ↦ φ.toFun q.1 q.2) (t, x) (0, v) := by
  have hfd := (φ.contDiff.differentiable (by decide) (t, x)).hasFDerivAt
  have hp : HasFDerivAt (fun y : SpaceND d ↦ (t, y))
      ((0 : SpaceND d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (SpaceND d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hc := hfd.comp x hp
  have := congrArg (fun L : SpaceND d →L[ℝ] ℝ ↦ L v) hc.fderiv
  simpa [TestFunctionND.dx, Function.comp_def] using this

lemma TestFunctionND.continuous_dt {d : ℕ} {T : ℝ} (φ : TestFunctionND d T) :
    Continuous (fun p : ℝ × SpaceND d ↦ φ.dt p.1 p.2) := by
  have heq : (fun p : ℝ × SpaceND d ↦ φ.dt p.1 p.2) =
      fun p : ℝ × SpaceND d ↦
        fderiv ℝ (fun q : ℝ × SpaceND d ↦ φ.toFun q.1 q.2) p (1, 0) :=
    funext fun ⟨t, x⟩ ↦ φ.dt_eq_fderiv t x
  rw [heq]
  exact (φ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const

lemma TestFunctionND.continuous_dx {d : ℕ} {T : ℝ} (φ : TestFunctionND d T) :
    Continuous (fun p : ℝ × SpaceND d ↦ φ.dx p.1 p.2) := by
  have heq : (fun p : ℝ × SpaceND d ↦ φ.dx p.1 p.2) =
      fun p : ℝ × SpaceND d ↦
        (fderiv ℝ (fun q : ℝ × SpaceND d ↦ φ.toFun q.1 q.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (SpaceND d)) := by
    funext ⟨t, x⟩; ext v
    simpa [ContinuousLinearMap.inr_apply] using φ.dx_eq_fderiv t x v
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ (SpaceND d) (ℝ × SpaceND d) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ (SpaceND d)) |>.continuous.comp
    (φ.contDiff.continuous_fderiv (by decide))

lemma TestFunctionND.derivs_zero_of_outside {d : ℕ} {T : ℝ} (φ : TestFunctionND d T)
    (t : ℝ) (x : SpaceND d) (hx : φ.R < ‖x‖) :
    φ.dt t x = 0 ∧ φ.dx t x = 0 := by
  have hdt : φ.dt t x = 0 := by
    have hev : (fun τ ↦ φ.toFun τ x) = fun _ ↦ 0 :=
      funext fun τ ↦ φ.supp_space τ x hx.le
    unfold TestFunctionND.dt; rw [hev, deriv_const]
  have hdx : φ.dx t x = 0 := by
    have hev : (fun y : SpaceND d ↦ φ.toFun t y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact φ.supp_space t y hy.le
    exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
  exact ⟨hdt, hdx⟩

lemma TestFunctionND.derivs_zero_of_ge {d : ℕ} {T : ℝ} (φ : TestFunctionND d T)
    (t : ℝ) (x : SpaceND d) (hx : φ.R ≤ ‖x‖) :
    φ.dt t x = 0 ∧ φ.dx t x = 0 := by
  have hdt : φ.dt t x = 0 := by
    have hev : (fun τ ↦ φ.toFun τ x) = fun _ ↦ 0 :=
      funext fun τ ↦ φ.supp_space τ x hx
    unfold TestFunctionND.dt; rw [hev, deriv_const]
  have hdx : φ.dx t x = 0 := by
    have hcont : Continuous (fun y : SpaceND d ↦ φ.dx t y) :=
      φ.continuous_dx.comp (continuous_const.prodMk continuous_id)
    by_cases hlt : φ.R < ‖x‖
    · have hev : (fun y : SpaceND d ↦ φ.toFun t y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        exact φ.supp_space t y hy.le
      exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
    · have heq : ‖x‖ = φ.R := le_antisymm (not_lt.mp hlt) hx
      have hpos : 0 < ‖x‖ := by rw [heq]; exact φ.hR_pos
      let seq : ℕ → SpaceND d := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • x
      have hseq_t : Tendsto seq atTop (𝓝 x) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have := tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          simpa [one_div] using this.const_add (1 : ℝ)
        simpa [seq] using h1.smul_const x
      have hzero_n : ∀ n : ℕ, φ.dx t (seq n) = 0 := fun n ↦ by
        have hn : φ.R < ‖seq n‖ := by
          dsimp [seq]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          nlinarith
        have hev : (fun y : SpaceND d ↦ φ.toFun t y) =ᶠ[𝓝 (seq n)] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn] with y hy
          exact φ.supp_space t y hy.le
        exact ((hasFDerivAt_const (0 : ℝ) (seq n)).congr_of_eventuallyEq hev).fderiv
      have hlim := (hcont.continuousAt.tendsto.comp hseq_t)
      have hlim0 : Tendsto (fun n : ℕ ↦ φ.dx t (seq n)) atTop (𝓝 0) := by
        simp [hzero_n]
      exact tendsto_nhds_unique hlim hlim0
  exact ⟨hdt, hdx⟩

/-- `d`-dimensional Kružkov entropy flux vector `q(k, u) = sgn(u - k) • (f u - f k)`. -/
def kruzkovEntropyFluxND {d : ℕ} (f : ℝ → SpaceND d) (k u : ℝ) : SpaceND d :=
  kruzkovSign (u - k) • (f u - f k)

lemma kruzkovEntropyFluxND_symm {d : ℕ} (f : ℝ → SpaceND d) (k u : ℝ) :
    kruzkovEntropyFluxND f k u = kruzkovEntropyFluxND f u k := by
  unfold kruzkovEntropyFluxND kruzkovSign
  by_cases hlt : k < u
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; module
  · by_cases heq : k = u
    · subst heq; simp
    · have hgt : u < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; module

lemma kruzkovEntropyFluxND_norm_le {d : ℕ} {f : ℝ → SpaceND d} {L : ℝ}
    (hf : ∀ a b : ℝ, ‖f a - f b‖ ≤ L * |a - b|) (k u : ℝ) :
    ‖kruzkovEntropyFluxND f k u‖ ≤ L * |u - k| := by
  unfold kruzkovEntropyFluxND kruzkovSign
  split_ifs
  · simpa [one_smul] using hf u k
  · simpa [one_smul, neg_smul, norm_sub_rev] using hf u k

lemma kruzkovEntropyFluxND_lip {d : ℕ} {f : ℝ → SpaceND d} {L : ℝ}
    (hf : ∀ a b : ℝ, ‖f a - f b‖ ≤ L * |a - b|) (k₁ k₂ u : ℝ) :
    ‖kruzkovEntropyFluxND f k₁ u - kruzkovEntropyFluxND f k₂ u‖ ≤ L * |k₁ - k₂| := by
  unfold kruzkovEntropyFluxND kruzkovSign
  by_cases h1 : 0 ≤ u - k₁ <;> by_cases h2 : 0 ≤ u - k₂
  · simp only [h1, h2, ↓reduceIte, one_smul]
    rw [show (f u - f k₁) - (f u - f k₂) = f k₂ - f k₁ by module, abs_sub_comm]
    exact hf k₂ k₁
  · simp only [h1, h2, ↓reduceIte, one_smul, neg_smul, sub_neg_eq_add]
    have h1' : k₁ ≤ u := by linarith
    have h2' : u < k₂ := by linarith
    calc ‖(f u - f k₁) + (f u - f k₂)‖
        ≤ ‖f u - f k₁‖ + ‖f u - f k₂‖ := norm_add_le _ _
      _ ≤ L * |u - k₁| + L * |u - k₂| := add_le_add (hf u k₁) (hf u k₂)
      _ = L * |k₁ - k₂| := by
          rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith),
            abs_of_neg (by linarith)]; ring
  · simp only [h1, h2, ↓reduceIte, one_smul, neg_smul]
    have h1' : u < k₁ := by linarith
    have h2' : k₂ ≤ u := by linarith
    rw [show -(f u - f k₁) - (f u - f k₂) = -((f u - f k₁) + (f u - f k₂)) by module, norm_neg]
    calc ‖(f u - f k₁) + (f u - f k₂)‖
        ≤ ‖f u - f k₁‖ + ‖f u - f k₂‖ := norm_add_le _ _
      _ ≤ L * |u - k₁| + L * |u - k₂| := add_le_add (hf u k₁) (hf u k₂)
      _ = L * |k₁ - k₂| := by
          rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith),
            abs_of_pos (by linarith)]; ring
  · simp only [h1, h2, ↓reduceIte, one_smul, neg_smul]
    rw [show -(f u - f k₁) - -(f u - f k₂) = f k₁ - f k₂ by module]
    exact hf k₁ k₂

lemma continuous_of_lipschitz_nd {d : ℕ} {f : ℝ → SpaceND d} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, ‖f a - f b‖ ≤ L * |a - b|) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hy
  calc ‖f y - f x‖ ≤ L * |y - x| := hf y x
    _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]

lemma measurable_kruzkovEntropyFluxND_comp {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f : ℝ → SpaceND d} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, ‖f a - f b‖ ≤ L * |a - b|)
    {g₁ g₂ : α → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun x ↦ kruzkovEntropyFluxND f (g₁ x) (g₂ x)) := by
  have hfc := continuous_of_lipschitz_nd hL hf
  unfold kruzkovEntropyFluxND
  exact (measurable_kruzkovSign.comp (hg₂.sub hg₁)).smul
    ((hfc.measurable.comp hg₂).sub (hfc.measurable.comp hg₁))

/-- Standard `d`-dimensional Kružkov (1970) entropy admissibility condition for
`∂_t u + div_x f(u) = 0` on `(0, T) × ℝ^d`. -/
def IsKruzkovEntropySolutionND {d : ℕ} (f : ℝ → SpaceND d) (T : ℝ)
    (u : ℝ → SpaceND d → ℝ) : Prop :=
  ∀ (k : ℝ) (φ : TestFunctionND d T), (∀ t x, 0 ≤ φ.toFun t x) →
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
      (kruzkovEntropy k (u t x) * φ.dt t x + φ.dx t x (kruzkovEntropyFluxND f k (u t x)))

/-- Invariance of `IsKruzkovEntropySolutionND` under a.e. equality on `(0, T) × ℝ^d`. -/
lemma isKruzkovEntropySolutionND_congr_ae {d : ℕ} {f : ℝ → SpaceND d} {T : ℝ}
    {u u' : ℝ → SpaceND d → ℝ} (hT : 0 ≤ T)
    (hu : IsKruzkovEntropySolutionND f T u)
    (hae : (fun p : ℝ × SpaceND d ↦ u' p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
      (fun p : ℝ × SpaceND d ↦ u p.1 p.2)) :
    IsKruzkovEntropySolutionND f T u' := by
  intro k φ hφ_nn
  have hcongr : ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        (kruzkovEntropy k (u' t x) * φ.dt t x + φ.dx t x (kruzkovEntropyFluxND f k (u' t x))) =
      ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        (kruzkovEntropy k (u t x) * φ.dt t x + φ.dx t x (kruzkovEntropyFluxND f k (u t x))) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp [hx]
  rw [hcongr]
  exact hu k φ hφ_nn

/-- Replace an `AEStronglyMeasurable`, a.e.-bounded function on `(0, T) × ℝ^d` by a
Borel-`Measurable`, everywhere `M`-bounded representative equal to it a.e. -/
lemma exists_measurable_bdd_ae_eq_nd {d : ℕ} {T M : ℝ} {u : ℝ → SpaceND d → ℝ} (hM : 0 ≤ M)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_bd : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M) :
    ∃ u' : ℝ → SpaceND d → ℝ,
      Measurable (fun p : ℝ × SpaceND d ↦ u' p.1 p.2) ∧
      (∀ t x, |u' t x| ≤ M) ∧
      (fun p : ℝ × SpaceND d ↦ u' p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
        (fun p : ℝ × SpaceND d ↦ u p.1 p.2) := by
  let g := hu_meas.mk (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
  have hg_meas : Measurable g := hu_meas.stronglyMeasurable_mk.measurable
  have hg_ae := hu_meas.ae_eq_mk
  refine ⟨fun t x ↦ max (-M) (min M (g (t, x))),
    measurable_const.max (measurable_const.min hg_meas), fun t x ↦ ?_, ?_⟩
  · rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hu_bd, hg_ae] with p hp hgp
    have hgp' : g p = u p.1 p.2 := hgp.symm
    change max (-M) (min M (g p)) = u p.1 p.2
    rw [hgp']
    have hle := abs_le.mp hp
    rw [min_eq_right hle.2, max_eq_right hle.1]

/-- Convert slice-wise a.e. bounds on `ℝ^d` into a joint product-measure a.e. bound. -/
lemma ae_prod_abs_le_of_slice_nd {d : ℕ} {T M : ℝ} {w : ℝ → SpaceND d → ℝ}
    (hw_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ w p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hw_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpaceND d ∂volume, |w t x| ≤ M) :
    ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |w p.1 p.2| ≤ M := by
  let g := hw_meas.mk (fun p : ℝ × SpaceND d ↦ w p.1 p.2)
  have hg_meas : Measurable g := hw_meas.stronglyMeasurable_mk.measurable
  have hg_ae : (fun p : ℝ × SpaceND d ↦ w p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
      g := hw_meas.ae_eq_mk
  have hg_bd : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |g p| ≤ M := by
    have hset : MeasurableSet {p : ℝ × SpaceND d | |g p| ≤ M} :=
      measurableSet_le (continuous_abs.measurable.comp hg_meas) measurable_const
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × SpaceND d ↦ |g p| ≤ M) hset]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ae_of_ae_prod hg_ae]
      with t ht hgt
    filter_upwards [hw_bd t (Ioc_subset_Icc_self ht), hgt] with x hbx hgx
    have hgx' : g (t, x) = w t x := hgx.symm
    rwa [hgx']
  filter_upwards [hg_bd, hg_ae] with p hbp hgp
  rwa [hgp]

/-- `d`-dimensional product biweight mollifier `ρ_δ^d(z) = ∏ i, mollifier δ (z i)`. -/
def mollifierND (d : ℕ) (δ : ℝ) (z : SpaceND d) : ℝ :=
  ∏ i : Fin d, mollifier δ (z i)

lemma contDiff_mollifierND {d : ℕ} {δ : ℝ} : ContDiff ℝ 1 (mollifierND d δ) := by
  have haux : ∀ s : Finset (Fin d),
      ContDiff ℝ 1 (fun z : SpaceND d ↦ ∏ i ∈ s, mollifier δ (z i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ 1 fun _ : SpaceND d ↦ (1 : ℝ))
    | insert a s ha ih =>
      have heq : (fun z : SpaceND d ↦ ∏ i ∈ insert a s, mollifier δ (z i)) =
          fun z ↦ mollifier δ (z a) * ∏ i ∈ s, mollifier δ (z i) :=
        funext fun z ↦ Finset.prod_insert ha
      rw [heq]
      have ha_cd : ContDiff ℝ 1 (fun z : SpaceND d ↦ mollifier δ (z a)) :=
        contDiff_mollifier.comp (EuclideanSpace.proj (𝕜 := ℝ) a : SpaceND d →L[ℝ] ℝ).contDiff
      exact ha_cd.mul ih
  exact haux Finset.univ

lemma mollifierND_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : SpaceND d) :
    0 ≤ mollifierND d δ z :=
  Finset.prod_nonneg fun _ _ ↦ mollifier_nonneg hδ _

lemma mollifierND_even {d : ℕ} {δ : ℝ} (z : SpaceND d) :
    mollifierND d δ (-z) = mollifierND d δ z := by
  unfold mollifierND
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact mollifier_even δ (z i)

lemma fderiv_mollifierND_neg {d : ℕ} {δ : ℝ} (z : SpaceND d) (v : SpaceND d) :
    fderiv ℝ (mollifierND d δ) (-z) v = -fderiv ℝ (mollifierND d δ) z v := by
  have h1 := ((contDiff_mollifierND (d := d) (δ := δ)).differentiable (by decide) (-z)).hasFDerivAt
  have hneg : HasFDerivAt (fun y : SpaceND d ↦ -y) (-ContinuousLinearMap.id ℝ (SpaceND d)) z :=
    (hasFDerivAt_id z).neg
  have hcomp : HasFDerivAt (fun y : SpaceND d ↦ mollifierND d δ (-y))
      (fderiv ℝ (mollifierND d δ) (-z) ∘L (-ContinuousLinearMap.id ℝ (SpaceND d))) z :=
    h1.comp z hneg
  have heq : (fun y : SpaceND d ↦ mollifierND d δ (-y)) = mollifierND d δ :=
    funext mollifierND_even
  rw [heq] at hcomp
  have h2 := ((contDiff_mollifierND (d := d) (δ := δ)).differentiable (by decide) z).hasFDerivAt
  have := congrArg (fun L : SpaceND d →L[ℝ] ℝ ↦ L v) (hcomp.unique h2)
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at this
  linarith

lemma mollifierND_eq_zero_of_coord_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : SpaceND d}
    {i : Fin d} (hi : δ ≤ |z i|) : mollifierND d δ z = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (mollifier_eq_zero_of_le hδ hi)

lemma norm_le_of_mollifierND_ne_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : SpaceND d}
    (hz : mollifierND d δ z ≠ 0) : ‖z‖ ≤ Real.sqrt d * δ := by
  have hc : ∀ i : Fin d, |z i| < δ := fun i ↦ by
    by_contra hge; push Not at hge; exact hz (mollifierND_eq_zero_of_coord_le hδ hge)
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt d * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖z i‖ ^ 2
        ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [hc i, abs_nonneg (z i)]) (hc i).le
      _ = (d : ℝ) * δ ^ 2 := by simp
  nlinarith [norm_nonneg z, mul_nonneg (Real.sqrt_nonneg d) hδ.le]

lemma mollifierND_eq_zero_of_norm_gt {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : SpaceND d}
    (hz : Real.sqrt d * δ < ‖z‖) : mollifierND d δ z = 0 := by
  by_contra hne
  exact (not_le_of_gt hz) (norm_le_of_mollifierND_ne_zero hδ hne)

lemma mollifierND_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : SpaceND d) :
    mollifierND d δ z ≤ δ⁻¹ ^ d := by
  unfold mollifierND
  have h1 : ∀ i : Fin d, mollifier δ (z i) ≤ δ⁻¹ := fun i ↦ by
    have := mollifier_abs_le hδ (z i)
    rwa [abs_of_nonneg (mollifier_nonneg hδ _)] at this
  have haux : ∀ s : Finset (Fin d), ∏ i ∈ s, mollifier δ (z i) ≤ ∏ _i ∈ s, δ⁻¹ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (h1 a) ih
        (Finset.prod_nonneg fun i _ ↦ mollifier_nonneg hδ (z i)) (inv_pos.mpr hδ).le
  exact (haux Finset.univ).trans_eq (by simp)

lemma integral_mollifier_eq_one_univ {δ : ℝ} (hδ : 0 < δ) :
    ∫ r : ℝ, mollifier δ r = 1 := by
  have h1 : ∫ r : ℝ, mollifier δ r = ∫ r in Ioc (-δ) δ, mollifier δ r := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
    have hge : δ ≤ |r| := by
      by_contra hlt; push Not at hlt
      have habs := abs_lt.mp hlt
      exact hr ⟨habs.1, habs.2.le⟩
    exact mollifier_eq_zero_of_le hδ hge
  rw [h1, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ), integral_mollifier_eq_one hδ]

lemma integral_mollifierND_eq_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : SpaceND d, mollifierND d δ z = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have h1 := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (mollifierND d δ)
  have h2 : ∫ y : Fin d → ℝ, ∏ i : Fin d, mollifier δ (y i) =
      ∏ i : Fin d, ∫ r : ℝ, mollifier δ r :=
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ : Fin d ↦ mollifier δ)
  have h3 : (∫ z : SpaceND d, mollifierND d δ z) =
      ∫ y : Fin d → ℝ, ∏ i : Fin d, mollifier δ (y i) := by
    simpa [mollifierND] using h1.symm
  rw [h3, h2]
  simp [integral_mollifier_eq_one_univ hδ]

lemma integral_mollifierND_shift_eq_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : SpaceND d) :
    ∫ y : SpaceND d, mollifierND d δ (x - y) = 1 := by
  have hmp := (volume : Measure (SpaceND d)).measurePreserving_sub_left x
  rw [hmp.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (mollifierND d δ)]
  exact integral_mollifierND_eq_one hδ

lemma integral_mollifierND_shift_set_le_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : SpaceND d) (S : Set (SpaceND d)) :
    ∫ y in S, mollifierND d δ (x - y) ≤ 1 := by
  have hi : Integrable (fun y : SpaceND d ↦ mollifierND d δ (x - y)) volume := by
    refine ((contDiff_mollifierND (d := d) (δ := δ)).continuous.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x (Real.sqrt d * δ)) fun y hy ↦ ?_
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact norm_le_of_mollifierND_ne_zero hδ hy
  exact (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ mollifierND_nonneg hδ _)
    ).trans_eq (integral_mollifierND_shift_eq_one hδ x)

lemma integrable_mollifierND_shift {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : SpaceND d) :
    Integrable (fun y : SpaceND d ↦ mollifierND d δ (x - y)) volume := by
  refine ((contDiff_mollifierND (d := d) (δ := δ)).continuous.comp
    (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x (Real.sqrt d * δ)) fun y hy ↦ ?_
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact norm_le_of_mollifierND_ne_zero hδ hy

lemma integrable_mollifier_shift_univ {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Integrable (fun s : ℝ ↦ mollifier δ (t - s)) volume := by
  refine (contDiff_mollifier.continuous.comp
    (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t - δ) (b := t + δ))
    fun s hs ↦ ?_
  by_contra hnot
  have hge : δ ≤ |t - s| := by
    by_cases hl : s < t - δ
    · rw [abs_of_nonneg (by linarith)]; linarith
    · push Not at hl
      have hgr : t + δ < s := by by_contra hle; push Not at hle; exact hnot ⟨hl, hle⟩
      rw [abs_of_neg (by linarith)]; linarith
  exact hs (mollifier_eq_zero_of_le hδ hge)

/-- `d`-dimensional `L¹` translation continuity on `ℝ × ℝ^d`. -/
lemma integrable_translation_tendsto_zero_nd {d : ℕ} {w : ℝ × SpaceND d → ℝ}
    (hw : Integrable w volume) :
    Tendsto (fun h : ℝ × SpaceND d ↦ ∫ p : ℝ × SpaceND d, |w (p + h) - w p|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgc, hwg, hg_cont, hgi⟩ :=
    hw.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by linarith)
  set K := tsupport g
  set K' := Metric.cthickening 1 K
  have hK'_cpt : IsCompact K' := hgc.cthickening
  have hK'_fin : volume K' < ⊤ := hK'_cpt.measure_lt_top
  set M := (volume K').toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hg_uc := hgc.uniformContinuous_of_continuous hg_cont
  have hη_pos : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (2 * (M + 1))) hη_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × SpaceND d) (lt_min hδ_pos one_pos)] with h hh
  have hh_lt : ‖h‖ < min δ 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_δ : ‖h‖ < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_1 : ‖h‖ < 1 := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have hmp : MeasurePreserving (fun p : ℝ × SpaceND d ↦ p + h) volume volume :=
    (measurePreserving_add_right volume h.1).prod (measurePreserving_add_right volume h.2)
  have hw_sh := hmp.integrable_comp_of_integrable hw
  have hg_sh := hmp.integrable_comp_of_integrable hgi
  have htri_pt : ∀ p, |w (p + h) - w p| ≤
      |w (p + h) - g (p + h)| + |g (p + h) - g p| + |g p - w p| := fun p ↦ by
    have := abs_sub_le (w (p + h)) (g (p + h)) (w p)
    have := abs_sub_le (g (p + h)) (g p) (w p)
    linarith
  have hi1 := (hw_sh.sub hg_sh).norm
  have hi2 := (hg_sh.sub hgi).norm
  have hi3 := (hgi.sub hw).norm
  have hI1 : ∫ p, |w (p + h) - g (p + h)| ≤ ε / 4 := by
    have heq := hmp.integral_comp (MeasurableEquiv.addRight h).measurableEmbedding
      (fun p ↦ |w p - g p|)
    rw [heq]; exact hwg
  have hI3 : ∫ p, |g p - w p| ≤ ε / 4 := by
    simpa [abs_sub_comm] using hwg
  have hI2 : ∫ p, |g (p + h) - g p| < ε / 2 := by
    have hi_ind : Integrable (K'.indicator (fun _ : ℝ × SpaceND d ↦ ε / (2 * (M + 1)))) volume :=
      (integrableOn_const hK'_fin.ne).integrable_indicator hK'_cpt.isClosed.measurableSet
    have hbd_pt : ∀ p, |g (p + h) - g p| ≤ K'.indicator (fun _ ↦ ε / (2 * (M + 1))) p :=
      fun p ↦ by
        by_cases hp : p ∈ K'
        · rw [Set.indicator_of_mem hp]
          exact (hδ_uc (by simpa [dist_eq_norm, add_sub_cancel_left] using hh_δ)).le
        · rw [Set.indicator_of_notMem hp]
          have hnot1 : p ∉ K := fun hk ↦ hp (Metric.self_subset_cthickening K hk)
          have hnot2 : p + h ∉ K := fun hk ↦ hp <|
            Metric.mem_cthickening_iff.mpr <| le_trans (Metric.infEDist_le_edist_of_mem hk) <| by
              rw [edist_dist, dist_eq_norm, show p - (p + h) = -h by abel, norm_neg]
              exact ENNReal.ofReal_le_ofReal hh_1.le
          simp [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2]
    have hle : ∫ p, |g (p + h) - g p| ≤ M * (ε / (2 * (M + 1))) := by
      calc ∫ p, |g (p + h) - g p|
          ≤ ∫ p, K'.indicator (fun _ ↦ ε / (2 * (M + 1))) p := integral_mono hi2 hi_ind hbd_pt
        _ = M * (ε / (2 * (M + 1))) := by
            rw [integral_indicator_const _ hK'_cpt.isClosed.measurableSet, smul_eq_mul]; rfl
    have hstrict : M * (ε / (2 * (M + 1))) < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_right (by linarith : M < M + 1) hη_pos
      have h2 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
        field_simp [(by linarith : M + 1 ≠ 0)]
      linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc ∫ p, |w (p + h) - w p|
      ≤ ∫ p, ((|w (p + h) - g (p + h)| + |g (p + h) - g p|) + |g p - w p|) :=
        integral_mono (hw_sh.sub hw).norm ((hi1.add hi2).add hi3) htri_pt
    _ = (∫ p, |w (p + h) - g (p + h)|) + (∫ p, |g (p + h) - g p|) + (∫ p, |g p - w p|) := by
        have ha := integral_add (hi1.add hi2) hi3
        have hb := integral_add hi1 hi2
        simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] at ha hb
        linarith
    _ < ε := by linarith

/-- `(2 + 2d)`-dimensional Fubini/Tonelli shift-error bound for `mollifier * mollifierND`. -/
lemma mollifierND_shift_l1_error_le {d : ℕ} {T hR δ M η_tr : ℝ}
    {w : ℝ × SpaceND d → ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hwm : Measurable w) (hw_bd : ∀ p, |w p| ≤ M)
    (hw_int : Integrable w volume)
    (htr : ∀ h ∈ Ioc (-δ) δ ×ˢ closedBall (0 : SpaceND d) (Real.sqrt d * δ),
      ∫ p : ℝ × SpaceND d, |w (p + h) - w p| ≤ η_tr) :
    let μ := (volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (closedBall (0 : SpaceND d) hR))
    ∫ p : (ℝ × SpaceND d) × (ℝ × SpaceND d),
      |w p.2 - w p.1| * (mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2))
      ∂(μ.prod μ) ≤ η_tr := by
  intro μ
  let μh : Measure (ℝ × SpaceND d) :=
    (volume.restrict (Ioc (-δ) δ)).prod (volume.restrict (closedBall (0 : SpaceND d)
      (Real.sqrt d * δ)))
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : SpaceND d) hR)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : SpaceND d) (Real.sqrt d * δ))) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have : IsFiniteMeasure μh := by dsimp [μh]; infer_instance
  let Kρ : ℝ × SpaceND d → ℝ × SpaceND d → ℝ :=
    fun p q ↦ mollifier δ (p.1 - q.1) * mollifierND d δ (p.2 - q.2)
  have hK_nn : ∀ p q, 0 ≤ Kρ p q := fun _ _ ↦
    mul_nonneg (mollifier_nonneg hδ _) (mollifierND_nonneg hδ _)
  have hK_bd : ∀ p q, Kρ p q ≤ δ⁻¹ * δ⁻¹ ^ d := fun p q ↦ by
    have h1 := mollifier_abs_le hδ (p.1 - q.1)
    rw [abs_of_nonneg (mollifier_nonneg hδ _)] at h1
    exact mul_le_mul h1 (mollifierND_le hδ _) (mollifierND_nonneg hδ _) (inv_pos.mpr hδ).le
  have hm_rh : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
      mollifier δ p.2.1 * mollifierND d δ p.2.2) :=
    (contDiff_mollifier.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
      ((contDiff_mollifierND (d := d) (δ := δ)).continuous.measurable.comp
        (measurable_snd.comp measurable_snd))
  have hm_K : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ Kρ p.1 p.2) :=
    (contDiff_mollifier.continuous.measurable.comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
      ((contDiff_mollifierND (d := d) (δ := δ)).continuous.measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
  have hi_lhs : Integrable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
      |w p.2 - w p.1| * Kρ p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound
      ((measurable_abs_sub (hwm.comp measurable_snd) (hwm.comp measurable_fst)).mul
        hm_K).aestronglyMeasurable (2 * M * (δ⁻¹ * δ⁻¹ ^ d))
      (Eventually.of_forall fun ⟨p, q⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn p q)]
        exact mul_le_mul (by linarith [abs_sub (w q) (w p), hw_bd q, hw_bd p])
          (hK_bd p q) (hK_nn p q) (by positivity))
  have hi_rhs : Integrable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
      |w (p.1 + p.2) - w p.1| * (mollifier δ p.2.1 * mollifierND d δ p.2.2)) (μ.prod μh) :=
    Integrable.of_bound
      ((measurable_abs_sub (hwm.comp (measurable_fst.add measurable_snd))
          (hwm.comp measurable_fst)).mul hm_rh).aestronglyMeasurable (2 * M * (δ⁻¹ * δ⁻¹ ^ d))
      (Eventually.of_forall fun ⟨p, h⟩ ↦ by
        have hnn : 0 ≤ mollifier δ h.1 * mollifierND d δ h.2 :=
          mul_nonneg (mollifier_nonneg hδ _) (mollifierND_nonneg hδ _)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hnn]
        have hkb : mollifier δ h.1 * mollifierND d δ h.2 ≤ δ⁻¹ * δ⁻¹ ^ d := by
          have h1 := mollifier_abs_le hδ h.1
          rw [abs_of_nonneg (mollifier_nonneg hδ _)] at h1
          exact mul_le_mul h1 (mollifierND_le hδ _) (mollifierND_nonneg hδ _) (inv_pos.mpr hδ).le
        exact mul_le_mul (by linarith [abs_sub (w (p + h)) (w p), hw_bd (p + h), hw_bd p])
          hkb hnn (by positivity))
  have hinner : ∀ p : ℝ × SpaceND d,
      ∫ q, |w q - w p| * Kρ p q ∂μ ≤
      ∫ h, |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2) ∂μh := fun p ↦ by
    have hi_all : Integrable (fun q ↦ |w q - w p| * Kρ p q) volume :=
      (((integrable_mollifier_shift_univ hδ p.1).mul_prod
          (integrable_mollifierND_shift hδ p.2)).const_mul (2 * M)).mono'
        ((measurable_abs_sub hwm measurable_const).mul
          ((contDiff_mollifier.continuous.comp (continuous_const.sub continuous_fst)).mul
           ((contDiff_mollifierND (d := d) (δ := δ)).continuous.comp
             (continuous_const.sub continuous_snd))).measurable).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn p q)]
          exact mul_le_mul_of_nonneg_right
            (by linarith [abs_sub (w q) (w p), hw_bd q, hw_bd p]) (hK_nn p q))
    have hs1 : ∫ q, |w q - w p| * Kρ p q ∂μ ≤
        ∫ q, |w q - w p| * Kρ p q ∂(volume : Measure (ℝ × SpaceND d)) := by
      dsimp [μ]; rw [Measure.prod_restrict]
      exact setIntegral_le_integral hi_all
        (Eventually.of_forall fun q ↦ mul_nonneg (abs_nonneg _) (hK_nn p q))
    have hmp : MeasurePreserving (fun h : ℝ × SpaceND d ↦ p + h) volume volume :=
      (measurePreserving_add_left volume p.1).prod (measurePreserving_add_left volume p.2)
    have hchg : ∫ q, |w q - w p| * Kρ p q ∂(volume : Measure (ℝ × SpaceND d)) =
        ∫ h, |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2)
          ∂(volume : Measure (ℝ × SpaceND d)) := by
      have h1 := hmp.integral_comp (MeasurableEquiv.addLeft p).measurableEmbedding
        (fun q ↦ |w q - w p| * Kρ p q)
      have h2 : (fun h : ℝ × SpaceND d ↦ |w (p + h) - w p| * Kρ p (p + h)) =
          fun h ↦ |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2) := by
        funext h; dsimp [Kρ]
        rw [show p.1 - (p.1 + h.1) = -h.1 by ring, show p.2 - (p.2 + h.2) = -h.2 by abel,
          mollifier_even, mollifierND_even]
      rw [← h2]; exact h1.symm
    have hsupp : ∫ h, |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2)
          ∂(volume : Measure (ℝ × SpaceND d)) =
        ∫ h, |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2) ∂μh := by
      dsimp [μh]; rw [Measure.prod_restrict]; symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh ↦ ?_
      by_cases h1 : δ ≤ |h.1|
      · simp [mollifier_eq_zero_of_le hδ h1]
      · push Not at h1
        have h2 : Real.sqrt d * δ < ‖h.2‖ := by
          by_contra hle; push Not at hle
          have habs := abs_lt.mp h1
          exact hh ⟨⟨habs.1, habs.2.le⟩, by simpa [mem_closedBall, dist_zero_right] using hle⟩
        simp [mollifierND_eq_zero_of_norm_gt hδ h2]
    linarith
  have hμh_one : ∫ h : ℝ × SpaceND d, mollifier δ h.1 * mollifierND d δ h.2 ∂μh = 1 := by
    dsimp [μh]
    rw [MeasureTheory.integral_prod_mul]
    have h1 : ∫ r in Ioc (-δ) δ, mollifier δ r = 1 := by
      rw [← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ), integral_mollifier_eq_one hδ]
    have h2 : ∫ z in closedBall (0 : SpaceND d) (Real.sqrt d * δ), mollifierND d δ z = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        mollifierND_eq_zero_of_norm_gt hδ (by simpa [mem_closedBall, dist_zero_right] using hz)]
      exact integral_mollifierND_eq_one hδ
    rw [h1, h2, mul_one]
  have hi_ker : Integrable (fun h : ℝ × SpaceND d ↦ mollifier δ h.1 * mollifierND d δ h.2) μh :=
    Integrable.of_bound
      ((contDiff_mollifier.continuous.measurable.comp measurable_fst).mul
        ((contDiff_mollifierND (d := d) (δ := δ)).continuous.measurable.comp
          measurable_snd)).aestronglyMeasurable (δ⁻¹ * δ⁻¹ ^ d)
      (Eventually.of_forall fun h ↦ by
        have hnn : 0 ≤ mollifier δ h.1 * mollifierND d δ h.2 :=
          mul_nonneg (mollifier_nonneg hδ _) (mollifierND_nonneg hδ _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have h1 := mollifier_abs_le hδ h.1
        rw [abs_of_nonneg (mollifier_nonneg hδ _)] at h1
        exact mul_le_mul h1 (mollifierND_le hδ _) (mollifierND_nonneg hδ _) (inv_pos.mpr hδ).le)
  calc ∫ p, |w p.2 - w p.1| * Kρ p.1 p.2 ∂(μ.prod μ)
      = ∫ p, ∫ q, |w q - w p| * Kρ p q ∂μ ∂μ := MeasureTheory.integral_prod _ hi_lhs
    _ ≤ ∫ p, ∫ h, |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2) ∂μh ∂μ :=
        integral_mono hi_lhs.integral_prod_left hi_rhs.integral_prod_left hinner
    _ = ∫ h, ∫ p, |w (p + h) - w p| * (mollifier δ h.1 * mollifierND d δ h.2) ∂μ ∂μh :=
        MeasureTheory.integral_integral_swap hi_rhs
    _ ≤ ∫ h, η_tr * (mollifier δ h.1 * mollifierND d δ h.2) ∂μh := by
        refine integral_mono_ae hi_rhs.integral_prod_right (hi_ker.const_mul η_tr) ?_
        have hmem : ∀ᵐ h ∂μh, h ∈ Ioc (-δ) δ ×ˢ closedBall (0 : SpaceND d) (Real.sqrt d * δ) := by
          dsimp [μh]; rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall)
        filter_upwards [hmem] with h hh
        rw [integral_mul_const]
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (mollifier_nonneg hδ _) (mollifierND_nonneg hδ _))
        have hmp : MeasurePreserving (fun p : ℝ × SpaceND d ↦ p + h) volume volume :=
          (measurePreserving_add_right volume h.1).prod (measurePreserving_add_right volume h.2)
        have hle_all : ∫ p, |w (p + h) - w p| ∂μ ≤
            ∫ p, |w (p + h) - w p| ∂(volume : Measure (ℝ × SpaceND d)) := by
          dsimp [μ]; rw [Measure.prod_restrict]
          exact setIntegral_le_integral ((hmp.integrable_comp_of_integrable hw_int).sub hw_int).norm
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
        exact hle_all.trans (htr h hh)
    _ = η_tr := by rw [integral_const_mul, hμh_one, mul_one]

/-- Explicit `d`-dimensional doubled mollified test function. -/
def doubledTestND {d : ℕ} {T δ₀ R₀ δ : ℝ} (ψ : TestFunctionND d T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, R₀ ≤ ‖x‖ → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hR₀ : 0 < R₀)
    (s : ℝ) (y : SpaceND d) : TestFunctionND d T where
  toFun t x := ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) *
    mollifier δ (t - s) * mollifierND d δ (x - y)
  R := 2 * R₀ + ‖y‖ + Real.sqrt d * δ + 1
  hR_pos := by positivity
  contDiff := by
    have hmid : ContDiff ℝ 1 (fun p : ℝ × SpaceND d ↦
        ((p.1 + s) / 2, (2 : ℝ)⁻¹ • (p.2 + y))) :=
      ((contDiff_fst.add contDiff_const).div_const 2).prodMk
        ((contDiff_snd.add contDiff_const).const_smul (2 : ℝ)⁻¹)
    exact ((ψ.contDiff.comp hmid).mul (contDiff_mollifier.comp (contDiff_fst.sub contDiff_const))
      ).mul (contDiff_mollifierND.comp (contDiff_snd.sub contDiff_const))
  supp_time t x h := by
    by_cases hts : δ ≤ |t - s|
    · simp [mollifier_eq_zero_of_le hδ hts]
    · push Not at hts; have habs := abs_lt.mp hts
      rcases h with h0 | hT
      · have hz := hψ_t ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) (Or.inl (by linarith))
        rw [hz, zero_mul, zero_mul]
      · have hz := hψ_t ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) (Or.inr (by linarith))
        rw [hz, zero_mul, zero_mul]
  supp_space t x h := by
    by_cases hxy : Real.sqrt d * δ < ‖x - y‖
    · simp [mollifierND_eq_zero_of_norm_gt hδ hxy]
    · push Not at hxy
      have htri : ‖x + y‖ ≥ 2 * ‖x‖ - ‖x - y‖ := by
        have h1 : ‖(2 : ℝ) • x‖ ≤ ‖x + y‖ + ‖x - y‖ := by
          calc ‖(2 : ℝ) • x‖ = ‖(x + y) + (x - y)‖ := by congr 1; module
            _ ≤ ‖x + y‖ + ‖x - y‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      have hmid : R₀ ≤ ‖(2 : ℝ)⁻¹ • (x + y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        linarith [norm_nonneg y, mul_nonneg (Real.sqrt_nonneg d) hδ.le]
      have hz := hψ_x ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) hmid
      rw [hz, zero_mul, zero_mul]

lemma doubledTestND_dt_eq {d : ℕ} {T δ₀ R₀ δ : ℝ} (ψ : TestFunctionND d T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, R₀ ≤ ‖x‖ → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hR₀ : 0 < R₀)
    (s : ℝ) (y : SpaceND d) (t : ℝ) (x : SpaceND d) :
    (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dt t x =
      (1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) *
          mollifier δ (t - s) * mollifierND d δ (x - y) +
        ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) *
          (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifierND d δ (x - y) := by
  have hd1 : HasDerivAt (fun τ ↦ ψ.toFun ((τ + s) / 2) ((2 : ℝ)⁻¹ • (x + y)))
      ((1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (τ + s) / 2) (1 / 2 : ℝ) t :=
      (((hasDerivAt_id t).add_const s).div_const 2).congr_deriv (by ring)
    have hψd : HasDerivAt (fun u : ℝ ↦ ψ.toFun u ((2 : ℝ)⁻¹ • (x + y)))
        (ψ.dt ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))) ((t + s) / 2) :=
      ψ.hasDerivAt_time ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))
    have hc := hψd.comp t hlin
    exact hc.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ ↦ mollifier δ (τ - s))
      (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (τ - s) / δ) δ⁻¹ t :=
      (((hasDerivAt_id t).sub_const s).div_const δ).congr_deriv (by ring)
    have hbd : HasDerivAt biweightBump (biweightBumpDeriv ((t - s) / δ)) ((t - s) / δ) :=
      hasDerivAt_biweightBump ((t - s) / δ)
    have hc := hbd.comp t hlin
    have hcw : HasDerivAt (fun τ ↦ mollifier δ (τ - s))
        (δ⁻¹ * (biweightBumpDeriv ((t - s) / δ) * δ⁻¹)) t := by
      have := hc.const_mul δ⁻¹
      simpa [mollifier, Function.comp_def] using this
    exact hcw.congr_deriv (by ring)
  have hdt : (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dt t x =
      ((1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) * mollifier δ (t - s) +
        ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) *
          (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ))) * mollifierND d δ (x - y) :=
    ((hd1.mul hd2).mul_const (mollifierND d δ (x - y))).deriv
  rw [hdt]; ring

lemma doubledTestND_dx_eq {d : ℕ} {T δ₀ R₀ δ : ℝ} (ψ : TestFunctionND d T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, R₀ ≤ ‖x‖ → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hR₀ : 0 < R₀)
    (s : ℝ) (y : SpaceND d) (t : ℝ) (x : SpaceND d) (v : SpaceND d) :
    (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dx t x v =
      (1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) v *
          mollifier δ (t - s) * mollifierND d δ (x - y) +
        ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) * mollifier δ (t - s) *
          fderiv ℝ (mollifierND d δ) (x - y) v := by
  have h1 : HasFDerivAt (fun ξ : SpaceND d ↦ ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (ξ + y)))
      ((ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))).comp
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (SpaceND d))) x := by
    have hlin : HasFDerivAt (fun ξ : SpaceND d ↦ (2 : ℝ)⁻¹ • (ξ + y))
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (SpaceND d)) x :=
      ((hasFDerivAt_id x).add_const y).const_smul (2 : ℝ)⁻¹
    exact (ψ.hasFDerivAt_space ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))).comp x hlin
  have h2 : HasFDerivAt (fun ξ : SpaceND d ↦ mollifierND d δ (ξ - y))
      (fderiv ℝ (mollifierND d δ) (x - y)) x := by
    have hlin : HasFDerivAt (fun ξ : SpaceND d ↦ ξ - y)
        (ContinuousLinearMap.id ℝ (SpaceND d)) x := (hasFDerivAt_id x).sub_const y
    have hm := ((contDiff_mollifierND (d := d) (δ := δ)).differentiable (by decide)
      (x - y)).hasFDerivAt.comp x hlin
    exact hm.congr_fderiv (ContinuousLinearMap.comp_id _)
  have hprod := (h1.mul_const (mollifier δ (t - s))).mul h2
  have hfd : fderiv ℝ (fun ξ : SpaceND d ↦
      (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).toFun t ξ) x = _ := hprod.fderiv
  have := congrArg (fun L : SpaceND d →L[ℝ] ℝ ↦ L v) hfd
  change fderiv ℝ (fun ξ : SpaceND d ↦
      (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).toFun t ξ) x v = _
  rw [this]; simp [smul_eq_mul]; ring

lemma doubledTestND_derivs_zero_of_large_x {d : ℕ} {T δ₀ R₀ δ : ℝ} (ψ : TestFunctionND d T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, R₀ ≤ ‖x‖ → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hR₀ : 0 < R₀)
    (s : ℝ) (y : SpaceND d) (t : ℝ) (x : SpaceND d)
    (hx : R₀ + Real.sqrt d * δ < ‖x‖) :
    (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dt t x = 0 ∧
    (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dx t x = 0 := by
  have hz : ∀ (τ : ℝ) (ξ : SpaceND d), R₀ + Real.sqrt d * δ < ‖ξ‖ →
      (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).toFun τ ξ = 0 := fun τ ξ hξ ↦ by
    dsimp [doubledTestND]
    by_cases hxy : Real.sqrt d * δ < ‖ξ - y‖
    · simp [mollifierND_eq_zero_of_norm_gt hδ hxy]
    · push Not at hxy
      have htri : ‖ξ + y‖ ≥ 2 * ‖ξ‖ - ‖ξ - y‖ := by
        have h1 : ‖(2 : ℝ) • ξ‖ ≤ ‖ξ + y‖ + ‖ξ - y‖ := by
          calc ‖(2 : ℝ) • ξ‖ = ‖(ξ + y) + (ξ - y)‖ := by congr 1; module
            _ ≤ ‖ξ + y‖ + ‖ξ - y‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      have hmid : R₀ ≤ ‖(2 : ℝ)⁻¹ • (ξ + y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        linarith [mul_nonneg (Real.sqrt_nonneg d) hδ.le]
      rw [hψ_x _ _ hmid, zero_mul, zero_mul]
  have hdt : (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dt t x = 0 := by
    have hev : (fun τ ↦ (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).toFun τ x) = fun _ ↦ 0 :=
      funext fun τ ↦ hz τ x hx
    unfold TestFunctionND.dt; rw [hev, deriv_const]
  have hdx : (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dx t x = 0 := by
    have hev : (fun ξ ↦ (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).toFun t ξ) =ᶠ[𝓝 x]
        fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with ξ hξ
      exact hz t ξ hξ
    exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
  exact ⟨hdt, hdx⟩

/-- **Unconditional `d`-dimensional doubled mollified Kružkov inequality** on `(0, T) × ℝ^d`
([kruzkov1970]). Adapted; differs from [kruzkov1970] in formalization scope. -/
@[main_result, cite kruzkov1970 "Section 3, proof of Thm. 1 (d-D)" (relation := adapted)]
theorem kruzkov_doubled_mollified_nd {d : ℕ} {f : ℝ → SpaceND d} {T M L δ₀ R₀ δ : ℝ}
    {u v : ℝ → SpaceND d → ℝ}
    (hu : IsKruzkovEntropySolutionND f T u)
    (hv : IsKruzkovEntropySolutionND f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
    (hL : 0 ≤ L) (hf : ∀ a b : ℝ, ‖f a - f b‖ ≤ L * |a - b|)
    (ψ : TestFunctionND d T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, R₀ ≤ ‖x‖ → ψ.toFun t x = 0)
    (hT : 0 ≤ T) (hR₀ : 0 < R₀) (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀)
    (hR : ℝ) (hhR : R₀ + Real.sqrt d * δ + 1 ≤ hR) :
    let μ := (volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (closedBall (0 : SpaceND d) hR))
    0 ≤ ∫ p : (ℝ × SpaceND d) × (ℝ × SpaceND d),
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dt ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) +
        ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
          (kruzkovEntropyFluxND f (v p.2.1 p.2.2) (u p.1.1 p.1.2))) *
        (mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2))
      ∂(μ.prod μ) := by
  intro μ
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : SpaceND d) hR)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨u', hu'_meas, hu'_bd, hu'_ae⟩ := exists_measurable_bdd_ae_eq_nd hM hu_meas hu_bd
  obtain ⟨v', hv'_meas, hv'_bd, hv'_ae⟩ := exists_measurable_bdd_ae_eq_nd hM hv_meas hv_bd
  have hu' := isKruzkovEntropySolutionND_congr_ae hT hu hu'_ae
  have hv' := isKruzkovEntropySolutionND_congr_ae hT hv hv'_ae
  have hμ_le : μ ≤ (volume.restrict (Ioc 0 T)).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  suffices hgoal' :
      0 ≤ ∫ p : (ℝ × SpaceND d) × (ℝ × SpaceND d),
        (kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
            ψ.dt ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) +
          ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
            (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) *
          (mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2))
        ∂(μ.prod μ) by
    refine hgoal'.trans_eq (integral_congr_ae ?_)
    have h1 := Measure.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)) (ae_mono hμ_le hu'_ae)
    have h2 := Measure.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)) (ae_mono hμ_le hv'_ae)
    filter_upwards [h1, h2] with p hpu hpv
    simp [hpu, hpv]
  let Φ₁ : (ℝ × SpaceND d) × (ℝ × SpaceND d) → ℝ := fun p ↦
    let φ := doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ p.2.1 p.2.2
    kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) * φ.dt p.1.1 p.1.2 +
      φ.dx p.1.1 p.1.2 (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))
  let Φ₂ : (ℝ × SpaceND d) × (ℝ × SpaceND d) → ℝ := fun p ↦
    let φ := doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ p.1.1 p.1.2
    kruzkovEntropy (u' p.1.1 p.1.2) (v' p.2.1 p.2.2) * φ.dt p.2.1 p.2.2 +
      φ.dx p.2.1 p.2.2 (kruzkovEntropyFluxND f (u' p.1.1 p.1.2) (v' p.2.1 p.2.2))
  -- Global bounds on `ψ`, `ψ.dt`, `ψ.dx`, and `fderiv (mollifierND d δ)`.
  have hKψ : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) (R₀ + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (R₀ + 1))
  obtain ⟨C₀, hC₀⟩ := hKψ.exists_bound_of_continuousOn ψ.contDiff.continuous.continuousOn
  obtain ⟨Ct, hCt⟩ := hKψ.exists_bound_of_continuousOn ψ.continuous_dt.continuousOn
  obtain ⟨Cx, hCx⟩ := hKψ.exists_bound_of_continuousOn ψ.continuous_dx.continuousOn
  have hψ_bd : ∀ t x, |ψ.toFun t x| ≤ max C₀ 0 := fun t x ↦ by
    by_cases ht : t ≤ δ₀ ∨ T - δ₀ ≤ t
    · simp [hψ_t t x ht]
    · by_cases hx : R₀ ≤ ‖x‖
      · simp [hψ_x t x hx]
      · push Not at ht hx
        have hδ0 : 0 ≤ δ₀ := by linarith
        have hmem : (t, x) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) (R₀ + 1) :=
          ⟨⟨by linarith, by linarith⟩, by rw [mem_closedBall, dist_zero_right]; linarith⟩
        exact le_trans (by simpa [Real.norm_eq_abs] using hC₀ (t, x) hmem) (le_max_left _ _)
  have hψdt_bd : ∀ t x, |ψ.dt t x| ≤ max Ct 0 := fun t x ↦ by
    by_cases ht : t < δ₀ ∨ T - δ₀ < t
    · have hev : (fun τ ↦ ψ.toFun τ x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        rcases ht with hl | hr
        · filter_upwards [Iio_mem_nhds hl] with τ hτ; exact hψ_t τ x (Or.inl hτ.le)
        · filter_upwards [Ioi_mem_nhds hr] with τ hτ; exact hψ_t τ x (Or.inr hτ.le)
      have hz := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      change |deriv (fun τ ↦ ψ.toFun τ x) t| ≤ max Ct 0
      rw [hz, abs_zero]; exact le_max_right _ _
    · by_cases hx : R₀ < ‖x‖
      · have hev : (fun τ ↦ ψ.toFun τ x) = fun _ ↦ 0 :=
          funext fun τ ↦ hψ_x τ x hx.le
        unfold TestFunctionND.dt; simp [hev]
      · push Not at ht hx
        have hδ0 : 0 ≤ δ₀ := by linarith
        have hmem : (t, x) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) (R₀ + 1) :=
          ⟨⟨by linarith, by linarith⟩, by rw [mem_closedBall, dist_zero_right]; linarith⟩
        exact le_trans (by simpa [Real.norm_eq_abs] using hCt (t, x) hmem) (le_max_left _ _)
  have hψdx_bd : ∀ (t : ℝ) (x : SpaceND d), ‖ψ.dx t x‖ ≤ max Cx 0 := fun t x ↦ by
    by_cases ht : t < δ₀ ∨ T - δ₀ < t
    · have hev : (fun ξ ↦ ψ.toFun t ξ) = fun _ ↦ 0 :=
        funext fun ξ ↦ hψ_t t ξ (ht.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
      unfold TestFunctionND.dx; simp [hev]
    · by_cases hx : R₀ < ‖x‖
      · have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with ξ hξ
          exact hψ_x t ξ hξ.le
        have hz := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
        change ‖fderiv ℝ (fun ξ ↦ ψ.toFun t ξ) x‖ ≤ max Cx 0
        rw [hz, norm_zero]; exact le_max_right _ _
      · push Not at ht hx
        have hδ0 : 0 ≤ δ₀ := by linarith
        exact le_trans (hCx (t, x)
          ⟨⟨by linarith, by linarith⟩, by rw [mem_closedBall, dist_zero_right]; linarith⟩)
          (le_max_left _ _)
  have hKρ : IsCompact (closedBall (0 : SpaceND d) (Real.sqrt d * δ + 1)) :=
    isCompact_closedBall 0 _
  obtain ⟨Cρ, hCρ⟩ := hKρ.exists_bound_of_continuousOn
    ((contDiff_mollifierND (d := d) (δ := δ)).continuous_fderiv (by decide)).continuousOn
  have hDρ_bd : ∀ z : SpaceND d, ‖fderiv ℝ (mollifierND d δ) z‖ ≤ max Cρ 0 := fun z ↦ by
    by_cases hz : Real.sqrt d * δ < ‖z‖
    · have hev : mollifierND d δ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact mollifierND_eq_zero_of_norm_gt hδ hw
      simp [((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev).fderiv]
    · push Not at hz
      exact le_trans (hCρ z (by rw [mem_closedBall, dist_zero_right]; linarith)) (le_max_left _ _)
  have hρ_bd : ∀ r : ℝ, |mollifier δ r| ≤ δ⁻¹ := mollifier_abs_le hδ
  have hρd_bd : ∀ z : SpaceND d, |mollifierND d δ z| ≤ δ⁻¹ ^ d := fun z ↦ by
    rw [abs_of_nonneg (mollifierND_nonneg hδ z)]; exact mollifierND_le hδ z
  let B_dt := (1 / 2) * max Ct 0 * δ⁻¹ * δ⁻¹ ^ d + max C₀ 0 * (δ⁻¹ * δ⁻¹ * 4) * δ⁻¹ ^ d
  let B_dx := (1 / 2) * max Cx 0 * δ⁻¹ * δ⁻¹ ^ d + max C₀ 0 * δ⁻¹ * max Cρ 0
  let B_tot := 2 * M * B_dt + L * (2 * M) * B_dx
  have hΦ1_bd : ∀ p : (ℝ × SpaceND d) × (ℝ × SpaceND d), |Φ₁ p| ≤ B_tot := fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ by
    have hη : |kruzkovEntropy (v' s y) (u' t x)| ≤ 2 * M := by
      unfold kruzkovEntropy; rw [abs_abs]
      linarith [abs_sub (u' t x) (v' s y), hu'_bd t x, hv'_bd s y]
    have hq : ‖kruzkovEntropyFluxND f (v' s y) (u' t x)‖ ≤ L * (2 * M) :=
      (kruzkovEntropyFluxND_norm_le hf _ _).trans <|
        mul_le_mul_of_nonneg_left
          (by linarith [abs_sub (u' t x) (v' s y), hu'_bd t x, hv'_bd s y]) hL
    have hdt : |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dt t x| ≤ B_dt := by
      rw [doubledTestND_dt_eq]
      calc _ ≤ |(1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) *
                mollifier δ (t - s) * mollifierND d δ (x - y)| +
              |ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) *
                (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifierND d δ (x - y)| :=
            abs_add_le _ _
        _ = (1 / 2 : ℝ) * |ψ.dt ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))| *
              |mollifier δ (t - s)| * |mollifierND d δ (x - y)| +
            |ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))| *
              (δ⁻¹ * δ⁻¹ * |biweightBumpDeriv ((t - s) / δ)|) * |mollifierND d δ (x - y)| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_pos (inv_pos.mpr hδ)]
        _ ≤ B_dt := add_le_add
              (by have := hψdt_bd ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))
                  have := hρ_bd (t - s); have := hρd_bd (x - y); gcongr)
              (by have := hψ_bd ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))
                  have := biweightBumpDeriv_abs_le_four ((t - s) / δ)
                  have := hρd_bd (x - y); gcongr)
    have hdx_apply : ∀ w : SpaceND d,
        |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dx t x w| ≤ B_dx * ‖w‖ := fun w ↦ by
      rw [doubledTestND_dx_eq]
      calc _ ≤ |(1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) w *
                mollifier δ (t - s) * mollifierND d δ (x - y)| +
              |ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y)) * mollifier δ (t - s) *
                fderiv ℝ (mollifierND d δ) (x - y) w| := abs_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (‖ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))‖ * ‖w‖) *
              |mollifier δ (t - s)| * |mollifierND d δ (x - y)| +
            |ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))| * |mollifier δ (t - s)| *
              (‖fderiv ℝ (mollifierND d δ) (x - y)‖ * ‖w‖) := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            refine add_le_add ?_ ?_
            · have h1 := ContinuousLinearMap.le_opNorm (ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))) w
              rw [Real.norm_eq_abs] at h1; gcongr
            · have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifierND d δ) (x - y)) w
              rw [Real.norm_eq_abs] at h1; gcongr
        _ ≤ B_dx * ‖w‖ := by
            have h1 := hψdx_bd ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))
            have h2 := hψ_bd ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))
            have h3 := hρ_bd (t - s)
            have h4 := hρd_bd (x - y)
            have h5 := hDρ_bd (x - y)
            dsimp [B_dx]
            have : (1 / 2 : ℝ) * (‖ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))‖ * ‖w‖) *
                |mollifier δ (t - s)| * |mollifierND d δ (x - y)| +
              |ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))| * |mollifier δ (t - s)| *
                (‖fderiv ℝ (mollifierND d δ) (x - y)‖ * ‖w‖) =
              ((1 / 2 : ℝ) * ‖ψ.dx ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))‖ *
                |mollifier δ (t - s)| * |mollifierND d δ (x - y)| +
              |ψ.toFun ((t + s) / 2) ((2 : ℝ)⁻¹ • (x + y))| * |mollifier δ (t - s)| *
                ‖fderiv ℝ (mollifierND d δ) (x - y)‖) * ‖w‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (add_le_add (by gcongr) (by gcongr)) (norm_nonneg w)
    dsimp only [Φ₁]
    calc _ ≤ |kruzkovEntropy (v' s y) (u' t x)| *
              |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dt t x| +
            |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y).dx t x
              (kruzkovEntropyFluxND f (v' s y) (u' t x))| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * M * B_dt + B_dx * (L * (2 * M)) := add_le_add
            (mul_le_mul hη hdt (abs_nonneg _) (by positivity))
            ((hdx_apply _).trans (mul_le_mul_of_nonneg_left hq (by dsimp [B_dx]; positivity)))
      _ = B_tot := by dsimp [B_tot]; ring
  have hΦ1_meas : Measurable Φ₁ := by
    have hm_u := hu'_meas.comp
      (measurable_fst : Measurable fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ p.1)
    have hm_v := hv'_meas.comp
      (measurable_snd : Measurable fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ p.2)
    have hm_mt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        ((p.1.1 + p.2.1) / 2, (2 : ℝ)⁻¹ • (p.1.2 + p.2.2))) :=
      (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).div_const 2
        ).prodMk
        (((measurable_snd.comp measurable_fst).add
          (measurable_snd.comp measurable_snd)).const_smul (2 : ℝ)⁻¹)
    have hm_rt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        mollifier δ (p.1.1 - p.2.1)) :=
      contDiff_mollifier.continuous.measurable.comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    have hm_rx : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        mollifierND d δ (p.1.2 - p.2.2)) :=
      (contDiff_mollifierND (d := d) (δ := δ)).continuous.measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    have hm_bdt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) :=
      measurable_const.mul (continuous_biweightBumpDeriv.measurable.comp
        (((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd)).div_const δ))
    have hm_q := measurable_kruzkovEntropyFluxND_comp hL hf hm_v hm_u
    have hm_dψ := ψ.continuous_dx.measurable.comp hm_mt
    have hm_dρ : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        fderiv ℝ (mollifierND d δ) (p.1.2 - p.2.2)) :=
      ((contDiff_mollifierND (d := d) (δ := δ)).continuous_fderiv (by decide)).measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    have hm_ev1 : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
          (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) :=
      ((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
        (hm_dψ.prodMk hm_q)
    have hm_ev2 : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        fderiv ℝ (mollifierND d δ) (p.1.2 - p.2.2)
          (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) :=
      ((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
        (hm_dρ.prodMk hm_q)
    have hΦ1_eq : Φ₁ = fun p ↦
        kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dt ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) *
              mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2) +
            ψ.toFun ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) *
              (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) *
              mollifierND d δ (p.1.2 - p.2.2)) +
        ((1 / 2 : ℝ) * ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
            (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2)) *
            mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2) +
          ψ.toFun ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) *
            mollifier δ (p.1.1 - p.2.1) *
            fderiv ℝ (mollifierND d δ) (p.1.2 - p.2.2)
              (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) := by
      funext ⟨⟨t, x⟩, ⟨s, y⟩⟩
      dsimp only [Φ₁]
      rw [doubledTestND_dt_eq, doubledTestND_dx_eq]
    rw [hΦ1_eq]
    exact ((measurable_abs_sub hm_u hm_v).mul
        ((((measurable_const.mul (ψ.continuous_dt.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).add
          (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_bdt).mul hm_rx))).add
      ((((measurable_const.mul hm_ev1).mul hm_rt).mul hm_rx).add
        (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_rt).mul hm_ev2))
  have hΦ2_meas : Measurable Φ₂ := by
    have hm_u := hu'_meas.comp
      (measurable_fst : Measurable fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ p.1)
    have hm_v := hv'_meas.comp
      (measurable_snd : Measurable fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ p.2)
    have hm_mt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        ((p.1.1 + p.2.1) / 2, (2 : ℝ)⁻¹ • (p.1.2 + p.2.2))) :=
      (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).div_const 2
        ).prodMk
        (((measurable_snd.comp measurable_fst).add
          (measurable_snd.comp measurable_snd)).const_smul (2 : ℝ)⁻¹)
    have hm_rt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        mollifier δ (p.1.1 - p.2.1)) :=
      contDiff_mollifier.continuous.measurable.comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    have hm_rx : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        mollifierND d δ (p.1.2 - p.2.2)) :=
      (contDiff_mollifierND (d := d) (δ := δ)).continuous.measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    have hm_bdt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) :=
      measurable_const.mul (continuous_biweightBumpDeriv.measurable.comp
        (((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd)).div_const δ))
    have hm_q := measurable_kruzkovEntropyFluxND_comp hL hf hm_v hm_u
    have hm_dψ := ψ.continuous_dx.measurable.comp hm_mt
    have hm_dρ : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        fderiv ℝ (mollifierND d δ) (p.1.2 - p.2.2)) :=
      ((contDiff_mollifierND (d := d) (δ := δ)).continuous_fderiv (by decide)).measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    have hm_ev1 : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
          (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) :=
      ((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
        (hm_dψ.prodMk hm_q)
    have hm_ev2 : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
        fderiv ℝ (mollifierND d δ) (p.1.2 - p.2.2)
          (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) :=
      ((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
        (hm_dρ.prodMk hm_q)
    have hodd : ∀ r : ℝ, biweightBumpDeriv (-r) = -biweightBumpDeriv r := fun r ↦ by
      unfold biweightBumpDeriv; simp only [abs_neg]; split_ifs <;> ring
    have hΦ2_eq : Φ₂ = fun p ↦
        kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dt ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) *
              mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2) -
            ψ.toFun ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) *
              (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) *
              mollifierND d δ (p.1.2 - p.2.2)) +
        ((1 / 2 : ℝ) * ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
            (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2)) *
            mollifier δ (p.1.1 - p.2.1) * mollifierND d δ (p.1.2 - p.2.2) -
          ψ.toFun ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) *
            mollifier δ (p.1.1 - p.2.1) *
            fderiv ℝ (mollifierND d δ) (p.1.2 - p.2.2)
              (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) := by
      funext ⟨⟨t, x⟩, ⟨s, y⟩⟩
      dsimp only [Φ₂]
      rw [doubledTestND_dt_eq, doubledTestND_dx_eq,
        show (s + t) / 2 = (t + s) / 2 by ring,
        show (y + x : SpaceND d) = x + y by abel,
        show s - t = -(t - s) by ring,
        show y - x = -(x - y) by abel,
        mollifier_even, mollifierND_even, neg_div, hodd,
        fderiv_mollifierND_neg,
        show kruzkovEntropy (u' t x) (v' s y) = kruzkovEntropy (v' s y) (u' t x) by
          unfold kruzkovEntropy; exact abs_sub_comm _ _,
        kruzkovEntropyFluxND_symm]
      ring
    rw [hΦ2_eq]
    exact ((measurable_abs_sub hm_u hm_v).mul
        ((((measurable_const.mul (ψ.continuous_dt.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).sub
          (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_bdt).mul hm_rx))).add
      ((((measurable_const.mul hm_ev1).mul hm_rt).mul hm_rx).sub
        (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_rt).mul hm_ev2))
  have hΦ1_int : Integrable Φ₁ (μ.prod μ) :=
    integrable_of_bdd_box hΦ1_meas.aestronglyMeasurable hΦ1_bd
  have hΦ2_bd : ∀ p : (ℝ × SpaceND d) × (ℝ × SpaceND d), |Φ₂ p| ≤ B_tot := fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ by
    have hη : |kruzkovEntropy (u' t x) (v' s y)| ≤ 2 * M := by
      unfold kruzkovEntropy; rw [abs_abs]
      linarith [abs_sub (v' s y) (u' t x), hu'_bd t x, hv'_bd s y]
    have hq : ‖kruzkovEntropyFluxND f (u' t x) (v' s y)‖ ≤ L * (2 * M) :=
      (kruzkovEntropyFluxND_norm_le hf _ _).trans <|
        mul_le_mul_of_nonneg_left
          (by linarith [abs_sub (v' s y) (u' t x), hu'_bd t x, hv'_bd s y]) hL
    have hdt : |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ t x).dt s y| ≤ B_dt := by
      rw [doubledTestND_dt_eq]
      calc _ ≤ |(1 / 2 : ℝ) * ψ.dt ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x)) *
                mollifier δ (s - t) * mollifierND d δ (y - x)| +
              |ψ.toFun ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x)) *
                (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((s - t) / δ)) * mollifierND d δ (y - x)| :=
            abs_add_le _ _
        _ = (1 / 2 : ℝ) * |ψ.dt ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))| *
              |mollifier δ (s - t)| * |mollifierND d δ (y - x)| +
            |ψ.toFun ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))| *
              (δ⁻¹ * δ⁻¹ * |biweightBumpDeriv ((s - t) / δ)|) * |mollifierND d δ (y - x)| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_pos (inv_pos.mpr hδ)]
        _ ≤ B_dt := add_le_add
              (by have := hψdt_bd ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))
                  have := hρ_bd (s - t); have := hρd_bd (y - x); gcongr)
              (by have := hψ_bd ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))
                  have := biweightBumpDeriv_abs_le_four ((s - t) / δ)
                  have := hρd_bd (y - x); gcongr)
    have hdx_apply : ∀ w : SpaceND d,
        |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ t x).dx s y w| ≤ B_dx * ‖w‖ := fun w ↦ by
      rw [doubledTestND_dx_eq]
      calc _ ≤ |(1 / 2 : ℝ) * ψ.dx ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x)) w *
                mollifier δ (s - t) * mollifierND d δ (y - x)| +
              |ψ.toFun ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x)) * mollifier δ (s - t) *
                fderiv ℝ (mollifierND d δ) (y - x) w| := abs_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (‖ψ.dx ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))‖ * ‖w‖) *
              |mollifier δ (s - t)| * |mollifierND d δ (y - x)| +
            |ψ.toFun ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))| * |mollifier δ (s - t)| *
              (‖fderiv ℝ (mollifierND d δ) (y - x)‖ * ‖w‖) := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            refine add_le_add ?_ ?_
            · have h1 := ContinuousLinearMap.le_opNorm (ψ.dx ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))) w
              rw [Real.norm_eq_abs] at h1; gcongr
            · have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifierND d δ) (y - x)) w
              rw [Real.norm_eq_abs] at h1; gcongr
        _ ≤ B_dx * ‖w‖ := by
            have h1 := hψdx_bd ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))
            have h2 := hψ_bd ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))
            have h3 := hρ_bd (s - t); have h4 := hρd_bd (y - x); have h5 := hDρ_bd (y - x)
            dsimp [B_dx]
            have : (1 / 2 : ℝ) * (‖ψ.dx ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))‖ * ‖w‖) *
                |mollifier δ (s - t)| * |mollifierND d δ (y - x)| +
              |ψ.toFun ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))| * |mollifier δ (s - t)| *
                (‖fderiv ℝ (mollifierND d δ) (y - x)‖ * ‖w‖) =
              ((1 / 2 : ℝ) * ‖ψ.dx ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))‖ *
                |mollifier δ (s - t)| * |mollifierND d δ (y - x)| +
              |ψ.toFun ((s + t) / 2) ((2 : ℝ)⁻¹ • (y + x))| * |mollifier δ (s - t)| *
                ‖fderiv ℝ (mollifierND d δ) (y - x)‖) * ‖w‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (add_le_add (by gcongr) (by gcongr)) (norm_nonneg w)
    dsimp only [Φ₂]
    calc _ ≤ |kruzkovEntropy (u' t x) (v' s y)| *
              |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ t x).dt s y| +
            |(doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ t x).dx s y
              (kruzkovEntropyFluxND f (u' t x) (v' s y))| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * M * B_dt + B_dx * (L * (2 * M)) := add_le_add
            (mul_le_mul hη hdt (abs_nonneg _) (by positivity))
            ((hdx_apply _).trans (mul_le_mul_of_nonneg_left hq (by dsimp [B_dx]; positivity)))
      _ = B_tot := by dsimp [B_tot]; ring
  have hΦ2_int : Integrable Φ₂ (μ.prod μ) :=
    integrable_of_bdd_box hΦ2_meas.aestronglyMeasurable hΦ2_bd
  have hI1_nn : 0 ≤ ∫ p, Φ₁ p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod_symm _ hΦ1_int]
    refine integral_nonneg fun ⟨s, y⟩ ↦ ?_
    have hi_fst : Integrable (fun q : ℝ × SpaceND d ↦ Φ₁ (q, (s, y))) μ := by
      refine integrable_of_bdd_box
        ((hΦ1_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        fun q ↦ hΦ1_bd (q, (s, y))
    rw [MeasureTheory.integral_prod _ hi_fst, ← intervalIntegral.integral_of_le hT]
    have hcongr : ∫ t in (0 : ℝ)..T,
          ∫ x in closedBall (0 : SpaceND d) hR, Φ₁ ((t, x), (s, y)) =
        ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d, Φ₁ ((t, x), (s, y)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hgt : R₀ + Real.sqrt d * δ < ‖x‖ := by
        rw [mem_closedBall, dist_zero_right] at hx; linarith [not_le.mp hx]
      have ⟨hdt0, hdx0⟩ :=
        doubledTestND_derivs_zero_of_large_x ψ hψ_t hψ_x hδ hδ_small hR₀ s y t x hgt
      simp [Φ₁, hdt0, hdx0]
    rw [hcongr]
    exact hu' (v' s y) (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ s y) fun t x ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifierND_nonneg hδ _)
  have hI2_nn : 0 ≤ ∫ p, Φ₂ p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hΦ2_int]
    refine integral_nonneg fun ⟨t, x⟩ ↦ ?_
    have hi_snd : Integrable (fun q : ℝ × SpaceND d ↦ Φ₂ ((t, x), q)) μ := by
      refine integrable_of_bdd_box
        ((hΦ2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        fun q ↦ hΦ2_bd ((t, x), q)
    rw [MeasureTheory.integral_prod _ hi_snd, ← intervalIntegral.integral_of_le hT]
    have hcongr : ∫ s in (0 : ℝ)..T,
          ∫ y in closedBall (0 : SpaceND d) hR, Φ₂ ((t, x), (s, y)) =
        ∫ s in (0 : ℝ)..T, ∫ y : SpaceND d, Φ₂ ((t, x), (s, y)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hgt : R₀ + Real.sqrt d * δ < ‖y‖ := by
        rw [mem_closedBall, dist_zero_right] at hy; linarith [not_le.mp hy]
      have ⟨hdt0, hdx0⟩ :=
        doubledTestND_derivs_zero_of_large_x ψ hψ_t hψ_x hδ hδ_small hR₀ t x s y hgt
      simp [Φ₂, hdt0, hdx0]
    rw [hcongr]
    exact hv' (u' t x) (doubledTestND ψ hψ_t hψ_x hδ hδ_small hR₀ t x) fun s y ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifierND_nonneg hδ _)
  have hsum_nn : 0 ≤ ∫ p, (Φ₁ p + Φ₂ p) ∂(μ.prod μ) := by
    rw [integral_add hΦ1_int hΦ2_int]; linarith
  refine hsum_nn.trans_eq (integral_congr_ae (Eventually.of_forall fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_))
  have hodd : ∀ r : ℝ, biweightBumpDeriv (-r) = -biweightBumpDeriv r := fun r ↦ by
    unfold biweightBumpDeriv; simp only [abs_neg]; split_ifs <;> ring
  dsimp only [Φ₁, Φ₂]
  rw [doubledTestND_dt_eq, doubledTestND_dx_eq, doubledTestND_dt_eq, doubledTestND_dx_eq,
    show (s + t) / 2 = (t + s) / 2 by ring,
    show (y + x : SpaceND d) = x + y by abel,
    show s - t = -(t - s) by ring,
    show y - x = -(x - y) by abel,
    mollifier_even, mollifierND_even, neg_div, hodd,
    fderiv_mollifierND_neg,
    show kruzkovEntropy (u' t x) (v' s y) = kruzkovEntropy (v' s y) (u' t x) by
      unfold kruzkovEntropy; exact abs_sub_comm _ _,
    kruzkovEntropyFluxND_symm]
  ring

set_option maxHeartbeats 800000 in
-- Kernel reduction over `(2 + 2d)`-D product measure and uniform-continuity split.
/-- **Unconditional `d`-dimensional Diagonal Kružkov–Kato Inequality** ([kruzkov1970]).
Adapted; differs from [kruzkov1970] in formalization scope. -/
@[main_result, cite kruzkov1970 "Section 3, proof of Thm. 1 (d-D Kato)" (relation := adapted)]
theorem kruzkov_kato_nd {d : ℕ} {f : ℝ → SpaceND d} {T M L δ₀ R₀ : ℝ}
    {u v : ℝ → SpaceND d → ℝ}
    (hu : IsKruzkovEntropySolutionND f T u)
    (hv : IsKruzkovEntropySolutionND f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
    (hL : 0 ≤ L) (hf : ∀ a b : ℝ, ‖f a - f b‖ ≤ L * |a - b|)
    (ψ : TestFunctionND d T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hδ₀ : 0 < δ₀) (hT_big : 2 * δ₀ ≤ T) (hR₀ : 0 < R₀)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, R₀ ≤ ‖x‖ → ψ.toFun t x = 0) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
      (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
        ψ.dx t x (kruzkovEntropyFluxND f (v t x) (u t x))) := by
  have hT : 0 ≤ T := by linarith
  set hR : ℝ := R₀ + Real.sqrt d + 2
  have hR_nn : 0 ≤ hR := by dsimp [hR]; positivity
  let box : Set (ℝ × SpaceND d) := Ioc 0 T ×ˢ closedBall (0 : SpaceND d) hR
  let μ : Measure (ℝ × SpaceND d) :=
    (volume.restrict (Ioc 0 T)).prod (volume.restrict (closedBall (0 : SpaceND d) hR))
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : SpaceND d) hR)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hμ_box : μ = volume.restrict box := by dsimp [μ, box]; exact Measure.prod_restrict _ _
  have hbox_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_closedBall
  have hbox_fin : volume box < ⊤ := by
    dsimp [box]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨u', hu'_meas, hu'_bd, hu'_ae⟩ := exists_measurable_bdd_ae_eq_nd hM hu_meas hu_bd
  obtain ⟨v', hv'_meas, hv'_bd, hv'_ae⟩ := exists_measurable_bdd_ae_eq_nd hM hv_meas hv_bd
  have hu' := isKruzkovEntropySolutionND_congr_ae hT hu hu'_ae
  have hv' := isKruzkovEntropySolutionND_congr_ae hT hv hv'_ae
  have hcongr : ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
          ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x))) =
      ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          ψ.dx t x (kruzkovEntropyFluxND f (v t x) (u t x))) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hu'_ae, Measure.ae_ae_of_ae_prod hv'_ae] with t h1 h2
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    simp [hx1, hx2]
  rw [← hcongr]
  let diag : ℝ × SpaceND d → ℝ := fun p ↦
    kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
      ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2))
  set I_diag := ∫ p, diag p ∂μ
  have hK_cpt : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR) :=
    isCompact_Icc.prod (isCompact_closedBall 0 hR)
  obtain ⟨Ct, hCt⟩ := hK_cpt.exists_bound_of_continuousOn ψ.continuous_dt.continuousOn
  obtain ⟨Cx, hCx⟩ := hK_cpt.exists_bound_of_continuousOn ψ.continuous_dx.continuousOn
  set Mt := max Ct 0
  set Mx := max Cx 0
  have hψdt_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR, |ψ.dt p.1 p.2| ≤ Mt :=
    fun p hp ↦ le_trans (by simpa [Real.norm_eq_abs] using hCt p hp) (le_max_left _ _)
  have hψdx_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR, ‖ψ.dx p.1 p.2‖ ≤ Mx :=
    fun p hp ↦ le_trans (hCx p hp) (le_max_left _ _)
  have hdiag_meas : Measurable diag :=
    ((measurable_abs_sub hu'_meas hv'_meas).mul ψ.continuous_dt.measurable).add
      (((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
        (ψ.continuous_dx.measurable.prodMk
          (measurable_kruzkovEntropyFluxND_comp hL hf hv'_meas hu'_meas)))
  have hη_b : ∀ p q : ℝ × SpaceND d, |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2)| ≤ 2 * M :=
    fun p q ↦ by
      unfold kruzkovEntropy; rw [abs_abs]; linarith [abs_sub (u' p.1 p.2) (v' q.1 q.2),
        hu'_bd p.1 p.2, hv'_bd q.1 q.2]
  have hq_b : ∀ p q : ℝ × SpaceND d, ‖kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)‖ ≤
      L * (2 * M) := fun p q ↦
    (kruzkovEntropyFluxND_norm_le hf _ _).trans <|
      mul_le_mul_of_nonneg_left
        (by linarith [abs_sub (u' p.1 p.2) (v' q.1 q.2), hu'_bd p.1 p.2, hv'_bd q.1 q.2]) hL
  have hdiag_int : Integrable diag μ := by
    refine Integrable.of_bound hdiag_meas.aestronglyMeasurable (2 * M * (Mt + L * Mx)) ?_
    filter_upwards [by rw [hμ_box]; exact ae_restrict_mem hbox_meas] with p hp
    have hp_cl : p ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR :=
      ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
    rw [Real.norm_eq_abs]; dsimp [diag]
    calc _ ≤ |kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2)| * |ψ.dt p.1 p.2| +
            ‖ψ.dx p.1 p.2‖ * ‖kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)‖ := by
          rw [← abs_mul]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (ψ.dx p.1 p.2)
              (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2))
      _ ≤ (2 * M) * Mt + Mx * (L * (2 * M)) := add_le_add
            (mul_le_mul (hη_b p p) (hψdt_bd p hp_cl) (abs_nonneg _) (by positivity))
            (mul_le_mul (hψdx_bd p hp_cl) (hq_b p p) (norm_nonneg _) (le_max_right _ _))
      _ = 2 * M * (Mt + L * Mx) := by ring
  have hgoal_eq : ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d, diag (t, x) = I_diag := by
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_fun (g := fun t ↦
        ∫ x in closedBall (0 : SpaceND d) hR, diag (t, x)) measurableSet_Ioc fun t _ ↦ by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hgt : R₀ < ‖x‖ := by
          rw [mem_closedBall, dist_zero_right] at hx; dsimp [hR] at hx
          linarith [not_le.mp hx, Real.sqrt_nonneg d]
        have hdt0 : ψ.dt t x = 0 := by
          have : (fun τ ↦ ψ.toFun τ x) = fun _ ↦ 0 := funext fun τ ↦ hψ_x τ x hgt.le
          unfold TestFunctionND.dt; simp [this]
        have hdx0 : ψ.dx t x = 0 := by
          have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ξ hξ
            exact hψ_x t ξ hξ.le
          exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
        simp [diag, hdt0, hdx0]]
    exact (MeasureTheory.integral_prod diag hdiag_int).symm
  change 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d, diag (t, x)
  rw [hgoal_eq]
  by_contra hneg; push Not at hneg
  set ε_tol := -I_diag
  have hε_pos : 0 < ε_tol := by linarith
  let w : ℝ × SpaceND d → ℝ := box.indicator (fun p ↦ v' p.1 p.2)
  have hwm : Measurable w := hv'_meas.indicator hbox_meas
  have hw_bd : ∀ p, |w p| ≤ M := fun p ↦ by
    dsimp [w]; by_cases hp : p ∈ box
    · rw [Set.indicator_of_mem hp]; exact hv'_bd _ _
    · rw [Set.indicator_of_notMem hp, abs_zero]; exact hM
  have hw_int : Integrable w volume := by
    have : IsFiniteMeasure (volume.restrict box) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hbox_fin⟩
    exact (integrable_indicator_iff hbox_meas).mpr
      (Integrable.of_bound hv'_meas.aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hv'_bd p.1 p.2))
  set Area := (volume box).toReal
  set C_ψ := Mt + L * Mx
  have huc_dt := hK_cpt.uniformContinuousOn_of_continuous ψ.continuous_dt.continuousOn
  have huc_dx := hK_cpt.uniformContinuousOn_of_continuous ψ.continuous_dx.continuousOn
  set η_u := ε_tol / (4 * (2 * M + 1) * (1 + L) * (Area + 1))
  have hηu_pos : 0 < η_u := by positivity
  obtain ⟨δ_t, hδt_pos, hδt_bd⟩ := Metric.uniformContinuousOn_iff.mp huc_dt η_u hηu_pos
  obtain ⟨δ_x, hδx_pos, hδx_bd⟩ := Metric.uniformContinuousOn_iff.mp huc_dx η_u hηu_pos
  set η_tr := ε_tol / (2 * (C_ψ + 1))
  have hηtr_pos : 0 < η_tr := by positivity
  obtain ⟨δ_tr, hδtr_pos, hδtr_bd⟩ :=
    Metric.tendsto_nhds_nhds.mp (integrable_translation_tendsto_zero_nd hw_int) η_tr hηtr_pos
  have hscale_pos : 0 < 1 + Real.sqrt d := by positivity
  set d_min := min (min (min (δ₀ / 2) 1) (min δ_t δ_x)) (δ_tr / 2) / (1 + Real.sqrt d)
  have hd_pos : 0 < d_min := by positivity
  set δ := d_min / 2
  have hδ_pos : 0 < δ := half_pos hd_pos
  have hδ_lt_raw : (1 + Real.sqrt d) * δ < min (min (min (δ₀ / 2) 1) (min δ_t δ_x)) (δ_tr / 2) := by
    dsimp [δ, d_min]
    have hmul : (1 + Real.sqrt d) *
        (min (min (min (δ₀ / 2) 1) (min δ_t δ_x)) (δ_tr / 2) / (1 + Real.sqrt d)) =
        min (min (min (δ₀ / 2) 1) (min δ_t δ_x)) (δ_tr / 2) :=
      mul_div_cancel₀ _ hscale_pos.ne'
    have hpos_m : 0 < min (min (min (δ₀ / 2) 1) (min δ_t δ_x)) (δ_tr / 2) := by positivity
    linarith
  have hδ_le_s : δ ≤ (1 + Real.sqrt d) * δ := by nlinarith [Real.sqrt_nonneg d]
  have hsd_le_s : Real.sqrt d * δ ≤ (1 + Real.sqrt d) * δ := by linarith
  have hδ_δ0 : δ < δ₀ / 2 := lt_of_le_of_lt hδ_le_s (lt_of_lt_of_le hδ_lt_raw
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have hδ_1 : δ ≤ 1 := le_of_lt (lt_of_le_of_lt hδ_le_s (lt_of_lt_of_le hδ_lt_raw
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))))
  have hδ_dt : (1 + Real.sqrt d) * δ < δ_t := lt_of_lt_of_le hδ_lt_raw
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_dx : (1 + Real.sqrt d) * δ < δ_x := lt_of_lt_of_le hδ_lt_raw
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_tr : (1 + Real.sqrt d) * δ < δ_tr := lt_of_lt_of_le hδ_lt_raw
    ((min_le_right _ _).trans (by linarith))
  have hδ_small : δ ≤ 2 * δ₀ := by linarith
  have hhR : R₀ + Real.sqrt d * δ + 1 ≤ hR := by
    dsimp [hR]; nlinarith [Real.sqrt_nonneg d]
  let Kρ : ℝ × SpaceND d → ℝ × SpaceND d → ℝ :=
    fun p q ↦ mollifier δ (p.1 - q.1) * mollifierND d δ (p.2 - q.2)
  have hK_nn : ∀ p q, 0 ≤ Kρ p q := fun _ _ ↦
    mul_nonneg (mollifier_nonneg hδ_pos _) (mollifierND_nonneg hδ_pos _)
  have hK_bd : ∀ p q, Kρ p q ≤ δ⁻¹ * δ⁻¹ ^ d := fun p q ↦ by
    have h1 := mollifier_abs_le hδ_pos (p.1 - q.1)
    rw [abs_of_nonneg (mollifier_nonneg hδ_pos _)] at h1
    exact mul_le_mul h1 (mollifierND_le hδ_pos _)
      (mollifierND_nonneg hδ_pos _) (inv_pos.mpr hδ_pos).le
  let G4 : (ℝ × SpaceND d) × (ℝ × SpaceND d) → ℝ := fun p ↦
    (kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
        ψ.dt ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2)) +
      ψ.dx ((p.1.1 + p.2.1) / 2) ((2 : ℝ)⁻¹ • (p.1.2 + p.2.2))
        (kruzkovEntropyFluxND f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2))) * Kρ p.1 p.2
  have hJ_nn : 0 ≤ ∫ p, G4 p ∂(μ.prod μ) :=
    kruzkov_doubled_mollified_nd hu' hv' hu'_meas.aestronglyMeasurable
      hv'_meas.aestronglyMeasurable hM
      (Eventually.of_forall fun p ↦ hu'_bd p.1 p.2)
      (Eventually.of_forall fun p ↦ hv'_bd p.1 p.2)
      hL hf ψ hψ_nn hψ_t hψ_x hT hR₀ hδ_pos hδ_small hR hhR
  have hKρ_eq_one : ∀ p : ℝ × SpaceND d, diag p ≠ 0 → ∫ q, Kρ p q ∂μ = 1 := fun p hne ↦ by
    have hin : δ₀ ≤ p.1 ∧ p.1 ≤ T - δ₀ ∧ ‖p.2‖ ≤ R₀ := by
      by_contra hnot
      have hdt0 : ψ.dt p.1 p.2 = 0 := by
        by_cases ht : p.1 < δ₀ ∨ T - δ₀ < p.1
        · have hev : (fun τ ↦ ψ.toFun τ p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 := by
            rcases ht with hl | hr
            · filter_upwards [Iio_mem_nhds hl] with τ hτ; exact hψ_t τ p.2 (Or.inl hτ.le)
            · filter_upwards [Ioi_mem_nhds hr] with τ hτ; exact hψ_t τ p.2 (Or.inr hτ.le)
          exact ((hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        · push Not at ht
          have hx : R₀ < ‖p.2‖ := by
            by_contra hx'; push Not at hx'; exact hnot ⟨ht.1, ht.2, hx'⟩
          have hev : (fun τ ↦ ψ.toFun τ p.2) = fun _ ↦ 0 := funext fun τ ↦ hψ_x τ p.2 hx.le
          unfold TestFunctionND.dt; simp [hev]
      have hdx0 : ψ.dx p.1 p.2 = 0 := by
        by_cases ht : p.1 < δ₀ ∨ T - δ₀ < p.1
        · have hev : (fun ξ ↦ ψ.toFun p.1 ξ) = fun _ ↦ 0 :=
            funext fun ξ ↦ hψ_t p.1 ξ (ht.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
          unfold TestFunctionND.dx; simp [hev]
        · push Not at ht
          have hx : R₀ < ‖p.2‖ := by
            by_contra hx'; push Not at hx'; exact hnot ⟨ht.1, ht.2, hx'⟩
          have hev : (fun ξ ↦ ψ.toFun p.1 ξ) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with ξ hξ
            exact hψ_x p.1 ξ hξ.le
          exact ((hasFDerivAt_const (0 : ℝ) p.2).congr_of_eventuallyEq hev).fderiv
      exact hne (by simp [diag, hdt0, hdx0])
    dsimp [μ, Kρ]
    rw [MeasureTheory.integral_prod_mul (fun s ↦ mollifier δ (p.1 - s))
        (fun y ↦ mollifierND d δ (p.2 - y)),
      ← intervalIntegral.integral_of_le hT,
      integral_mollifier_shift_eq_one hδ_pos (by linarith [hin.1]) (by linarith [hin.2.1])]
    have h2 : ∫ y in closedBall (0 : SpaceND d) hR, mollifierND d δ (p.2 - y) = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [mem_closedBall, dist_zero_right] at hy
        have hgt : Real.sqrt d * δ < ‖p.2 - y‖ := by
          have := norm_sub_norm_le y p.2
          have hrev : ‖y - p.2‖ = ‖p.2 - y‖ := norm_sub_rev y p.2
          dsimp [hR] at hy; nlinarith [not_le.mp hy, Real.sqrt_nonneg d, hin.2.2]
        exact mollifierND_eq_zero_of_norm_gt hδ_pos hgt]
      exact integral_mollifierND_shift_eq_one hδ_pos p.2
    rw [h2, mul_one]
  have hm_u := hu'_meas.comp
    (measurable_fst : Measurable fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ p.1)
  have hm_v := hv'_meas.comp
    (measurable_snd : Measurable fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ p.2)
  have hm_mt : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
      ((p.1.1 + p.2.1) / 2, (2 : ℝ)⁻¹ • (p.1.2 + p.2.2))) :=
    (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).div_const 2
      ).prodMk
      (((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)).const_smul
        (2 : ℝ)⁻¹)
  have hm_K : Measurable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ Kρ p.1 p.2) :=
    (contDiff_mollifier.continuous.measurable.comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
      ((contDiff_mollifierND (d := d) (δ := δ)).continuous.measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
  have hmem_4d : ∀ᵐ p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ∂(μ.prod μ), p.1 ∈ box ∧ p.2 ∈ box := by
    rw [show μ.prod μ = volume.restrict (box ×ˢ box) by
      rw [hμ_box, Measure.prod_restrict, ← Measure.volume_eq_prod]]
    exact ae_restrict_mem (hbox_meas.prod hbox_meas)
  have hi4_diag : Integrable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ diag p.1 * Kρ p.1 p.2)
      (μ.prod μ) := by
    refine Integrable.of_bound
      ((hdiag_meas.comp measurable_fst).mul hm_K).aestronglyMeasurable
      (2 * M * (Mt + L * Mx) * (δ⁻¹ * δ⁻¹ ^ d)) ?_
    filter_upwards [hmem_4d] with ⟨p, q⟩ ⟨hp, _⟩
    have hp_cl : p ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR :=
      ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p q)]
    refine mul_le_mul ?_ (hK_bd p q) (hK_nn p q) (by positivity)
    dsimp [diag]
    calc _ ≤ |kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2)| * |ψ.dt p.1 p.2| +
            ‖ψ.dx p.1 p.2‖ * ‖kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)‖ := by
          rw [← abs_mul]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (ψ.dx p.1 p.2)
              (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2))
      _ ≤ (2 * M) * Mt + Mx * (L * (2 * M)) := add_le_add
            (mul_le_mul (hη_b p p) (hψdt_bd p hp_cl) (abs_nonneg _) (by positivity))
            (mul_le_mul (hψdx_bd p hp_cl) (hq_b p p) (norm_nonneg _) (le_max_right _ _))
      _ = 2 * M * (Mt + L * Mx) := by ring
  have hI_eq_4d : I_diag = ∫ p, diag p.1 * Kρ p.1 p.2 ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hi4_diag]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    by_cases hd : diag p = 0
    · simp [hd]
    · rw [hKρ_eq_one p hd, mul_one]
  have hG4_int : Integrable G4 (μ.prod μ) := by
    have hmG : Measurable G4 :=
      (((measurable_abs_sub hm_u hm_v).mul (ψ.continuous_dt.measurable.comp hm_mt)).add
        (((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
          ((ψ.continuous_dx.measurable.comp hm_mt).prodMk
            (measurable_kruzkovEntropyFluxND_comp hL hf hm_v hm_u)))).mul hm_K
    refine Integrable.of_bound hmG.aestronglyMeasurable
      (2 * M * (Mt + L * Mx) * (δ⁻¹ * δ⁻¹ ^ d)) ?_
    filter_upwards [hmem_4d] with ⟨p, q⟩ ⟨hp, hq⟩
    have hm_cl : ((p.1 + q.1) / 2, (2 : ℝ)⁻¹ • (p.2 + q.2)) ∈
        Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR := by
      refine ⟨⟨by linarith [hp.1.1, hq.1.1], by linarith [hp.1.2, hq.1.2]⟩, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have h1 : ‖p.2‖ ≤ hR := by simpa [mem_closedBall, dist_zero_right] using hp.2
      have h2 : ‖q.2‖ ≤ hR := by simpa [mem_closedBall, dist_zero_right] using hq.2
      linarith [norm_add_le p.2 q.2]
    rw [Real.norm_eq_abs]; dsimp [G4]; rw [abs_mul, abs_of_nonneg (hK_nn p q)]
    refine mul_le_mul ?_ (hK_bd p q) (hK_nn p q) (by positivity)
    calc _ ≤ |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2)| *
              |ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2))| +
            ‖ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2))‖ *
              ‖kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)‖ := by
          rw [← abs_mul]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm
              (ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)))
              (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))
      _ ≤ (2 * M) * Mt + Mx * (L * (2 * M)) := add_le_add
            (mul_le_mul (hη_b p q) (hψdt_bd _ hm_cl) (abs_nonneg _) (by positivity))
            (mul_le_mul (hψdx_bd _ hm_cl) (hq_b p q) (norm_nonneg _) (le_max_right _ _))
      _ = 2 * M * (Mt + L * Mx) := by ring
  have hiK : Integrable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦ Kρ p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hm_K.aestronglyMeasurable (δ⁻¹ * δ⁻¹ ^ d)
      (Eventually.of_forall fun ⟨p, q⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn p q)]; exact hK_bd p q)
  have hiW : Integrable (fun p : (ℝ × SpaceND d) × (ℝ × SpaceND d) ↦
      |w p.2 - w p.1| * Kρ p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound
      ((measurable_abs_sub (hwm.comp measurable_snd) (hwm.comp measurable_fst)).mul
        hm_K).aestronglyMeasurable (2 * M * (δ⁻¹ * δ⁻¹ ^ d))
      (Eventually.of_forall fun ⟨p, q⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn p q)]
        exact mul_le_mul (by linarith [abs_sub (w q) (w p), hw_bd q, hw_bd p])
          (hK_bd p q) (hK_nn p q) (by positivity))
  have hE1_le : ∫ p, (2 * M * (1 + L) * η_u) * Kρ p.1 p.2 ∂(μ.prod μ) ≤ ε_tol / 4 := by
    rw [integral_const_mul, MeasureTheory.integral_prod _ hiK]
    have hle : ∫ p, ∫ q, Kρ p q ∂μ ∂μ ≤ Area := by
      calc ∫ p, ∫ q, Kρ p q ∂μ ∂μ
          ≤ ∫ _p, (1 : ℝ) ∂μ :=
            integral_mono hiK.integral_prod_left (integrable_const 1) fun p ↦ by
              dsimp [μ, Kρ]
              rw [MeasureTheory.integral_prod_mul (fun s ↦ mollifier δ (p.1 - s))
                (fun y ↦ mollifierND d δ (p.2 - y))]
              have h1 := integral_mollifier_shift_le_one (c := p.1) hδ_pos hT
              have h2 := integral_mollifierND_shift_set_le_one hδ_pos p.2
                (closedBall (0 : SpaceND d) hR)
              have hn1 : 0 ≤ ∫ s in Ioc (0 : ℝ) T, mollifier δ (p.1 - s) :=
                integral_nonneg fun _ ↦ mollifier_nonneg hδ_pos _
              have hn2 : 0 ≤ ∫ y in closedBall (0 : SpaceND d) hR, mollifierND d δ (p.2 - y) :=
                integral_nonneg fun _ ↦ mollifierND_nonneg hδ_pos _
              nlinarith
        _ = Area := by simp [hμ_box, Area, Measure.real_def]
    calc (2 * M * (1 + L) * η_u) * ∫ p, ∫ q, Kρ p q ∂μ ∂μ
        ≤ ((2 * M + 1) * (1 + L) * η_u) * (Area + 1) :=
          mul_le_mul (by nlinarith) (by linarith)
            (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hK_nn _ _) (by positivity)
      _ = ε_tol / 4 := by
          dsimp [η_u]
          have hpos : (2 * M + 1) * (1 + L) * (Area + 1) ≠ 0 := by positivity
          field_simp [hpos]
          exact div_self (by positivity)
  have hE2_le : ∫ p, C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2) ∂(μ.prod μ) ≤ ε_tol / 2 := by
    rw [integral_const_mul]
    have hsh := mollifierND_shift_l1_error_le (T := T) (hR := hR) hδ_pos hM hwm hw_bd hw_int
      fun h hh ↦ by
        have hdist : dist h 0 < δ_tr := by
          rw [dist_zero_right, Prod.norm_def, max_lt_iff]
          exact ⟨by rw [Real.norm_eq_abs]
                    exact lt_of_le_of_lt (abs_le.mpr ⟨hh.1.1.le, hh.1.2⟩)
                      (lt_of_le_of_lt hδ_le_s hδ_tr),
                 lt_of_le_of_lt (by simpa [mem_closedBall, dist_zero_right] using hh.2)
                   (lt_of_le_of_lt hsd_le_s hδ_tr)⟩
        have := hδtr_bd hdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
        exact this.le
    calc C_ψ * ∫ p, |w p.2 - w p.1| * Kρ p.1 p.2 ∂(μ.prod μ)
        ≤ (C_ψ + 1) * η_tr := mul_le_mul (by linarith) hsh
            (integral_nonneg fun ⟨p, q⟩ ↦ mul_nonneg (abs_nonneg _) (hK_nn p q)) (by positivity)
      _ = ε_tol / 2 := by dsimp [η_tr]; field_simp [(by positivity : C_ψ + 1 ≠ 0)]
  have hdiff_tot : |∫ p, G4 p ∂(μ.prod μ) - I_diag| ≤ 3 * ε_tol / 4 := by
    rw [hI_eq_4d, ← integral_sub hG4_int hi4_diag]
    calc |∫ p, (G4 p - diag p.1 * Kρ p.1 p.2) ∂(μ.prod μ)|
        ≤ ∫ p, |G4 p - diag p.1 * Kρ p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ p, ((2 * M * (1 + L) * η_u) * Kρ p.1 p.2 +
            C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2)) ∂(μ.prod μ) := by
          refine integral_mono_ae (hG4_int.sub hi4_diag).norm
            ((hiK.const_mul _).add (hiW.const_mul _)) ?_
          filter_upwards [hmem_4d] with ⟨p, q⟩ ⟨hp, hq⟩
          by_cases hsupp : Kρ p q = 0
          · simp [G4, hsupp]
          · have hts : |p.1 - q.1| < δ := by
              by_contra hc; push Not at hc
              exact hsupp (by simp [Kρ, mollifier_eq_zero_of_le hδ_pos hc])
            have hxy : ‖p.2 - q.2‖ ≤ Real.sqrt d * δ := by
              by_contra hc; push Not at hc
              exact hsupp (by simp [Kρ, mollifierND_eq_zero_of_norm_gt hδ_pos hc])
            have hp_cl : p ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR :=
              ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
            have hm_cl : ((p.1 + q.1) / 2, (2 : ℝ)⁻¹ • (p.2 + q.2)) ∈
                Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) hR := by
              refine ⟨⟨by linarith [hp.1.1, hq.1.1], by linarith [hp.1.2, hq.1.2]⟩, ?_⟩
              rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
              have h1 : ‖p.2‖ ≤ hR := by simpa [mem_closedBall, dist_zero_right] using hp.2
              have h2 : ‖q.2‖ ≤ hR := by simpa [mem_closedBall, dist_zero_right] using hq.2
              linarith [norm_add_le p.2 q.2]
            have hdist_m : dist ((p.1 + q.1) / 2, (2 : ℝ)⁻¹ • (p.2 + q.2)) p <
                (1 + Real.sqrt d) * δ := by
              rw [Prod.dist_eq, max_lt_iff]
              refine ⟨?_, ?_⟩
              · rw [Real.dist_eq, show (p.1 + q.1) / 2 - p.1 = -(p.1 - q.1) / 2 by ring,
                  abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                nlinarith [Real.sqrt_nonneg d]
              · rw [dist_eq_norm, show (2 : ℝ)⁻¹ • (p.2 + q.2) - p.2 =
                  -(2 : ℝ)⁻¹ • (p.2 - q.2) by module, norm_smul, Real.norm_eq_abs, abs_neg,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
                nlinarith [Real.sqrt_nonneg d]
            have hdt_d : |ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dt p.1 p.2| ≤
                η_u := by
              simpa [Real.dist_eq] using (hδt_bd _ hm_cl p hp_cl (hdist_m.trans hδ_dt)).le
            have hdx_d : ‖ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dx p.1 p.2‖ ≤
                η_u := by
              simpa [dist_eq_norm] using (hδx_bd _ hm_cl p hp_cl (hdist_m.trans hδ_dx)).le
            have hmid_err :
                |(kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                    ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) +
                  ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2))
                    (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))) -
                 (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                  ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)))| ≤
                2 * M * (1 + L) * η_u := by
              have hrew : (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                    ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) +
                  ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2))
                    (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))) -
                 (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                  ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))) =
                kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                    (ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dt p.1 p.2) +
                (ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dx p.1 p.2)
                    (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)) := by
                change _ = _ + ((ψ.dx _ _) _ - (ψ.dx _ _) _); ring
              rw [hrew]
              calc _ ≤ |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2)| *
                      |ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dt p.1 p.2| +
                    ‖ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dx p.1 p.2‖ *
                      ‖kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)‖ := by
                    rw [← abs_mul]
                    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
                    simpa [Real.norm_eq_abs] using
                      ContinuousLinearMap.le_opNorm
                        (ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) - ψ.dx p.1 p.2)
                        (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))
                _ ≤ (2 * M) * η_u + η_u * (L * (2 * M)) := add_le_add
                      (mul_le_mul (hη_b p q) hdt_d (abs_nonneg _) (by positivity))
                      (mul_le_mul hdx_d (hq_b p q) (norm_nonneg _) hηu_pos.le)
                _ = 2 * M * (1 + L) * η_u := by ring
            have hval_err :
                |(kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                  ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))) -
                 (kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                  ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)))| ≤
                C_ψ * |w q - w p| := by
              have hrew : (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                    ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2))) -
                  (kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                    ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2))) =
                  (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) -
                    kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2)) * ψ.dt p.1 p.2 +
                  ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2) -
                    kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)) := by
                simp [map_sub]; ring
              have hw_eq : |w q - w p| = |v' q.1 q.2 - v' p.1 p.2| := by
                dsimp [w]; rw [Set.indicator_of_mem hq, Set.indicator_of_mem hp]
              rw [hrew, hw_eq]
              have hη_d : |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) -
                  kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2)| ≤ |v' q.1 q.2 - v' p.1 p.2| := by
                unfold kruzkovEntropy
                have h := abs_abs_sub_abs_le_abs_sub (u' p.1 p.2 - v' q.1 q.2)
                  (u' p.1 p.2 - v' p.1 p.2)
                rw [show (u' p.1 p.2 - v' q.1 q.2) - (u' p.1 p.2 - v' p.1 p.2) =
                  -(v' q.1 q.2 - v' p.1 p.2) by ring, abs_neg] at h
                exact h
              have hq_d : ‖kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2) -
                  kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)‖ ≤
                  L * |v' q.1 q.2 - v' p.1 p.2| :=
                kruzkovEntropyFluxND_lip hf _ _ _
              calc _ ≤ |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) -
                        kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2)| * |ψ.dt p.1 p.2| +
                      ‖ψ.dx p.1 p.2‖ * ‖kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2) -
                        kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)‖ := by
                    rw [← abs_mul]
                    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
                    simpa [Real.norm_eq_abs] using
                      ContinuousLinearMap.le_opNorm (ψ.dx p.1 p.2)
                        (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2) -
                          kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2))
                _ ≤ |v' q.1 q.2 - v' p.1 p.2| * Mt + Mx * (L * |v' q.1 q.2 - v' p.1 p.2|) :=
                    add_le_add
                      (mul_le_mul hη_d (hψdt_bd p hp_cl) (abs_nonneg _) (abs_nonneg _))
                      (mul_le_mul (hψdx_bd p hp_cl) hq_d (norm_nonneg _) (le_max_right _ _))
                _ = C_ψ * |v' q.1 q.2 - v' p.1 p.2| := by dsimp [C_ψ]; ring
            dsimp only [G4, diag]
            rw [← sub_mul, abs_mul, abs_of_nonneg (hK_nn p q)]
            have htri := abs_sub_le
              (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                  ψ.dt ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2)) +
                ψ.dx ((p.1 + q.1) / 2) ((2 : ℝ)⁻¹ • (p.2 + q.2))
                  (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)))
              (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' q.1 q.2) (u' p.1 p.2)))
              (kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2)))
            have hpt := htri.trans (add_le_add hmid_err hval_err)
            have hm1 := mul_le_mul_of_nonneg_right hpt (hK_nn p q)
            rw [add_mul, mul_assoc C_ψ] at hm1
            exact hm1
      _ = (∫ p, (2 * M * (1 + L) * η_u) * Kρ p.1 p.2 ∂(μ.prod μ)) +
          (∫ p, C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2) ∂(μ.prod μ)) :=
          integral_add (hiK.const_mul _) (hiW.const_mul _)
      _ ≤ ε_tol / 4 + ε_tol / 2 := add_le_add hE1_le hE2_le
      _ = 3 * ε_tol / 4 := by ring
  have hle_j : ∫ p, G4 p ∂(μ.prod μ) - I_diag ≤ 3 * ε_tol / 4 := (abs_le.mp hdiff_tot).2
  dsimp only [ε_tol] at hle_j
  linarith [hJ_nn, hle_j]

/-- Globally `C¹` smooth extension of `t ↦ b - t` from `(-∞, b]` that stays `≥ -ε` everywhere. -/
def timeRem (b ε t : ℝ) : ℝ :=
  if t ≤ b then b - t else (b - t) * smoothRamp ε (t - b)

lemma timeRem_eq_of_le {b ε t : ℝ} (ht : t ≤ b) : timeRem b ε t = b - t :=
  ite_eq_left ht

lemma timeRem_ge_neg {b ε t : ℝ} (hε : 0 < ε) : -ε ≤ timeRem b ε t := by
  unfold timeRem; split_ifs with h
  · linarith
  · push Not at h
    by_cases hge : ε ≤ t - b
    · have : smoothRamp ε (t - b) = 0 := by
        unfold smoothRamp; simp [not_le.mpr (by linarith : 0 < t - b), hge]
      rw [this, mul_zero]; linarith
    · push Not at hge
      have h1 : 0 ≤ smoothRamp ε (t - b) := smoothRamp_nonneg hε (t - b)
      have h2 : smoothRamp ε (t - b) ≤ 1 := smoothRamp_le_one hε (t - b)
      have h3 : (b - t) * 1 ≤ (b - t) * smoothRamp ε (t - b) :=
        mul_le_mul_of_nonpos_left h2 (by linarith)
      linarith

lemma hasDerivAt_timeRem {b ε t : ℝ} (hε : 0 < ε) :
    HasDerivAt (timeRem b ε)
      (if t ≤ b then -1
       else -smoothRamp ε (t - b) + (b - t) * smoothRampDeriv ε (t - b)) t := by
  by_cases hlt : t < b
  · rw [ite_eq_left hlt.le]
    have hev : timeRem b ε =ᶠ[𝓝 t] fun s ↦ b - s := by
      filter_upwards [Iio_mem_nhds hlt] with s hs; exact timeRem_eq_of_le hs.le
    exact (((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
      ).congr_of_eventuallyEq hev
  · by_cases hgt : b < t
    · rw [ite_eq_right (not_le.mpr hgt)]
      have hev : timeRem b ε =ᶠ[𝓝 t] fun s ↦ (b - s) * smoothRamp ε (s - b) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        unfold timeRem; exact ite_eq_right (not_le.mpr hs)
      have hd1 : HasDerivAt (fun s ↦ b - s) (-1) t :=
        ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s ↦ smoothRamp ε (s - b)) (smoothRampDeriv ε (t - b)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - b) 1 t := (hasDerivAt_id t).sub_const b
        exact ((hasDerivAt_smoothRamp hε (t - b)).comp t hsub).congr_deriv (by ring)
      exact ((hd1.mul hd2).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · have heq : t = b := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst t
      rw [ite_eq_left le_rfl]
      have hL : HasDerivWithinAt (timeRem b ε) (-1) (Iic b) b := by
        have h1 : HasDerivWithinAt (fun s ↦ b - s) (-1) (Iic b) b :=
          (((hasDerivAt_const b b).sub (hasDerivAt_id b)).congr_deriv (by ring)).hasDerivWithinAt
        exact h1.congr (fun s hs ↦ timeRem_eq_of_le hs) (timeRem_eq_of_le le_rfl)
      have hR : HasDerivWithinAt (timeRem b ε) (-1) (Ici b) b := by
        have hd1 : HasDerivAt (fun s ↦ b - s) (-1) b :=
          ((hasDerivAt_const b b).sub (hasDerivAt_id b)).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun s ↦ smoothRamp ε (s - b)) (smoothRampDeriv ε (b - b)) b := by
          have hsub : HasDerivAt (fun s : ℝ ↦ s - b) 1 b := (hasDerivAt_id b).sub_const b
          have hsr : HasDerivAt (smoothRamp ε) (smoothRampDeriv ε (b - b)) (b - b) :=
            hasDerivAt_smoothRamp hε (b - b)
          have hc := HasDerivAt.comp (h := fun s : ℝ ↦ s - b) (h₂ := smoothRamp ε) b hsr hsub
          exact hc.congr_deriv (mul_one _)
        have hprod := (hd1.mul hd2).congr_deriv
          (show (-1) * smoothRamp ε (b - b) + (b - b) * smoothRampDeriv ε (b - b) = -1 by
            simp [smoothRamp, smoothRampDeriv])
        exact hprod.hasDerivWithinAt.congr
          (fun s hs ↦ by
            unfold timeRem; by_cases hsb : s = b
            · subst hsb; simp [smoothRamp]
            · exact ite_eq_right (not_le.mpr (lt_of_le_of_ne hs (Ne.symm hsb))))
          (by simp [timeRem, smoothRamp])
      have hu := hL.union hR
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      exact hu

lemma contDiff_timeRem {b ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (timeRem b ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_timeRem hε).differentiableAt, ?_⟩
  have hderiv : deriv (timeRem b ε) = fun t ↦
      if t ≤ b then -1
      else -smoothRamp ε (t - b) + (b - t) * smoothRampDeriv ε (t - b) :=
    funext fun t ↦ (hasDerivAt_timeRem hε).deriv
  rw [hderiv]
  have hf : ∀ t ∈ frontier (Iic b),
      (-1 : ℝ) = -smoothRamp ε (t - b) + (b - t) * smoothRampDeriv ε (t - b) := fun t ht ↦ by
    rw [frontier_Iic] at ht; subst ht; simp [smoothRamp, smoothRampDeriv]
  have h2 : Continuous (fun t : ℝ ↦
      -smoothRamp ε (t - b) + (b - t) * smoothRampDeriv ε (t - b)) :=
    ((contDiff_smoothRamp hε).continuous.comp (continuous_id.sub continuous_const)).neg.add
      ((continuous_const.sub continuous_id).mul
        ((continuous_smoothRampDeriv hε).comp (continuous_id.sub continuous_const)))
  exact Continuous.if (fun t ht ↦ hf t ht) continuous_const h2

/-- Globally `C¹` `d`-dimensional Euclidean-ball backward cone cutoff. -/
def coneCutoffND {d : ℕ} (x₀ : SpaceND d) (R L b η : ℝ) (t : ℝ) (x : SpaceND d) : ℝ :=
  smoothRamp η (‖x - x₀‖ - R - L * timeRem b (R / (2 * (L + 1))) t)

lemma coneCutoffND_eq_of_le {d : ℕ} {x₀ : SpaceND d} {R L b η t : ℝ} {x : SpaceND d}
    (ht : t ≤ b) :
    coneCutoffND x₀ R L b η t x = smoothRamp η (‖x - x₀‖ - R - L * (b - t)) := by
  unfold coneCutoffND; rw [timeRem_eq_of_le ht]

lemma coneCutoffND_eq_one_inside {d : ℕ} {x₀ : SpaceND d} {R L b η t : ℝ} {x : SpaceND d}
    (ht : t ≤ b) (hx : ‖x - x₀‖ ≤ R + L * (b - t)) :
    coneCutoffND x₀ R L b η t x = 1 := by
  rw [coneCutoffND_eq_of_le ht]; unfold smoothRamp; exact ite_eq_left (by linarith)

lemma coneCutoffND_eq_zero_outside {d : ℕ} {x₀ : SpaceND d} {R L b η t : ℝ} {x : SpaceND d}
    (hη : 0 < η) (ht : t ≤ b) (hx : R + L * (b - t) + η ≤ ‖x - x₀‖) :
    coneCutoffND x₀ R L b η t x = 0 := by
  rw [coneCutoffND_eq_of_le ht]; unfold smoothRamp
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]

lemma coneCutoffND_nonneg {d : ℕ} {η : ℝ} (hη : 0 < η) (x₀ : SpaceND d) (R L b t : ℝ)
    (x : SpaceND d) : 0 ≤ coneCutoffND x₀ R L b η t x :=
  smoothRamp_nonneg hη _

lemma coneCutoffND_le_one {d : ℕ} {η : ℝ} (hη : 0 < η) (x₀ : SpaceND d) (R L b t : ℝ)
    (x : SpaceND d) : coneCutoffND x₀ R L b η t x ≤ 1 :=
  smoothRamp_le_one hη _

lemma contDiff_coneCutoffND {d : ℕ} {x₀ : SpaceND d} {R L b η : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hη : 0 < η) :
    ContDiff ℝ 1 (fun p : ℝ × SpaceND d ↦ coneCutoffND x₀ R L b η p.1 p.2) := by
  set ε : ℝ := R / (2 * (L + 1))
  have hε : 0 < ε := by positivity
  have hlow : ∀ t : ℝ, R / 2 ≤ R + L * timeRem b ε t := fun t ↦ by
    have h1 := timeRem_ge_neg (b := b) (t := t) hε
    have h2 : L * (-ε) ≤ L * timeRem b ε t := mul_le_mul_of_nonneg_left h1 hL
    have h3 : L * ε ≤ R / 2 := by
      dsimp [ε]
      have hpos : 0 < 2 * (L + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  rw [contDiff_iff_contDiffAt]
  intro ⟨t, x⟩
  by_cases hnear : ‖x - x₀‖ < R / 2
  · have hopen : IsOpen {p : ℝ × SpaceND d | ‖p.2 - x₀‖ < R / 2} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
    have hev : (fun p : ℝ × SpaceND d ↦ coneCutoffND x₀ R L b η p.1 p.2) =ᶠ[𝓝 (t, x)]
        fun _ ↦ 1 := by
      filter_upwards [hopen.mem_nhds hnear] with ⟨τ, ξ⟩ hξ
      unfold coneCutoffND smoothRamp
      exact ite_eq_left (by linarith [hlow τ, show ‖ξ - x₀‖ < R / 2 from hξ])
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x - x₀ ≠ 0 := by
      intro hz; apply hnear; rw [hz, norm_zero]; linarith
    have hnorm_cd : ContDiffAt ℝ 1 (fun p : ℝ × SpaceND d ↦ ‖p.2 - x₀‖) (t, x) := by
      have hsq : ContDiffAt ℝ 1 (fun p : ℝ × SpaceND d ↦ ‖p.2 - x₀‖ ^ 2) (t, x) := by
        have hsub_cd : ContDiffAt ℝ 1 (fun p : ℝ × SpaceND d ↦ p.2 - x₀) (t, x) :=
          (contDiff_snd.sub contDiff_const).contDiffAt
        simpa [real_inner_self_eq_norm_sq] using hsub_cd.inner ℝ hsub_cd
      have hpos : ‖x - x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      have heq : (fun p : ℝ × SpaceND d ↦ ‖p.2 - x₀‖) =
          fun p ↦ Real.sqrt (‖p.2 - x₀‖ ^ 2) := funext fun p ↦ (Real.sqrt_sq (norm_nonneg _)).symm
      rw [heq]
      exact (Real.contDiffAt_sqrt hpos).comp (t, x) hsq
    have harg : ContDiffAt ℝ 1
        (fun p : ℝ × SpaceND d ↦ ‖p.2 - x₀‖ - R - L * timeRem b ε p.1) (t, x) :=
      (hnorm_cd.sub contDiffAt_const).sub
        (contDiffAt_const.mul
          ((contDiff_timeRem hε).contDiffAt.comp (t, x) contDiff_fst.contDiffAt))
    exact (contDiff_smoothRamp hη).contDiffAt.comp (t, x) harg

/-- Explicit `d`-dimensional Euclidean-ball cone × time-cutoff test function. -/
def coneTimeTestND {d : ℕ} {T : ℝ} (a b : ℝ) (x₀ : SpaceND d) (R L η : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ T) (hR : 0 < R) (hL : 0 ≤ L) (hη : 0 < η) (hab : a ≤ b) :
    TestFunctionND d T where
  toFun t x := timeCutoff η a b t * coneCutoffND x₀ R L b η t x
  R := ‖x₀‖ + R + L * (b - a) + η + 1
  hR_pos := by linarith [norm_nonneg x₀, mul_nonneg hL (show 0 ≤ b - a by linarith)]
  contDiff := ((contDiff_timeCutoff hη a b).comp contDiff_fst).mul
    (contDiff_coneCutoffND hR hL hη)
  supp_time t x h := by
    have htc := timeCutoff_eq_zero_of_outside (t₀ := a) (t₁ := b) (t := t) hη
      (h.elim (fun h0 ↦ Or.inl (by linarith)) (fun h1 ↦ Or.inr (by linarith)))
    rw [htc, zero_mul]
  supp_space t x h := by
    by_cases ht : t ≤ a ∨ b ≤ t
    · simp [timeCutoff_eq_zero_of_outside hη ht]
    · push Not at ht
      have htri : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
      have hlt : L * (b - t) ≤ L * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL
      rw [coneCutoffND_eq_zero_outside hη ht.2.le (by linarith), mul_zero]

/-- Exact `d`-dimensional pointwise Cauchy–Schwarz flux elimination for `coneTimeTestND`. -/
lemma coneTimeTestND_pointwise_le {d : ℕ} {f : ℝ → SpaceND d} {T L R a b η : ℝ}
    {x₀ : SpaceND d}
    (ha : 0 ≤ a) (hb : b ≤ T) (hR : 0 < R) (hL : 0 ≤ L) (hη : 0 < η) (hsep : 2 * η < b - a)
    (hf : ∀ r s : ℝ, ‖f r - f s‖ ≤ L * |r - s|)
    (t : ℝ) (x : SpaceND d) (u v : ℝ) :
    let ψ := coneTimeTestND (T := T) a b x₀ R L η ha hb hR hL hη (by linarith)
    let α' := if t ∈ Icc a (a + η) then -smoothRampDeriv η (t - a)
              else if t ∈ Icc (b - η) b then smoothRampDeriv η (t - (b - η))
              else 0
    kruzkovEntropy v u * ψ.dt t x + ψ.dx t x (kruzkovEntropyFluxND f v u) ≤
      α' * (|u - v| * coneCutoffND x₀ R L b η t x) := by
  intro ψ α'
  by_cases htb : t ≤ b
  · have hα := hasDerivAt_timeCutoff_disjoint (t₀ := a) (t₁ := b) (t := t) hη hsep
    by_cases htb_lt : t < b
    · have hev_t : (fun τ ↦ coneCutoffND x₀ R L b η τ x) =ᶠ[𝓝 t]
          fun τ ↦ smoothRamp η (‖x - x₀‖ - R - L * (b - τ)) := by
        filter_upwards [Iio_mem_nhds htb_lt] with τ hτ
        exact coneCutoffND_eq_of_le hτ.le
      have hβ_dt : HasDerivAt (fun τ ↦ coneCutoffND x₀ R L b η τ x)
          (smoothRampDeriv η (‖x - x₀‖ - R - L * (b - t)) * L) t := by
        have hlin : HasDerivAt (fun τ ↦ ‖x - x₀‖ - R - L * (b - τ)) L t := by
          have := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul L
          exact ((hasDerivAt_const t (‖x - x₀‖ - R)).sub this).congr_deriv (by ring)
        exact ((hasDerivAt_smoothRamp hη _).comp t hlin).congr_of_eventuallyEq hev_t
      have hdt : ψ.dt t x = α' * coneCutoffND x₀ R L b η t x +
          timeCutoff η a b t * (smoothRampDeriv η (‖x - x₀‖ - R - L * (b - t)) * L) :=
        (hα.mul hβ_dt).deriv
      have hflux_le :
          kruzkovEntropy v u * (smoothRampDeriv η (‖x - x₀‖ - R - L * (b - t)) * L) +
            fderiv ℝ (fun y ↦ coneCutoffND x₀ R L b η t y) x (kruzkovEntropyFluxND f v u) ≤ 0 := by
        by_cases hnear : ‖x - x₀‖ < R
        · have hev_x : (fun y ↦ coneCutoffND x₀ R L b η t y) =ᶠ[𝓝 x] fun _ ↦ 1 := by
            filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
              continuous_const).mem_nhds hnear] with y hy
            exact coneCutoffND_eq_one_inside htb
              (by linarith [show ‖y - x₀‖ < R from hy, mul_nonneg hL (show 0 ≤ b - t by linarith)])
          have hdx0 := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hev_x).fderiv
          have hsd0 : smoothRampDeriv η (‖x - x₀‖ - R - L * (b - t)) = 0 := by
            unfold smoothRampDeriv
            exact ite_eq_left (by linarith [mul_nonneg hL (show 0 ≤ b - t by linarith)])
          rw [hdx0, hsd0]; simp
        · have hne : x - x₀ ≠ 0 := by intro hz; apply hnear; rw [hz, norm_zero]; exact hR
          have hsq_fd : HasFDerivAt (fun y : SpaceND d ↦ ‖y - x₀‖ ^ 2)
              ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
            have hsub_fd : HasFDerivAt (fun y : SpaceND d ↦ y - x₀)
                (ContinuousLinearMap.id ℝ (SpaceND d)) x :=
              (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
            have hin := hsub_fd.inner ℝ hsub_fd
            have heq : (fun y : SpaceND d ↦ inner ℝ (y - x₀) (y - x₀)) = fun y ↦ ‖y - x₀‖ ^ 2 :=
              funext fun y ↦ real_inner_self_eq_norm_sq _
            rw [heq] at hin
            refine hin.congr_fderiv ?_
            ext w
            change inner ℝ (x - x₀) w + inner ℝ w (x - x₀) = 2 * inner ℝ (x - x₀) w
            rw [real_inner_comm w (x - x₀)]; ring
          have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hne
          have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * ‖x - x₀‖)) (‖x - x₀‖ ^ 2) := by
            simpa [Real.sqrt_sq hnorm_pos.le] using
              Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')
          have hnorm_fd : HasFDerivAt (fun y : SpaceND d ↦ ‖y - x₀‖)
              ((‖x - x₀‖⁻¹) • innerSL ℝ (x - x₀)) x := by
            have hc := hsqrt_d.comp_hasFDerivAt x hsq_fd
            rw [Function.comp_def] at hc
            have heq : (fun y : SpaceND d ↦ Real.sqrt (‖y - x₀‖ ^ 2)) = fun y ↦ ‖y - x₀‖ :=
              funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
            rw [heq] at hc
            refine hc.congr_fderiv ?_
            ext w; simp [smul_eq_mul]; field_simp [hnorm_pos.ne']
          have hev_x : (fun y ↦ coneCutoffND x₀ R L b η t y) =
              fun y ↦ smoothRamp η (‖y - x₀‖ - R - L * (b - t)) :=
            funext fun y ↦ coneCutoffND_eq_of_le htb
          have hfd_β := (hasDerivAt_smoothRamp hη (‖x - x₀‖ - R - L * (b - t))).comp_hasFDerivAt x
            ((hnorm_fd.sub_const R).sub_const (L * (b - t)))
          rw [Function.comp_def, ← hev_x] at hfd_β
          rw [hfd_β.fderiv]
          have hcs : |(‖x - x₀‖⁻¹ * inner ℝ (x - x₀) (kruzkovEntropyFluxND f v u))| ≤
              ‖kruzkovEntropyFluxND f v u‖ := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
            calc ‖x - x₀‖⁻¹ * |inner ℝ (x - x₀) (kruzkovEntropyFluxND f v u)|
                ≤ ‖x - x₀‖⁻¹ * (‖x - x₀‖ * ‖kruzkovEntropyFluxND f v u‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.mpr hnorm_pos).le
              _ = ‖kruzkovEntropyFluxND f v u‖ := by field_simp [hnorm_pos.ne']
          have hq := kruzkovEntropyFluxND_norm_le hf v u
          have hsd_np : smoothRampDeriv η (‖x - x₀‖ - R - L * (b - t)) ≤ 0 :=
            smoothRampDeriv_nonpos hη _
          unfold kruzkovEntropy
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
          have hbound :
              -(L * |u - v|) ≤ ‖x - x₀‖⁻¹ * inner ℝ (x - x₀) (kruzkovEntropyFluxND f v u) := by
            have := (abs_le.mp (hcs.trans hq)).1; linarith
          nlinarith
      have hdx : ψ.dx t x (kruzkovEntropyFluxND f v u) =
          timeCutoff η a b t *
            fderiv ℝ (fun y ↦ coneCutoffND x₀ R L b η t y) x (kruzkovEntropyFluxND f v u) := by
        have hfd := ((contDiff_coneCutoffND (x₀ := x₀) (b := b) hR hL hη).differentiable
          (by decide) (t, x)).hasFDerivAt.comp x
            ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        have hmul := hfd.const_mul (timeCutoff η a b t)
        have h1 := congrArg (fun M : SpaceND d →L[ℝ] ℝ ↦ M (kruzkovEntropyFluxND f v u)) hmul.fderiv
        have h2 := congrArg (fun M : SpaceND d →L[ℝ] ℝ ↦ M (kruzkovEntropyFluxND f v u)) hfd.fderiv
        dsimp [TestFunctionND.dx, ψ, coneTimeTestND] at h1 ⊢
        rw [h1, smul_apply, smul_eq_mul, ← h2]
        rfl
      rw [hdt, hdx]
      have htc_nn : 0 ≤ timeCutoff η a b t := timeCutoff_nonneg hη a b t
      unfold kruzkovEntropy at hflux_le ⊢
      nlinarith
    · have heq : t = b := le_antisymm htb (not_lt.mp htb_lt)
      subst t
      have htc0 : timeCutoff η a b b = 0 := timeCutoff_eq_zero_of_outside hη (Or.inr le_rfl)
      have hα0 : α' = 0 := by
        dsimp [α']
        rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨by linarith, le_rfl⟩]
        simp [smoothRampDeriv, not_le.mpr hη]
      have hif : (if b ∈ Icc a (a + η) then -smoothRampDeriv η (b - a)
          else if b ∈ Icc (b - η) b then smoothRampDeriv η (b - (b - η)) else 0) = 0 := hα0
      have hdt0 : ψ.dt b x = 0 := by
        have hβd := ((contDiff_coneCutoffND (x₀ := x₀) (b := b) hR hL hη).differentiable
          (by decide) (b, x)).hasFDerivAt.comp_hasDerivAt b
            ((hasDerivAt_id b).prodMk (hasDerivAt_const b x))
        have hmul_d := (hα.mul hβd).deriv
        dsimp [TestFunctionND.dt, ψ, coneTimeTestND, Function.comp_def] at hmul_d ⊢
        change deriv (timeCutoff η a b * fun s ↦ coneCutoffND x₀ R L b η s x) b = 0
        rw [hmul_d, htc0, hif]; ring
      have hdx0 : ψ.dx b x = 0 := by
        have : (fun y ↦ ψ.toFun b y) = fun _ ↦ 0 := funext fun y ↦ by
          dsimp [ψ, coneTimeTestND]; simp [htc0]
        unfold TestFunctionND.dx; simp [this]
      rw [hdt0, hdx0, hα0]; simp
  · push Not at htb
    have htc0 : timeCutoff η a b t = 0 := timeCutoff_eq_zero_of_outside hη (Or.inr htb.le)
    have hα0 : α' = 0 := by
      dsimp [α']
      rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_right (fun h ↦ by linarith [h.2])]
    have hev_t : (fun τ ↦ ψ.toFun τ x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds htb] with τ hτ
      dsimp [ψ, coneTimeTestND]; simp [timeCutoff_eq_zero_of_outside hη (Or.inr hτ.le)]
    have hdt0 : ψ.dt t x = 0 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_t).deriv
    have hdx0 : ψ.dx t x = 0 := by
      have : (fun y ↦ ψ.toFun t y) = fun _ ↦ 0 := funext fun y ↦ by
        dsimp [ψ, coneTimeTestND]; simp [htc0]
      unfold TestFunctionND.dx; simp [this]
    rw [hdt0, hdx0, hα0]; simp

/-- Elementary polynomial shell-volume bound `(w + η)^d - w^d ≤ d * (W + 1)^d * η`. -/
lemma pow_add_sub_pow_le (d : ℕ) {w W η : ℝ} (hw : 0 ≤ w) (hwW : w ≤ W) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) : (w + η) ^ d - w ^ d ≤ (d : ℝ) * (W + 1) ^ d * η := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hW1 : 1 ≤ W + 1 := by linarith
    have h1 : (w + η) ^ (n + 1) - w ^ (n + 1) =
        (w + η) * ((w + η) ^ n - w ^ n) + η * w ^ n := by ring
    rw [h1, Nat.cast_succ, pow_succ]
    have ht1 : (w + η) * ((w + η) ^ n - w ^ n) ≤ (W + 1) * ((n : ℝ) * (W + 1) ^ n * η) :=
      mul_le_mul (by linarith) ih
        (sub_nonneg.mpr (pow_le_pow_left₀ hw (by linarith) n)) (by linarith)
    have ht2 : η * w ^ n ≤ η * ((W + 1) ^ n * (W + 1)) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hw (by linarith) n).trans
          (le_mul_of_one_le_right (pow_nonneg (by linarith) n) hW1)) hη
    linarith

/-- Continuity of the `d`-D Euclidean-ball `L¹` distance `G(t)` on `[0, t₁]` from
`C([0, T]; L¹_loc(ℝ^d))` and slice a.e. `L^∞` bounds. -/
lemma continuousOn_ball_l1_of_l1loc {d : ℕ} {T M L R t₁ : ℝ} {x₀ : SpaceND d}
    {u v : ℝ → SpaceND d → ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R) (ht1 : t₁ ≤ T)
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : SpaceND d ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : SpaceND d ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|)
        (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|)
        (𝓝[Icc 0 T] s) (𝓝 0)) :
    ContinuousOn (fun t ↦
      ∫ x in closedBall x₀ (R + L * (t₁ - t)), |u t x - v t x|) (Icc 0 t₁) := by
  by_cases ht1_nn : 0 ≤ t₁
  swap
  · exact fun t ht ↦ False.elim (by linarith [ht.1, ht.2])
  let r : ℝ → ℝ := fun t ↦ R + L * (t₁ - t)
  let W : ℝ := R + L * t₁
  let K : ℝ := ‖x₀‖ + W + 1
  have hW_nn : 0 ≤ W := add_nonneg hR (mul_nonneg hL ht1_nn)
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith [norm_nonneg x₀]
  have hvol1_nn : 0 ≤ (volume (closedBall (0 : SpaceND d) 1)).toReal := ENNReal.toReal_nonneg
  let Cs : ℝ := 2 * M * (d : ℝ) * (W + 1) ^ d * (volume (closedBall (0 : SpaceND d) 1)).toReal * L
  have hball_sub : ∀ t ∈ Icc (0 : ℝ) t₁, closedBall x₀ (r t) ⊆ closedBall (0 : SpaceND d) K :=
    fun t ht x hx ↦ by
      rw [mem_closedBall, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hx
      have hrt : r t ≤ W := by
        dsimp [r, W]; linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : t₁ - t ≤ t₁) hL]
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
      dsimp [K]; linarith
  have hfin_cb : ∀ (c : SpaceND d) (rad : ℝ),
      IsFiniteMeasure (volume.restrict (closedBall c rad)) := fun c rad ↦
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (isCompact_closedBall c rad).measure_lt_top⟩
  have hI_int : ∀ t ∈ Icc (0 : ℝ) T, ∀ (c : SpaceND d) (rad : ℝ),
      IntegrableOn (fun x ↦ |u t x - v t x|) (closedBall c rad) volume := fun t ht c rad ↦ by
    have := hfin_cb c rad
    refine Integrable.of_bound (((hu_slice t ht).sub (hv_slice t ht)).norm.restrict)
      (2 * M) ?_
    filter_upwards [ae_restrict_of_ae (hu_bd t ht), ae_restrict_of_ae (hv_bd t ht)] with x h1 h2
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  intro s hs
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht1⟩
  have hsub : Icc (0 : ℝ) t₁ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht1
  have hlip : ∀ t ∈ Icc (0 : ℝ) t₁, L * |t - s| ≤ 1 →
      |(∫ x in closedBall x₀ (r t), |u t x - v t x|) -
       (∫ x in closedBall x₀ (r s), |u s x - v s x|)| ≤
        (∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|) +
        (∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|) + Cs * |t - s| := by
    intro t ht hts1
    have htT : t ∈ Icc (0 : ℝ) T := hsub ht
    have htri := abs_sub_le
      (∫ x in closedBall x₀ (r t), |u t x - v t x|)
      (∫ x in closedBall x₀ (r t), |u s x - v s x|)
      (∫ x in closedBall x₀ (r s), |u s x - v s x|)
    have hp1 : |(∫ x in closedBall x₀ (r t), |u t x - v t x|) -
        (∫ x in closedBall x₀ (r t), |u s x - v s x|)| ≤
        (∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|) +
        (∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|) := by
      have hiuK : IntegrableOn (fun x ↦ |u t x - u s x|) (closedBall (0 : SpaceND d) K) volume := by
        have := hfin_cb 0 K
        refine Integrable.of_bound (((hu_slice t htT).sub (hu_slice s hsT)).norm.restrict)
          (2 * M) ?_
        filter_upwards [ae_restrict_of_ae (hu_bd t htT),
          ae_restrict_of_ae (hu_bd s hsT)] with x h1 h2
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
      have hivK : IntegrableOn (fun x ↦ |v t x - v s x|) (closedBall (0 : SpaceND d) K) volume := by
        have := hfin_cb 0 K
        refine Integrable.of_bound (((hv_slice t htT).sub (hv_slice s hsT)).norm.restrict)
          (2 * M) ?_
        filter_upwards [ae_restrict_of_ae (hv_bd t htT),
          ae_restrict_of_ae (hv_bd s hsT)] with x h1 h2
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
      have hiu := hiuK.mono_set (hball_sub t ht)
      have hiv := hivK.mono_set (hball_sub t ht)
      rw [← integral_sub (hI_int t htT _ _) (hI_int s hsT _ _)]
      calc |∫ x in closedBall x₀ (r t), (|u t x - v t x| - |u s x - v s x|)|
          ≤ ∫ x in closedBall x₀ (r t), |(|u t x - v t x| - |u s x - v s x|)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in closedBall x₀ (r t), (|u t x - u s x| + |v t x - v s x|) :=
            integral_mono ((hI_int t htT _ _).sub (hI_int s hsT _ _)).norm (hiu.add hiv) fun x ↦ by
              have hrev := abs_abs_sub_abs_le_abs_sub (u t x - v t x) (u s x - v s x)
              rw [show (u t x - v t x) - (u s x - v s x) =
                (u t x - u s x) - (v t x - v s x) by ring]
                at hrev
              exact hrev.trans (abs_sub _ _)
        _ = (∫ x in closedBall x₀ (r t), |u t x - u s x|) +
            (∫ x in closedBall x₀ (r t), |v t x - v s x|) := integral_add hiu hiv
        _ ≤ (∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|) +
            (∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|) :=
            add_le_add
              (setIntegral_mono_set hiuK (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (hball_sub t ht).eventuallyLE)
              (setIntegral_mono_set hivK (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (hball_sub t ht).eventuallyLE)
    have hshell_bd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ W → b - a ≤ 1 →
        |(∫ x in closedBall x₀ b, |u s x - v s x|) -
         (∫ x in closedBall x₀ a, |u s x - v s x|)| ≤
          2 * M * (d : ℝ) * (W + 1) ^ d *
            (volume (closedBall (0 : SpaceND d) 1)).toReal * (b - a) := by
      intro a b ha hab hbW hba1
      have hsub_ab : closedBall x₀ a ⊆ closedBall x₀ b := closedBall_subset_closedBall hab
      have hdiff_eq : (∫ x in closedBall x₀ b, |u s x - v s x|) -
          (∫ x in closedBall x₀ a, |u s x - v s x|) =
          ∫ x in (closedBall x₀ b \ closedBall x₀ a), |u s x - v s x| := by
        have h := setIntegral_sdiff measurableSet_closedBall (hI_int s hsT x₀ b) hsub_ab
        exact h.symm
      rw [hdiff_eq]
      have hnn : 0 ≤ ∫ x in (closedBall x₀ b \ closedBall x₀ a), |u s x - v s x| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      rw [abs_of_nonneg hnn]
      have hvol_diff : (volume (closedBall x₀ b \ closedBall x₀ a)).toReal ≤
          (d : ℝ) * (W + 1) ^ d * (volume (closedBall (0 : SpaceND d) 1)).toReal * (b - a) := by
        rw [measure_sdiff hsub_ab measurableSet_closedBall.nullMeasurableSet
          (isCompact_closedBall x₀ a).measure_lt_top.ne,
          Measure.addHaar_closedBall volume x₀ (by linarith : 0 ≤ b),
          Measure.addHaar_closedBall volume x₀ ha,
          show Module.finrank ℝ (SpaceND d) = d by simp [SpaceND],
          ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
          ← ENNReal.ofReal_sub _ (pow_nonneg ha d),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_pow_left₀ ha hab d))]
        have hvb : (volume (ball (0 : SpaceND d) 1)).toReal ≤
            (volume (closedBall (0 : SpaceND d) 1)).toReal :=
          ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
            (measure_mono ball_subset_closedBall)
        have hpow := pow_add_sub_pow_le d ha (hab.trans hbW) (by linarith : 0 ≤ b - a) hba1
        rw [show a + (b - a) = b by ring] at hpow
        calc (b ^ d - a ^ d) * (volume (ball (0 : SpaceND d) 1)).toReal
            ≤ ((d : ℝ) * (W + 1) ^ d * (b - a)) * (volume (ball (0 : SpaceND d) 1)).toReal :=
              mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
          _ ≤ ((d : ℝ) * (W + 1) ^ d * (b - a)) *
                (volume (closedBall (0 : SpaceND d) 1)).toReal :=
              mul_le_mul_of_nonneg_left hvb
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (by linarith) d))
                  (sub_nonneg.mpr hab))
          _ = (d : ℝ) * (W + 1) ^ d * (volume (closedBall (0 : SpaceND d) 1)).toReal * (b - a) :=
              by ring
      have hle_const : ∫ x in (closedBall x₀ b \ closedBall x₀ a), |u s x - v s x| ≤
          2 * M * (volume (closedBall x₀ b \ closedBall x₀ a)).toReal := by
        have h1 : IntegrableOn (fun _ : SpaceND d ↦ 2 * M)
            (closedBall x₀ b \ closedBall x₀ a) volume :=
          integrableOn_const ((measure_mono sdiff_subset).trans_lt
            (isCompact_closedBall x₀ b).measure_lt_top).ne
        calc ∫ x in (closedBall x₀ b \ closedBall x₀ a), |u s x - v s x|
            ≤ ∫ _x in (closedBall x₀ b \ closedBall x₀ a), (2 * M) := by
              refine integral_mono_ae ((hI_int s hsT x₀ b).mono_set sdiff_subset) h1 ?_
              filter_upwards [ae_restrict_of_ae (hu_bd s hsT), ae_restrict_of_ae (hv_bd s hsT)]
                with x hux hvx
              exact (abs_sub _ _).trans (by linarith)
          _ = 2 * M * (volume (closedBall x₀ b \ closedBall x₀ a)).toReal := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      exact hle_const.trans (by nlinarith)
    have hrt_nn : 0 ≤ r t := add_nonneg hR (mul_nonneg hL (by linarith [ht.2]))
    have hrs_nn : 0 ≤ r s := add_nonneg hR (mul_nonneg hL (by linarith [hs.2]))
    have hrt_W : r t ≤ W := by
      dsimp [r, W]; linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : t₁ - t ≤ t₁) hL]
    have hrs_W : r s ≤ W := by
      dsimp [r, W]; linarith [mul_le_mul_of_nonneg_left (by linarith [hs.1] : t₁ - s ≤ t₁) hL]
    have hp2 : |(∫ x in closedBall x₀ (r t), |u s x - v s x|) -
        (∫ x in closedBall x₀ (r s), |u s x - v s x|)| ≤ Cs * |t - s| := by
      have hrd : |r t - r s| = L * |t - s| := by
        dsimp [r]; rw [show R + L * (t₁ - t) - (R + L * (t₁ - s)) = -(L * (t - s)) by ring,
          abs_neg, abs_mul, abs_of_nonneg hL]
      rcases le_or_gt (r s) (r t) with hle | hlt
      · have hb := hshell_bd (r s) (r t) hrs_nn hle hrt_W
          (by rw [← abs_of_nonneg (sub_nonneg.mpr hle), hrd]; exact hts1)
        have hba : r t - r s = L * |t - s| := by
          rw [← abs_of_nonneg (sub_nonneg.mpr hle), hrd]
        rw [hba] at hb; dsimp [Cs]; linarith
      · have hb := hshell_bd (r t) (r s) hrt_nn hlt.le hrs_W
          (by rw [← abs_of_nonneg (sub_nonneg.mpr hlt.le), abs_sub_comm, hrd]; exact hts1)
        have hba : r s - r t = L * |t - s| := by
          rw [← abs_of_nonneg (sub_nonneg.mpr hlt.le), abs_sub_comm, hrd]
        rw [abs_sub_comm]; rw [hba] at hb; dsimp [Cs]; linarith
    linarith
  have hlim_rhs : Tendsto (fun t ↦
      (∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|) +
      (∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|) + Cs * |t - s|)
      (𝓝[Icc 0 t₁] s) (𝓝 0) := by
    have h1 := (hu_cont s hsT K).mono_left (nhdsWithin_mono s hsub)
    have h2 := (hv_cont s hsT K).mono_left (nhdsWithin_mono s hsub)
    have h3 : Tendsto (fun t ↦ Cs * |t - s|) (𝓝[Icc 0 t₁] s) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ Cs * |t - s|) := by fun_prop
      simpa [sub_self, abs_zero, mul_zero] using
        (hc.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 t₁))
    simpa using (h1.add h2).add h3
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ t : ℝ in 𝓝[Icc 0 t₁] s, L * |t - s| ≤ 1 := by
    have hc : Tendsto (fun t : ℝ ↦ L * |t - s|) (𝓝[Icc 0 t₁] s) (𝓝 0) := by
      have hc0 : Continuous (fun t : ℝ ↦ L * |t - s|) := by fun_prop
      simpa [sub_self, abs_zero, mul_zero] using
        (hc0.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 t₁))
    filter_upwards [(Metric.tendsto_nhds.mp hc) 1 one_pos] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL (abs_nonneg _))] at ht
    exact ht.le
  filter_upwards [self_mem_nhdsWithin, hsmall, (Metric.tendsto_nhds.mp hlim_rhs) ε hε]
    with t ht hts1 hlt
  have hnn : 0 ≤ (∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|) +
      (∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|) + Cs * |t - s| :=
    add_nonneg (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _))
      (mul_nonneg (by dsimp [Cs]; positivity) (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hlip t ht hts1) hlt

set_option maxHeartbeats 800000 in
-- Kernel reduction over the d-D Euclidean-ball cone cutoff and mollified product measure.
/-- Strictly interior `d`-D Kružkov Euclidean-ball `L¹`-contraction (`0 < a < b < T`, `0 < R`). -/
lemma kruzkov_l1_contraction_nd_interior {d : ℕ} {f : ℝ → SpaceND d} {T M L R a b : ℝ}
    {x₀ : SpaceND d} {u v : ℝ → SpaceND d → ℝ}
    (hu : IsKruzkovEntropySolutionND f T u)
    (hv : IsKruzkovEntropySolutionND f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd_prod : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd_prod : ∀ᵐ p : ℝ × SpaceND d ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
    (hG_cont : ContinuousOn (fun t ↦
      ∫ x in closedBall x₀ (R + L * (b - t)), |u t x - v t x|) (Icc a b))
    (hL : 0 ≤ L) (hR : 0 < R) (ha : 0 < a) (hab : a < b) (hb : b < T)
    (hf : ∀ r s : ℝ, ‖f r - f s‖ ≤ L * |r - s|) :
    ∫ x in closedBall x₀ R, |u b x - v b x| ≤
      ∫ x in closedBall x₀ (R + L * (b - a)), |u a x - v a x| := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨u', hu'_meas, hu'_bd, hu'_ae⟩ := exists_measurable_bdd_ae_eq_nd hM hu_meas hu_bd_prod
  obtain ⟨v', hv'_meas, hv'_bd, hv'_ae⟩ := exists_measurable_bdd_ae_eq_nd hM hv_meas hv_bd_prod
  have hu' := isKruzkovEntropySolutionND_congr_ae hT hu hu'_ae
  have hv' := isKruzkovEntropySolutionND_congr_ae hT hv hv'_ae
  let G : ℝ → ℝ := fun t ↦ ∫ x in closedBall x₀ (R + L * (b - t)), |u t x - v t x|
  let G' : ℝ → ℝ := fun t ↦ ∫ x in closedBall x₀ (R + L * (b - t)), |u' t x - v' t x|
  have hG_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc 0 T)), G' t = G t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu'_ae, Measure.ae_ae_of_ae_prod hv'_ae] with t h1 h2
    dsimp only [G, G']
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hx1 hx2
    simp [hx1, hx2]
  let W : ℝ := R + L * (b - a)
  let Cs : ℝ := 2 * M * (d : ℝ) * (W + 1) ^ d * (volume (closedBall (0 : SpaceND d) 1)).toReal
  have hCs_nn : 0 ≤ Cs := by
    dsimp [Cs]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hflux_ineq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (b - η + s) ≤
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (a + s) + Cs * η) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : 0 < (b - a) / 2) one_pos)]
      with η ⟨hη, hηlt⟩
    have hsep : 2 * η < b - a := by linarith [lt_of_lt_of_le hηlt (min_le_left _ _)]
    have hη1 : η ≤ 1 := (lt_of_lt_of_le hηlt (min_le_right _ _)).le
    set ψ := coneTimeTestND (T := T) a b x₀ R L η ha.le hb.le hR hL hη hab.le
    set δ₀ : ℝ := min a (T - b) / 2
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hT_big : 2 * δ₀ ≤ T := by
      dsimp [δ₀]; linarith [min_le_left a (T - b), min_le_right a (T - b)]
    have hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0 := fun t x ht ↦ by
      have hout : t ≤ a ∨ b ≤ t := by
        rcases ht with hl | hr
        · left; dsimp [δ₀] at hl; linarith [min_le_left a (T - b)]
        · right; dsimp [δ₀] at hr; linarith [min_le_right a (T - b)]
      simp [ψ, coneTimeTestND, timeCutoff_eq_zero_of_outside hη hout]
    have hkato := kruzkov_kato_nd hu' hv' hu'_meas.aestronglyMeasurable
      hv'_meas.aestronglyMeasurable hM
      (Eventually.of_forall fun p ↦ hu'_bd p.1 p.2)
      (Eventually.of_forall fun p ↦ hv'_bd p.1 p.2)
      hL hf ψ (fun t x ↦ mul_nonneg (timeCutoff_nonneg hη a b t)
        (coneCutoffND_nonneg hη x₀ R L b t x))
      hδ₀ hT_big ψ.hR_pos hψ_t ψ.supp_space
    let α' : ℝ → ℝ := fun t ↦
      if t ∈ Icc a (a + η) then -smoothRampDeriv η (t - a)
      else if t ∈ Icc (b - η) b then smoothRampDeriv η (t - (b - η))
      else 0
    let F : ℝ → ℝ := fun t ↦ ∫ x : SpaceND d, |u' t x - v' t x| * coneCutoffND x₀ R L b η t x
    have hsupp_cb : ∀ t ∈ Icc a b, ∀ x : SpaceND d,
        x ∉ closedBall (0 : SpaceND d) ψ.R → coneCutoffND x₀ R L b η t x = 0 := fun t ht x hx ↦ by
      rw [mem_closedBall, dist_zero_right] at hx
      have htri : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
      have hlt : L * (b - t) ≤ L * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL
      exact coneCutoffND_eq_zero_outside hη ht.2 (by dsimp [ψ, coneTimeTestND] at hx; linarith)
    have hF_eq_cb : ∀ t ∈ Icc a b,
        F t = ∫ x in closedBall (0 : SpaceND d) ψ.R,
          |u' t x - v' t x| * coneCutoffND x₀ R L b η t x :=
      fun t ht ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hsupp_cb t ht x hx]).symm
    have hfin_ψR : IsFiniteMeasure (volume.restrict (closedBall (0 : SpaceND d) ψ.R)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hβ_cont : Continuous (fun p : ℝ × SpaceND d ↦ coneCutoffND x₀ R L b η p.1 p.2) :=
      (contDiff_coneCutoffND hR hL hη).continuous
    have hα'_cont : Continuous α' :=
      ((contDiff_timeCutoff hη a b).continuous_deriv (by decide)).congr fun t ↦
        (hasDerivAt_timeCutoff_disjoint (t₀ := a) (t₁ := b) (t := t) hη hsep).deriv
    have hF_meas_cb : Measurable (fun t ↦
        ∫ x in closedBall (0 : SpaceND d) ψ.R, |u' t x - v' t x| * coneCutoffND x₀ R L b η t x) :=
      ((measurable_abs_sub hu'_meas hv'_meas).mul hβ_cont.measurable).stronglyMeasurable
        |>.integral_prod_right.measurable
    have hvolR_nn : 0 ≤ (volume (closedBall (0 : SpaceND d) ψ.R)).toReal := ENNReal.toReal_nonneg
    have hF_bd_cb : ∀ t : ℝ,
        |∫ x in closedBall (0 : SpaceND d) ψ.R, |u' t x - v' t x| * coneCutoffND x₀ R L b η t x| ≤
          2 * M * (volume (closedBall (0 : SpaceND d) ψ.R)).toReal := fun t ↦ by
      calc _ ≤ ∫ x in closedBall (0 : SpaceND d) ψ.R,
                |(|u' t x - v' t x| * coneCutoffND x₀ R L b η t x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in closedBall (0 : SpaceND d) ψ.R, (2 * M) := by
            refine integral_mono ?_ (integrableOn_const
              (isCompact_closedBall (0 : SpaceND d) ψ.R).measure_lt_top.ne) fun x ↦ ?_
            · refine Integrable.of_bound
                (((measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
                    (hv'_meas.comp (measurable_const.prodMk measurable_id))).mul
                  (hβ_cont.comp (continuous_const.prodMk continuous_id)).measurable
                ).norm.aestronglyMeasurable) (2 * M) (Eventually.of_forall fun x ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_abs,
                    abs_of_nonneg (coneCutoffND_nonneg hη _ _ _ _ _ _)]
                  nlinarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x,
                    coneCutoffND_le_one hη x₀ R L b t x, coneCutoffND_nonneg hη x₀ R L b t x])
            · rw [abs_mul, abs_abs, abs_of_nonneg (coneCutoffND_nonneg hη _ _ _ _ _ _)]
              nlinarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x,
                coneCutoffND_le_one hη x₀ R L b t x, coneCutoffND_nonneg hη x₀ R L b t x]
        _ = 2 * M * (volume (closedBall (0 : SpaceND d) ψ.R)).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    let Fcb : ℝ → ℝ := fun t ↦
      ∫ x in closedBall (0 : SpaceND d) ψ.R, |u' t x - v' t x| * coneCutoffND x₀ R L b η t x
    have hint_t_α : ∀ c d' : ℝ, IntervalIntegrable (fun t ↦ α' t * Fcb t) volume c d' :=
      fun c d' ↦ by
        obtain ⟨Cα, hCα⟩ := isCompact_uIcc.exists_bound_of_continuousOn
          (hα'_cont.continuousOn (s := uIcc c d'))
        refine intervalIntegrable_of_bdd
          (C := max Cα 0 * (2 * M * (volume (closedBall (0 : SpaceND d) ψ.R)).toReal))
          (hα'_cont.measurable.mul hF_meas_cb) fun t ht ↦ ?_
        rw [abs_mul]
        exact mul_le_mul
          (le_trans (by simpa [Real.norm_eq_abs] using hCα t (uIoc_subset_uIcc ht))
            (le_max_left _ _))
          (hF_bd_cb t) (abs_nonneg _) (le_max_right _ _)
    have hint_t_kato : IntervalIntegrable (fun t ↦ ∫ x : SpaceND d,
        (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
          ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x)))) volume 0 T := by
      have hK_c : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) ψ.R) :=
        isCompact_Icc.prod (isCompact_closedBall 0 ψ.R)
      obtain ⟨C1, hC1⟩ := hK_c.exists_bound_of_continuousOn ψ.continuous_dt.continuousOn
      obtain ⟨C2, hC2⟩ := hK_c.exists_bound_of_continuousOn ψ.continuous_dx.continuousOn
      let B1 := max C1 0; let B2 := max C2 0
      have hrew : (fun t : ℝ ↦ ∫ x : SpaceND d,
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x)))) =
          fun t : ℝ ↦ ∫ x in closedBall (0 : SpaceND d) ψ.R,
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x))) :=
        funext fun t ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [mem_closedBall, dist_zero_right] at hx
          have ⟨hdt0, hdx0⟩ := ψ.derivs_zero_of_outside t x (not_le.mp hx)
          simp [hdt0, hdx0]).symm
      have hm_in : Measurable (fun p : ℝ × SpaceND d ↦
          kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
            ψ.dx p.1 p.2 (kruzkovEntropyFluxND f (v' p.1 p.2) (u' p.1 p.2))) :=
        ((measurable_abs_sub hu'_meas hv'_meas).mul ψ.continuous_dt.measurable).add
          (((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
            (ψ.continuous_dx.measurable.prodMk
              (measurable_kruzkovEntropyFluxND_comp hL hf hv'_meas hu'_meas)))
      refine intervalIntegrable_of_bdd
        (C := (2 * M * B1 + B2 * (L * (2 * M))) * (volume (closedBall (0 : SpaceND d) ψ.R)).toReal)
        (by rw [hrew]; exact hm_in.stronglyMeasurable.integral_prod_right.measurable) fun t ht ↦ ?_
      rw [uIoc_of_le hT] at ht; have ht_cl : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
      rw [congrFun hrew t]
      calc _ ≤ ∫ x in closedBall (0 : SpaceND d) ψ.R,
                |kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
                  ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in closedBall (0 : SpaceND d) ψ.R, (2 * M * B1 + B2 * (L * (2 * M))) := by
            refine integral_mono_ae ?_ (integrableOn_const
              (isCompact_closedBall (0 : SpaceND d) ψ.R).measure_lt_top.ne) ?_
            · refine Integrable.of_bound
                ((hm_in.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
                (2 * M * B1 + B2 * (L * (2 * M))) ?_
              filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
              rw [Real.norm_eq_abs, abs_abs]
              have hηb : |kruzkovEntropy (v' t x) (u' t x)| ≤ 2 * M := by
                unfold kruzkovEntropy; rw [abs_abs]
                linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x]
              have hqb : ‖kruzkovEntropyFluxND f (v' t x) (u' t x)‖ ≤ L * (2 * M) :=
                (kruzkovEntropyFluxND_norm_le hf _ _).trans
                  (mul_le_mul_of_nonneg_left
                    (by linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x]) hL)
              have h1 : |ψ.dt t x| ≤ B1 :=
                le_trans (by simpa [Real.norm_eq_abs] using hC1 (t, x) ⟨ht_cl, hx⟩)
                  (le_max_left _ _)
              have h2 : ‖ψ.dx t x‖ ≤ B2 := le_trans (hC2 (t, x) ⟨ht_cl, hx⟩) (le_max_left _ _)
              calc _ ≤ |kruzkovEntropy (v' t x) (u' t x)| * |ψ.dt t x| +
                      ‖ψ.dx t x‖ * ‖kruzkovEntropyFluxND f (v' t x) (u' t x)‖ := by
                    rw [← abs_mul]
                    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
                    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (ψ.dx t x) _
                _ ≤ 2 * M * B1 + B2 * (L * (2 * M)) := add_le_add
                      (mul_le_mul hηb h1 (abs_nonneg _) (by positivity))
                      (mul_le_mul h2 hqb (norm_nonneg _) (le_max_right _ _))
            · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
              have hηb : |kruzkovEntropy (v' t x) (u' t x)| ≤ 2 * M := by
                unfold kruzkovEntropy; rw [abs_abs]
                linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x]
              have hqb : ‖kruzkovEntropyFluxND f (v' t x) (u' t x)‖ ≤ L * (2 * M) :=
                (kruzkovEntropyFluxND_norm_le hf _ _).trans
                  (mul_le_mul_of_nonneg_left
                    (by linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x]) hL)
              have h1 : |ψ.dt t x| ≤ B1 :=
                le_trans (by simpa [Real.norm_eq_abs] using hC1 (t, x) ⟨ht_cl, hx⟩)
                  (le_max_left _ _)
              have h2 : ‖ψ.dx t x‖ ≤ B2 := le_trans (hC2 (t, x) ⟨ht_cl, hx⟩) (le_max_left _ _)
              calc _ ≤ |kruzkovEntropy (v' t x) (u' t x)| * |ψ.dt t x| +
                      ‖ψ.dx t x‖ * ‖kruzkovEntropyFluxND f (v' t x) (u' t x)‖ := by
                    rw [← abs_mul]
                    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
                    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (ψ.dx t x) _
                _ ≤ 2 * M * B1 + B2 * (L * (2 * M)) := add_le_add
                      (mul_le_mul hηb h1 (abs_nonneg _) (by positivity))
                      (mul_le_mul h2 hqb (norm_nonneg _) (le_max_right _ _))
        _ = (2 * M * B1 + B2 * (L * (2 * M))) *
              (volume (closedBall (0 : SpaceND d) ψ.R)).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hstep1 : 0 ≤ ∫ t in (0 : ℝ)..T, α' t * Fcb t := by
      refine hkato.trans ?_
      refine intervalIntegral.integral_mono_on hT hint_t_kato (hint_t_α 0 T) fun t ht ↦ ?_
      have hK_c : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : SpaceND d) ψ.R) :=
        isCompact_Icc.prod (isCompact_closedBall 0 ψ.R)
      obtain ⟨C1, hC1⟩ := hK_c.exists_bound_of_continuousOn ψ.continuous_dt.continuousOn
      obtain ⟨C2, hC2⟩ := hK_c.exists_bound_of_continuousOn ψ.continuous_dx.continuousOn
      let B1 := max C1 0; let B2 := max C2 0
      have hlhs_eq : ∫ x : SpaceND d,
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x))) =
          ∫ x in closedBall (0 : SpaceND d) ψ.R,
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x))) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [mem_closedBall, dist_zero_right] at hx
          have ⟨hdt0, hdx0⟩ := ψ.derivs_zero_of_outside t x (not_le.mp hx)
          simp [hdt0, hdx0]).symm
      rw [hlhs_eq]; dsimp only [Fcb]; rw [← integral_const_mul]
      have hiL : IntegrableOn (fun x : SpaceND d ↦
          kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
            ψ.dx t x (kruzkovEntropyFluxND f (v' t x) (u' t x)))
          (closedBall (0 : SpaceND d) ψ.R) volume := by
        refine Integrable.of_bound
          ((((measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
              (hv'_meas.comp (measurable_const.prodMk measurable_id))).mul
              (ψ.continuous_dt.comp (continuous_const.prodMk continuous_id)).measurable).add
            (((continuous_fst.clm_apply continuous_snd) :
        Continuous fun q : (SpaceND d →L[ℝ] ℝ) × SpaceND d ↦ q.1 q.2).measurable.comp
              ((ψ.continuous_dx.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
                (measurable_kruzkovEntropyFluxND_comp hL hf
                  (hv'_meas.comp (measurable_const.prodMk measurable_id))
                  (hu'_meas.comp (measurable_const.prodMk measurable_id)))))
          ).aestronglyMeasurable) (2 * M * B1 + B2 * (L * (2 * M))) ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        rw [Real.norm_eq_abs]
        have hηb : |kruzkovEntropy (v' t x) (u' t x)| ≤ 2 * M := by
          unfold kruzkovEntropy; rw [abs_abs]
          linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x]
        have hqb : ‖kruzkovEntropyFluxND f (v' t x) (u' t x)‖ ≤ L * (2 * M) :=
          (kruzkovEntropyFluxND_norm_le hf _ _).trans
            (mul_le_mul_of_nonneg_left
              (by linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x]) hL)
        have h1 : |ψ.dt t x| ≤ B1 :=
          le_trans (by simpa [Real.norm_eq_abs] using hC1 (t, x) ⟨ht, hx⟩) (le_max_left _ _)
        have h2 : ‖ψ.dx t x‖ ≤ B2 := le_trans (hC2 (t, x) ⟨ht, hx⟩) (le_max_left _ _)
        calc _ ≤ |kruzkovEntropy (v' t x) (u' t x)| * |ψ.dt t x| +
                ‖ψ.dx t x‖ * ‖kruzkovEntropyFluxND f (v' t x) (u' t x)‖ := by
              rw [← abs_mul]
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (ψ.dx t x) _
          _ ≤ 2 * M * B1 + B2 * (L * (2 * M)) := add_le_add
                (mul_le_mul hηb h1 (abs_nonneg _) (by positivity))
                (mul_le_mul h2 hqb (norm_nonneg _) (le_max_right _ _))
      have hiR : IntegrableOn (fun x : SpaceND d ↦
          α' t * (|u' t x - v' t x| * coneCutoffND x₀ R L b η t x))
          (closedBall (0 : SpaceND d) ψ.R) volume :=
        (Integrable.of_bound
          ((measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
              (hv'_meas.comp (measurable_const.prodMk measurable_id))).mul
            (hβ_cont.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
            rw [Real.norm_eq_abs, abs_mul, abs_abs,
              abs_of_nonneg (coneCutoffND_nonneg hη _ _ _ _ _ _)]
            nlinarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x,
              coneCutoffND_le_one hη x₀ R L b t x, coneCutoffND_nonneg hη x₀ R L b t x])
        ).const_mul (α' t)
      exact integral_mono hiL hiR fun x ↦
        coneTimeTestND_pointwise_le ha.le hb.le hR hL hη hsep hf t x (u' t x) (v' t x)
    have hsplit : ∫ t in (0 : ℝ)..T, α' t * Fcb t =
        (∫ t in a..(a + η), (-smoothRampDeriv η (t - a)) * Fcb t) -
        (∫ t in (b - η)..b, (-smoothRampDeriv η (t - (b - η))) * Fcb t) := by
      have i1 := hint_t_α 0 a; have i2 := hint_t_α a (a + η)
      have i3 := hint_t_α (a + η) (b - η); have i4 := hint_t_α (b - η) b; have i5 := hint_t_α b T
      have hz1 : ∫ t in (0 : ℝ)..a, α' t * Fcb t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ha.le] at ht
        by_cases h0 : t = a
        · subst h0; dsimp [α']; rw [ite_eq_left ⟨le_rfl, by linarith⟩]; simp [smoothRampDeriv]
        · dsimp [α']; rw [ite_eq_right (fun h ↦ h0 (le_antisymm ht.2 h.1)),
            ite_eq_right (fun h ↦ by linarith [h.1, ht.2]), zero_mul]
      have hz3 : ∫ t in (a + η)..(b - η), α' t * Fcb t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le (by linarith)] at ht
        by_cases h0 : t = a + η
        · subst h0; dsimp [α']; rw [ite_eq_left ⟨by linarith, le_rfl⟩]
          simp [smoothRampDeriv, not_le.mpr hη]
        · by_cases h1 : t = b - η
          · subst h1; dsimp [α']
            rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨le_rfl, by linarith⟩]
            simp [smoothRampDeriv]
          · dsimp [α']; rw [ite_eq_right (fun h ↦ h0 (le_antisymm h.2 ht.1)),
              ite_eq_right (fun h ↦ h1 (le_antisymm ht.2 h.1)), zero_mul]
      have hz5 : ∫ t in b..T, α' t * Fcb t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hb.le] at ht
        by_cases h1 : t = b
        · subst h1; dsimp [α']
          rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨by linarith, le_rfl⟩]
          simp [smoothRampDeriv, not_le.mpr hη]
        · dsimp [α']; rw [ite_eq_right (fun h ↦ by linarith [h.2, ht.1]),
            ite_eq_right (fun h ↦ h1 (le_antisymm h.2 ht.1)), zero_mul]
      have he2 : ∫ t in a..(a + η), α' t * Fcb t =
          ∫ t in a..(a + η), (-smoothRampDeriv η (t - a)) * Fcb t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; dsimp [α']; rw [ite_eq_left ht]
      have he4 : ∫ t in (b - η)..b, α' t * Fcb t =
          -(∫ t in (b - η)..b, (-smoothRampDeriv η (t - (b - η))) * Fcb t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith)] at ht
        have hnot : ¬ t ∈ Icc a (a + η) := fun h ↦ by linarith [h.2, ht.1]
        dsimp [α']; rw [ite_eq_right hnot, ite_eq_left ht]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals (((i1.trans i2).trans i3).trans i4) i5,
        ← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
        ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
        hz1, hz3, hz5, he2, he4]; ring
    rw [hsplit] at hstep1
    have hshift0 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * Fcb (a + s) =
        ∫ t in a..(a + η), (-smoothRampDeriv η (t - a)) * Fcb t := by
      simpa [add_zero] using intervalIntegral.integral_comp_add_left
        (fun t ↦ (-smoothRampDeriv η (t - a)) * Fcb t) a (a := 0) (b := η)
    have hshift1 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * Fcb (b - η + s) =
        ∫ t in (b - η)..b, (-smoothRampDeriv η (t - (b - η))) * Fcb t := by
      simpa [sub_add_cancel] using intervalIntegral.integral_comp_add_left
        (fun t ↦ (-smoothRampDeriv η (t - (b - η))) * Fcb t) (b - η) (a := 0) (b := η)
    have hball_bounds : ∀ t ∈ Icc a b,
        G' t ≤ Fcb t ∧ Fcb t ≤ G' t + Cs * η := fun t ht ↦ by
      set rad := R + L * (b - t)
      have hrad_nn : 0 ≤ rad := add_nonneg hR.le (mul_nonneg hL (by linarith [ht.2]))
      have hrad_W : rad ≤ W := by
        dsimp [rad, W]
        linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : b - t ≤ b - a) hL]
      have hcb1 : closedBall x₀ rad ⊆ closedBall (0 : SpaceND d) ψ.R := fun x hx ↦ by
        rw [mem_closedBall, dist_zero_right]; rw [mem_closedBall, dist_eq_norm] at hx
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
        dsimp [ψ, coneTimeTestND, rad] at hx ⊢
        linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : b - t ≤ b - a) hL]
      have hcb2 : closedBall x₀ (rad + η) ⊆ closedBall (0 : SpaceND d) ψ.R := fun x hx ↦ by
        rw [mem_closedBall, dist_zero_right]; rw [mem_closedBall, dist_eq_norm] at hx
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
        dsimp [ψ, coneTimeTestND, rad] at hx ⊢
        linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : b - t ≤ b - a) hL]
      have hi_cb : IntegrableOn (fun x ↦ |u' t x - v' t x| * coneCutoffND x₀ R L b η t x)
          (closedBall (0 : SpaceND d) ψ.R) volume :=
        Integrable.of_bound
          ((measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
              (hv'_meas.comp (measurable_const.prodMk measurable_id))).mul
            (hβ_cont.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_abs,
              abs_of_nonneg (coneCutoffND_nonneg hη _ _ _ _ _ _)]
            nlinarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x,
              coneCutoffND_le_one hη x₀ R L b t x, coneCutoffND_nonneg hη x₀ R L b t x])
      have hi_d : IntegrableOn (fun x ↦ |u' t x - v' t x|) (closedBall x₀ rad) volume := by
        have hfin : (volume : Measure (SpaceND d)) (closedBall x₀ rad) < ⊤ :=
          (isCompact_closedBall x₀ rad).measure_lt_top
        have : IsFiniteMeasure (volume.restrict (closedBall x₀ rad)) :=
          ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hfin⟩
        exact Integrable.of_bound
          (measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
            (hv'_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x])
      have hi_d2 : IntegrableOn (fun x ↦ |u' t x - v' t x|) (closedBall x₀ (rad + η)) volume := by
        have hfin : (volume : Measure (SpaceND d)) (closedBall x₀ (rad + η)) < ⊤ :=
          (isCompact_closedBall x₀ (rad + η)).measure_lt_top
        have : IsFiniteMeasure (volume.restrict (closedBall x₀ (rad + η))) :=
          ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hfin⟩
        exact Integrable.of_bound
          (measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
            (hv'_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (u' t x) (v' t x), hu'_bd t x, hv'_bd t x])
      constructor
      · dsimp only [G', Fcb]
        calc ∫ x in closedBall x₀ rad, |u' t x - v' t x|
            = ∫ x in closedBall x₀ rad, |u' t x - v' t x| * coneCutoffND x₀ R L b η t x :=
              setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ by
                rw [mem_closedBall, dist_eq_norm] at hx
                rw [coneCutoffND_eq_one_inside ht.2 hx, mul_one]
          _ ≤ ∫ x in closedBall (0 : SpaceND d) ψ.R,
                |u' t x - v' t x| * coneCutoffND x₀ R L b η t x :=
              setIntegral_mono_set hi_cb
                (Eventually.of_forall fun x ↦
                  mul_nonneg (abs_nonneg _) (coneCutoffND_nonneg hη _ _ _ _ _ _))
                hcb1.eventuallyLE
      · dsimp only [G', Fcb]
        have hF_le : ∫ x in closedBall (0 : SpaceND d) ψ.R,
              |u' t x - v' t x| * coneCutoffND x₀ R L b η t x ≤
            ∫ x in closedBall x₀ (rad + η), |u' t x - v' t x| := by
          have heq : ∫ x in closedBall (0 : SpaceND d) ψ.R,
                |u' t x - v' t x| * coneCutoffND x₀ R L b η t x =
              ∫ x in closedBall x₀ (rad + η),
                |u' t x - v' t x| * coneCutoffND x₀ R L b η t x := by
            have hdiff := setIntegral_sdiff measurableSet_closedBall hi_cb hcb2
            have hz : ∫ x in (closedBall (0 : SpaceND d) ψ.R \ closedBall x₀ (rad + η)),
                |u' t x - v' t x| * coneCutoffND x₀ R L b η t x = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
              have hnot := hx.2
              rw [mem_closedBall, dist_eq_norm] at hnot
              rw [coneCutoffND_eq_zero_outside hη ht.2 (not_le.mp hnot).le, mul_zero]
            linarith
          rw [heq]
          exact integral_mono (hi_cb.mono_set hcb2) hi_d2 fun x ↦ by
            nlinarith [abs_nonneg (u' t x - v' t x), coneCutoffND_le_one hη x₀ R L b t x]
        have hsub_rad : closedBall x₀ rad ⊆ closedBall x₀ (rad + η) :=
          closedBall_subset_closedBall (by linarith)
        have hdiff_eq : ∫ x in closedBall x₀ (rad + η), |u' t x - v' t x| =
            (∫ x in closedBall x₀ rad, |u' t x - v' t x|) +
            ∫ x in (closedBall x₀ (rad + η) \ closedBall x₀ rad), |u' t x - v' t x| := by
          have := setIntegral_sdiff measurableSet_closedBall hi_d2 hsub_rad
          linarith
        have hshell : ∫ x in (closedBall x₀ (rad + η) \ closedBall x₀ rad), |u' t x - v' t x| ≤
            Cs * η := by
          have hvol_diff : (volume (closedBall x₀ (rad + η) \ closedBall x₀ rad)).toReal ≤
              (d : ℝ) * (W + 1) ^ d * (volume (closedBall (0 : SpaceND d) 1)).toReal * η := by
            rw [measure_sdiff hsub_rad measurableSet_closedBall.nullMeasurableSet
              (isCompact_closedBall x₀ rad).measure_lt_top.ne,
              Measure.addHaar_closedBall volume x₀ (by linarith : 0 ≤ rad + η),
              Measure.addHaar_closedBall volume x₀ hrad_nn,
              show Module.finrank ℝ (SpaceND d) = d by simp [SpaceND],
              ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
              ← ENNReal.ofReal_sub _ (pow_nonneg hrad_nn d),
              ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_pow_left₀ hrad_nn (by linarith) d))]
            have hvb : (volume (ball (0 : SpaceND d) 1)).toReal ≤
                (volume (closedBall (0 : SpaceND d) 1)).toReal :=
              ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
                (measure_mono ball_subset_closedBall)
            have hpow := pow_add_sub_pow_le d hrad_nn hrad_W hη.le hη1
            calc ((rad + η) ^ d - rad ^ d) * (volume (ball (0 : SpaceND d) 1)).toReal
                ≤ ((d : ℝ) * (W + 1) ^ d * η) * (volume (ball (0 : SpaceND d) 1)).toReal :=
                  mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
              _ ≤ ((d : ℝ) * (W + 1) ^ d * η) *
                    (volume (closedBall (0 : SpaceND d) 1)).toReal :=
                  mul_le_mul_of_nonneg_left hvb (by positivity)
              _ = (d : ℝ) * (W + 1) ^ d * (volume (closedBall (0 : SpaceND d) 1)).toReal * η :=
                  by ring
          have h1 : IntegrableOn (fun _ : SpaceND d ↦ 2 * M)
              (closedBall x₀ (rad + η) \ closedBall x₀ rad) volume :=
            integrableOn_const ((measure_mono sdiff_subset).trans_lt
              (isCompact_closedBall x₀ (rad + η)).measure_lt_top).ne
          calc ∫ x in (closedBall x₀ (rad + η) \ closedBall x₀ rad), |u' t x - v' t x|
              ≤ ∫ _x in (closedBall x₀ (rad + η) \ closedBall x₀ rad), (2 * M) :=
                integral_mono (hi_d2.mono_set sdiff_subset) h1 fun x ↦
                  (abs_sub _ _).trans (by linarith [hu'_bd t x, hv'_bd t x])
            _ = 2 * M * (volume (closedBall x₀ (rad + η) \ closedBall x₀ rad)).toReal := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
            _ ≤ Cs * η := by dsimp [Cs]; nlinarith
        linarith
    have hwt_eq : EqOn (fun s ↦ -smoothRampDeriv η s)
        (fun s ↦ 6 * s * (η - s) / η ^ 3) (uIcc 0 η) := by
      intro s hs; rw [uIcc_of_le hη.le] at hs; unfold smoothRampDeriv
      by_cases h0 : s = 0
      · subst h0; simp
      · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
        by_cases h1 : s = η
        · subst h1; simp [not_le.mpr hη]
        · simp only [not_le.mpr hp, not_le.mpr (lt_of_le_of_ne hs.2 h1), ↓reduceIte]; ring
    have hwt_cont : ContinuousOn (fun s ↦ -smoothRampDeriv η s) (Icc 0 η) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3).continuousOn).congr
        fun s hs ↦ hwt_eq (by rw [uIcc_of_le hη.le]; exact hs)
    have hG_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G (a + s) + Cs * η))
        volume 0 η := by
      have hmaps : Set.MapsTo (fun s : ℝ ↦ a + s) (Icc 0 η) (Icc a b) := fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2, hsep, hη]⟩
      have hcont : ContinuousOn (fun s : ℝ ↦ G (a + s)) (Icc 0 η) :=
        hG_cont.comp (continuous_const.add continuous_id).continuousOn hmaps
      exact (hwt_cont.mul (hcont.add continuousOn_const)).intervalIntegrable_of_Icc hη.le
    have hG_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G (b - η + s))
        volume 0 η := by
      have hmaps : Set.MapsTo (fun s : ℝ ↦ b - η + s) (Icc 0 η) (Icc a b) := fun s hs ↦
        ⟨by linarith [hs.1, hsep, hη], by linarith [hs.2]⟩
      have hcont : ContinuousOn (fun s : ℝ ↦ G (b - η + s)) (Icc 0 η) :=
        hG_cont.comp (continuous_const.add continuous_id).continuousOn hmaps
      exact (hwt_cont.mul hcont).intervalIntegrable_of_Icc hη.le
    have hF_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * Fcb (a + s)) volume 0 η := by
      have h' := (hint_t_α a (a + η)).comp_add_left a
      rw [show a - a = 0 by ring, show a + η - a = η by ring] at h'
      refine h'.congr fun s hs ↦ ?_
      rw [uIoc_of_le hη.le] at hs; dsimp [α']
      rw [ite_eq_left ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel_left]
    have hF_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * Fcb (b - η + s))
        volume 0 η := by
      have h' := ((hint_t_α (b - η) b).comp_add_left (b - η)).neg
      rw [show b - η - (b - η) = 0 by ring, show b - (b - η) = η by ring] at h'
      refine h'.congr fun s hs ↦ ?_
      rw [uIoc_of_le hη.le] at hs; dsimp [α']
      rw [ite_eq_right (fun hm ↦ by linarith [hm.2, hs.1]),
        ite_eq_left ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel_left]; ring
    have hae_s0 : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 η)), G' (a + s) = G (a + s) := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) a
      have hinc : Ioc a (a + η) ⊆ Ioc 0 T :=
        Ioc_subset_Ioc ha.le (by linarith [hsep, hb, hη])
      have hsub : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc a (a + η))), G' t = G t :=
        ae_mono (Measure.restrict_mono hinc le_rfl) hG_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hsub ⊢
      filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with s hs hsm
      exact hs ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
    have hae_s1 : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 η)), G' (b - η + s) = G (b - η + s) := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) (b - η)
      have hinc : Ioc (b - η) b ⊆ Ioc 0 T :=
        Ioc_subset_Ioc (by linarith [hsep, ha, hη]) hb.le
      have hsub : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (b - η) b)), G' t = G t :=
        ae_mono (Measure.restrict_mono hinc le_rfl) hG_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hsub ⊢
      filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with s hs hsm
      exact hs ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
    have hG'_eq0 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G' (a + s) + Cs * η) =
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (a + s) + Cs * η) := by
      rw [intervalIntegral.integral_of_le hη.le, intervalIntegral.integral_of_le hη.le]
      exact integral_congr_ae (by filter_upwards [hae_s0] with s hs; rw [hs])
    have hG'_eq1 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G' (b - η + s) =
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (b - η + s) := by
      rw [intervalIntegral.integral_of_le hη.le, intervalIntegral.integral_of_le hη.le]
      exact integral_congr_ae (by filter_upwards [hae_s1] with s hs; rw [hs])
    have hG'_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G' (a + s) + Cs * η))
        volume 0 η := hG_i0.congr_ae (by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          rw [ae_restrict_iff' measurableSet_Ioc] at hae_s0
          filter_upwards [hae_s0] with s hs hsm
          rw [uIoc_of_le hη.le] at hsm; rw [hs hsm])
    have hG'_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G' (b - η + s))
        volume 0 η := hG_i1.congr_ae (by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          rw [ae_restrict_iff' measurableSet_Ioc] at hae_s1
          filter_upwards [hae_s1] with s hs hsm
          rw [uIoc_of_le hη.le] at hsm; rw [hs hsm])
    have hlo_cmp : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G' (b - η + s) ≤
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * Fcb (b - η + s) :=
      intervalIntegral.integral_mono_on hη.le hG'_i1 hF_i1 fun s hs ↦
        mul_le_mul_of_nonneg_left
          (hball_bounds (b - η + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
          (neg_nonneg.mpr (smoothRampDeriv_nonpos hη s))
    have hhi_cmp : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * Fcb (a + s) ≤
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G' (a + s) + Cs * η) :=
      intervalIntegral.integral_mono_on hη.le hF_i0 hG'_i0 fun s hs ↦
        mul_le_mul_of_nonneg_left (hball_bounds (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
          (neg_nonneg.mpr (smoothRampDeriv_nonpos hη s))
    linarith
  have hcontr : G b ≤ G a := by
    by_contra hgt; push Not at hgt
    set ε := (G b - G a) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ₀, hδ₀, hbd₀⟩ := Metric.continuousWithinAt_iff.mp (hG_cont a ⟨le_rfl, hab.le⟩) ε hε
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousWithinAt_iff.mp (hG_cont b ⟨hab.le, le_rfl⟩) ε hε
    set δC := ε / (Cs + 1)
    have hδC : 0 < δC := by positivity
    obtain ⟨η, hη_ineq, hηp, hηlt⟩ :=
      (hflux_ineq.and (Ioo_mem_nhdsGT (lt_min (lt_min (lt_min hδ₀ hδ₁) hδC)
        (by linarith : 0 < (b - a) / 2)))).exists
    have hηδ₀ : η < δ₀ :=
      lt_of_lt_of_le hηlt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hηδ₁ : η < δ₁ :=
      lt_of_lt_of_le hηlt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hηC : Cs * η ≤ ε := by
      have h1 : η < ε / (Cs + 1) := lt_of_lt_of_le hηlt ((min_le_left _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ Cs + 1)
      have h3 : (Cs + 1) * (ε / (Cs + 1)) = ε := by field_simp [(by positivity : Cs + 1 ≠ 0)]
      nlinarith
    have hηba : η < (b - a) / 2 := lt_of_lt_of_le hηlt (min_le_right _ _)
    have hwt_eq : EqOn (fun s ↦ -smoothRampDeriv η s)
        (fun s ↦ 6 * s * (η - s) / η ^ 3) (uIcc 0 η) := by
      intro s hs; rw [uIcc_of_le hηp.le] at hs; unfold smoothRampDeriv
      by_cases h0 : s = 0
      · subst h0; simp
      · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
        by_cases h1 : s = η
        · subst h1; simp [not_le.mpr hηp]
        · simp only [not_le.mpr hp, not_le.mpr (lt_of_le_of_ne hs.2 h1), ↓reduceIte]; ring
    have hwt_cont : ContinuousOn (fun s ↦ -smoothRampDeriv η s) (Icc 0 η) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3).continuousOn).congr
        fun s hs ↦ hwt_eq (by rw [uIcc_of_le hηp.le]; exact hs)
    have hwt_int : IntervalIntegrable (fun s ↦ -smoothRampDeriv η s) volume 0 η :=
      hwt_cont.intervalIntegrable_of_Icc hηp.le
    have hG_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G (a + s) + Cs * η))
        volume 0 η :=
      (hwt_cont.mul ((hG_cont.comp (by fun_prop : Continuous fun s ↦ a + s).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hηba]⟩).add continuousOn_const)
      ).intervalIntegrable_of_Icc hηp.le
    have hG_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G (b - η + s))
        volume 0 η :=
      (hwt_cont.mul (hG_cont.comp (by fun_prop : Continuous fun s ↦ b - η + s).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1, hηba], by linarith [hs.2]⟩)).intervalIntegrable_of_Icc hηp.le
    have hlo : G b - ε ≤ ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (b - η + s) := by
      have hc : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G b - ε) = G b - ε := by
        rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hηp.le (hwt_int.mul_const _) hG_i1 fun s hs ↦ ?_
      have hd : |b - η + s - b| < δ₁ := by
        rw [show b - η + s - b = -(η - s) by ring, abs_neg, abs_of_nonneg (by linarith [hs.2])]
        linarith [hs.1, hηδ₁]
      have := hbd₁ (x := b - η + s) ⟨by linarith [hs.1, hηba], by linarith [hs.2]⟩
        (by simpa [Real.dist_eq] using hd)
      rw [Real.dist_eq, abs_lt] at this
      exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s))
    have hhi : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (a + s) + Cs * η) ≤ G a + 2 * ε := by
      have hc : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G a + 2 * ε) = G a + 2 * ε := by
        rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hηp.le hG_i0 (hwt_int.mul_const _) fun s hs ↦ ?_
      have hd : |a + s - a| < δ₀ := by
        rw [show a + s - a = s by ring, abs_of_nonneg hs.1]; linarith [hs.2, hηδ₀]
      have := hbd₀ (x := a + s) ⟨by linarith [hs.1], by linarith [hs.2, hηba]⟩
        (by simpa [Real.dist_eq] using hd)
      rw [Real.dist_eq, abs_lt] at this
      exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s))
    dsimp [ε] at hlo hhi; linarith
  simpa [G] using hcontr

/-- **Kružkov (1970) Theorem 1 — Full `d`-Dimensional Local `L¹` Cone Contraction & Uniqueness**
([kruzkov1970]):
for every dimension `d : ℕ`, every `L`-Lipschitz flux `f : ℝ → EuclideanSpace ℝ (Fin d)`,
every pair of Kružkov entropy solutions `u, v ∈ L^∞((0, T) × ℝ^d) ∩ C([0, T]; L¹_loc(ℝ^d))`,
every center `x₀ ∈ ℝ^d`, every radius `R > 0`, and all `0 ≤ t₀ ≤ t₁ ≤ T`:
1. `∫_{B̄(x₀, R)} |u(t₁, x) - v(t₁, x)| dx ≤ ∫_{B̄(x₀, R + L(t₁ - t₀))} |u(t₀, x) - v(t₀, x)| dx`.
2. If `u(t₀) =ᵐ v(t₀)` on `B̄(x₀, R + L(t₁ - t₀))`, then `u(t₁) =ᵐ v(t₁)` on `B̄(x₀, R)`. -/
@[main_result, cite kruzkov1970 "Theorem 1 (autonomous flux)" (relation := specializes)]
theorem kruzkov_l1_contraction_nd {d : ℕ} {f : ℝ → SpaceND d} {T M L R t₀ t₁ : ℝ}
    {x₀ : SpaceND d} {u v : ℝ → SpaceND d → ℝ}
    (hu : IsKruzkovEntropySolutionND f T u)
    (hv : IsKruzkovEntropySolutionND f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : SpaceND d ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : SpaceND d ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|)
        (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|)
        (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (hR : 0 < R) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ r s : ℝ, ‖f r - f s‖ ≤ L * |r - s|) :
    (∫ x in closedBall x₀ R, |u t₁ x - v t₁ x| ≤
      ∫ x in closedBall x₀ (R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (u t₀ =ᵐ[volume.restrict (closedBall x₀ (R + L * (t₁ - t₀)))] v t₀ →
      u t₁ =ᵐ[volume.restrict (closedBall x₀ R)] v t₁) := by
  let G : ℝ → ℝ := fun t ↦ ∫ x in closedBall x₀ (R + L * (t₁ - t)), |u t x - v t x|
  have hG_cont := continuousOn_ball_l1_of_l1loc (x₀ := x₀) hM hL hR.le ht1
    hu_slice hv_slice hu_bd hv_bd hu_cont hv_cont
  have hu_bd_prod := ae_prod_abs_le_of_slice_nd hu_meas hu_bd
  have hv_bd_prod := ae_prod_abs_le_of_slice_nd hv_meas hv_bd
  have hcontr : G t₁ ≤ G t₀ := by
    by_cases heq : t₀ = t₁
    · subst heq; exact le_rfl
    · have ht01_lt : t₀ < t₁ := lt_of_le_of_ne ht01 heq
      let aseq : ℕ → ℝ := fun n ↦ t₀ + (t₁ - t₀) / ((n : ℝ) + 4)
      let bseq : ℕ → ℝ := fun n ↦ t₁ - (t₁ - t₀) / ((n : ℝ) + 4)
      have hstep : ∀ n : ℕ, G (bseq n) ≤ G (aseq n) := fun n ↦ by
        have hd_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 4) := by positivity
        have hd_lt : (t₁ - t₀) / ((n : ℝ) + 4) < (t₁ - t₀) / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith
        have ha_pos : 0 < aseq n := by dsimp [aseq]; linarith
        have hab_lt : aseq n < bseq n := by dsimp [aseq, bseq]; linarith
        have hb_lt : bseq n < t₁ := by dsimp [bseq]; linarith
        have hb_T : bseq n < T := lt_of_lt_of_le hb_lt ht1
        have hR'_pos : 0 < R + L * (t₁ - bseq n) :=
          add_pos_of_pos_of_nonneg hR (mul_nonneg hL (by linarith))
        have hG'_cont : ContinuousOn (fun t ↦
            ∫ x in closedBall x₀ ((R + L * (t₁ - bseq n)) + L * (bseq n - t)),
              |u t x - v t x|) (Icc (aseq n) (bseq n)) :=
          (continuousOn_ball_l1_of_l1loc (x₀ := x₀) (R := R + L * (t₁ - bseq n)) (t₁ := bseq n)
            hM hL hR'_pos.le hb_T.le hu_slice hv_slice hu_bd hv_bd hu_cont hv_cont).mono
            fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
        have hres := kruzkov_l1_contraction_nd_interior (x₀ := x₀) (R := R + L * (t₁ - bseq n))
          hu hv hu_meas hv_meas hM hu_bd_prod hv_bd_prod hG'_cont hL hR'_pos ha_pos hab_lt hb_T hf
        have hR_eq : (R + L * (t₁ - bseq n)) + L * (bseq n - aseq n) =
            R + L * (t₁ - aseq n) := by ring
        rw [hR_eq] at hres
        exact hres
      have hdiv0 : Tendsto (fun n : ℕ ↦ (t₁ - t₀) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using hinv.const_mul (t₁ - t₀)
      have ha_t : Tendsto aseq atTop (𝓝[Icc 0 t₁] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [aseq] using hdiv0.const_add t₀)
          (Eventually.of_forall fun n ↦ by
            have hd_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 4) := by positivity
            have hd_le : (t₁ - t₀) / ((n : ℝ) + 4) ≤ t₁ - t₀ :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by dsimp [aseq]; linarith, by dsimp [aseq]; linarith⟩)
      have hb_t : Tendsto bseq atTop (𝓝[Icc 0 t₁] t₁) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [bseq] using hdiv0.const_sub t₁)
          (Eventually.of_forall fun n ↦ by
            have hd_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 4) := by positivity
            have hd_le : (t₁ - t₀) / ((n : ℝ) + 4) ≤ t₁ - t₀ :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by dsimp [bseq]; linarith, by dsimp [bseq]; linarith⟩)
      exact le_of_tendsto_of_tendsto
        ((hG_cont t₁ ⟨by linarith, le_rfl⟩).tendsto.comp hb_t)
        ((hG_cont t₀ ⟨ht0, ht01⟩).tendsto.comp ha_t)
        (Eventually.of_forall hstep)
  have hcontr' : ∫ x in closedBall x₀ R, |u t₁ x - v t₁ x| ≤
      ∫ x in closedBall x₀ (R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| := by
    simpa [G] using hcontr
  refine ⟨hcontr', fun hinit ↦ ?_⟩
  have hz0 : ∫ x in closedBall x₀ (R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hinit] with x hx; simp [hx])
  have hz1 : ∫ x in closedBall x₀ R, |u t₁ x - v t₁ x| = 0 :=
    le_antisymm (hcontr'.trans_eq hz0) (integral_nonneg fun _ ↦ abs_nonneg _)
  have ht1T : t₁ ∈ Icc (0 : ℝ) T := ⟨by linarith, ht1⟩
  have hi1 : IntegrableOn (fun x ↦ |u t₁ x - v t₁ x|) (closedBall x₀ R) volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall x₀ R)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact (isCompact_closedBall x₀ R).measure_lt_top⟩
    refine Integrable.of_bound (((hu_slice t₁ ht1T).sub (hv_slice t₁ ht1T)).norm.restrict)
      (2 * M) ?_
    filter_upwards [ae_restrict_of_ae (hu_bd t₁ ht1T), ae_restrict_of_ae (hv_bd t₁ ht1T)]
      with x h1 h2
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hi1).mp hz1
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- **Kružkov (1970) Theorem 1 — Global `d`-Dimensional `L¹(ℝ^d)` Contraction & Uniqueness**
([kruzkov1970]). -/
@[main_result, cite kruzkov1970 "Theorem 1 (global L1)" (relation := specializes)]
theorem kruzkov_global_l1_contraction_nd {d : ℕ} {f : ℝ → SpaceND d} {T M L t₀ t₁ : ℝ}
    {u v : ℝ → SpaceND d → ℝ}
    (hu : IsKruzkovEntropySolutionND f T u)
    (hv : IsKruzkovEntropySolutionND f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × SpaceND d ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : SpaceND d ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : SpaceND d ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND d) K, |u t x - u s x|)
        (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND d) K, |v t x - v s x|)
        (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ r s : ℝ, ‖f r - f s‖ ≤ L * |r - s|)
    (hinit_int : Integrable (fun x : SpaceND d ↦ |u t₀ x - v t₀ x|) volume) :
    (Integrable (fun x : SpaceND d ↦ |u t₁ x - v t₁ x|) volume ∧
      ∫ x : SpaceND d, |u t₁ x - v t₁ x| ≤ ∫ x : SpaceND d, |u t₀ x - v t₀ x|) ∧
    (u t₀ =ᵐ[volume] v t₀ → u t₁ =ᵐ[volume] v t₁) := by
  have ht1T : t₁ ∈ Icc (0 : ℝ) T := ⟨by linarith, ht1⟩
  have hloc : ∀ n : ℕ,
      ∫ x in closedBall (0 : SpaceND d) ((n : ℝ) + 1), |u t₁ x - v t₁ x| ≤
        ∫ x : SpaceND d, |u t₀ x - v t₀ x| := fun n ↦ by
    have h1 := (kruzkov_l1_contraction_nd (x₀ := 0) (R := (n : ℝ) + 1)
      hu hv hu_meas hv_meas hu_slice hv_slice hM hu_bd hv_bd hu_cont hv_cont
      hL (by positivity) ht0 ht01 ht1 hf).1
    have h2 : ∫ x in closedBall (0 : SpaceND d) (((n : ℝ) + 1) + L * (t₁ - t₀)),
        |u t₀ x - v t₀ x| ≤ ∫ x : SpaceND d, |u t₀ x - v t₀ x| :=
      setIntegral_le_integral hinit_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact h1.trans h2
  have hlint : ∫⁻ x : SpaceND d, ‖u t₁ x - v t₁ x‖ₑ ≤
      ENNReal.ofReal (∫ x : SpaceND d, |u t₀ x - v t₀ x|) := by
    have hmono : ∀ n : ℕ,
        ∫⁻ x in closedBall (0 : SpaceND d) ((n : ℝ) + 1), ‖u t₁ x - v t₁ x‖ₑ ≤
          ENNReal.ofReal (∫ x : SpaceND d, |u t₀ x - v t₀ x|) := fun n ↦ by
      have hi : IntegrableOn (fun x ↦ |u t₁ x - v t₁ x|)
          (closedBall (0 : SpaceND d) ((n : ℝ) + 1)) volume := by
        have : IsFiniteMeasure (volume.restrict (closedBall (0 : SpaceND d) ((n : ℝ) + 1))) :=
          ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
              exact (isCompact_closedBall _ _).measure_lt_top⟩
        refine Integrable.of_bound
          (((hu_slice t₁ ht1T).sub (hv_slice t₁ ht1T)).norm.restrict) (2 * M) ?_
        filter_upwards [ae_restrict_of_ae (hu_bd t₁ ht1T), ae_restrict_of_ae (hv_bd t₁ ht1T)]
          with x h1 h2
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
      have heq : ∫⁻ x in closedBall (0 : SpaceND d) ((n : ℝ) + 1), ‖u t₁ x - v t₁ x‖ₑ =
          ENNReal.ofReal (∫ x in closedBall (0 : SpaceND d) ((n : ℝ) + 1), |u t₁ x - v t₁ x|) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun x ↦ by simp [Real.enorm_eq_ofReal_abs]
      rw [heq]; exact ENNReal.ofReal_le_ofReal (hloc n)
    have hsup : ⋃ n : ℕ, closedBall (0 : SpaceND d) ((n : ℝ) + 1) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, by linarith⟩
    have hdir : Monotone (fun n : ℕ ↦ closedBall (0 : SpaceND d) ((n : ℝ) + 1)) :=
      fun m n hmn ↦ closedBall_subset_closedBall (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure (SpaceND d))), ← hsup,
        setLIntegral_iUnion_of_directed _ hdir.directed_le]
    exact iSup_le hmono
  have hint_t1 : Integrable (fun x : SpaceND d ↦ |u t₁ x - v t₁ x|) volume := by
    refine ⟨((hu_slice t₁ ht1T).sub (hv_slice t₁ ht1T)).norm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    have heq : ∫⁻ x : SpaceND d, ENNReal.ofReal |u t₁ x - v t₁ x| =
        ∫⁻ x : SpaceND d, ‖u t₁ x - v t₁ x‖ₑ :=
      lintegral_congr fun x ↦ by simp [Real.enorm_eq_ofReal_abs]
    rw [heq]; exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hglobal : ∫ x : SpaceND d, |u t₁ x - v t₁ x| ≤ ∫ x : SpaceND d, |u t₀ x - v t₀ x| := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_t1
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have h2 : ∫⁻ x : SpaceND d, ENNReal.ofReal |u t₁ x - v t₁ x| =
        ∫⁻ x : SpaceND d, ‖u t₁ x - v t₁ x‖ₑ :=
      lintegral_congr fun x ↦ by simp [Real.enorm_eq_ofReal_abs]
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp
      (h1.trans_le hlint)
  refine ⟨⟨hint_t1, hglobal⟩, fun hinit_ae ↦ ?_⟩
  have hz : ∫ x : SpaceND d, |u t₀ x - v t₀ x| = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hinit_ae] with x hx; simp [hx])
  have hz1 : ∫ x : SpaceND d, |u t₁ x - v t₁ x| = 0 :=
    le_antisymm (hglobal.trans_eq hz) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_t1).mp hz1
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Exact `d`-D Kružkov entropy flux identity for linear advection `f(u) = u • c`. -/
lemma kruzkovEntropyFluxND_linear {d : ℕ} (c : SpaceND d) (k u : ℝ) :
    kruzkovEntropyFluxND (fun z ↦ z • c) k u = kruzkovEntropy k u • c := by
  unfold kruzkovEntropyFluxND kruzkovEntropy kruzkovSign
  by_cases h : k ≤ u
  · rw [ite_eq_left (by linarith), abs_of_nonneg (by linarith)]; module
  · push Not at h
    rw [ite_eq_right (by linarith), abs_of_neg (by linarith)]; module

/-- Genuine non-constant `d`-dimensional `IsKruzkovEntropySolutionND` for linear advection
`∂_t u + c · ∇u = 0`: for any velocity `c ∈ ℝ^d`, any `T ≥ 0`, and any continuous profile
`g : ℝ^d → ℝ`, `u(t, x) = g(x - t • c)` satisfies `IsKruzkovEntropySolutionND (· • c) T u`. -/
@[main_result, folklore]
theorem kruzkov_nd_linear_advection_isEntropySolution {d : ℕ} (c : SpaceND d) {T : ℝ}
    (hT : 0 ≤ T) {g : SpaceND d → ℝ} (hg : Continuous g) :
    IsKruzkovEntropySolutionND (fun z ↦ z • c) T (fun t x ↦ g (x - t • c)) := by
  intro k φ _hφ_nn
  set B : ℝ := φ.R + ‖c‖ * T + 1
  have hB_nn : 0 ≤ B := by dsimp [B]; linarith [φ.hR_pos, mul_nonneg (norm_nonneg c) hT]
  have hrew : ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        (kruzkovEntropy k (g (x - t • c)) * φ.dt t x +
          φ.dx t x (kruzkovEntropyFluxND (fun z ↦ z • c) k (g (x - t • c)))) =
      ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        |g (x - t • c) - k| * (φ.dt t x + φ.dx t x c) := by
    refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae <|
      Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [kruzkovEntropyFluxND_linear, map_smul, smul_eq_mul]; unfold kruzkovEntropy; ring
  rw [hrew]
  have hshift : ∫ t in (0 : ℝ)..T, ∫ x : SpaceND d,
        |g (x - t • c) - k| * (φ.dt t x + φ.dx t x c) =
      ∫ t in (0 : ℝ)..T, ∫ z in closedBall (0 : SpaceND d) B,
        |g z - k| * (φ.dt t (z + t • c) + φ.dx t (z + t • c) c) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure (SpaceND d)) (t • c)
    have h1 := hmp.integral_comp (MeasurableEquiv.addRight (t • c)).measurableEmbedding
      (fun x : SpaceND d ↦ |g (x - t • c) - k| * (φ.dt t x + φ.dx t x c))
    rw [← h1]
    simp only [add_sub_cancel_right]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    rw [mem_closedBall, dist_zero_right] at hz
    have hnorm_x : φ.R < ‖z + t • c‖ := by
      have htri : ‖z‖ - ‖t • c‖ ≤ ‖z + t • c‖ := by
        simpa [sub_neg_eq_add] using norm_sub_norm_le z (-(t • c))
      have htc : ‖t • c‖ ≤ ‖c‖ * T := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [norm_nonneg c, ht.2]
      dsimp [B] at hz; linarith [not_le.mp hz]
    have ⟨hdt0, hdx0⟩ := φ.derivs_zero_of_outside t (z + t • c) hnorm_x
    simp [hdt0, hdx0]
  rw [hshift]
  have hcont_char : Continuous (fun p : ℝ × SpaceND d ↦
      |g p.2 - k| * (φ.dt p.1 (p.2 + p.1 • c) + φ.dx p.1 (p.2 + p.1 • c) c)) :=
    ((hg.comp continuous_snd).sub continuous_const).abs.mul
      ((φ.continuous_dt.comp (continuous_fst.prodMk
          (continuous_snd.add (continuous_fst.smul continuous_const)))).add
        ((φ.continuous_dx.comp (continuous_fst.prodMk
          (continuous_snd.add (continuous_fst.smul continuous_const)))).clm_apply continuous_const))
  have hint_prod : Integrable (fun p : ℝ × SpaceND d ↦
      |g p.2 - k| * (φ.dt p.1 (p.2 + p.1 • c) + φ.dx p.1 (p.2 + p.1 • c) c))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (closedBall (0 : SpaceND d) B))) := by
    have hi := hcont_char.continuousOn.integrableOn_compact
      (μ := (volume : Measure (ℝ × SpaceND d)))
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_closedBall (0 : SpaceND d) B))
    rw [Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_integral_swap hint_prod]
  have hzero : ∀ z : SpaceND d,
      ∫ t in Ioc (0 : ℝ) T, |g z - k| * (φ.dt t (z + t • c) + φ.dx t (z + t • c) c) = 0 := by
    intro z
    rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun s ↦ φ.toFun s (z + s • c))
          (φ.dt t (z + t • c) + φ.dx t (z + t • c) c) t := fun t _ ↦ by
      have hfd := (φ.contDiff.differentiable (by decide) (t, z + t • c)).hasFDerivAt
      have hpath : HasDerivAt (fun s : ℝ ↦ (s, z + s • c)) ((1 : ℝ), c) t :=
        (hasDerivAt_id t).prodMk
          (((hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const c)).congr_deriv (by simp))
      have hcomp := hfd.comp_hasDerivAt t hpath
      have hlin : fderiv ℝ (fun q : ℝ × SpaceND d ↦ φ.toFun q.1 q.2) (t, z + t • c) (1, c) =
          φ.dt t (z + t • c) + φ.dx t (z + t • c) c := by
        have : ((1 : ℝ), c) = ((1 : ℝ), (0 : SpaceND d)) + ((0 : ℝ), c) := by ext <;> simp
        rw [this, map_add, ← φ.dt_eq_fderiv, ← φ.dx_eq_fderiv]
      exact hcomp.congr_deriv hlin
    have hi : IntervalIntegrable (fun t ↦ φ.dt t (z + t • c) + φ.dx t (z + t • c) c) volume 0 T :=
      ((φ.continuous_dt.comp (continuous_id.prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))).add
        ((φ.continuous_dx.comp (continuous_id.prodMk
          (continuous_const.add (continuous_id.smul continuous_const)))).clm_apply
            continuous_const)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
      φ.supp_time T _ (Or.inr le_rfl), φ.supp_time 0 _ (Or.inl le_rfl), sub_self, mul_zero]
  simp [hzero]

end KruzkovND

end OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic
