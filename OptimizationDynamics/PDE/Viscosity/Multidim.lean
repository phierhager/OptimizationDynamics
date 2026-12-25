/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multidimensional first-order viscosity solutions

This module extends the one-dimensional definitions in
`OptimizationDynamics.PDE.Viscosity.Basic` to an arbitrary real inner-product space `H`.
The forward initial-value equation is `∂ₜu + F(x, u, Du) = 0`, where `Q ⊆ ℝ × H` is the
contact domain and `J ×ˢ X` is the region on which the PDE inequality is imposed.

Test functions are specified by their continuous time derivative `φt : ℝ → H → ℝ` and
spatial Riesz gradient `φx : ℝ → H → H`.

## Main results

* `testFun_hasStrictFDerivAt` and `testFun_continuous`: `C¹` regularity and continuity of
  test functions from continuous partial derivatives.
* `classical_isLocalSolutionOn`: a classical solution is a local viscosity solution.
* `isLocalSolutionOn_imp_classical`: a local viscosity solution that is `C¹` satisfies the
  equation classically at every interior point of `J ×ˢ X`.
* `hasDerivAt_backward_ray`: directional derivative along `(t - h, x - h • q)` at `h = 0`.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity.Multidim

open Set Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A viscosity subsolution of `∂ₜu + F(x, u, Du) = 0` tested at global maxima of `u - φ`
on `Q`. -/
def IsSubsolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (u : ℝ → H → ℝ) : Prop :=
  ∀ (φ φt : ℝ → H → ℝ) (φx : ℝ → H → H) (t : ℝ) (x : H), t ∈ J → x ∈ X →
    (∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s) →
    (∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    IsMaxOn (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2) Q (t, x) →
    φt t x + F x (u t x) (φx t x) ≤ 0

/-- A viscosity supersolution of `∂ₜv + F(x, v, Dv) = 0` tested at global minima of `v - φ`
on `Q`. -/
def IsSupersolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (v : ℝ → H → ℝ) : Prop :=
  ∀ (φ φt : ℝ → H → ℝ) (φx : ℝ → H → H) (t : ℝ) (x : H), t ∈ J → x ∈ X →
    (∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s) →
    (∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    IsMinOn (fun q : ℝ × H ↦ v q.1 q.2 - φ q.1 q.2) Q (t, x) →
    0 ≤ φt t x + F x (v t x) (φx t x)

/-- A viscosity subsolution of `∂ₜu + F(x, u, Du) = 0` tested at relative local maxima of
`u - φ` on `Q`. -/
def IsLocalSubsolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (u : ℝ → H → ℝ) : Prop :=
  ∀ (φ φt : ℝ → H → ℝ) (φx : ℝ → H → H) (t : ℝ) (x : H), t ∈ J → x ∈ X →
    (∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s) →
    (∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    (∃ r > 0, IsMaxOn (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2)
      (Q ∩ Metric.ball (t, x) r) (t, x)) →
    φt t x + F x (u t x) (φx t x) ≤ 0

/-- A viscosity supersolution of `∂ₜv + F(x, v, Dv) = 0` tested at relative local minima of
`v - φ` on `Q`. -/
def IsLocalSupersolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (v : ℝ → H → ℝ) : Prop :=
  ∀ (φ φt : ℝ → H → ℝ) (φx : ℝ → H → H) (t : ℝ) (x : H), t ∈ J → x ∈ X →
    (∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s) →
    (∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    (∃ r > 0, IsMinOn (fun q : ℝ × H ↦ v q.1 q.2 - φ q.1 q.2)
      (Q ∩ Metric.ball (t, x) r) (t, x)) →
    0 ≤ φt t x + F x (v t x) (φx t x)

/-- A viscosity solution tested using global contact on `Q`. -/
def IsSolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (u : ℝ → H → ℝ) : Prop :=
  IsSubsolutionOn F Q J X u ∧ IsSupersolutionOn F Q J X u

/-- A viscosity solution tested using relative local contact on `Q`. -/
def IsLocalSolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (u : ℝ → H → ℝ) : Prop :=
  IsLocalSubsolutionOn F Q J X u ∧ IsLocalSupersolutionOn F Q J X u

/-- A global maximum is also a relative local maximum. -/
theorem IsLocalSubsolutionOn.isSubsolutionOn {F : H → ℝ → H → ℝ}
    {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H} {u : ℝ → H → ℝ}
    (h : IsLocalSubsolutionOn F Q J X u) : IsSubsolutionOn F Q J X u := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  exact h φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨1, one_pos, fun q hq ↦ hmax hq.1⟩

/-- A global minimum is also a relative local minimum. -/
theorem IsLocalSupersolutionOn.isSupersolutionOn {F : H → ℝ → H → ℝ}
    {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H} {v : ℝ → H → ℝ}
    (h : IsLocalSupersolutionOn F Q J X v) : IsSupersolutionOn F Q J X v := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  exact h φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨1, one_pos, fun q hq ↦ hmin hq.1⟩

/-- A local viscosity solution also satisfies the global-contact inequalities. -/
theorem IsLocalSolutionOn.isSolutionOn {F : H → ℝ → H → ℝ}
    {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H} {u : ℝ → H → ℝ}
    (h : IsLocalSolutionOn F Q J X u) : IsSolutionOn F Q J X u :=
  ⟨h.1.isSubsolutionOn, h.2.isSupersolutionOn⟩

/-- A test function with continuous partial-derivative fields is strictly Fréchet
differentiable at every point `(t, x) ∈ ℝ × H`. -/
theorem testFun_hasStrictFDerivAt {φ φt : ℝ → H → ℝ} {φx : ℝ → H → H}
    (hφt : ∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s)
    (hφx : ∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y)
    (hφtc : Continuous (Function.uncurry φt))
    (hφxc : Continuous (Function.uncurry φx)) (p : ℝ × H) :
    HasStrictFDerivAt (Function.uncurry φ)
      ((ContinuousLinearMap.toSpanSingleton ℝ (φt p.1 p.2)).coprod
        (innerSL ℝ (φx p.1 p.2))) p :=
  hasStrictFDerivAt_uncurry_coprod (u := p)
    (f₁ := fun a b ↦ ContinuousLinearMap.toSpanSingleton ℝ (φt a b))
    (f₂ := fun a b ↦ innerSL ℝ (φx a b))
    (Filter.Eventually.of_forall fun v ↦ (hφt v.1 v.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun v ↦ hφx v.1 v.2)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      hφtc.continuousAt)
    ((innerSL ℝ (E := H)).continuous.continuousAt.comp hφxc.continuousAt)

/-- Every admissible test function is jointly continuous on `ℝ × H`. -/
theorem testFun_continuous {φ φt : ℝ → H → ℝ} {φx : ℝ → H → H}
    (hφt : ∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s)
    (hφx : ∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y)
    (hφtc : Continuous (Function.uncurry φt))
    (hφxc : Continuous (Function.uncurry φx)) :
    Continuous (Function.uncurry φ) :=
  continuous_iff_continuousAt.mpr fun p ↦
    (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc p).hasFDerivAt.continuousAt

/-- Derivative of `h ↦ f t x - f (t - h) (x - h • q)` at `h = 0` from the joint Fréchet
derivative of `f` at `(t, x)`. -/
theorem hasDerivAt_backward_ray {f : ℝ → H → ℝ} {t : ℝ} {x q : H} {ft : ℝ} {fx : H}
    (hf : HasFDerivAt (Function.uncurry f)
      ((ContinuousLinearMap.toSpanSingleton ℝ ft).coprod (innerSL ℝ fx)) (t, x)) :
    HasDerivAt (fun h : ℝ ↦ f t x - f (t - h) (x - h • q)) (ft + ⟪fx, q⟫_ℝ) 0 := by
  have hγt : HasDerivAt (fun h : ℝ ↦ t - h) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
  have hγx : HasDerivAt (fun h : ℝ ↦ x - h • q) (-q) 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ h • q) q 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const q
    simpa using hlin.const_sub x
  have hγ : HasDerivAt (fun h : ℝ ↦ (t - h, x - h • q)) ((-1 : ℝ), -q) 0 :=
    hγt.prodMk hγx
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (t - h) (x - h • q))
      (((ContinuousLinearMap.toSpanSingleton ℝ ft).coprod (innerSL ℝ fx)) ((-1 : ℝ), -q)) 0 := by
    have hf0 : HasFDerivAt (Function.uncurry f)
        ((ContinuousLinearMap.toSpanSingleton ℝ ft).coprod (innerSL ℝ fx))
        (t - 0, x - (0 : ℝ) • q) := by simpa using hf
    exact hf0.comp_hasDerivAt 0 hγ
  have hsub := hcomp.const_sub (f t x)
  convert hsub using 1
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, inner_neg_right, smul_eq_mul]
  ring

/-- Right-hand slope comparison for a function differentiable at `0` with `f 0 = 0`. -/
theorem le_of_hasDerivAt_zero_right_le {f : ℝ → ℝ} {d c : ℝ} (hf : HasDerivAt f d 0)
    (hf0 : f 0 = 0) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), f h ≤ h * c) : d ≤ c := by
  have htend : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  refine le_of_tendsto htend ?_
  filter_upwards [hbound, self_mem_nhdsWithin] with h hh hpos
  rw [slope_def_field, hf0, sub_zero, sub_zero]
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-- Right-hand slope lower comparison for a function differentiable at `0` with `f 0 = 0`. -/
theorem ge_of_hasDerivAt_zero_right_ge {f : ℝ → ℝ} {d c : ℝ} (hf : HasDerivAt f d 0)
    (hf0 : f 0 = 0) (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * c ≤ f h) : c ≤ d := by
  have h := le_of_hasDerivAt_zero_right_le hf.neg (by simp [hf0]) (c := -c) ?_
  · linarith
  · filter_upwards [hbound] with h hh
    dsimp only [Pi.neg_apply]
    linarith

/-- A local extremum of `u - φ` at an interior point `(t, x) ∈ Q` forces `φt t x = ut` and
`φx t x = ux` whenever `u` is differentiable at `(t, x)`. -/
private theorem partial_eq_of_isLocalMaxOn {u φ : ℝ → H → ℝ} {ut φt : ℝ} {ux φx : H}
    {Q : Set (ℝ × H)} {t : ℝ} {x : H} {r : ℝ} (hr : 0 < r)
    (hQ : Q ∈ 𝓝 (t, x))
    (hu : HasFDerivAt (Function.uncurry u)
      ((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) (t, x))
    (hφ : HasFDerivAt (Function.uncurry φ)
      ((ContinuousLinearMap.toSpanSingleton ℝ φt).coprod (innerSL ℝ φx)) (t, x))
    (hmax : IsMaxOn (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2)
      (Q ∩ Metric.ball (t, x) r) (t, x)) :
    φt = ut ∧ φx = ux := by
  have hloc : IsLocalMax (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2) (t, x) := by
    have hmem : Q ∩ Metric.ball (t, x) r ∈ 𝓝 (t, x) :=
      Filter.inter_mem hQ (Metric.ball_mem_nhds (t, x) hr)
    exact Filter.mem_of_superset hmem fun q hq ↦ hmax hq
  have hdiff : HasFDerivAt (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2)
      (((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) -
        ((ContinuousLinearMap.toSpanSingleton ℝ φt).coprod (innerSL ℝ φx))) (t, x) :=
    hu.sub hφ
  have hzero : fderiv ℝ (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2) (t, x) = 0 :=
    hloc.fderiv_eq_zero
  rw [hdiff.fderiv] at hzero
  have ht0 : (((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) -
      ((ContinuousLinearMap.toSpanSingleton ℝ φt).coprod (innerSL ℝ φx)))
      ((1 : ℝ), (0 : H)) = 0 := by
    simp [hzero]
  simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_zero_right,
    add_zero, one_smul] at ht0
  refine ⟨by linarith, ?_⟩
  have hsub : φx - ux = 0 := by
    have hx0 := congrArg (fun L : ℝ × H →L[ℝ] ℝ ↦ L ((0 : ℝ), φx - ux)) hzero
    simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, zero_smul, zero_add,
      _root_.zero_apply] at hx0
    have hnorm : ⟪φx - ux, φx - ux⟫_ℝ = 0 := by
      rw [inner_sub_left]
      linarith
    exact inner_self_eq_zero.mp hnorm
  exact sub_eq_zero.mp hsub

/-- Any `C¹` classical solution of `∂ₜu + F(x, u, Du) = 0` on an interior subset `J ×ˢ X ⊆ Q`
is a local viscosity solution. -/
theorem classical_isLocalSolutionOn {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)}
    {J : Set ℝ} {X : Set H} {u ut : ℝ → H → ℝ} {ux : ℝ → H → H}
    (hQ : ∀ t ∈ J, ∀ x ∈ X, Q ∈ 𝓝 (t, x))
    (hut : ∀ s y, HasDerivAt (fun σ ↦ u σ y) (ut s y) s)
    (hux : ∀ s y, HasFDerivAt (fun z ↦ u s z) (innerSL ℝ (ux s y)) y)
    (hutc : Continuous (Function.uncurry ut))
    (huxc : Continuous (Function.uncurry ux))
    (hpde : ∀ t ∈ J, ∀ x ∈ X, ut t x + F x (u t x) (ux t x) = 0) :
    IsLocalSolutionOn F Q J X u := by
  constructor
  · intro φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
    have hu_fd := (testFun_hasStrictFDerivAt hut hux hutc huxc (t, x)).hasFDerivAt
    have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
    obtain ⟨h1, h2⟩ := partial_eq_of_isLocalMaxOn hr (hQ t ht x hx) hu_fd hφ_fd hmax
    rw [h1, h2, hpde t ht x hx]
  · intro φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
    have hu_fd := (testFun_hasStrictFDerivAt hut hux hutc huxc (t, x)).hasFDerivAt
    have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
    have hmax : IsMaxOn (fun q : ℝ × H ↦ (-u q.1 q.2) - (-φ q.1 q.2))
        (Q ∩ Metric.ball (t, x) r) (t, x) := by
      intro q hq
      have h : u t x - φ t x ≤ u q.1 q.2 - φ q.1 q.2 := hmin hq
      change -u q.1 q.2 - -φ q.1 q.2 ≤ -u t x - -φ t x
      linarith
    have hu_neg : HasFDerivAt (Function.uncurry fun s y ↦ -u s y)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-ut t x)).coprod (innerSL ℝ (-ux t x)))
        (t, x) := by
      refine hu_fd.neg.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
      simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        innerSL_apply_apply, smul_eq_mul]
      ring
    have hφ_neg : HasFDerivAt (Function.uncurry fun s y ↦ -φ s y)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-φt t x)).coprod (innerSL ℝ (-φx t x)))
        (t, x) := by
      refine hφ_fd.neg.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
      simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        innerSL_apply_apply, smul_eq_mul]
      ring
    obtain ⟨h1, h2⟩ := partial_eq_of_isLocalMaxOn hr (hQ t ht x hx) hu_neg hφ_neg hmax
    have h1' : φt t x = ut t x := neg_injective h1
    have h2' : φx t x = ux t x := neg_injective h2
    rw [h1', h2', hpde t ht x hx]

/-- A local viscosity solution that is globally `C¹` satisfies the PDE pointwise on `J ×ˢ X`
whenever `J ×ˢ X ⊆ Q`. -/
theorem isLocalSolutionOn_imp_classical {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)}
    {J : Set ℝ} {X : Set H} {u ut : ℝ → H → ℝ} {ux : ℝ → H → H}
    (hsol : IsLocalSolutionOn F Q J X u)
    (hut : ∀ s y, HasDerivAt (fun σ ↦ u σ y) (ut s y) s)
    (hux : ∀ s y, HasFDerivAt (fun z ↦ u s z) (innerSL ℝ (ux s y)) y)
    (hutc : Continuous (Function.uncurry ut))
    (huxc : Continuous (Function.uncurry ux))
    {t : ℝ} (ht : t ∈ J) {x : H} (hx : x ∈ X) :
    ut t x + F x (u t x) (ux t x) = 0 := by
  have hsub := hsol.1 u ut ux t x ht hx hut hux hutc huxc
    ⟨1, one_pos, fun q _ ↦ by simp⟩
  have hsup := hsol.2 u ut ux t x ht hx hut hux hutc huxc
    ⟨1, one_pos, fun q _ ↦ by simp⟩
  exact le_antisymm hsub hsup

end OptimizationDynamics.PDE.Viscosity.Multidim
