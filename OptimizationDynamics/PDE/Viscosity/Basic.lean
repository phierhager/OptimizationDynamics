/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# First-order viscosity solutions on a prescribed test domain

The equation is `∂ₜu + H(x, u, ∂ₓu) = 0`. The set `Q` specifies where contact is
tested, while `J` and `X` specify the time and space coordinates where the
equation is imposed. Applications typically require `J ×ˢ X ⊆ Q`. Boundary data
and the choice of admitted one-sided tests belong to the application.

The test functions are specified by their continuous partial derivatives.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology

/-- A viscosity subsolution tested at global maxima of the test difference on `Q`. -/
def IsSubsolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) Q (t, c) →
    φt t c + H c (u t c) (φc t c) ≤ 0

/-- A viscosity supersolution tested at global minima of the test difference on `Q`. -/
def IsSupersolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) Q (t, c) →
    0 ≤ φt t c + H c (v t c) (φc t c)

/-- A viscosity subsolution tested at relative local maxima on `Q`. -/
def IsLocalSubsolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    (∃ r > 0, IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Q ∩ Metric.ball ((t, c) : ℝ × ℝ) r) (t, c)) →
    φt t c + H c (u t c) (φc t c) ≤ 0

/-- A viscosity supersolution tested at relative local minima on `Q`. -/
def IsLocalSupersolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    (∃ r > 0, IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2)
      (Q ∩ Metric.ball ((t, c) : ℝ × ℝ) r) (t, c)) →
    0 ≤ φt t c + H c (v t c) (φc t c)

/-- A global maximum is also a relative local maximum. -/
theorem IsLocalSubsolutionOn.isSubsolutionOn {H : ℝ → ℝ → ℝ → ℝ}
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsLocalSubsolutionOn H Q J X u) :
    IsSubsolutionOn H Q J X u := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  exact h φ φt φc t c ht hc hφt hφc hφtc hφcc ⟨1, one_pos, fun q hq ↦ hmax hq.1⟩

/-- A global minimum is also a relative local minimum. -/
theorem IsLocalSupersolutionOn.isSupersolutionOn {H : ℝ → ℝ → ℝ → ℝ}
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ} {v : ℝ → ℝ → ℝ} (h : IsLocalSupersolutionOn H Q J X v) :
    IsSupersolutionOn H Q J X v := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  exact h φ φt φc t c ht hc hφt hφc hφtc hφcc ⟨1, one_pos, fun q hq ↦ hmin hq.1⟩

/-- A solution tested using global contact on `Q`. -/
def IsSolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsSubsolutionOn H Q J X u ∧ IsSupersolutionOn H Q J X u

/-- A solution tested using local contact on `Q`. -/
def IsLocalSolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsLocalSubsolutionOn H Q J X u ∧ IsLocalSupersolutionOn H Q J X u

/-- A solution tested locally also satisfies the global-contact inequalities. -/
theorem IsLocalSolutionOn.isSolutionOn {H : ℝ → ℝ → ℝ → ℝ}
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsLocalSolutionOn H Q J X u) : IsSolutionOn H Q J X u :=
  ⟨h.1.isSubsolutionOn, h.2.isSupersolutionOn⟩

/-- A test function of the viscosity definitions is jointly continuous: its two
continuous partial-derivative fields make it strictly differentiable, hence
continuous, at every point. -/
theorem testFun_continuous {φ φt φc : ℝ → ℝ → ℝ}
    (hφt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s)
    (hφc : ∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x)
    (hφtc : Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2))
    (hφcc : Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2)) :
    Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hstrict : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (φt p.1 p.2)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (φc p.1 p.2))) p :=
    hasStrictFDerivAt_uncurry_coprod (u := p)
      (f₁ := fun a b ↦ ContinuousLinearMap.toSpanSingleton ℝ (φt a b))
      (f₂ := fun a b ↦ ContinuousLinearMap.toSpanSingleton ℝ (φc a b))
      (by filter_upwards with v; exact (hφt v.1 v.2).hasFDerivAt)
      (by filter_upwards with v; exact (hφc v.1 v.2).hasFDerivAt)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
        (E := ℝ)).continuous.continuousAt.comp hφtc.continuousAt)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
        (E := ℝ)).continuous.continuousAt.comp hφcc.continuousAt)
  exact hstrict.hasFDerivAt.continuousAt

end OptimizationDynamics.PDE.Viscosity
