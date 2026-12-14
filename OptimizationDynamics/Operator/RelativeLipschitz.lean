/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanOn

/-!
# Relative Lipschitzness

An operator `F : E → StrongDual ℝ E` is *relatively Lipschitz with constants `(a, b)`* on `s`
with respect to a Bregman regularizer `ψ` if
`(F x - F z) (u - z) ≤ a D(z, x) + b D(u, z)` for all `x, z, u ∈ s` ([cohen2021], Definition 1,
for `a = b`). This is the assumption under which mirror-prox absorbs its cross term
(`OptimizationDynamics.Dynamics.MirrorProx.Compatibility`); it is stated here for global
regularizers and for set-relative regularizers.

## Main definitions

* `IsRelativelyLipschitzOn ψ a b F s`: two-constant relative Lipschitzness of `F` on `s`.
* `BregmanRegularizerOn.IsRelativelyLipschitzOn ψ a b F X`: the same for a set-relative
  regularizer.

## Main results

* `IsRelativelyLipschitzOn.mono`, `IsRelativelyLipschitzOn.mono_set`,
  `IsRelativelyLipschitzOn.of_smul`: monotonicity in the constants and the set, and rescaling.
* `IsRelativelyLipschitzOn.mul_apply_le`,
  `BregmanRegularizerOn.IsRelativelyLipschitzOn.mul_apply_le`: the cross term of a step of size
  `η ≥ 0`.
* `IsRelativelyLipschitzOn.toOn`: global relative Lipschitzness gives the set-relative one.

## References

* [cohen2021]
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Relative Lipschitzness for set-relative regularizers -/

/-- `F` is *relatively Lipschitz with constants `(a, b)`* on `X` with respect to the set-relative
regularizer `ψ`: `(F x - F z) (u - z) ≤ a D(z, x) + b D(u, z)` for all `x z u ∈ X`. -/
def BregmanRegularizerOn.IsRelativelyLipschitzOn {s t : Set E} (ψ : BregmanRegularizerOn E s t)
    (a b : ℝ) (F : E → StrongDual ℝ E) (X : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃z⦄, z ∈ X → ∀ ⦃u⦄, u ∈ X →
    (F x - F z) (u - z) ≤ a * ψ.divergence z x + b * ψ.divergence u z

/-- The cross term of a step of size `η ≥ 0` is bounded by `η a D(z, x) + η b D(u, z)`. -/
theorem BregmanRegularizerOn.IsRelativelyLipschitzOn.mul_apply_le {s t : Set E}
    {ψ : BregmanRegularizerOn E s t} {a b : ℝ} {F : E → StrongDual ℝ E} {X : Set E}
    (hF : ψ.IsRelativelyLipschitzOn a b F X) {η : ℝ} (hη : 0 ≤ η) {x z u : E} (hx : x ∈ X)
    (hz : z ∈ X) (hu : u ∈ X) :
    η * (F x - F z) (u - z) ≤ η * a * ψ.divergence z x + η * b * ψ.divergence u z := by
  have := mul_le_mul_of_nonneg_left (hF hx hz hu) hη
  linarith

/-- `F` is *relatively Lipschitz with constants `(a, b)`* on `s` with respect to the regularizer
`ψ`: `(F x - F z) (u - z) ≤ a D(z, x) + b D(u, z)` for all `x z u ∈ s`. For `a = b = λ` this is
`λ`-relative Lipschitzness in the sense of [cohen2021], Definition 1. -/
def IsRelativelyLipschitzOn (ψ : BregmanRegularizer E) (a b : ℝ) (F : E → StrongDual ℝ E)
    (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃z⦄, z ∈ s → ∀ ⦃u⦄, u ∈ s →
    (F x - F z) (u - z) ≤ a * ψ.divergence z x + b * ψ.divergence u z

variable {ψ : BregmanRegularizer E} {F : E → StrongDual ℝ E} {s t : Set E} {a b a' b' : ℝ}

namespace IsRelativelyLipschitzOn

theorem mono (hF : IsRelativelyLipschitzOn ψ a b F s) (ha : a ≤ a') (hb : b ≤ b') :
    IsRelativelyLipschitzOn ψ a' b' F s := fun _ hx _ hz _ hu ↦
  (hF hx hz hu).trans (add_le_add (mul_le_mul_of_nonneg_right ha (ψ.divergence_nonneg _ _))
    (mul_le_mul_of_nonneg_right hb (ψ.divergence_nonneg _ _)))

theorem mono_set (hF : IsRelativelyLipschitzOn ψ a b F s) (hts : t ⊆ s) :
    IsRelativelyLipschitzOn ψ a b F t := fun _ hx _ hz _ hu ↦ hF (hts hx) (hts hz) (hts hu)

/-- Relative Lipschitzness for a global regularizer is relative Lipschitzness for the
set-relative regularizer `ψ.toOn s s`. -/
theorem toOn (hF : IsRelativelyLipschitzOn ψ a b F s) :
    (ψ.toOn s s).IsRelativelyLipschitzOn a b F s :=
  hF

/-- The cross term of a step of size `η ≥ 0` is bounded by `η a D(z, x) + η b D(u, z)`. -/
theorem mul_apply_le (hF : IsRelativelyLipschitzOn ψ a b F s) {η : ℝ} (hη : 0 ≤ η) {x z u : E}
    (hx : x ∈ s) (hz : z ∈ s) (hu : u ∈ s) :
    η * (F x - F z) (u - z) ≤ η * a * ψ.divergence z x + η * b * ψ.divergence u z := by
  have := mul_le_mul_of_nonneg_left (hF hx hz hu) hη
  linarith

/-- Relative Lipschitzness of the scaled operator `η • F`, `η > 0`, with constants `(a, b)` is
relative Lipschitzness of `F` with constants `(a / η, b / η)`. -/
theorem of_smul {η : ℝ} (hη : 0 < η) (hF : IsRelativelyLipschitzOn ψ a b (fun x ↦ η • F x) s) :
    IsRelativelyLipschitzOn ψ (a / η) (b / η) F s := by
  intro x hx z hz u hu
  have h := hF hx hz hu
  simp only [sub_apply, smul_apply, smul_eq_mul] at h
  rw [sub_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    le_div_iff₀ hη]
  linarith

end IsRelativelyLipschitzOn

end OptimizationDynamics
