/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Monotone-type operators

An *operator* on a real normed space `E` is a map `F : E → StrongDual ℝ E` from `E` into its
continuous dual. Examples are the derivative `fderiv ℝ f` of a differentiable function and the
operator of a game (the profile of the players' individual gradients). An operator `T : H → H` on
a real inner product space is covered through `fun x ↦ innerSL ℝ (T x)`; the lemmas in the
section `InnerProductSpace` translate every notion into inner-product form.

## Main definitions

* `IsMonotoneOn F s`: `0 ≤ (F x - F y) (x - y)` on `s`.
* `IsStronglyMonotoneOn μ F s`: `μ ‖x - y‖² ≤ (F x - F y) (x - y)` on `s`.
* `IsCocoerciveOn β F s`: `β ‖F x - F y‖² ≤ (F x - F y) (x - y)` on `s`.
* `IsCohypomonotoneOn ρ F s`: `-ρ ‖F x - F y‖² ≤ (F x - F y) (x - y)` on `s`.
* `IsWeakMintySolution ρ F s z`: `z ∈ s` and `-(ρ / 2) ‖F x‖² ≤ F x (x - z)` for `x ∈ s`.

Norms of values of `F` are dual (operator) norms, as in [diakonikolas2021], Assumption 1.

## Conventions

The parameters of `IsCohypomonotoneOn` and `IsWeakMintySolution` are *nonnegative weakness*
parameters: larger values give weaker assumptions, and `0` recovers monotonicity, respectively the
Minty condition. The weak-Minty normalization `-(ρ / 2)` is that of [diakonikolas2021];
`isWeakMintySolution_iff_signed` translates from the signed convention
`⟪F x, x - z⟫ ≥ ρ' ‖F x‖²` (with `ρ' = -ρ / 2`).

## Main results

* The inclusions between the classes: strongly monotone, cocoercive ⇒ monotone ⇒ cohypomonotone,
  and cohypomonotone ⇒ weak Minty at every zero (`IsCohypomonotoneOn.isWeakMintySolution`).
* Inner-product forms of all definitions for operators `T : H → H`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F` is *monotone* on `s`: `0 ≤ (F x - F y) (x - y)` for all `x y ∈ s`. -/
def IsMonotoneOn (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → 0 ≤ (F x - F y) (x - y)

/-- `F` is *`μ`-strongly monotone* on `s`: `μ ‖x - y‖² ≤ (F x - F y) (x - y)` for all
`x y ∈ s`. -/
def IsStronglyMonotoneOn (μ : ℝ) (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → μ * ‖x - y‖ ^ 2 ≤ (F x - F y) (x - y)

/-- `F` is *`β`-cocoercive* on `s`: `β ‖F x - F y‖² ≤ (F x - F y) (x - y)` for all `x y ∈ s`. -/
def IsCocoerciveOn (β : ℝ) (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → β * ‖F x - F y‖ ^ 2 ≤ (F x - F y) (x - y)

/-- `F` is *`ρ`-cohypomonotone* on `s`: `-ρ ‖F x - F y‖² ≤ (F x - F y) (x - y)` for all
`x y ∈ s`. For `ρ ≥ 0` this weakens monotonicity. -/
def IsCohypomonotoneOn (ρ : ℝ) (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → -ρ * ‖F x - F y‖ ^ 2 ≤ (F x - F y) (x - y)

/-- `z` is a *weak Minty solution* with parameter `ρ` of the operator `F` on `s`:
`z ∈ s` and `-(ρ / 2) ‖F x‖² ≤ F x (x - z)` for all `x ∈ s`, the normalization of
[diakonikolas2021]. For `ρ = 0` this is the Minty variational inequality. -/
def IsWeakMintySolution (ρ : ℝ) (F : E → StrongDual ℝ E) (s : Set E) (z : E) : Prop :=
  z ∈ s ∧ ∀ ⦃x⦄, x ∈ s → -(ρ / 2) * ‖F x‖ ^ 2 ≤ F x (x - z)

variable {F : E → StrongDual ℝ E} {s t : Set E} {μ β ρ ρ' : ℝ} {z : E}

/-! ### Restriction to subsets -/

theorem IsMonotoneOn.mono (hF : IsMonotoneOn F s) (hts : t ⊆ s) : IsMonotoneOn F t :=
  fun _ hx _ hy ↦ hF (hts hx) (hts hy)

theorem IsStronglyMonotoneOn.mono (hF : IsStronglyMonotoneOn μ F s) (hts : t ⊆ s) :
    IsStronglyMonotoneOn μ F t :=
  fun _ hx _ hy ↦ hF (hts hx) (hts hy)

theorem IsCocoerciveOn.mono (hF : IsCocoerciveOn β F s) (hts : t ⊆ s) : IsCocoerciveOn β F t :=
  fun _ hx _ hy ↦ hF (hts hx) (hts hy)

theorem IsCohypomonotoneOn.mono (hF : IsCohypomonotoneOn ρ F s) (hts : t ⊆ s) :
    IsCohypomonotoneOn ρ F t :=
  fun _ hx _ hy ↦ hF (hts hx) (hts hy)

/-! ### Inclusions between the classes -/

/-- Strong monotonicity with a nonnegative modulus implies monotonicity. -/
theorem IsStronglyMonotoneOn.isMonotoneOn (hF : IsStronglyMonotoneOn μ F s) (hμ : 0 ≤ μ) :
    IsMonotoneOn F s :=
  fun _ hx _ hy ↦ (mul_nonneg hμ (sq_nonneg _)).trans (hF hx hy)

/-- Strong monotonicity is antitone in the modulus. -/
theorem IsStronglyMonotoneOn.of_le (hF : IsStronglyMonotoneOn μ F s) (h : β ≤ μ) :
    IsStronglyMonotoneOn β F s :=
  fun _ hx _ hy ↦ (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (hF hx hy)

/-- Cocoercivity with a nonnegative modulus implies monotonicity. -/
theorem IsCocoerciveOn.isMonotoneOn (hF : IsCocoerciveOn β F s) (hβ : 0 ≤ β) :
    IsMonotoneOn F s :=
  fun _ hx _ hy ↦ (mul_nonneg hβ (sq_nonneg _)).trans (hF hx hy)

/-- Monotonicity is `0`-cohypomonotonicity. -/
theorem isCohypomonotoneOn_zero_iff : IsCohypomonotoneOn 0 F s ↔ IsMonotoneOn F s := by
  simp [IsCohypomonotoneOn, IsMonotoneOn]

/-- Cohypomonotonicity is monotone in the parameter: larger `ρ` is a weaker assumption. -/
theorem IsCohypomonotoneOn.of_le (hF : IsCohypomonotoneOn ρ F s) (h : ρ ≤ ρ') :
    IsCohypomonotoneOn ρ' F s := fun x hx y hy ↦
  le_trans (by nlinarith [sq_nonneg ‖F x - F y‖]) (hF hx hy)

/-- A monotone operator is `ρ`-cohypomonotone for every `ρ ≥ 0`. -/
theorem IsMonotoneOn.isCohypomonotoneOn (hF : IsMonotoneOn F s) (hρ : 0 ≤ ρ) :
    IsCohypomonotoneOn ρ F s :=
  (isCohypomonotoneOn_zero_iff.mpr hF).of_le hρ

/-- The weak Minty condition is monotone in the parameter. -/
theorem IsWeakMintySolution.of_le (h : IsWeakMintySolution ρ F s z) (hρ : ρ ≤ ρ') :
    IsWeakMintySolution ρ' F s z :=
  ⟨h.1, fun x hx ↦ le_trans (by nlinarith [sq_nonneg ‖F x‖]) (h.2 hx)⟩

/-- A `ρ`-cohypomonotone operator has the weak Minty property with parameter `2ρ` at each of its
zeros in `s`. -/
theorem IsCohypomonotoneOn.isWeakMintySolution (hF : IsCohypomonotoneOn ρ F s) (hz : z ∈ s)
    (hFz : F z = 0) : IsWeakMintySolution (2 * ρ) F s z := by
  refine ⟨hz, fun x hx ↦ ?_⟩
  have h := hF hx hz
  rw [hFz, sub_zero] at h
  linarith

/-- A zero of a monotone operator is a Minty solution (weak Minty with parameter `0`). -/
theorem IsMonotoneOn.isWeakMintySolution_zero (hF : IsMonotoneOn F s) (hz : z ∈ s)
    (hFz : F z = 0) : IsWeakMintySolution 0 F s z := by
  simpa using (hF.isCohypomonotoneOn le_rfl).isWeakMintySolution hz hFz

/-- Translation from the signed convention `ρ' ‖F x‖² ≤ F x (x - z)`, where `ρ' = -ρ / 2`
(larger `ρ'` being stronger), to the normalization of [diakonikolas2021]. -/
theorem isWeakMintySolution_iff_signed :
    IsWeakMintySolution ρ F s z ↔ z ∈ s ∧ ∀ ⦃x⦄, x ∈ s → (-ρ / 2) * ‖F x‖ ^ 2 ≤ F x (x - z) := by
  simp [IsWeakMintySolution, neg_div]

/-! ### Operators on inner product spaces -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {u : Set H}
  {w : H}

theorem isMonotoneOn_innerSL_iff :
    IsMonotoneOn (fun x ↦ innerSL ℝ (T x)) u ↔
      ∀ ⦃x⦄, x ∈ u → ∀ ⦃y⦄, y ∈ u → 0 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  simp [IsMonotoneOn, ← map_sub, innerSL_apply_apply]

theorem isStronglyMonotoneOn_innerSL_iff :
    IsStronglyMonotoneOn μ (fun x ↦ innerSL ℝ (T x)) u ↔
      ∀ ⦃x⦄, x ∈ u → ∀ ⦃y⦄, y ∈ u → μ * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  simp [IsStronglyMonotoneOn, ← map_sub, innerSL_apply_apply]

theorem isCocoerciveOn_innerSL_iff :
    IsCocoerciveOn β (fun x ↦ innerSL ℝ (T x)) u ↔
      ∀ ⦃x⦄, x ∈ u → ∀ ⦃y⦄, y ∈ u → β * ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  simp [IsCocoerciveOn, ← map_sub, innerSL_apply_apply, innerSL_apply_norm]

theorem isCohypomonotoneOn_innerSL_iff :
    IsCohypomonotoneOn ρ (fun x ↦ innerSL ℝ (T x)) u ↔
      ∀ ⦃x⦄, x ∈ u → ∀ ⦃y⦄, y ∈ u → -ρ * ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := by
  simp [IsCohypomonotoneOn, ← map_sub, innerSL_apply_apply, innerSL_apply_norm]

theorem isWeakMintySolution_innerSL_iff :
    IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) u w ↔
      w ∈ u ∧ ∀ ⦃x⦄, x ∈ u → -(ρ / 2) * ‖T x‖ ^ 2 ≤ ⟪T x, x - w⟫_ℝ := by
  simp [IsWeakMintySolution, innerSL_apply_apply, innerSL_apply_norm]

end InnerProductSpace

end OptimizationDynamics
