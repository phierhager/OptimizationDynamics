/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected from PaperLib/Analysis/GradientFlow/KurdykaLojasiewicz/Basic.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026o]).
Changes: independent desingularizing profiles only, shared variational-analysis namespace,
Lean/mathlib v4.34.1 and provenance, without metric-slope or Ekeland dependencies.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OptimizationDynamics.Meta.Provenance

/-!
# Concave desingularizers and power profiles

The common real desingularizing-function interface for intrinsic subdifferential KL
inequalities and trajectory estimates. No metric slope or subdifferential is redefined.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace OptimizationDynamics.VariationalAnalysis

section DesingularizingDefs

/-- A function `ψ : ℝ → ℝ` is a *concave desingularizing function on `[0, η)`* if `0 < η`,
`ψ 0 = 0`, `ψ` is continuous and concave on `Set.Ico 0 η`, and `ψ` is differentiable with strictly
positive derivative at every point of `Set.Ioo 0 η`. -/
def IsDesingularizingOn (η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  0 < η ∧ ψ 0 = 0 ∧ ContinuousOn ψ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) ψ ∧
    ∀ r ∈ Ioo 0 η, DifferentiableAt ℝ ψ r ∧ 0 < deriv ψ r

/-- Defining formula of `OptimizationDynamics.VariationalAnalysis.IsDesingularizingOn`. -/
theorem isDesingularizingOn_def (η : ℝ) (ψ : ℝ → ℝ) :
    IsDesingularizingOn η ψ =
      (0 < η ∧ ψ 0 = 0 ∧ ContinuousOn ψ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) ψ ∧
        ∀ r ∈ Ioo 0 η, DifferentiableAt ℝ ψ r ∧ 0 < deriv ψ r) := rfl

/-- Simplification equivalence for
`OptimizationDynamics.VariationalAnalysis.IsDesingularizingOn`. -/
@[simp, grind =] theorem isDesingularizingOn_iff {η : ℝ} {ψ : ℝ → ℝ} :
    IsDesingularizingOn η ψ ↔
      0 < η ∧ ψ 0 = 0 ∧ ContinuousOn ψ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) ψ ∧
        ∀ r ∈ Ioo 0 η, DifferentiableAt ℝ ψ r ∧ 0 < deriv ψ r := Iff.rfl

namespace IsDesingularizingOn

/-- The horizon `η` of a desingularizing function is strictly positive. -/
theorem eta_pos {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) : 0 < η := h.1

/-- A desingularizing function vanishes at `0`. -/
theorem map_zero {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) : ψ 0 = 0 := h.2.1

/-- A desingularizing function is continuous on `Set.Ico 0 η`. -/
theorem continuousOn {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    ContinuousOn ψ (Ico 0 η) := h.2.2.1

/-- A desingularizing function is concave on `Set.Ico 0 η`. -/
theorem concaveOn {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    ConcaveOn ℝ (Ico 0 η) ψ := h.2.2.2.1

/-- A desingularizing function is differentiable at every point of `Set.Ioo 0 η`. -/
theorem differentiableAt {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ}
    (hr : r ∈ Ioo 0 η) : DifferentiableAt ℝ ψ r := (h.2.2.2.2 r hr).1

/-- A desingularizing function has strictly positive derivative on `Set.Ioo 0 η`. -/
theorem deriv_pos {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ}
    (hr : r ∈ Ioo 0 η) : 0 < deriv ψ r := (h.2.2.2.2 r hr).2

/-- Restriction of a desingularizing function to a smaller positive horizon `0 < η' ≤ η`. -/
theorem mono {η η' : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) (hη' : 0 < η')
    (hle : η' ≤ η) : IsDesingularizingOn η' ψ :=
  ⟨hη', h.map_zero, h.continuousOn.mono (Ico_subset_Ico_right hle),
    h.concaveOn.subset (Ico_subset_Ico_right hle) (convex_Ico 0 η'),
    fun r hr ↦ h.2.2.2.2 r (Ioo_subset_Ioo_right hle hr)⟩

/-- Every concave desingularizing function on `[0, η)` is strictly increasing on `[0, η)`. -/
theorem strictMonoOn {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    StrictMonoOn ψ (Ico 0 η) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 η) h.continuousOn ?_
  rw [interior_Ico]
  exact fun _ hr ↦ h.deriv_pos hr

/-- Every concave desingularizing function on `[0, η)` is strictly positive on `(0, η)`. -/
theorem pos {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ} (hr : r ∈ Ioo 0 η) :
    0 < ψ r := by
  rw [← h.map_zero]
  exact h.strictMonoOn ⟨le_rfl, h.eta_pos⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- Every concave desingularizing function on `[0, η)` is nonnegative on `[0, η)`. -/
theorem nonneg {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ} (hr : r ∈ Ico 0 η) :
    0 ≤ ψ r := by
  rw [← h.map_zero]
  exact h.strictMonoOn.monotoneOn ⟨le_rfl, h.eta_pos⟩ hr hr.1

/-- The derivative of a concave desingularizing function on `[0, η)` is antitone on `(0, η)`. -/
theorem antitoneOn_deriv {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    AntitoneOn (deriv ψ) (Ioo 0 η) :=
  (h.concaveOn.subset Ioo_subset_Ico_self (convex_Ioo 0 η)).antitoneOn_deriv
    fun _ hr ↦ h.differentiableAt hr

/-- **Concave tangent inequality** for a desingularizing function: for `0 ≤ a ≤ b < η` with
`0 < b`, `deriv ψ b * (b - a) ≤ ψ b - ψ a`. -/
theorem mul_sub_le_sub {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < η) (hb0 : 0 < b) :
    deriv ψ b * (b - a) ≤ ψ b - ψ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hslope := h.concaveOn.deriv_le_slope ⟨ha, hlt.trans hb⟩ ⟨hb0.le, hb⟩ hlt
    (h.differentiableAt ⟨hb0, hb⟩)
  rwa [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hslope

end IsDesingularizingOn

/-- The identity is a desingularizer on every positive horizon. -/
theorem isDesingularizingOn_id {η : ℝ} (hη : 0 < η) : IsDesingularizingOn η id := by
  refine ⟨hη, rfl, continuous_id.continuousOn, concaveOn_id (convex_Ico 0 η), fun r _ ↦ ?_⟩
  exact ⟨differentiableAt_id, by simp⟩

/-- The *power desingularizing profile* `ψ_{c, θ}(r) = (c / (1 - θ)) * r ^ (1 - θ)` for `r > 0`,
extended by `0` on `(-∞, 0]`. -/
def lojasiewiczProfile (c θ r : ℝ) : ℝ :=
  if 0 < r then c / (1 - θ) * r ^ (1 - θ) else 0

/-- Defining formula of `OptimizationDynamics.VariationalAnalysis.lojasiewiczProfile`. -/
theorem lojasiewiczProfile_def (c θ r : ℝ) :
    lojasiewiczProfile c θ r = if 0 < r then c / (1 - θ) * r ^ (1 - θ) else 0 := rfl

/-- Evaluation of `OptimizationDynamics.VariationalAnalysis.lojasiewiczProfile`
on strictly positive arguments `0 < r`. -/
@[grind =] theorem lojasiewiczProfile_of_pos {c θ r : ℝ} (hr : 0 < r) :
    lojasiewiczProfile c θ r = c / (1 - θ) * r ^ (1 - θ) := by
  rw [lojasiewiczProfile_def, ite_eq_left_iff]
  exact fun h ↦ absurd hr h

/-- Evaluation of `OptimizationDynamics.VariationalAnalysis.lojasiewiczProfile`
on nonpositive arguments `r ≤ 0`. -/
@[grind =] theorem lojasiewiczProfile_of_nonpos {c θ r : ℝ} (hr : r ≤ 0) :
    lojasiewiczProfile c θ r = 0 := by
  rw [lojasiewiczProfile_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hr.not_gt

/-- `OptimizationDynamics.VariationalAnalysis.lojasiewiczProfile` vanishes at `0`. -/
@[simp, grind =] theorem lojasiewiczProfile_zero (c θ : ℝ) :
    lojasiewiczProfile c θ 0 = 0 :=
  lojasiewiczProfile_of_nonpos le_rfl

/-- For `θ < 1` and `0 ≤ r`, `lojasiewiczProfile c θ r` agrees with
`c / (1 - θ) * r ^ (1 - θ)`. -/
theorem lojasiewiczProfile_eq_mul_rpow_of_nonneg {c θ r : ℝ} (hθ : θ < 1) (hr : 0 ≤ r) :
    lojasiewiczProfile c θ r = c / (1 - θ) * r ^ (1 - θ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [Real.zero_rpow (sub_ne_zero.2 hθ.ne')]
  · exact lojasiewiczProfile_of_pos hpos

/-- For `θ < 1` and `0 < r`, `lojasiewiczProfile c θ` has derivative `c * r ^ (-θ)` at `r`. -/
theorem hasDerivAt_lojasiewiczProfile {c θ r : ℝ} (hθ : θ < 1) (hr : 0 < r) :
    HasDerivAt (lojasiewiczProfile c θ) (c * r ^ (-θ)) r := by
  have hp : 1 - θ ≠ 0 := sub_ne_zero.2 hθ.ne'
  have hd : HasDerivAt (fun s : ℝ ↦ c / (1 - θ) * s ^ (1 - θ))
      (c / (1 - θ) * ((1 - θ) * r ^ (1 - θ - 1))) r := by
    simpa [mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := r) (p := 1 - θ) (Or.inl hr.ne')).const_mul (c / (1 - θ))
  have heq : c / (1 - θ) * ((1 - θ) * r ^ (1 - θ - 1)) = c * r ^ (-θ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp]
    congr 2
    ring
  rw [heq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with _ hs
  exact lojasiewiczProfile_of_pos hs

/-- Derivative formula `deriv (lojasiewiczProfile c θ) r = c * r ^ (-θ)` for `θ < 1` and `0 < r`. -/
theorem deriv_lojasiewiczProfile {c θ r : ℝ} (hθ : θ < 1) (hr : 0 < r) :
    deriv (lojasiewiczProfile c θ) r = c * r ^ (-θ) :=
  (hasDerivAt_lojasiewiczProfile hθ hr).deriv

/-- For `0 < η`, `0 < c`, and `θ ∈ Set.Ico 0 1`, `lojasiewiczProfile c θ` is a concave
desingularizing function on `[0, η)`.
This differs from [paperlib2026o] by selecting the independent desingularizer and power
profile API without metric-slope or Ekeland dependencies on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026o (relation := adapted)]
theorem isDesingularizingOn_lojasiewiczProfile {η c θ : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hθ : θ ∈ Ico 0 1) : IsDesingularizingOn η (lojasiewiczProfile c θ) := by
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  have hp_le : 1 - θ ≤ 1 := by linarith [hθ.1]
  have hscale_nn : 0 ≤ c / (1 - θ) := div_nonneg hc.le hp_pos.le
  have heq_Ici : EqOn (lojasiewiczProfile c θ) (fun r ↦ c / (1 - θ) * r ^ (1 - θ)) (Ici 0) :=
    fun _ hr ↦ lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 hr
  have hcont : ContinuousOn (lojasiewiczProfile c θ) (Ico 0 η) := by
    refine ContinuousOn.congr ?_ (heq_Ici.mono Ico_subset_Ici_self)
    exact continuousOn_const.mul (Real.continuous_rpow_const hp_pos.le).continuousOn
  have hconc : ConcaveOn ℝ (Ico 0 η) (lojasiewiczProfile c θ) := by
    have h1 : ConcaveOn ℝ (Ico 0 η) (fun r : ℝ ↦ c / (1 - θ) * r ^ (1 - θ)) :=
      ((Real.concaveOn_rpow hp_pos.le hp_le).smul hscale_nn).subset
        Ico_subset_Ici_self (convex_Ico 0 η)
    exact h1.congr (heq_Ici.mono Ico_subset_Ici_self).symm
  refine ⟨hη, lojasiewiczProfile_zero c θ, hcont, hconc, fun r hr ↦ ?_⟩
  have hd := hasDerivAt_lojasiewiczProfile (c := c) hθ.2 hr.1
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos hc (Real.rpow_pos_of_pos hr.1 _)⟩

end DesingularizingDefs

end OptimizationDynamics.VariationalAnalysis
