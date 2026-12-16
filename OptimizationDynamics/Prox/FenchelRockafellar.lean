/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from ConvexAnalysis/FenchelRockafellar.lean in math-convex-analysis,
commit 2b5509fe205cf49a95efe7923a92336dd9cae091 (see [schilly2026d]).
Changes: continuous duals on arbitrary real normed spaces, real-valued effective domains,
dual-variable sign convention, imports, namespaces, Lean/mathlib v4.34.1, and provenance.
-/

module

public import OptimizationDynamics.Prox.FenchelConjugate
import OptimizationDynamics.Prox.AffineSandwich
import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Fenchel–Rockafellar dual attainment

The continuous dual problem attains the primal infimum under a local finite-upper-bound
qualification. Neither completeness, lower semicontinuity, finite-dimensionality, nor primal
attainment is required. Infinite values are retained in `EReal`. The separation-to-duality
argument is adapted from [schilly2026d].
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.ConvexDuality

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The extended-real primal infimum on the actual feasible effective domain. -/
noncomputable def fenchelPrimalValue (f : E → ℝ) (s : Set E) (g : K → ℝ) (t : Set K)
    (A : E →L[ℝ] K) : EReal :=
  ⨅ x ∈ s, ⨅ (_ : A x ∈ t), ((f x + g (A x) : ℝ) : EReal)

/-- The Fenchel dual objective with multiplier `u`: `-f*(-u ∘ A) - g*(u)`. -/
noncomputable def fenchelDualValue (f : E → ℝ) (s : Set E) (g : K → ℝ) (t : Set K)
    (A : E →L[ℝ] K) (u : StrongDual ℝ K) : EReal :=
  -(fenchelConjugateOn f s (-(u.comp A)) + fenchelConjugateOn g t u)

variable {f : E → ℝ} {g : K → ℝ} {s : Set E} {t : Set K} {A : E →L[ℝ] K}

/-- Every feasible objective value bounds the primal infimum. -/
theorem fenchelPrimalValue_le {x : E} (hx : x ∈ s) (hAx : A x ∈ t) :
    fenchelPrimalValue f s g t A ≤ ((f x + g (A x) : ℝ) : EReal) :=
  iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le hAx le_rfl))

/-- A real lower bound on the primal value is equivalent to a feasible-point lower bound. -/
theorem coe_le_fenchelPrimalValue_iff {c : ℝ} :
    (c : EReal) ≤ fenchelPrimalValue f s g t A ↔
      ∀ x ∈ s, A x ∈ t → c ≤ f x + g (A x) := by
  simp only [fenchelPrimalValue, le_iInf_iff, EReal.coe_le_coe_iff]

/-- Weak Fenchel duality at a feasible point, without convexity or qualification assumptions. -/
@[main_result, folklore]
theorem fenchelDualValue_le {x : E} (hx : x ∈ s) (hAx : A x ∈ t) (u : StrongDual ℝ K) :
    fenchelDualValue f s g t A u ≤ ((f x + g (A x) : ℝ) : EReal) := by
  have hF := apply_sub_le_fenchelConjugateOn (f := f) (u := -(u.comp A)) hx
  have hG := apply_sub_le_fenchelConjugateOn (f := g) (u := u) hAx
  simp only [neg_apply, ContinuousLinearMap.comp_apply] at hF
  have hsum : ((-(f x + g (A x)) : ℝ) : EReal) ≤
      fenchelConjugateOn f s (-(u.comp A)) + fenchelConjugateOn g t u := by
    calc
      ((-(f x + g (A x)) : ℝ) : EReal) =
          ((-u (A x) - f x : ℝ) : EReal) + ((u (A x) - g (A x) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
      _ ≤ _ := add_le_add hF hG
  simpa only [fenchelDualValue, ← EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hsum

/-- Every dual value is bounded by the primal infimum, including infinite primal values. -/
theorem fenchelDualValue_le_primal (u : StrongDual ℝ K) :
    fenchelDualValue f s g t A u ≤ fenchelPrimalValue f s g t A :=
  le_iInf fun _ ↦ le_iInf fun hx ↦ le_iInf fun hAx ↦ fenchelDualValue_le hx hAx u

/-- **Fenchel–Rockafellar dual attainment.** The dual attains the primal infimum under a local
finite upper bound on the second term around a feasible image point. This differs from
[schilly2026d] by using continuous dual functionals on arbitrary real normed spaces, without
completeness, and real-valued effective-domain objectives. No primal minimizer is assumed. -/
@[main_result, cite schilly2026d (relation := adapted)]
theorem exists_fenchelDualValue_eq_primal (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (A : E →L[ℝ] K) {x₀ : E} (hx₀ : x₀ ∈ s) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M) :
    ∃ u : StrongDual ℝ K, fenchelDualValue f s g t A u = fenchelPrimalValue f s g t A := by
  let P := fenchelPrimalValue f s g t A
  rcases eq_bot_or_bot_lt P with hbot | hbot
  · refine ⟨0, le_antisymm (fenchelDualValue_le_primal 0) ?_⟩
    change P ≤ _
    rw [hbot]
    exact bot_le
  have htop : P < ⊤ :=
    (fenchelPrimalValue_le hx₀ hM.self_of_nhds.1).trans_lt (EReal.coe_lt_top _)
  obtain ⟨c, hcP⟩ : ∃ c : ℝ, P = c :=
    ⟨P.toReal, (EReal.coe_toReal htop.ne hbot.ne').symm⟩
  have hc : ∀ y ∈ s, A y ∈ t → c ≤ f y + g (A y) :=
    coe_le_fenchelPrimalValue_iff.mp (hcP ▸ le_refl P)
  obtain ⟨u, β, hgminor, hfminor⟩ := exists_affine_sandwich hf hg A hx₀ hM hc
  refine ⟨u, le_antisymm (fenchelDualValue_le_primal u) ?_⟩
  have hF : fenchelConjugateOn f s (-(u.comp A)) ≤ ((β - c : ℝ) : EReal) := by
    apply fenchelConjugateOn_le_coe_iff.mpr
    intro y hy
    simp only [neg_apply, ContinuousLinearMap.comp_apply]
    linarith [hfminor y hy]
  have hG : fenchelConjugateOn g t u ≤ ((-β : ℝ) : EReal) := by
    apply fenchelConjugateOn_le_coe_iff.mpr
    intro z hz
    linarith [hgminor z hz]
  have hsum := add_le_add hF hG
  rw [← EReal.coe_add, show β - c + -β = -c by ring] at hsum
  have hneg := EReal.neg_le_neg_iff.mpr hsum
  rw [← EReal.coe_neg, neg_neg] at hneg
  change P ≤ _
  rw [hcP]
  exact hneg

/-- The usual continuity qualification supplies the explicit local finite upper bound:
the second objective is continuous at an interior effective-domain image of a feasible point. -/
@[main_result, folklore]
theorem exists_fenchelDualValue_eq_primal_of_continuousAt
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g) (A : E →L[ℝ] K) {x₀ : E}
    (hx₀ : x₀ ∈ s) (hAx₀ : A x₀ ∈ interior t) (hgc : ContinuousAt g (A x₀)) :
    ∃ u : StrongDual ℝ K, fenchelDualValue f s g t A u = fenchelPrimalValue f s g t A := by
  have hdom : ∀ᶠ z in 𝓝 (A x₀), z ∈ t := mem_interior_iff_mem_nhds.mp hAx₀
  have hbound : ∀ᶠ z in 𝓝 (A x₀), g z ≤ g (A x₀) + 1 :=
    (hgc.tendsto.eventually (gt_mem_nhds (lt_add_one (g (A x₀))))).mono fun _ h ↦ h.le
  exact exists_fenchelDualValue_eq_primal hf hg A hx₀ (hdom.and hbound)

/-- The dual supremum equals the primal infimum under the same qualification. -/
@[main_result, folklore]
theorem iSup_fenchelDualValue_eq_primal (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (A : E →L[ℝ] K) {x₀ : E} (hx₀ : x₀ ∈ s) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M) :
    ⨆ u : StrongDual ℝ K, fenchelDualValue f s g t A u = fenchelPrimalValue f s g t A := by
  obtain ⟨u, hu⟩ := exists_fenchelDualValue_eq_primal hf hg A hx₀ hM
  exact le_antisymm (iSup_le fenchelDualValue_le_primal)
    (hu ▸ le_iSup (fenchelDualValue f s g t A) u)

/-- **Constructed multiplier optimality condition.** A feasible point minimizes the convex
composite sum exactly when one continuous dual multiplier supplies both subgradient
inequalities. This differs from [schilly2026d] by using arbitrary real normed spaces and
the continuous dual, without completeness or lower semicontinuity assumptions. -/
@[main_result, cite schilly2026d (relation := adapted)]
theorem isMinOn_add_comp_iff_exists_dual (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (A : E →L[ℝ] K) {x₀ : E} (hx₀ : x₀ ∈ s) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), z ∈ t ∧ g z ≤ M) {x : E} (hx : x ∈ s) (hAx : A x ∈ t) :
    IsMinOn (fun y ↦ f y + g (A y)) (s ∩ A ⁻¹' t) x ↔
      ∃ u : StrongDual ℝ K, (∀ y ∈ s, f x - u (A (y - x)) ≤ f y) ∧
        ∀ z ∈ t, g (A x) + u (z - A x) ≤ g z := by
  constructor
  · intro hmin
    have hc : ∀ y ∈ s, A y ∈ t → f x + g (A x) ≤ f y + g (A y) :=
      fun y hy hAy ↦ hmin ⟨hy, hAy⟩
    obtain ⟨u, β, hgminor, hfminor⟩ := exists_affine_sandwich hf hg A hx₀ hM hc
    have hβ : β + u (A x) = g (A x) := by
      linarith [hfminor x hx, hgminor (A x) hAx]
    refine ⟨u, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [map_sub]
      linarith [hfminor y hy]
    · rw [map_sub]
      linarith [hgminor z hz]
  · rintro ⟨u, hfsub, hgsub⟩ y ⟨hy, hAy⟩
    change f x + g (A x) ≤ f y + g (A y)
    have h1 := hfsub y hy
    have h2 := hgsub (A y) hAy
    simp only [map_sub] at h1 h2
    linarith

end OptimizationDynamics.ConvexDuality
