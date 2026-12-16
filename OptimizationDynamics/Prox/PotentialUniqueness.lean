/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from the antiderivative uniqueness proof in ConvexAnalysis/CyclicMonotone.lean,
math-convex-analysis, commit 2b5509fe205cf49a95efe7923a92336dd9cae091
(see [schilly2026b]). Changes: existing real-valued effective-domain subdifferentials,
epigraph recovery in place of extended-real envelope limits, imports, namespaces,
Lean/mathlib v4.34.1, and provenance annotations.
-/

module

import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Prox.EnvelopeRecovery
import OptimizationDynamics.Prox.Existence

/-!
# Uniqueness of convex potentials from their subdifferentials

Subdifferential inclusion forces proper closed convex functions on a real Hilbert space to
have the same effective domain and to differ by a real constant there. Shared resolvents give
equal Moreau-envelope gradients; epigraph recovery handles the effective-domain boundaries.
The envelope-gradient argument is adapted from [schilly2026b].
-/

@[expose] public section

open Set

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f g : H → ℝ} {s t : Set H}

/-- **Uniqueness of the convex potential.** Subdifferential inclusion determines the effective
domain and the objective up to an additive constant. This differs from [rockafellar1970b],
Section 24, by allowing arbitrary real Hilbert spaces and using real-valued effective-domain
functions. The proof adapts [schilly2026b] using epigraph recovery instead of envelope
limits. Neither a shared proximal map nor an equality of effective domains is assumed. -/
@[main_result, cite rockafellar1970b "Section 24" (relation := adapted)]
theorem exists_eq_add_const_of_subdifferentialOn_subset (hf : ConvexOn ℝ s f)
    (hs : s.Nonempty) (hfclosed : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2})
    (hg : ConvexOn ℝ t g) (ht : t.Nonempty)
    (hgclosed : IsClosed {p : H × ℝ | p.1 ∈ t ∧ g p.1 ≤ p.2})
    (hsub : subdifferentialOn f s ≤ subdifferentialOn g t) :
    ∃ c : ℝ, s = t ∧ ∀ x ∈ s, f x = g x + c := by
  obtain ⟨p, hp⟩ := proximalPoints_nonempty hf hs hfclosed one_pos (z := 0)
  have hv : -p ∈ subdifferentialOn f s p := by
    have hres : p ∈ (subdifferentialOn f s).resolvent 1 0 := by
      rw [← proximalPoints_eq_resolvent_subdifferentialOn hf one_pos]
      exact hp
    simpa only [inv_one, one_smul, zero_sub] using
      (SetValuedOperator.mem_resolvent_iff one_ne_zero).mp hres
  let c := f p - g p
  have henv (γ : ℝ) (hγ : 0 < γ) (x : H) :
      moreauEnvelope γ f s x = moreauEnvelope γ g t x + c := by
    have hex (z : H) : ∃ a, a ∈ (subdifferentialOn f s).resolvent γ z := by
      rw [← proximalPoints_eq_resolvent_subdifferentialOn hf hγ]
      exact proximalPoints_nonempty hf hs hfclosed hγ
    choose J hJ using hex
    have hJF : (subdifferentialOn f s).IsResolvent γ J := hJ
    have hJG : (subdifferentialOn g t).IsResolvent γ J := by
      intro z
      apply (SetValuedOperator.mem_resolvent_iff hγ.ne').mpr
      exact hsub _ ((SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJF z))
    let D := fun y ↦ moreauEnvelope γ f s y - moreauEnvelope γ g t y
    have hD (y : H) : HasFDerivAt D (0 : H →L[ℝ] ℝ) y := by
      have h := (hasGradientAt_moreauEnvelope hf hγ hJF y).sub
        (hasGradientAt_moreauEnvelope hg hγ hJG y)
      rw [sub_self] at h
      exact h
    have hconst := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y ↦ (hD y).differentiableAt)
      (fun y ↦ (hD y).fderiv) x (p + γ • (-p))
    have hpz : J (p + γ • (-p)) = p := by
      apply (hJF.apply_eq_iff_residual_mem (isMonotone_subdifferentialOn f s) hγ).mpr
      simpa only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul] using hv
    have hDz : D (p + γ • (-p)) = c := by
      dsimp [D]
      rw [moreauEnvelope_eq_proximalObjective hf hγ hJF,
        moreauEnvelope_eq_proximalObjective hg hγ hJG, hpz]
      dsimp [proximalObjective, c]
      ring
    have h := hconst.trans hDz
    dsimp [D] at h
    linarith
  have hfg {x : H} (hx : x ∈ s) : x ∈ t ∧ g x ≤ f x - c := by
    apply (mem_epigraph_iff_forall_moreauEnvelope_le hg ht hgclosed).mpr
    intro γ hγ
    have h := (mem_epigraph_iff_forall_moreauEnvelope_le hf hs hfclosed).mp
      ⟨hx, le_rfl⟩ γ hγ
    linarith [henv γ hγ x]
  have hgf {x : H} (hx : x ∈ t) : x ∈ s ∧ f x ≤ g x + c := by
    apply (mem_epigraph_iff_forall_moreauEnvelope_le hf hs hfclosed).mpr
    intro γ hγ
    have h := (mem_epigraph_iff_forall_moreauEnvelope_le hg ht hgclosed).mp
      ⟨hx, le_rfl⟩ γ hγ
    linarith [henv γ hγ x]
  refine ⟨c, Subset.antisymm (fun _ hx ↦ (hfg hx).1) (fun _ hx ↦ (hgf hx).1),
    fun x hx ↦ ?_⟩
  linarith [(hfg hx).2, (hgf (hfg hx).1).2]

/-- Equal subdifferentials determine the effective domain and the objective up to a constant. -/
@[main_result, folklore]
theorem exists_eq_add_const_of_subdifferentialOn_eq (hf : ConvexOn ℝ s f)
    (hs : s.Nonempty) (hfclosed : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2})
    (hg : ConvexOn ℝ t g) (ht : t.Nonempty)
    (hgclosed : IsClosed {p : H × ℝ | p.1 ∈ t ∧ g p.1 ≤ p.2})
    (heq : subdifferentialOn f s = subdifferentialOn g t) :
    ∃ c : ℝ, s = t ∧ ∀ x ∈ s, f x = g x + c :=
  exists_eq_add_const_of_subdifferentialOn_subset hf hs hfclosed hg ht hgclosed heq.le

end OptimizationDynamics.Prox
