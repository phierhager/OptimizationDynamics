/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed coercive variational solutions

A bounded coercive bilinear form on a real Hilbert space gives a continuous linear
solution operator from the continuous dual. The form need not be symmetric. The
transpose form gives the adjoint solution, and a complete trial subspace gives an
actual Galerkin solution. These are abstract weak equations: Sobolev realizations,
trace operators, and identification with a particular differential operator are
separate hypotheses, not supplied by this module.

The construction reuses mathlib's `IsCoercive.continuousLinearEquivOfBilin` and
`InnerProductSpace.toDual`; no solution or inverse is assumed.
-/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)

/-- The actual Lax–Milgram solution map for the weak equation `a y v = ℓ v`. -/
def solutionOperator : StrongDual ℝ V →L[ℝ] V :=
  ha.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The constructed state satisfies the weak equation for every test vector. -/
@[main_result, folklore]
theorem solutionOperator_spec (ℓ : StrongDual ℝ V) (v : V) :
    a (solutionOperator a ha ℓ) v = ℓ v := by
  rw [← ha.continuousLinearEquivOfBilin_apply]
  simp [solutionOperator, toDual_symm_apply]

/-- A weak solution is equal to the constructed Lax–Milgram state. -/
theorem solutionOperator_unique {ℓ : StrongDual ℝ V} {y : V}
    (hy : ∀ v, a y v = ℓ v) : y = solutionOperator a ha ℓ := by
  apply ha.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [ha.continuousLinearEquivOfBilin_apply, ha.continuousLinearEquivOfBilin_apply,
    hy, solutionOperator_spec]

/-- A positive explicit coercivity bound controls the norm of the weak solution. -/
theorem solutionOperator_norm_le {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (ℓ : StrongDual ℝ V) :
    ‖solutionOperator a ha ℓ‖ ≤ ‖ℓ‖ / c := by
  set y := solutionOperator a ha ℓ
  have hbound : c * ‖y‖ * ‖y‖ ≤ ‖ℓ‖ * ‖y‖ :=
    (hco y).trans ((solutionOperator_spec a ha ℓ y).le.trans
      ((le_abs_self _).trans (ℓ.le_opNorm y)))
  apply (le_div_iff₀ hc).mpr
  by_cases hy : y = 0
  · simp [hy]
  · have hn := norm_pos_iff.mpr hy
    nlinarith only [hbound, hn]

/-- Load perturbations give a sharp inverse-coercivity stability bound. -/
@[main_result, folklore]
theorem solutionOperator_stability {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (ℓ r : StrongDual ℝ V) :
    ‖solutionOperator a ha ℓ - solutionOperator a ha r‖ ≤ ‖ℓ - r‖ / c := by
  rw [← map_sub]
  exact solutionOperator_norm_le a ha hc hco _

omit [CompleteSpace V] in
/-- Transposition preserves coercivity without requiring symmetry. -/
theorem isCoercive_flip (h : IsCoercive a) : IsCoercive a.flip := by
  obtain ⟨c, hc, hco⟩ := h
  exact ⟨c, hc, hco⟩

/-- The constructed adjoint is the weak solution for the transposed form. -/
def adjointSolutionOperator : StrongDual ℝ V →L[ℝ] V :=
  solutionOperator a.flip (isCoercive_flip a ha)

/-- The adjoint solves the transposed weak equation. -/
theorem adjointSolutionOperator_spec (r : StrongDual ℝ V) (v : V) :
    a v (adjointSolutionOperator a ha r) = r v :=
  solutionOperator_spec a.flip (isCoercive_flip a ha) r v

/-- Weak state and adjoint solutions satisfy the duality identity, including for
nonsymmetric forms. -/
@[main_result, folklore]
theorem solutionOperator_adjoint_pairing (ℓ r : StrongDual ℝ V) :
    ℓ (adjointSolutionOperator a ha r) = r (solutionOperator a ha ℓ) := by
  rw [← solutionOperator_spec a ha ℓ (adjointSolutionOperator a ha r),
    adjointSolutionOperator_spec]

end OptimizationDynamics.PDE.Elliptic
