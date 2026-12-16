/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Variational
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed Galerkin solutions and Céa's estimate

Restricting a coercive bounded form to a complete linear trial space constructs
the Galerkin solution by the same Lax–Milgram operator. Orthogonality gives a
best-approximation estimate with constant `‖a‖ / c`, without symmetry, finite
dimension, nested spaces, or an assumed discrete solution. A conforming finite
element application must separately establish its Sobolev and approximation data.
-/

@[expose] public section

noncomputable section

namespace OptimizationDynamics.PDE.Elliptic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (W : Submodule ℝ V)

/-- Restriction of a bounded bilinear form to a linear trial subspace. -/
def restrictedForm : W →L[ℝ] W →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL).comp (a.comp W.subtypeL)

/-- The restricted form evaluates by the original weak form. -/
theorem restrictedForm_apply (u v : W) : restrictedForm a W u v = a u v := rfl

include ha in
/-- The original coercivity constant remains valid on every trial subspace. -/
theorem isCoercive_restrictedForm : IsCoercive (restrictedForm a W) := by
  obtain ⟨c, hc, hco⟩ := ha
  exact ⟨c, hc, fun v ↦ hco v⟩

variable [CompleteSpace W]

/-- The actual Galerkin solution map, with values in the trial subspace. -/
def galerkinSolutionOperator : StrongDual ℝ V →L[ℝ] W :=
  (solutionOperator (restrictedForm a W) (isCoercive_restrictedForm a ha W)).comp
    ((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL)

/-- The constructed Galerkin solution satisfies the weak equation on every
trial test vector. -/
@[main_result, folklore]
theorem galerkinSolutionOperator_spec (ℓ : StrongDual ℝ V) (w : W) :
    a (galerkinSolutionOperator a ha W ℓ) w = ℓ w :=
  solutionOperator_spec (restrictedForm a W) (isCoercive_restrictedForm a ha W)
    (ℓ.comp W.subtypeL) w

/-- The actual Galerkin solution has the same inverse-coercivity load bound on
every complete trial subspace. The constant is independent of the trial space. -/
theorem galerkinSolutionOperator_norm_le {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (ℓ : StrongDual ℝ V) :
    ‖galerkinSolutionOperator a ha W ℓ‖ ≤ ‖ℓ‖ / c := by
  have hload : ‖ℓ.comp W.subtypeL‖ ≤ ‖ℓ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun w ↦ ℓ.le_opNorm (w : V))
  have hy : ‖galerkinSolutionOperator a ha W ℓ‖ ≤ ‖ℓ.comp W.subtypeL‖ / c :=
    solutionOperator_norm_le (restrictedForm a W) (isCoercive_restrictedForm a ha W) hc
      (fun w ↦ hco w) _
  exact hy.trans (div_le_div_of_nonneg_right hload hc.le)

variable [CompleteSpace V]

/-- The continuous error is orthogonal to the trial space in the weak form. -/
theorem galerkin_orthogonality (ℓ : StrongDual ℝ V) (w : W) :
    a (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha W ℓ : V)) w = 0 := by
  rw [map_sub, sub_apply, solutionOperator_spec,
    galerkinSolutionOperator_spec, sub_self]

/-- Céa's estimate for the actual continuous and discrete weak solutions of a
possibly nonsymmetric coercive form. The constant is independent of the trial space. -/
@[main_result, folklore]
theorem galerkin_error_le {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (ℓ : StrongDual ℝ V) (w : W) :
    ‖solutionOperator a ha ℓ - (galerkinSolutionOperator a ha W ℓ : V)‖ ≤
      (‖a‖ / c) * ‖solutionOperator a ha ℓ - (w : V)‖ := by
  set y := solutionOperator a ha ℓ
  set yh := galerkinSolutionOperator a ha W ℓ
  set e := y - (yh : V)
  have ho : a e ((w : V) - (yh : V)) = 0 :=
    galerkin_orthogonality a ha W ℓ (w - yh)
  have heq : a e e = a e (y - (w : V)) := by
    have hsplit : e = (y - (w : V)) + ((w : V) - (yh : V)) := by dsimp [e]; abel
    calc
      a e e = a e ((y - (w : V)) + ((w : V) - (yh : V))) := congrArg (a e) hsplit
      _ = a e (y - (w : V)) := by rw [map_add, ho, add_zero]
  have hb : c * ‖e‖ * ‖e‖ ≤ ‖a‖ * ‖e‖ * ‖y - (w : V)‖ :=
    (hco e).trans (heq.le.trans ((le_abs_self _).trans (a.le_opNorm₂ e _)))
  change ‖e‖ ≤ (‖a‖ / c) * ‖y - (w : V)‖
  by_cases he : e = 0
  · simp only [he, norm_zero]
    positivity
  · have hn := norm_pos_iff.mpr he
    have hcancel : c * ‖e‖ ≤ ‖a‖ * ‖y - (w : V)‖ := by nlinarith only [hb, hn]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [hcancel]

end OptimizationDynamics.PDE.Elliptic
