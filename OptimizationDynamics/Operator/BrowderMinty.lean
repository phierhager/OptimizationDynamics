/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.SetValued
import OptimizationDynamics.Operator.Minty
import Mathlib.Analysis.InnerProductSpace.Dual
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.VI.CoerciveExistence
import OptimizationDynamics.VI.StrongMonotone

/-!
# Browder–Minty surjectivity and nonlinear inverses

Monotone hemicontinuous coercive fields on a reflexive real normed space are onto the
continuous dual. The proof solves the unconstrained VI at each dual load, using KKM and
weak compactness. Positive strong monotonicity supplies coercivity and uniqueness, giving
a constructed globally Lipschitz inverse without a global Lipschitz bound on the field.

The modern predicate formulation is adapted from the classical monotonicity method of
[minty1963]. The exact formal assumptions are stated in each theorem.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsReflexive ℝ E]
  {F : E → StrongDual ℝ E} {μ : ℝ}

/-- **Browder–Minty surjectivity** in a reflexive real normed space. This differs from
[minty1963] in presentation: scalar segment hemicontinuity and normalized radial pairing
coercivity are explicit predicates, and an unconstrained VI constructs the preimage of every
dual load. The proof uses the existing weak compactness and KKM results. -/
@[main_result, cite minty1963 (relation := adapted)]
theorem browder_minty_surjective (hm : IsMonotoneOn F univ)
    (hh : VI.IsHemicontinuousOn F univ) (hco : VI.IsPairingCoerciveOn F univ 0) :
    Function.Surjective F := by
  intro p
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_pairingCoercive_reflexive
    convex_univ isClosed_univ (mem_univ (0 : E)) (hm.sub_const p) (hh.sub_const p)
    (hco.sub_const p)
  exact ⟨x, sub_eq_zero.mp (VI.isVISolution_univ_iff.mp hx)⟩

/-- A positively strongly monotone hemicontinuous field on a reflexive real normed space is
onto the continuous dual. The field need not be globally Lipschitz. -/
@[main_result, folklore]
theorem stronglyMonotone_surjective (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F univ)
    (hh : VI.IsHemicontinuousOn F univ) : Function.Surjective F :=
  browder_minty_surjective (hF.isMonotoneOn hμ.le) hh
    (hF.isPairingCoerciveOn hμ (mem_univ _))

/-- A positively strongly monotone hemicontinuous field has an actual two-sided inverse with
Lipschitz constant the reciprocal of its monotonicity modulus. The ambient space may be any
reflexive real normed space, and the original field needs no global Lipschitz bound. -/
@[main_result, folklore]
theorem exists_lipschitz_inverse_of_isStronglyMonotoneOn (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F univ) (hh : VI.IsHemicontinuousOn F univ) :
    ∃ g : StrongDual ℝ E → E, Function.LeftInverse g F ∧ Function.RightInverse g F ∧
      LipschitzWith (Real.toNNReal μ⁻¹) g := by
  obtain ⟨g, hg, hlip⟩ := VI.exists_lipschitz_solutionMap convex_univ isClosed_univ
    univ_nonempty hμ hF hh
  refine ⟨g, fun x ↦ ?_, fun p ↦ sub_eq_zero.mp (VI.isVISolution_univ_iff.mp (hg p)), hlip⟩
  have hx : VI.IsVISolution (fun y ↦ F y - F x) univ x :=
    ⟨mem_univ x, fun y _ ↦ by simp⟩
  exact (hg (F x)).eq_of_isStronglyMonotoneOn hμ (hF.sub_const (F x)) hx

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H → H}

/-- Every everywhere-defined monotone hemicontinuous map on a real Hilbert space has a maximal
monotone graph. No global Lipschitz bound is required: `Id + T` is positively strongly monotone,
so Browder–Minty supplies its full range. -/
@[main_result, folklore]
theorem SetValuedOperator.isMaximallyMonotone_of_hemicontinuous
    (hm : (SetValuedOperator.ofFunction T).IsMonotone)
    (hh : VI.IsHemicontinuousOn (fun x ↦ innerSL ℝ (T x)) univ) :
    (SetValuedOperator.ofFunction T).IsMaximallyMonotone := by
  have hstrong : IsStronglyMonotoneOn 1 (fun x ↦ innerSL ℝ (x + T x)) univ := by
    rw [isStronglyMonotoneOn_innerSL_iff]
    intro x _ y _
    have hmono := hm (mem_singleton (T x)) (mem_singleton (T y))
    rw [show x + T x - (y + T y) = (x - y) + (T x - T y) by abel,
      inner_add_left, real_inner_self_eq_norm_sq, one_mul]
    exact le_add_of_nonneg_right hmono
  have hhemi : VI.IsHemicontinuousOn (fun x ↦ innerSL ℝ (x + T x)) univ := by
    intro x _ y _
    have hid : ContinuousWithinAt (fun t : ℝ ↦ inner ℝ (x + t • (y - x)) (y - x))
        (Ioc 0 1) 0 := by fun_prop
    have hT := hh (mem_univ x) (mem_univ y)
    change ContinuousWithinAt (fun t : ℝ ↦ inner ℝ
      ((x + t • (y - x)) + T (x + t • (y - x))) (y - x)) (Ioc 0 1) 0
    simp only [inner_add_left]
    convert! hid.add hT using 1
    ext t
    simp only [Pi.add_apply, inner_add_left, innerSL_apply_apply]
  apply (SetValuedOperator.isMaximallyMonotone_iff_iUnion_idAdd_eq_univ hm
    (by norm_num : (0 : ℝ) < 1)).mpr
  apply eq_univ_of_forall
  intro z
  obtain ⟨x, hx⟩ := stronglyMonotone_surjective (by norm_num : (0 : ℝ) < 1)
    hstrong hhemi (innerSL ℝ z)
  refine mem_iUnion.mpr ⟨x, T x, rfl, ?_⟩
  simpa only [one_smul] using (innerSL_inj.mp hx).symm

end Hilbert

end OptimizationDynamics
