/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.ForMathlib.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance

/-!
# Existence of continuous variational inequalities

On a nonempty compact convex domain in a finite-dimensional real normed space, every
continuous dual-valued field has a Stampacchia solution. Kakutani applies to the correspondence
of minimizers of the continuous linear functional at each point. Monotonicity is not required.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous variational inequality on a nonempty compact convex finite-dimensional domain
has a solution. The proof uses the Kakutani theorem of [harfe2026] on linear minimizers. -/
@[main_result, folklore]
theorem exists_isVISolution_of_continuousOn {s : Set E} (hconv : Convex ℝ s)
    (hcomp : IsCompact s) (hne : s.Nonempty) {F : E → StrongDual ℝ E}
    (hf : ContinuousOn F s) : ∃ x, IsVISolution F s x := by
  let R : E → Set E := fun x ↦ {y | y ∈ s ∧ ∀ z ∈ s, F x y ≤ F x z}
  have hgraph : IsClosed {p : s × E | p.2 ∈ R p.1} := by
    change IsClosed {p : s × E | p.2 ∈ s ∧ ∀ z ∈ s, F p.1 p.2 ≤ F p.1 z}
    apply (hcomp.isClosed.preimage continuous_snd).inter
    change IsClosed {p : s × E | ∀ z ∈ s, F p.1 p.2 ≤ F p.1 z}
    simp only [ofPred_forall]
    exact isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hf.domRestrict.comp continuous_fst).clm_apply continuous_snd)
        ((hf.domRestrict.comp continuous_fst).clm_apply continuous_const)
  have hvalues : ∀ x ∈ s, Convex ℝ (R x) := by
    intro x _ y hy z hz a b ha hb hab
    refine ⟨hconv hy.1 hz.1 ha hb hab, fun w hw ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      a * F x y + b * F x z ≤ a * F x w + b * F x w :=
        add_le_add (mul_le_mul_of_nonneg_left (hy.2 w hw) ha)
          (mul_le_mul_of_nonneg_left (hz.2 w hw) hb)
      _ = F x w := by rw [← add_mul, hab, one_mul]
  have hnonempty : ∀ x ∈ s, (R x).Nonempty := by
    intro x _
    obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn hne (F x).continuous.continuousOn
    exact ⟨y, hy, hmin⟩
  obtain ⟨x, hx, hRx⟩ := kakutani_fixedPoint hconv hcomp hne hgraph
    (fun _ _ _ hy ↦ hy.1) hvalues hnonempty
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  rw [map_sub]
  exact sub_nonneg.mpr (hRx.2 y hy)

end OptimizationDynamics.VI
