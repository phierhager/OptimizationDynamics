/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module


public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Convergence.FixedPoint.KrasnoselskiiMann
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Dynamics.Splitting.DavisYin

/-!
# Exact Davis–Yin splitting

The three-operator map is averaged for a positive step smaller than twice the
cocoercivity constant. Its fixed-point shadows are exactly the zeros of the sum.
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : SetValuedOperator H} {JA JB C : H → H} {γ β : ℝ}

/-- **Davis–Yin weak convergence.** The exact splitting iterates converge weakly
to a fixed point when the sum has a zero. The second resolvent of that limit
solves the three-operator inclusion. This is the unrelaxed auxiliary-iterate
part of the convergence theorem of [davis2017]. -/
@[main_result, cite davis2017 "Weak convergence of the auxiliary iterates"
    (relation := specializes),
  convergence (problem := cocoercive) (algorithm := davisYin) (mode := lastIterate)]
theorem _root_.OptimizationDynamics.davisYin_weak_convergence [CompleteSpace H]
    (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hC : IsCocoerciveOn β (fun x ↦ innerSL ℝ (C x)) univ) (hγ : 0 < γ) (hstep : γ < 2 * β)
    (hzero : ((A.add B).add (SetValuedOperator.ofFunction C)).zeros.Nonempty) (x₀ : H) :
    ∃ x ∈ fixedPoints (davisYinStep γ JA JB C),
      JB x ∈ ((A.add B).add (SetValuedOperator.ofFunction C)).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (davisYinIterate γ JA JB C x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H x)) := by
  obtain ⟨p, hp⟩ := hzero
  obtain ⟨q, hq, _⟩ := exists_davisYin_eq_self_of_mem_zeros hA hB hJA hJB hγ hp
  have hT := isAveraged_davisYin hA hB hJA hJB hC hγ hstep
  obtain ⟨x, hx, hlim⟩ := hT.iterate_weak_convergence ⟨q, hq⟩ x₀
  exact ⟨x, hx, davisYin_shadow_mem_zeros hJA hJB hγ (mem_fixedPoints_iff.mp hx), hlim⟩

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Splitting.davisYin_iterate_tendsto_weak := davisYin_weak_convergence

end OptimizationDynamics
