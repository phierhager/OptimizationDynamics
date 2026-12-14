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
import OptimizationDynamics.Dynamics.Splitting.DouglasRachford

/-!
# Douglas–Rachford splitting

The fixed points of the exact Douglas–Rachford map project under its first resolvent
onto the zeros of the sum. The map is firmly nonexpansive, so its Picard iterates
converge weakly when a zero of the sum exists.
-/

public section

open Function Filter Set Topology

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : SetValuedOperator H} {JA JB : H → H} {γ : ℝ} {p : H}

/-- **Douglas–Rachford weak convergence.** For two monotone operators with everywhere-defined
resolvents and a common sum zero, the exact splitting iterates converge weakly to a fixed point.
The first resolvent of that limit solves the sum inclusion. This is the unrelaxed
auxiliary-iterate conclusion of the Hilbert-space splitting theorem in [bauschke2017]. -/
@[main_result, cite bauschke2017 "Douglas–Rachford splitting" (relation := specializes),
  convergence (problem := monotone) (algorithm := douglasRachford) (mode := lastIterate)]
theorem _root_.OptimizationDynamics.douglasRachford_weak_convergence [CompleteSpace H]
    (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB) (hγ : 0 < γ)
    (hzero : (A.add B).zeros.Nonempty) (x₀ : H) :
    ∃ x ∈ fixedPoints (douglasRachfordStep JA JB), JA x ∈ (A.add B).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (douglasRachfordIterate JA JB x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H x)) := by
  obtain ⟨p, hp⟩ := hzero
  obtain ⟨q, hq, _⟩ := exists_douglasRachford_eq_self_of_mem_zeros hA hB hJA hJB hγ hp
  have hT := firmlyNonexpansive_iff_isAveraged_half.mp
    (firmlyNonexpansive_douglasRachford hA hB hJA hJB hγ.le)
  obtain ⟨x, hx, hlim⟩ := hT.iterate_weak_convergence ⟨q, mem_fixedPoints_iff.mpr hq⟩ x₀
  exact ⟨x, hx, douglasRachford_shadow_mem_zeros hJA hJB hγ (mem_fixedPoints_iff.mp hx), hlim⟩

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Splitting.douglasRachford_iterate_tendsto_weak :=
  douglasRachford_weak_convergence

end OptimizationDynamics
