/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
public import OptimizationDynamics.ForMathlib.Analysis.Calculus.Clarke
import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Clarke gradients and the existing convex subdifferential

For a globally convex real function continuous at the base point, the dual Clarke gradient
agrees with the library's Hilbert-space subdifferential graph through `innerSL`. This bridge
retains the existing effective-domain operator and its resolvent/proximity interfaces.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {x v : H}

/-- **Clarke–convex subdifferential agreement.** The existing full-domain Hilbert-space
subdifferential graph is the preimage of the dual Clarke generalized gradient under `innerSL`.
Only convexity and continuity at the base point are assumed, without completeness. -/
@[main_result, folklore]
theorem mem_subdifferentialOn_univ_iff_mem_clarkeSubdiff (hf : ConvexOn ℝ univ f)
    (hcont : ContinuousAt f x) :
    v ∈ subdifferentialOn f univ x ↔ innerSL ℝ v ∈ VariationalAnalysis.clarkeSubdiff f x := by
  rw [VariationalAnalysis.mem_clarkeSubdiff_iff_of_convexOn hf hcont]
  simp only [subdifferentialOn, mem_ofPred_eq, mem_univ, true_and, forall_true_left,
    innerSL_apply_apply]

end OptimizationDynamics.Prox
