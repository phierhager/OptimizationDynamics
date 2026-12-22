/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import OptimizationDynamics.Meta.Provenance

/-!
# Regular and limiting subgradients and the existing effective-domain graph

The existing objective representation is real-valued on its effective domain and infinite
outside. Its Hilbert-space convex subdifferential is exactly the regular and norm-limiting
subdifferential through `innerSL`, including empty values outside the domain. No closedness,
continuity,
completeness, or nonempty-domain hypothesis is required.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {s : Set H} {x v : H}

open Classical in
/-- **Regular–convex subdifferential agreement.** For a convex real objective on any convex
effective domain, the existing Hilbert subdifferential graph agrees with regular gradients
of its extended-real representation. Domain membership is enforced rather than discarded. -/
@[main_result, folklore]
theorem mem_subdifferentialOn_iff_mem_frechetSubdiff (hf : ConvexOn ℝ s f) :
    v ∈ subdifferentialOn f s x ↔ innerSL ℝ v ∈ VariationalAnalysis.frechetSubdiff
      (fun y ↦ if y ∈ s then (f y : EReal) else ⊤) x := by
  have hepi : {p : H × ℝ | (if p.1 ∈ s then (f p.1 : EReal) else ⊤) ≤ (p.2 : EReal)} =
      {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} := by
    ext p
    by_cases hp : p.1 ∈ s <;> simp [hp]
  have hc : Convex ℝ
      {p : H × ℝ | (if p.1 ∈ s then (f p.1 : EReal) else ⊤) ≤ (p.2 : EReal)} :=
    hepi.symm ▸ hf.convex_epigraph
  rw [VariationalAnalysis.mem_frechetSubdiff_iff_of_convex_epigraph hc]
  by_cases hx : x ∈ s
  · simp only [hx, ↓reduceIte, EReal.coe_ne_bot, EReal.coe_ne_top, ne_eq,
      not_false_eq_true, true_and, EReal.toReal_coe]
    change (x ∈ s ∧ ∀ y ∈ s, f x + ⟪v, y - x⟫_ℝ ≤ f y) ↔ _
    constructor
    · intro hv y
      by_cases hy : y ∈ s
      · simpa only [hy, ↓reduceIte, innerSL_apply_apply, EReal.coe_le_coe_iff] using hv.2 y hy
      · simp only [hy, ↓reduceIte, le_top]
    · intro hv
      refine ⟨hx, fun y hy ↦ ?_⟩
      simpa only [hy, ↓reduceIte, innerSL_apply_apply, EReal.coe_le_coe_iff] using hv y
  · simp [hx, subdifferentialOn]

open Classical in
/-- **Limiting–convex subdifferential agreement.** The existing Hilbert convex graph also
agrees with norm-limiting subgradients of the effective-domain objective, including empty
values outside the domain. No lower semicontinuity or domain closedness is required. -/
@[main_result, folklore]
theorem mem_subdifferentialOn_iff_mem_limitingSubdiff (hf : ConvexOn ℝ s f) :
    v ∈ subdifferentialOn f s x ↔ innerSL ℝ v ∈ VariationalAnalysis.limitingSubdiff
      (fun y ↦ if y ∈ s then (f y : EReal) else ⊤) x := by
  have hepi : {p : H × ℝ | (if p.1 ∈ s then (f p.1 : EReal) else ⊤) ≤ (p.2 : EReal)} =
      {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} := by
    ext p
    by_cases hp : p.1 ∈ s <;> simp [hp]
  rw [VariationalAnalysis.limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph
    (hepi.symm ▸ hf.convex_epigraph)]
  exact mem_subdifferentialOn_iff_mem_frechetSubdiff hf

end OptimizationDynamics.Prox
