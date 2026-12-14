/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Variational inequalities

For an operator `F : E → StrongDual ℝ E` and a set `s ⊆ E`, the *(Stampacchia) variational
inequality* asks for `x ∈ s` with `0 ≤ F x (y - x)` for all `y ∈ s`; the *Minty variational
inequality* asks for `x ∈ s` with `0 ≤ F y (y - x)` for all `y ∈ s`.

## Main definitions

* `IsVISolution F s x`: `x` solves the Stampacchia variational inequality of `F` on `s`.
* `IsMintySolution F s x`: `x` solves the Minty variational inequality of `F` on `s`.
* `IsHemicontinuousOn F s`: `t ↦ F (x + t • (y - x)) (y - x)` is right-continuous at `0` along
  segments of `s`.
* `IsApproxVISolution ε F s x`: `x ∈ s` and `-ε ≤ F x (y - x)` for all `y ∈ s`.

## Main results

* `IsVISolution.isMintySolution`: for monotone `F`, VI solutions are Minty solutions.
* `IsMintySolution.isVISolution` (*Minty's lemma*): on a convex set, for hemicontinuous `F`,
  Minty solutions are VI solutions.
* `isMintySolution_iff_isWeakMintySolution_zero`: Minty solutions are the weak Minty solutions
  with parameter `0`.

## References

* [kinderlehrer2000] for variational inequalities.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` solves the *(Stampacchia) variational inequality* of `F` on `s`: `x ∈ s` and
`0 ≤ F x (y - x)` for all `y ∈ s`. -/
def IsVISolution (F : E → StrongDual ℝ E) (s : Set E) (x : E) : Prop :=
  x ∈ s ∧ ∀ ⦃y⦄, y ∈ s → 0 ≤ F x (y - x)

/-- `x` solves the *Minty variational inequality* of `F` on `s`: `x ∈ s` and
`0 ≤ F y (y - x)` for all `y ∈ s`. -/
def IsMintySolution (F : E → StrongDual ℝ E) (s : Set E) (x : E) : Prop :=
  x ∈ s ∧ ∀ ⦃y⦄, y ∈ s → 0 ≤ F y (y - x)

/-- `x` is an *`ε`-approximate solution* of the variational inequality of `F` on `s`: `x ∈ s` and
`-ε ≤ F x (y - x)` for all `y ∈ s`. -/
def IsApproxVISolution (ε : ℝ) (F : E → StrongDual ℝ E) (s : Set E) (x : E) : Prop :=
  x ∈ s ∧ ∀ ⦃y⦄, y ∈ s → -ε ≤ F x (y - x)

/-- `F` is *hemicontinuous* on `s`: for `x y ∈ s`, the map `t ↦ F (x + t • (y - x)) (y - x)` is
continuous at `0` from the right within `(0, 1]`. This holds if `F` is continuous on a convex `s`
(`ContinuousOn.isHemicontinuousOn`). -/
def IsHemicontinuousOn (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
    ContinuousWithinAt (fun t : ℝ ↦ F (x + t • (y - x)) (y - x)) (Ioc 0 1) 0

variable {F : E → StrongDual ℝ E} {s : Set E} {x : E} {ε ε' ρ : ℝ}

theorem IsVISolution.mem (h : IsVISolution F s x) : x ∈ s := h.1

theorem IsMintySolution.mem (h : IsMintySolution F s x) : x ∈ s := h.1

/-- For a monotone operator, every solution of the variational inequality is a Minty solution. -/
theorem IsVISolution.isMintySolution (hF : IsMonotoneOn F s) (h : IsVISolution F s x) :
    IsMintySolution F s x := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  have hm := hF hy h.1
  have hv := h.2 hy
  simp only [sub_apply] at hm
  linarith

/-- Minty solutions are exactly the weak Minty solutions with parameter `0`. -/
theorem isMintySolution_iff_isWeakMintySolution_zero :
    IsMintySolution F s x ↔ IsWeakMintySolution 0 F s x := by
  simp [IsMintySolution, IsWeakMintySolution]

/-- A continuous operator on a convex set is hemicontinuous there. -/
theorem _root_.ContinuousOn.isHemicontinuousOn (hs : Convex ℝ s) (hF : ContinuousOn F s) :
    IsHemicontinuousOn F s := by
  intro x hx y hy
  have hseg : MapsTo (fun t : ℝ ↦ x + t • (y - x)) (Icc 0 1) s := fun t ht ↦
    hs.add_smul_sub_mem hx hy ht
  have hpath : ContinuousOn (fun t : ℝ ↦ F (x + t • (y - x))) (Icc 0 1) :=
    hF.comp (by fun_prop) hseg
  have h0 : ContinuousWithinAt (fun t : ℝ ↦ F (x + t • (y - x)) (y - x)) (Icc 0 1) 0 :=
    ((hpath 0 ⟨le_rfl, zero_le_one⟩).clm_apply continuousWithinAt_const)
  exact h0.mono Ioc_subset_Icc_self

/-- **Minty's lemma.** On a convex set, every Minty solution of a hemicontinuous operator solves
the variational inequality. The proof uses continuity along each feasible segment, which
suffices for this direction. See [kinderlehrer2000] for the classical treatment of variational
inequalities. -/
@[main_result, cite kinderlehrer2000 (relation := generalizes)]
theorem IsMintySolution.isVISolution (hs : Convex ℝ s) (hF : IsHemicontinuousOn F s)
    (h : IsMintySolution F s x) : IsVISolution F s x := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  set g : ℝ → ℝ := fun t ↦ F (x + t • (y - x)) (y - x) with hg
  have hlim : Tendsto g (𝓝[Ioc 0 1] 0) (𝓝 (F x (y - x))) := by
    simpa [hg] using (hF h.1 hy).tendsto
  have hne : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have hmem : x + t • (y - x) ∈ s := hs.add_smul_sub_mem h.1 hy ⟨ht.1.le, ht.2⟩
  have hm : 0 ≤ t * g t := by
    have := h.2 hmem
    rwa [add_sub_cancel_left, map_smul, smul_eq_mul] at this
  exact nonneg_of_mul_nonneg_right hm ht.1

/-- **Minty's lemma** ([kinderlehrer2000]). On a convex set, for a monotone
hemicontinuous operator, the solutions of the variational inequality are exactly the Minty
solutions. -/
@[main_result, cite kinderlehrer2000 (relation := generalizes)]
theorem isVISolution_iff_isMintySolution (hs : Convex ℝ s) (hmono : IsMonotoneOn F s)
    (hF : IsHemicontinuousOn F s) : IsVISolution F s x ↔ IsMintySolution F s x :=
  ⟨IsVISolution.isMintySolution hmono, IsMintySolution.isVISolution hs hF⟩

/-! ### Approximate solutions -/

theorem IsApproxVISolution.mono (h : IsApproxVISolution ε F s x) (hε : ε ≤ ε') :
    IsApproxVISolution ε' F s x :=
  ⟨h.1, fun _ hy ↦ (neg_le_neg hε).trans (h.2 hy)⟩

theorem IsVISolution.isApproxVISolution (h : IsVISolution F s x) (hε : 0 ≤ ε) :
    IsApproxVISolution ε F s x :=
  ⟨h.1, fun _ hy ↦ (neg_nonpos.mpr hε).trans (h.2 hy)⟩

theorem isApproxVISolution_zero_iff : IsApproxVISolution 0 F s x ↔ IsVISolution F s x := by
  simp [IsApproxVISolution, IsVISolution]

/-- A point that is an `ε`-approximate solution for every `ε > 0` is a solution. -/
theorem isVISolution_of_forall_isApproxVISolution
    (h : ∀ ε > 0, IsApproxVISolution ε F s x) (hx : x ∈ s) : IsVISolution F s x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  by_contra hneg
  have := (h (-(F x (y - x)) / 2) (by linarith)).2 hy
  linarith

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (IsVISolution IsMintySolution IsApproxVISolution IsHemicontinuousOn
  isMintySolution_iff_isWeakMintySolution_zero isVISolution_iff_isMintySolution
  isApproxVISolution_zero_iff isVISolution_of_forall_isApproxVISolution)

namespace IsVISolution
export VI.IsVISolution (mem isMintySolution isApproxVISolution)
end IsVISolution

namespace IsMintySolution
export VI.IsMintySolution (mem isVISolution)
end IsMintySolution

namespace IsApproxVISolution
export VI.IsApproxVISolution (mono)
end IsApproxVISolution

alias mintyLemma := OptimizationDynamics.VI.IsMintySolution.isVISolution

alias mintyLemma_iff := OptimizationDynamics.VI.isVISolution_iff_isMintySolution

end OptimizationDynamics
