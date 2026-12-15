/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The probability simplex and its relative interior

The *probability simplex* on a finite type `ι` is the set `Δ(ι)` of vectors `x : ι → ℝ` with
nonnegative coordinates summing to `1`; its relative interior is the *positive simplex* `Δ⁺(ι)` of
vectors with strictly positive coordinates summing to `1`. Mixed strategies of finite games,
multiplicative weights iterates and softmax outputs live in these sets.

## Main definitions

* `simplex ι`: the probability simplex `Δ(ι)`.
* `positiveSimplex ι`: the strictly positive probability vectors `Δ⁺(ι)`.
* `simplexBarycenter ι`: the uniform distribution `(1/|ι|, …, 1/|ι|)`.

## Main results

* `simplex_eq_range_weights`: `Δ(ι)` is the image of mathlib's abstract simplex
  `Convexity.StdSimplex ℝ ι`.
* `convex_simplex`, `isCompact_simplex`, `convex_positiveSimplex`: elementary geometry.
* `sum_mul_sub_eq_zero_of_forall_eq`: a constant vector annihilates every displacement inside the
  affine hull `{∑ i, xᵢ = 1}`.

## Implementation notes

mathlib's set `stdSimplex ℝ ι` with the same definition is deprecated (since 2026-08-29) in
favour of the structure `Convexity.StdSimplex`, whose elements are finitely supported functions.
Optimization on the simplex needs the subset of `ι → ℝ`, so it is defined here;
`simplex_eq_range_weights` connects both.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics

variable (ι : Type*) [Fintype ι]

/-- The *probability simplex* `Δ(ι) = {x | (∀ i, 0 ≤ xᵢ) ∧ ∑ i, xᵢ = 1}`. -/
def simplex : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The *positive simplex* `Δ⁺(ι) = {x | (∀ i, 0 < xᵢ) ∧ ∑ i, xᵢ = 1}`, the relative interior of
the probability simplex. -/
def positiveSimplex : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- The *barycenter* of the simplex, the uniform distribution `xᵢ = 1 / |ι|`. -/
noncomputable def simplexBarycenter : ι → ℝ :=
  fun _ ↦ (Fintype.card ι : ℝ)⁻¹

variable {ι}

theorem mem_simplex {x : ι → ℝ} : x ∈ simplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- A point mass is a probability vector. -/
theorem single_mem_simplex [DecidableEq ι] (i : ι) : (Pi.single i 1 : ι → ℝ) ∈ simplex ι := by
  refine mem_simplex.mpr ⟨fun j ↦ ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

theorem mem_positiveSimplex {x : ι → ℝ} :
    x ∈ positiveSimplex ι ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := Iff.rfl

theorem positiveSimplex_subset_simplex : positiveSimplex ι ⊆ simplex ι :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩

theorem simplexBarycenter_apply (i : ι) :
    simplexBarycenter ι i = (Fintype.card ι : ℝ)⁻¹ := rfl

theorem simplexBarycenter_mem_positiveSimplex [Nonempty ι] :
    simplexBarycenter ι ∈ positiveSimplex ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ ↦ inv_pos.mpr hcard, ?_⟩
  simp [simplexBarycenter, Finset.card_univ, hcard.ne']

theorem simplexBarycenter_mem_simplex [Nonempty ι] : simplexBarycenter ι ∈ simplex ι :=
  positiveSimplex_subset_simplex simplexBarycenter_mem_positiveSimplex

/-- The simplex of an empty type is empty. -/
theorem nonempty_of_mem_simplex {x : ι → ℝ} (hx : x ∈ simplex ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hx.2
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

/-- A coordinatewise bound `|ξᵢ| ≤ G` forces `0 ≤ G` as soon as the simplex is nonempty. -/
theorem nonneg_of_forall_abs_le_of_mem_simplex {x ξ : ι → ℝ} {G : ℝ} (hx : x ∈ simplex ι)
    (hG : ∀ i, |ξ i| ≤ G) : 0 ≤ G :=
  have := nonempty_of_mem_simplex hx
  (abs_nonneg _).trans (hG (Classical.arbitrary ι))

/-- A coordinate of a probability vector is at most `1`. -/
theorem le_one_of_mem_simplex {x : ι → ℝ} (hx : x ∈ simplex ι) (i : ι) : x i ≤ 1 := by
  simpa [hx.2] using Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- The probability simplex is the image of mathlib's abstract simplex `Convexity.StdSimplex ℝ ι`
under the weight map. -/
theorem simplex_eq_range_weights :
    simplex ι = Set.range fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext x
  simp [simplex]

theorem convex_simplex : Convex ℝ (simplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, hab, mul_one]

theorem convex_positiveSimplex : Convex ℝ (positiveSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using hy.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, hab, mul_one]

theorem isClosed_simplex : IsClosed (simplex ι) := by
  have h : simplex ι = (⋂ i, {x : ι → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x; simp [simplex]
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

theorem isBounded_simplex : Bornology.IsBounded (simplex ι) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right (a := x)]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  exact le_one_of_mem_simplex hx i

theorem isCompact_simplex : IsCompact (simplex ι) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_simplex isBounded_simplex

/-- **Constant vectors annihilate the affine hull.** If `vᵢ = c` for all `i` and
`∑ i, uᵢ = ∑ i, xᵢ`, then `∑ i, vᵢ (uᵢ - xᵢ) = 0`. -/
theorem sum_mul_sub_eq_zero_of_forall_eq {v u x : ι → ℝ} {c : ℝ} (hv : ∀ i, v i = c)
    (hux : ∑ i, u i = ∑ i, x i) : ∑ i, v i * (u i - x i) = 0 := by
  simp only [hv, ← Finset.mul_sum, Finset.sum_sub_distrib, hux, sub_self, mul_zero]

/-- Displacements inside the simplex have zero total mass. -/
theorem sum_sub_eq_zero_of_mem_simplex {u x : ι → ℝ} (hu : u ∈ simplex ι) (hx : x ∈ simplex ι) :
    ∑ i, (u i - x i) = 0 := by
  rw [Finset.sum_sub_distrib, hu.2, hx.2, sub_self]

end OptimizationDynamics
