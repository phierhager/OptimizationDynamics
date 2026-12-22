/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The finite Kirszbraun intersection lemma

The convex hull of finitely many target values contains a point satisfying the one-point
Lipschitz constraints. The proof uses the weighted variance identity and the dual problem on
the standard simplex.

## References

* [kirszbraun1934], Hauptsatz 𝔏 I.
* [valentine1945], the Hilbert-space extension.
-/

public section

open Set
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}

/-- The weighted variance identity for weights of arbitrary total mass `Λ = ∑ i, w i`:
`∑ᵢ ∑ⱼ wᵢ wⱼ ‖vᵢ - vⱼ‖² = 2 (Λ ∑ᵢ wᵢ ‖vᵢ‖² - ‖∑ᵢ wᵢ vᵢ‖²)`. -/
theorem sum_sum_mul_norm_sub_sq' [Fintype ι] (w : ι → ℝ) (v : ι → F) :
    ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ 2
      = 2 * ((∑ i, w i) * ∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2) := by
  have hsq : ‖∑ i, w i • v i‖ ^ 2 = ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h1 : ∑ i, ∑ j, w i * w j * ‖v i‖ ^ 2 = (∑ i, w i) * ∑ i, w i * ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun j => w i * w j * ‖v i‖ ^ 2) = fun j => w j * (w i * ‖v i‖ ^ 2) by
      funext j; ring, ← Finset.sum_mul]
  have h2 : ∑ i, ∑ j, w i * w j * ‖v j‖ ^ 2 = (∑ i, w i) * ∑ i, w i * ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun i => w i * w j * ‖v j‖ ^ 2) = fun i => w i * (w j * ‖v j‖ ^ 2) by
      funext i; ring, ← Finset.sum_mul]
  have hexp : ∀ i j, w i * w j * ‖v i - v j‖ ^ 2
      = w i * w j * ‖v i‖ ^ 2 + w i * w j * ‖v j‖ ^ 2
        - 2 * (w i * w j * inner ℝ (v i) (v j)) := by
    intro i j; rw [norm_sub_sq_real]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, hsq]
  ring

/-- The variance identity: for weights summing to one,
`∑ᵢ ∑ⱼ wᵢ wⱼ ‖vᵢ - vⱼ‖² = 2 (∑ᵢ wᵢ ‖vᵢ‖² - ‖∑ᵢ wᵢ vᵢ‖²)`. -/
theorem sum_sum_mul_norm_sub_sq [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1) (v : ι → F) :
    ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ 2
      = 2 * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2) := by
  rw [sum_sum_mul_norm_sub_sq', hw, one_mul]

/-- Jensen's inequality for the squared norm, with nonnegative weights of total mass `Λ`:
`‖∑ᵢ wᵢ vᵢ‖² ≤ Λ ∑ᵢ wᵢ ‖vᵢ‖²`. -/
theorem norm_sum_smul_sq_le [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → F) :
    ‖∑ i, w i • v i‖ ^ 2 ≤ (∑ i, w i) * ∑ i, w i * ‖v i‖ ^ 2 := by
  have h := sum_sum_mul_norm_sub_sq' w v
  have h0 : 0 ≤ ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have := hw i; have := hw j; positivity
  linarith

namespace Kirszbraun

/-- If `X ≤ s B` for every `s ∈ (0, 1)` and `B ≥ 0`, then `X ≤ 0`. -/
private theorem le_zero_of_forall_le_mul {X B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s : ℝ, 0 < s → s < 1 → X ≤ s * B) : X ≤ 0 := by
  by_contra hX
  have hX : 0 < X := lt_of_not_ge hX
  have hs0 : 0 < X / (2 * (B + X)) := by positivity
  have hs1 : X / (2 * (B + X)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have := h _ hs0 hs1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

end Kirszbraun

open Kirszbraun in
/-- **The first-order condition of the dual of a finite intersection of balls.** Let `c i` be
finitely many (and at least one) centres in a real inner product space and `R i` real numbers
(squared radii). The concave dual function `Φ w = ∑ i, w i (‖c i‖² - R i) - ‖∑ i, w i • c i‖²` has
a maximiser `w` on the probability simplex, and the point `y₀ = ∑ i, w i • c i` satisfies
`‖y₀ - c i‖² - R i ≤ Φ w` for every `i` (the first-order condition along the segment from `w` to
the vertex `i`). The compactness of the simplex is mathlib's `Convexity.StdSimplex.compactSpace`. -/
theorem exists_forall_norm_sum_smul_sub_sq_sub_le [Fintype ι] [Nonempty ι] (c : ι → F)
    (R : ι → ℝ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i,
      ‖∑ j, w j • c j - c i‖ ^ 2 - R i ≤
        ∑ j, w j * (‖c j‖ ^ 2 - R j) - ‖∑ j, w j • c j‖ ^ 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set k : ι → ℝ := fun i => ‖c i‖ ^ 2 - R i with hk
  set G : (ι → ℝ) → ℝ := fun w => ∑ i, w i * k i - ‖∑ i, w i • c i‖ ^ 2 with hG
  set W := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} with hW
  have hWc : IsCompact W := by
    have h := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
    rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
    convert h using 1
    ext w; simp [hW]
  have hWne : W.Nonempty := ⟨fun j => if j = i₀ then 1 else 0, fun j => by positivity, by simp⟩
  have hGc : ContinuousOn G W := by
    refine Continuous.continuousOn ?_
    simp only [hG]
    fun_prop
  obtain ⟨w, ⟨hw0, hw1⟩, hmax⟩ := hWc.exists_isMaxOn hWne hGc
  set y₀ := ∑ i, w i • c i with hy₀
  refine ⟨w, hw0, hw1, fun i => ?_⟩
  change ‖y₀ - c i‖ ^ 2 - R i ≤ G w
  set d := c i - y₀ with hd
  have hyi : c i = y₀ + d := by rw [hd]; abel
  apply sub_nonpos.mp
  apply le_zero_of_forall_le_mul (sq_nonneg ‖d‖)
  intro s hs0 hs1
  set w' : ι → ℝ := fun j => (1 - s) * w j + s * (if j = i then 1 else 0) with hw'
  have hw'W : w' ∈ W := by
    refine ⟨fun j => ?_, ?_⟩
    · have := hw0 j
      have : (0 : ℝ) ≤ 1 - s := by linarith
      positivity
    · simp [hw', Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
  have hle : G w' ≤ G w := hmax hw'W
  have hS : ∑ j, w' j • c j = y₀ + s • d := by
    simp only [hw', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hy₀, hyi]; module
  have hC : ∑ j, w' j * k j = (1 - s) * ∑ j, w j * k j + s * k i := by
    simp [hw', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [hG] at hle
  rw [hS, hC, ← hy₀] at hle
  have e1 := norm_add_sq_real y₀ (s • d)
  rw [norm_smul, inner_smul_right, Real.norm_eq_abs, abs_of_pos hs0] at e1
  have e2 : k i = ‖y₀‖ ^ 2 + 2 * inner ℝ y₀ d + ‖d‖ ^ 2 - R i := by
    rw [hk]; simp only; rw [hyi, norm_add_sq_real]
  have e3 : ‖y₀ - c i‖ = ‖d‖ := by rw [hd, norm_sub_rev]
  rw [e3]
  simp only [hG]
  rw [← hy₀]
  nlinarith

/-- **Weak duality for finitely many closed balls.** Let `c i` be finitely many (and at least one)
centres in a real inner product space and `R i` real numbers. If the dual function
`Φ w = ∑ i, w i (‖c i‖² - R i) - ‖∑ i, w i • c i‖²` is nonpositive on the probability simplex, then
some point `y₀` of the convex hull of the centres satisfies `‖y₀ - c i‖² ≤ R i` for every `i`:
the closed balls `B̄(c i, √(R i))` have a common point. -/
theorem exists_forall_norm_sub_sq_le_of_forall_sum_le [Fintype ι] [Nonempty ι] (c : ι → F)
    (R : ι → ℝ)
    (hdual : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, w i * (‖c i‖ ^ 2 - R i) - ‖∑ i, w i • c i‖ ^ 2 ≤ 0) :
    ∃ y₀ ∈ convexHull ℝ (range c), ∀ i, ‖y₀ - c i‖ ^ 2 ≤ R i := by
  obtain ⟨w, hw0, hw1, hw⟩ := exists_forall_norm_sum_smul_sub_sq_sub_le c R
  refine ⟨∑ i, w i • c i, (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i) hw1
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩), fun i => ?_⟩
  linarith [hw i, hdual w hw0 hw1]

/-- **One-point extension** (Kirszbraun's intersection lemma, finite case). If finitely many (and
at least one) data `(x i, y i)` with `x i` in a real inner product space `E` and `y i` in a real
inner product space `F` are pairwise `L`-Lipschitz, `L ≥ 0`, then for every new point `x₀` the
closed balls `B̄(y i, L ‖x₀ - x i‖)` have a common point, which may be taken in the convex hull of
the `y i`. The formulation differs from [kirszbraun1934], Hauptsatz 𝔏 I, by isolating the finite
one-point inequality in real inner product spaces. -/
@[main_result, cite kirszbraun1934 "Hauptsatz 𝔏 I, p. 104" (relation := adapted)]
theorem kirszbraun_finiteIntersectionLemma [Finite ι] [Nonempty ι] {L : ℝ} (hL : 0 ≤ L)
    {x : ι → E} {y : ι → F} (hxy : ∀ i j, ‖y i - y j‖ ≤ L * ‖x i - x j‖) (x₀ : E) :
    ∃ y₀ ∈ convexHull ℝ (range y), ∀ i, ‖y₀ - y i‖ ≤ L * ‖x₀ - x i‖ := by
  classical
  cases nonempty_fintype ι
  set R : ι → ℝ := fun i => (L * ‖x₀ - x i‖) ^ 2 with hR
  -- weak duality: the dual value is nonpositive
  obtain ⟨y₀, hy₀, hle⟩ := exists_forall_norm_sub_sq_le_of_forall_sum_le y R fun w hw0 hw1 => by
    set a : ι → E := fun i => x i - x₀ with ha
    have hy := sum_sum_mul_norm_sub_sq w hw1 y
    have hx := sum_sum_mul_norm_sub_sq w hw1 a
    have hcmp : ∑ i, ∑ j, w i * w j * ‖y i - y j‖ ^ 2
        ≤ ∑ i, ∑ j, w i * w j * (L ^ 2 * ‖a i - a j‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hij : a i - a j = x i - x j := by simp [ha]
      rw [hij, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hxy i j) 2)
        (mul_nonneg (hw0 i) (hw0 j))
    have hrw : ∑ i, ∑ j, w i * w j * (L ^ 2 * ‖a i - a j‖ ^ 2)
        = L ^ 2 * ∑ i, ∑ j, w i * w j * ‖a i - a j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hs : ∑ i, w i * (‖y i‖ ^ 2 - R i)
        = ∑ i, w i * ‖y i‖ ^ 2 - L ^ 2 * ∑ i, w i * ‖a i‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hR, ha]
      rw [norm_sub_rev]; ring
    rw [hrw, hx, hy] at hcmp
    rw [hs]
    nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg ‖∑ i, w i • a i‖)]
  refine ⟨y₀, hy₀, fun i => ?_⟩
  have h := hle i
  exact (pow_le_pow_iff_left₀ (norm_nonneg (y₀ - y i))
    (mul_nonneg hL (norm_nonneg (x₀ - x i))) two_ne_zero).mp (by simp only [hR] at h; linarith)

/-- **One-point nonexpansive extension in Hilbert space.** An indexed family of paired points
`(a i, b i)` satisfying `‖b i - b j‖ ≤ ‖a i - a j‖` admits a value `p` at `z` satisfying every
inequality `‖p - b i‖ ≤ ‖z - a i‖`. This is the one-point form of [valentine1945]. -/
@[main_result, cite valentine1945 "One-point nonexpansive extension" (relation := specializes)]
theorem kirszbraun_onePointExtension [CompleteSpace F] {a : ι → E} {b : ι → F}
    (h : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) (z : E) :
    ∃ p, ∀ i, ‖p - b i‖ ≤ ‖z - a i‖ := by
  classical
  by_cases hn : Nonempty ι
  · let i₀ := Classical.choice hn
    let C : ι → Set (WeakSpace ℝ F) := fun i ↦
      toWeakSpace ℝ F '' Metric.closedBall (b i) ‖z - a i‖
    have hc : IsCompact (C i₀) := NormedSpace.IsReflexive.isCompact_toWeakSpace_closedBall _ _
    have hclosed (i : ι) : IsClosed (C i) :=
      (convex_closedBall _ _).isClosed_toWeakSpace_image Metric.isClosed_closedBall
    have hfinite (u : Finset ι) : (C i₀ ∩ ⋂ i ∈ u, C i).Nonempty := by
      let s := insert i₀ u
      have hi₀ : i₀ ∈ s := Finset.mem_insert_self _ _
      let : Nonempty (↥s) := ⟨⟨i₀, hi₀⟩⟩
      obtain ⟨p, -, hp⟩ := kirszbraun_finiteIntersectionLemma (ι := ↥s) (L := 1)
        (x := fun i ↦ a i) (y := fun i ↦ b i) zero_le_one (fun i j ↦ by simpa using h i j) z
      have hball (i : ι) (hi : i ∈ s) : toWeakSpace ℝ F p ∈ C i :=
        ⟨p, by simpa only [Metric.mem_closedBall, dist_eq_norm, one_mul] using hp ⟨i, hi⟩, rfl⟩
      refine ⟨_, hball i₀ hi₀, ?_⟩
      simp only [mem_iInter]
      exact fun i hi ↦ hball i (Finset.mem_insert_of_mem hi)
    obtain ⟨_, ⟨p, _, rfl⟩, hp⟩ := hc.inter_iInter_nonempty C hclosed hfinite
    refine ⟨p, fun i ↦ ?_⟩
    obtain ⟨y, hy, he⟩ := mem_iInter.mp hp i
    have hy' : y = p := (toWeakSpace ℝ F).injective he
    simpa only [hy', Metric.mem_closedBall, dist_eq_norm] using hy
  · exact ⟨0, fun i ↦ (hn ⟨i⟩).elim⟩

namespace OptimizationDynamics

alias kirszbraun_finiteIntersectionLemma := _root_.kirszbraun_finiteIntersectionLemma

alias kirszbraun_onePointExtension := _root_.kirszbraun_onePointExtension

@[deprecated (since := "2026-12-13")]
alias _root_.exists_mem_convexHull_forall_norm_sub_le := _root_.kirszbraun_finiteIntersectionLemma

@[deprecated (since := "2026-12-13")]
alias _root_.exists_forall_norm_sub_le_of_pairwise := _root_.kirszbraun_onePointExtension

end OptimizationDynamics
