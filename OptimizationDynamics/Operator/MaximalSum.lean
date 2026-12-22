/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from ConvexAnalysis/MonotoneSum.lean in math-convex-analysis,
commit 2b5509fe205cf49a95efe7923a92336dd9cae091 (see [schilly2026e]).
Changes: existing graph addition, canonical resolvents and Yosida fields, existing weak-space
and reflexive-subsequence calculus, imports, namespaces, Lean/mathlib v4.34.1, and provenance.
-/

module

public import OptimizationDynamics.Operator.NormalCone
import OptimizationDynamics.Operator.Yosida
import OptimizationDynamics.Operator.Perturbation
import OptimizationDynamics.Operator.GraphClosedness
import OptimizationDynamics.Operator.BrowderMinty
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import Mathlib.Analysis.InnerProductSpace.Subspace
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Operator.Minty

/-!
# Rockafellar sums of arbitrary maximal monotone graphs

The domain difference may generate a proper closed subspace. Yosida regularization,
uniform boundedness on that subspace, a Cauchy estimate, and strong–weak graph closedness
construct the full range of the identity plus the sum. No sum resolvent is an assumption.
The regularization proof is adapted from [schilly2026e].
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped InnerProductSpace Pointwise

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A B : SetValuedOperator H}

omit [CompleteSpace H] in
private theorem norm_le_norm_of_sq_le_inner {a b : H} (h : ‖a‖ ^ 2 ≤ ⟪a, b⟫_ℝ) :
    ‖a‖ ≤ ‖b‖ := by
  by_cases ha : ‖a‖ = 0
  · rw [ha]
    exact norm_nonneg _
  have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
  nlinarith [real_inner_le_norm a b]

/-- Uniform boundedness for vectors whose scalar products are bounded above on a set
meeting every positive ray. This is the vector form of Banach–Steinhaus. -/
theorem exists_norm_le_of_forall_inner_le {ι : Type*} {b : ι → H} {s : Set H}
    (hs : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ s)
    (hb : ∀ d ∈ s, ∃ C : ℝ, ∀ i, ⟪b i, d⟫_ℝ ≤ C) :
    ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C := by
  have hup : ∀ z, ∃ C : ℝ, ∀ i, ⟪b i, z⟫_ℝ ≤ C := fun z ↦ by
    obtain ⟨t, ht, hts⟩ := hs z
    obtain ⟨C, hC⟩ := hb _ hts
    refine ⟨C / t, fun i ↦ ?_⟩
    rw [le_div_iff₀ ht, mul_comm, ← real_inner_smul_right]
    exact hC i
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i ↦ innerSL ℝ (b i)) fun z ↦ by
    obtain ⟨C₁, h₁⟩ := hup z
    obtain ⟨C₂, h₂⟩ := hup (-z)
    refine ⟨max C₁ C₂, fun i ↦ ?_⟩
    have h₁ := h₁ i
    have h₂ := h₂ i
    rw [inner_neg_right] at h₂
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]
  exact ⟨C, fun i ↦ by simpa [innerSL_apply_norm] using hC i⟩

private theorem one_div_add_one_facts :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1)) ∧ (∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  ⟨fun n ↦ by positivity, fun n ↦ by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)], tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **Rockafellar's sum theorem** with a closed-subspace domain qualification. This differs from
[schilly2026e] by using the existing graph, resolvent, Yosida, and weak-space interfaces.
The second domain may be neither full nor open, and either graph may have empty or multivalued
fibers. The identity-plus-sum preimages are constructed by Yosida regularization. -/
@[main_result, cite schilly2026e (relation := adapted)]
theorem IsMaximallyMonotone.add_of_submodule (hA : A.IsMaximallyMonotone)
    (hB : B.IsMaximallyMonotone)
    (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    (hDV : {x | (A x).Nonempty} - {x | (B x).Nonempty} ⊆ V)
    (hD : ∀ z ∈ V, ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (A x).Nonempty} - {x | (B x).Nonempty}) :
    (A.add B).IsMaximallyMonotone := by
  apply (isMaximallyMonotone_iff_iUnion_idAdd_eq_univ (hA.1.add hB.1) one_pos).mpr
  apply eq_univ_of_forall
  intro y
  -- a point `x₀` of `dom A ∩ dom B`
  obtain ⟨t₀, -, ht₀⟩ := hD 0 V.zero_mem
  rw [smul_zero] at ht₀
  obtain ⟨x₀, ⟨u₀, hu₀⟩, x₀', ⟨w₀, hw₀⟩, hx₀⟩ := ht₀
  rw [sub_eq_zero] at hx₀
  subst hx₀
  -- the regularized problems `y - x ∈ A x + B_γ x` for `γ = 1 / (n + 1)`
  obtain ⟨hγ, hγ1, hγlim⟩ := one_div_add_one_facts
  set γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hγdef
  let J (n : ℕ) := hB.resolventMap (hγ n)
  have hJ (n : ℕ) : B.IsResolvent (γ n) (J n) := hB.isResolvent_resolventMap (hγ n)
  have hex : ∀ n, ∃ x, y - x ∈ (A.add (ofFunction (yosida (γ n) (J n)))) x := by
    intro n
    have hsum := hA.add_of_lipschitz ((hJ n).isMonotone_yosida hB.1 (hγ n))
      ((hJ n).lipschitzWith_yosida hB.1 (hγ n))
    obtain ⟨x, v, hv, he⟩ := hsum.exists_mem_resolvent one_pos y
    have he' : y - x = v := by rw [he, one_smul, add_sub_cancel_left]
    exact ⟨x, he'.symm ▸ hv⟩
  choose x hx using hex
  set b : ℕ → H := fun n ↦ yosida (γ n) (J n) (x n) with hbdef
  set u : ℕ → H := fun n ↦ y - x n - b n with hudef
  have hu : ∀ n, u n ∈ A (x n) := fun n ↦ by
    obtain ⟨a, ha, c, hc, hac⟩ := hx n
    change c = b n at hc
    have : a = u n := by
      change a = y - x n - b n
      rw [← hac, hc, add_sub_cancel_right]
    exact this ▸ ha
  have hb : ∀ n, b n ∈ B (x n - γ n • b n) := fun n ↦ (hJ n).yosida_mem_sub (hγ n).ne' (x n)
  -- `x_γ` is bounded
  set K := ‖y - x₀ - u₀‖ + ‖w₀‖
  have hxK : ∀ n, ‖x n - x₀‖ ≤ K := fun n ↦ by
    have h1 := hA.1 (hu n) hu₀
    have h2 := ((hJ n).isMonotone_yosida hB.1 (hγ n)) (mem_singleton (b n))
      (mem_singleton (yosida (γ n) (J n) x₀))
    have h3 := (hJ n).norm_yosida_le hB.1 (hγ n) hw₀
    refine (norm_le_norm_of_sq_le_inner
      (b := y - x₀ - u₀ - yosida (γ n) (J n) x₀) ?_).trans ?_
    · have h4 := add_nonneg h1 h2
      rw [← inner_add_left, show u n - u₀ + (b n - yosida (γ n) (J n) x₀) =
        (y - x₀ - u₀ - yosida (γ n) (J n) x₀) - (x n - x₀) by simp only [hudef]; abel,
        inner_sub_left, real_inner_self_eq_norm_sq] at h4
      rw [real_inner_comm]
      linarith
    · exact (norm_sub_le _ _).trans (by linarith)
  set R := ‖x₀‖ + K
  have hxR : ∀ n, ‖x n‖ ≤ R := fun n ↦ by
    have := norm_le_norm_sub_add (x n) x₀
    linarith [hxK n]
  -- `B_γ x_γ ∈ V`, since `x_γ ∈ dom A` and `J_{γB} x_γ ∈ dom B`
  have hbV : ∀ n, b n ∈ V := fun n ↦ by
    have h1 : x n - x₀ ∈ V := hDV ⟨x n, ⟨u n, hu n⟩, x₀, ⟨w₀, hw₀⟩, rfl⟩
    have h2 : x₀ - (x n - γ n • b n) ∈ V := hDV ⟨x₀, ⟨u₀, hu₀⟩, _, ⟨b n, hb n⟩, rfl⟩
    have h3 := V.add_mem h1 h2
    rw [show x n - x₀ + (x₀ - (x n - γ n • b n)) = γ n • b n by abel] at h3
    exact (V.smul_mem_iff (hγ n).ne').1 h3
  -- `B_γ x_γ` is bounded, by the uniform boundedness principle on `V`
  have hbd : ∀ d ∈ {x | (B x).Nonempty} - {x | (A x).Nonempty},
      ∃ C : ℝ, ∀ n, ⟪b n, d⟫_ℝ ≤ C := by
    rintro _ ⟨c, ⟨β, hβ⟩, a, ⟨α, hα⟩, rfl⟩
    refine ⟨‖β‖ * (‖c‖ + R) + ‖β‖ ^ 2 / 4 + (‖y‖ + R + ‖α‖) * (R + ‖a‖), fun n ↦ ?_⟩
    have h1 := hB.1 (hb n) hβ
    have h2 := hA.1 (hu n) hα
    simp only [hudef] at h2
    -- `⟪b, β⟫ - ‖b‖² ≤ ‖β‖² / 4`
    have hq : ⟪b n, β⟫_ℝ - ‖b n‖ ^ 2 ≤ ‖β‖ ^ 2 / 4 := by
      nlinarith [real_inner_le_norm (b n) β, sq_nonneg (‖b n‖ - ‖β‖ / 2)]
    have hq' : γ n * (⟪b n, β⟫_ℝ - ‖b n‖ ^ 2) ≤ ‖β‖ ^ 2 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hq (hγ n).le, hγ1 n, sq_nonneg ‖β‖]
    have hb1 : ⟪β, c - x n⟫_ℝ ≤ ‖β‖ * (‖c‖ + R) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith [hxR n])) (norm_nonneg _))
    have hb2 : ⟪y - x n - α, x n - a⟫_ℝ ≤ (‖y‖ + R + ‖α‖) * (R + ‖a‖) := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · exact (norm_sub_le _ _).trans (by linarith [norm_sub_le y (x n), hxR n])
      · exact (norm_sub_le _ _).trans (by linarith [hxR n])
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h1 h2 hb1 hb2 hq' ⊢
    simp only [real_inner_comm] at h1 h2 hb1 hb2 hq' ⊢
    nlinarith
  have : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨Cb, hCb⟩ := exists_norm_le_of_forall_inner_le (H := V) (b := fun n ↦ ⟨b n, hbV n⟩)
    (s := {d : V | (d : H) ∈ {x | (B x).Nonempty} - {x | (A x).Nonempty}})
    (fun z ↦ by
      obtain ⟨t, ht, a, ha, c, hc, hac⟩ := hD (-z) (V.neg_mem z.2)
      refine ⟨t, ht, c, hc, a, ha, ?_⟩
      simp only at hac ⊢
      change c - a = t • (z : H)
      rw [← neg_sub, hac, smul_neg, neg_neg])
    fun d hd ↦ by simpa using hbd d hd
  replace hCb : ∀ n, ‖b n‖ ≤ Cb := hCb
  -- `x_γ` is a Cauchy sequence: `‖x_γ - x_μ‖² ≤ (γ + μ) Cb²`
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hcs : ∀ n m, ‖x n - x m‖ ^ 2 ≤ (γ n + γ m) * Cb ^ 2 := fun n m ↦ by
    have h1 := hA.1 (hu n) (hu m)
    have h2 := hB.1 (hb n) (hb m)
    have h3 : ⟪b n, b m⟫_ℝ ≤ Cb ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      nlinarith [hCb n, hCb m, norm_nonneg (b n), norm_nonneg (b m)]
    simp only [hudef] at h1
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real] at h1 h2 ⊢
    simp only [real_inner_comm] at h1 h2 h3 ⊢
    nlinarith [hγ n, hγ m, sq_nonneg ‖b n‖, sq_nonneg ‖b m‖]
  have hγanti : ∀ N n, N ≤ n → γ n ≤ γ N := fun N n hNn ↦ by
    simp only [hγdef]
    gcongr
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ Real.sqrt (2 * γ N) * Cb) (fun n m N hn hm ↦ ?_)
      ?_
    · rw [dist_eq_norm]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by linarith [hγ N])]
      nlinarith [hcs n m, hγanti N n hn, hγanti N m hm, sq_nonneg Cb]
    · have h2 : Tendsto (fun N ↦ 2 * γ N) atTop (𝓝 0) := by simpa using hγlim.const_mul 2
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h2).mul_const Cb
  obtain ⟨xl, hxl⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the points `J_{γB} x_γ = x_γ - γ B_γ x_γ` converge to the same limit
  have hp : Tendsto (fun n ↦ x n - γ n • b n) atTop (𝓝 xl) := by
    have h0 : Tendsto (fun n ↦ γ n • b n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hγlim.mul_const Cb)
      rw [norm_smul, Real.norm_of_nonneg (hγ n).le]
      exact mul_le_mul_of_nonneg_left (hCb n) (hγ n).le
    simpa using hxl.sub h0
  -- a weakly convergent subsequence of `B_γ x_γ`, and the limit
  obtain ⟨bl, φ, hφ, hbφ⟩ :=
    NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence (x := b)
    (isBounded_iff_forall_norm_le.2 ⟨Cb, by rintro _ ⟨n, rfl⟩; exact hCb n⟩)
  have hbl : bl ∈ B xl := hB.mem_of_tendsto_of_tendsto_toWeakSpace
    (hp.comp hφ.tendsto_atTop) hbφ fun k ↦ hb (φ k)
  have hul : y - xl - bl ∈ A xl := by
    refine hA.mem_of_tendsto_of_tendsto_toWeakSpace (hxl.comp hφ.tendsto_atTop) ?_
      fun k ↦ hu (φ k)
    simp only [hudef, map_sub]
    exact (tendsto_const_nhds.sub (hxl.comp hφ.tendsto_atTop).toWeakSpace).sub hbφ
  refine mem_iUnion.mpr ⟨xl, y - xl, ⟨y - xl - bl, hul, bl, hbl, sub_add_cancel _ _⟩, ?_⟩
  rw [one_smul]
  abel

/-- The full-space cone qualification: every positive ray meets the domain difference. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_of_ray_domain (hA : A.IsMaximallyMonotone)
    (hB : B.IsMaximallyMonotone)
    (hD : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (A x).Nonempty} - {x | (B x).Nonempty}) :
    (A.add B).IsMaximallyMonotone :=
  hA.add_of_submodule hB ⊤ (by simp) (by simp) fun z _ ↦ hD z

omit [CompleteSpace H] in
/-- Every direction has a sufficiently short positive step inside a neighborhood. -/
theorem exists_pos_add_smul_mem_of_mem_interior {s : Set H} {x : H} (hx : x ∈ interior s)
    (z : H) : ∃ t : ℝ, 0 < t ∧ x + t • z ∈ s := by
  have hc : Tendsto (fun t : ℝ ↦ x + t • z) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous fun t : ℝ ↦ x + t • z := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hts, ht⟩ :=
    ((hc.eventually (mem_interior_iff_mem_nhds.mp hx)).and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht, hts⟩

/-- Interior of the domain difference is a sufficient maximal-sum qualification. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_of_zero_mem_interior (hA : A.IsMaximallyMonotone)
    (hB : B.IsMaximallyMonotone)
    (h0 : (0 : H) ∈ interior ({x | (A x).Nonempty} - {x | (B x).Nonempty})) :
    (A.add B).IsMaximallyMonotone :=
  hA.add_of_ray_domain hB fun z ↦ by
    simpa using exists_pos_add_smul_mem_of_mem_interior h0 z

/-- **Interior-domain sum theorem.** Two arbitrary maximal monotone graphs have a maximal sum
when a point of the first domain is interior to the second domain. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_of_mem_interior (hA : A.IsMaximallyMonotone)
    (hB : B.IsMaximallyMonotone) {x₀ : H} (hx₀A : (A x₀).Nonempty)
    (hx₀B : x₀ ∈ interior {x | (B x).Nonempty}) : (A.add B).IsMaximallyMonotone := by
  apply hA.add_of_ray_domain hB
  intro z
  obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem_of_mem_interior hx₀B (-z)
  exact ⟨t, ht, x₀, hx₀A, x₀ + t • (-z), hmem, by simp [smul_neg]⟩

/-- A maximal monotone graph may be added to any full-domain maximal monotone graph. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_of_forall_nonempty (hA : A.IsMaximallyMonotone)
    (hB : B.IsMaximallyMonotone) (hdom : ∀ x, (B x).Nonempty) :
    (A.add B).IsMaximallyMonotone := by
  obtain ⟨a, u, hu, -⟩ := hA.exists_mem_resolvent one_pos 0
  exact hA.add_of_ray_domain hB fun z ↦ ⟨1, one_pos, a, ⟨u, hu⟩, a - z, hdom _, by simp⟩

/-- Hemicontinuous monotone perturbations require no global Lipschitz bound in the sum theorem. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_of_hemicontinuous (hA : A.IsMaximallyMonotone) {T : H → H}
    (hm : (ofFunction T).IsMonotone)
    (hh : VI.IsHemicontinuousOn (fun x ↦ innerSL ℝ (T x)) univ) :
    (A.add (ofFunction T)).IsMaximallyMonotone :=
  hA.add_of_forall_nonempty (isMaximallyMonotone_of_hemicontinuous hm hh)
    fun x ↦ singleton_nonempty (T x)

/-- Continuous monotone perturbations need no global Lipschitz bound. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_of_continuous (hA : A.IsMaximallyMonotone) {T : H → H}
    (hm : (ofFunction T).IsMonotone) (hc : Continuous T) :
    (A.add (ofFunction T)).IsMaximallyMonotone := by
  apply hA.add_of_hemicontinuous hm
  apply ContinuousOn.isHemicontinuousOn convex_univ
  exact ((innerSL ℝ).continuous.comp hc).continuousOn

/-- A qualified normal-cone perturbation of a maximal graph is maximal. The domain of the
first graph meets the interior of the nonempty closed convex constraint set. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.add_normalCone (hA : A.IsMaximallyMonotone) {C : Set H}
    (hC : Convex ℝ C) (hcl : IsClosed C) {x₀ : H} (hx₀A : (A x₀).Nonempty)
    (hx₀C : x₀ ∈ interior C) : (A.add (normalCone C)).IsMaximallyMonotone := by
  apply hA.add_of_mem_interior
    (isMaximallyMonotone_normalCone ⟨x₀, interior_subset hx₀C⟩ hcl hC) hx₀A
  apply interior_mono (s := C) ?_ hx₀C
  intro x hx
  exact ⟨0, hx, by simp [OptimizationDynamics.normalCone]⟩

end OptimizationDynamics.SetValuedOperator
