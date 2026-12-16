/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.MaximalSum
import OptimizationDynamics.Operator.Minty
import OptimizationDynamics.Prox.Existence

/-!
# Qualified sums of arbitrary graphs

Closed-subspace normal cones exercise the proper-subspace qualification in arbitrary Hilbert
spaces. A constrained cubic perturbation exercises the full-domain theorem without a global
Lipschitz bound. Disjoint vertical graphs show why qualification cannot simply be omitted.
-/

open Set OptimizationDynamics OptimizationDynamics.SetValuedOperator
open scoped InnerProductSpace Pointwise

namespace OptimizationDynamicsTest.MaximalSums

private theorem subspace_sum_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) :
    ∃ J : H → H, ((SetValuedOperator.normalCone (V : Set H)).add
      (SetValuedOperator.normalCone (V : Set H))).IsResolvent 1 J ∧ ∀ z, J z ∈ V := by
  let N := SetValuedOperator.normalCone (V : Set H)
  have hdom (x : H) (hx : x ∈ V) : (N x).Nonempty := by
    refine ⟨0, hx, ?_⟩
    simpa only [map_zero] using
      (OptimizationDynamics.zero_mem_normalCone (s := (V : Set H)) (x := x))
  have hN : N.IsMaximallyMonotone :=
    isMaximallyMonotone_normalCone ⟨0, V.zero_mem⟩ hV V.convex
  have hDV : {x | (N x).Nonempty} - {x | (N x).Nonempty} ⊆ V := by
    rintro _ ⟨a, ⟨u, hu⟩, b, ⟨v, hv⟩, rfl⟩
    exact V.sub_mem hu.1 hv.1
  have hD (z : H) (hz : z ∈ V) :
      ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (N x).Nonempty} - {x | (N x).Nonempty} :=
    ⟨1, one_pos, z, hdom z hz, 0, hdom 0 V.zero_mem, by simp⟩
  have hsum := hN.add_of_submodule hN V hV hDV hD
  obtain ⟨J, hJ⟩ := hsum.exists_isResolvent one_pos
  refine ⟨J, hJ, fun z ↦ ?_⟩
  obtain ⟨u, ⟨a, ha, b, hb, he⟩, hz⟩ := hJ z
  exact ha.1

-- The sum theorem constructs a resolvent on any closed subspace, without finite-dimensionality.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) :
    ∃ J : H → H, ((SetValuedOperator.normalCone (V : Set H)).add
      (SetValuedOperator.normalCone (V : Set H))).IsResolvent 1 J ∧
      (∀ z, J z ∈ V) ∧ LipschitzWith 1 J := by
  obtain ⟨J, hJ, hmem⟩ := subspace_sum_resolvent V hV
  have hm := (isMonotone_normalCone (V : Set H)).add (isMonotone_normalCone (V : Set H))
  refine ⟨J, hJ, hmem, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (hJ.firmlyNonexpansive hm (by norm_num : (0 : ℝ) ≤ 1)).norm_sub_le z w

-- In a nontrivial space the bottom-subspace example fails the full-space ray condition.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Nontrivial H] :
    (∃ J : H → H, ((SetValuedOperator.normalCone ({0} : Set H)).add
      (SetValuedOperator.normalCone ({0} : Set H))).IsResolvent 1 J ∧ ∀ z, J z = 0) ∧
      ¬ (∀ z : H, ∃ t : ℝ, 0 < t ∧ t • z ∈
        {x | (SetValuedOperator.normalCone ({0} : Set H) x).Nonempty} -
        {x | (SetValuedOperator.normalCone ({0} : Set H) x).Nonempty}) := by
  constructor
  · obtain ⟨J, hJ, hmem⟩ := subspace_sum_resolvent (⊥ : Submodule ℝ H) (by simp)
    refine ⟨J, by simpa using hJ, fun z ↦ ?_⟩
    simpa using hmem z
  · intro hD
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    obtain ⟨t, ht, a, ⟨u, hu⟩, b, ⟨v, hv⟩, he⟩ := hD z
    have ha : a = 0 := mem_singleton_iff.mp hu.1
    have hb : b = 0 := mem_singleton_iff.mp hv.1
    simp only [ha, hb, sub_self] at he
    exact hz ((smul_eq_zero.mp he.symm).resolve_left ht.ne')

-- The cubic perturbation constructs an actual constrained resolvent with a scalar equation.
example : ∃ J : ℝ → ℝ, ((SetValuedOperator.normalCone (Ici 0)).add
    (ofFunction (fun x : ℝ ↦ x ^ 3))).IsResolvent 1 J ∧
    ∀ z, 0 ≤ J z ∧ (z ≤ 0 → J z = 0) ∧ (0 ≤ z → (J z) ^ 3 + J z = z) := by
  have hN := isMaximallyMonotone_normalCone (s := Ici (0 : ℝ)) ⟨0, by simp⟩
    isClosed_Ici (convex_Ici 0)
  have hm : (ofFunction (fun x : ℝ ↦ x ^ 3)).IsMonotone := by
    rintro x y u v rfl rfl
    have hpos : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
      nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    simp only [Real.inner_apply]
    nlinarith [mul_nonneg (sq_nonneg (x - y)) hpos]
  have hmax := hN.add_of_hemicontinuous hm
    (ContinuousOn.isHemicontinuousOn convex_univ (by fun_prop))
  obtain ⟨J, hJ⟩ := hmax.exists_isResolvent one_pos
  refine ⟨J, hJ, fun z ↦ ?_⟩
  obtain ⟨u, ⟨n, hn, c, hc, rfl⟩, he⟩ := hJ z
  change c = (J z) ^ 3 at hc
  subst c
  have hx : 0 ≤ J z := hn.1
  have hnneg : n ≤ 0 := by
    have h := hn.2 (show J z + 1 ∈ Ici 0 by change 0 ≤ J z + 1; linarith)
    simpa only [innerSL_apply_apply, Real.inner_apply, add_sub_cancel_left, mul_one] using h
  have hnzero : n * J z = 0 := by
    have h := hn.2 (show (0 : ℝ) ∈ Ici 0 by simp)
    simp only [innerSL_apply_apply, Real.inner_apply, zero_sub] at h
    nlinarith
  rw [one_smul] at he
  refine ⟨hx, fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hmul := congrArg (fun r : ℝ ↦ r * J z) he
    have hzx : z * J z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz hx
    have hxzero : (J z) ^ 2 = 0 := by nlinarith [sq_nonneg ((J z) ^ 2)]
    exact sq_eq_zero_iff.mp hxzero
  · have hn0 : n = 0 := by
      rcases eq_or_ne (J z) 0 with hx0 | hx0
      · rw [hx0] at he
        norm_num at he
        linarith
      · exact (mul_eq_zero.mp hnzero).resolve_right hx0
    rw [hn0, zero_add] at he
    linarith

-- Two maximal graphs with disjoint domains can have an empty, nonmaximal sum.
example : (SetValuedOperator.normalCone ({0} : Set ℝ)).IsMaximallyMonotone ∧
    (SetValuedOperator.normalCone ({1} : Set ℝ)).IsMaximallyMonotone ∧
    ¬ ((SetValuedOperator.normalCone ({0} : Set ℝ)).add
      (SetValuedOperator.normalCone ({1} : Set ℝ))).IsMaximallyMonotone := by
  refine ⟨isMaximallyMonotone_normalCone (singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0), isMaximallyMonotone_normalCone (singleton_nonempty 1)
    isClosed_singleton (convex_singleton 1), fun hmax ↦ ?_⟩
  obtain ⟨x, u, ⟨a, ha, b, hb, he⟩, hx⟩ := hmax.exists_mem_resolvent one_pos 0
  have hx0 : x = 0 := mem_singleton_iff.mp ha.1
  have hx1 : x = 1 := mem_singleton_iff.mp hb.1
  norm_num [hx0] at hx1

private theorem abs_convex : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  change |a * x + b * y| ≤ a * |x| + b * |y|
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private theorem one_mem_abs_subdifferential {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) ∈ subdifferentialOn (fun y : ℝ ↦ |y|) univ x := by
  refine ⟨mem_univ _, fun y _ ↦ ?_⟩
  change |x| + (y - x) * 1 ≤ |y|
  rw [abs_of_nonneg hx, mul_one]
  linarith [le_abs_self y]

-- The full-domain second graph is multivalued at zero, rather than a single-valued field.
example : ∃ J : ℝ → ℝ, ((SetValuedOperator.normalCone (Ici 0)).add
    (subdifferentialOn (fun x : ℝ ↦ |x|) univ)).IsResolvent 1 J ∧
      ∀ z, J z = max 0 (z - 1) := by
  have hN := isMaximallyMonotone_normalCone (s := Ici (0 : ℝ)) ⟨0, by simp⟩
    isClosed_Ici (convex_Ici 0)
  have hepi : IsClosed {p : ℝ × ℝ | p.1 ∈ univ ∧ |p.1| ≤ p.2} := by
    simpa only [mem_univ, true_and] using isClosed_le continuous_fst.abs continuous_snd
  have hB := isMaximallyMonotone_subdifferentialOn abs_convex univ_nonempty hepi
  have hdom (x : ℝ) : (subdifferentialOn (fun y : ℝ ↦ |y|) univ x).Nonempty := by
    by_cases hx : 0 ≤ x
    · exact ⟨1, one_mem_abs_subdifferential hx⟩
    · refine ⟨-1, ⟨mem_univ _, fun y _ ↦ ?_⟩⟩
      change |x| + (y - x) * -1 ≤ |y|
      rw [abs_of_neg (lt_of_not_ge hx)]
      linarith [neg_le_abs y]
  have hmax := hN.add_of_forall_nonempty hB hdom
  obtain ⟨J, hJ⟩ := hmax.exists_isResolvent one_pos
  refine ⟨J, hJ, fun z ↦ ?_⟩
  apply (hJ.apply_eq_iff_residual_mem hmax.isMonotone one_pos).mpr
  simp only [inv_one, one_smul]
  by_cases hz : 1 ≤ z
  · rw [max_eq_right (sub_nonneg.mpr hz)]
    refine ⟨0, ⟨sub_nonneg.mpr hz, ?_⟩, 1,
      one_mem_abs_subdifferential (sub_nonneg.mpr hz), by linarith⟩
    simpa only [map_zero] using
      (OptimizationDynamics.zero_mem_normalCone (s := Ici 0) (x := z - 1))
  · rw [max_eq_left (by linarith : z - 1 ≤ 0)]
    refine ⟨z - 1, ⟨by simp, ?_⟩, 1, one_mem_abs_subdifferential le_rfl, by linarith⟩
    intro y hy
    change (y - 0) * (z - 1) ≤ 0
    rw [sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mem_Ici.mp hy) (by linarith)

end OptimizationDynamicsTest.MaximalSums
