/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau

/-!
# Regression tests for weakly convex optimization, Moreau envelopes, subgradient, and prox-linear

Exercises `composite_isWeaklyConvexOn`, `hasGradientAt_moreauEnvelope_weaklyConvex`,
`proximalPoint_near_stationary`, `subgradient_weakly_convex_moreau_rate`, and
`proxLinear_step_mapping_rate`.
-/

open Filter Set Topology OptimizationDynamics OptimizationDynamics.Prox
open scoped InnerProductSpace

noncomputable section WeaklyConvexMoreauTests

private def fNegQuad (x : ℝ) : ℝ := -(1 / 2 : ℝ) * x ^ 2

private lemma fNegQuad_isWeaklyConvex : IsWeaklyConvexOn (1 : ℝ) univ fNegQuad := by
  have heq : (fun x : ℝ ↦ fNegQuad x + (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x; simp [fNegQuad]
  rw [IsWeaklyConvexOn, heq]
  exact convexOn_const 0 convex_univ

theorem ex_composite_isWeaklyConvex :
    IsWeaklyConvexOn (1 : ℝ) univ (fun x : ℝ ↦ (-((1 / 2 : ℝ) * x ^ 2)) + (0 : ℝ)) := by
  simpa only [one_mul] using composite_isWeaklyConvexOn (f := fun u : ℝ ↦ -u)
    (c := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2)
    (Dc := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ)
    (r := fun _ ↦ 0) (s := univ) (Lf := 1) (Lc := 1) convex_univ
    ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by
      have ha : a = 1 - b := by linarith
      rw [ha]; simp only [smul_eq_mul]; ring_nf; rfl⟩
    zero_le_one
    (fun u v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact le_of_eq (by rw [← abs_neg, neg_sub]; ring_nf))
    (fun z ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z := by
        have h1 := (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)
        exact h1.congr_deriv (by ring)
      convert hd.hasFDerivAt using 1
      ext; simp)
    (fun x y ↦ by
      rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, one_mul])
    (convexOn_const 0 convex_univ)

theorem ex_moreauEnvelope_weaklyConvex_grad :
    (2 : ℝ) ∈ proximalPoints (1 / 2 : ℝ) fNegQuad univ (1 : ℝ) ∧
      HasGradientAt (moreauEnvelope (1 / 2 : ℝ) fNegQuad univ) (-2 : ℝ) (1 : ℝ) := by
  have hJ : (subdifferentialOn (fun z : ℝ ↦ fNegQuad z + (1 : ℝ) / 2 * ‖z‖ ^ 2) univ).IsResolvent
      ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * 1)) id := by
    intro z
    rw [← proximalPoints_eq_resolvent_subdifferentialOn fNegQuad_isWeaklyConvex (by norm_num)]
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    dsimp [proximalObjective, fNegQuad]
    simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, sq_abs]
    norm_num
    nlinarith [sq_nonneg (y - z)]
  have hres := hasGradientAt_moreauEnvelope_weaklyConvex fNegQuad_isWeaklyConvex
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hJ (1 : ℝ)
  have h1 : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
  have h2 : (2 : ℝ) * (1 - 2) = -2 := by norm_num
  simpa [h1, h2] using hres

theorem ex_proximalPoint_near_stationary :
    ((1 / 2 : ℝ)⁻¹ • ((1 : ℝ) - 2)) ∈ weakSubdifferentialOn (1 : ℝ) fNegQuad univ (2 : ℝ) := by
  have hmem : (2 : ℝ) ∈ proximalPoints (1 / 2 : ℝ) fNegQuad univ (1 : ℝ) := by
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    dsimp [proximalObjective, fNegQuad]
    simp only [sq_abs]
    nlinarith [sq_nonneg (y - 2)]
  exact (proximalPoint_near_stationary convex_univ fNegQuad_isWeaklyConvex
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hmem).1

theorem ex_subgradient_weakly_convex_rate :
    ∃ k < 1, ‖(1 / 2 : ℝ)⁻¹ • ((0 : ℝ) - 0)‖ ^ 2 ≤
      (moreauEnvelope (1 / 2 : ℝ) fNegQuad univ 0 - 0) /
          (((1 : ℕ) : ℝ) * 1 * (1 - (1 / 2 : ℝ) * 1)) +
        ((1 : ℝ) ^ 2 * 1) / (2 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * 1)) := by
  have hprox0 : (0 : ℝ) ∈ proximalPoints (1 / 2 : ℝ) fNegQuad univ (0 : ℝ) := by
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    dsimp [proximalObjective, fNegQuad]
    simp only [sq_abs]
    nlinarith [sq_nonneg y]
  have hg0 : (0 : ℝ) ∈ weakSubdifferentialOn (1 : ℝ) fNegQuad univ (0 : ℝ) := by
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    dsimp [fNegQuad]
    simp only [conj_trivial, mul_zero, add_zero, sub_zero, sq_abs]
    nlinarith [sq_nonneg y]
  have he0 : moreauEnvelope (1 / 2 : ℝ) fNegQuad univ 0 = 0 := by
    rw [moreauEnvelope_eq_of_mem_proximalPoints hprox0]
    simp [proximalObjective, fNegQuad]
  exact subgradient_weakly_convex_moreau_rate (N := 1) (x := fun _ ↦ 0) (xHat := fun _ ↦ 0)
    (g := fun _ ↦ 0) (ρ := 1) (lam := 1 / 2) (α := 1) (L := 1) (lb := 0)
    one_pos convex_univ fNegQuad_isWeaklyConvex (by norm_num) (by norm_num) one_pos
    (fun _ ↦ hprox0) (fun _ ↦ hg0) (fun _ ↦ by norm_num)
    (fun _ y _ ↦ by simp [sq_nonneg y]) (by rw [he0])

theorem ex_proxLinear_step_mapping_rate :
    ∃ k < 1, ‖(1 : ℝ) • ((0 : ℝ) - 0)‖ ^ 2 ≤
      (2 * (1 : ℝ) ^ 2 / (2 * 1 - 1 * 0)) * ((|(0 : ℝ)| + 0 - 0) / ((1 : ℕ) : ℝ)) := by
  exact proxLinear_step_mapping_rate (f := fun u : ℝ ↦ |u|) (c := fun x : ℝ ↦ x)
    (Dc := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (r := fun _ ↦ 0) (s := univ)
    (Lf := 1) (Lc := 0) (μ := 1) (lb := 0) (x := fun _ ↦ 0) (N := 1)
    one_pos convex_univ
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
      simp only [smul_eq_mul]
      calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = a * |u| + b * |v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
    zero_le_one
    (fun u v ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_abs_sub_abs_le u v)
    (fun z ↦ hasFDerivAt_id z)
    (fun _ _ ↦ by simp)
    (convexOn_const 0 convex_univ) one_pos (by norm_num)
    (fun _ ↦ mem_univ _)
    (fun _ y _ ↦ by
      dsimp [proxLinearModel]
      simp only [sub_zero, zero_add, sq_abs, abs_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      positivity)
    (by norm_num)

end WeaklyConvexMoreauTests
