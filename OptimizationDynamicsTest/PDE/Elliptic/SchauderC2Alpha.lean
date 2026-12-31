/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.SchauderC2Alpha

/-! # Tests for `OptimizationDynamics.PDE.Elliptic.SchauderC2Alpha`

Instantiates:
1. `schauder_const_coeff_global` on the 2D Laplacian `A = I₂` with `α = 1/2`.
2. `schauder_interior_variable_coeff` on the 2D variable-coefficient elliptic operator
   `L u(x) = (2 + sin x₀) Δu(x)` on `closedBall 0 1` with `α = 1/2`, `λ = 1`, `Λ = 3`.
3. `schauder_alpha_zero_fails` confirming sharpness at `α = 0` on `ℝ²`.
4. `harmonic_gradient_estimate` on the 2D linear harmonic function `w(x) = x₀`.
-/

open Metric
open OptimizationDynamics.PDE.Elliptic.SchauderC2Alpha
open OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp
open scoped SchwartzMap

namespace OptimizationDynamicsTest.PDE.Elliptic.SchauderC2Alpha

/-- Concrete 2D instantiation of `schauder_const_coeff_global` for `A = I₂`, `α = 1/2`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 u →
    (∀ i j, HasHolderBound (1 / 2) Set.univ (coordHess i j u)) →
    hessHolderSemi (1 / 2) Set.univ u ≤
      C * holderSemi (1 / 2) Set.univ (constEllipticOp (1 : Matrix (Fin 2) (Fin 2) ℝ) u) := by
  obtain ⟨C, hC, h⟩ := schauder_const_coeff_global (d := 2) (by decide)
    (α := 1 / 2) (lam := 1) (Lam := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC, fun u hu hH ↦ h 1 ?_ u hu hH⟩
  refine ⟨by norm_num, le_rfl, Matrix.isSymm_one, fun ξ ↦ ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, one_mul, Matrix.one_apply_eq, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne, zero_mul, add_zero, one_ne_zero, zero_add]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete 2D instantiation of `schauder_interior_variable_coeff` for
`L u(x) = (2 + sin x₀) Δu(x)` on `closedBall 0 1`, `α = 1/2`, `λ = 1`, `Λ = 3`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 u →
    (∀ i j, HasHolderBound (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (coordHess i j u)) →
    hessHolderSemi (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) u ≤
      C * (holderNorm (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (varEllipticOp
          (fun i j x ↦ if i = j then 2 + Real.sin (x.ofLp 0) else 0)
          (fun _ _ ↦ 0) (fun _ ↦ 0) u) +
        supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) u) := by
  let a : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i j x ↦ if i = j then 2 + Real.sin (x.ofLp 0) else 0
  have ha_ell : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      IsUniformEllipticMat 1 3 (fun i j ↦ a i j x) := fun x _ ↦ by
    refine ⟨by norm_num, by norm_num, ?_, fun ξ ↦ ?_⟩
    · ext i j; change a j i x = a i j x; simp [a, eq_comm]
    · have hs := Real.sin_mem_Icc (x.ofLp 0)
      have hval : ∑ i : Fin 2, ∑ j : Fin 2, a i j x * ξ i * ξ j =
          (2 + Real.sin (x.ofLp 0)) * ∑ i : Fin 2, ξ i ^ 2 := by
        simp [a]; ring
      rw [hval]
      have hsq : 0 ≤ ∑ i : Fin 2, ξ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hsin_hol : ∀ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ closedBall 0 1 → y ∈ closedBall 0 1 →
      |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) :=
    fun x y hx hy ↦ by
      have hlip : |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ ‖x - y‖ := by
        calc |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)|
            ≤ |x.ofLp 0 - y.ofLp 0| := Real.abs_sin_sub_sin_le _ _
          _ = |(x - y).ofLp 0| := rfl
          _ ≤ ‖x - y‖ := abs_ofLp_le_norm (x - y) 0
      have hxy : ‖x - y‖ ≤ 2 := by
        rw [mem_closedBall, dist_zero_right] at hx hy
        linarith [norm_sub_le x y]
      have hp : ‖x - y‖ ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        have h1 : ‖x - y‖ = ‖x - y‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]; norm_num
        have h2 : ‖x - y‖ ^ (1 / 2 : ℝ) ≤ 2 := by
          calc ‖x - y‖ ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (norm_nonneg _) hxy (by norm_num)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc ‖x - y‖ = ‖x - y‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := h1
          _ ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _)
      exact hlip.trans hp
  have ha_hol : ∀ i j,
      HasHolderBound (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (a i j) ∧
      holderNorm (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (a i j) ≤ 5 :=
    fun i j ↦ by
      by_cases hij : i = j
      · have hH : HasHolderBound (1 / 2) (closedBall 0 1) (a i j) :=
          ⟨2, by norm_num, fun x hx y hy ↦ by
            simp only [a, hij, ↓reduceIte, add_sub_add_left_eq_sub]
            exact hsin_hol x y hx hy⟩
        refine ⟨hH, ?_⟩
        unfold holderNorm
        have hsup : supNormOn (closedBall 0 1) (a i j) ≤ 3 := by
          unfold supNormOn
          refine csSup_le ⟨|a i j 0|, 0, mem_closedBall_self zero_le_one, rfl⟩ ?_
          rintro _ ⟨x, _, rfl⟩
          simp only [a, hij, ↓reduceIte]
          have hs := Real.sin_mem_Icc (x.ofLp 0)
          rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
        have hsemi : holderSemi (1 / 2) (closedBall 0 1) (a i j) ≤ 2 :=
          holderSemi_le_of_bound (by norm_num) fun x hx y hy ↦ by
            simp only [a, hij, ↓reduceIte, add_sub_add_left_eq_sub]
            exact hsin_hol x y hx hy
        linarith
      · have h0 : a i j = fun _ ↦ 0 := funext fun _ ↦ by simp [a, hij]
        rw [h0]
        refine ⟨hasHolderBound_const _ 0 _, ?_⟩
        unfold holderNorm
        rw [holderSemi_const, add_zero]
        have hsup : supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (fun _ ↦ (0 : ℝ)) = 0 := by
          unfold supNormOn
          have : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ |(0 : ℝ)|) '' closedBall 0 1 = {0} := by
            ext t; constructor
            · rintro ⟨_, _, rfl⟩; simp
            · rintro rfl; exact ⟨0, mem_closedBall_self zero_le_one, by simp⟩
          rw [this, csSup_singleton]
        linarith
  exact schauder_interior_variable_coeff (d := 2) (by decide)
    (α := 1 / 2) (lam := 1) (Lam := 3) (K := 5) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha_ell ha_hol
    (fun _ ↦ ⟨hasHolderBound_const _ 0 _, by
      unfold holderNorm; rw [holderSemi_const, add_zero]
      have : supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (0 : ℝ)) = 0 := by
        unfold supNormOn
        have heq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ |(0 : ℝ)|) '' closedBall 0 1 = {0} := by
          ext t; constructor
          · rintro ⟨_, _, rfl⟩; simp
          · rintro rfl; exact ⟨0, mem_closedBall_self zero_le_one, by simp⟩
        rw [heq, csSup_singleton]
      linarith⟩)
    ⟨hasHolderBound_const _ 0 _, by
      unfold holderNorm; rw [holderSemi_const, add_zero]
      have : supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (0 : ℝ)) = 0 := by
        unfold supNormOn
        have heq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ |(0 : ℝ)|) '' closedBall 0 1 = {0} := by
          ext t; constructor
          · rintro ⟨_, _, rfl⟩; simp
          · rintro rfl; exact ⟨0, mem_closedBall_self zero_le_one, by simp⟩
        rw [heq, csSup_singleton]
      linarith⟩

/-- Sharpness check at `α = 0` on `ℝ²`: no uniform `L^∞` Hessian bound exists. -/
example (C : ℝ) : ∃ u : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
    MeasureTheory.eLpNorm (schwartzLaplacianReal u) ⊤ MeasureTheory.volume < ⊤ ∧
    ENNReal.ofReal C * MeasureTheory.eLpNorm (schwartzLaplacianReal u) ⊤ MeasureTheory.volume <
      MeasureTheory.eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤
        MeasureTheory.volume :=
  schauder_alpha_zero_fails C

/-- Sanity check of Bernstein's harmonic gradient estimate on `w(x) = x₀` in `ℝ²`. -/
example : (1 : ℝ) ≤ (2 * (2 : ℝ) + 13) * 1 ^ 2 / 1 ^ 2 := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
  have hw_eq : w = fun x ↦ innerSL ℝ (stdBasis 2 0) x :=
    funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm, inner_stdBasis]
  have hw_c3 : ContDiff ℝ 3 w := by rw [hw_eq]; exact (innerSL ℝ (stdBasis 2 0)).contDiff
  have hd1 : ∀ j x, coordDeriv j w x = if j = 0 then 1 else 0 := fun j x ↦ by
    change fderiv ℝ w x (stdBasis 2 j) = _
    rw [hw_eq, (innerSL ℝ (stdBasis 2 0)).fderiv, innerSL_apply_apply,
      real_inner_comm, inner_stdBasis]
    simp [stdBasis, eq_comm]
  have hharm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, coordLap w x = 0 := fun x _ ↦ by
    unfold coordLap coordHess
    simp_rw [show ∀ j, coordDeriv j w = fun _ ↦ if j = 0 then (1 : ℝ) else 0 from
      fun j ↦ funext (hd1 j)]
    simp [coordDeriv]
  have hbd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |w x| ≤ 1 := fun x hx ↦
    (abs_ofLp_le_norm x 0).trans (by simpa [mem_closedBall, dist_zero_right] using hx)
  have hg := harmonic_gradient_estimate (d := 2) (w := w) (x₀ := 0) (R := 1) (M := 1)
    zero_lt_one zero_le_one hw_c3 hharm hbd
  simpa [hd1] using hg

/-- Concrete 2D instantiation of `schauder_interior_variable_coeff_full` for the Laplacian
on `ball 0 1`, bounding the full `C^{2,1/2}` norm on `closedBall 0 (1/4)` from local
`ContDiffOn ℝ 2 u (ball 0 1)`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) →
    (∀ i j, HasHolderBound (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * 1 / 3))
      (coordHess i j u)) →
    supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) u +
      gradSupNorm (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) u +
      gradHolderSemi (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) u +
      hessSupNorm (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) u +
      hessHolderSemi (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) u ≤
      C * (holderNorm (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * 1 / 3))
        (varEllipticOp (fun i j _ ↦ if i = j then (1 : ℝ) else 0)
          (fun _ _ ↦ 0) (fun _ ↦ 0) u) +
        supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * 1 / 3)) u) := by
  have hconst_le : ∀ v : ℝ, |v| ≤ 1 →
      HasHolderBound (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ v) ∧
      holderNorm (1 / 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ v) ≤ 1 :=
    fun v hv ↦ by
      refine ⟨hasHolderBound_const _ v _, ?_⟩
      unfold holderNorm
      rw [holderSemi_const, add_zero]
      have : supNormOn (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ v) = |v| := by
        unfold supNormOn
        have heq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ |v|) '' closedBall 0 1 = {|v|} := by
          ext t; constructor
          · rintro ⟨_, _, rfl⟩; simp
          · rintro rfl; exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
        rw [heq, csSup_singleton]
      rw [this]; exact hv
  exact schauder_interior_variable_coeff_full (d := 2) (by decide)
    (α := 1 / 2) (lam := 1) (Lam := 1) (K := 1) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun _ _ ↦ ⟨by norm_num, le_rfl,
      by ext i j; change (if j = i then (1 : ℝ) else 0) = _; simp [eq_comm],
      fun ξ ↦ by
        simp only [Fin.sum_univ_two, Fin.isValue, one_mul, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact ⟨by nlinarith, by nlinarith⟩⟩)
    (fun i j ↦ by
      by_cases hij : i = j
      · simpa [hij] using hconst_le 1 (by norm_num)
      · simpa [hij] using hconst_le 0 (by norm_num))
    (fun _ ↦ hconst_le 0 (by norm_num))
    (hconst_le 0 (by norm_num))

end OptimizationDynamicsTest.PDE.Elliptic.SchauderC2Alpha
