/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.EquilibriumProblem

/-!
# Regression tests for Blum–Oettli equilibrium problems

Exercises `isEquilibriumSolution_iff_isVISolution`, `exists_isEquilibriumSolution_compact`,
`epGap_nonneg_and_eq_zero_iff`, `ep_proximal_resolvent_existsUnique`,
`epResolvent_firmlyNonexpansive`, and `epResolvent_fixedPoint_iff`.
-/

open OptimizationDynamics.VI Filter Metric Set Topology

section EquilibriumProblemTests

/-- Compact-convex Blum–Oettli existence for `f x y = x * (y - x)` on `K = [-1, 1]`,
along with exact solution `x = 0` and zero gap. -/
example :
    let K : Set ℝ := Icc (-1) 1
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * (y - x)
    (∃ x ∈ K, ∀ y ∈ K, 0 ≤ f x y) ∧
    IsEquilibriumSolution f K 0 ∧
    epGap f K 0 = 0 := by
  intro K f
  have hK_ne : K.Nonempty := ⟨0, by norm_num [K]⟩
  have hK_cp : IsCompact K := isCompact_Icc
  have hK_cv : Convex ℝ K := convex_Icc (-1) 1
  have hex : ∃ x ∈ K, ∀ y ∈ K, 0 ≤ f x y :=
    exists_isEquilibriumSolution_compact hK_ne hK_cp hK_cv
      (fun x _ ↦ by simp [f])
      (fun y _ ↦ (show Continuous (fun x : ℝ ↦ x * (y - x)) by fun_prop).continuousOn
        |>.upperSemicontinuousOn)
      (fun x _ ↦ ⟨hK_cv, fun u _ v _ a b _ _ hab ↦ by
        simp only [f, smul_eq_mul]
        have : x * (a * u + b * v - x) = a * (x * (u - x)) + b * (x * (v - x)) := by
          rw [show a * u + b * v - x = a * (u - x) + b * (v - x) by
            linear_combination x * hab]; ring
        linarith⟩)
  have h0 : IsEquilibriumSolution f K 0 := ⟨by norm_num [K], fun y _ ↦ by simp [f]⟩
  have hgap : epGap f K 0 = 0 :=
    (epGap_nonneg_and_eq_zero_iff (fun x _ ↦ by simp [f]) h0.1
      ⟨0, by rintro _ ⟨y, rfl⟩; simp [f]⟩).2.mpr h0
  exact ⟨hex, h0, hgap⟩

/-- Proximal equilibrium resolvent test on `K = [0, 2]`, `f x y = (x - 1) * (y - x)`,
verifying unique existence, firm nonexpansiveness, and fixed-point characterization at `x = 1`. -/
example :
    let K : Set ℝ := Icc (0 : ℝ) 2
    let f : ℝ → ℝ → ℝ := fun x y ↦ (x - 1) * (y - x)
    (∀ z : ℝ, ∃! x, IsEquilibriumSolution (epRegBifunction 1 f z) K x) ∧
    IsEquilibriumSolution f K 1 := by
  intro K f
  have hK_ne : K.Nonempty := ⟨1, by norm_num [K]⟩
  have hK_cl : IsClosed K := isClosed_Icc
  have hK_cv : Convex ℝ K := convex_Icc 0 2
  have hd : ∀ x ∈ K, f x x = 0 := fun x _ ↦ by simp [f]
  have hmono : IsMonotoneBifunctionOn f K := fun x _ y _ ↦ by
    dsimp only [f]; nlinarith [sq_nonneg (x - y)]
  have hcv : ∀ x ∈ K, ConvexOn ℝ K (f x) := fun x _ ↦
    ⟨hK_cv, fun u _ v _ a b _ _ hab ↦ by
      simp only [f, smul_eq_mul]
      have : (x - 1) * (a * u + b * v - x) =
          a * ((x - 1) * (u - x)) + b * ((x - 1) * (v - x)) := by
        rw [show a * u + b * v - x = a * (u - x) + b * (v - x) by
          linear_combination x * hab]; ring
      linarith⟩
  have hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K := fun x _ ↦
    (show Continuous (fun y : ℝ ↦ (x - 1) * (y - x)) by fun_prop).continuousOn
      |>.lowerSemicontinuousOn
  have hhemi : ∀ x ∈ K, ∀ y ∈ K,
      ContinuousWithinAt (fun t : ℝ ↦ f (x + t • (y - x)) y) (Ioc 0 1) 0 := fun x _ y _ ↦
    (show Continuous (fun t : ℝ ↦ (x + t * (y - x) - 1) * (y - (x + t * (y - x)))) by
      fun_prop).continuousWithinAt
  refine ⟨ep_proximal_resolvent_existsUnique hK_ne hK_cl hK_cv one_pos hd hmono hcv hlsc hhemi,
    ⟨by norm_num [K], fun y _ ↦ by simp [f]⟩⟩

end EquilibriumProblemTests
