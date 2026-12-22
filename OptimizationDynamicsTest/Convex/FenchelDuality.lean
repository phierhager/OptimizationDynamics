/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.FenchelRockafellar
import OptimizationDynamics.Prox.SubdifferentialCalculus
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Dual attainment without primal attainment and qualification boundaries

The tests retain extended-real infinite values, use an open effective domain, and construct
dual functionals without completeness. A convex boundary example proves that dual attainment
can fail when the local-domain qualification is unavailable.
-/

open Set Filter Topology OptimizationDynamics OptimizationDynamics.ConvexDuality
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.FenchelDuality

-- No completeness or finite-dimensionality is available for either normed space.
example {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (A : E →L[ℝ] K) :
    ∃ u : StrongDual ℝ K, fenchelDualValue (fun _ : E ↦ 0) univ
      (fun _ : K ↦ 0) univ A u = 0 := by
  obtain ⟨u, hu⟩ := exists_fenchelDualValue_eq_primal_of_continuousAt
    (convexOn_const 0 convex_univ) (convexOn_const 0 convex_univ) A (mem_univ (0 : E))
    (by simp) continuousAt_const
  exact ⟨u, by simpa [fenchelPrimalValue] using hu⟩

private theorem inv_convex : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x⁻¹) := by
  simpa only [zpow_neg_one] using (convexOn_zpow (𝕜 := ℝ) (-1))

private theorem inv_primalValue :
    fenchelPrimalValue (fun x : ℝ ↦ x⁻¹) (Ioi 0) (fun _ ↦ 0) univ
      (ContinuousLinearMap.id ℝ ℝ) = 0 := by
  apply le_antisymm ?_ ?_
  · have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 0) :=
      EReal.tendsto_coe.mpr tendsto_one_div_add_atTop_nhds_zero_nat
    apply ge_of_tendsto' hlim
    intro n
    have h := fenchelPrimalValue_le (f := fun x : ℝ ↦ x⁻¹) (g := fun _ : ℝ ↦ 0)
      (A := ContinuousLinearMap.id ℝ ℝ) (s := Ioi 0) (t := univ)
      (x := (n : ℝ) + 1) (by change 0 < (n : ℝ) + 1; positivity) (mem_univ _)
    simpa only [ContinuousLinearMap.id_apply, add_zero, one_div] using h
  · apply coe_le_fenchelPrimalValue_iff.mpr
    intro x hx _
    exact add_nonneg (inv_nonneg.mpr (mem_Ioi.mp hx).le) le_rfl

-- The reciprocal objective has no optimizer on its open domain, but its dual attains zero.
example : (∃ u : StrongDual ℝ ℝ, fenchelDualValue (fun x : ℝ ↦ x⁻¹) (Ioi 0)
    (fun _ ↦ 0) univ (ContinuousLinearMap.id ℝ ℝ) u = 0) ∧
    ∀ x ∈ Ioi (0 : ℝ), ¬ IsMinOn (fun y : ℝ ↦ y⁻¹) (Ioi 0) x := by
  constructor
  · obtain ⟨u, hu⟩ := exists_fenchelDualValue_eq_primal inv_convex
      (convexOn_const 0 convex_univ) (ContinuousLinearMap.id ℝ ℝ)
      (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      (Eventually.of_forall fun _ ↦ ⟨mem_univ _, le_rfl⟩)
    exact ⟨u, hu.trans inv_primalValue⟩
  · intro x hx hmin
    have hx' : 0 < x := mem_Ioi.mp hx
    have h := hmin (show x + 1 ∈ Ioi 0 by change 0 < x + 1; linarith)
    exact not_le.mpr ((inv_lt_inv₀ (by linarith : 0 < x + 1) hx').mpr (by linarith)) h

-- An unbounded-below primal has value -∞; the attained dual value is -∞ as well.
example : ∃ u : StrongDual ℝ ℝ, fenchelDualValue (fun x : ℝ ↦ x) univ
    (fun _ ↦ 0) univ (ContinuousLinearMap.id ℝ ℝ) u = ⊥ := by
  have hp : fenchelPrimalValue (fun x : ℝ ↦ x) univ (fun _ ↦ 0) univ
      (ContinuousLinearMap.id ℝ ℝ) = ⊥ := by
    apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro r
    have h := fenchelPrimalValue_le (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ 0)
      (A := ContinuousLinearMap.id ℝ ℝ) (x := r - 1) (mem_univ _) (mem_univ _)
    exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp only [add_zero]; linarith))
  have hf : ConvexOn ℝ univ (fun x : ℝ ↦ x) := convexOn_id convex_univ
  obtain ⟨u, hu⟩ := exists_fenchelDualValue_eq_primal hf (convexOn_const 0 convex_univ)
    (ContinuousLinearMap.id ℝ ℝ) (mem_univ (0 : ℝ))
    (Eventually.of_forall fun _ ↦ ⟨mem_univ _, le_rfl⟩)
  exact ⟨u, hu.trans hp⟩

-- Without feasible points the primal value is +∞, rather than a default real infimum.
example : fenchelPrimalValue (fun x : ℝ ↦ x) ∅ (fun _ ↦ 0) univ
    (ContinuousLinearMap.id ℝ ℝ) = ⊤ := by simp [fenchelPrimalValue]

private theorem boundary_dual_strict (u : StrongDual ℝ ℝ) :
    fenchelDualValue (fun _ : ℝ ↦ 0) {0} (fun x : ℝ ↦ -Real.sqrt x) (Ici 0)
      (ContinuousLinearMap.id ℝ ℝ) u < 0 := by
  let a := u 1
  let r := (|a| + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have he : (|a| + 1) * r = 1 := by
    dsimp [r]
    exact mul_inv_cancel₀ (by positivity)
  have hscale := congrArg (fun z : ℝ ↦ z * r) he
  have hval : 0 < a * r ^ 2 + r := by
    have hnonneg : 0 ≤ (a + |a|) * r ^ 2 :=
      mul_nonneg (by linarith [neg_abs_le a]) (sq_nonneg r)
    nlinarith [sq_pos_of_pos hr]
  have hu (z : ℝ) : u z = z * u 1 := by
    simpa only [smul_eq_mul, mul_one] using u.map_smul z (1 : ℝ)
  have hbound := apply_sub_le_fenchelConjugateOn (f := fun x : ℝ ↦ -Real.sqrt x)
    (s := Ici 0) (u := u) (x := r ^ 2) (sq_nonneg r)
  have hterm : u (r ^ 2) - -Real.sqrt (r ^ 2) = a * r ^ 2 + r := by
    rw [hu, Real.sqrt_sq hr.le]
    dsimp [a]
    ring
  rw [hterm] at hbound
  have hpos : (0 : EReal) < fenchelConjugateOn (fun x : ℝ ↦ -Real.sqrt x) (Ici 0) u :=
    (EReal.coe_pos.mpr hval).trans_le hbound
  have hneg := EReal.neg_lt_neg_iff.mpr hpos
  simpa [fenchelDualValue, fenchelConjugateOn] using hneg

-- Convex boundary objectives can have primal value zero and no dual optimizer at that value.
example : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ -Real.sqrt x) ∧
    (∀ M : ℝ, ¬ ∀ᶠ z : ℝ in 𝓝 0, z ∈ Ici 0 ∧ -Real.sqrt z ≤ M) ∧
    fenchelPrimalValue (fun _ : ℝ ↦ 0) {0} (fun x : ℝ ↦ -Real.sqrt x) (Ici 0)
      (ContinuousLinearMap.id ℝ ℝ) = 0 ∧
    ∀ u : StrongDual ℝ ℝ, fenchelDualValue (fun _ : ℝ ↦ 0) {0}
      (fun x : ℝ ↦ -Real.sqrt x) (Ici 0) (ContinuousLinearMap.id ℝ ℝ) u < 0 := by
  refine ⟨Real.strictConcaveOn_sqrt.concaveOn.neg, fun M hM ↦ ?_, ?_, boundary_dual_strict⟩
  · obtain ⟨z, hz, hmem⟩ := hM.exists_lt
    have hz' : 0 ≤ z := hmem.1
    linarith
  · simp [fenchelPrimalValue]

private theorem shifted_abs_convex (c : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ |x - c|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have he : a * x + b * y - c = a * (x - c) + b * (y - c) := by
    linear_combination c * hab
  change |a * x + b * y - c| ≤ a * |x - c| + b * |y - c|
  rw [he]
  calc
    |a * (x - c) + b * (y - c)| ≤ |a * (x - c)| + |b * (y - c)| := abs_add_le _ _
    _ = a * |x - c| + b * |y - c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

-- Both summands are nonsmooth. The qualified graph sum rule constructs their decomposition.
example : ∃ v ∈ subdifferentialOn (fun x : ℝ ↦ |x|) univ 0,
    ∃ w ∈ subdifferentialOn (fun x : ℝ ↦ |x - 1|) univ 0, v + w = -1 := by
  have hf : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) := by simpa using shifted_abs_convex 0
  have hM : ∀ᶠ z : ℝ in 𝓝 0, z ∈ univ ∧ |z - 1| ≤ 2 := by
    have hcont : Continuous (fun z : ℝ ↦ |z - 1|) := by fun_prop
    have hnear : ∀ᶠ z : ℝ in 𝓝 0, |z - 1| < 2 :=
      (hcont.tendsto 0).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ) - 1| < 2))
    exact hnear.mono fun _ hz ↦ ⟨mem_univ _, hz.le⟩
  have he := Prox.subdifferentialOn_add_eq_add hf (shifted_abs_convex 1) (mem_univ (0 : ℝ)) hM
  have hu : (-1 : ℝ) ∈ subdifferentialOn (fun x : ℝ ↦ |x| + |x - 1|) (univ ∩ univ) 0 := by
    refine ⟨by simp, fun y _ ↦ ?_⟩
    simp only [abs_zero, zero_sub, abs_neg, abs_one, zero_add, Real.inner_apply, sub_zero]
    linarith [neg_le_abs (y - 1), abs_nonneg y]
  rw [he] at hu
  exact hu

end OptimizationDynamicsTest.FenchelDuality
