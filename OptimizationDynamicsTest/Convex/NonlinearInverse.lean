/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.BrowderMinty
import OptimizationDynamics.Operator.Minty

/-!
# Nonlinear inverse and constrained solution-map regressions

A cubic field supplies an inverse even though its coefficient is not globally Lipschitz.
A boundary normal cancels a nonzero dual residual in a constrained VI. A cubic rank-one
perturbation of the Riesz map exercises the inverse theorem in an arbitrary real Hilbert space.
-/

open Set OptimizationDynamics

namespace OptimizationDynamicsTest.NonlinearInverse

private theorem cube_pair_nonneg (a b : ℝ) : 0 ≤ (a ^ 3 - b ^ 3) * (a - b) := by
  have hpos : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) hpos]

private noncomputable def cubicDual (x : ℝ) : StrongDual ℝ ℝ :=
  (x ^ 3 + x) • ContinuousLinearMap.id ℝ ℝ

private theorem cubic_strong : IsStronglyMonotoneOn 1 cubicDual univ := by
  intro x _ y _
  simp only [cubicDual, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, one_mul]
  nlinarith [cube_pair_nonneg x y]

-- Direct Browder–Minty surjectivity also handles the coercive field x ↦ x³.
example : ∀ p : ℝ, ∃ x : ℝ, x ^ 3 = p := by
  let F : ℝ → StrongDual ℝ ℝ := fun x ↦ x ^ 3 • ContinuousLinearMap.id ℝ ℝ
  have hm : IsMonotoneOn F univ := by
    intro x _ y _
    simp only [F, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [cube_pair_nonneg x y]
  have hco : VI.IsPairingCoerciveOn F univ 0 := by
    intro c
    refine ⟨max 1 c, fun x _ hx ↦ ?_⟩
    have hdist : max 1 c ≤ |x| := by simpa only [Real.dist_eq, sub_zero] using hx
    have hr : 1 ≤ |x| := (le_max_left _ _).trans hdist
    have hlarge : c ≤ |x| := (le_max_right _ _).trans hdist
    have hpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hr
    have hsq : 1 ≤ x * x := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    change c ≤ (x ^ 3 • ContinuousLinearMap.id ℝ ℝ) (x - 0) / dist x 0
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.dist_eq, sub_zero]
    apply (le_div_iff₀ hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlarge (abs_nonneg x), sq_abs x,
      mul_nonneg (sub_nonneg.mpr hsq) (mul_self_nonneg x)]
  have hsurj := browder_minty_surjective hm
    (ContinuousOn.isHemicontinuousOn convex_univ (by dsimp [F]; fun_prop)) hco
  intro p
  obtain ⟨x, hx⟩ := hsurj (p • ContinuousLinearMap.id ℝ ℝ)
  exact ⟨x, by simpa [F] using congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hx⟩

example : ∃ g : StrongDual ℝ ℝ → ℝ,
    (∀ p : ℝ, (g (p • ContinuousLinearMap.id ℝ ℝ)) ^ 3 +
      g (p • ContinuousLinearMap.id ℝ ℝ) = p) ∧ LipschitzWith 1 g := by
  obtain ⟨g, -, hright, hlip⟩ := exists_lipschitz_inverse_of_isStronglyMonotoneOn
    (by norm_num : (0 : ℝ) < 1) cubic_strong
    (ContinuousOn.isHemicontinuousOn convex_univ (by unfold cubicDual; fun_prop))
  refine ⟨g, fun p ↦ ?_, by simpa using hlip⟩
  simpa [cubicDual] using congrArg (fun L : StrongDual ℝ ℝ ↦ L 1)
    (hright (p • ContinuousLinearMap.id ℝ ℝ))

-- The preceding cubic example is outside every finite global Lipschitz bound.
example : ∀ L : NNReal, ¬ LipschitzWith L (fun x : ℝ ↦ x ^ 3 + x) := by
  intro L hL
  let x : ℝ := (L : ℝ) + 2
  have hpos : 0 < x := by dsimp [x]; positivity
  have hone : 1 ≤ x := by dsimp [x]; linarith [L.coe_nonneg]
  have hlarge : (L : ℝ) < x := by dsimp [x]; linarith
  have hupper : x ^ 3 + x ≤ (L : ℝ) * x := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ x ^ 3 + x), abs_of_pos hpos] using
      hL.dist_le_mul x 0
  have hcube : x * x ≤ x ^ 3 := by
    nlinarith [mul_nonneg (mul_self_nonneg x) (sub_nonneg.mpr hone)]
  have hlower : (L : ℝ) * x < x * x := mul_lt_mul_of_pos_right hlarge hpos
  nlinarith

-- The cubic graph is maximal without a Lipschitz bound; Minty constructs its resolvent.
example : ∃ J : ℝ → ℝ, (SetValuedOperator.ofFunction (fun x ↦ x ^ 3)).IsResolvent 1 J ∧
    ∀ z, (J z) ^ 3 + J z = z := by
  have hm : (SetValuedOperator.ofFunction (fun x : ℝ ↦ x ^ 3)).IsMonotone := by
    rintro x y u v rfl rfl
    simpa only [Real.inner_apply] using cube_pair_nonneg x y
  have hmax := SetValuedOperator.isMaximallyMonotone_of_hemicontinuous hm
    (ContinuousOn.isHemicontinuousOn convex_univ (by fun_prop))
  obtain ⟨J, hJ⟩ := hmax.exists_isResolvent (by norm_num : (0 : ℝ) < 1)
  refine ⟨J, hJ, fun z ↦ ?_⟩
  obtain ⟨u, hu, he⟩ := hJ z
  change u = (J z) ^ 3 at hu
  subst u
  simpa only [one_smul, add_comm] using he.symm

private noncomputable def identityDual (x : ℝ) : StrongDual ℝ ℝ :=
  x • ContinuousLinearMap.id ℝ ℝ

example : ∃ z, VI.IsVISolution (fun x ↦ identityDual x + ContinuousLinearMap.id ℝ ℝ)
    (Ici 0) z ∧ z = 0 := by
  have hs : IsStronglyMonotoneOn 1 identityDual (Ici 0) := by
    intro x _ y _
    simp only [identityDual, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, one_mul]
    nlinarith
  obtain ⟨g, hg, -⟩ := VI.exists_lipschitz_solutionMap (convex_Ici 0) isClosed_Ici
    ⟨0, le_rfl⟩ (by norm_num : (0 : ℝ) < 1) hs
    (ContinuousOn.isHemicontinuousOn (convex_Ici 0) (by unfold identityDual; fun_prop))
  let p : StrongDual ℝ ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hn : (-ContinuousLinearMap.id ℝ ℝ) ∈ VI.normalCone (Ici 0) (0 : ℝ) := by
    intro y hy
    have hy' : (0 : ℝ) ≤ y := mem_Ici.mp hy
    simpa using neg_nonpos.mpr hy'
  have hbound := (hg p).norm_sub_le_normalResidual (mem_Ici.mpr le_rfl) hn
    (by norm_num : (0 : ℝ) < 1) hs
  have hzero : ‖g p‖ ≤ 0 := by simpa [identityDual, p] using hbound
  refine ⟨g p, ?_, norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))⟩
  simpa [p] using hg p

-- No finite-dimensionality or boundedness of the domain is available for this nonlinear field.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : H) : ∃ g : StrongDual ℝ H → H,
    (∀ p, innerSL ℝ (g p) + (inner ℝ v (g p)) ^ 3 • innerSL ℝ v = p) ∧
    LipschitzWith 1 g := by
  let F : H → StrongDual ℝ H := fun x ↦ innerSL ℝ x + (inner ℝ v x) ^ 3 • innerSL ℝ v
  have hs : IsStronglyMonotoneOn 1 F univ := by
    intro x _ y _
    have hdiff : F x - F y = innerSL ℝ (x - y) +
        ((inner ℝ v x) ^ 3 - (inner ℝ v y) ^ 3) • innerSL ℝ v := by
      dsimp [F]
      rw [map_sub, sub_smul]
      abel
    rw [hdiff, add_apply, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, innerSL_apply_apply, inner_sub_right, one_mul]
    exact le_add_of_nonneg_right (cube_pair_nonneg _ _)
  obtain ⟨g, -, hright, hlip⟩ := exists_lipschitz_inverse_of_isStronglyMonotoneOn
    (by norm_num : (0 : ℝ) < 1) hs
    (ContinuousOn.isHemicontinuousOn convex_univ (by dsimp [F]; fun_prop))
  exact ⟨g, hright, by simpa using hlip⟩

end OptimizationDynamicsTest.NonlinearInverse
