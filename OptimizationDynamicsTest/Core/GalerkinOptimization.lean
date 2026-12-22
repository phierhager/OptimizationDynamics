/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OptimalControl.Galerkin
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# Uniform optimization through growing finite Galerkin spaces in infinite-dimensional ℓ²

The identity weak form acts on native ℓ²(ℕ;ℝ); trial n spans its first n+1
coordinate vectors. A nonzero forcing and a load/observation involving the first
two coordinates give different coarse and refined tracking problems. The coarse
optimum 1/2 is constrained, with nonzero gradient; every refined optimum is 2/5.
Actual first and second projected steps are computed, and original data derive a
common Lipschitz bound 5, error prefactor 10 and geometric factor below one for
all trial spaces. No discrete state, derivative, optimizer or trajectory is supplied.
-/

noncomputable section
open Set Filter Topology OptimizationDynamics OptimizationDynamics.OptimalControl
open OptimizationDynamics.PDE.Elliptic OptimizationDynamics.OptimalControl.Elliptic
namespace OptimizationDynamicsTest.GalerkinOptimization

private abbrev V := lp (fun _ : ℕ ↦ ℝ) 2
private def e (i : ℕ) : V := lp.single 2 i (1 : ℝ)
private def b : V := e 0 + e 1
private lemma norm_e (i : ℕ) : ‖e i‖ = 1 := by
  simpa only [e, norm_one] using lp.norm_single (E := fun _ : ℕ ↦ ℝ)
    (p := 2) (by norm_num : (0 : ENNReal) < 2) i (1 : ℝ)
private lemma inner_e01 : inner ℝ (e 0) (e 1) = 0 := by
  simp [e, lp.inner_single_left]
private lemma inner_e10 : inner ℝ (e 1) (e 0) = 0 := by
  rw [real_inner_comm]
  exact inner_e01
private lemma norm_b_sq : ‖b‖ ^ 2 = 2 := by
  rw [b, norm_add_sq_real, norm_e, norm_e, inner_e01]
  norm_num
private def form : V →L[ℝ] StrongDual ℝ V := innerSL ℝ
private lemma form_apply (x y : V) : form x y = inner ℝ x y := innerSL_apply_apply ℝ x y
private lemma coercivity_bound (v : V) : 1 * ‖v‖ * ‖v‖ ≤ form v v := by
  rw [one_mul, form_apply, real_inner_self_eq_norm_sq, pow_two]
private lemma coercive : IsCoercive form := ⟨1, by norm_num, coercivity_bound⟩

private def trial (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ e (i : ℕ))
private instance trial_finite (n : ℕ) : FiniteDimensional ℝ (trial n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
private instance trial_complete (n : ℕ) : CompleteSpace (trial n) :=
  FiniteDimensional.complete ℝ (trial n)
private lemma e0_mem (n : ℕ) : e 0 ∈ trial n :=
  Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
private lemma e1_mem {n : ℕ} (hn : 1 ≤ n) : e 1 ∈ trial n :=
  Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
private lemma b_mem {n : ℕ} (hn : 1 ≤ n) : b ∈ trial n :=
  (trial n).add_mem (e0_mem n) (e1_mem hn)

private lemma coarse_orthogonal (w : trial 0) : (innerSL ℝ (e 1)) (w : V) = 0 := by
  have hle : trial 0 ≤ (innerSL ℝ (e 1)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : i = (0 : Fin (0 + 1)) := Fin.eq_zero i
    subst i
    change (innerSL ℝ (e 1)) (e 0) = 0
    rw [innerSL_apply_apply ℝ]
    exact inner_e10
  exact hle w.property

private def B : ℝ →L[ℝ] StrongDual ℝ V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ b)
private def C : V →L[ℝ] ℝ := innerSL ℝ b
private def forcing : StrongDual ℝ V := innerSL ℝ b
private lemma load_apply (u : ℝ) : B u = u • innerSL ℝ b := by simp [B]
private lemma norm_B : ‖B‖ = ‖b‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    simp [load_apply, norm_smul, innerSL_apply_norm, mul_comm]
  · have hb := B.unit_le_opNorm (x := (1 : ℝ)) (by simp)
    simpa only [load_apply, one_smul, innerSL_apply_norm] using hb
private lemma norm_C : ‖C‖ = ‖b‖ := innerSL_apply_norm ℝ b
private lemma norm_forcing : ‖forcing‖ = ‖b‖ := innerSL_apply_norm ℝ b

private lemma coarse_state (r : ℝ) :
    (galerkinSolutionOperator form coercive (trial 0) (r • innerSL ℝ b) : V) = r • e 0 := by
  let y : trial 0 := ⟨r • e 0, (trial 0).smul_mem r (e0_mem 0)⟩
  have hy : y = galerkinSolutionOperator form coercive (trial 0) (r • innerSL ℝ b) := by
    apply solutionOperator_unique (restrictedForm form (trial 0))
      (isCoercive_restrictedForm form coercive (trial 0))
    intro w
    change form (r • e 0) (w : V) = r * (innerSL ℝ b) (w : V)
    rw [form_apply, innerSL_apply_apply ℝ]
    have ho := coarse_orthogonal w
    rw [innerSL_apply_apply ℝ] at ho
    rw [real_inner_smul_left, b, inner_add_left, ho, add_zero]
  exact congrArg (fun w : trial 0 ↦ (w : V)) hy.symm

private lemma fine_state {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    (galerkinSolutionOperator form coercive (trial n) (r • innerSL ℝ b) : V) = r • b := by
  let y : trial n := ⟨r • b, (trial n).smul_mem r (b_mem hn)⟩
  have hy : y = galerkinSolutionOperator form coercive (trial n) (r • innerSL ℝ b) := by
    apply solutionOperator_unique (restrictedForm form (trial n))
      (isCoercive_restrictedForm form coercive (trial n))
    intro w
    change form (r • b) (w : V) = r * (innerSL ℝ b) (w : V)
    rw [form_apply, innerSL_apply_apply ℝ, real_inner_smul_left]
  exact congrArg (fun w : trial n ↦ (w : V)) hy.symm

private lemma observation_apply (n : ℕ) (u : ℝ) :
    galerkinObservationMap form coercive (trial n) B C u = if n = 0 then u else 2 * u := by
  change C (galerkinSolutionOperator form coercive (trial n) (B u) : V) = _
  rw [load_apply]
  by_cases hn : n = 0
  · subst n
    rw [coarse_state]
    change (innerSL ℝ b) (u • e 0) = _
    rw [innerSL_apply_apply ℝ, real_inner_smul_right, b, inner_add_left,
      real_inner_self_eq_norm_sq, norm_e, inner_e10]
    norm_num
  · rw [fine_state (by omega : 1 ≤ n)]
    change (innerSL ℝ b) (u • b) = _
    rw [innerSL_apply_apply ℝ, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_b_sq]
    simp [hn, mul_comm]

private lemma observation_eq (n : ℕ) :
    galerkinObservationMap form coercive (trial n) B C =
      (if n = 0 then (1 : ℝ) else 2) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro u
  rw [observation_apply]
  by_cases hn : n = 0 <;> simp [hn]

private lemma target_eq (n : ℕ) :
    galerkinTarget form coercive (trial n) C forcing 3 = if n = 0 then 2 else 1 := by
  have hf := observation_apply n 1
  change C (galerkinSolutionOperator form coercive (trial n) (B 1) : V) = _ at hf
  rw [load_apply, one_smul] at hf
  unfold galerkinTarget forcing
  rw [hf]
  by_cases hn : n = 0 <;> norm_num [hn]

private lemma common_lipschitz : galerkinGradientLipschitz B C 1 1 = 5 := by
  unfold galerkinGradientLipschitz
  rw [norm_B, norm_C, div_one, ← pow_two, norm_b_sq]
  norm_num
private lemma common_error : galerkinControlErrorBound B C forcing 3 1 1 0 0 = 10 := by
  norm_num [galerkinControlErrorBound, norm_B, norm_C, norm_forcing, ← pow_two, norm_b_sq]

private lemma gradient_formula (n : ℕ) (u : ℝ) :
    trackingGradient (galerkinObservationMap form coercive (trial n) B C)
      (galerkinTarget form coercive (trial n) C forcing 3) 1 u =
        if n = 0 then 2 * u - 2 else 5 * u - 2 := by
  by_cases hn : n = 0
  · simp [trackingGradient, observation_eq, target_eq, hn, ContinuousLinearMap.adjoint_id]
    ring
  · simp [trackingGradient, observation_eq, target_eq, hn, ContinuousLinearMap.adjoint_id]
    ring

private def controls : Set ℝ := Icc 0 (1 / 2)
private def expected (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 2 / 5
private lemma expected_mem (n : ℕ) : expected n ∈ controls := by
  by_cases hn : n = 0 <;> norm_num [expected, controls, hn]

private lemma expected_min (n : ℕ) :
    IsMinOn (galerkinReducedObjective form coercive (trial n) B C forcing 3 1)
      controls (expected n) := by
  apply (isMinOn_trackingObjective_iff _ _ 1 (convex_Icc _ _) (by norm_num) (expected_mem n)).mpr
  refine ⟨expected_mem n, ?_⟩
  intro v hv
  change 0 ≤ (innerSL ℝ (trackingGradient _ _ 1 (expected n))) (v - expected n)
  rw [innerSL_apply_apply ℝ, gradient_formula]
  by_cases hn : n = 0
  · norm_num [expected, hn, Real.inner_apply]
    exact hv.2
  · norm_num [expected, hn]

private def path (n : ℕ) : ℕ → ℝ :=
  galerkinProjectedGradient form coercive (trial n) B C forcing 3 1 controls (1 / 32) 0
private lemma path_zero (n : ℕ) : path n 0 = 0 := rfl
private lemma path_succ (n k : ℕ) : path n (k + 1) = metricProjection controls
    (path n k - (1 / 32) * (if n = 0 then 2 * path n k - 2 else 5 * path n k - 2)) := by
  change trackingProjectedGradient _ _ _ _ _ _ (k + 1) = _
  rw [trackingProjectedGradient_succ, gradient_formula, smul_eq_mul]
  rfl

private lemma projection : IsMetricProjection controls (metricProjection controls) :=
  isMetricProjection_metricProjection ⟨0, by norm_num [controls]⟩
    isClosed_Icc.isComplete (convex_Icc _ _)

private lemma path_one (n : ℕ) : path n 1 = 1 / 16 := by
  change path n (0 + 1) = _
  rw [path_succ, path_zero]
  norm_num
  exact projection.apply_of_mem (by norm_num [controls])

example : path 0 2 = 31 / 256 := by
  change path 0 (1 + 1) = _
  rw [path_succ, path_one]
  norm_num
  exact projection.apply_of_mem (by norm_num [controls])

example {n : ℕ} (hn : 1 ≤ n) : path n 2 = 59 / 512 := by
  change path n (1 + 1) = _
  rw [path_succ, path_one, ite_eq_right (by omega)]
  norm_num
  exact projection.apply_of_mem (by norm_num [controls])

/-- The active coarse constraint and interior refined optimizer differ. -/
example : expected 0 = 1 / 2 ∧ expected 1 = 2 / 5 ∧ expected 0 ≠ expected 1 := by
  norm_num [expected]

example : trackingGradient (galerkinObservationMap form coercive (trial 0) B C)
    (galerkinTarget form coercive (trial 0) C forcing 3) 1 (expected 0) = -1 := by
  rw [gradient_formula]
  norm_num [expected]

/-- A common rate strictly below one, computed from the original coercivity and load norms. -/
example : projectedGradientFactor 1 5 (1 / 32) < 1 :=
  projectedGradientFactor_lt_one (μ := 1) (L := (5 : NNReal))
    (γ := 1 / 32) (by norm_num) (by norm_num)

/-- Actual projected iterates converge to the independently identified optimizer;
refinement changes both the optimizer and the iterates but not this error estimate. -/
example (n : ℕ) : Tendsto (path n) atTop (𝓝 (expected n)) ∧ ∀ k : ℕ,
    |path n k - expected n| ≤ (projectedGradientFactor 1 5 (1 / 32) : ℝ) ^ k * 10 := by
  obtain ⟨p, hp, hmin, ht, hr⟩ :=
    galerkinProjectedGradient_uniform_convergence form coercive (trial n) B C
      (c := 1) (by norm_num) coercivity_bound forcing 3
      (K := controls) isClosed_Icc (convex_Icc _ _)
      (u₀ := 0) (v := 0) (by norm_num [controls]) (by norm_num [controls])
      (α := 1) (by norm_num) (γ := 1 / 32) (by norm_num)
      (by rw [common_lipschitz]; norm_num)
  obtain ⟨q, _, huniq⟩ := existsUnique_tracking_minimizer
    (galerkinObservationMap form coercive (trial n) B C)
    (galerkinTarget form coercive (trial n) C forcing 3) 1
    (K := controls) (convex_Icc _ _) isClosed_Icc
    ⟨0, by norm_num [controls]⟩ (by norm_num)
  have heq : p = expected n := (huniq p ⟨hp, hmin⟩).trans
    (huniq (expected n) ⟨expected_mem n, expected_min n⟩).symm
  subst p
  refine ⟨ht, ?_⟩
  intro k
  simpa only [common_lipschitz, common_error, Real.norm_eq_abs, path,
    NNReal.coe_ofNat]
    using hr k

end OptimizationDynamicsTest.GalerkinOptimization
