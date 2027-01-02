/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.Semiconcavity
import OptimizationDynamics.PDE.HamiltonJacobi.HopfLaxViscosity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Smoke tests for Cannarsa–Sinestrari semiconcavity, Hopf–Lax regularizing effect,
superdifferential calculus, `C^{1,1}` differentiability, and Weak KAM critical values.
-/

open OptimizationDynamics OptimizationDynamics.PDE.HamiltonJacobi Set
open scoped InnerProductSpace NNReal

section SemiconcavitySmoke

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic Lagrangian `L(v) = ‖v‖² / 2` is `1`-semiconcave, so `hopfLax L t g` is
`(1 / t)`-semiconcave for every `t > 0` and every Lipschitz initial condition `g`. -/
example {g : H → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {t : ℝ} (ht : 0 < t) :
    IsSemiconcaveWith (1 / t) (hopfLax (fun v : H ↦ ‖v‖ ^ 2 / 2) t g) := by
  have hL : IsSemiconcaveWith 1 (fun v : H ↦ ‖v‖ ^ 2 / 2) := by
    have h := isSemiconcaveWith_half_norm_sq (H := H) 1
    simpa [div_eq_mul_inv, mul_comm] using h
  have hsup : IsSuperlinear (fun v : H ↦ ‖v‖ ^ 2 / 2) := by
    intro R
    refine ⟨R ^ 2 / 2, fun v ↦ ?_⟩
    have h : 0 ≤ (‖v‖ - R) ^ 2 / 2 := by positivity
    linarith
  exact hopfLax_isSemiconcaveWith_of_lagrangian hL ht
    (fun x ↦ bddBelow_hopfLax_of_superlinear_lipschitz hsup hg ht x)

/-- Superdifferential of `u(x) = -|x|` at `0` contains the entire interval `[-1, 1]`. -/
example {p : ℝ} (hp : |p| ≤ 1) : p ∈ superdiff (fun x : ℝ ↦ -|x|) 0 := by
  have hsc : IsSemiconcaveWith 0 (fun x : ℝ ↦ -|x|) := by
    refine isSemiconcaveWith_zero_of_concaveOn ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  rw [mem_superdiff_iff_mem_semiconcaveSuperdiff hsc 0 p]
  intro y
  simp only [abs_zero, neg_zero, sub_zero, zero_add, zero_div, zero_mul, add_zero,
    RCLike.inner_apply, conj_trivial]
  have h1 : |p * y| ≤ |y| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg y)).trans (by ring_nf; rfl)
  linarith [(abs_le.mp h1).1]

/-- For `u(x) = ‖x‖² / 2`, `superdiff u x = {x}` everywhere. -/
example (x : H) : superdiff (fun z : H ↦ ‖z‖ ^ 2 / 2) x = {x} := by
  have h1 : HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
    have hi := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
    refine (hi.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq z).symm)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, id_eq, real_inner_comm v x]
    ring
  have h2 : HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ x) x := by
    have hmul : HasFDerivAt (fun z : H ↦ (2 : ℝ)⁻¹ * ‖z‖ ^ 2)
        ((2 : ℝ)⁻¹ • innerSL ℝ ((2 : ℝ) • x)) x := h1.const_mul (2 : ℝ)⁻¹
    refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by ring)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [_root_.smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  exact superdiff_eq_singleton_of_hasFDerivAt h2

/-- Weak KAM trivial Lagrangian `L(v) = |v|`: `u ≡ 0` is a Weak KAM solution with critical
value `c = 0`, and every closed cycle has nonnegative action. -/
example {N : ℕ} (γ : ℕ → ℝ) (hclosed : γ N = γ 0) :
    IsWeakKAMSolution (fun v : ℝ ↦ |v|) 0 (fun _ ↦ 0) ∧
    0 ≤ ∑ k ∈ Finset.range N, (|γ (k + 1) - γ k| + 0) := by
  have hsol : IsWeakKAMSolution (fun v : ℝ ↦ |v|) 0 (fun _ ↦ 0) := by
    intro x
    unfold laxOleinik
    simp only [add_zero]
    refine le_antisymm ?_ (le_ciInf fun y ↦ abs_nonneg _)
    have hbd : BddBelow (range fun y : ℝ ↦ |x - y|) := ⟨0, by rintro _ ⟨y, rfl⟩; exact abs_nonneg _⟩
    exact (ciInf_le hbd x).trans (by simp)
  have hdom : IsDominatedAction (fun v : ℝ ↦ |v|) 0 (fun _ ↦ 0) :=
    hsol.isDominatedAction fun x ↦ ⟨0, by rintro _ ⟨y, rfl⟩; simp [abs_nonneg]⟩
  exact ⟨hsol, weakKAM_cycle_action_ge hdom γ hclosed⟩

end SemiconcavitySmoke
