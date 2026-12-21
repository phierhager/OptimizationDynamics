/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convex.ConicDuality
import OptimizationDynamics.Convex.SecondOrderCone
import OptimizationDynamics.Convex.Semidefinite

/-!
# Regression tests for conic, second-order cone, and semidefinite duality

Exercises self-duality, Slater interior characterizations, Jordan/matrix complementary slackness,
and strong duality with primal/dual attainment on concrete conic, SOCP, and SDP problems.
-/

open OptimizationDynamics OptimizationDynamics.ConvexDuality
open scoped InnerProductSpace Matrix

section ConicTests

theorem ex_orthant_selfDual : IsSelfDualCone (nonnegOrthantCone (Fin 2)) :=
  isSelfDualCone_nonnegOrthantCone (Fin 2)

theorem ex_soc_selfDual : IsSelfDualCone (secondOrderCone ℝ) :=
  isSelfDualCone_secondOrderCone

theorem ex_soc_interior :
    WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) ∈ interior (secondOrderCone ℝ : Set (WithLp 2 (ℝ × ℝ))) :=
  (mem_interior_secondOrderCone_iff).mpr (by norm_num)

theorem ex_soc_complementary_slackness :
    (1 : ℝ) • (-1 : ℝ) + (1 : ℝ) • (1 : ℝ) = 0 := by
  have hz : WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) ∈ secondOrderCone ℝ :=
    (mem_secondOrderCone_iff).mpr (by norm_num)
  have hs : WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ)) ∈ secondOrderCone ℝ :=
    (mem_secondOrderCone_iff).mpr (by norm_num)
  have h0 : ⟪WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)), WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ))⟫_ℝ = 0 := by
    rw [WithLp.prod_inner_apply]
    norm_num
  exact soc_complementary_slackness_jordan hz hs h0

private def socTr : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ ℝ

theorem ex_socp_strong_duality :
    let c : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2, 1)
    ∃ y : ℝ, IsConicDualOptimal (secondOrderCone ℝ) socTr (1 : ℝ) c y ∧
      ‖(WithLp.ofLp (c - socTr.adjoint y)).2‖ ≤ (WithLp.ofLp (c - socTr.adjoint y)).1 ∧
      (⟪(1 : ℝ), y⟫_ℝ : EReal) = conicPrimalValue (secondOrderCone ℝ) socTr (1 : ℝ) c ∧
      conicDualValue (secondOrderCone ℝ) socTr (1 : ℝ) c =
        conicPrimalValue (secondOrderCone ℝ) socTr (1 : ℝ) c := by
  intro c
  have hx₀ : ‖(WithLp.ofLp (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))).2‖ <
      (WithLp.ofLp (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))).1 := by
    norm_num
  have hAx₀ : socTr (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) = 1 := rfl
  have hbd : ∃ M : ℝ, ∀ x, IsConicPrimalFeasible (secondOrderCone ℝ) socTr (1 : ℝ) x →
      M ≤ ⟪c, x⟫_ℝ := by
    refine ⟨1, fun x hx ↦ ?_⟩
    have hxK : ‖(WithLp.ofLp x).2‖ ≤ (WithLp.ofLp x).1 := (mem_secondOrderCone_iff).mp hx.1
    have hx1 : (WithLp.ofLp x).1 = 1 := hx.2
    have hx2_le : -1 ≤ (WithLp.ofLp x).2 := by
      rw [hx1] at hxK
      have habs : |(WithLp.ofLp x).2| ≤ 1 := by
        simpa [Real.norm_eq_abs] using hxK
      exact (abs_le.mp habs).1
    have hip : ⟪c, x⟫_ℝ = 2 * (WithLp.ofLp x).1 + (WithLp.ofLp x).2 := by
      rw [WithLp.prod_inner_apply]
      simp [c]
      ring
    linarith
  exact socp_strong_duality_of_primalSlater socTr 1 c hx₀ hAx₀ hbd

theorem ex_psd_selfDual : IsSelfDualCone (psdCone (Fin 2)) :=
  isSelfDualCone_psdCone

private def diagSym (a b : ℝ) : SymMatrix (Fin 2) :=
  ⟨Matrix.diagonal ![a, b], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]⟩

theorem ex_psd_identity_interior :
    diagSym 1 1 ∈ interior (psdCone (Fin 2) : Set (SymMatrix (Fin 2))) := by
  rw [mem_interior_psdCone_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(diagSym 1 1).symm, fun x hx ↦ ?_⟩
  have hpos : 0 < x 0 * x 0 + x 1 * x 1 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i <;> simp [h0, h1]
  simpa [diagSym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] using hpos

theorem ex_psd_complementary_slackness :
    (diagSym 2 0).val * (diagSym 0 3).val = 0 := by
  have hA : diagSym 2 0 ∈ psdCone (Fin 2) := by
    rw [mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(diagSym 2 0).symm, fun x ↦ ?_⟩
    simp [diagSym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
    nlinarith [mul_self_nonneg (x 0)]
  have hB : diagSym 0 3 ∈ psdCone (Fin 2) := by
    rw [mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(diagSym 0 3).symm, fun x ↦ ?_⟩
    simp [diagSym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
    nlinarith [mul_self_nonneg (x 1)]
  have h0 : ⟪diagSym 2 0, diagSym 0 3⟫_ℝ = 0 := by
    rw [SymMatrix.inner_eq_trace]
    simp [diagSym, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  exact psd_complementary_slackness hA hB h0

private noncomputable def sdpTrace : SymMatrix (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.val.trace
      map_add' := fun X Y ↦ Matrix.trace_add X.val Y.val
      map_smul' := fun r X ↦ Matrix.trace_smul r X.val }

theorem ex_sdp_strong_duality :
    let c : SymMatrix (Fin 2) := diagSym 1 2
    ∃ y : ℝ, IsConicDualOptimal (psdCone (Fin 2)) sdpTrace 1 c y ∧
      (c - sdpTrace.adjoint y).val.PosSemidef ∧
      (⟪(1 : ℝ), y⟫_ℝ : EReal) = conicPrimalValue (psdCone (Fin 2)) sdpTrace 1 c ∧
      conicDualValue (psdCone (Fin 2)) sdpTrace 1 c =
        conicPrimalValue (psdCone (Fin 2)) sdpTrace 1 c := by
  intro c
  let X0 : SymMatrix (Fin 2) := diagSym (1 / 2) (1 / 2)
  have hX0 : X0.val.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨X0.symm, fun x hx ↦ ?_⟩
    have hpos : 0 < x 0 * x 0 + x 1 * x 1 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      apply hx
      ext i
      fin_cases i <;> simp [h0, h1]
    have hval : star x ⬝ᵥ (X0.val *ᵥ x) = (1 / 2 : ℝ) * (x 0 * x 0 + x 1 * x 1) := by
      simp [X0, diagSym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
      ring
    rw [hval]
    positivity
  have hAX0 : sdpTrace X0 = 1 := by
    simp [sdpTrace, X0, diagSym, Matrix.trace, Fin.sum_univ_two, Matrix.diagonal]
    norm_num
  have hbd : ∃ M : ℝ, ∀ X, IsConicPrimalFeasible (psdCone (Fin 2)) sdpTrace 1 X →
      M ≤ ⟪c, X⟫_ℝ := by
    refine ⟨1, fun X ⟨hX_psd, hX_tr⟩ ↦ ?_⟩
    rw [mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hX_psd
    have h00 : 0 ≤ X.val 0 0 := by
      have h := hX_psd.2 ![1, 0]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have h11 : 0 ≤ X.val 1 1 := by
      have h := hX_psd.2 ![0, 1]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have htr : X.val 0 0 + X.val 1 1 = 1 := by
      simpa [sdpTrace, Matrix.trace, Fin.sum_univ_two] using hX_tr
    have hip : ⟪c, X⟫_ℝ = X.val 0 0 + 2 * X.val 1 1 := by
      rw [SymMatrix.inner_eq_trace]
      simp [c, diagSym, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
    linarith
  exact sdp_strong_duality_of_primalSlater sdpTrace 1 c hX0 hAX0 hbd

end ConicTests
