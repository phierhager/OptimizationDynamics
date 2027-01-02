/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.NavierStokesControl

/-! # Tests for optimal control of evolutionary 2D Navier–Stokes equations -/

@[expose] public section

open OptimizationDynamics.OptimalControl.NavierStokesControl

example :
    let δy : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, 2]
    ‖δy‖ ^ 2 + (1 : ℝ) * ‖δy‖ ^ 2 - 2 * galerkin2DConvection.form δy δy p < 0 :=
  ns_ssc_nonconvex_counterexample (α := 1) (M := 2) (by norm_num)

example (u v : EuclideanSpace ℝ (Fin 2)) :
    galerkin2DConvection.form u v v = 0 :=
  galerkin2DConvection.self_zero u v

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.FaedoGalerkinEvolution

/-- Identity Gelfand triple on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nsTripleR2 :
    EvolutionTriple (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  ι := ContinuousLinearMap.id ℝ _
  ι_injective := Function.injective_id
  ι_dense := denseRange_id

/-- Non-trivial existence, uniqueness, and exact reduced-gradient duality test for the
non-autonomous 2D Galerkin Navier–Stokes linearized/adjoint system around `y(t) = (cos t, sin t)`
with nonzero forcing `h` and nonzero adjoint target `q_H`. -/
theorem galerkin2D_end_to_end_duality_test {T : ℝ} (hT : 0 < T) :
    let μT := volume.restrict (Icc (0 : ℝ) T)
    let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos t, Real.sin t]
    let h₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let q₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let h : Lp (EuclideanSpace ℝ (Fin 2)) 2 μT :=
      (memLp_const h₀ (p := 2) (μ := μT)).toLp (fun _ ↦ h₀)
    let q_H : Lp (EuclideanSpace ℝ (Fin 2)) 2 μT :=
      (memLp_const q₀ (p := 2) (μ := μT)).toLp (fun _ ↦ q₀)
    let a := nsLinearizedForm galerkin2DConvection 1 y
    ∃ (z p : Lp (EuclideanSpace ℝ (Fin 2)) 2 μT)
      (z_tilde p_tilde : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsWeakParabolicSol nsTripleR2 a 0 (nsEmbedForceLp nsTripleR2 h) z ∧
      ContinuousOn z_tilde (Icc 0 T) ∧ z_tilde 0 = 0 ∧
      ContinuousOn p_tilde (Icc 0 T) ∧ p_tilde T = 0 ∧
      (∀ z', IsWeakParabolicSol nsTripleR2 a 0 (nsEmbedForceLp nsTripleR2 h) z' → z' = z) ∧
      ∫ r in (0 : ℝ)..T, ⟪h r, p r⟫_ℝ = ∫ r in (0 : ℝ)..T, ⟪q_H r, z r⟫_ℝ := by
  intro μT y h₀ q₀ h q_H a
  have hy_c : ContinuousOn y (Icc 0 T) := by
    have hc : Continuous y := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
    exact hc.continuousOn
  have hLady : ∀ z w : EuclideanSpace ℝ (Fin 2),
      |galerkin2DConvection.form z w z| ≤ ‖galerkin2DConvection.form‖ * ‖z‖ * ‖z‖ * ‖w‖ :=
    fun z w ↦ by
      calc |galerkin2DConvection.form z w z|
          ≤ ‖galerkin2DConvection.form z w‖ * ‖z‖ :=
              Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖galerkin2DConvection.form z‖ * ‖w‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (‖galerkin2DConvection.form‖ * ‖z‖ * ‖w‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
                (norm_nonneg _)
        _ = ‖galerkin2DConvection.form‖ * ‖z‖ * ‖z‖ * ‖w‖ := by ring
  obtain ⟨z, p, z_tilde, p_tilde, hz_w, hzt_c, hzt_0, hpt_c, hpt_T, _, _, hz_uniq, hdual⟩ :=
    ns_end_to_end_gradient_duality nsTripleR2 galerkin2DConvection (ν := 1)
      (C_L := ‖galerkin2DConvection.form‖) zero_lt_one hT (norm_nonneg _) hy_c hLady q_H h
  exact ⟨z, p, z_tilde, p_tilde, hz_w, hzt_c, hzt_0, hpt_c, hpt_T, hz_uniq, hdual⟩
