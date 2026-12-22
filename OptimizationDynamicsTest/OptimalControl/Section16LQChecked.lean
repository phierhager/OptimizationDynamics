/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.LinearQuadraticGaussian
import OptimizationDynamics.OptimalControl.Stochastic.StochasticLQ

/-! # Regression Tests for Section 16.18–16.20 (Stochastic LQ, Riccati, LQG)

Concrete non-vacuous witnesses (`d = 2`, `k = 1`, `m = 1` with multiplicative state and control
diffusion noise, discounted algebraic Riccati verification, Kalman–Bucy duality, and coupled
LQG trace conservation) plus `#print axioms` checks on all 8 `@[main_result]` declarations.
-/

open Set
open scoped Matrix
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim

section Witnesses

/-- Concrete `d = 2, k = 1, m = 1` multiplicative-noise stochastic LQ parameter set on `[0, 1]`. -/
private noncomputable def sampleLQ (qScale rScale gScale : ℝ)
    (hq : 0 ≤ qScale) (hr : 0 < rScale) (hg : 0 ≤ gScale) : StochLQParams 2 1 1 where
  T := 1
  hT := zero_le_one
  A _ := ![![-1, 0], ![0, -2]]
  B _ := ![![1], ![0]]
  C _ _ := ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]]
  D _ _ := ![![(1 : ℝ) / 2], ![0]]
  Q _ := qScale • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  R _ := rScale • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  G := gScale • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  hA := continuousOn_const
  hB := continuousOn_const
  hC _ := continuousOn_const
  hD _ := continuousOn_const
  hQ := continuousOn_const
  hR := continuousOn_const
  hQ_psd _ _ := Matrix.PosSemidef.one.smul hq
  hR_pd _ _ := Matrix.PosDef.one.smul hr
  hG_psd := Matrix.PosSemidef.one.smul hg

/-- Concrete `d = 2, o = 1` Kalman–Bucy filtering parameter set matching `sampleLQ` drift. -/
private noncomputable def sampleKB : KalmanBucyParams 2 1 where
  T := 1
  hT := zero_le_one
  A _ := ![![-1, 0], ![0, -2]]
  H _ := ![![1, 0]]
  M _ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  N _ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  Sigma₀ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  hA := continuousOn_const
  hH := continuousOn_const
  hM := continuousOn_const
  hN := continuousOn_const
  hM_psd _ _ := Matrix.PosSemidef.one
  hN_pd _ _ := Matrix.PosDef.one
  hSigma₀_psd := Matrix.PosSemidef.one

/-- Non-vacuous existence, uniqueness, and Loewner comparison on `d = 2` multiplicative-noise LQ. -/
example :
    ∃ P₁ P₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsStochRiccatiSolution (sampleLQ 1 1 1 zero_le_one one_pos zero_le_one) P₁ ∧
      IsStochRiccatiSolution (sampleLQ 2 1 2 (by norm_num) one_pos (by norm_num)) P₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (P₂ t - P₁ t).PosSemidef := by
  let p₁ := sampleLQ 1 1 1 zero_le_one one_pos zero_le_one
  let p₂ := sampleLQ 2 1 2 (by norm_num) one_pos (by norm_num)
  obtain ⟨P₁, hP₁, _⟩ := stochastic_riccati_exists_unique p₁
  obtain ⟨P₂, hP₂, _⟩ := stochastic_riccati_exists_unique p₂
  refine ⟨P₁, P₂, hP₁, hP₂, stochastic_riccati_comparison p₁ p₂ rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ by
      have : p₂.Q 0 - p₁.Q 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; simp [p₁, p₂, sampleLQ]; ring
      change (p₂.Q 0 - p₁.Q 0).PosSemidef; rw [this]; exact Matrix.PosSemidef.one)
    (fun _ _ ↦ by
      have : p₂.R 0 - p₁.R 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; simp [p₁, p₂, sampleLQ]
      change (p₂.R 0 - p₁.R 0).PosSemidef; rw [this]; exact Matrix.PosSemidef.zero)
    (by
      have : p₂.G - p₁.G = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; simp [p₁, p₂, sampleLQ]; ring
      rw [this]; exact Matrix.PosSemidef.one)
    hP₁ hP₂⟩

/-- Concrete `d = 2, k = 1, m = 1` additive-noise LQ parameter set matching `sampleKB`. -/
private noncomputable def sampleAddLQ : StochLQParams 2 1 1 where
  T := 1
  hT := zero_le_one
  A _ := ![![-1, 0], ![0, -2]]
  B _ := ![![1], ![0]]
  C _ _ := 0
  D _ _ := 0
  Q _ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  R _ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  G := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  hA := continuousOn_const
  hB := continuousOn_const
  hC _ := continuousOn_const
  hD _ := continuousOn_const
  hQ := continuousOn_const
  hR := continuousOn_const
  hQ_psd _ _ := Matrix.PosSemidef.one
  hR_pd _ _ := Matrix.PosDef.one
  hG_psd := Matrix.PosSemidef.one

/-- Non-vacuous Kalman–Bucy Riccati duality witness (`d = 2, o = 1`) and coupled LQG trace
duality identity for an additive-noise system (`C = 0, D = 0`). -/
example :
    ∃ (P Sigma : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsKalmanBucyRiccati sampleKB Sigma ∧
      Matrix.trace (P 0 * sampleKB.Sigma₀) +
        ∫ s in (0 : ℝ)..1,
          Matrix.trace (P s * sampleKB.M s +
            (stochGain sampleAddLQ s (P s))ᵀ *
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *
            stochGain sampleAddLQ s (P s) * Sigma s) =
      Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) * Sigma 1) +
        ∫ s in (0 : ℝ)..1,
          Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) * Sigma s +
            P s * (Sigma s * (sampleKB.H s)ᵀ * (sampleKB.N s)⁻¹ * sampleKB.H s * Sigma s)) := by
  obtain ⟨P, hP, _⟩ := stochastic_riccati_exists_unique sampleAddLQ
  obtain ⟨Sigma, hSigma, _⟩ := kalman_bucy_riccati_exists_unique sampleKB
  refine ⟨P, Sigma, hSigma, ?_⟩
  exact lqg_value_dual_identity sampleAddLQ sampleKB rfl (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hP hSigma

/-- Scalar discounted algebraic stochastic Riccati check (`d = k = m = 1`, `A = 0`, `B = 1`,
`C = 1`, `D = 0`, `Q = 1`, `R = 1`, `ρ = 1`, `P = 1` solves `0 + 0 + 1 + 1 - 1 = 1`). -/
example (t : ℝ) (x u : MultiState 1) :
    0 ≤ Real.exp (-1 * t) * lqMatQuad (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (u - matMulState (-(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ)) x) := by
  have h := (stochastic_lq_discounted_verification
    (d := 1) (k := 1) (m := 1) 0 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 1 1
    Matrix.PosSemidef.one Matrix.PosDef.one Matrix.PosSemidef.one
    (by
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.add_apply, Matrix.sub_apply]) t x u).2
  simpa using h

end Witnesses

#print axioms OptimizationDynamics.OptimalControl.Stochastic.stochastic_riccati_exists_unique
#print axioms OptimizationDynamics.OptimalControl.Stochastic.stochastic_riccati_comparison
#print axioms OptimizationDynamics.OptimalControl.Stochastic.stochastic_lq_completion_of_squares_sde
#print axioms OptimizationDynamics.OptimalControl.Stochastic.stochastic_lq_optimal_feedback
#print axioms OptimizationDynamics.OptimalControl.Stochastic.stochastic_lq_discounted_verification
#print axioms OptimizationDynamics.OptimalControl.Stochastic.kalman_bucy_riccati_exists_unique
#print axioms OptimizationDynamics.OptimalControl.Stochastic.lqg_value_dual_identity
#print axioms OptimizationDynamics.OptimalControl.Stochastic.lqg_separation_principle
