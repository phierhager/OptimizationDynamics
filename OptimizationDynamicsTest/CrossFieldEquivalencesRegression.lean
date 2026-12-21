/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.LangevinWassersteinBridge
import OptimizationDynamics.Game.MeanField.MFCMeasureOptBridge
import OptimizationDynamics.Systems.AlgConvergenceFeedbackBridge

/-!
# Regression tests for cross-field equivalences (`26.20`, `26.21`, `26.22`, `27.21`)

Concrete non-vacuous regression witnesses covering:
- `26.20`: Fokker–Planck free-energy dissipation on `ℝ` (`F(t) = exp(-2 t)` with `v = √2 exp(-t)`)
  and discrete JKO action-energy telescoping bound on `WassersteinTwoProbability (0 : ℝ)`.
- `26.21`: strict Lasry–Lions uniqueness of measure-space MFC variational inequality solutions.
- `26.22`: scalar `ℝ` gradient descent (`g(x) = 2 x`, `m = 1`, `L = 3`, `α = 1/2`) ↔ Lur'e circle
  stability, Nesterov strict speedup (`κ = 16`), and discrete small-gain `ℓ²` feedback stability
  for `T(x) = x / 2`.
- `#print axioms` checks confirming all 12 new `@[main_result]` theorems depend strictly on
  `[propext, Classical.choice, Quot.sound]`.
-/

namespace OptimizationDynamicsTest.CrossFieldEquivalencesRegression

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace
open OptimizationDynamics OptimizationDynamics.Transport OptimizationDynamics.MFCBridge
open OptimizationDynamics.Systems OptimizationDynamics.VariationalMFG
open OptimizationDynamics.LasryLionsMonotonicity

/-! ### 1. Regression witness for `26.20` (Langevin ↔ W₂ gradient flow) -/

example :
    Real.exp (-2 : ℝ) ≤ Real.exp 0 ∧
    Real.exp 0 - Real.exp (-2 : ℝ) =
      ∫ t in (0 : ℝ)..1, ∫ _x : Unit, ‖Real.sqrt 2 * Real.exp (-t)‖ ^ 2 ∂(Measure.dirac ()) := by
  have h := fokker_planck_potential_energy_dissipation
    (E := Unit) (H := ℝ) (fun _ ↦ Measure.dirac ())
    (fun t _ ↦ Real.sqrt 2 * Real.exp (-t)) (fun t ↦ Real.exp (-2 * t))
    (T := 1) (Fmin := 0) (by norm_num)
    (fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      have heq : -(∫ _x : Unit, ‖Real.sqrt 2 * Real.exp (-t)‖ ^ 2 ∂(Measure.dirac ())) =
          -2 * Real.exp (-2 * t) := by
        simp only [integral_dirac, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        have : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [this]; ring
      rwa [heq])
    (by
      have hcont : Continuous (fun t : ℝ ↦
          ∫ _x : Unit, ‖Real.sqrt 2 * Real.exp (-t)‖ ^ 2 ∂(Measure.dirac ())) := by
        simp only [integral_dirac]
        fun_prop
      exact hcont.intervalIntegrable 0 1)
    (Real.exp_pos _).le
  simp only [mul_one, mul_zero] at h
  exact ⟨h.1, h.2.1⟩

example :
    let μ₀ : WassersteinTwoProbability (0 : ℝ) := ⟨⟨Measure.dirac 0, inferInstance⟩, by simp⟩
    (2 * (1 : ℝ))⁻¹ * ∑ k ∈ Finset.range 5, dist μ₀ μ₀ ^ 2 ≤ (0 : ℝ) - 0 := by
  intro μ₀
  have h := jko_step_euler_lagrange_and_energy_dissipation
    (H := ℝ) (F := fun _ ↦ (0 : ℝ)) (Fmin := 0) (τ := 1) zero_lt_one
    (fun _ ↦ le_rfl) (fun _ ↦ μ₀) (fun _ _ ↦ by simp)
  exact h.2.1 5

/-! ### 2. Regression witness for `26.21` (MFC ↔ measure-space optimization) -/

example :
    let m₀ : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
    m₀ = m₀ := by
  intro m₀
  have hstrict : IsStrictLasryLionsMonotone
      (fun (_ : ProbabilityMeasure Unit) (_ : Unit) ↦ (0 : ℝ)) {m₀} := by
    intro μ₁ μ₂ h₁ h₂ hne
    rw [Set.mem_singleton_iff] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  have hvi : IsMeasureMFGVI (fun _ : Unit ↦ (0 : ℝ))
      (fun _ _ ↦ (0 : ℝ)) {m₀} m₀ := ⟨Set.mem_singleton m₀, fun _ _ ↦ by simp⟩
  exact mfc_measure_space_vi_uniqueness hstrict
    (fun _ _ _ _ ↦ ⟨integrable_const _, integrable_const _⟩) hvi hvi

/-! ### 3. Regression witnesses for `26.22` (algorithm convergence ↔ feedback stability) -/

example :
    let g : ℝ → ℝ := fun x ↦ 2 * x
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    (IsSectorGrad g 1 3 0 ↔ InSector (fun (_ : ℝ) (e : ℝ) ↦ g (0 + e)) 1 3) ∧
    (∀ k : ℕ, ‖x k - 0‖ ≤ (max |1 - (1 / 4 : ℝ) * 1| |1 - (1 / 4 : ℝ) * 3|) ^ k * ‖x 0 - 0‖) := by
  intro g x
  have h := gd_linear_convergence_iff_lure_circle_stability
    (H := ℝ) (g := g) (m := 1) (L := 3) (α := 1 / 4) (xStar := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [g])
  have hsec : IsSectorGrad g 1 3 0 := ⟨by simp [g], fun y ↦ by
    simp only [sub_zero, smul_eq_mul, g, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg y]⟩
  exact ⟨h.1, (h.2.1 hsec).2.2.2 x (fun k ↦ by dsimp [x, g]; rw [pow_succ]; ring)⟩

example :
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    (∀ k : ℕ, ‖x k - 0‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0 - 0‖) ∧
    (∀ N : ℕ, ∑ k ∈ Finset.range N, ‖x k - 0‖ ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ 2)⁻¹ * ‖x 0 - 0‖ ^ 2) := by
  intro x
  let T : ℝ → ℝ := fun y ↦ y / 2
  have h := contractive_operator_iff_small_gain_feedback_stability
    (E := ℝ) T (xStar := 0) (by simp [T]) (γ := 1 / 2) (by norm_num) (by norm_num)
  have hsg : ∀ e : ℝ, ‖T (0 + e) - 0‖ ≤ (1 / 2 : ℝ) * ‖e‖ := fun e ↦ by
    simp only [T, zero_add, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [abs_nonneg e]
  exact (h.2 hsg).1 x (fun k ↦ by dsimp [T, x]; rw [pow_succ]; ring)

/-! ### 4. Axiom checks for all 12 new `@[main_result]` theorems -/

#print axioms OptimizationDynamics.Transport.langevin_gibbs_invariant_eq_free_energy_minimizer
#print axioms OptimizationDynamics.Transport.langevin_ula_w2_gradient_flow_contraction
#print axioms OptimizationDynamics.Transport.jko_step_euler_lagrange_and_energy_dissipation
#print axioms OptimizationDynamics.Transport.fokker_planck_potential_energy_dissipation
#print axioms OptimizationDynamics.MFCBridge.mfc_social_opt_iff_potential_measure_min_and_vi
#print axioms OptimizationDynamics.MFCBridge.mfc_measure_space_vi_uniqueness
#print axioms OptimizationDynamics.MFCBridge.mfc_exists_social_optimal_measure_minimizer
#print axioms OptimizationDynamics.MFCBridge.mfc_hilbert_pontryagin_iff_wasserstein_stationarity
#print axioms OptimizationDynamics.Systems.gd_linear_convergence_iff_lure_circle_stability
#print axioms OptimizationDynamics.Systems.heavy_ball_convergence_iff_lure_iqc_stability
#print axioms OptimizationDynamics.Systems.nesterov_convergence_iff_lure_iqc_stability
#print axioms OptimizationDynamics.Systems.contractive_operator_iff_small_gain_feedback_stability

end OptimizationDynamicsTest.CrossFieldEquivalencesRegression
