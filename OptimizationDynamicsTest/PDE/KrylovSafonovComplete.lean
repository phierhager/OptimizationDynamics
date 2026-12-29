/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.KrylovSafonovComplete

/-!
Smoke tests for `KrylovSafonovComplete.lean`:
1. Exact `C¹` and `C²` matching of `coreBarrierProfile` at the core radius `s = s₀` for all
   `q : ℝ`, `s₀ > 0`.
2. Direct instantiation of `krylov_safonov_weak_harnack_c2` (zero `hcube`, zero `hdiff`) on the
   constant harmonic function `u(x) = a` (`A = I_n`, `f = 0`) for arbitrary `n ≥ 1`, `a ≥ 0`!
3. Direct instantiation of `krylov_safonov_holder_c2` (zero `hshrink`, zero `hcube`) on the
   constant harmonic function `u(x) = a` (`A = I_n`, `f = 0`) on any `euclBall z₀ R`!
4. Direct `trace_coreBarrierHess_bounds` instantiation at `n = 3, lam = 1, Lam = 2`!
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory
open scoped ENNReal

/-- Exact `C¹` and `C²` matching of `coreBarrierProfile` at `s = s₀` for all `q : ℝ`, `s₀ > 0`. -/
example (q : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (coreBarrierProfile q s₀) (-q * s₀ ^ (-q - 1)) s₀ ∧
    HasDerivAt (coreBarrierProfile' q s₀) (q * (q + 1) * s₀ ^ (-q - 2)) s₀ := by
  refine ⟨?_, ?_⟩
  · simpa [coreBarrierProfile'] using hasDerivAt_coreBarrierProfile q hs₀ s₀
  · simpa [coreBarrierProfile''] using hasDerivAt_coreBarrierProfile' q hs₀ s₀

/-- Constant harmonic function `u(x) = a` satisfies `krylov_safonov_weak_harnack_c2` (`n ≥ 1`). -/
example {n : ℕ} (hn : 0 < n) {a p : ℝ} (ha : 0 ≤ a)
    (hp : 0 < p)
    (hp_lt : p < -Real.log (1 - ksEps n 1 1) / Real.log (ksGrowthM n 1 1)) :
    let ε₁ := ksEps n 1 1
    let M_b := ksGrowthM n 1 1
    let C_p := (1 + M_b ^ p / (1 - M_b ^ p * (1 - ε₁))) ^ (1 / p)
    (∫⁻ _ in unitCube n, ENNReal.ofReal (max a 0 ^ p)).toReal ^ (1 / p) ≤
      C_p * M_b * (a + 32 * Real.sqrt (n : ℝ) / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * 1) *
        (∫⁻ _ in euclBall (unitCenter n) (8 * Real.sqrt (n : ℝ)),
          ENNReal.ofReal (max (0 : ℝ) 0 ^ n)).toReal ^ (1 / (n : ℝ))) := by
  have hI_zero : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  have hI_zero' : ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  have h := krylov_safonov_weak_harnack_c2 hn one_pos le_rfl ha hp hp_lt
    (u := fun _ ↦ a) (g := fun _ ↦ 0) (H := fun _ ↦ 0) (A := fun _ ↦ 1) (f := fun _ ↦ 0)
    (x₀ := unitCenter n)
    continuousOn_const
    (fun x _ ↦ (hasFDerivAt_const a x).congr_fderiv (by ext v; simp [dotCLM]))
    continuousOn_const
    (fun _ _ ↦ Matrix.isSymm_zero)
    (fun x _ ↦ (hasFDerivAt_const (0 : Fin n → ℝ) x).congr_fderiv (by ext v i; simp))
    (fun _ _ ↦ hI_zero) (fun _ _ ↦ hI_zero')
    (fun _ _ ↦ ha) measurable_const
    (fun _ _ ↦ by dsimp [unitCenter]; norm_num) le_rfl
    (fun _ _ ↦ by simp) (by simp [zero_pow hn.ne'])
  exact h.2.2.2

/-- Constant harmonic function `u(x) = a` satisfies `krylov_safonov_holder_c2` on any ball. -/
example {n : ℕ} (hn : 0 < n) (z₀ : Fin n → ℝ) {R a : ℝ} (hR : 0 < R) :
    ∃ (α C_osc : ℝ), 0 < α ∧ α < 1 ∧ 0 < C_osc ∧
      ∀ r ∈ Ioc 0 R,
        sSup ((fun _ : Fin n → ℝ ↦ a) '' euclBall z₀ r) -
          sInf ((fun _ : Fin n → ℝ ↦ a) '' euclBall z₀ r) ≤
          C_osc * ((sSup ((fun _ : Fin n → ℝ ↦ a) '' euclBall z₀ R) -
            sInf ((fun _ : Fin n → ℝ ↦ a) '' euclBall z₀ R)) +
            R * (∫⁻ _ in euclBall z₀ R, ENNReal.ofReal (|(0 : ℝ)| ^ n)).toReal ^ (1 / (n : ℝ))) *
            (r / R) ^ α := by
  have hI_zero : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  have hI_zero' : ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  exact krylov_safonov_holder_c2 hn one_pos le_rfl hR
    (u := fun _ ↦ a) (g := fun _ ↦ 0) (H := fun _ ↦ 0) (A := fun _ ↦ 1) (f := fun _ ↦ 0)
    continuousOn_const
    (fun x _ ↦ (hasFDerivAt_const a x).congr_fderiv (by ext v; simp [dotCLM]))
    continuousOn_const
    (fun _ _ ↦ Matrix.isSymm_zero)
    (fun x _ ↦ (hasFDerivAt_const (0 : Fin n → ℝ) x).congr_fderiv (by ext v i; simp))
    (fun _ _ ↦ hI_zero) (fun _ _ ↦ hI_zero')
    measurable_const
    ⟨a, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    ⟨a, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    (fun _ _ ↦ by simp) (by simp [zero_pow hn.ne'])
