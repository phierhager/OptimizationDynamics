/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.KrylovSafonovHarnackE2E

/-!
Smoke tests for `KrylovSafonovHarnackE2E.lean`:
1. **`growth_lemma_translated` & `growth_lemma_scaled`** instantiated on the constant harmonic
   function `u(x) = a` (`A = I_n`, `f = 0`) on an arbitrary shifted ball `euclBall z R` (`n ≥ 1`,
   `R > 0`, `a > 0`)!
2. **`krylov_safonov_holder_pde`** instantiated with `p = 1`, `C_p = 1`, `C_f = 0`, `R = 1`,
   and explicit Hölder exponent `α = 1 / 4` (`1 - θ = 3 / 4 < 2^(-1/4)`).
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory
open scoped ENNReal

/-- Constant harmonic function `u(x) = a` satisfies `growth_lemma_scaled` on any `euclBall z R`. -/
example {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    let γ : ℝ := max 1 (2 * (1 : ℝ) * (n : ℝ) / 1)
    let M_b : ℝ := 2 / (Real.exp (-γ / 4) - Real.exp (-γ))
    let K_φ : ℝ := M_b * (2 * γ * 1 * (n : ℝ))
    let ε₀ : ℝ := (1 / 2 : ℝ) * ((n : ℝ) * 1 / (4 * K_φ)) ^ n
    0 < ε₀ ∧ 1 < M_b ∧
    ENNReal.ofReal (ε₀ * (volume (euclBall z R)).toReal) ≤
      volume { x ∈ euclBall z R | a ≤ M_b * a } := by
  have hI_sub : ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  have hI_hi : ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1).PosSemidef := by
    simp [Matrix.PosSemidef]
  exact growth_lemma_scaled hn one_pos le_rfl hR ha (z := z) (x₀ := z)
    (u := fun _ ↦ a) (g := fun _ ↦ 0) (H := fun _ ↦ 0) (A := fun _ ↦ 1) (f := fun _ ↦ 0)
    continuousOn_const
    (fun x _ ↦ by
      refine (hasFDerivAt_const a x).congr_fderiv ?_
      ext v; simp [dotCLM])
    continuousOn_const
    (fun _ _ ↦ Matrix.isSymm_zero)
    (fun x _ ↦ by
      refine (hasFDerivAt_const (0 : Fin n → ℝ) x).congr_fderiv ?_
      ext v i; simp)
    (fun _ _ ↦ hI_sub)
    (fun _ _ ↦ hI_hi)
    (fun _ _ ↦ ha.le)
    (mem_euclBall_self (by positivity))
    le_rfl
    (fun _ _ ↦ by simp)
    (by simp [zero_pow hn.ne'])
    (by
      have h0 :
          (∫⁻ _ in euclBall z R, ENNReal.ofReal (max (0 : ℝ) 0 ^ n)).toReal ^ (1 / (n : ℝ)) =
            0 := by
        simp [zero_pow hn.ne', Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
      rw [h0]
      exact mul_nonneg ha.le (div_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
          (Real.rpow_nonneg (unitBallVol_pos n).le _)) zero_le_one)
        (by positivity)))

/-- Concrete `krylov_safonov_holder_pde` check at `p = 1, C_p = 1, C_f = 0, R = 1, α = 1/4`. -/
example :
    let θ : ℝ := 1 / (2 * (2 : ℝ) ^ (1 / (1 : ℝ)) * 1)
    0 < θ ∧ θ < 1 ∧
    ∀ r ∈ Ioc (0 : ℝ) 1,
      r ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * max 1 (0 * 1 / ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - (1 - θ)))) *
        (r / 1) ^ (1 / 4 : ℝ) := by
  have hθ : (1 : ℝ) - 1 / (2 * (2 : ℝ) ^ (1 / (1 : ℝ)) * 1) = 3 / 4 := by norm_num
  have hgap : (1 : ℝ) - 1 / (2 * (2 : ℝ) ^ (1 / (1 : ℝ)) * 1) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hθ]
    have hpow : (2 : ℝ) ^ (1 / 4 : ℝ) < 4 / 3 := by
      have h4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge 4]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr hpow
  exact krylov_safonov_holder_pde (p := 1) (C_p := 1) (C_f := 0) (R := 1) (α := 1 / 4)
    (ω := id) one_pos le_rfl le_rfl one_pos (by norm_num) (by norm_num) hgap
    (fun _ _ _ _ hab ↦ hab)
    (fun r hr ↦ by rw [hθ]; simp; linarith [hr.1])

/-- Dyadic cube-in-half-ball containment holds for arbitrary `n ≥ 1`, level `m`, and index `p`. -/
example {n : ℕ} (hn : 0 < n) (m : ℕ) (p : Fin n → Fin (2 ^ m)) :
    dyadicCube m p ⊆
      euclBall (dyadicCenter m p) ((2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ m) / 2) :=
  dyadicCube_subset_euclBall_half hn m p
