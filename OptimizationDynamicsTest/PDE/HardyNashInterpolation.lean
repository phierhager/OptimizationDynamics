/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.HardyNashInterpolation

/-!
# Regression tests for Hardy, Nash ultracontractive decay, and Gagliardo–Nirenberg interpolation

Verifies:
1. Sharp `d = 3` Leray–Hardy constant `1 / 4`.
2. Sharp 1D Hardy constant `4` at `p = 2`.
3. Nash `t^{-d/2}` decay at `d = 1` (`t^{-1/2}`), `d = 2` (`t^{-1}`), and `d = 3` (`t^{-3/2}`).
4. 3D `L³` Ladyzhenskaya / Gagliardo–Nirenberg interpolation (`p = 2, r = 2, q = 3, θ = 1/2`).
-/

open MeasureTheory Set
open scoped ENNReal BigOperators
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
open OptimizationDynamics.PDE.Elliptic.HardyNashInterpolation

section HardyNashTests

/-- Sharp `d = 3` Leray–Hardy inequality with exact constant `1 / 4`. -/
example {ε₀ : ℝ} (hε₀ : 0 < ε₀) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hvan : ∀ x, euclidNorm x < ε₀ → u x = 0) :
    (1 / 4 : ℝ) * ∫ x : Fin 3 → ℝ, u x ^ 2 / euclidNorm x ^ 2 ≤
      ∫ x : Fin 3 → ℝ, euclidNorm (gradVec u x) ^ 2 := by
  have h := hardy_dd_l2 (d := 3) (by decide) hε₀ hu hcs hvan
  norm_num at h ⊢
  exact h

/-- Sharp 1D `L²` Hardy inequality with exact constant `4`. -/
example {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) (huR : ∀ x, R ≤ x → u x = 0) :
    ∫ x in Ioo (0 : ℝ) R, u x ^ 2 / x ^ 2 ≤
      4 * ∫ x in Ioo (0 : ℝ) R, deriv u x ^ 2 := by
  have h := hardy_1d_lp (p := 2) (by norm_num) hR hu hu0 huR
  norm_num at h ⊢
  exact h

/-- `d = 1` Nash decay `y(t) ≤ (1 / (2 c))^(1 / 2) * M * t^(-1 / 2)`. -/
example {c M T t : ℝ} (hc : 0 < c) (hM : 0 < M) {y : ℝ → ℝ}
    (hy_pos : ∀ s ∈ Icc (0 : ℝ) T, 0 < y s)
    (hy_diff : ∀ s ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hy_ineq : ∀ s ∈ Icc (0 : ℝ) T, deriv y s ≤ -c * y s ^ (3 : ℝ) / M ^ (2 : ℝ))
    (ht0 : 0 < t) (htT : t ≤ T) :
    y t ≤ (1 / (2 * c)) ^ (1 / 2 : ℝ) * M * t ^ (-(1 / 2 : ℝ)) := by
  have h := nash_ode_decay (d := 1) one_pos hc hM hy_pos hy_diff
    (fun s hs ↦ by norm_num; simpa [neg_mul] using hy_ineq s hs) ht0 htT
  simpa using h

/-- `d = 2` Nash decay `y(t) ≤ M / (c * t)`. -/
example {c M T t : ℝ} (hc : 0 < c) (hM : 0 < M) {y : ℝ → ℝ}
    (hy_pos : ∀ s ∈ Icc (0 : ℝ) T, 0 < y s)
    (hy_diff : ∀ s ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hy_ineq : ∀ s ∈ Icc (0 : ℝ) T, deriv y s ≤ -c * y s ^ (2 : ℝ) / M)
    (ht0 : 0 < t) (htT : t ≤ T) :
    y t ≤ M / (c * t) := by
  have h := nash_ode_decay (d := 2) (by norm_num) hc hM hy_pos hy_diff
    (fun s hs ↦ by norm_num; simpa [neg_mul] using hy_ineq s hs) ht0 htT
  have hsimp : ((2 : ℝ) / (2 * c)) ^ ((2 : ℝ) / 2) * M * t ^ (-((2 : ℝ) / 2)) = M / (c * t) := by
    norm_num [Real.rpow_neg_one]; field_simp [hc.ne', ht0.ne']
  rwa [hsimp] at h

/-- `d = 3` Nash decay `y(t) ≤ (3 / (2 c))^(3 / 2) * M * t^(-3 / 2)`. -/
example {c M T t : ℝ} (hc : 0 < c) (hM : 0 < M) {y : ℝ → ℝ}
    (hy_pos : ∀ s ∈ Icc (0 : ℝ) T, 0 < y s)
    (hy_diff : ∀ s ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hy_ineq : ∀ s ∈ Icc (0 : ℝ) T, deriv y s ≤ -c * y s ^ (5 / 3 : ℝ) / M ^ (2 / 3 : ℝ))
    (ht0 : 0 < t) (htT : t ≤ T) :
    y t ≤ (3 / (2 * c)) ^ (3 / 2 : ℝ) * M * t ^ (-(3 / 2 : ℝ)) := by
  have h := nash_ode_decay (d := 3) (by norm_num) hc hM hy_pos hy_diff
    (fun s hs ↦ by
      have h1 : (1 : ℝ) + 2 / 3 = 5 / 3 := by norm_num
      rw [h1]; exact hy_ineq s hs) ht0 htT
  exact h

/-- 3D `L³` Ladyzhenskaya / Gagliardo–Nirenberg interpolation (`p = 2, r = 2, q = 3, θ = 1 / 2`). -/
example {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    eLpNorm u 3 volume ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ i : Fin 3, eLpNorm (partialDeriv u i) 2 volume) ^ (1 / 2 : ℝ) *
        eLpNorm u 2 volume ^ (1 / 2 : ℝ) := by
  have h := gagliardo_nirenberg_interp (n := 1) (p := 2) (r := 2) (q := 3) (θ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold sobolevConj; norm_num) hu hcs
  have hc : gnsGamma 3 2 / (2 * (3 : ℝ)) = 2 / 3 := by unfold gnsGamma; norm_num
  have h1 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  simpa [hc, ENNReal.ofReal_ofNat, h1] using h

end HardyNashTests
