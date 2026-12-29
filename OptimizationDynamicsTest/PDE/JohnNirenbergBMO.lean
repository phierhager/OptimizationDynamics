/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OptimizationDynamics.Meta.Provenance

/-! # Tests for dyadic John–Nirenberg inequality, Giaquinta iteration, and zero-`hbmo` Harnack -/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
open OptimizationDynamics.PDE.Viscosity hiding euclBall isOpen_euclBall

-- Concrete Giaquinta iteration check at `θ = 1/2, γ = 1` (`τ = 3/4`, `C = 3 * 4 = 12`).
example {A B r₀ R₀ : ℝ} {φ : ℝ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∃ M : ℝ, ∀ t ∈ Icc r₀ R₀, 0 ≤ φ t ∧ φ t ≤ M)
    (hstep : ∀ r s, r₀ ≤ r → r < s → s ≤ R₀ →
      φ r ≤ (1 / 2 : ℝ) * φ s + A * (s - r) ^ (-1 : ℝ) + B) :
    ∀ r ∈ Ico r₀ R₀, φ r ≤ 12 * (A * (R₀ - r) ^ (-1 : ℝ) + B) := by
  have h := giaquinta_iteration_lemma (θ := 1 / 2) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) hA hB hbd hstep
  dsimp only at h
  norm_num at h
  intro r hr
  exact h r hr.1 hr.2

-- Unbounded BMO prototype on `(0, 1)`: exact `∫₀¹ x^(-p) dx = 1 / (1 - p) < ∞` for `0 < p < 1`,
-- i.e. `∫₀¹ exp(p * (-log x)) dx = 1 / (1 - p)` (sharp exponential integrability of `-log x`!).
example {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x in Ioc (0 : ℝ) 1, Real.exp (p * (-Real.log x)) = (1 - p)⁻¹ := by
  have heq : ∀ x ∈ Ioc (0 : ℝ) 1, Real.exp (p * (-Real.log x)) = x ^ (-p) := fun x hx ↦ by
    rw [Real.rpow_def_of_pos hx.1]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -p))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith)]
  ring

-- Concrete `d = 2` and `d = 3` John–Nirenberg exponential integrability parameter check:
-- at `p = log 2 / (2 * α)`, `1 + 2 (p α) / (log 2 - p α) = 3` identically!
example {d : ℕ} {M_bmo : ℝ} (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (unitCube d) volume)
    (hBMO : ∀ (k : ℕ) (idx : Fin d → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |g x - cubeAvg (dyadicCube k idx) g| ≤ M_bmo) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    let p : ℝ := Real.log 2 / (2 * α)
    ∫⁻ x in unitCube d, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (unitCube d) g|)) ≤
      ENNReal.ofReal 3 := by
  intro α p
  have hα : 0 < α := by dsimp [α]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt : p < Real.log 2 / α := by
    dsimp [p]; rw [div_lt_div_iff₀ (by positivity) hα]; nlinarith
  have h := john_nirenberg_exp_integrable hM hg_int hBMO hp_pos hp_lt
  refine h.trans_eq ?_
  congr 1
  have hpα : p * α = Real.log 2 / 2 := by dsimp [p]; field_simp [hα.ne']
  rw [hpα]; field_simp [hlog2.ne']; ring
