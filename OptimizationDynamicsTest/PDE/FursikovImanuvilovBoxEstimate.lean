/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Tests for closed-form `d`-D Fursikov–Imanuvilov Carleman estimate on a box -/

open OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate

example :
    6 * ((3 : ℕ) : ℝ) * (2 : ℝ) / (2 * (1 : ℝ)) ^ 2 = 3 * ((3 : ℕ) : ℝ) / (1 : ℝ) ^ 2 ∧
    12 * ((3 : ℕ) : ℝ) * (2 : ℝ) * (2 * (2 : ℝ)) ^ 2 / (2 * (1 : ℝ)) ^ 4 =
      6 * ((3 : ℕ) : ℝ) * (2 : ℝ) ^ 2 / (1 : ℝ) ^ 4 := by
  have h := fi_ball_lambda0_explicit (d := 3) (r := 1) (R := 2) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

example {d : ℕ} (x : Fin d → ℝ) :
    |∑ i : Fin d, ∑ j : Fin d, (if i = j then (2 : ℝ) else 0) * x i * x j| ≤
      2 * (d : ℝ) * (∑ i : Fin d, x i ^ 2) :=
  quad_form_abs_le (by norm_num) (fun i j ↦ by split_ifs <;> norm_num)

open OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman in
open MeasureTheory Set in
example (y : ℝ → (Fin 2 → ℝ) → ℝ)
    (hy_supp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ Metric.closedBall (0 : Fin 2 → ℝ) 1, y t x = 0)
    (hy : ContDiff ℝ 3 (Function.uncurry y))
    (hpde : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, pt y t x + lap (y t) x = 0)
    (hobs : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (1 / 2), y t x = 0)
    {lam s : ℝ} (hlam1 : 1 ≤ lam) (hs : 0 < s)
    (hlam_g : 6 * (2 : ℝ) * 4 / (1 : ℝ) ^ 2 ≤ lam)
    (hlam_z : 12 * (2 : ℝ) * 4 * ((2 : ℝ) * 4 ^ 2) / (1 : ℝ) ^ 4 ≤ lam)
    (hs_tt : 16 * (1 : ℝ) ^ 2 * Real.exp (2 * lam * 8) / (lam ^ 4 * (1 : ℝ) ^ 4) ≤ s ^ 2)
    (hs_gt : 32 * (1 : ℝ) * ((2 : ℝ) * 4 ^ 2) / (lam ^ 2 * (1 : ℝ) ^ 4) ≤ s)
    (hs_at : 16 * (1 : ℝ) * Real.exp (2 * lam * 8) *
      ((2 : ℝ) * 4 ^ 2 + (2 : ℝ) * 4) / (lam ^ 2 * (1 : ℝ) ^ 4) ≤ s)
    (hs_4 : 32 * (2 : ℝ) ^ 2 * (4 + 1) ^ 4 * ((1 : ℝ) ^ 4 / 16) / (1 : ℝ) ^ 4 ≤ s ^ 2)
    (hs_R : 16 * ((2 : ℝ) * 4 ^ 2 + (2 : ℝ) * 4) ^ 2 * ((1 : ℝ) ^ 2 / 4) / (1 : ℝ) ^ 4 ≤ s)
    (hψ_bd1 : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i,
      |pd (fun z : Fin 2 → ℝ ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)) i x| ≤ 4)
    (hψ_bd2 : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i j,
      |pd (pd (fun z : Fin 2 → ℝ ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)) i) j x| ≤ 4)
    (hψ_bd3 : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i j k,
      |pd (pd (pd (fun z : Fin 2 → ℝ ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)) i) j) k x| ≤ 4)
    (hψ_bd4 : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ∀ i j k l,
      |pd (pd (pd (pd (fun z : Fin 2 → ℝ ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)) i) j) k) l x| ≤ 4)
    (hQ_int : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) ↦
      let ψ : (Fin 2 → ℝ) → ℝ := fun z ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)
      let w : ℝ → (Fin 2 → ℝ) → ℝ := fun r z ↦ Real.exp (s * fiAlpha 1 lam 8 ψ r z) * y r z
      s ^ 3 * lam ^ 4 * (fiPhi 1 lam ψ p.1 p.2) ^ 3 * (1 : ℝ) ^ 4 * (w p.1 p.2) ^ 2 +
        s * lam ^ 2 * fiPhi 1 lam ψ p.1 p.2 * (1 : ℝ) ^ 2 * ∑ i, (pd (w p.1) i p.2) ^ 2)
      (Ioo 0 1 ×ˢ Metric.ball (0 : Fin 2 → ℝ) 2) volume)
    (hgrad_lb : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2 \ Metric.ball (0 : Fin 2 → ℝ) (1 / 2),
      (1 : ℝ) ^ 2 ≤ ∑ i : Fin 2,
        (pd (fun z : Fin 2 → ℝ ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)) i x) ^ 2) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, y t x = 0 := by
  let ψ : (Fin 2 → ℝ) → ℝ := fun z ↦ 8 - (z 0 ^ 2 + z 1 ^ 2)
  have hψ : ContDiff ℝ 4 ψ :=
    contDiff_const.sub (((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2))
  have hψ_nn : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, 0 ≤ ψ x := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 : |x 0| ≤ 2 := (norm_le_pi_norm x 0).trans hx.le
    have h1 : |x 1| ≤ 2 := (norm_le_pi_norm x 1).trans hx.le
    dsimp only [ψ]; nlinarith [abs_le.mp h0, abs_le.mp h1]
  have hψ_ub : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 2, ψ x ≤ 8 := fun x _ ↦ by
    dsimp only [ψ]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact fi_carleman_unique_continuation_real (n := 1) (T := 1) (M₀ := 8) (c₀ := 1) (M_ψ := 4)
    Metric.isOpen_ball Metric.isBounded_ball Metric.isOpen_ball
    (isCompact_closedBall 0 1) (Metric.closedBall_subset_ball (by norm_num))
    hy_supp hy hψ (by norm_num) hlam1 hs (by norm_num) (by norm_num) (by norm_num)
    hψ_nn hψ_ub hgrad_lb hψ_bd1 hψ_bd2 hψ_bd3 hψ_bd4
    hlam_g hlam_z hs_tt hs_gt hs_at hs_4 hs_R hQ_int hpde hobs
