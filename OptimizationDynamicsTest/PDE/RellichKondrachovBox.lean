/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox
import OptimizationDynamics.Meta.Provenance

/-! # Tests for non-periodic `d`-D box Rellich–Kondrachov compactness and compact resolvent -/

open OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox

example : boxDirichletEig (fun _ : Fin 2 ↦ (1 : ℝ)) 0 = 2 * Real.pi ^ 2 := by
  unfold boxDirichletEig; norm_num; ring

example : boxDirichletEig (fun _ : Fin 3 ↦ (1 : ℝ)) 0 = 3 * Real.pi ^ 2 := by
  unfold boxDirichletEig; norm_num; ring

example : IsCompactOperator (diagMulL2
    (fun k : Fin 2 → ℕ ↦ (Real.sqrt (1 + boxDirichletEig (fun _ ↦ 1) k))⁻¹)
    zero_le_one fun k ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
        (by linarith [boxDirichletEig_nonneg (fun _ : Fin 2 ↦ (1 : ℝ)) k]))) :=
  rellich_kondrachov_dirichlet_box (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ zero_lt_one

example : IsCompactOperator (diagMulL2
    (fun k : Fin 3 → ℕ ↦ (1 + boxDirichletEig (fun _ ↦ 1) k)⁻¹)
    (inv_nonneg.mpr zero_le_one) fun k ↦ by
      have hnn := boxDirichletEig_nonneg (fun _ : Fin 3 ↦ (1 : ℝ)) k
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_anti₀ zero_lt_one (by linarith)) :=
  compact_resolvent_dirichlet_box (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) zero_lt_one

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Geometric Rellich–Kondrachov smoke test: `W^{1,2}_0(B₁) ↪↪ L²(B₁)` in `ℝ³`. -/
example {u : ℕ → (Fin 3 → ℝ) → ℝ} {g : ℕ → Fin 3 → (Fin 3 → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_mem : ∀ n, MemLp (u n) 2 volume)
    (hg_mem : ∀ n i, MemLp (g n i) 2 volume)
    (hweak : ∀ n i, HasWeakPartialR i (u n) (g n i))
    (hsupp : ∀ n x, x ∉ Metric.ball (0 : Fin 3 → ℝ) 1 → u n x = 0)
    (hbdd_u : ∀ n, eLpNorm (u n) 2 volume ≤ ENNReal.ofReal M)
    (hbdd_g : ∀ n, ∑ i : Fin 3, eLpNorm (g n i) 2 volume ≤ ENNReal.ofReal M) :
    ∃ (v : (Fin 3 → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v 2 volume ∧ (∀ᵐ x ∂volume, x ∉ Metric.ball (0 : Fin 3 → ℝ) 1 → v x = 0) ∧
      StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) 2 volume) atTop (𝓝 0) :=
  rellich_kondrachov_w1p_lp (by norm_num) (by norm_num) measurableSet_ball zero_le_one hM
    Metric.ball_subset_closedBall hu_mem hg_mem hweak hsupp hbdd_u hbdd_g

/-- Subcritical Rellich–Kondrachov smoke test: `W^{1,2}_0(B₁) ↪↪ L⁴(B₁)` from `L⁶` bound in `ℝ³`. -/
example {u : ℕ → (Fin 3 → ℝ) → ℝ} {g : ℕ → Fin 3 → (Fin 3 → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_mem : ∀ n, MemLp (u n) 2 volume)
    (hu_6 : ∀ n, MemLp (u n) 6 volume)
    (hg_mem : ∀ n i, MemLp (g n i) 2 volume)
    (hweak : ∀ n i, HasWeakPartialR i (u n) (g n i))
    (hsupp : ∀ n x, x ∉ Metric.ball (0 : Fin 3 → ℝ) 1 → u n x = 0)
    (hbdd_u : ∀ n, eLpNorm (u n) 2 volume ≤ ENNReal.ofReal M)
    (hbdd_6 : ∀ n, eLpNorm (u n) 6 volume ≤ ENNReal.ofReal M)
    (hbdd_g : ∀ n, ∑ i : Fin 3, eLpNorm (g n i) 2 volume ≤ ENNReal.ofReal M) :
    ∃ (v : (Fin 3 → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v 4 volume ∧ (∀ᵐ x ∂volume, x ∉ Metric.ball (0 : Fin 3 → ℝ) 1 → v x = 0) ∧
      StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) 4 volume) atTop (𝓝 0) :=
  rellich_kondrachov_w1p_lq_of_lpstar (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) measurableSet_ball zero_le_one hM Metric.ball_subset_closedBall
    hu_mem hu_6 hg_mem hweak hsupp hbdd_u hbdd_6 hbdd_g
