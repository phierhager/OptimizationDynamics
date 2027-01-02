/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.MorreySobolev

/-!
# Regression tests for the multidimensional Morrey inequality and Sobolev embedding

Instantiates `morrey_holder_le`, `morrey_linfty_le`, and `morrey_pointwise_sub_avg_cube` on:
1. **`d = 2, p = 4`** (`γ = 1/2`, sharp constant `2 * p / (p - d) = 4`),
2. **`d = 3, p = 6`** (`γ = 1/2`, sharp constant `2 * p / (p - d) = 4`),
3. **Sharp blow-up of the Morrey constant `p / (p - d) → +∞` as `p → d⁺`** for all `d ≥ 1`.
-/

open MeasureTheory Set Filter
open scoped Topology
open OptimizationDynamics.PDE.Elliptic.MorreySobolev

section MorreySobolevTests

/-- Exact `d = 2, p = 4` Morrey Hölder embedding `W^{1,4}(ℝ²) ↪ C^{0, 1/2}(ℝ²)` (const `4`). -/
example {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hGp : Integrable (fun w ↦ (gradL1 u w) ^ (4 : ℝ)) volume)
    (x y : Fin 2 → ℝ) :
    |u x - u y| ≤ 4 * ‖x - y‖ ^ (1 / 2 : ℝ) * (∫ w, (gradL1 u w) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  have h := morrey_holder_le (d := 2) (by decide) (p := 4) (by norm_num) hu hGp x y
  norm_num at h ⊢
  exact h

/-- Exact `d = 3, p = 6` Morrey Hölder embedding `W^{1,6}(ℝ³) ↪ C^{0, 1/2}(ℝ³)` (const `4`). -/
example {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hGp : Integrable (fun w ↦ (gradL1 u w) ^ (6 : ℝ)) volume)
    (x y : Fin 3 → ℝ) :
    |u x - u y| ≤ 4 * ‖x - y‖ ^ (1 / 2 : ℝ) * (∫ w, (gradL1 u w) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
  have h := morrey_holder_le (d := 3) (by decide) (p := 6) (by norm_num) hu hGp x y
  norm_num at h ⊢
  exact h

/-- Exact `d = 2, p = 4` `L^∞` Sobolev embedding `W^{1,4}(ℝ²) ↪ L^∞(ℝ²)`. -/
example {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_int : Integrable (fun w ↦ |u w| ^ (4 : ℝ)) volume)
    (hGp : Integrable (fun w ↦ (gradL1 u w) ^ (4 : ℝ)) volume)
    (x : Fin 2 → ℝ) :
    |u x| ≤ (∫ w, |u w| ^ (4 : ℝ)) ^ (1 / 4 : ℝ) +
      2 * (∫ w, (gradL1 u w) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  have h := morrey_linfty_le (d := 2) (by decide) (p := 4) (by norm_num) hu hu_int hGp x
  norm_num at h ⊢
  exact h

/-- The Morrey constant `p / (p - d)` blows up to `+∞` as `p → d⁺` for every `d ≥ 1`. -/
example {d : ℕ} (hd : 0 < d) :
    Tendsto (fun p : ℝ ↦ p / (p - (d : ℝ))) (𝓝[>] (d : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmem : (d : ℝ) < (d : ℝ) + (d : ℝ) / M' := by linarith [div_pos hd_pos hM'_pos]
  filter_upwards [Ioo_mem_nhdsGT hmem] with p ⟨hp1, hp2⟩
  have hsub_pos : 0 < p - (d : ℝ) := sub_pos.mpr hp1
  have h1 : M' * (p - (d : ℝ)) < (d : ℝ) := by
    have := mul_lt_mul_of_pos_left (by linarith : p - (d : ℝ) < (d : ℝ) / M') hM'_pos
    rwa [mul_div_cancel₀ _ hM'_pos.ne'] at this
  have h2 : M ≤ M' := le_max_left M 1
  rw [le_div_iff₀ hsub_pos]
  nlinarith

/-- Full weak Sobolev `W^{1,4}(ℝ²) ↪ C^{0, 1/2}(ℝ²) ∩ L^∞(ℝ²)` embedding (no `ContDiff`!). -/
example {u : (Fin 2 → ℝ) → ℝ} {g : Fin 2 → (Fin 2 → ℝ) → ℝ} (hu : MemW1p 4 u g) :
    ∃! uTilde : (Fin 2 → ℝ) → ℝ,
      Continuous uTilde ∧
      (uTilde =ᵐ[volume] u) ∧
      (∀ x : Fin 2 → ℝ,
        |uTilde x| ≤ (∫ w, |u w| ^ (4 : ℝ)) ^ (1 / 4 : ℝ) +
          2 * (∫ w, weakGradL1 g w ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) ∧
      (∀ x y : Fin 2 → ℝ,
        |uTilde x - uTilde y| ≤
          4 * ‖x - y‖ ^ (1 / 2 : ℝ) * (∫ w, weakGradL1 g w ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
  have h := morrey_sobolev_w1p_representative (d := 2) (by decide) (p := 4) (by norm_num) hu
  norm_num at h ⊢
  exact h

/-- A.e. global `W^{1,6}(ℝ³)` Morrey Hölder estimate (no `ContDiff`!). -/
example {u : (Fin 3 → ℝ) → ℝ} {g : Fin 3 → (Fin 3 → ℝ) → ℝ} (hu : MemW1p 6 u g) :
    ∀ᵐ x : Fin 3 → ℝ, ∀ᵐ y : Fin 3 → ℝ,
      |u x - u y| ≤ 4 * ‖x - y‖ ^ (1 / 2 : ℝ) *
        (∫ w, weakGradL1 g w ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
  have h := morrey_holder_w1p_ae (d := 3) (by decide) (p := 6) (by norm_num) hu
  norm_num at h ⊢
  exact h

end MorreySobolevTests
