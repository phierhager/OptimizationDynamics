/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev

/-!
# Regression tests for Loomis–Whitney and Gagliardo–Nirenberg–Sobolev inequalities

Instantiates `gns_p1_sum_le`, `gns_lp_lintegral`, and `sobolevConj_scaling_exponent` on:
1. **`d = 2, p = 1, p* = 2`** (2D Ladyzhenskaya/GNS: `‖u‖_{L²} ≤ (1/4) ∑_i ‖∂_i u‖_{L¹}`),
2. **`d = 3, p = 2, p* = 6`** (3D critical Sobolev `H¹(ℝ³) ↪ L⁶(ℝ³)`, constant `2/3`),
3. **`d = 4, p = 2, p* = 4`** (4D Yang–Mills critical Sobolev `H¹(ℝ⁴) ↪ L⁴(ℝ⁴)`, constant `3/8`).
-/

open MeasureTheory Set
open scoped ENNReal
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev

section GagliardoNirenbergSobolevTests

/-- **2D `p = 1` GNS / Ladyzhenskaya embedding** (`W^{1,1}(ℝ²) ↪ L²(ℝ²)`, const `1 / 4`). -/
example {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 / 4 : ℝ) * ∑ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖partialDeriv u i x‖ₑ := by
  have h := gns_p1_sum_le (n := 0) hu hcs
  have h2 : (∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 / 4 : ℝ) * ∑ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖partialDeriv u i x‖ₑ := by
    convert h using 3 <;> norm_num
  exact h2

/-- **3D critical Sobolev embedding `H¹(ℝ³) ↪ L⁶(ℝ³)`** (`p = 2, p* = 6, γ = 4`, const `2 / 3`). -/
example {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (∫⁻ x : Fin 3 → ℝ, ‖u x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal (2 / 3 : ℝ) *
        ∑ i : Fin 3, (∫⁻ x : Fin 3 → ℝ, ‖partialDeriv u i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := gns_lp_lintegral (n := 1) (p := 2) (by norm_num) (by norm_num) hu hcs
  have hpS : sobolevConj 3 2 = 6 := by unfold sobolevConj; norm_num
  have hγ : gnsGamma 3 2 = 4 := by unfold gnsGamma; norm_num
  simp only [hpS, hγ] at h
  norm_num at h ⊢
  exact h

/-- **4D Yang–Mills critical Sobolev embedding `H¹(ℝ⁴) ↪ L⁴(ℝ⁴)`** (`p = 2, p* = 4`, const `3/8`).
-/
example {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (∫⁻ x : Fin 4 → ℝ, ‖u x‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (3 / 8 : ℝ) *
        ∑ i : Fin 4, (∫⁻ x : Fin 4 → ℝ, ‖partialDeriv u i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := gns_lp_lintegral (n := 2) (p := 2) (by norm_num) (by norm_num) hu hcs
  have hpS : sobolevConj 4 2 = 4 := by unfold sobolevConj; norm_num
  have hγ : gnsGamma 4 2 = 3 := by unfold gnsGamma; norm_num
  simp only [hpS, hγ] at h
  norm_num at h ⊢
  exact h

/-- Exact scaling-invariance identity `d / p* = d / p - 1` checked on `(d, p) = (3, 2)`. -/
example : (3 : ℝ) / sobolevConj 3 2 = (3 : ℝ) / 2 - 1 :=
  sobolevConj_scaling_exponent (by decide) (by norm_num) (by norm_num)

/-- **Dimension `d = 1` full `W^{1,1}(ℝ) ↪ L^∞(ℝ)` Sobolev embedding** (no `ContDiff`!). -/
example {u : (Fin 1 → ℝ) → ℝ} {g : Fin 1 → (Fin 1 → ℝ) → ℝ} (hu : MemW1p 1 u g) :
    ∀ᵐ x : Fin 1 → ℝ, ‖u x‖ₑ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ y : Fin 1 → ℝ, ‖g 0 y‖ₑ :=
  gns_d1_p1_w11_linfty hu

/-- **Full `W^{1,1}(ℝ²)` GNS embedding** (no `ContDiff`, no `HasCompactSupport`, const `1 / 4`). -/
example {u : (Fin 2 → ℝ) → ℝ} {g : Fin 2 → (Fin 2 → ℝ) → ℝ} (hu : MemW1p 1 u g) :
    (∫⁻ x : Fin 2 → ℝ, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 / 4 : ℝ) * ∑ i : Fin 2, ∫⁻ x : Fin 2 → ℝ, ‖g i x‖ₑ := by
  have h := gns_p1_w11_sum_le (n := 0) hu
  convert h using 3 <;> norm_num

/-- **Full `H¹(ℝ³) ↪ L⁶(ℝ³)` GNS embedding** (no `ContDiff`, no `HasCompactSupport`). -/
example {u : (Fin 3 → ℝ) → ℝ} {g : Fin 3 → (Fin 3 → ℝ) → ℝ} (hu : MemW1p 2 u g) :
    (∫⁻ x : Fin 3 → ℝ, ‖u x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal (2 / 3 : ℝ) *
        ∑ i : Fin 3, (∫⁻ x : Fin 3 → ℝ, ‖g i x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := gns_lp_w1p_lintegral (n := 1) (p := 2) (by norm_num) (by norm_num) hu
  have hpS : sobolevConj 3 2 = 6 := by unfold sobolevConj; norm_num
  have hγ : gnsGamma 3 2 = 4 := by unfold gnsGamma; norm_num
  simp only [hpS, hγ] at h
  norm_num at h ⊢
  exact h

end GagliardoNirenbergSobolevTests
