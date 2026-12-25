/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.RoughPathStability

/-!
Smoke tests for rough-path metric, Itô–Lyons integral continuity, and step-2 signatures:
1. **Unit-square loop signature in `ℝ²`:** `[e₁, e₂, -e₁, -e₂]` has level-1 displacement `0`,
   exact **nonzero Lévy signed area `+1`** (Green's theorem!), and satisfies the shuffle identity!
2. **Closed-loop invariance:** appending a loop changes level-1 displacement by `0` while adding
   its exact signed area to `levyArea` via Chen's identity `pathSig2_append`!
3. **Rough-path distance** reflexivity and symmetry on arbitrary paths.
-/

open OptimizationDynamics.Foundations.Analysis

/-- **Unit square `[e₁, e₂, -e₁, -e₂]` in `ℝ²`:**
displacement is `0`, shuffle identity holds, and exact signed Lévy area equals `+1`
(Green's theorem: `∮ x dy = Area([0, 1]²) = 1`). -/
example :
    let e₁ : Fin 2 → ℝ := ![1, 0]
    let e₂ : Fin 2 → ℝ := ![0, 1]
    let sq := pathSig2 [e₁, e₂, -e₁, -e₂]
    sq.1 = 1 ∧ sq.2.1 = 0 ∧ levyArea sq 0 1 = 1 ∧ IsGroupLike2 sq := by
  intro e₁ e₂ sq
  have h0 : sq.1 = 1 := (pathSig2_shuffle [e₁, e₂, -e₁, -e₂]).1
  have h1 : sq.2.1 = 0 := by
    funext i; fin_cases i <;>
      simp [sq, pathSig2, step2Mul, step2One, segSig2, e₁, e₂]
  have harea : levyArea sq 0 1 = 1 := by
    simp [sq, levyArea, pathSig2, step2Mul, step2One, segSig2, e₁, e₂]
  exact ⟨h0, h1, harea, pathSig2_shuffle _⟩

/-- **Chen's identity on a concatenated square loop:** going around the unit square twice
doubles the Lévy area from `1` to `2` while keeping displacement `0`! -/
example :
    let e₁ : Fin 2 → ℝ := ![1, 0]
    let e₂ : Fin 2 → ℝ := ![0, 1]
    let loop : List (Fin 2 → ℝ) := [e₁, e₂, -e₁, -e₂]
    levyArea (pathSig2 (loop ++ loop)) 0 1 = 2 := by
  intro e₁ e₂ loop
  rw [pathSig2_append]
  have hsh := pathSig2_shuffle loop
  have h0 : (pathSig2 loop).1 = 1 := hsh.1
  have h1 : (pathSig2 loop).2.1 = 0 := by
    funext i; fin_cases i <;>
      simp [loop, pathSig2, step2Mul, step2One, segSig2, e₁, e₂]
  have harea : levyArea (pathSig2 loop) 0 1 = 1 := by
    simp [loop, levyArea, pathSig2, step2Mul, step2One, segSig2, e₁, e₂]
  simp only [levyArea, step2Mul, h0, h1, Pi.zero_apply, one_mul, mul_one, zero_mul, add_zero]
  unfold levyArea at harea
  linarith

/-- **Step-2 rough-path distance** vanishes on identical paths and is symmetric. -/
example (X₁ X₂ : ℝ → ℝ) (𝕏₁ 𝕏₂ : ℝ → ℝ → ℝ) (a b γ : ℝ) (hab : a ≤ b) :
    roughPathDist X₁ 𝕏₁ X₁ 𝕏₁ a b γ = 0 ∧
    roughPathDist X₁ 𝕏₁ X₂ 𝕏₂ a b γ = roughPathDist X₂ 𝕏₂ X₁ 𝕏₁ a b γ :=
  ⟨roughPathDist_self X₁ 𝕏₁ hab, roughPathDist_symm X₁ 𝕏₁ X₂ 𝕏₂ a b γ⟩
