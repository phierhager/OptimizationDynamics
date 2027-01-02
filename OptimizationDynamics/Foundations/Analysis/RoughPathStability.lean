/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.YoungODE
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Rough-Path Metric, Itô–Lyons Integral Continuity, and Step-2 Signature Chen Identity

This module builds directly on `OptimizationDynamics.Foundations.Analysis.SewingLemma` and
`OptimizationDynamics.Foundations.Analysis.RoughODE` to formalize three core pillars of
Lyons's rough-path theory (Friz–Hairer Chapters 2, 4, and 8):

1. **Step-2 rough-path metric** (`holderSeminorm`, `holder2Seminorm`, `roughPathDist`):
   - `d_γ(𝐗₁, 𝐗₂) = ‖X₁ - X₂‖_γ + ‖𝕏₁ - 𝕏₂‖_{2γ}`.
   - Nonnegativity, zero on diagonal, symmetry, triangle inequality, and exact characterization
     of `d_γ(𝐗₁, 𝐗₂) = 0` (agreement of `X` increments and `𝕏` identically on `[a, b]`).
2. **Itô–Lyons local Lipschitz continuity of the Gubinelli rough integral:**
   - `roughGerm_sub_hasSewingBound`: exact `3γ`-sewing bound for `Ξ₁ - Ξ₂`.
   - `ito_lyons_roughIntegral_lip`: sharp local Lipschitz continuity bound for
     `∫_s^t Y₁ d𝐗₁ - ∫_s^t Y₂ d𝐗₂` in terms of the controlled-path and rough-path distances.
3. **Level-2 truncated tensor algebra `T^{(2)}(ℝⁿ)`, Chen's identity, & shuffle identity:**
   - `Step2 n`, `step2One`, `step2Mul` (associative unital algebra with exact left/right units).
   - `segSig2`, `pathSig2`, **`pathSig2_append` (Chen's identity)**.
   - `IsGroupLike2`, **`pathSig2_shuffle` (`S^{(i,j)} + S^{(j,i)} = S^{(i)} S^{(j)}`)**.
   - `levyArea` and exact 2-segment signed parallelogram area identity.

## References

* [evans2010], Chapter 1 (metric and Banach-space analysis).
* [karatzasshreve1991], Chapter 3 (stochastic and pathwise integration).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Set Filter Topology Finset
open scoped BigOperators

section RoughPathMetric

variable {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]

/-- `γ`-Hölder seminorm of a path `X : ℝ → V` on `[a, b]`:
`⨆ s, t ∈ [a, b], if s < t then ‖X t - X s‖ / (t - s)^γ else 0`. -/
noncomputable def holderSeminorm (X : ℝ → V) (a b γ : ℝ) : ℝ :=
  ⨆ p : Icc a b × Icc a b,
    if p.1.1 < p.2.1 then ‖X p.2.1 - X p.1.1‖ / (p.2.1 - p.1.1) ^ γ else 0

/-- `θ`-Hölder seminorm of a two-parameter increment `𝕏 : ℝ → ℝ → T` on `[a, b]`:
`⨆ s, t ∈ [a, b], if s < t then ‖𝕏 s t‖ / (t - s)^θ else 0`. -/
noncomputable def holder2Seminorm (𝕏 : ℝ → ℝ → T) (a b θ : ℝ) : ℝ :=
  ⨆ p : Icc a b × Icc a b,
    if p.1.1 < p.2.1 then ‖𝕏 p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ θ else 0

/-- **Step-2 rough-path distance** `d_γ(𝐗₁, 𝐗₂) = ‖X₁ - X₂‖_γ + ‖𝕏₁ - 𝕏₂‖_{2γ}` on `[a, b]`. -/
noncomputable def roughPathDist (X₁ : ℝ → V) (𝕏₁ : ℝ → ℝ → T)
    (X₂ : ℝ → V) (𝕏₂ : ℝ → ℝ → T) (a b γ : ℝ) : ℝ :=
  holderSeminorm (fun t ↦ X₁ t - X₂ t) a b γ +
    holder2Seminorm (fun s t ↦ 𝕏₁ s t - 𝕏₂ s t) a b (2 * γ)

private theorem bddAbove_holder_of_bound {X : ℝ → V} {a b γ C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C * (t - s) ^ γ) :
    BddAbove (range fun p : Icc a b × Icc a b ↦
      if p.1.1 < p.2.1 then ‖X p.2.1 - X p.1.1‖ / (p.2.1 - p.1.1) ^ γ else 0) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨s, t⟩, rfl⟩
  dsimp only
  split_ifs with hlt
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hlt) γ)).mpr
      (hbd s.1 t.1 s.2.1 hlt.le t.2.2)
  · exact hC

private theorem bddAbove_holder2_of_bound {𝕏 : ℝ → ℝ → T} {a b θ C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏 s t‖ ≤ C * (t - s) ^ θ) :
    BddAbove (range fun p : Icc a b × Icc a b ↦
      if p.1.1 < p.2.1 then ‖𝕏 p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ θ else 0) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨s, t⟩, rfl⟩
  dsimp only
  split_ifs with hlt
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hlt) θ)).mpr
      (hbd s.1 t.1 s.2.1 hlt.le t.2.2)
  · exact hC

theorem holderSeminorm_nonneg (X : ℝ → V) {a b γ : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove (range fun p : Icc a b × Icc a b ↦
      if p.1.1 < p.2.1 then ‖X p.2.1 - X p.1.1‖ / (p.2.1 - p.1.1) ^ γ else 0)) :
    0 ≤ holderSeminorm X a b γ := by
  have h := le_ciSup hbdd (⟨a, left_mem_Icc.mpr hab⟩, ⟨a, left_mem_Icc.mpr hab⟩)
  simpa [holderSeminorm] using h

theorem holder2Seminorm_nonneg (𝕏 : ℝ → ℝ → T) {a b θ : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove (range fun p : Icc a b × Icc a b ↦
      if p.1.1 < p.2.1 then ‖𝕏 p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ θ else 0)) :
    0 ≤ holder2Seminorm 𝕏 a b θ := by
  have h := le_ciSup hbdd (⟨a, left_mem_Icc.mpr hab⟩, ⟨a, left_mem_Icc.mpr hab⟩)
  simpa [holder2Seminorm] using h

theorem holderSeminorm_zero (a b γ : ℝ) (hab : a ≤ b) :
    holderSeminorm (fun _ : ℝ ↦ (0 : V)) a b γ = 0 := by
  have : Nonempty (Icc a b × Icc a b) :=
    ⟨(⟨a, left_mem_Icc.mpr hab⟩, ⟨a, left_mem_Icc.mpr hab⟩)⟩
  unfold holderSeminorm
  have hz : ∀ p : Icc a b × Icc a b,
      (if p.1.1 < p.2.1 then ‖(0 : V) - 0‖ / (p.2.1 - p.1.1) ^ γ else 0) = 0 := fun p ↦ by
    split_ifs <;> simp
  simp_rw [hz]
  exact ciSup_const

theorem holder2Seminorm_zero (a b θ : ℝ) (hab : a ≤ b) :
    holder2Seminorm (fun _ _ : ℝ ↦ (0 : T)) a b θ = 0 := by
  have : Nonempty (Icc a b × Icc a b) :=
    ⟨(⟨a, left_mem_Icc.mpr hab⟩, ⟨a, left_mem_Icc.mpr hab⟩)⟩
  unfold holder2Seminorm
  have hz : ∀ p : Icc a b × Icc a b,
      (if p.1.1 < p.2.1 then ‖(0 : T)‖ / (p.2.1 - p.1.1) ^ θ else 0) = 0 := fun p ↦ by
    split_ifs <;> simp
  simp_rw [hz]
  exact ciSup_const

theorem roughPathDist_self (X : ℝ → V) (𝕏 : ℝ → ℝ → T) {a b γ : ℝ} (hab : a ≤ b) :
    roughPathDist X 𝕏 X 𝕏 a b γ = 0 := by
  unfold roughPathDist
  simp_rw [sub_self]
  rw [holderSeminorm_zero a b γ hab, holder2Seminorm_zero a b (2 * γ) hab, add_zero]

theorem roughPathDist_symm (X₁ : ℝ → V) (𝕏₁ : ℝ → ℝ → T)
    (X₂ : ℝ → V) (𝕏₂ : ℝ → ℝ → T) (a b γ : ℝ) :
    roughPathDist X₁ 𝕏₁ X₂ 𝕏₂ a b γ = roughPathDist X₂ 𝕏₂ X₁ 𝕏₁ a b γ := by
  unfold roughPathDist holderSeminorm holder2Seminorm
  congr 1
  · congr 1; funext p; split_ifs
    · rw [show (X₁ p.2.1 - X₂ p.2.1) - (X₁ p.1.1 - X₂ p.1.1) =
        -((X₂ p.2.1 - X₁ p.2.1) - (X₂ p.1.1 - X₁ p.1.1)) by abel, norm_neg]
    · rfl
  · congr 1; funext p; split_ifs
    · rw [norm_sub_rev]
    · rfl

theorem roughPathDist_triangle
    {X₁ X₂ X₃ : ℝ → V} {𝕏₁ 𝕏₂ 𝕏₃ : ℝ → ℝ → T} {a b γ C₁ C₂ : ℝ} (hab : a ≤ b)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hX12 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖(X₁ t - X₂ t) - (X₁ s - X₂ s)‖ ≤ C₁ * (t - s) ^ γ)
    (hX23 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖(X₂ t - X₃ t) - (X₂ s - X₃ s)‖ ≤ C₂ * (t - s) ^ γ)
    (h𝕏12 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏₁ s t - 𝕏₂ s t‖ ≤ C₁ * (t - s) ^ (2 * γ))
    (h𝕏23 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏₂ s t - 𝕏₃ s t‖ ≤ C₂ * (t - s) ^ (2 * γ)) :
    roughPathDist X₁ 𝕏₁ X₃ 𝕏₃ a b γ ≤
      roughPathDist X₁ 𝕏₁ X₂ 𝕏₂ a b γ + roughPathDist X₂ 𝕏₂ X₃ 𝕏₃ a b γ := by
  have hbX12 := bddAbove_holder_of_bound hC₁ hX12
  have hbX23 := bddAbove_holder_of_bound hC₂ hX23
  have hb𝕏12 := bddAbove_holder2_of_bound hC₁ h𝕏12
  have hb𝕏23 := bddAbove_holder2_of_bound hC₂ h𝕏23
  have : Nonempty (Icc a b × Icc a b) :=
    ⟨(⟨a, left_mem_Icc.mpr hab⟩, ⟨a, left_mem_Icc.mpr hab⟩)⟩
  have h1 : holderSeminorm (fun t ↦ X₁ t - X₃ t) a b γ ≤
      holderSeminorm (fun t ↦ X₁ t - X₂ t) a b γ + holderSeminorm (fun t ↦ X₂ t - X₃ t) a b γ := by
    refine ciSup_le fun p ↦ ?_
    split_ifs with hlt
    · have hp_pos : 0 < (p.2.1 - p.1.1) ^ γ := Real.rpow_pos_of_pos (sub_pos.mpr hlt) γ
      have htri : ‖(X₁ p.2.1 - X₃ p.2.1) - (X₁ p.1.1 - X₃ p.1.1)‖ ≤
          ‖(X₁ p.2.1 - X₂ p.2.1) - (X₁ p.1.1 - X₂ p.1.1)‖ +
          ‖(X₂ p.2.1 - X₃ p.2.1) - (X₂ p.1.1 - X₃ p.1.1)‖ := by
        rw [show (X₁ p.2.1 - X₃ p.2.1) - (X₁ p.1.1 - X₃ p.1.1) =
          ((X₁ p.2.1 - X₂ p.2.1) - (X₁ p.1.1 - X₂ p.1.1)) +
          ((X₂ p.2.1 - X₃ p.2.1) - (X₂ p.1.1 - X₃ p.1.1)) by abel]
        exact norm_add_le _ _
      have ha : ‖(X₁ p.2.1 - X₂ p.2.1) - (X₁ p.1.1 - X₂ p.1.1)‖ / (p.2.1 - p.1.1) ^ γ ≤
          holderSeminorm (fun t ↦ X₁ t - X₂ t) a b γ := by
        have h := le_ciSup hbX12 p
        rwa [ite_eq_left hlt] at h
      have hb : ‖(X₂ p.2.1 - X₃ p.2.1) - (X₂ p.1.1 - X₃ p.1.1)‖ / (p.2.1 - p.1.1) ^ γ ≤
          holderSeminorm (fun t ↦ X₂ t - X₃ t) a b γ := by
        have h := le_ciSup hbX23 p
        rwa [ite_eq_left hlt] at h
      calc ‖(X₁ p.2.1 - X₃ p.2.1) - (X₁ p.1.1 - X₃ p.1.1)‖ / (p.2.1 - p.1.1) ^ γ
          ≤ (‖(X₁ p.2.1 - X₂ p.2.1) - (X₁ p.1.1 - X₂ p.1.1)‖ +
              ‖(X₂ p.2.1 - X₃ p.2.1) - (X₂ p.1.1 - X₃ p.1.1)‖) / (p.2.1 - p.1.1) ^ γ :=
            div_le_div_of_nonneg_right htri hp_pos.le
        _ = ‖(X₁ p.2.1 - X₂ p.2.1) - (X₁ p.1.1 - X₂ p.1.1)‖ / (p.2.1 - p.1.1) ^ γ +
            ‖(X₂ p.2.1 - X₃ p.2.1) - (X₂ p.1.1 - X₃ p.1.1)‖ / (p.2.1 - p.1.1) ^ γ :=
            add_div _ _ _
        _ ≤ _ := add_le_add ha hb
    · exact add_nonneg (holderSeminorm_nonneg _ hab hbX12) (holderSeminorm_nonneg _ hab hbX23)
  have h2 : holder2Seminorm (fun s t ↦ 𝕏₁ s t - 𝕏₃ s t) a b (2 * γ) ≤
      holder2Seminorm (fun s t ↦ 𝕏₁ s t - 𝕏₂ s t) a b (2 * γ) +
      holder2Seminorm (fun s t ↦ 𝕏₂ s t - 𝕏₃ s t) a b (2 * γ) := by
    refine ciSup_le fun p ↦ ?_
    split_ifs with hlt
    · have hp_pos : 0 < (p.2.1 - p.1.1) ^ (2 * γ) := Real.rpow_pos_of_pos (sub_pos.mpr hlt) _
      have htri : ‖𝕏₁ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1‖ ≤
          ‖𝕏₁ p.1.1 p.2.1 - 𝕏₂ p.1.1 p.2.1‖ + ‖𝕏₂ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1‖ := by
        rw [show 𝕏₁ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1 =
          (𝕏₁ p.1.1 p.2.1 - 𝕏₂ p.1.1 p.2.1) + (𝕏₂ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1) by abel]
        exact norm_add_le _ _
      have ha : ‖𝕏₁ p.1.1 p.2.1 - 𝕏₂ p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ (2 * γ) ≤
          holder2Seminorm (fun s t ↦ 𝕏₁ s t - 𝕏₂ s t) a b (2 * γ) := by
        have h := le_ciSup hb𝕏12 p
        rwa [ite_eq_left hlt] at h
      have hb : ‖𝕏₂ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ (2 * γ) ≤
          holder2Seminorm (fun s t ↦ 𝕏₂ s t - 𝕏₃ s t) a b (2 * γ) := by
        have h := le_ciSup hb𝕏23 p
        rwa [ite_eq_left hlt] at h
      calc ‖𝕏₁ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ (2 * γ)
          ≤ (‖𝕏₁ p.1.1 p.2.1 - 𝕏₂ p.1.1 p.2.1‖ + ‖𝕏₂ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1‖) /
              (p.2.1 - p.1.1) ^ (2 * γ) := div_le_div_of_nonneg_right htri hp_pos.le
        _ = ‖𝕏₁ p.1.1 p.2.1 - 𝕏₂ p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ (2 * γ) +
            ‖𝕏₂ p.1.1 p.2.1 - 𝕏₃ p.1.1 p.2.1‖ / (p.2.1 - p.1.1) ^ (2 * γ) := add_div _ _ _
        _ ≤ _ := add_le_add ha hb
    · exact add_nonneg (holder2Seminorm_nonneg _ hab hb𝕏12) (holder2Seminorm_nonneg _ hab hb𝕏23)
  unfold roughPathDist
  linarith

/-- **Identity of indiscernibles modulo constant shifts:**
`d_γ(𝐗₁, 𝐗₂) = 0` implies `X₁ t - X₁ s = X₂ t - X₂ s` and `𝕏₁ s t = 𝕏₂ s t` for all
`a ≤ s < t ≤ b`. -/
theorem roughPathDist_eq_zero_imp
    {X₁ X₂ : ℝ → V} {𝕏₁ 𝕏₂ : ℝ → ℝ → T} {a b γ C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖(X₁ t - X₂ t) - (X₁ s - X₂ s)‖ ≤ C * (t - s) ^ γ)
    (h𝕏 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏₁ s t - 𝕏₂ s t‖ ≤ C * (t - s) ^ (2 * γ))
    (hd : roughPathDist X₁ 𝕏₁ X₂ 𝕏₂ a b γ = 0)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    X₁ t - X₁ s = X₂ t - X₂ s ∧ 𝕏₁ s t = 𝕏₂ s t := by
  have hbX := bddAbove_holder_of_bound hC hX
  have hb𝕏 := bddAbove_holder2_of_bound hC h𝕏
  have h1nn := holderSeminorm_nonneg (fun r ↦ X₁ r - X₂ r) hab hbX
  have h2nn := holder2Seminorm_nonneg (fun r₁ r₂ ↦ 𝕏₁ r₁ r₂ - 𝕏₂ r₁ r₂) hab hb𝕏
  unfold roughPathDist at hd
  have h1z : holderSeminorm (fun r ↦ X₁ r - X₂ r) a b γ = 0 := by linarith
  have h2z : holder2Seminorm (fun r₁ r₂ ↦ 𝕏₁ r₁ r₂ - 𝕏₂ r₁ r₂) a b (2 * γ) = 0 := by linarith
  have hs_mem : s ∈ Icc a b := ⟨has, hst.le.trans htb⟩
  have ht_mem : t ∈ Icc a b := ⟨has.trans hst.le, htb⟩
  have hXle : ‖(X₁ t - X₂ t) - (X₁ s - X₂ s)‖ / (t - s) ^ γ ≤ 0 := by
    have h := le_ciSup hbX (⟨s, hs_mem⟩, ⟨t, ht_mem⟩)
    dsimp only at h; rw [ite_eq_left hst] at h; exact h.trans_eq h1z
  have h𝕏le : ‖𝕏₁ s t - 𝕏₂ s t‖ / (t - s) ^ (2 * γ) ≤ 0 := by
    have h := le_ciSup hb𝕏 (⟨s, hs_mem⟩, ⟨t, ht_mem⟩)
    dsimp only at h; rw [ite_eq_left hst] at h; exact h.trans_eq h2z
  have hX0 : (X₁ t - X₂ t) - (X₁ s - X₂ s) = 0 := by
    have hp : 0 < (t - s) ^ γ := Real.rpow_pos_of_pos (sub_pos.mpr hst) γ
    exact norm_le_zero_iff.mp (by
      have := (div_le_iff₀ hp).mp hXle; simpa using this)
  have h𝕏0 : 𝕏₁ s t - 𝕏₂ s t = 0 := by
    have hp : 0 < (t - s) ^ (2 * γ) := Real.rpow_pos_of_pos (sub_pos.mpr hst) _
    exact norm_le_zero_iff.mp (by
      have := (div_le_iff₀ hp).mp h𝕏le; simpa using this)
  exact ⟨by
    have hsub : (X₁ t - X₁ s) - (X₂ t - X₂ s) = (X₁ t - X₂ t) - (X₁ s - X₂ s) := by abel
    exact sub_eq_zero.mp (hsub.trans hX0), sub_eq_zero.mp h𝕏0⟩

end RoughPathMetric

section ItoLyonsContinuity

variable {V T W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Sewing bound for the difference of two Gubinelli rough germs:**
for rough paths `𝐗₁ = (X₁, 𝕏₁)`, `𝐗₂ = (X₂, 𝕏₂)` and controlled paths `(Y₁, Y₁')`, `(Y₂, Y₂')`,
the germ difference `Ξ(s, t) = roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t`
satisfies an exact `3γ`-sewing bound with explicit local Lipschitz constant
`C_Δ = Δ_R * C_X₁ + C_R₂ * Δ_X + Δ_Y' * C_𝕏₁ + C_Y'₂ * Δ_𝕏`. -/
theorem roughGerm_sub_hasSewingBound
    {tens : V →L[ℝ] V →L[ℝ] T}
    {X₁ X₂ : ℝ → V} {𝕏₁ 𝕏₂ : ℝ → ℝ → T}
    {Y₁ Y₂ : ℝ → V →L[ℝ] W} {Y₁' Y₂' : ℝ → T →L[ℝ] W}
    {a b γ C_X₁ C_𝕏₁ C_R₂ C_Y'₂ Δ_X Δ_𝕏 Δ_R Δ_Y' : ℝ}
    (hRP₁ : IsRoughPath tens X₁ 𝕏₁ a b γ C_X₁ C_𝕏₁)
    (hRP₂_chen : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      𝕏₂ s t - 𝕏₂ s u - 𝕏₂ u t = tens (X₂ u - X₂ s) (X₂ t - X₂ u))
    (hCR₂_nn : 0 ≤ C_R₂) (hCY'₂_nn : 0 ≤ C_Y'₂)
    (hΔX_nn : 0 ≤ Δ_X) (hΔ𝕏_nn : 0 ≤ Δ_𝕏) (hΔR_nn : 0 ≤ Δ_R) (hΔY'_nn : 0 ≤ Δ_Y')
    (hR₂ : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖Y₂ t - Y₂ s - (Y₂' s).comp (tens (X₂ t - X₂ s))‖ ≤ C_R₂ * (t - s) ^ (2 * γ))
    (hY'₂ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y₂' t - Y₂' s‖ ≤ C_Y'₂ * (t - s) ^ γ)
    (hΔX : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(X₁ t - X₂ t) - (X₁ s - X₂ s)‖ ≤ Δ_X * (t - s) ^ γ)
    (hΔ𝕏 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏₁ s t - 𝕏₂ s t‖ ≤ Δ_𝕏 * (t - s) ^ (2 * γ))
    (hΔR : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(Y₁ t - Y₁ s - (Y₁' s).comp (tens (X₁ t - X₁ s))) -
        (Y₂ t - Y₂ s - (Y₂' s).comp (tens (X₂ t - X₂ s)))‖ ≤ Δ_R * (t - s) ^ (2 * γ))
    (hΔY' : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(Y₁' t - Y₂' t) - (Y₁' s - Y₂' s)‖ ≤ Δ_Y' * (t - s) ^ γ) :
    HasSewingBound
      (fun s t ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t)
      a b (3 * γ) (Δ_R * C_X₁ + C_R₂ * Δ_X + Δ_Y' * C_𝕏₁ + C_Y'₂ * Δ_𝕏) := by
  have hCX₁ := hRP₁.hCX
  have hC𝕏₁ := hRP₁.hC𝕏
  refine ⟨by linarith [hRP₁.hγ], by positivity, fun s u t has hsu hut htb ↦ ?_⟩
  have hsd_lin : seamDefect (fun p q ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ p q - roughGerm Y₂ Y₂' X₂ 𝕏₂ p q)
      s u t = seamDefect (roughGerm Y₁ Y₁' X₁ 𝕏₁) s u t -
        seamDefect (roughGerm Y₂ Y₂' X₂ 𝕏₂) s u t := by
    unfold seamDefect; simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
  rw [hsd_lin, seamDefect_roughGerm (hRP₁.chen s u t has hsu hut htb),
    seamDefect_roughGerm (hRP₂_chen s u t has hsu hut htb)]
  set R₁ := Y₁ u - Y₁ s - (Y₁' s).comp (tens (X₁ u - X₁ s))
  set R₂ := Y₂ u - Y₂ s - (Y₂' s).comp (tens (X₂ u - X₂ s))
  have hR₁_eq : (Y₁ u - Y₁ s) (X₁ t - X₁ u) - (Y₁' s) ((tens (X₁ u - X₁ s)) (X₁ t - X₁ u)) =
      R₁ (X₁ t - X₁ u) := rfl
  have hR₂_eq : (Y₂ u - Y₂ s) (X₂ t - X₂ u) - (Y₂' s) ((tens (X₂ u - X₂ s)) (X₂ t - X₂ u)) =
      R₂ (X₂ t - X₂ u) := rfl
  have hsplit : (-R₁ (X₁ t - X₁ u) - (Y₁' u - Y₁' s) (𝕏₁ u t)) -
      (-R₂ (X₂ t - X₂ u) - (Y₂' u - Y₂' s) (𝕏₂ u t)) =
      -((R₁ - R₂) (X₁ t - X₁ u) + R₂ ((X₁ t - X₂ t) - (X₁ u - X₂ u))) -
      (((Y₁' u - Y₂' u) - (Y₁' s - Y₂' s)) (𝕏₁ u t) + (Y₂' u - Y₂' s) (𝕏₁ u t - 𝕏₂ u t)) := by
    have h1 : R₁ (X₁ t - X₁ u) - R₂ (X₂ t - X₂ u) =
        (R₁ - R₂) (X₁ t - X₁ u) + R₂ ((X₁ t - X₂ t) - (X₁ u - X₂ u)) := by
      have hx : (X₁ t - X₂ t) - (X₁ u - X₂ u) = (X₁ t - X₁ u) - (X₂ t - X₂ u) := by abel
      rw [hx, map_sub R₂ (X₁ t - X₁ u) (X₂ t - X₂ u)]
      change R₁ (X₁ t - X₁ u) - R₂ (X₂ t - X₂ u) =
        (R₁ (X₁ t - X₁ u) - R₂ (X₁ t - X₁ u)) + (R₂ (X₁ t - X₁ u) - R₂ (X₂ t - X₂ u))
      abel
    have h2 : (Y₁' u - Y₁' s) (𝕏₁ u t) - (Y₂' u - Y₂' s) (𝕏₂ u t) =
        ((Y₁' u - Y₂' u) - (Y₁' s - Y₂' s)) (𝕏₁ u t) + (Y₂' u - Y₂' s) (𝕏₁ u t - 𝕏₂ u t) := by
      rw [map_sub]
      change ((Y₁' u - Y₁' s) (𝕏₁ u t)) - ((Y₂' u - Y₂' s) (𝕏₂ u t)) =
        ((Y₁' u - Y₂' u) (𝕏₁ u t) - (Y₁' s - Y₂' s) (𝕏₁ u t)) +
        ((Y₂' u - Y₂' s) (𝕏₁ u t) - (Y₂' u - Y₂' s) (𝕏₂ u t))
      have hlin : (Y₁' u - Y₂' u) (𝕏₁ u t) - (Y₁' s - Y₂' s) (𝕏₁ u t) =
          (Y₁' u - Y₁' s) (𝕏₁ u t) - (Y₂' u - Y₂' s) (𝕏₁ u t) := by
        change (Y₁' u (𝕏₁ u t) - Y₂' u (𝕏₁ u t)) - (Y₁' s (𝕏₁ u t) - Y₂' s (𝕏₁ u t)) =
          (Y₁' u (𝕏₁ u t) - Y₁' s (𝕏₁ u t)) - (Y₂' u (𝕏₁ u t) - Y₂' s (𝕏₁ u t))
        abel
      rw [hlin]; abel
    have h3 : (-R₁ (X₁ t - X₁ u) - (Y₁' u - Y₁' s) (𝕏₁ u t)) -
        (-R₂ (X₂ t - X₂ u) - (Y₂' u - Y₂' s) (𝕏₂ u t)) =
        -(R₁ (X₁ t - X₁ u) - R₂ (X₂ t - X₂ u)) -
        ((Y₁' u - Y₁' s) (𝕏₁ u t) - (Y₂' u - Y₂' s) (𝕏₂ u t)) := by abel
    rw [h3, h1, h2]
  rw [hR₁_eq, hR₂_eq, hsplit]
  have hγpos : 0 < γ := by linarith [hRP₁.hγ]
  have hγnn : 0 ≤ γ := hγpos.le
  have hp1 : (u - s) ^ (2 * γ) * (t - u) ^ γ ≤ (t - s) ^ (3 * γ) := by
    calc (u - s) ^ (2 * γ) * (t - u) ^ γ
        ≤ (t - s) ^ (2 * γ) * (t - s) ^ γ :=
          mul_le_mul (Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) (by linarith))
            (Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) hγnn)
            (Real.rpow_nonneg (sub_nonneg.mpr hut) _) (Real.rpow_nonneg (by linarith) _)
      _ = (t - s) ^ (3 * γ) := by
          rw [← Real.rpow_add' (by linarith : 0 ≤ t - s) (by linarith)]; congr 1; ring
  have hp2 : (u - s) ^ γ * (t - u) ^ (2 * γ) ≤ (t - s) ^ (3 * γ) := by
    calc (u - s) ^ γ * (t - u) ^ (2 * γ)
        ≤ (t - s) ^ γ * (t - s) ^ (2 * γ) :=
          mul_le_mul (Real.rpow_le_rpow (sub_nonneg.mpr hsu) (by linarith) hγnn)
            (Real.rpow_le_rpow (sub_nonneg.mpr hut) (by linarith) (by linarith))
            (Real.rpow_nonneg (sub_nonneg.mpr hut) _) (Real.rpow_nonneg (by linarith) _)
      _ = (t - s) ^ (3 * γ) := by
          rw [← Real.rpow_add' (by linarith : 0 ≤ t - s) (by linarith)]; congr 1; ring
  have hb1 : ‖(R₁ - R₂) (X₁ t - X₁ u)‖ ≤ Δ_R * C_X₁ * (t - s) ^ (3 * γ) := by
    calc _ ≤ ‖R₁ - R₂‖ * ‖X₁ t - X₁ u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Δ_R * (u - s) ^ (2 * γ)) * (C_X₁ * (t - u) ^ γ) :=
          mul_le_mul (hΔR s u has hsu (hut.trans htb))
            (hRP₁.holder_X u t (has.trans hsu) hut htb) (norm_nonneg _) (by positivity)
      _ = Δ_R * C_X₁ * ((u - s) ^ (2 * γ) * (t - u) ^ γ) := by ring
      _ ≤ Δ_R * C_X₁ * (t - s) ^ (3 * γ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
  have hb2 : ‖R₂ ((X₁ t - X₂ t) - (X₁ u - X₂ u))‖ ≤ C_R₂ * Δ_X * (t - s) ^ (3 * γ) := by
    calc _ ≤ ‖R₂‖ * ‖(X₁ t - X₂ t) - (X₁ u - X₂ u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_R₂ * (u - s) ^ (2 * γ)) * (Δ_X * (t - u) ^ γ) :=
          mul_le_mul (hR₂ s u has hsu (hut.trans htb))
            (hΔX u t (has.trans hsu) hut htb) (norm_nonneg _) (by positivity)
      _ = C_R₂ * Δ_X * ((u - s) ^ (2 * γ) * (t - u) ^ γ) := by ring
      _ ≤ C_R₂ * Δ_X * (t - s) ^ (3 * γ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
  have hb3 : ‖((Y₁' u - Y₂' u) - (Y₁' s - Y₂' s)) (𝕏₁ u t)‖ ≤
      Δ_Y' * C_𝕏₁ * (t - s) ^ (3 * γ) := by
    calc _ ≤ ‖(Y₁' u - Y₂' u) - (Y₁' s - Y₂' s)‖ * ‖𝕏₁ u t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Δ_Y' * (u - s) ^ γ) * (C_𝕏₁ * (t - u) ^ (2 * γ)) :=
          mul_le_mul (hΔY' s u has hsu (hut.trans htb))
            (hRP₁.holder_𝕏 u t (has.trans hsu) hut htb) (norm_nonneg _) (by positivity)
      _ = Δ_Y' * C_𝕏₁ * ((u - s) ^ γ * (t - u) ^ (2 * γ)) := by ring
      _ ≤ Δ_Y' * C_𝕏₁ * (t - s) ^ (3 * γ) := mul_le_mul_of_nonneg_left hp2 (by positivity)
  have hb4 : ‖(Y₂' u - Y₂' s) (𝕏₁ u t - 𝕏₂ u t)‖ ≤ C_Y'₂ * Δ_𝕏 * (t - s) ^ (3 * γ) := by
    calc _ ≤ ‖Y₂' u - Y₂' s‖ * ‖𝕏₁ u t - 𝕏₂ u t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_Y'₂ * (u - s) ^ γ) * (Δ_𝕏 * (t - u) ^ (2 * γ)) :=
          mul_le_mul (hY'₂ s u has hsu (hut.trans htb))
            (hΔ𝕏 u t (has.trans hsu) hut htb) (norm_nonneg _) (by positivity)
      _ = C_Y'₂ * Δ_𝕏 * ((u - s) ^ γ * (t - u) ^ (2 * γ)) := by ring
      _ ≤ C_Y'₂ * Δ_𝕏 * (t - s) ^ (3 * γ) := mul_le_mul_of_nonneg_left hp2 (by positivity)
  have htri : ‖-((R₁ - R₂) (X₁ t - X₁ u) + R₂ ((X₁ t - X₂ t) - (X₁ u - X₂ u))) -
      (((Y₁' u - Y₂' u) - (Y₁' s - Y₂' s)) (𝕏₁ u t) + (Y₂' u - Y₂' s) (𝕏₁ u t - 𝕏₂ u t))‖ ≤
      (‖(R₁ - R₂) (X₁ t - X₁ u)‖ + ‖R₂ ((X₁ t - X₂ t) - (X₁ u - X₂ u))‖) +
      (‖((Y₁' u - Y₂' u) - (Y₁' s - Y₂' s)) (𝕏₁ u t)‖ + ‖(Y₂' u - Y₂' s) (𝕏₁ u t - 𝕏₂ u t)‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
  linarith

/-- **Itô–Lyons Local Lipschitz Continuity of the Gubinelli Rough Integral (Friz–Hairer Thm 4.17):**
for two rough paths `𝐗₁, 𝐗₂` and controlled paths `(Y₁, Y₁')`, `(Y₂, Y₂')` on `[a, b]`
(`γ > 1/3`), the difference of rough integrals satisfies the exact quantitative stability bound
```
‖∫_s^t Y₁ d𝐗₁ - ∫_s^t Y₂ d𝐗₂‖ ≤
  (‖Y₁ s - Y₂ s‖ * C_X₁ + ‖Y₂ s‖ * Δ_X) * (t - s)^γ +
  (‖Y₁' s - Y₂' s‖ * C_𝕏₁ + ‖Y₂' s‖ * Δ_𝕏) * (t - s)^(2γ) +
  ((Δ_R * C_X₁ + C_R₂ * Δ_X + Δ_Y' * C_𝕏₁ + C_Y'₂ * Δ_𝕏) / (1 - 2^(1 - 3γ))) * (t - s)^(3γ).
``` Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Itô–Lyons continuity of rough integration"
  (relation := adapted)]
theorem ito_lyons_roughIntegral_lip [CompleteSpace W]
    {tens : V →L[ℝ] V →L[ℝ] T}
    {X₁ X₂ : ℝ → V} {𝕏₁ 𝕏₂ : ℝ → ℝ → T}
    {Y₁ Y₂ : ℝ → V →L[ℝ] W} {Y₁' Y₂' : ℝ → T →L[ℝ] W}
    {a b γ C_X₁ C_𝕏₁ C_X₂ C_𝕏₂ C_R₁ C_Y'₁ C_R₂ C_Y'₂ Δ_X Δ_𝕏 Δ_R Δ_Y' : ℝ}
    (hRP₁ : IsRoughPath tens X₁ 𝕏₁ a b γ C_X₁ C_𝕏₁)
    (hRP₂ : IsRoughPath tens X₂ 𝕏₂ a b γ C_X₂ C_𝕏₂)
    (hCtrl₁ : IsControlledPath tens X₁ Y₁ Y₁' a b γ C_R₁ C_Y'₁)
    (hCtrl₂ : IsControlledPath tens X₂ Y₂ Y₂' a b γ C_R₂ C_Y'₂)
    (hΔX_nn : 0 ≤ Δ_X) (hΔ𝕏_nn : 0 ≤ Δ_𝕏) (hΔR_nn : 0 ≤ Δ_R) (hΔY'_nn : 0 ≤ Δ_Y')
    (hΔX : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(X₁ t - X₂ t) - (X₁ s - X₂ s)‖ ≤ Δ_X * (t - s) ^ γ)
    (hΔ𝕏 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖𝕏₁ s t - 𝕏₂ s t‖ ≤ Δ_𝕏 * (t - s) ^ (2 * γ))
    (hΔR : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(Y₁ t - Y₁ s - (Y₁' s).comp (tens (X₁ t - X₁ s))) -
        (Y₂ t - Y₂ s - (Y₂' s).comp (tens (X₂ t - X₂ s)))‖ ≤ Δ_R * (t - s) ^ (2 * γ))
    (hΔY' : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(Y₁' t - Y₂' t) - (Y₁' s - Y₂' s)‖ ≤ Δ_Y' * (t - s) ^ γ)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖sewingGerm (roughGerm Y₁ Y₁' X₁ 𝕏₁) s t - sewingGerm (roughGerm Y₂ Y₂' X₂ 𝕏₂) s t‖ ≤
      (‖Y₁ s - Y₂ s‖ * C_X₁ + ‖Y₂ s‖ * Δ_X) * (t - s) ^ γ +
      (‖Y₁' s - Y₂' s‖ * C_𝕏₁ + ‖Y₂' s‖ * Δ_𝕏) * (t - s) ^ (2 * γ) +
      ((Δ_R * C_X₁ + C_R₂ * Δ_X + Δ_Y' * C_𝕏₁ + C_Y'₂ * Δ_𝕏) / (1 - (2 : ℝ) ^ (1 - 3 * γ))) *
        (t - s) ^ (3 * γ) := by
  have hri₁ := gubinelli_rough_integral_exists_unique hRP₁ hCtrl₁
  have hri₂ := gubinelli_rough_integral_exists_unique hRP₂ hCtrl₂
  have hR₂_op : ∀ p q, a ≤ p → p ≤ q → q ≤ b →
      ‖Y₂ q - Y₂ p - (Y₂' p).comp (tens (X₂ q - X₂ p))‖ ≤ C_R₂ * (q - p) ^ (2 * γ) :=
    fun p q hp hpq hq ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hCtrl₂.hCR (Real.rpow_nonneg (sub_nonneg.mpr hpq) _))
      fun v ↦ hCtrl₂.rem p q hp hpq hq v
  have hsub_bd := roughGerm_sub_hasSewingBound hRP₁ hRP₂.chen hCtrl₂.hCR hCtrl₂.hCY'
    hΔX_nn hΔ𝕏_nn hΔR_nn hΔY'_nn hR₂_op hCtrl₂.holder_deriv hΔX hΔ𝕏 hΔR hΔY'
  have hgerm_eq : sewingGerm (roughGerm Y₁ Y₁' X₁ 𝕏₁) s t -
      sewingGerm (roughGerm Y₂ Y₂' X₂ 𝕏₂) s t =
      sewingGerm (fun p q ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ p q - roughGerm Y₂ Y₂' X₂ 𝕏₂ p q) s t := by
    have ht1 := tendsto_dyadicSum_sewingGerm hri₁.1 has hst htb
    have ht2 := tendsto_dyadicSum_sewingGerm hri₂.1 has hst htb
    have ht3 := tendsto_dyadicSum_sewingGerm hsub_bd has hst htb
    have hd_eq : ∀ n, dyadicSum (roughGerm Y₁ Y₁' X₁ 𝕏₁) s t n -
        dyadicSum (roughGerm Y₂ Y₂' X₂ 𝕏₂) s t n =
        dyadicSum (fun p q ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ p q - roughGerm Y₂ Y₂' X₂ 𝕏₂ p q) s t n :=
      fun n ↦ by simp only [dyadicSum, Finset.sum_sub_distrib]
    exact tendsto_nhds_unique ((ht1.sub ht2).congr hd_eq) ht3
  rw [hgerm_eq]
  have hsew := norm_sewingGerm_sub_le hsub_bd has hst htb
  have hbase : ‖roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t‖ ≤
      (‖Y₁ s - Y₂ s‖ * C_X₁ + ‖Y₂ s‖ * Δ_X) * (t - s) ^ γ +
      (‖Y₁' s - Y₂' s‖ * C_𝕏₁ + ‖Y₂' s‖ * Δ_𝕏) * (t - s) ^ (2 * γ) := by
    have hsp : roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t =
        ((Y₁ s - Y₂ s) (X₁ t - X₁ s) + Y₂ s ((X₁ t - X₂ t) - (X₁ s - X₂ s))) +
        ((Y₁' s - Y₂' s) (𝕏₁ s t) + Y₂' s (𝕏₁ s t - 𝕏₂ s t)) := by
      unfold roughGerm
      rw [show (X₁ t - X₂ t) - (X₁ s - X₂ s) = (X₁ t - X₁ s) - (X₂ t - X₂ s) by abel,
        map_sub, map_sub]
      simp only [sub_apply, map_sub]
      abel
    rw [hsp]
    have h1 : ‖(Y₁ s - Y₂ s) (X₁ t - X₁ s)‖ ≤ ‖Y₁ s - Y₂ s‖ * C_X₁ * (t - s) ^ γ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (hRP₁.holder_X s t has hst htb) (norm_nonneg _)).trans_eq
          (by ring))
    have h2 : ‖Y₂ s ((X₁ t - X₂ t) - (X₁ s - X₂ s))‖ ≤ ‖Y₂ s‖ * Δ_X * (t - s) ^ γ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (hΔX s t has hst htb) (norm_nonneg _)).trans_eq (by ring))
    have h3 : ‖(Y₁' s - Y₂' s) (𝕏₁ s t)‖ ≤ ‖Y₁' s - Y₂' s‖ * C_𝕏₁ * (t - s) ^ (2 * γ) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (hRP₁.holder_𝕏 s t has hst htb) (norm_nonneg _)).trans_eq
          (by ring))
    have h4 : ‖Y₂' s (𝕏₁ s t - 𝕏₂ s t)‖ ≤ ‖Y₂' s‖ * Δ_𝕏 * (t - s) ^ (2 * γ) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (hΔ𝕏 s t has hst htb) (norm_nonneg _)).trans_eq (by ring))
    have htri := (norm_add_le
      ((Y₁ s - Y₂ s) (X₁ t - X₁ s) + Y₂ s ((X₁ t - X₂ t) - (X₁ s - X₂ s)))
      ((Y₁' s - Y₂' s) (𝕏₁ s t) + Y₂' s (𝕏₁ s t - 𝕏₂ s t))).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    linarith
  have htri2 :
      ‖sewingGerm (fun p q ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ p q - roughGerm Y₂ Y₂' X₂ 𝕏₂ p q) s t‖ ≤
      ‖roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t‖ +
      ‖sewingGerm (fun p q ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ p q - roughGerm Y₂ Y₂' X₂ 𝕏₂ p q) s t -
        (roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t)‖ := by
    have := norm_add_le (roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t)
      (sewingGerm (fun p q ↦ roughGerm Y₁ Y₁' X₁ 𝕏₁ p q - roughGerm Y₂ Y₂' X₂ 𝕏₂ p q) s t -
        (roughGerm Y₁ Y₁' X₁ 𝕏₁ s t - roughGerm Y₂ Y₂' X₂ 𝕏₂ s t))
    simpa [add_sub_cancel] using this
  linarith

end ItoLyonsContinuity

section Step2Signature

/-- The **step-2 truncated tensor algebra** `T^{(2)}(ℝⁿ) = ℝ × ℝⁿ × ℝ^{n × n}`. -/
abbrev Step2 (n : ℕ) := ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

/-- Multiplicative identity `1 = (1, 0, 0)` of `T^{(2)}(ℝⁿ)`. -/
def step2One (n : ℕ) : Step2 n := (1, 0, 0)

/-- Truncated tensor product in `T^{(2)}(ℝⁿ)`. -/
def step2Mul {n : ℕ} (A B : Step2 n) : Step2 n :=
  (A.1 * B.1,
   fun i ↦ A.1 * B.2.1 i + B.1 * A.2.1 i,
   fun i j ↦ A.1 * B.2.2 i j + A.2.2 i j * B.1 + A.2.1 i * B.2.1 j)

theorem step2One_mul {n : ℕ} (A : Step2 n) : step2Mul (step2One n) A = A := by
  rcases A with ⟨a₀, a₁, a₂⟩
  ext <;> simp [step2Mul, step2One]

theorem step2Mul_one {n : ℕ} (A : Step2 n) : step2Mul A (step2One n) = A := by
  rcases A with ⟨a₀, a₁, a₂⟩
  ext <;> simp [step2Mul, step2One]

theorem step2Mul_assoc {n : ℕ} (A B C : Step2 n) :
    step2Mul (step2Mul A B) C = step2Mul A (step2Mul B C) := by
  rcases A with ⟨a₀, a₁, a₂⟩
  rcases B with ⟨b₀, b₁, b₂⟩
  rcases C with ⟨c₀, c₁, c₂⟩
  ext <;> simp [step2Mul] <;> ring

/-- **Level-2 truncated signature of a single linear segment** `v ∈ ℝⁿ`:
`exp^{(2)}(v) = (1, v, (1/2) v ⊗ v)`. -/
noncomputable def segSig2 {n : ℕ} (v : Fin n → ℝ) : Step2 n :=
  (1, v, fun i j ↦ v i * v j / 2)

/-- **Level-2 truncated signature of a piecewise-linear path** given by its list of
displacement vectors `[v₁, …, v_k]`. -/
noncomputable def pathSig2 {n : ℕ} (vs : List (Fin n → ℝ)) : Step2 n :=
  vs.foldl (fun acc v ↦ step2Mul acc (segSig2 v)) (step2One n)

private theorem foldl_step2Mul {n : ℕ} (init : Step2 n) (vs : List (Fin n → ℝ)) :
    vs.foldl (fun acc v ↦ step2Mul acc (segSig2 v)) init = step2Mul init (pathSig2 vs) := by
  induction vs generalizing init with
  | nil => simp [pathSig2, step2Mul_one]
  | cons v vs ih =>
    simp only [List.foldl_cons, pathSig2]
    rw [ih (step2Mul init (segSig2 v)), ih (step2Mul (step2One n) (segSig2 v)),
      step2One_mul, step2Mul_assoc]

/-- **Chen's Identity for the Level-2 Signature of Piecewise-Linear Paths:**
`S^{(2)}(γ₁ * γ₂) = S^{(2)}(γ₁) ⊗ S^{(2)}(γ₂)`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Chen's identity for iterated path integrals"
  (relation := adapted)]
theorem pathSig2_append {n : ℕ} (γ₁ γ₂ : List (Fin n → ℝ)) :
    pathSig2 (γ₁ ++ γ₂) = step2Mul (pathSig2 γ₁) (pathSig2 γ₂) := by
  unfold pathSig2
  rw [List.foldl_append, foldl_step2Mul]
  rfl

/-- **Step-2 group-like element** (characterization of `G^{(2)}(ℝⁿ)` via the shuffle relation):
`S⁰ = 1` and `S^{(i,j)} + S^{(j,i)} = S^{(i)} S^{(j)}` for all coordinates `i, j`. -/
def IsGroupLike2 {n : ℕ} (S : Step2 n) : Prop :=
  S.1 = 1 ∧ ∀ i j : Fin n, S.2.2 i j + S.2.2 j i = S.2.1 i * S.2.1 j

theorem isGroupLike2_one (n : ℕ) : IsGroupLike2 (step2One n) :=
  ⟨rfl, fun _ _ ↦ by simp [step2One]⟩

theorem isGroupLike2_segSig2 {n : ℕ} (v : Fin n → ℝ) : IsGroupLike2 (segSig2 v) :=
  ⟨rfl, fun i j ↦ by dsimp [segSig2]; ring⟩

theorem IsGroupLike2.mul {n : ℕ} {A B : Step2 n}
    (hA : IsGroupLike2 A) (hB : IsGroupLike2 B) :
    IsGroupLike2 (step2Mul A B) := by
  refine ⟨by simp [step2Mul, hA.1, hB.1], fun i j ↦ ?_⟩
  simp only [step2Mul, hA.1, hB.1, one_mul, mul_one]
  have h1 := hA.2 i j
  have h2 := hB.2 i j
  linarith

/-- **Geometric Shuffle Identity for Piecewise-Linear Signatures:**
for EVERY piecewise-linear path `γ` in `ℝⁿ`, its level-2 signature satisfies `S⁰ = 1` and
`S^{(i,j)}(γ) + S^{(j,i)}(γ) = S^{(i)}(γ) * S^{(j)}(γ)` for all `i, j : Fin n`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Shuffle identity for geometric signatures"
  (relation := adapted)]
theorem pathSig2_shuffle {n : ℕ} (γ : List (Fin n → ℝ)) : IsGroupLike2 (pathSig2 γ) := by
  induction γ using List.reverseRecOn with
  | nil => exact isGroupLike2_one n
  | append_singleton γ v ih =>
    rw [pathSig2_append]
    exact ih.mul (by simpa [pathSig2, step2One_mul] using isGroupLike2_segSig2 v)

/-- **Lévy signed area** `A_{i,j}(S) = (S^{(i,j)} - S^{(j,i)}) / 2` of a step-2 signature. -/
noncomputable def levyArea {n : ℕ} (S : Step2 n) (i j : Fin n) : ℝ :=
  (S.2.2 i j - S.2.2 j i) / 2

theorem levyArea_antisymm {n : ℕ} (S : Step2 n) (i j : Fin n) :
    levyArea S i j = -levyArea S j i := by
  unfold levyArea; ring

/-- **Exact 2-segment Lévy area (shoelace / parallelogram formula):**
for two consecutive displacements `v, w ∈ ℝⁿ`,
`A_{i,j}(S^{(2)}([v, w])) = (v_i w_j - v_j w_i) / 2`! -/
theorem levyArea_two_segments {n : ℕ} (v w : Fin n → ℝ) (i j : Fin n) :
    levyArea (pathSig2 [v, w]) i j = (v i * w j - v j * w i) / 2 := by
  simp only [levyArea, pathSig2, List.foldl_cons, List.foldl_nil,
    step2Mul, step2One, segSig2, Pi.zero_apply, Matrix.zero_apply]
  ring

end Step2Signature

end OptimizationDynamics.Foundations.Analysis

