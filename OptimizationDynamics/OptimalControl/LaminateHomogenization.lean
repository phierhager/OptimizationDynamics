/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Sequential Rank-1 Laminates, Hashin–Shtrikman Bounds, and SIMP Realizability

This module formalizes the two-phase optimal conductivity bounds and microstructure theory of
Hashin–Shtrikman (1962), Murat–Tartar (1985), Allaire (2002, Chapter 2), and Bendsøe–Sigmund
(1999 / 2003):

1. **Exact rank-1 lamination & AM–HM anisotropy**:
   - `voigtMean α β θ = θ α + (1 - θ) β` (parallel eigenvalue) and
     `reussMean α β θ = (θ / α + (1 - θ) / β)⁻¹` (perpendicular eigenvalue).
   - `rank1_bounds_and_gap`: exact AM–HM gap identity and strict anisotropy `μ_- < μ_+` for
     `α < β` and `0 < θ < 1`.
   - `tartar_murat_rank1_identity`: exact normal and tangential Murat–Tartar lamination
     equations for isotropic phases `α I`, `β I`.
2. **Hashin–Shtrikman (1962) bounds & sequential rank-`d` laminate attainment**:
   - `hsLower α β d θ = α + (1 - θ) / (1 / (β - α) + θ / (d α))`.
   - `hsUpper α β d θ = β - θ / (1 / (β - α) - (1 - θ) / (d β))`.
   - `hs_hierarchy`: exact chain `reussMean ≤ hsLower ≤ hsUpper ≤ voigtMean` for all `d ≥ 1`,
     `0 < α < β`, `θ ∈ [0, 1]`.
   - `hs_collapse_1d`: exact collapse `hsLower = reussMean = hsUpper` at `d = 1`.
   - `rank_d_attains_hsLower` & `rank_d_attains_hsUpper`: exact attainment by isotropic sequential
     rank-`d` laminates with uniform direction weights `m_i = 1 / d` (Allaire Theorem 2.2.13).
3. **Void-phase limit & Bendsøe–Sigmund SIMP physical realizability**:
   - `hsUpper_void_limit`: exact `α → 0⁺` limit `hsUpperVoid d ρ = (d - 1) ρ / (d - ρ)` for
     solid fraction `ρ = 1 - θ`.
   - `simp_d_realizable_iff`: for every `d ≥ 2`,
     **`(∀ ρ ∈ [0, 1], ρ ^ p ≤ hsUpperVoid d ρ) ↔ d / (d - 1) ≤ p`**!
   - `simp_2d_realizable_iff`: exact classic Bendsøe–Sigmund condition **`p ≥ 2` in 2D**!
   - `simp_nonphysical_counterexamples`: explicit violation of Hashin–Shtrikman by `p = 1` in 2D
     (`1 / 2 > 1 / 3`) and 3D (`1 / 2 > 2 / 5`).

Standard background references include [evans2010] and Allaire (2002) / Bendsøe–Sigmund (2003).
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace OptimizationDynamics.OptimalControl.LaminateHomogenization

section Rank1Laminates

/-- Voigt (arithmetic / parallel) effective conductivity `θ α + (1 - θ) β`. -/
def voigtMean (α β θ : ℝ) : ℝ := θ * α + (1 - θ) * β

/-- Reuss (harmonic / perpendicular) effective conductivity `(θ / α + (1 - θ) / β)⁻¹`. -/
def reussMean (α β θ : ℝ) : ℝ := (θ / α + (1 - θ) / β)⁻¹

/-- **Exact AM–HM gap and ordering** for a rank-1 laminate of isotropic phases `α ≤ β`:
`α ≤ μ_- ≤ μ_+ ≤ β`, with exact gap `θ (1 - θ) (β - α)² / (θ β + (1 - θ) α)`. -/
@[main_result, folklore]
theorem rank1_bounds_and_gap {α β θ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let μm := reussMean α β θ
    let μp := voigtMean α β θ
    α ≤ μm ∧ μm ≤ μp ∧ μp ≤ β ∧
    μp - μm = θ * (1 - θ) * (β - α) ^ 2 / (θ * β + (1 - θ) * α) := by
  intro μm μp
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hden : 0 < θ * β + (1 - θ) * α := by nlinarith
  have hμm_eq : μm = α * β / (θ * β + (1 - θ) * α) := by
    unfold μm reussMean; field_simp [hα.ne', hβ.ne', hden.ne']
  have hgap : μp - μm = θ * (1 - θ) * (β - α) ^ 2 / (θ * β + (1 - θ) * α) := by
    rw [hμm_eq]; unfold μp voigtMean
    rw [eq_div_iff hden.ne']
    have hmul := div_mul_cancel₀ (α * β) hden.ne'
    calc (θ * α + (1 - θ) * β - α * β / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α)
        = (θ * α + (1 - θ) * β) * (θ * β + (1 - θ) * α) -
            (α * β / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α) := by ring
      _ = (θ * α + (1 - θ) * β) * (θ * β + (1 - θ) * α) - α * β := by rw [hmul]
      _ = θ * (1 - θ) * (β - α) ^ 2 := by ring
  refine ⟨?_, ?_, ?_, hgap⟩
  · rw [hμm_eq, le_div_iff₀ hden]
    have : α * (θ * β + (1 - θ) * α) - α * β = -α * (1 - θ) * (β - α) := by ring
    nlinarith [mul_nonneg (mul_nonneg hα.le (by linarith : 0 ≤ 1 - θ)) (sub_nonneg.mpr hαβ)]
  · have hnn : 0 ≤ θ * (1 - θ) * (β - α) ^ 2 / (θ * β + (1 - θ) * α) :=
      div_nonneg (mul_nonneg (mul_nonneg hθ0 (by linarith)) (sq_nonneg _)) hden.le
    linarith
  · unfold μp voigtMean; nlinarith

/-- **Strict anisotropy of nontrivial rank-1 laminates**: `μ_- < μ_+` for `α < β`, `0 < θ < 1`. -/
theorem rank1_strict_anisotropy {α β θ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    reussMean α β θ < voigtMean α β θ := by
  have hgap := (rank1_bounds_and_gap hα hαβ.le hθ0.le hθ1.le).2.2.2
  have hβ : 0 < β := hα.trans hαβ
  have hden : 0 < θ * β + (1 - θ) * α := by nlinarith
  have hpos : 0 < θ * (1 - θ) * (β - α) ^ 2 / (θ * β + (1 - θ) * α) :=
    div_pos (mul_pos (mul_pos hθ0 (by linarith)) (sq_pos_of_pos (sub_pos.mpr hαβ))) hden
  linarith

/-- **Exact Tartar–Murat rank-1 lamination equations** for isotropic phases `α I`, `β I`:
- tangential direction: `(1 - θ) / (μ_+ - α) = 1 / (β - α)`,
- normal direction: `(1 - θ) / (μ_- - α) = 1 / (β - α) + θ / α`. -/
theorem tartar_murat_rank1_identity {α β θ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (1 - θ) / (voigtMean α β θ - α) = 1 / (β - α) ∧
    (1 - θ) / (reussMean α β θ - α) = 1 / (β - α) + θ / α := by
  have hβ : 0 < β := hα.trans hαβ
  have hden : 0 < θ * β + (1 - θ) * α := by nlinarith
  have hba : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
  have h1mθ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  constructor
  · unfold voigtMean
    rw [show θ * α + (1 - θ) * β - α = (1 - θ) * (β - α) by ring]
    field_simp [h1mθ, hba]
  · have hμm_eq : reussMean α β θ = α * β / (θ * β + (1 - θ) * α) := by
      unfold reussMean; field_simp [hα.ne', hβ.ne', hden.ne']
    have hdiff : reussMean α β θ - α = (1 - θ) * α * (β - α) / (θ * β + (1 - θ) * α) := by
      rw [hμm_eq, eq_div_iff hden.ne']
      calc (α * β / (θ * β + (1 - θ) * α) - α) * (θ * β + (1 - θ) * α)
          = (α * β / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α) -
              α * (θ * β + (1 - θ) * α) := by ring
        _ = α * β - α * (θ * β + (1 - θ) * α) := by rw [div_mul_cancel₀ _ hden.ne']
        _ = (1 - θ) * α * (β - α) := by ring
    rw [hdiff, div_div_eq_mul_div,
      div_eq_iff (mul_ne_zero (mul_ne_zero h1mθ hα.ne') hba)]
    field_simp [hα.ne', hba]; ring

end Rank1Laminates

section HashinShtrikmanAndRankD

/-- **Hashin–Shtrikman lower bound** in dimension `d` for phases `α < β` with volume fraction `θ`
of phase `α` (matrix `α`, inclusions `β`). -/
def hsLower (α β : ℝ) (d : ℕ) (θ : ℝ) : ℝ :=
  α + (1 - θ) / (1 / (β - α) + θ / ((d : ℝ) * α))

/-- **Hashin–Shtrikman upper bound** in dimension `d` for phases `α < β` with volume fraction `θ`
of phase `α` (matrix `β`, inclusions `α`). -/
def hsUpper (α β : ℝ) (d : ℕ) (θ : ℝ) : ℝ :=
  β - θ / (1 / (β - α) - (1 - θ) / ((d : ℝ) * β))

/-- **Sequential rank-`d` laminate principal eigenvalue** with matrix core `α`, inclusion `β`,
and lamination direction weight `m_i` (`∑ m_i = 1`). -/
def rankDLaminateEig (α β θ mi : ℝ) : ℝ :=
  α + (1 - θ) / (1 / (β - α) + θ * mi / α)

/-- **Exact sequential rank-`d` laminate attainment of `hsLower`** (Allaire 2002, Thm. 2.2.13):
equal direction weights `m_i = 1 / d` recover `hsLower α β d θ` identically! -/
@[main_result, folklore]
theorem rank_d_attains_hsLower (α β θ : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    rankDLaminateEig α β θ (1 / (d : ℝ)) = hsLower α β d θ := by
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd).ne'
  unfold rankDLaminateEig hsLower; congr 3; field_simp [hdn]

/-- **Exact dual sequential rank-`d` laminate attainment of `hsUpper`**:
reversing phases `(α ↔ β, θ ↔ 1 - θ)` with equal weights `m_i = 1 / d` recovers
`hsUpper α β d θ` identically! -/
@[main_result, folklore]
theorem rank_d_attains_hsUpper {α β θ : ℝ} {d : ℕ}
    (hαβ : α < β) (hd : 1 ≤ d) (hβ : 0 < β) :
    rankDLaminateEig β α (1 - θ) (1 / (d : ℝ)) = hsUpper α β d θ := by
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn : (d : ℝ) ≠ 0 := by linarith
  have hba : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
  unfold rankDLaminateEig hsUpper
  rw [show 1 - (1 - θ) = θ by ring, show α - β = -(β - α) by ring,
    show 1 / -(β - α) + (1 - θ) * (1 / (d : ℝ)) / β =
      -(1 / (β - α) - (1 - θ) / ((d : ℝ) * β)) by field_simp [hdn, hba, hβ.ne']; ring,
    div_neg]
  ring

lemma hsLower_eq_frac {α β θ : ℝ} {d : ℕ}
    (hα : 0 < α) (hαβ : α < β) (hd : 1 ≤ d) (hθ0 : 0 ≤ θ) :
    hsLower α β d θ =
      α + (1 - θ) * (d : ℝ) * α * (β - α) / ((d : ℝ) * α + θ * (β - α)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have hden : 0 < (d : ℝ) * α + θ * (β - α) := by nlinarith
  have hinner : 1 / (β - α) + θ / ((d : ℝ) * α) =
      ((d : ℝ) * α + θ * (β - α)) / ((d : ℝ) * α * (β - α)) := by
    field_simp [hba.ne', hd_pos.ne', hα.ne']
  unfold hsLower; rw [hinner, div_div_eq_mul_div]; ring

lemma hsUpper_eq_frac {α β θ : ℝ} {d : ℕ}
    (hαβ : α < β) (hβ : 0 < β) (hd : 1 ≤ d) (_hθ1 : θ ≤ 1) (_hα0 : 0 ≤ α) :
    hsUpper α β d θ =
      β - θ * (d : ℝ) * β * (β - α) / ((d : ℝ) * β - (1 - θ) * (β - α)) := by
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have hinner : 1 / (β - α) - (1 - θ) / ((d : ℝ) * β) =
      ((d : ℝ) * β - (1 - θ) * (β - α)) / ((d : ℝ) * β * (β - α)) := by
    field_simp [hba.ne', hd_pos.ne', hβ.ne']
  unfold hsUpper; rw [hinner, div_div_eq_mul_div]; ring

/-- **Exact `d = 1` collapse** of the Hashin–Shtrikman interval to the Reuss harmonic mean. -/
theorem hs_collapse_1d {α β θ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    hsLower α β 1 θ = reussMean α β θ ∧ hsUpper α β 1 θ = reussMean α β θ := by
  have hβ : 0 < β := hα.trans hαβ
  have hden : 0 < θ * β + (1 - θ) * α := by nlinarith
  have hμm : reussMean α β θ = α * β / (θ * β + (1 - θ) * α) := by
    unfold reussMean; field_simp [hα.ne', hβ.ne', hden.ne']
  constructor
  · rw [hsLower_eq_frac hα hαβ le_rfl hθ0, hμm]; push_cast
    rw [show 1 * α + θ * (β - α) = θ * β + (1 - θ) * α by ring]
    rw [eq_div_iff hden.ne']
    calc (α + (1 - θ) * 1 * α * (β - α) / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α)
        = α * (θ * β + (1 - θ) * α) +
            ((1 - θ) * 1 * α * (β - α) / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α) := by
            ring
      _ = α * (θ * β + (1 - θ) * α) + (1 - θ) * 1 * α * (β - α) := by
            rw [div_mul_cancel₀ _ hden.ne']
      _ = α * β := by ring
  · rw [hsUpper_eq_frac hαβ hβ le_rfl hθ1 hα.le, hμm]; push_cast
    rw [show 1 * β - (1 - θ) * (β - α) = θ * β + (1 - θ) * α by ring]
    rw [eq_div_iff hden.ne']
    calc (β - θ * 1 * β * (β - α) / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α)
        = β * (θ * β + (1 - θ) * α) -
            (θ * 1 * β * (β - α) / (θ * β + (1 - θ) * α)) * (θ * β + (1 - θ) * α) := by ring
      _ = β * (θ * β + (1 - θ) * α) - θ * 1 * β * (β - α) := by
            rw [div_mul_cancel₀ _ hden.ne']
      _ = α * β := by ring

/-- **Complete Hashin–Shtrikman ordering hierarchy** in every dimension `d ≥ 1`:
**`reussMean α β θ ≤ hsLower α β d θ ≤ hsUpper α β d θ ≤ voigtMean α β θ`**. -/
@[main_result, folklore]
theorem hs_hierarchy {α β θ : ℝ} {d : ℕ}
    (hα : 0 < α) (hαβ : α < β) (hd : 1 ≤ d) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    reussMean α β θ ≤ hsLower α β d θ ∧
    hsLower α β d θ ≤ hsUpper α β d θ ∧
    hsUpper α β d θ ≤ voigtMean α β θ := by
  have hβ : 0 < β := hα.trans hαβ
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have hdenL : 0 < 1 / (β - α) + θ / ((d : ℝ) * α) := by positivity
  have hdenU : 0 < 1 / (β - α) - (1 - θ) / ((d : ℝ) * β) := by
    have : (1 - θ) / ((d : ℝ) * β) < 1 / (β - α) := by
      rw [div_lt_div_iff₀ (by positivity) hba]; nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← (hs_collapse_1d hα hαβ hθ0 hθ1).1]
    unfold hsLower; push_cast
    have hle : 1 / (β - α) + θ / ((d : ℝ) * α) ≤ 1 / (β - α) + θ / (1 * α) := by
      have : θ / ((d : ℝ) * α) ≤ θ / α :=
        div_le_div_of_nonneg_left hθ0 hα (by nlinarith)
      simpa using this
    linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ 1 - θ) hdenL hle]
  · rw [hsLower_eq_frac hα hαβ hd hθ0, hsUpper_eq_frac hαβ hβ hd hθ1 hα.le]
    have h1 : 0 < (d : ℝ) * β - (1 - θ) * (β - α) := by nlinarith
    have h2 : 0 < (d : ℝ) * α + θ * (β - α) := by nlinarith
    have hdiff_eq :
        (β - θ * (d : ℝ) * β * (β - α) / ((d : ℝ) * β - (1 - θ) * (β - α))) -
        (α + (1 - θ) * (d : ℝ) * α * (β - α) / ((d : ℝ) * α + θ * (β - α))) =
        θ * (1 - θ) * ((d : ℝ) - 1) * (β - α) ^ 3 /
          (((d : ℝ) * β - (1 - θ) * (β - α)) * ((d : ℝ) * α + θ * (β - α))) := by
      rw [eq_div_iff (mul_ne_zero h1.ne' h2.ne')]
      have hm1 := div_mul_cancel₀ (θ * (d : ℝ) * β * (β - α)) h1.ne'
      have hm2 := div_mul_cancel₀ ((1 - θ) * (d : ℝ) * α * (β - α)) h2.ne'
      calc ((β - θ * (d : ℝ) * β * (β - α) / ((d : ℝ) * β - (1 - θ) * (β - α))) -
              (α + (1 - θ) * (d : ℝ) * α * (β - α) / ((d : ℝ) * α + θ * (β - α)))) *
            (((d : ℝ) * β - (1 - θ) * (β - α)) * ((d : ℝ) * α + θ * (β - α)))
          = (β - α) * ((d : ℝ) * β - (1 - θ) * (β - α)) * ((d : ℝ) * α + θ * (β - α)) -
            (θ * (d : ℝ) * β * (β - α) / ((d : ℝ) * β - (1 - θ) * (β - α))) *
              ((d : ℝ) * β - (1 - θ) * (β - α)) * ((d : ℝ) * α + θ * (β - α)) -
            ((1 - θ) * (d : ℝ) * α * (β - α) / ((d : ℝ) * α + θ * (β - α))) *
              ((d : ℝ) * α + θ * (β - α)) * ((d : ℝ) * β - (1 - θ) * (β - α)) := by ring
        _ = (β - α) * ((d : ℝ) * β - (1 - θ) * (β - α)) * ((d : ℝ) * α + θ * (β - α)) -
            θ * (d : ℝ) * β * (β - α) * ((d : ℝ) * α + θ * (β - α)) -
            (1 - θ) * (d : ℝ) * α * (β - α) * ((d : ℝ) * β - (1 - θ) * (β - α)) := by
              rw [hm1, hm2]
        _ = θ * (1 - θ) * ((d : ℝ) - 1) * (β - α) ^ 3 := by ring
    have hnn : 0 ≤ θ * (1 - θ) * ((d : ℝ) - 1) * (β - α) ^ 3 /
        (((d : ℝ) * β - (1 - θ) * (β - α)) * ((d : ℝ) * α + θ * (β - α))) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ0 (by linarith)) (by linarith))
        (pow_nonneg hba.le 3)) (mul_nonneg h1.le h2.le)
    linarith
  · unfold hsUpper voigtMean
    have hle : 1 / (β - α) - (1 - θ) / ((d : ℝ) * β) ≤ 1 / (β - α) := by
      linarith [div_nonneg (by linarith : 0 ≤ 1 - θ) (by positivity : 0 ≤ (d : ℝ) * β)]
    have hdiv : θ * (β - α) ≤ θ / (1 / (β - α) - (1 - θ) / ((d : ℝ) * β)) := by
      calc θ * (β - α) = θ / (1 / (β - α)) := by field_simp [hba.ne']
        _ ≤ θ / (1 / (β - α) - (1 - θ) / ((d : ℝ) * β)) :=
            div_le_div_of_nonneg_left hθ0 hdenU hle
    linarith

end HashinShtrikmanAndRankD

section SIMPRealizability

/-- **Void-phase Hashin–Shtrikman upper bound** in dimension `d` for solid fraction `ρ ∈ [0, 1]`:
`hsUpperVoid d ρ = (d - 1) * ρ / (d - ρ)` (equals `ρ / (2 - ρ)` in 2D, `2 ρ / (3 - ρ)` in 3D). -/
def hsUpperVoid (d : ℕ) (ρ : ℝ) : ℝ :=
  ((d : ℝ) - 1) * ρ / ((d : ℝ) - ρ)

/-- Exact void limit `α → 0⁺` of `hsUpper α 1 d (1 - ρ) = (d - 1) ρ / (d - ρ)`. -/
theorem hsUpper_void_limit {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) :
    Tendsto (fun α : ℝ ↦ hsUpper α 1 d (1 - ρ)) (𝓝[>] 0) (𝓝 (hsUpperVoid d ρ)) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden0 : (d : ℝ) - ρ > 0 := by linarith
  have hev : (fun α : ℝ ↦ hsUpper α 1 d (1 - ρ)) =ᶠ[𝓝[>] 0]
      fun α ↦ 1 - (1 - ρ) * (d : ℝ) * (1 - α) / ((d : ℝ) - ρ * (1 - α)) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with α ⟨hα0, hα1⟩
    rw [hsUpper_eq_frac hα1 one_pos (by omega) (by linarith) hα0.le]
    congr 1; ring_nf
  have hlim : Tendsto
      (fun α : ℝ ↦ 1 - (1 - ρ) * (d : ℝ) * (1 - α) / ((d : ℝ) - ρ * (1 - α)))
      (𝓝[>] 0) (𝓝 (1 - (1 - ρ) * (d : ℝ) * (1 - 0) / ((d : ℝ) - ρ * (1 - 0)))) := by
    have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hnum := ((hid.const_sub 1).const_mul ((1 - ρ) * (d : ℝ)))
    have hden := ((hid.const_sub 1).const_mul ρ).const_sub (d : ℝ)
    have hq := hnum.div hden (by simpa using hden0.ne')
    exact (by simpa only [Pi.div_def] using hq.const_sub 1)
  have heq : 1 - (1 - ρ) * (d : ℝ) * (1 - 0) / ((d : ℝ) - ρ * (1 - 0)) = hsUpperVoid d ρ := by
    unfold hsUpperVoid; field_simp [hden0.ne']; ring
  exact (hlim.congr' hev.symm).trans (by rw [heq])

/-- **Bendsøe–Sigmund (1999) exact SIMP physical-realizability theorem** in dimension `d ≥ 2`:
**`(∀ ρ ∈ [0, 1], ρ ^ p ≤ hsUpperVoid d ρ) ↔ d / (d - 1) ≤ p`**!
(Gives `p ≥ 2` in 2D and `p ≥ 3 / 2` in 3D!) -/
@[main_result, folklore]
theorem simp_d_realizable_iff {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    (∀ ρ ∈ Icc (0 : ℝ) 1, ρ ^ p ≤ hsUpperVoid d ρ) ↔ (d : ℝ) / ((d : ℝ) - 1) ≤ p := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set p₀ : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  constructor
  · intro hall
    -- Evaluate derivative of `g(ρ) = ρ ^ p * (d - ρ) - (d - 1) * ρ` at `ρ = 1`.
    let g : ℝ → ℝ := fun ρ ↦ ρ ^ p * ((d : ℝ) - ρ) - ((d : ℝ) - 1) * ρ
    have hg1 : g 1 = 0 := by simp [g]
    have hgnp : ∀ ρ ∈ Icc (0 : ℝ) 1, g ρ ≤ 0 := fun ρ hρ ↦ by
      have h := hall ρ hρ
      unfold hsUpperVoid at h
      have hdp : 0 < (d : ℝ) - ρ := by linarith [hρ.2]
      have hmul := (le_div_iff₀ hdp).mp h
      dsimp [g]; linarith
    have hd_g : HasDerivAt g (p * ((d : ℝ) - 1) - (d : ℝ)) 1 := by
      have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
        Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      have h2 : HasDerivAt (fun ρ : ℝ ↦ (d : ℝ) - ρ) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_sub (d : ℝ)
      have h3 : HasDerivAt (fun ρ : ℝ ↦ ((d : ℝ) - 1) * ρ) ((d : ℝ) - 1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul ((d : ℝ) - 1)
      have hprod := (h1.mul h2).sub h3
      exact hprod.congr_deriv (by simp; ring)
    have hslope_nn : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 ≤ slope g 1 ρ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (by rw [hg1]; linarith [hgnp ρ ⟨hρ0.le, hρ1.le⟩]) (by linarith)
    have hlim : Tendsto (slope g 1) (𝓝[<] 1) (𝓝 (p * ((d : ℝ) - 1) - (d : ℝ))) :=
      hd_g.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)
    have hderiv_nn : 0 ≤ p * ((d : ℝ) - 1) - (d : ℝ) := ge_of_tendsto hlim hslope_nn
    rw [div_le_iff₀ hd1_pos]; linarith
  · intro hp ρ ⟨hρ0, hρ1⟩
    by_cases h0 : ρ = 0
    · subst h0
      have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
      simp [Real.zero_rpow hp_pos.ne', hsUpperVoid]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
      -- First show `ρ ^ p ≤ ρ ^ p₀` (since `ρ ∈ (0, 1]` and `p₀ ≤ p`).
      have hstep1 : ρ ^ p ≤ ρ ^ p₀ := rpow_le_rpow_of_exponent_ge hρ_pos hρ1 hp
      -- Next show `ρ ^ p₀ ≤ hsUpperVoid d ρ`, i.e., `f(ρ) = ρ^{1/(d-1)} (d - ρ) ≤ d - 1`!
      let h : ℝ → ℝ := fun t ↦ t ^ (1 / ((d : ℝ) - 1)) * ((d : ℝ) - t)
      have hh_mono : MonotoneOn h (Ioc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
        · exact (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne').mul
            (continuousOn_const.sub continuousOn_id)
        · intro t ht
          have ht_pos : 0 < t := (interior_subset ht).1
          exact ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).mul
            ((hasDerivAt_id t).const_sub (d : ℝ))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht1 : t ∈ Ioc (0 : ℝ) 1 := interior_subset ht
          have ht_pos : 0 < t := ht1.1
          have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (1 / ((d : ℝ) - 1)))
              ((1 / ((d : ℝ) - 1)) * t ^ (1 / ((d : ℝ) - 1) - 1)) t :=
            Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
          have h2 : HasDerivAt (fun s : ℝ ↦ (d : ℝ) - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (d : ℝ)
          have hd_h : HasDerivAt h
              ((1 / ((d : ℝ) - 1)) * t ^ (1 / ((d : ℝ) - 1) - 1) * ((d : ℝ) - t) +
                t ^ (1 / ((d : ℝ) - 1)) * (-1)) t := h1.mul h2
          rw [hd_h.deriv]
          have hrew : t ^ (1 / ((d : ℝ) - 1)) = t ^ (1 / ((d : ℝ) - 1) - 1) * t := by
            conv_lhs => rw [show 1 / ((d : ℝ) - 1) = (1 / ((d : ℝ) - 1) - 1) + 1 by ring]
            rw [rpow_add ht_pos, rpow_one]
          have heq : (1 / ((d : ℝ) - 1)) * t ^ (1 / ((d : ℝ) - 1) - 1) * ((d : ℝ) - t) +
              t ^ (1 / ((d : ℝ) - 1)) * (-1) =
              ((d : ℝ) / ((d : ℝ) - 1)) * t ^ (1 / ((d : ℝ) - 1) - 1) * (1 - t) := by
            rw [hrew]; field_simp [hd1_pos.ne']; ring
          rw [heq]
          exact mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg ht_pos.le _))
            (by linarith [ht1.2])
      have hh_le : h ρ ≤ h 1 := hh_mono ⟨hρ_pos, hρ1⟩ ⟨zero_lt_one, le_rfl⟩ hρ1
      have hh1 : h 1 = (d : ℝ) - 1 := by simp [h]
      rw [hh1] at hh_le
      have hp0_eq : ρ ^ p₀ = ρ ^ (1 / ((d : ℝ) - 1)) * ρ := by
        rw [show p₀ = 1 / ((d : ℝ) - 1) + 1 by dsimp [p₀]; field_simp [hd1_pos.ne']; ring,
          rpow_add hρ_pos, rpow_one]
      have hstep2 : ρ ^ p₀ ≤ hsUpperVoid d ρ := by
        unfold hsUpperVoid
        rw [le_div_iff₀ (by linarith : 0 < (d : ℝ) - ρ), hp0_eq]
        dsimp [h] at hh_le
        calc ρ ^ (1 / ((d : ℝ) - 1)) * ρ * ((d : ℝ) - ρ)
            = (ρ ^ (1 / ((d : ℝ) - 1)) * ((d : ℝ) - ρ)) * ρ := by ring
          _ ≤ ((d : ℝ) - 1) * ρ := mul_le_mul_of_nonneg_right hh_le hρ_pos.le
      exact hstep1.trans hstep2

/-- **Classic 2D Bendsøe–Sigmund SIMP condition**: `ρ^p ≤ ρ / (2 - ρ)` on `[0, 1]` iff `p ≥ 2`! -/
theorem simp_2d_realizable_iff (p : ℝ) :
    (∀ ρ ∈ Icc (0 : ℝ) 1, ρ ^ p ≤ ρ / (2 - ρ)) ↔ 2 ≤ p := by
  have h := simp_d_realizable_iff (d := 2) (by norm_num) p
  have heq : ∀ ρ : ℝ, hsUpperVoid 2 ρ = ρ / (2 - ρ) := fun ρ ↦ by
    unfold hsUpperVoid; norm_num
  have hp2 : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
  simpa [heq, hp2] using h

/-- **Sharp counterexamples — `p = 1` violates Hashin–Shtrikman in 2D and 3D**:
- In 2D at `ρ = 1 / 2`: `ρ^1 = 1 / 2 > 1 / 3 = hsUpperVoid 2 (1 / 2)`.
- In 3D at `ρ = 1 / 2`: `ρ^1 = 1 / 2 > 2 / 5 = hsUpperVoid 3 (1 / 2)`. -/
@[main_result, folklore]
theorem simp_nonphysical_counterexamples :
    hsUpperVoid 2 (1 / 2) < (1 / 2 : ℝ) ∧ hsUpperVoid 3 (1 / 2) < (1 / 2 : ℝ) := by
  unfold hsUpperVoid; norm_num

end SIMPRealizability

end OptimizationDynamics.OptimalControl.LaminateHomogenization
