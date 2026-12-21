/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Oracle.LinearSpan
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OptimizationDynamics.Meta.Provenance

/-!
# Smooth Nonconvex First-Order Oracle Lower Bounds (`6.21`)

This module formalizes the Carmon–Duchi–Hinder–Sidford deterministic zero-chain lower bound
for finding `ε`-first-order stationary points of `L`-smooth nonconvex functions with bounded
initial optimality gap `f 0 - inf f ≤ Δ`.

* `zeroChainPsi`, `zeroChainPhi`: smooth one-dimensional activation and coupling functions.
* `nonconvexZeroChain`, `nonconvexZeroChainGrad`: dimension-independent `58`-smooth zero-chain
  objective on `EuclideanSpace ℝ (Fin d)`.
* `nonconvexZeroChain_first_order_lower_bound`: rescaled `Ω(Δ L ε⁻²)` query lower bound against
  every linear-span first-order trajectory `IsLinearSpanTrajectory g x`.
-/

@[expose] public section

open Finset Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section ScalarBlocks

/-- Smooth non-decreasing activation function vanishing identically on `(-∞, 1 / 2]` and
strictly positive on `(1 / 2, ∞)` with `zeroChainPsi 1 = 1 / 5`. -/
noncomputable def zeroChainPsi (t : ℝ) : ℝ :=
  let u := max 0 (t - 1 / 2)
  u ^ 2 / (1 + u ^ 2)

/-- Exact derivative of `zeroChainPsi`. -/
noncomputable def zeroChainPsiDeriv (t : ℝ) : ℝ :=
  let u := max 0 (t - 1 / 2)
  (2 * u) / (1 + u ^ 2) ^ 2

private theorem hasDerivAt_posPartSq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (s - 1 / 2)) ^ 2) (2 * max 0 (t - 1 / 2)) t := by
  by_cases hgt : 1 / 2 < t
  · have hev : (fun s : ℝ ↦ (max 0 (s - 1 / 2)) ^ 2) =ᶠ[𝓝 t] fun s ↦ (s - 1 / 2) ^ 2 := by
      filter_upwards [eventually_gt_nhds hgt] with s hs
      rw [max_eq_right (sub_nonneg.mpr hs.le)]
    have hderiv : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
      have h1 := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 2
      convert h1 using 1
      ring
    rw [max_eq_right (sub_nonneg.mpr hgt.le)]
    exact hderiv.congr_of_eventuallyEq hev
  · by_cases hlt : t < 1 / 2
    · have hev : (fun s : ℝ ↦ (max 0 (s - 1 / 2)) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        rw [max_eq_left (sub_nonpos.mpr hs.le)]
        norm_num
      rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : t = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto]
      have hle : ∀ s : ℝ,
          ‖s - 1 / 2‖⁻¹ * ‖(max 0 (s - 1 / 2)) ^ 2 - (max 0 (1 / 2 - 1 / 2)) ^ 2 -
            (s - 1 / 2) • (0 : ℝ)‖ ≤ ‖s - 1 / 2‖ := by
        intro s
        simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, smul_zero, Real.norm_eq_abs]
        have hsq : |(max 0 (s - 1 / 2)) ^ 2| ≤ |s - 1 / 2| ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hm : |max 0 (s - 1 / 2)| ≤ |s - 1 / 2| := by
            rw [abs_of_nonneg (le_max_left _ _)]
            exact max_le (abs_nonneg _) (le_abs_self _)
          calc (max 0 (s - 1 / 2)) ^ 2 = |max 0 (s - 1 / 2)| ^ 2 := by
                rw [abs_of_nonneg (le_max_left _ _)]
            _ ≤ |s - 1 / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
        by_cases hs0 : |s - 1 / 2| = 0
        · rw [hs0, inv_zero, zero_mul]
        · calc |s - 1 / 2|⁻¹ * |(max 0 (s - 1 / 2)) ^ 2|
              ≤ |s - 1 / 2|⁻¹ * |s - 1 / 2| ^ 2 := by gcongr
            _ = |s - 1 / 2| := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      have hzero : Tendsto (fun s : ℝ ↦ ‖s - 1 / 2‖) (𝓝 (1 / 2)) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ ‖s - 1 / 2‖) :=
          (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ))).norm
        simpa using hc.tendsto (1 / 2 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun s ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hle

private theorem hasDerivAt_zeroChainPsi (t : ℝ) :
    HasDerivAt zeroChainPsi (zeroChainPsiDeriv t) t := by
  have hnum := hasDerivAt_posPartSq t
  have hden := hnum.const_add (1 : ℝ)
  have hnz : 1 + (max 0 (t - 1 / 2)) ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.div hden hnz
  exact hdiv.congr_deriv (by
    dsimp only [zeroChainPsiDeriv]
    ring)

private theorem zeroChainPsi_nonneg (t : ℝ) : 0 ≤ zeroChainPsi t := by
  dsimp [zeroChainPsi]
  positivity

private theorem zeroChainPsi_lt_one (t : ℝ) : zeroChainPsi t < 1 := by
  dsimp [zeroChainPsi]
  rw [div_lt_one (by positivity)]
  linarith

private theorem zeroChainPsi_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) : zeroChainPsi t = 0 := by
  dsimp [zeroChainPsi]
  rw [max_eq_left (sub_nonpos.mpr ht)]
  norm_num

private theorem zeroChainPsi_one : zeroChainPsi 1 = 1 / 5 := by
  dsimp [zeroChainPsi]
  norm_num

private theorem monotone_zeroChainPsi : Monotone zeroChainPsi := by
  apply monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_zeroChainPsi t).differentiableAt)
  intro t
  rw [(hasDerivAt_zeroChainPsi t).deriv]
  dsimp [zeroChainPsiDeriv]
  positivity

private theorem zeroChainPsiDeriv_nonneg (t : ℝ) : 0 ≤ zeroChainPsiDeriv t := by
  dsimp [zeroChainPsiDeriv]
  positivity

private theorem zeroChainPsiDeriv_le_two (t : ℝ) : zeroChainPsiDeriv t ≤ 2 := by
  dsimp [zeroChainPsiDeriv]
  let u := max 0 (t - 1 / 2)
  have hu : 0 ≤ u := le_max_left _ _
  have hnum : 2 * u ≤ 2 * (1 + u ^ 2) ^ 2 := by
    have h1 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have h2 : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 2 := by nlinarith
    linarith
  exact (div_le_iff₀ (by positivity)).mpr hnum

private theorem lipschitzWith_zeroChainPsiDeriv : LipschitzWith 6 zeroChainPsiDeriv := by
  let g : ℝ → ℝ := fun u ↦ (2 * u) / (1 + u ^ 2) ^ 2
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((2 * (1 - 3 * u ^ 2)) / (1 + u ^ 2) ^ 3) u := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + u ^ 2) * (2 * u)) u := by
      have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * u) u := by
        have hp := (hasDerivAt_pow 2 u).const_add (1 : ℝ)
        convert hp using 1
        ring
      convert hsq.pow 2 using 1
      ring
    have hnz : (1 + u ^ 2) ^ 2 ≠ 0 := by positivity
    convert h1.div h2 hnz using 1
    field_simp
    ring
  have hg_lip : LipschitzWith 6 g := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun u ↦ (hg_deriv u).differentiableAt)
    intro u
    rw [(hg_deriv u).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    have hden_ge : (1 : ℝ) ≤ 1 + u ^ 2 := by
      linarith [sq_nonneg u]
    have hden3 : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 3 := by
      simpa using pow_le_pow_right₀ hden_ge (by norm_num : 1 ≤ 3)
    have hnum_abs : |2 * (1 - 3 * u ^ 2)| ≤ 6 * (1 + u ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |1 - 3 * u ^ 2| ≤ 3 * (1 + u ^ 2) := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg u]
      linarith
    have hden3_pos : 0 < (1 + u ^ 2) ^ 3 := by linarith
    rw [abs_div, abs_of_pos hden3_pos, div_le_iff₀ hden3_pos]
    calc |2 * (1 - 3 * u ^ 2)| ≤ 6 * (1 + u ^ 2) := hnum_abs
      _ ≤ 6 * (1 + u ^ 2) ^ 3 := by linarith
  have hu_lip : LipschitzWith 1 (fun t : ℝ ↦ max 0 (t - 1 / 2)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [abs_le]
    constructor <;> cases max_cases (0 : ℝ) (x - 1 / 2) <;> cases max_cases (0 : ℝ) (y - 1 / 2) <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hcomp := hg_lip.comp hu_lip
  have hzero_eq : zeroChainPsiDeriv = g ∘ (fun t : ℝ ↦ max 0 (t - 1 / 2)) := rfl
  rw [hzero_eq]
  simpa only [mul_one] using hcomp

private theorem lipschitzWith_zeroChainPsi : LipschitzWith 2 zeroChainPsi := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_zeroChainPsi t).differentiableAt)
  intro t
  rw [(hasDerivAt_zeroChainPsi t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (zeroChainPsiDeriv_nonneg t)]
  exact zeroChainPsiDeriv_le_two t

/-- Smooth bounded coupling function `Φ(t) = 1 + t / √(1 + t²)`. -/
noncomputable def zeroChainPhi (t : ℝ) : ℝ :=
  1 + t / Real.sqrt (1 + t ^ 2)

/-- Exact derivative of `zeroChainPhi`: `((1 + t²) * √(1 + t²))⁻¹`. -/
noncomputable def zeroChainPhiDeriv (t : ℝ) : ℝ :=
  ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹

private theorem hasDerivAt_zeroChainPhi (t : ℝ) :
    HasDerivAt zeroChainPhi (zeroChainPhiDeriv t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    have hp := (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    convert hp using 1
    ring
  have hpos_gt : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have hpos : 1 + t ^ 2 ≠ 0 := hpos_gt.ne'
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t := hinner.sqrt hpos
  have hsqrt_pos : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_gt).ne'
  have hdiv := (hasDerivAt_id' t).div hsqrt hsqrt_pos
  have hadd := hdiv.const_add (1 : ℝ)
  exact hadd.congr_deriv (by
    dsimp only [zeroChainPhiDeriv]
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt hpos_gt.le
    field_simp [hsqrt_pos, hpos]
    nlinarith [hsq])

private theorem zeroChainPhi_pos (t : ℝ) : 0 < zeroChainPhi t := by
  dsimp [zeroChainPhi]
  have hpos_gt : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos_gt
  have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hdiv : -1 < t / Real.sqrt (1 + t ^ 2) := by
    rw [lt_div_iff₀ hsqrt_pos]
    linarith [neg_abs_le t]
  linarith

private theorem zeroChainPhi_lt_two (t : ℝ) : zeroChainPhi t < 2 := by
  dsimp [zeroChainPhi]
  have hpos_gt : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos_gt
  have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have ht_lt : t < Real.sqrt (1 + t ^ 2) := (le_abs_self t).trans_lt hlt
  have hdiv : t / Real.sqrt (1 + t ^ 2) < 1 := (div_lt_one hsqrt_pos).mpr ht_lt
  linarith

private theorem zeroChainPhiDeriv_pos (t : ℝ) : 0 < zeroChainPhiDeriv t := by
  dsimp [zeroChainPhiDeriv]
  have h1 : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have h2 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1
  positivity

private theorem zeroChainPhiDeriv_le_one (t : ℝ) : zeroChainPhiDeriv t ≤ 1 := by
  dsimp [zeroChainPhiDeriv]
  have h1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  have h2 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt h1
  have hprod : 1 ≤ (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by nlinarith
  exact inv_le_one_of_one_le₀ hprod

private theorem zeroChainPhiDeriv_ge_quarter_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (1 / 4 : ℝ) ≤ zeroChainPhiDeriv t := by
  dsimp [zeroChainPhiDeriv]
  have ht2 : t ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    simpa [sq_abs] using this
  have h1 : 1 + t ^ 2 ≤ 2 := by linarith
  have h2 : Real.sqrt (1 + t ^ 2) ≤ 2 := by
    calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq zero_le_two
  have hprod : (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) ≤ 4 := by
    have hnn : 0 ≤ 1 + t ^ 2 := by positivity
    have hsn : 0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have hpos : 0 < (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  calc (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
    _ ≤ ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹ :=
        inv_anti₀ hpos hprod

private theorem lipschitzWith_zeroChainPhi : LipschitzWith 1 zeroChainPhi := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hasDerivAt_zeroChainPhi t).differentiableAt)
  intro t
  rw [(hasDerivAt_zeroChainPhi t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    abs_of_pos (zeroChainPhiDeriv_pos t)]
  exact zeroChainPhiDeriv_le_one t

private theorem lipschitzWith_zeroChainPhiDeriv : LipschitzWith 3 zeroChainPhiDeriv := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt zeroChainPhiDeriv (-3 * t / ((1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2))) t := by
    intro t
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      convert hp using 1
      ring
    have hpos_gt : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
    have hpos : 1 + t ^ 2 ≠ 0 := hpos_gt.ne'
    have hsqrt_pos : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_gt).ne'
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
        ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t := hinner.sqrt hpos
    have hmul := hinner.mul hsqrt
    have hprod_nz : (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) ≠ 0 := mul_ne_zero hpos hsqrt_pos
    have hinv := hmul.inv hprod_nz
    exact hinv.congr_deriv (by
      have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
        Real.mul_self_sqrt hpos_gt.le
      dsimp
      field_simp [hpos, hsqrt_pos]
      rw [Real.sq_sqrt hpos_gt.le]
      ring)
  apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hderiv t).differentiableAt)
  intro t
  rw [(hderiv t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  have hpos_gt : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos_gt
  have hden_pos : 0 < (1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2) := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hlt_sqrt : |t| ≤ Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (1 : ℝ) ≤ (1 + t ^ 2) ^ 2 := by
    have : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    nlinarith
  have habs : |-3 * t| = 3 * |t| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [habs]
  have h1_mul : |t| ≤ (1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2) := by nlinarith
  linarith

end ScalarBlocks

section ZeroChainModel

/-- Carmon–Duchi–Hinder–Sidford nonconvex zero-chain objective on `EuclideanSpace ℝ (Fin d)`
for `1 ≤ d`. -/
noncomputable def nonconvexZeroChain (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -zeroChainPsi 1 * zeroChainPhi (x ⟨0, hd⟩) +
    ∑ i : Fin (d - 1),
      (zeroChainPsi (-x ⟨i.1, by omega⟩) * zeroChainPhi (-x ⟨i.1 + 1, by omega⟩) -
       zeroChainPsi (x ⟨i.1, by omega⟩) * zeroChainPhi (x ⟨i.1 + 1, by omega⟩))

/-- Coordinate-wise exact gradient of `nonconvexZeroChain d hd`. -/
noncomputable def nonconvexZeroChainGrad (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j : Fin d ↦
    (if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) +
    (if hjin : 1 ≤ j.1 then
      -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
       zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j)
     else 0) +
    (if hjout : j.1 + 1 < d then
      -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
       zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩)
     else 0)

private theorem hasFDerivAt_nonconvexZeroChain {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (nonconvexZeroChain d hd) (innerSL ℝ (nonconvexZeroChainGrad d hd x)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let coord : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord (j : Fin (m + 1)) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z j) (coord j) x :=
    (coord j).hasFDerivAt
  have hhead : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ -zeroChainPsi 1 * zeroChainPhi (z ⟨0, hd⟩))
      ((-zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩)) • coord ⟨0, hd⟩) x := by
    have hphi := (hasDerivAt_zeroChainPhi (x ⟨0, hd⟩)).comp_hasFDerivAt x (hcoord ⟨0, hd⟩)
    exact (hphi.const_mul (-zeroChainPsi 1)).congr_fderiv (by
      ext v
      simp only [smul_apply, smul_eq_mul, mul_assoc])
  have hterm (i : Fin m) : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        zeroChainPsi (-z i.castSucc) * zeroChainPhi (-z i.succ) -
        zeroChainPsi (z i.castSucc) * zeroChainPhi (z i.succ))
      ((-zeroChainPsiDeriv (-x i.castSucc) * zeroChainPhi (-x i.succ)) • coord i.castSucc +
       (-zeroChainPsi (-x i.castSucc) * zeroChainPhiDeriv (-x i.succ)) • coord i.succ +
       ((-zeroChainPsiDeriv (x i.castSucc) * zeroChainPhi (x i.succ)) • coord i.castSucc +
       (-zeroChainPsi (x i.castSucc) * zeroChainPhiDeriv (x i.succ)) • coord i.succ)) x := by
    have hA1 := (hasDerivAt_zeroChainPsi (-x i.castSucc)).comp_hasFDerivAt x (hcoord i.castSucc).neg
    have hB1 := (hasDerivAt_zeroChainPhi (-x i.succ)).comp_hasFDerivAt x (hcoord i.succ).neg
    have hA2 := (hasDerivAt_zeroChainPsi (x i.castSucc)).comp_hasFDerivAt x (hcoord i.castSucc)
    have hB2 := (hasDerivAt_zeroChainPhi (x i.succ)).comp_hasFDerivAt x (hcoord i.succ)
    exact ((hA1.mul hB1).sub (hA2.mul hB2)).congr_fderiv (by
      ext v
      simp only [Function.comp_apply, Pi.neg_apply, add_apply, sub_apply, smul_apply, neg_apply,
        smul_eq_mul]
      ring)
  have hsum := HasFDerivAt.fun_sum (u := (univ : Finset (Fin m))) fun i _ ↦ hterm i
  have hfun_eq : nonconvexZeroChain (m + 1) hd =
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ -zeroChainPsi 1 * zeroChainPhi (z ⟨0, hd⟩) +
        ∑ i : Fin m, (zeroChainPsi (-z i.castSucc) * zeroChainPhi (-z i.succ) -
          zeroChainPsi (z i.castSucc) * zeroChainPhi (z i.succ))) := by
    funext z
    dsimp [nonconvexZeroChain]
    congr 1
  rw [hfun_eq]
  refine (hhead.add hsum).congr_fderiv ?_
  ext v
  simp only [add_apply, _root_.sum_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    mul_comm (v _)]
  have hcoord_v (k : Fin (m + 1)) : coord k v = v k := rfl
  simp_rw [hcoord_v]
  have h0_split :
      (∑ j : Fin (m + 1),
        (if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) * v j) =
      (-zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩)) * v ⟨0, hd⟩ := by
    rw [Fin.sum_univ_succ]
    simp
  have hin_split :
      (∑ j : Fin (m + 1),
        (if hjin : 1 ≤ j.1 then
          -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
           zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) else 0) * v j) =
      ∑ i : Fin m,
        (-zeroChainPsi (-x i.castSucc) * zeroChainPhiDeriv (-x i.succ) -
         zeroChainPsi (x i.castSucc) * zeroChainPhiDeriv (x i.succ)) * v i.succ := by
    rw [Fin.sum_univ_succ]
    have h0_zero : (if hjin : 1 ≤ (0 : Fin (m + 1)).1 then
          -zeroChainPsi (-x ⟨(0 : Fin (m + 1)).1 - 1, by omega⟩) * zeroChainPhiDeriv (-x 0) -
           zeroChainPsi (x ⟨(0 : Fin (m + 1)).1 - 1, by omega⟩) * zeroChainPhiDeriv (x 0) else 0) *
        v 0 = 0 := by simp
    rw [h0_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : 1 ≤ i.succ.1 := by simp
    split_ifs
    have hsub : (⟨i.succ.1 - 1, by omega⟩ : Fin (m + 1)) = i.castSucc := by
      ext; simp
    rw [hsub]
  have hout_split :
      (∑ j : Fin (m + 1),
        (if hjout : j.1 + 1 < m + 1 then
          -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
           zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) else 0) * v j) =
      ∑ i : Fin m,
        (-zeroChainPsiDeriv (-x i.castSucc) * zeroChainPhi (-x i.succ) -
         zeroChainPsiDeriv (x i.castSucc) * zeroChainPhi (x i.succ)) * v i.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt, Fin.castSucc, Fin.succ]
  have hrhs_expand :
      ∑ j : Fin (m + 1), nonconvexZeroChainGrad (m + 1) hd x j * v j =
        (∑ j : Fin (m + 1),
          (if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) * v j) +
        (∑ j : Fin (m + 1),
          (if hjin : 1 ≤ j.1 then
            -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
             zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) else 0) * v j) +
        (∑ j : Fin (m + 1),
          (if hjout : j.1 + 1 < m + 1 then
            -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
             zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) else 0) * v j) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (_ + _ + _) * v j = _
    ring
  symm
  change ∑ j : Fin (m + 1), (nonconvexZeroChainGrad (m + 1) hd x j) * v j = _
  rw [hrhs_expand, h0_split, hin_split, hout_split, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem lipschitzWith_nonconvexZeroChainGrad {d : ℕ} (hd : 1 ≤ d) :
    LipschitzWith 58 (nonconvexZeroChainGrad d hd) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hprod_psi_phi (a₁ a₂ b₁ b₂ : ℝ) :
      |zeroChainPsiDeriv a₁ * zeroChainPhi b₁ - zeroChainPsiDeriv a₂ * zeroChainPhi b₂| ≤
        12 * |a₁ - a₂| + 2 * |b₁ - b₂| := by
    have hsplit : zeroChainPsiDeriv a₁ * zeroChainPhi b₁ - zeroChainPsiDeriv a₂ * zeroChainPhi b₂ =
        (zeroChainPsiDeriv a₁ - zeroChainPsiDeriv a₂) * zeroChainPhi b₁ +
          zeroChainPsiDeriv a₂ * (zeroChainPhi b₁ - zeroChainPhi b₂) := by ring
    have hphi_b : |zeroChainPhi b₁| ≤ 2 := by
      rw [abs_of_pos (zeroChainPhi_pos b₁)]
      exact (zeroChainPhi_lt_two b₁).le
    have hpsi_d : |zeroChainPsiDeriv a₂| ≤ 2 := by
      rw [abs_of_nonneg (zeroChainPsiDeriv_nonneg a₂)]
      exact zeroChainPsiDeriv_le_two a₂
    have hlip1 : |zeroChainPsiDeriv a₁ - zeroChainPsiDeriv a₂| ≤ 6 * |a₁ - a₂| := by
      simpa [Real.dist_eq] using lipschitzWith_zeroChainPsiDeriv.dist_le_mul a₁ a₂
    have hlip2 : |zeroChainPhi b₁ - zeroChainPhi b₂| ≤ 1 * |b₁ - b₂| := by
      simpa [Real.dist_eq] using lipschitzWith_zeroChainPhi.dist_le_mul b₁ b₂
    calc |zeroChainPsiDeriv a₁ * zeroChainPhi b₁ - zeroChainPsiDeriv a₂ * zeroChainPhi b₂|
        ≤ |(zeroChainPsiDeriv a₁ - zeroChainPsiDeriv a₂) * zeroChainPhi b₁| +
            |zeroChainPsiDeriv a₂ * (zeroChainPhi b₁ - zeroChainPhi b₂)| := by
            rw [hsplit]; exact abs_add_le _ _
      _ = |zeroChainPsiDeriv a₁ - zeroChainPsiDeriv a₂| * |zeroChainPhi b₁| +
            |zeroChainPsiDeriv a₂| * |zeroChainPhi b₁ - zeroChainPhi b₂| := by
            rw [abs_mul, abs_mul]
      _ ≤ (6 * |a₁ - a₂|) * 2 + 2 * (1 * |b₁ - b₂|) := by gcongr
      _ = 12 * |a₁ - a₂| + 2 * |b₁ - b₂| := by ring
  have hprod_psi_phiDeriv (a₁ a₂ b₁ b₂ : ℝ) :
      |zeroChainPsi a₁ * zeroChainPhiDeriv b₁ - zeroChainPsi a₂ * zeroChainPhiDeriv b₂| ≤
        2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by
    have hsplit : zeroChainPsi a₁ * zeroChainPhiDeriv b₁ - zeroChainPsi a₂ * zeroChainPhiDeriv b₂ =
        (zeroChainPsi a₁ - zeroChainPsi a₂) * zeroChainPhiDeriv b₁ +
          zeroChainPsi a₂ * (zeroChainPhiDeriv b₁ - zeroChainPhiDeriv b₂) := by ring
    have hphi_d : |zeroChainPhiDeriv b₁| ≤ 1 := by
      rw [abs_of_pos (zeroChainPhiDeriv_pos b₁)]
      exact zeroChainPhiDeriv_le_one b₁
    have hpsi_b : |zeroChainPsi a₂| ≤ 1 := by
      rw [abs_of_nonneg (zeroChainPsi_nonneg a₂)]
      exact (zeroChainPsi_lt_one a₂).le
    have hlip1 : |zeroChainPsi a₁ - zeroChainPsi a₂| ≤ 2 * |a₁ - a₂| := by
      simpa [Real.dist_eq] using lipschitzWith_zeroChainPsi.dist_le_mul a₁ a₂
    have hlip2 : |zeroChainPhiDeriv b₁ - zeroChainPhiDeriv b₂| ≤ 3 * |b₁ - b₂| := by
      simpa [Real.dist_eq] using lipschitzWith_zeroChainPhiDeriv.dist_le_mul b₁ b₂
    calc |zeroChainPsi a₁ * zeroChainPhiDeriv b₁ - zeroChainPsi a₂ * zeroChainPhiDeriv b₂|
        ≤ |(zeroChainPsi a₁ - zeroChainPsi a₂) * zeroChainPhiDeriv b₁| +
            |zeroChainPsi a₂ * (zeroChainPhiDeriv b₁ - zeroChainPhiDeriv b₂)| := by
            rw [hsplit]; exact abs_add_le _ _
      _ = |zeroChainPsi a₁ - zeroChainPsi a₂| * |zeroChainPhiDeriv b₁| +
            |zeroChainPsi a₂| * |zeroChainPhiDeriv b₁ - zeroChainPhiDeriv b₂| := by
            rw [abs_mul, abs_mul]
      _ ≤ (2 * |a₁ - a₂|) * 1 + 1 * (3 * |b₁ - b₂|) := by gcongr
      _ = 2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by ring
  have hcoord_sq (j : Fin d) :
      ‖nonconvexZeroChainGrad d hd x j - nonconvexZeroChainGrad d hd y j‖ ^ 2 ≤
        3 * ((if h : 1 ≤ j.1 then 16 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| ^ 2 else 0) +
          1089 * |x j - y j| ^ 2 +
          (if h : j.1 + 1 < d then 16 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| ^ 2 else 0)) := by
    let p0 :=
      |(if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) -
       (if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (y ⟨0, hd⟩) else 0)|
    let p1 :=
      |(if hjin : 1 ≤ j.1 then
          -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
           zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) else 0) -
       (if hjin : 1 ≤ j.1 then
          -zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
           zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j) else 0)|
    let p2 :=
      |(if hjout : j.1 + 1 < d then
          -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
           zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) else 0) -
       (if hjout : j.1 + 1 < d then
          -zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
           zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩) else 0)|
    have hp0 : p0 ≤ 3 * |x j - y j| := by
      dsimp only [p0]
      split_ifs with hj0
      · have hjeq : (⟨0, hd⟩ : Fin d) = j := Fin.ext hj0.symm
        rw [hjeq]
        have hsplit : -zeroChainPsi 1 * zeroChainPhiDeriv (x j) -
            (-zeroChainPsi 1 * zeroChainPhiDeriv (y j)) =
            -zeroChainPsi 1 * (zeroChainPhiDeriv (x j) - zeroChainPhiDeriv (y j)) := by ring
        rw [hsplit, abs_mul, abs_neg, abs_of_nonneg (zeroChainPsi_nonneg 1)]
        have hpsi1 : zeroChainPsi 1 ≤ 1 := (zeroChainPsi_lt_one 1).le
        have hlip : |zeroChainPhiDeriv (x j) - zeroChainPhiDeriv (y j)| ≤ 3 * |x j - y j| := by
          simpa [Real.dist_eq] using lipschitzWith_zeroChainPhiDeriv.dist_le_mul (x j) (y j)
        calc zeroChainPsi 1 * |zeroChainPhiDeriv (x j) - zeroChainPhiDeriv (y j)|
            ≤ 1 * (3 * |x j - y j|) := by gcongr
          _ = 3 * |x j - y j| := one_mul _
      · simp
    have hp1 : p1 ≤ (if h : 1 ≤ j.1 then
        4 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| else 0) + 6 * |x j - y j| := by
      dsimp only [p1]
      by_cases hjin : 1 ≤ j.1
      · simp only [hjin, ↓reduceDIte]
        have ha :=
          hprod_psi_phiDeriv (-x ⟨j.1 - 1, by omega⟩) (-y ⟨j.1 - 1, by omega⟩) (-x j) (-y j)
        have hb :=
          hprod_psi_phiDeriv (x ⟨j.1 - 1, by omega⟩) (y ⟨j.1 - 1, by omega⟩) (x j) (y j)
        have hneg1 : |-x ⟨j.1 - 1, by omega⟩ - -y ⟨j.1 - 1, by omega⟩| =
            |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| := by rw [neg_sub_neg, abs_sub_comm]
        have hneg2 : |-x j - -y j| = |x j - y j| := by rw [neg_sub_neg, abs_sub_comm]
        rw [hneg1, hneg2] at ha
        have htri :
            |-zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
                zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
              (-zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
                zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j))| ≤
            |zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
              zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j)| +
            |zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
              zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j)| := by
          have heq :
              -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
                zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
              (-zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
                zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j)) =
              -(zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
                  zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j)) -
               (zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
                  zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j)) := by ring
          rw [heq]
          calc |-(zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
                    zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j)) -
                 (zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
                    zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j))|
              ≤ |-(zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
                    zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j))| +
                |zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) -
                    zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j)| :=
                  abs_sub _ _
            _ = _ := by rw [abs_neg]
        linarith
      · simp only [hjin, ↓reduceDIte, sub_self, abs_zero, zero_add]
        positivity
    have hp2 : p2 ≤ 24 * |x j - y j| +
        (if h : j.1 + 1 < d then 4 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| else 0) := by
      dsimp only [p2]
      by_cases hjout : j.1 + 1 < d
      · simp only [hjout, ↓reduceDIte]
        have ha := hprod_psi_phi (-x j) (-y j) (-x ⟨j.1 + 1, hjout⟩) (-y ⟨j.1 + 1, hjout⟩)
        have hb := hprod_psi_phi (x j) (y j) (x ⟨j.1 + 1, hjout⟩) (y ⟨j.1 + 1, hjout⟩)
        have hneg1 : |-x j - -y j| = |x j - y j| := by rw [neg_sub_neg, abs_sub_comm]
        have hneg2 : |-x ⟨j.1 + 1, hjout⟩ - -y ⟨j.1 + 1, hjout⟩| =
            |x ⟨j.1 + 1, hjout⟩ - y ⟨j.1 + 1, hjout⟩| := by rw [neg_sub_neg, abs_sub_comm]
        rw [hneg1, hneg2] at ha
        have htri :
            |-zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
                zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
              (-zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
                zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩))| ≤
            |zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩)| +
            |zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩)| := by
          have heq :
              -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
                zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
              (-zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
                zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩)) =
              -(zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
                  zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩)) -
               (zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
                  zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩)) := by ring
          rw [heq]
          calc |-(zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
                    zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩)) -
                 (zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
                    zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩))|
              ≤ |-(zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
                    zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩))| +
                |zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) -
                    zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩)| :=
                  abs_sub _ _
            _ = _ := by rw [abs_neg]
        linarith
      · simp only [hjout, ↓reduceDIte, sub_self, abs_zero, add_zero]
        positivity
    have hnorm_sum : ‖nonconvexZeroChainGrad d hd x j - nonconvexZeroChainGrad d hd y j‖ ≤
        p0 + p1 + p2 := by
      rw [Real.norm_eq_abs]
      dsimp only [nonconvexZeroChainGrad, WithLp.equiv_symm_apply]
      have heq :
          ((if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) +
           (if hjin : 1 ≤ j.1 then
             -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
              zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) else 0) +
           (if hjout : j.1 + 1 < d then
             -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) else 0)) -
          ((if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (y ⟨0, hd⟩) else 0) +
           (if hjin : 1 ≤ j.1 then
             -zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
              zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j) else 0) +
           (if hjout : j.1 + 1 < d then
             -zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩) else 0)) =
          ((if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) -
           (if hj0 : j.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (y ⟨0, hd⟩) else 0)) +
          ((if hjin : 1 ≤ j.1 then
             -zeroChainPsi (-x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j) -
              zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j) else 0) -
           (if hjin : 1 ≤ j.1 then
             -zeroChainPsi (-y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (-y j) -
              zeroChainPsi (y ⟨j.1 - 1, by omega⟩) * zeroChainPhiDeriv (y j) else 0)) +
          ((if hjout : j.1 + 1 < d then
             -zeroChainPsiDeriv (-x j) * zeroChainPhi (-x ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (x j) * zeroChainPhi (x ⟨j.1 + 1, hjout⟩) else 0) -
           (if hjout : j.1 + 1 < d then
             -zeroChainPsiDeriv (-y j) * zeroChainPhi (-y ⟨j.1 + 1, hjout⟩) -
              zeroChainPsiDeriv (y j) * zeroChainPhi (y ⟨j.1 + 1, hjout⟩) else 0)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    let A := if h : 1 ≤ j.1 then 4 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| else 0
    let B := 33 * |x j - y j|
    let C := if h : j.1 + 1 < d then 4 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| else 0
    have htotal :
        ‖nonconvexZeroChainGrad d hd x j - nonconvexZeroChainGrad d hd y j‖ ≤ A + B + C := by
      dsimp only [A, B, C]
      linarith
    have hsq1 : ‖nonconvexZeroChainGrad d hd x j - nonconvexZeroChainGrad d hd y j‖ ^ 2 ≤
        (A + B + C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htotal 2
    have hsq3 : (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
      nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
    have hA_sq : A ^ 2 =
        if h : 1 ≤ j.1 then 16 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| ^ 2 else 0 := by
      dsimp only [A]
      split_ifs <;> ring
    have hB_sq : B ^ 2 = 1089 * |x j - y j| ^ 2 := by dsimp only [B]; ring
    have hC_sq : C ^ 2 =
        if h : j.1 + 1 < d then 16 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| ^ 2 else 0 := by
      dsimp only [C]
      split_ifs <;> ring
    rw [← hA_sq, ← hB_sq, ← hC_sq]
    exact hsq1.trans hsq3
  have hsum_le :
      (∑ j : Fin d, ‖nonconvexZeroChainGrad d hd x j - nonconvexZeroChainGrad d hd y j‖ ^ 2) ≤
        ∑ j : Fin d,
          3 *
            ((if h : 1 ≤ j.1 then
                16 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| ^ 2
              else 0) +
              1089 * |x j - y j| ^ 2 +
              (if h : j.1 + 1 < d then 16 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| ^ 2 else 0)) :=
    Finset.sum_le_sum fun j _ ↦ hcoord_sq j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hleft_sum :
      (∑ j : Fin m.succ,
        if h : 1 ≤ j.1 then 16 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| ^ 2 else 0) ≤
        16 * ∑ j : Fin m.succ, ‖x j - y j‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    have h0_zero : (if h : 1 ≤ (0 : Fin m.succ).1 then
          16 *
            |x ⟨(0 : Fin m.succ).1 - 1, by omega⟩ - y ⟨(0 : Fin m.succ).1 - 1, by omega⟩| ^ 2
        else 0) = 0 := by simp
    rw [h0_zero, zero_add]
    have hconv :
        (∑ i : Fin m, if h : 1 ≤ i.succ.1 then
            16 * |x ⟨i.succ.1 - 1, by omega⟩ - y ⟨i.succ.1 - 1, by omega⟩| ^ 2 else 0) =
          16 * ∑ i : Fin m, ‖x i.castSucc - y i.castSucc‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : 1 ≤ i.succ.1 := by simp
      split_ifs
      rw [Real.norm_eq_abs]
      have hidx : (⟨i.succ.1 - 1, by omega⟩ : Fin m.succ) = i.castSucc := by ext; simp
      rw [hidx]
    rw [hconv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hright_sum :
      (∑ j : Fin m.succ,
        if h : j.1 + 1 < m.succ then 16 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| ^ 2 else 0) ≤
        16 * ∑ j : Fin m.succ, ‖x j - y j‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    have hconv :
        (∑ i : Fin m, if h : i.castSucc.1 + 1 < m.succ then
            16 * |x ⟨i.castSucc.1 + 1, h⟩ - y ⟨i.castSucc.1 + 1, h⟩| ^ 2 else 0) =
          16 * ∑ i : Fin m, ‖x i.succ - y i.succ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.castSucc.1 + 1 < m.succ := by simp [i.isLt]
      split_ifs
      rw [Real.norm_eq_abs]
      have hidx : (⟨i.castSucc.1 + 1, hi⟩ : Fin m.succ) = i.succ := by ext; simp
      rw [hidx]
    rw [hconv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hmid_sum :
      (∑ j : Fin m.succ, 1089 * |x j - y j| ^ 2) =
        1089 * ∑ j : Fin m.succ, ‖x j - y j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs]
  have hsplit_sum :
      (∑ j : Fin m.succ, 3 * ((if h : 1 ≤ j.1 then
          16 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| ^ 2 else 0) +
        1089 * |x j - y j| ^ 2 +
        (if h : j.1 + 1 < m.succ then 16 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| ^ 2 else 0))) =
      3 * ((∑ j : Fin m.succ, if h : 1 ≤ j.1 then
          16 * |x ⟨j.1 - 1, by omega⟩ - y ⟨j.1 - 1, by omega⟩| ^ 2 else 0) +
        (∑ j : Fin m.succ, 1089 * |x j - y j| ^ 2) +
        (∑ j : Fin m.succ, if h : j.1 + 1 < m.succ then
          16 * |x ⟨j.1 + 1, h⟩ - y ⟨j.1 + 1, h⟩| ^ 2 else 0)) := by
    rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hle_tot : (∑ j : Fin m.succ,
      ‖nonconvexZeroChainGrad m.succ hd x j - nonconvexZeroChainGrad m.succ hd y j‖ ^ 2) ≤
      ((58 : ℝ) ^ 2) * ∑ j : Fin m.succ, ‖x j - y j‖ ^ 2 := by
    calc (∑ j : Fin m.succ,
          ‖nonconvexZeroChainGrad m.succ hd x j - nonconvexZeroChainGrad m.succ hd y j‖ ^ 2)
        ≤ _ := hsum_le
      _ = _ := hsplit_sum
      _ ≤ 3 * (16 * (∑ j : Fin m.succ, ‖x j - y j‖ ^ 2) +
            1089 * (∑ j : Fin m.succ, ‖x j - y j‖ ^ 2) +
            16 * (∑ j : Fin m.succ, ‖x j - y j‖ ^ 2)) := by
            rw [hmid_sum]
            gcongr
      _ = 3363 * ∑ j : Fin m.succ, ‖x j - y j‖ ^ 2 := by ring
      _ ≤ (58 : ℝ) ^ 2 * ∑ j : Fin m.succ, ‖x j - y j‖ ^ 2 := by
            gcongr
            norm_num
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hle_tot

private theorem nonconvexZeroChain_zero_sub_le {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonconvexZeroChain d hd 0 - nonconvexZeroChain d hd x ≤ 2 * (d : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h0 : nonconvexZeroChain m.succ hd 0 = -zeroChainPsi 1 := by
    dsimp [nonconvexZeroChain]
    have hphi0 : zeroChainPhi 0 = 1 := by simp [zeroChainPhi]
    have hpsi0 : zeroChainPsi 0 = 0 := zeroChainPsi_eq_zero_of_le (by norm_num)
    simp [hphi0, hpsi0]
  rw [h0]
  have hhead : -2 ≤ -zeroChainPsi 1 * zeroChainPhi (x ⟨0, hd⟩) := by
    have h1 : zeroChainPsi 1 ≤ 1 := (zeroChainPsi_lt_one 1).le
    have h2 : 0 ≤ zeroChainPsi 1 := zeroChainPsi_nonneg 1
    have h3 : zeroChainPhi (x ⟨0, hd⟩) ≤ 2 := (zeroChainPhi_lt_two _).le
    nlinarith [zeroChainPhi_pos (x ⟨0, hd⟩)]
  have hterm (i : Fin m) :
      -2 ≤ zeroChainPsi (-x i.castSucc) * zeroChainPhi (-x i.succ) -
        zeroChainPsi (x i.castSucc) * zeroChainPhi (x i.succ) := by
    have h1 : 0 ≤ zeroChainPsi (-x i.castSucc) * zeroChainPhi (-x i.succ) :=
      mul_nonneg (zeroChainPsi_nonneg _) (zeroChainPhi_pos _).le
    have h2 : zeroChainPsi (x i.castSucc) ≤ 1 := (zeroChainPsi_lt_one _).le
    have h3 : zeroChainPhi (x i.succ) ≤ 2 := (zeroChainPhi_lt_two _).le
    have h4 : 0 ≤ zeroChainPsi (x i.castSucc) := zeroChainPsi_nonneg _
    have h5 : 0 ≤ zeroChainPhi (x i.succ) := (zeroChainPhi_pos _).le
    nlinarith
  have hsum : -2 * (m : ℝ) ≤
      ∑ i : Fin m,
        (zeroChainPsi (-x i.castSucc) * zeroChainPhi (-x i.succ) -
         zeroChainPsi (x i.castSucc) * zeroChainPhi (x i.succ)) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin m))) fun i _ ↦ hterm i
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h1
  have h0_nn : -zeroChainPsi 1 ≤ 0 := by linarith [zeroChainPsi_nonneg 1]
  have hsub_eq :
      nonconvexZeroChain m.succ hd x = -zeroChainPsi 1 * zeroChainPhi (x ⟨0, hd⟩) +
        ∑ i : Fin m,
          (zeroChainPsi (-x i.castSucc) * zeroChainPhi (-x i.succ) -
           zeroChainPsi (x i.castSucc) * zeroChainPhi (x i.succ)) := rfl
  rw [hsub_eq]
  push_cast
  linarith

private theorem nonconvexZeroChain_zeroChain {d : ℕ} (hd : 1 ≤ d)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : IsLinearSpanTrajectory (nonconvexZeroChainGrad d hd) x)
    {n : ℕ} {j : Fin d} (hj : n ≤ j.1) :
    x n j = 0 := by
  let S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun k ↦
    { carrier := {z | ∀ j : Fin d, k ≤ j.1 → z j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb j hj' ↦ by simp [ha j hj', hb j hj']
      smul_mem' := fun c a ha j hj' ↦ by simp [ha j hj'] }
  have hS_mono : Monotone S := fun a b hab z hz j hj' ↦ hz j (hab.trans hj')
  have hG : ∀ k ⦃z⦄, z ∈ S k → nonconvexZeroChainGrad d hd z ∈ S (k + 1) := by
    intro k z hz j hj'
    dsimp [nonconvexZeroChainGrad]
    have hj0 : j.1 ≠ 0 := by omega
    have hjin : 1 ≤ j.1 := by omega
    have hprev_z : z ⟨j.1 - 1, by omega⟩ = 0 := hz ⟨j.1 - 1, by omega⟩ (by simp; omega)
    have hzj : z j = 0 := hz j (by omega)
    have hpsi_neg : zeroChainPsi (-z ⟨j.1 - 1, by omega⟩) = 0 := by
      rw [hprev_z, neg_zero]
      exact zeroChainPsi_eq_zero_of_le (by norm_num)
    have hpsi_pos : zeroChainPsi (z ⟨j.1 - 1, by omega⟩) = 0 := by
      rw [hprev_z]
      exact zeroChainPsi_eq_zero_of_le (by norm_num)
    have hpsid_neg : zeroChainPsiDeriv (-z j) = 0 := by
      rw [hzj, neg_zero]
      simp [zeroChainPsiDeriv]
    have hpsid_pos : zeroChainPsiDeriv (z j) = 0 := by
      rw [hzj]
      simp [zeroChainPsiDeriv]
    change (if hj0 : j.1 = 0 then _ else 0) + (if hjin : 1 ≤ j.1 then _ else 0) +
      (if hjout : j.1 + 1 < d then _ else 0) = 0
    rw [dite_eq_right_of_eq_false (eq_false hj0), dite_eq_left_of_eq_true (eq_true hjin),
      hpsi_neg, hpsi_pos]
    simp only [zero_add, neg_zero, zero_mul, sub_self]
    by_cases hjout : j.1 + 1 < d
    · rw [dite_eq_left_of_eq_true (eq_true hjout), hpsid_neg, hpsid_pos]
      ring
    · rw [dite_eq_right_of_eq_false (eq_false hjout)]
  exact hx.mem_submodule hS_mono hG n j hj

private theorem nonconvexZeroChainGrad_norm_ge {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hlast : x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0) :
    (1 / 20 : ℝ) ≤ ‖nonconvexZeroChainGrad d hd x‖ := by
  let P : Fin d → Prop := fun j ↦ |x j| < 1
  have hex : ∃ j : Fin d, P j := ⟨⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, by simp [P, hlast]⟩
  let j0 : Fin d := ⟨Nat.find (p := fun k ↦ ∃ hk : k < d, |x ⟨k, hk⟩| < 1)
    ⟨d - 1, Nat.sub_lt hd zero_lt_one, by simp [hlast]⟩,
    (Nat.find_spec (p := fun k ↦ ∃ hk : k < d, |x ⟨k, hk⟩| < 1)
      ⟨d - 1, Nat.sub_lt hd zero_lt_one, by simp [hlast]⟩).1⟩
  have hj0_lt : |x j0| < 1 :=
    (Nat.find_spec (p := fun k ↦ ∃ hk : k < d, |x ⟨k, hk⟩| < 1)
      ⟨d - 1, Nat.sub_lt hd zero_lt_one, by simp [hlast]⟩).2
  have hphi_ge : (1 / 4 : ℝ) ≤ zeroChainPhiDeriv (x j0) ∧
      (1 / 4 : ℝ) ≤ zeroChainPhiDeriv (-x j0) := by
    refine ⟨zeroChainPhiDeriv_ge_quarter_of_abs_le_one hj0_lt.le, ?_⟩
    apply zeroChainPhiDeriv_ge_quarter_of_abs_le_one
    rw [abs_neg]
    exact hj0_lt.le
  have hin_le :
      (if hj0 : j0.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, hd⟩) else 0) +
      (if hjin : 1 ≤ j0.1 then
        -zeroChainPsi (-x ⟨j0.1 - 1, by omega⟩) * zeroChainPhiDeriv (-x j0) -
         zeroChainPsi (x ⟨j0.1 - 1, by omega⟩) * zeroChainPhiDeriv (x j0) else 0) ≤ -(1 / 20) := by
    by_cases h0 : j0.1 = 0
    · have hjeq : (⟨0, hd⟩ : Fin d) = j0 := Fin.ext h0.symm
      have hnot1 : ¬(1 ≤ j0.1) := by omega
      rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_right_of_eq_false (eq_false hnot1),
        add_zero, hjeq, zeroChainPsi_one]
      linarith [hphi_ge.1]
    · have h1 : 1 ≤ j0.1 := Nat.one_le_iff_ne_zero.mpr h0
      have hprev_ge : 1 ≤ |x ⟨j0.1 - 1, by omega⟩| := by
        by_contra hlt
        push Not at hlt
        have hfind := Nat.find_min (p := fun k ↦ ∃ hk : k < d, |x ⟨k, hk⟩| < 1)
          ⟨d - 1, Nat.sub_lt hd zero_lt_one, by simp [hlast]⟩ (show j0.1 - 1 < j0.1 by omega)
        exact hfind ⟨by omega, hlt⟩
      simp only [h0, ↓reduceDIte, h1, zero_add]
      rcases le_abs.mp hprev_ge with hpos | hneg
      · have hpsi_ge : (1 / 5 : ℝ) ≤ zeroChainPsi (x ⟨j0.1 - 1, by omega⟩) := by
          rw [← zeroChainPsi_one]
          exact monotone_zeroChainPsi hpos
        have hpsi_neg0 : zeroChainPsi (-x ⟨j0.1 - 1, by omega⟩) = 0 :=
          zeroChainPsi_eq_zero_of_le (by linarith)
        rw [hpsi_neg0]
        nlinarith [hphi_ge.1]
      · have hpos_neg : (1 : ℝ) ≤ -x ⟨j0.1 - 1, by omega⟩ := by linarith
        have hpsi_ge : (1 / 5 : ℝ) ≤ zeroChainPsi (-x ⟨j0.1 - 1, by omega⟩) := by
          rw [← zeroChainPsi_one]
          exact monotone_zeroChainPsi hpos_neg
        have hpsi_pos0 : zeroChainPsi (x ⟨j0.1 - 1, by omega⟩) = 0 :=
          zeroChainPsi_eq_zero_of_le (by linarith)
        rw [hpsi_pos0]
        nlinarith [hphi_ge.2]
  have hout_nonpos : (if hjout : j0.1 + 1 < d then
      -zeroChainPsiDeriv (-x j0) * zeroChainPhi (-x ⟨j0.1 + 1, hjout⟩) -
       zeroChainPsiDeriv (x j0) * zeroChainPhi (x ⟨j0.1 + 1, hjout⟩) else 0) ≤ 0 := by
    split_ifs with hjout
    · have h1 := mul_nonneg (zeroChainPsiDeriv_nonneg (-x j0))
          (zeroChainPhi_pos (-x ⟨j0.1 + 1, hjout⟩)).le
      have h2 := mul_nonneg (zeroChainPsiDeriv_nonneg (x j0))
          (zeroChainPhi_pos (x ⟨j0.1 + 1, hjout⟩)).le
      linarith
    · exact le_rfl
  have hj_le : nonconvexZeroChainGrad d hd x j0 ≤ -(1 / 20 : ℝ) := by
    change _ + _ ≤ -(1 / 20 : ℝ)
    linarith
  have hj_abs : (1 / 20 : ℝ) ≤ ‖nonconvexZeroChainGrad d hd x j0‖ := by
    rw [Real.norm_eq_abs]
    linarith [neg_le_abs (nonconvexZeroChainGrad d hd x j0)]
  exact hj_abs.trans (PiLp.norm_apply_le _ j0)

/-- **Carmon–Duchi–Hinder–Sidford `Ω(Δ L ε⁻²)` smooth nonconvex first-order lower bound**
`[carmon2020]`: for any target gradient accuracy `ε > 0`, Lipschitz constant `L > 0`, and
initial optimality gap `Δ > 0`, setting `T := Nat.floor (Δ * L / (46400 * ε ^ 2))`, whenever
`1 ≤ T` there exists an `L`-smooth function `f : EuclideanSpace ℝ (Fin T) → ℝ` with gradient `g`
and bounded gap `f 0 - f z ≤ Δ` everywhere, such that every linear-span first-order trajectory
`x` (`IsLinearSpanTrajectory g x`) has gradient norm at least `ε` for all steps `n < T`. -/
@[main_result,
  cite carmon2020 "Theorem 1 / Section 3, Omega(Delta L eps^{-2}) nonconvex lower bound"]
theorem nonconvexZeroChain_first_order_lower_bound
    {Δ L ε : ℝ} (hΔ : 0 < Δ) (hL : 0 < L) (hε : 0 < ε)
    (hT : 1 ≤ Nat.floor (Δ * L / (46400 * ε ^ 2))) :
    let T := Nat.floor (Δ * L / (46400 * ε ^ 2))
    ∃ (f : EuclideanSpace ℝ (Fin T) → ℝ) (g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)),
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      LipschitzWith (Real.toNNReal L) g ∧
      (∀ z, f 0 - f z ≤ Δ) ∧
      ∀ {x : ℕ → EuclideanSpace ℝ (Fin T)},
        IsLinearSpanTrajectory g x → ∀ n < T, ε ≤ ‖g (x n)‖ := by
  intro T
  let b : ℝ := (20 * ε) * (58 / L)
  let s : ℝ := 58 * (20 * ε) ^ 2 / L
  have hb_pos : 0 < b := by positivity
  have hs_pos : 0 < s := by positivity
  let f : EuclideanSpace ℝ (Fin T) → ℝ := fun z ↦ s * nonconvexZeroChain T hT (b⁻¹ • z)
  let g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) :=
    fun z ↦ (s * b⁻¹) • nonconvexZeroChainGrad T hT (b⁻¹ • z)
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦ b⁻¹ • w)
        (b⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin T))) z :=
      (b⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin T))).hasFDerivAt
    have hcomp := (hasFDerivAt_nonconvexZeroChain hT (b⁻¹ • z)).comp z hsmul
    refine (hcomp.const_mul s).congr_fderiv ?_
    ext v
    simp only [g, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le]
    dsimp only [g]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s * b⁻¹)]
    have hlip := lipschitzWith_nonconvexZeroChainGrad hT |>.dist_le_mul (b⁻¹ • u) (b⁻¹ • v)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)] at hlip
    have hcoeff : (s * b⁻¹) * (58 * b⁻¹) = L := by
      dsimp only [s, b]
      field_simp [hL.ne', hε.ne']
    calc (s * b⁻¹) * ‖nonconvexZeroChainGrad T hT (b⁻¹ • u) -
            nonconvexZeroChainGrad T hT (b⁻¹ • v)‖
        ≤ (s * b⁻¹) * (58 * (b⁻¹ * ‖u - v‖)) := by gcongr
      _ = ((s * b⁻¹) * (58 * b⁻¹)) * ‖u - v‖ := by ring
      _ = L * ‖u - v‖ := by rw [hcoeff]
  · intro z
    dsimp only [f]
    rw [smul_zero, ← mul_sub]
    have hgap := nonconvexZeroChain_zero_sub_le hT (b⁻¹ • z)
    have hT_le : (T : ℝ) ≤ Δ * L / (46400 * ε ^ 2) :=
      Nat.floor_le (by positivity)
    have hs_T : s * (2 * (T : ℝ)) ≤ Δ := by
      have hs_eq : s * 2 = 46400 * ε ^ 2 / L := by
        dsimp only [s]
        ring
      calc s * (2 * (T : ℝ)) = (s * 2) * (T : ℝ) := by ring
        _ = (46400 * ε ^ 2 / L) * (T : ℝ) := by rw [hs_eq]
        _ ≤ (46400 * ε ^ 2 / L) * (Δ * L / (46400 * ε ^ 2)) := by gcongr
        _ = Δ := by field_simp [hL.ne', hε.ne']
    calc s * (nonconvexZeroChain T hT 0 - nonconvexZeroChain T hT (b⁻¹ • z))
        ≤ s * (2 * (T : ℝ)) := by gcongr
      _ ≤ Δ := hs_T
  · intro x hx n hn
    let y : ℕ → EuclideanSpace ℝ (Fin T) := fun k ↦ b⁻¹ • x k
    have hy : IsLinearSpanTrajectory (nonconvexZeroChainGrad T hT) y := by
      refine ⟨by dsimp only [y]; rw [hx.1, smul_zero], fun k ↦ ?_⟩
      let V := Submodule.span ℝ {v | ∃ m ≤ k, v = nonconvexZeroChainGrad T hT (y m)}
      change b⁻¹ • x (k + 1) ∈ V
      have hsub : x (k + 1) ∈ Submodule.span ℝ {w | ∃ m ≤ k, w = g (x m)} := hx.2 k
      have hmem : ∀ w ∈ Submodule.span ℝ {w | ∃ m ≤ k, w = g (x m)}, b⁻¹ • w ∈ V := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw' =>
          rcases hw' with ⟨m, hm, rfl⟩
          dsimp only [g, y]
          rw [smul_smul]
          exact V.smul_mem _ (Submodule.subset_span ⟨m, hm, rfl⟩)
        | zero => simp [V.zero_mem]
        | add u v _ _ ihu ihv => rw [smul_add]; exact V.add_mem ihu ihv
        | smul a u _ ih => rw [smul_comm]; exact V.smul_mem a ih
      exact hmem _ hsub
    have hlast : y n ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ = 0 :=
      nonconvexZeroChain_zeroChain hT hy (n := n) (by simp; omega)
    have hge := nonconvexZeroChainGrad_norm_ge hT hlast
    dsimp only [g, y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s * b⁻¹)]
    have hsb_eq : s * b⁻¹ = 20 * ε := by
      dsimp only [s, b]
      field_simp [hL.ne', hε.ne']
    rw [hsb_eq]
    have hge' : (1 / 20 : ℝ) ≤ ‖nonconvexZeroChainGrad T hT (b⁻¹ • x n)‖ := hge
    nlinarith

end ZeroChainModel

end OptimizationDynamics

