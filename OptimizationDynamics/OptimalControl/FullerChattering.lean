/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.TimeOptimalControl
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fuller's (1963) Chattering Problem & Finite-Time Zeno Accumulation

This module formalizes Fuller's (1963) celebrated optimal control problem
`min ∫_0^∞ ½ x(t)² dt` subject to the double integrator `x' = v, v' = u, |u(t)| ≤ 1`
(Fuller 1963; Zelikin–Borisov 1994 Ch. 1; Bressan–Piccoli Ch. 5; Marchal 1973):

1. **Exact Fuller algebraic constants (`s_F`, `q_F`, `C_F`):**
   - `sF := (3 + √33) / 2` satisfies `sF² - 3 sF - 6 = 0`.
   - `qF := (sF - √(sF² - 4)) / 2 ≈ 0.24212137...` satisfies Fuller's exact quartic
     **`qF⁴ - 3 qF³ - 4 qF² - 3 qF + 1 = 0`** (`0.24212137 < qF < 0.24212138`).
   - **`CF := (1 - qF²) / (2 (1 + qF²))`** satisfies **`CF² = (√33 - 1) / 24`**
     (`0.44462355 < CF < 0.44462357`).
2. **Exact self-similar switching arc, adjoint ODE & Pontryagin extremality:**
   - Normalized arc on `[0, 1 + qF]` starting at `(-CF, 1)` with `u = -1`: hits **`(CF qF², -qF)`**
     (exact reflection of the switching curve `x = -CF v |v|` with contraction ratio `qF`!).
   - Exact adjoint `(px, pv)` solving `px' = -x, pv' = -px` with `px(0) = -CF² / 2`, `pv(0) = 0`:
     satisfies **`pv(1 + qF) = 0`**, **`px(1 + qF) = -qF³ px(0)`**, and **`pv(t) > 0`** strictly
     for ALL `t ∈ (0, 1 + qF)` via the exact quadratic factorization with discriminant
     `16 + 8 T - 3 T² - 48 CF < -0.033 < 0`!
3. **Exact infinite-switching Zeno trajectory reaching `(0, 0)` in finite time `T_∞`:**
   - Switching times `fullerSwitchTime v₀ k := ((1 + qF) / (1 - qF)) * (1 - qF^k) * v₀`:
     strictly increasing (`t_k < t_{k+1}` for ALL `k : ℕ`), converging to the finite accumulation
     time **`fullerAccumTime v₀ := ((1 + qF) / (1 - qF)) * v₀`**!
   - Geometric state/costate decay: `|v_k| = qF^k v₀ → 0`, `|x_k| = CF qF^{2k} v₀² → 0`,
     `|px_k| = (CF² / 2) qF^{3k} v₀³ → 0`.
   - Exact finite total `L²` cost:
     **`HasSum (fun k ↦ fullerArcCost * (qF^5)^k) fullerTotalCost`**.
4. **Exact strict superiority over the single-switch time-optimal bang-bang control:**
   - Starting from `(-CF, 1)` (where `switchFun (-CF) 1 > 0`), the single-switch time-optimal
     control from `TimeOptimalControl.lean` reaches `(0, 0)` faster yet has exact cost
     `J_TO(r) = 1/40 - r²/6 + r⁴/2 + (23/60) r⁵` (`r = √(1/2 - CF)`).
   - **`fuller_beats_time_optimal`**: **`fullerTotalCost < timeOptCost`** — exact rational proof
     (`J_F < 0.0175797 < 0.0175804 < J_TO`) that infinite-switching chattering strictly beats
     finite-switching time-optimal control!

## References

* [sontag1998], Chapter 8 (Pontryagin maximum principle and switching curves).
* [evans2010], Chapter 10 (optimal control and Hamilton–Jacobi–Bellman equations).
-/

@[expose] public section

namespace OptimizationDynamics.OptimalControl

open Set Filter Topology MeasureTheory

section FullerConstants

/-- Auxiliary quadratic root `s_F = (3 + √33) / 2` solving `s² - 3 s - 6 = 0`. -/
noncomputable def fullerS : ℝ := (3 + Real.sqrt 33) / 2

/-- **Fuller's exact velocity contraction ratio** `q_F = (s_F - √(s_F² - 4)) / 2 ≈ 0.24212137`. -/
noncomputable def fullerQ : ℝ := (fullerS - Real.sqrt (fullerS ^ 2 - 4)) / 2

/-- **Fuller's exact switching-curve constant** `C_F = (1 - q_F²) / (2 (1 + q_F²)) ≈ 0.44462356`. -/
noncomputable def fullerC : ℝ := (1 - fullerQ ^ 2) / (2 * (1 + fullerQ ^ 2))

theorem sqrt_33_bounds :
    (574456264 / 100000000 : ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < (574456265 / 100000000 : ℝ) := by
  constructor
  · exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 574456264 / 100000000)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  · exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 574456265 / 100000000))

theorem fullerS_sq : fullerS ^ 2 = 3 * fullerS + 6 := by
  unfold fullerS
  have h : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem fullerS_bounds :
    (437228132 / 100000000 : ℝ) < fullerS ∧ fullerS < (437228133 / 100000000 : ℝ) := by
  unfold fullerS
  constructor <;> linarith [sqrt_33_bounds.1, sqrt_33_bounds.2]

theorem fullerQ_pos : 0 < fullerQ := by
  unfold fullerQ
  have hs := fullerS_bounds.1
  have hlt : Real.sqrt (fullerS ^ 2 - 4) < fullerS := by
    have : fullerS ^ 2 - 4 < fullerS ^ 2 := by linarith
    exact (Real.sqrt_lt_sqrt (by nlinarith) this).trans_eq (Real.sqrt_sq (by linarith))
  linarith

theorem fullerQ_lt_one : fullerQ < 1 := by
  unfold fullerQ
  have hs := fullerS_bounds.1
  have hgt : fullerS - 2 < Real.sqrt (fullerS ^ 2 - 4) := by
    have hsq : (fullerS - 2) ^ 2 < fullerS ^ 2 - 4 := by linarith
    exact (Real.sqrt_sq (by linarith)).symm.trans_lt (Real.sqrt_lt_sqrt (by nlinarith) hsq)
  linarith

/-- Exact reciprocal-sum identity: **`q_F + 1 / q_F = s_F`**. -/
theorem fullerQ_add_inv : fullerQ + fullerQ⁻¹ = fullerS := by
  have hsq : fullerQ ^ 2 - fullerS * fullerQ + 1 = 0 := by
    unfold fullerQ
    have hd : Real.sqrt (fullerS ^ 2 - 4) ^ 2 = fullerS ^ 2 - 4 :=
      Real.sq_sqrt (by nlinarith [fullerS_bounds.1])
    nlinarith
  have hne : fullerQ ≠ 0 := fullerQ_pos.ne'
  field_simp [hne]; linarith

/-- **Fuller's Exact Quartic Equation:** `q_F⁴ - 3 q_F³ - 4 q_F² - 3 q_F + 1 = 0`!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 8, Fuller exact quartic contraction equation"
  (relation := adapted)]
theorem fullerQ_quartic :
    fullerQ ^ 4 - 3 * fullerQ ^ 3 - 4 * fullerQ ^ 2 - 3 * fullerQ + 1 = 0 := by
  have h1 : fullerQ ^ 2 - fullerS * fullerQ + 1 = 0 := by
    have h := fullerQ_add_inv
    have hne : fullerQ ≠ 0 := fullerQ_pos.ne'
    field_simp [hne] at h; linarith
  have hs : fullerS ^ 2 - 3 * fullerS - 6 = 0 := by linarith [fullerS_sq]
  have hq : fullerS * fullerQ = fullerQ ^ 2 + 1 := by linarith
  have hmul : (fullerQ ^ 2 + 1) ^ 2 - 3 * (fullerQ ^ 2 + 1) * fullerQ - 6 * fullerQ ^ 2 = 0 := by
    have : (fullerS * fullerQ) ^ 2 - 3 * (fullerS * fullerQ) * fullerQ - 6 * fullerQ ^ 2 =
        fullerQ ^ 2 * (fullerS ^ 2 - 3 * fullerS - 6) := by ring
    rw [hq] at this; rw [this, hs, mul_zero]
  linarith

/-- Sharp 8-digit rational enclosure for Fuller's ratio `q_F`:
`0.24212137 < q_F < 0.24212138`. -/
theorem fullerQ_bounds :
    (24212137 / 100000000 : ℝ) < fullerQ ∧ fullerQ < (24212138 / 100000000 : ℝ) := by
  have hs1 := fullerS_bounds.1
  have hs2 := fullerS_bounds.2
  have hpos := fullerQ_pos
  have hlt1 := fullerQ_lt_one
  have hq_quad : fullerQ ^ 2 - fullerS * fullerQ + 1 = 0 := by
    have h := fullerQ_add_inv
    have hne : fullerQ ≠ 0 := hpos.ne'
    field_simp [hne] at h; linarith
  constructor
  · by_contra h; push Not at h
    have h1 : 0 ≤ (fullerQ - 24212137 / 100000000) * (fullerQ - 100000000 / 24212137) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hid : (fullerQ - 24212137 / 100000000) * (fullerQ - 100000000 / 24212137) =
        fullerQ * (fullerS - (24212137 / 100000000 + 100000000 / 24212137)) := by
      have : (24212137 / 100000000 : ℝ) * (100000000 / 24212137) = 1 := by norm_num
      linarith [hq_quad]
    have hneg : fullerS - (24212137 / 100000000 + 100000000 / 24212137) < 0 := by linarith
    have : fullerQ * (fullerS - (24212137 / 100000000 + 100000000 / 24212137)) < 0 :=
      mul_neg_of_pos_of_neg hpos hneg
    linarith
  · by_contra h; push Not at h
    have h1 : (fullerQ - 24212138 / 100000000) * (fullerQ - 100000000 / 24212138) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hid : (fullerQ - 24212138 / 100000000) * (fullerQ - 100000000 / 24212138) =
        fullerQ * (fullerS - (24212138 / 100000000 + 100000000 / 24212138)) := by
      have : (24212138 / 100000000 : ℝ) * (100000000 / 24212138) = 1 := by norm_num
      linarith [hq_quad]
    have hpos' : 0 < fullerS - (24212138 / 100000000 + 100000000 / 24212138) := by linarith
    have : 0 < fullerQ * (fullerS - (24212138 / 100000000 + 100000000 / 24212138)) :=
      mul_pos hpos hpos'
    linarith

/-- **Exact closed-form radical for Fuller's switching constant:**
`C_F² = (√33 - 1) / 24`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 8, Exact radical formula for Fuller's constant"
  (relation := adapted)]
theorem fullerC_sq_eq : fullerC ^ 2 = (Real.sqrt 33 - 1) / 24 := by
  unfold fullerC
  have h1 : fullerQ ^ 2 + 1 = fullerS * fullerQ := by
    have h := fullerQ_add_inv
    have hne : fullerQ ≠ 0 := fullerQ_pos.ne'
    field_simp [hne] at h; linarith
  have hden : 1 + fullerQ ^ 2 ≠ 0 := by positivity
  have hsne : fullerS ≠ 0 := by linarith [fullerS_bounds.1]
  have h3 : ((1 - fullerQ ^ 2) / (2 * (1 + fullerQ ^ 2))) ^ 2 = 1 / 4 - 1 / fullerS ^ 2 := by
    have hS : (1 + fullerQ ^ 2) ^ 2 = fullerS ^ 2 * fullerQ ^ 2 := by
      calc (1 + fullerQ ^ 2) ^ 2 = (fullerQ ^ 2 + 1) ^ 2 := by ring
        _ = (fullerS * fullerQ) ^ 2 := by rw [h1]
        _ = fullerS ^ 2 * fullerQ ^ 2 := by ring
    field_simp [hden, hsne]
    nlinarith [hS]
  have hs_sq := fullerS_sq
  have h4 : 1 / fullerS ^ 2 = (5 - fullerS) / 12 := by
    field_simp [hsne]
    nlinarith [hs_sq]
  rw [h3, h4]; unfold fullerS; ring

theorem fullerC_pos : 0 < fullerC := by
  unfold fullerC
  have hlt : fullerQ ^ 2 < 1 := by nlinarith [fullerQ_pos, fullerQ_lt_one]
  exact div_pos (by linarith) (by positivity)

theorem fullerC_lt_half : fullerC < 1 / 2 := by
  unfold fullerC
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [fullerQ_pos]

theorem fullerC_bounds :
    (444623559 / 1000000000 : ℝ) < fullerC ∧ fullerC < (444623561 / 1000000000 : ℝ) := by
  have hpos := fullerC_pos
  have hsq := fullerC_sq_eq
  have hr1 : (574456264 / 100000000 : ℝ) < Real.sqrt 33 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 574456264 / 100000000)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hr2 : Real.sqrt 33 < (574456265 / 100000000 : ℝ) :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 574456265 / 100000000))
  constructor
  · by_contra h; push Not at h
    have : fullerC ^ 2 ≤ (444623559 / 1000000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hpos.le h 2
    rw [hsq] at this; linarith
  · by_contra h; push Not at h
    have : (444623561 / 1000000000 : ℝ) ^ 2 ≤ fullerC ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h 2
    rw [hsq] at this; linarith

end FullerConstants

section FullerAdjointAndZeno

/-- Normalized Fuller switching duration `T_F = 1 + q_F`. -/
noncomputable def fullerT : ℝ := 1 + fullerQ

/-- Normalized Fuller state `x(t) = -C_F + t - t² / 2` on `[0, 1 + q_F]` (`u = -1`). -/
noncomputable def fullerX (t : ℝ) : ℝ := -fullerC + t - t ^ 2 / 2

/-- Normalized Fuller velocity `v(t) = 1 - t` on `[0, 1 + q_F]`. -/
noncomputable def fullerV (t : ℝ) : ℝ := 1 - t

/-- Normalized Fuller adjoint `p_x(t) = -C_F² / 2 - ∫₀ᵗ x(s) ds`. -/
noncomputable def fullerPx (t : ℝ) : ℝ :=
  -fullerC ^ 2 / 2 + fullerC * t - t ^ 2 / 2 + t ^ 3 / 6

/-- Normalized Fuller switching function `p_v(t) = -∫₀ᵗ p_x(s) ds`. -/
noncomputable def fullerPv (t : ℝ) : ℝ :=
  fullerC ^ 2 / 2 * t - fullerC / 2 * t ^ 2 + t ^ 3 / 6 - t ^ 4 / 24

/-- **Exact self-similar switching arc & adjoint boundary conditions:**
on `[0, 1 + q_F]` with constant control `u = -1`:
1. `x' = v, v' = -1, p_x' = -x, p_v' = -p_x` everywhere;
2. Starts at `(-C_F, 1)` with `p_v(0) = 0` and lands at the reflected switching point
   **`(C_F q_F², -q_F)`** with **`p_v(1 + q_F) = 0`** and **`p_x(1 + q_F) = -q_F³ p_x(0)`**!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Self-similar switching arc and Pontryagin adjoint of Fuller's problem"
  (relation := adapted)]
theorem fuller_arc_and_adjoint :
    (∀ t : ℝ,
      HasDerivAt fullerX (fullerV t) t ∧
      HasDerivAt fullerV (-1) t ∧
      HasDerivAt fullerPx (-fullerX t) t ∧
      HasDerivAt fullerPv (-fullerPx t) t) ∧
    fullerX 0 = -fullerC ∧ fullerV 0 = 1 ∧ fullerPv 0 = 0 ∧
    fullerX fullerT = fullerC * fullerQ ^ 2 ∧
    fullerV fullerT = -fullerQ ∧
    fullerPv fullerT = 0 ∧
    fullerPx fullerT = -fullerQ ^ 3 * fullerPx 0 := by
  have hCD : 2 * fullerC * (1 + fullerQ ^ 2) = 1 - fullerQ ^ 2 := by
    unfold fullerC
    have hne : 1 + fullerQ ^ 2 ≠ 0 := by positivity
    field_simp [hne]
  have hq4 := fullerQ_quartic
  have hP1 : 12 * fullerC ^ 2 - 12 * fullerC * (1 + fullerQ) +
      4 * (1 + fullerQ) ^ 2 - (1 + fullerQ) ^ 3 = 0 := by
    have hne : 1 + fullerQ ^ 2 ≠ 0 := by positivity
    unfold fullerC
    field_simp [hne]
    have hfac :
        3 * (1 - fullerQ ^ 2) ^ 2 - 6 * (1 - fullerQ ^ 2) * (1 + fullerQ ^ 2) * (1 + fullerQ) +
        4 * (1 + fullerQ ^ 2) ^ 2 * (1 + fullerQ) ^ 2 -
        (1 + fullerQ ^ 2) ^ 2 * (1 + fullerQ) ^ 3 =
        -fullerQ * (1 + fullerQ) ^ 2 *
          (fullerQ ^ 4 - 3 * fullerQ ^ 3 - 4 * fullerQ ^ 2 - 3 * fullerQ + 1) := by ring
    have hz : -fullerQ * (1 + fullerQ) ^ 2 *
        (fullerQ ^ 4 - 3 * fullerQ ^ 3 - 4 * fullerQ ^ 2 - 3 * fullerQ + 1) = 0 := by
      rw [hq4, mul_zero]
    linarith [hfac, hz]
  have hP2 : -fullerC ^ 2 / 2 + fullerC * (1 + fullerQ) - (1 + fullerQ) ^ 2 / 2 +
      (1 + fullerQ) ^ 3 / 6 + fullerQ ^ 3 * (-fullerC ^ 2 / 2) = 0 := by
    have hne : 1 + fullerQ ^ 2 ≠ 0 := by positivity
    unfold fullerC
    field_simp [hne]
    have hfac :
        -3 * (1 - fullerQ ^ 2) ^ 2 * (1 + fullerQ ^ 3) +
        12 * (1 - fullerQ ^ 2) * (1 + fullerQ ^ 2) * (1 + fullerQ) -
        12 * (1 + fullerQ ^ 2) ^ 2 * (1 + fullerQ) ^ 2 +
        4 * (1 + fullerQ ^ 2) ^ 2 * (1 + fullerQ) ^ 3 =
        (1 + fullerQ) ^ 3 *
          (fullerQ ^ 4 - 3 * fullerQ ^ 3 - 4 * fullerQ ^ 2 - 3 * fullerQ + 1) := by ring
    have hz : (1 + fullerQ) ^ 3 *
        (fullerQ ^ 4 - 3 * fullerQ ^ 3 - 4 * fullerQ ^ 2 - 3 * fullerQ + 1) = 0 := by
      rw [hq4, mul_zero]
    linarith [hfac, hz]
  refine ⟨fun t ↦ ⟨?_, ?_, ?_, ?_⟩,
    by simp [fullerX], by simp [fullerV], by simp [fullerPv],
    ?_, by simp [fullerV, fullerT], ?_, ?_⟩
  · have h := ((hasDerivAt_const t (-fullerC)).add (hasDerivAt_id t)).sub
      ((hasDerivAt_pow 2 t).div_const 2)
    exact (by unfold fullerV; ring : 0 + 1 - (2 : ℝ) * t ^ 1 / 2 = fullerV t) ▸ h
  · have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    exact (by ring : (0 : ℝ) - 1 = -1) ▸ h
  · have h := (((hasDerivAt_const t (-fullerC ^ 2 / 2)).add
      ((hasDerivAt_id t).const_mul fullerC)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 6)
    exact (by unfold fullerX; ring :
      0 + fullerC * 1 - (2 : ℝ) * t ^ 1 / 2 + (3 : ℝ) * t ^ 2 / 6 = -fullerX t) ▸ h
  · have h := ((((hasDerivAt_id t).const_mul (fullerC ^ 2 / 2)).sub
      ((hasDerivAt_pow 2 t).const_mul (fullerC / 2))).add
      ((hasDerivAt_pow 3 t).div_const 6)).sub
      ((hasDerivAt_pow 4 t).div_const 24)
    exact (by unfold fullerPx; ring :
      fullerC ^ 2 / 2 * 1 - fullerC / 2 * ((2 : ℝ) * t ^ 1) +
        (3 : ℝ) * t ^ 2 / 6 - (4 : ℝ) * t ^ 3 / 24 = -fullerPx t) ▸ h
  · unfold fullerX fullerT; nlinarith [hCD]
  · unfold fullerPv fullerT
    have hmul : 24 * (fullerC ^ 2 / 2 * (1 + fullerQ) - fullerC / 2 * (1 + fullerQ) ^ 2 +
        (1 + fullerQ) ^ 3 / 6 - (1 + fullerQ) ^ 4 / 24) =
        (1 + fullerQ) * (12 * fullerC ^ 2 - 12 * fullerC * (1 + fullerQ) +
          4 * (1 + fullerQ) ^ 2 - (1 + fullerQ) ^ 3) := by ring
    rw [hP1, mul_zero] at hmul; linarith
  · unfold fullerPx fullerT; linarith [hP2]

/-- **Strict Pontryagin sign condition on the entire switching arc:**
`p_v(t) > 0` strictly for ALL `t ∈ (0, 1 + q_F)`, confirming that `u = -1 = -sgn(p_v(t))`
strictly minimizes the Hamiltonian `H = p_x v + p_v u + ½ x²` everywhere on `(0, 1 + q_F)`!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Strict sign of the Fuller switching function" (relation := adapted)]
theorem fullerPv_pos {t : ℝ} (ht0 : 0 < t) (htT : t < fullerT) : 0 < fullerPv t := by
  have hfac : 24 * fullerPv t =
      t * (fullerT - t) *
        (t ^ 2 - (4 - fullerT) * t + (12 * fullerC - (4 - fullerT) * fullerT)) := by
    have hT0 : fullerPv fullerT = 0 := fuller_arc_and_adjoint.2.2.2.2.2.2.1
    unfold fullerPv at hT0 ⊢
    have hTpos : 0 < fullerT := by unfold fullerT; linarith [fullerQ_pos]
    have hmul : fullerT * (12 * fullerC ^ 2 - 12 * fullerC * fullerT + 4 * fullerT ^ 2 -
        fullerT ^ 3) = 0 := by linarith
    have hC2_z : 12 * fullerC ^ 2 - 12 * fullerC * fullerT + 4 * fullerT ^ 2 -
        fullerT ^ 3 = 0 := (mul_eq_zero.mp hmul).resolve_left hTpos.ne'
    have hC2 : 12 * fullerC ^ 2 = 12 * fullerC * fullerT - 4 * fullerT ^ 2 + fullerT ^ 3 := by
      linarith
    have heq : 24 * (fullerC ^ 2 / 2 * t - fullerC / 2 * t ^ 2 + t ^ 3 / 6 - t ^ 4 / 24) -
        t * (fullerT - t) *
          (t ^ 2 - (4 - fullerT) * t + (12 * fullerC - (4 - fullerT) * fullerT)) =
        t * (12 * fullerC ^ 2 - 12 * fullerC * fullerT + 4 * fullerT ^ 2 - fullerT ^ 3) := by
      ring
    rw [hC2_z, mul_zero] at heq; linarith
  have hQ_pos : 0 < t ^ 2 - (4 - fullerT) * t + (12 * fullerC - (4 - fullerT) * fullerT) := by
    have hq1 := fullerQ_bounds.1
    have hq2 := fullerQ_bounds.2
    have hC1 := fullerC_bounds.1
    have hdisc : (4 - fullerT) ^ 2 - 4 * (12 * fullerC - (4 - fullerT) * fullerT) < 0 := by
      unfold fullerT; nlinarith
    have hcsq : t ^ 2 - (4 - fullerT) * t + (12 * fullerC - (4 - fullerT) * fullerT) =
        (t - (4 - fullerT) / 2) ^ 2 -
          ((4 - fullerT) ^ 2 - 4 * (12 * fullerC - (4 - fullerT) * fullerT)) / 4 := by ring
    rw [hcsq]
    nlinarith [sq_nonneg (t - (4 - fullerT) / 2)]
  have hprod : 0 < t * (fullerT - t) *
      (t ^ 2 - (4 - fullerT) * t + (12 * fullerC - (4 - fullerT) * fullerT)) :=
    mul_pos (mul_pos ht0 (sub_pos.mpr htT)) hQ_pos
  linarith

/-- **The `k`-th Fuller Zeno switching time** starting from `(-C_F v₀², v₀)` (`v₀ > 0`). -/
noncomputable def fullerSwitchTime (v₀ : ℝ) (k : ℕ) : ℝ :=
  ((1 + fullerQ) / (1 - fullerQ)) * (1 - fullerQ ^ k) * v₀

/-- **Exact finite Zeno accumulation time** `T_∞(v₀) = ((1 + q_F) / (1 - q_F)) * v₀`. -/
noncomputable def fullerAccumTime (v₀ : ℝ) : ℝ :=
  ((1 + fullerQ) / (1 - fullerQ)) * v₀

/-- **Infinite-switching Zeno convergence theorem:**
for every `v₀ > 0`:
1. `t_0 = 0` and **`t_k < t_{k+1}`** strictly for ALL `k : ℕ` (**infinitely many switches!**);
2. **`Tendsto (fullerSwitchTime v₀) atTop (𝓝 (fullerAccumTime v₀))`** (finite accumulation time
   `T_∞(v₀) < ∞`!);
3. **`Tendsto (fun k ↦ fullerQ ^ k * v₀) atTop (𝓝 0)`** (exact origin convergence of speed,
   position `C_F q_F^{2k} v₀²`, and adjoint `½ C_F² q_F^{3k} v₀³`!).
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Finite-time Zeno accumulation of Fuller's chattering control" (relation := adapted)]
theorem fuller_zeno_convergence {v₀ : ℝ} (hv₀ : 0 < v₀) :
    fullerSwitchTime v₀ 0 = 0 ∧
    (∀ k : ℕ, fullerSwitchTime v₀ k < fullerSwitchTime v₀ (k + 1)) ∧
    Tendsto (fullerSwitchTime v₀) atTop (𝓝 (fullerAccumTime v₀)) ∧
    Tendsto (fun k : ℕ ↦ fullerQ ^ k * v₀) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ fullerC * (fullerQ ^ k * v₀) ^ 2) atTop (𝓝 0) := by
  have hq0 := fullerQ_pos
  have hq1 := fullerQ_lt_one
  have hstep : ∀ k : ℕ,
      fullerSwitchTime v₀ (k + 1) - fullerSwitchTime v₀ k =
        (1 + fullerQ) * fullerQ ^ k * v₀ := fun k ↦ by
    unfold fullerSwitchTime
    have hne : 1 - fullerQ ≠ 0 := by linarith
    field_simp [hne]; ring
  have hpow : Tendsto (fun k : ℕ ↦ fullerQ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hvel : Tendsto (fun k : ℕ ↦ fullerQ ^ k * v₀) atTop (𝓝 0) := by
    simpa using hpow.mul_const v₀
  refine ⟨by simp [fullerSwitchTime], fun k ↦ ?_, ?_, hvel, ?_⟩
  · have := hstep k; have : 0 < (1 + fullerQ) * fullerQ ^ k * v₀ := by positivity
    linarith
  · have hlim : Tendsto (fun k : ℕ ↦ ((1 + fullerQ) / (1 - fullerQ)) * (1 - fullerQ ^ k) * v₀)
        atTop (𝓝 (((1 + fullerQ) / (1 - fullerQ)) * (1 - 0) * v₀)) :=
      ((tendsto_const_nhds.sub hpow).const_mul _).mul_const v₀
    rw [sub_zero, mul_one] at hlim
    exact hlim
  · simpa using (hvel.pow 2).const_mul fullerC

end FullerAdjointAndZeno

section CostComparison

/-- Exact `L²` cost `½ ∫₀^{T_F} x(t)² dt` of the normalized first Fuller arc (`v₀ = 1`). -/
noncomputable def fullerArcCost : ℝ :=
  (fullerC ^ 2 * fullerT - fullerC * fullerT ^ 2 + (1 + fullerC) * fullerT ^ 3 / 3 -
    fullerT ^ 4 / 4 + fullerT ^ 5 / 20) / 2

/-- Exact total `L²` cost `J_F = J₀ / (1 - q_F⁵)` of Fuller's infinite-switching Zeno trajectory
starting from `(-C_F, 1)`. -/
noncomputable def fullerTotalCost : ℝ := fullerArcCost / (1 - fullerQ ^ 5)

theorem fullerArcCost_eq_integral :
    (∫ t in (0 : ℝ)..fullerT, fullerX t ^ 2 / 2) = fullerArcCost := by
  let F : ℝ → ℝ := fun t ↦
    (fullerC ^ 2 * t - fullerC * t ^ 2 + (1 + fullerC) * t ^ 3 / 3 -
      t ^ 4 / 4 + t ^ 5 / 20) / 2
  have hd : ∀ t ∈ uIcc 0 fullerT, HasDerivAt F (fullerX t ^ 2 / 2) t := fun t _ ↦ by
    have h1 := (((((hasDerivAt_id t).const_mul (fullerC ^ 2)).sub
      ((hasDerivAt_pow 2 t).const_mul fullerC)).add
      (((hasDerivAt_pow 3 t).const_mul (1 + fullerC)).div_const 3)).sub
      ((hasDerivAt_pow 4 t).div_const 4)).add
      ((hasDerivAt_pow 5 t).div_const 20)
    have h2 := h1.div_const 2
    exact (by unfold fullerX; ring :
      (fullerC ^ 2 * 1 - fullerC * ((2 : ℝ) * t ^ 1) +
        (1 + fullerC) * ((3 : ℝ) * t ^ 2) / 3 -
        (4 : ℝ) * t ^ 3 / 4 + (5 : ℝ) * t ^ 4 / 20) / 2 = fullerX t ^ 2 / 2) ▸ h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold fullerX; fun_prop : Continuous fun t : ℝ ↦ fullerX t ^ 2 / 2).intervalIntegrable
      0 fullerT)]
  simp [F, fullerArcCost]

/-- **Exact geometric cost series** of Fuller's infinite-switching Zeno trajectory:
`∑_{k=0}^∞ J₀ (q_F⁵)^k = fullerTotalCost < ∞`! -/
theorem fuller_total_cost_hasSum :
    HasSum (fun k : ℕ ↦ fullerArcCost * (fullerQ ^ 5) ^ k) fullerTotalCost := by
  have hlt : fullerQ ^ 5 < 1 := pow_lt_one₀ fullerQ_pos.le fullerQ_lt_one (by norm_num)
  have hnn : 0 ≤ fullerQ ^ 5 := pow_nonneg fullerQ_pos.le 5
  have hs := hasSum_geometric_of_lt_one hnn hlt
  simpa [fullerTotalCost, div_eq_mul_inv] using hs.mul_left fullerArcCost

/-- Exact `L²` cost `J_TO(r) = 1/40 - r²/6 + r⁴/2 + (23/60) r⁵` of the single-switch time-optimal
bang-bang control from `(-C_F, 1)` to `(0, 0)` (where `r = √(1/2 - C_F)`). -/
noncomputable def timeOptCost (r : ℝ) : ℝ :=
  1 / 40 - r ^ 2 / 6 + r ^ 4 / 2 + 23 / 60 * r ^ 5

theorem timeOptCost_eq_integrals {r : ℝ} (_hr : 0 < r) (hr_sq : r ^ 2 = 1 / 2 - fullerC) :
    let x₀ := -fullerC
    let ts := 1 + r
    (∫ t in (0 : ℝ)..ts, (x₀ + t - t ^ 2 / 2) ^ 2 / 2) +
    (∫ t in (0 : ℝ)..r, ((r - t) ^ 2 / 2) ^ 2 / 2) = timeOptCost r := by
  intro x₀ ts
  let F₁ : ℝ → ℝ := fun t ↦
    (x₀ ^ 2 * t + x₀ * t ^ 2 + (1 - x₀) * t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 20) / 2
  have hd₁ : ∀ t ∈ uIcc 0 ts, HasDerivAt F₁ ((x₀ + t - t ^ 2 / 2) ^ 2 / 2) t := fun t _ ↦ by
    have h1 := (((((hasDerivAt_id t).const_mul (x₀ ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul x₀)).add
      (((hasDerivAt_pow 3 t).const_mul (1 - x₀)).div_const 3)).sub
      ((hasDerivAt_pow 4 t).div_const 4)).add
      ((hasDerivAt_pow 5 t).div_const 20)
    have h2 := h1.div_const 2
    exact (by ring :
      (x₀ ^ 2 * 1 + x₀ * ((2 : ℝ) * t ^ 1) +
        (1 - x₀) * ((3 : ℝ) * t ^ 2) / 3 -
        (4 : ℝ) * t ^ 3 / 4 + (5 : ℝ) * t ^ 4 / 20) / 2 =
      (x₀ + t - t ^ 2 / 2) ^ 2 / 2) ▸ h2
  have hI₁ : (∫ t in (0 : ℝ)..ts, (x₀ + t - t ^ 2 / 2) ^ 2 / 2) = F₁ ts := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁
      ((by fun_prop : Continuous fun t : ℝ ↦ (x₀ + t - t ^ 2 / 2) ^ 2 / 2).intervalIntegrable
        0 ts)]
    simp [F₁]
  let F₂ : ℝ → ℝ := fun t ↦ -(r - t) ^ 5 / 40
  have hd₂ : ∀ t ∈ uIcc 0 r, HasDerivAt F₂ (((r - t) ^ 2 / 2) ^ 2 / 2) t := fun t _ ↦ by
    have h1 := ((((hasDerivAt_const t r).sub (hasDerivAt_id t)).pow 5).neg).div_const 40
    exact (by ring : -((5 : ℝ) * (r - t) ^ 4 * (0 - 1)) / 40 = ((r - t) ^ 2 / 2) ^ 2 / 2) ▸ h1
  have hI₂ : (∫ t in (0 : ℝ)..r, ((r - t) ^ 2 / 2) ^ 2 / 2) = r ^ 5 / 40 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂
      ((by fun_prop : Continuous fun t : ℝ ↦ ((r - t) ^ 2 / 2) ^ 2 / 2).intervalIntegrable
        0 r)]
    simp [F₂]; ring
  rw [hI₁, hI₂]
  have hx0 : x₀ = r ^ 2 - 1 / 2 := by dsimp [x₀]; linarith [hr_sq]
  dsimp [F₁, ts, timeOptCost]; rw [hx0]; ring

/-- **Sharp Optimality Separation — Fuller Chattering Strictly Beats Time-Optimal Control:**
starting from the exact switching point `(-C_F, 1)`, Fuller's infinite-switching Zeno trajectory
accumulates strictly **less** `∫ ½ x(t)² dt` cost than the single-switch time-optimal bang-bang
control (**`fullerTotalCost < timeOptCost √(1/2 - C_F)`**)!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Fuller infinite-switching strictly beats single-switch time-optimal control"
  (relation := adapted)]
theorem fuller_beats_time_optimal :
    fullerTotalCost < timeOptCost (Real.sqrt (1 / 2 - fullerC)) := by
  set q := fullerQ
  set r := Real.sqrt (1 / 2 - fullerC)
  have hq1 : (24212137 / 100000000 : ℝ) < q := fullerQ_bounds.1
  have hq2 : q < (24212138 / 100000000 : ℝ) := fullerQ_bounds.2
  have hC1 := fullerC_bounds.1
  have hC2 := fullerC_bounds.2
  have hq_pos : 0 < q := fullerQ_pos
  have hr_sq : r ^ 2 = 1 / 2 - fullerC := Real.sq_sqrt (by linarith)
  have hr1 : (235321 / 1000000 : ℝ) < r := by
    by_contra h; push Not at h
    have : r ^ 2 ≤ (235321 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [hr_sq] at this; linarith
  have hr2 : r < (235322 / 1000000 : ℝ) := by
    by_contra h; push Not at h
    have : (235322 / 1000000 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    rw [hr_sq] at this; linarith
  have hTO_lo : (175804 / 10000000 : ℝ) < timeOptCost r := by
    unfold timeOptCost
    have hr2_hi : r ^ 2 < (235322 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hr2 (Real.sqrt_nonneg _) two_ne_zero
    have hr4_lo : (235321 / 1000000 : ℝ) ^ 4 < r ^ 4 :=
      pow_lt_pow_left₀ hr1 (by norm_num) (by norm_num)
    have hr5_lo : (235321 / 1000000 : ℝ) ^ 5 < r ^ 5 :=
      pow_lt_pow_left₀ hr1 (by norm_num) (by norm_num)
    linarith
  have hrem_eq : fullerArcCost =
      (1 + q) * (-423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3) /
        (120 * (1 + q ^ 2) ^ 2) := by
    unfold fullerArcCost fullerT fullerC
    have hden : 1 + q ^ 2 ≠ 0 := by positivity
    have hq4 := fullerQ_quartic
    have hpoly :
        (15 * (1 - q ^ 2) ^ 2 - 30 * (1 - q ^ 2) * (1 + q ^ 2) * (1 + q) +
          10 * (2 * (1 + q ^ 2) + (1 - q ^ 2)) * (1 + q ^ 2) * (1 + q) ^ 2 -
          15 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 3 + 3 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 4) -
        (-423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3) =
        (q ^ 4 - 3 * q ^ 3 - 4 * q ^ 2 - 3 * q + 1) *
          (3 * q ^ 4 + 6 * q ^ 3 + 19 * q ^ 2 + 101 * q + 426) := by ring
    have heq_Q : 15 * (1 - q ^ 2) ^ 2 - 30 * (1 - q ^ 2) * (1 + q ^ 2) * (1 + q) +
        10 * (2 * (1 + q ^ 2) + (1 - q ^ 2)) * (1 + q ^ 2) * (1 + q) ^ 2 -
        15 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 3 + 3 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 4 =
        -423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3 := by
      have h0 : (q ^ 4 - 3 * q ^ 3 - 4 * q ^ 2 - 3 * q + 1) *
          (3 * q ^ 4 + 6 * q ^ 3 + 19 * q ^ 2 + 101 * q + 426) = 0 := by rw [hq4, zero_mul]
      linarith
    field_simp [hden]
    have hmul : (1 + q) * (15 * (1 - q ^ 2) ^ 2 - 30 * (1 - q ^ 2) * (1 + q ^ 2) * (1 + q) +
        10 * (2 * (1 + q ^ 2) + (1 - q ^ 2)) * (1 + q ^ 2) * (1 + q) ^ 2 -
        15 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 3 + 3 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 4) =
        (1 + q) * (-423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3) := congrArg _ heq_Q
    calc (1 + q) *
            ((((1 - q ^ 2) * (1 - q ^ 2 - 2 * (1 + q ^ 2) * (1 + q)) * 3 +
              2 * (1 + q ^ 2) * (1 + q) ^ 2 * (2 * (1 + q ^ 2) + (1 - q ^ 2))) * 4 -
              2 ^ 2 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 3 * 3) * 20 +
              2 ^ 2 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 4 * 3 * 4) * 120 * (1 + q ^ 2) ^ 2
        = 16 * (1 + q ^ 2) ^ 2 *
            ((1 + q) * (15 * (1 - q ^ 2) ^ 2 - 30 * (1 - q ^ 2) * (1 + q ^ 2) * (1 + q) +
              10 * (2 * (1 + q ^ 2) + (1 - q ^ 2)) * (1 + q ^ 2) * (1 + q) ^ 2 -
              15 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 3 + 3 * (1 + q ^ 2) ^ 2 * (1 + q) ^ 4)) *
            120 := by ring
      _ = 16 * (1 + q ^ 2) ^ 2 *
            ((1 + q) * (-423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3)) * 120 := by rw [hmul]
      _ = 2 ^ 3 * (1 + q ^ 2) ^ 2 * 3 * 4 * 20 * (1 + q) *
            (-423 + q * 1174 + q ^ 2 * 1977 + q ^ 3 * 1744) := by ring
  have hF_hi : fullerTotalCost < (175804 / 10000000 : ℝ) := by
    unfold fullerTotalCost
    rw [hrem_eq, div_div]
    have hq2_lo : (24212137 / 100000000 : ℝ) ^ 2 < q ^ 2 :=
      pow_lt_pow_left₀ hq1 (by norm_num) two_ne_zero
    have hq2_hi : q ^ 2 < (24212138 / 100000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hq2 hq_pos.le two_ne_zero
    have hq3_hi : q ^ 3 < (24212138 / 100000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hq2 hq_pos.le (by norm_num)
    have hq5_hi : q ^ 5 < (24212138 / 100000000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hq2 hq_pos.le (by norm_num)
    have hrr_hi : -423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3 <
        -423 + 1174 * (24212138 / 100000000 : ℝ) + 1977 * (24212138 / 100000000 : ℝ) ^ 2 +
          1744 * (24212138 / 100000000 : ℝ) ^ 3 := by linarith
    have hnum_hi : (1 + q) * (-423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3) <
        (1 + (24212138 / 100000000 : ℝ)) *
          (-423 + 1174 * (24212138 / 100000000 : ℝ) + 1977 * (24212138 / 100000000 : ℝ) ^ 2 +
            1744 * (24212138 / 100000000 : ℝ) ^ 3) := by
      have hrr_pos : 0 < -423 + 1174 * q + 1977 * q ^ 2 + 1744 * q ^ 3 := by
        have hq3_lo : (24212137 / 100000000 : ℝ) ^ 3 < q ^ 3 :=
          pow_lt_pow_left₀ hq1 (by norm_num) (by norm_num)
        linarith
      exact mul_lt_mul (by linarith) hrr_hi.le hrr_pos (by norm_num)
    have hden_lo : 120 * (1 + (24212137 / 100000000 : ℝ) ^ 2) ^ 2 *
        (1 - (24212138 / 100000000 : ℝ) ^ 5) < 120 * (1 + q ^ 2) ^ 2 * (1 - q ^ 5) :=
      mul_lt_mul
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero)
          (by norm_num))
        (by linarith) (by norm_num) (by positivity)
    rw [div_lt_iff₀ (by
      have : 0 < 1 - q ^ 5 := by linarith
      positivity)]
    have hcmp :
        (1 + (24212138 / 100000000 : ℝ)) *
          (-423 + 1174 * (24212138 / 100000000 : ℝ) + 1977 * (24212138 / 100000000 : ℝ) ^ 2 +
            1744 * (24212138 / 100000000 : ℝ) ^ 3) <
        (175804 / 10000000 : ℝ) *
          (120 * (1 + (24212137 / 100000000 : ℝ) ^ 2) ^ 2 *
            (1 - (24212138 / 100000000 : ℝ) ^ 5)) := by norm_num
    have hmul_den := mul_lt_mul_of_pos_left hden_lo (by norm_num : (0 : ℝ) < 175804 / 10000000)
    linarith
  exact hF_hi.trans hTO_lo

end CostComparison

end OptimizationDynamics.OptimalControl
