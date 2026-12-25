/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.RoughODE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Smoke tests for Gubinelli controlled rough paths and RDEs:
1. Exact **geometric linear RDE** `dY_t = a Y_t d𝐗_t` driven by ANY `γ`-Hölder scalar path `X`
   (`γ > 1/3`) with geometric area `𝕏_{s,t} = (X_t - X_s)² / 2`: proves that
   `Y(t) = Y₀ exp(a (X_t - X_{t₀}))` with Gubinelli derivative `Y'(t) = a Y(t)` is controlled
   and satisfies `Y(t) = Y₀ + ∫_{t₀}^t (a Y) d𝐗` identically via `sewing_lemma` uniqueness!
2. Zero vector-field instantiation of `rough_ode_fixed_point`.
-/

open OptimizationDynamics.Foundations.Analysis Set Filter Topology

/-- **Exact geometric linear RDE** `dY = a Y d𝐗` (`γ > 1/3`):
`Y(t) = Y₀ exp(a (X_t - X_{t₀}))` satisfies
`sewingGerm (stateRoughGerm (a Y) (a² Y) X 𝕏) t₀ t = Y t - Y₀`
for EVERY `γ`-Hölder path `X` with `γ > 1/3` and geometric area `𝕏_{s,t} = (X_t - X_s)² / 2`. -/
example {X : ℝ → ℝ} {a t₀ t₁ γ C_X Y₀ : ℝ} (hγ : 1 / 3 < γ) (hCX : 0 ≤ C_X)
    (hX : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → |X t - X s| ≤ C_X * (t - s) ^ γ)
    {t : ℝ} (ht0 : t₀ ≤ t) (ht1 : t ≤ t₁) :
    let 𝕏 : ℝ → ℝ → ℝ := fun u v ↦ (X v - X u) ^ 2 / 2
    let Y : ℝ → ℝ := fun u ↦ Y₀ * Real.exp (a * (X u - X t₀))
    let Z : ℝ → ℝ := fun u ↦ a * Y u
    let Z' : ℝ → ℝ := fun u ↦ a ^ 2 * Y u
    IsScalarRoughPath X 𝕏 t₀ t₁ γ C_X (C_X ^ 2 / 2) ∧
    sewingGerm (stateRoughGerm Z Z' X 𝕏) t₀ t = Y t - Y₀ := by
  intro 𝕏 Y Z Z'
  have hRP : IsScalarRoughPath X 𝕏 t₀ t₁ γ C_X (C_X ^ 2 / 2) := by
    refine ⟨hγ, hCX, by positivity, ?_, hX, ?_⟩
    · intro p q r _ _ _ _; simp only [𝕏]; ring
    · intro p q h1 h2 h3
      simp only [𝕏]
      rw [abs_of_nonneg (by positivity)]
      have hx := hX p q h1 h2 h3
      have hsq : (X q - X p) ^ 2 ≤ (C_X * (q - p) ^ γ) ^ 2 := by
        have h := sq_le_sq' (by linarith [abs_nonneg (X q - X p), hx]) hx
        simpa [sq_abs] using h
      have hpow : ((q - p) ^ γ) ^ 2 = (q - p) ^ (2 * γ) := by
        rw [← Real.rpow_natCast ((q - p) ^ γ) 2, ← Real.rpow_mul (sub_nonneg.mpr h2)]
        congr 1; ring
      have heq : (C_X * (q - p) ^ γ) ^ 2 = C_X ^ 2 * (q - p) ^ (2 * γ) := by rw [mul_pow, hpow]
      linarith
  -- Uniform bound on `|X u - X t₀|` and `|Y u|` over `[t₀, t₁]`.
  set M_X : ℝ := C_X * (t₁ - t₀) ^ γ
  have hM_Y_nn : 0 ≤ |Y₀| * Real.exp (|a| * M_X) := by positivity
  set M_Y : ℝ := |Y₀| * Real.exp (|a| * M_X)
  have hY_bd : ∀ u ∈ Icc t₀ t₁, |Y u| ≤ M_Y := by
    intro u hu
    simp only [Y, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    calc a * (X u - X t₀) ≤ |a * (X u - X t₀)| := le_abs_self _
      _ = |a| * |X u - X t₀| := abs_mul _ _
      _ ≤ |a| * M_X := mul_le_mul_of_nonneg_left
          ((hX t₀ u le_rfl hu.1 hu.2).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_nonneg.mpr hu.1) (by linarith [hu.2]) (by linarith)) hCX))
          (abs_nonneg _)
  -- Elementary global cubic Taylor bound: `|exp u - (1 + u + u² / 2)| ≤ 4 * exp |u| * |u|³`.
  have hexp3 : ∀ u : ℝ, |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ 4 * Real.exp |u| * |u| ^ 3 := by
    intro u
    by_cases hle : |u| ≤ 1
    · have hb := Real.exp_bound hle (n := 3) (by norm_num)
      have hsum : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum] at hb
      have hcoef : ((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * 3) ≤ 4 := by
        norm_num [Nat.factorial]
      have h1e : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
      calc |Real.exp u - (1 + u + u ^ 2 / 2)|
          ≤ |u| ^ 3 * (((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) := hb
        _ ≤ |u| ^ 3 * 4 := mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ 4 * Real.exp |u| * |u| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg u) 3]
    · push Not at hle
      have h1e : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
      have h1 : |Real.exp u| ≤ Real.exp |u| := by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (le_abs_self u)
      have h2 : |1 + u + u ^ 2 / 2| ≤ 1 + |u| + |u| ^ 2 / 2 := by
        have habs_sq : |u ^ 2 / 2| = |u| ^ 2 / 2 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2), sq_abs]
        have h1u : |1 + u| ≤ 1 + |u| := by
          have := abs_add_le (1 : ℝ) u; rwa [abs_one] at this
        calc |1 + u + u ^ 2 / 2| ≤ |1 + u| + |u ^ 2 / 2| := abs_add_le _ _
          _ ≤ (1 + |u|) + |u| ^ 2 / 2 := by rw [habs_sq]; linarith
      have hsq : |u| ^ 2 ≤ |u| ^ 3 := by nlinarith [sq_nonneg |u|]
      have hlin : |u| ≤ |u| ^ 3 := by nlinarith [sq_nonneg |u|]
      have hcub : 1 ≤ |u| ^ 3 := by nlinarith [sq_nonneg |u|]
      have h3 : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ Real.exp |u| + (1 + |u| + |u| ^ 2 / 2) :=
        (abs_sub _ _).trans (add_le_add h1 h2)
      nlinarith
  refine ⟨hRP, ?_⟩
  -- Prove `IsStateControlled X Z Z' t₀ t₁ γ ...` so `state_rough_integral_exists_unique` applies!
  have hY_lip : ∀ p q, t₀ ≤ p → p ≤ q → q ≤ t₁ →
      |Y q - Y p| ≤ M_Y * |a| * C_X * Real.exp (|a| * M_X) * (q - p) ^ γ := by
    intro p q hp hpq hq
    have hfac : Y q - Y p = Y p * (Real.exp (a * (X q - X p)) - 1) := by
      dsimp [Y]
      have hmul : Y₀ * Real.exp (a * (X p - X t₀)) * Real.exp (a * (X q - X p)) =
          Y₀ * Real.exp (a * (X q - X t₀)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
    rw [hfac, abs_mul]
    have hxp : |a * (X q - X p)| ≤ |a| * M_X := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hX p q hp hpq hq).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hpq) (by linarith) (by linarith)) hCX)) (abs_nonneg _)
    -- Mean value bound: `|exp u - 1| ≤ |u| * exp |u|`.
    have hexp1 : ∀ u : ℝ, |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
      intro u
      by_cases hu : 0 ≤ u
      · have hmv : Real.exp u - 1 ≤ u * Real.exp u := by
          have := Real.add_one_le_exp (-u)
          have hm := mul_le_mul_of_nonneg_right this (Real.exp_pos u).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
        exact hmv
      · push Not at hu
        have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
        rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu)), abs_of_neg hu]
        nlinarith [Real.one_le_exp (by linarith : 0 ≤ -u)]
    have hxb : |Real.exp (a * (X q - X p)) - 1| ≤
        |a| * C_X * (q - p) ^ γ * Real.exp (|a| * M_X) := by
      calc |Real.exp (a * (X q - X p)) - 1|
          ≤ |a * (X q - X p)| * Real.exp |a * (X q - X p)| := hexp1 _
        _ ≤ (|a| * (C_X * (q - p) ^ γ)) * Real.exp (|a| * M_X) :=
            mul_le_mul
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hX p q hp hpq hq) (abs_nonneg _))
              (Real.exp_le_exp.mpr hxp) (Real.exp_pos _).le (by positivity)
        _ = |a| * C_X * (q - p) ^ γ * Real.exp (|a| * M_X) := by ring
    exact (mul_le_mul (hY_bd p ⟨hp, hpq.trans hq⟩) hxb (abs_nonneg _) hM_Y_nn).trans_eq (by ring)
  set C_Y : ℝ := M_Y * |a| * C_X * Real.exp (|a| * M_X)
  have hCY_nn : 0 ≤ C_Y := by positivity
  -- Prove `dyadicSum (stateRoughGerm Z Z' X 𝕏) t₀ t n → Y t - Y₀` directly via `hexp3`!
  have hCtrl : IsStateControlled X Z Z' t₀ t₁ γ
      (4 * |a| * M_Y * Real.exp (|a| * M_X) * |a| ^ 2 * C_X ^ 2) (|a| ^ 2 * C_Y) := by
    refine ⟨by positivity, by positivity, ?_, ?_⟩
    · intro p q hp hpq hq
      have hfac : Z q - Z p - (X q - X p) • Z' p =
          a * Y p * (Real.exp (a * (X q - X p)) - (1 + a * (X q - X p))) := by
        dsimp [Z, Z', Y]
        have : Real.exp (a * (X q - X t₀)) =
            Real.exp (a * (X p - X t₀)) * Real.exp (a * (X q - X p)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [hfac, Real.norm_eq_abs, abs_mul, abs_mul]
      have hxp : |a * (X q - X p)| ≤ |a| * M_X := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hX p q hp hpq hq).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hpq) (by linarith) (by linarith)) hCX)) (abs_nonneg _)
      -- `|exp u - (1 + u)| ≤ 4 * exp |u| * |u|²`
      have hexp2 : ∀ u : ℝ, |Real.exp u - (1 + u)| ≤ 4 * Real.exp |u| * |u| ^ 2 := by
        intro u
        by_cases hu : |u| ≤ 1
        · have hb := Real.exp_bound hu (n := 2) (by norm_num)
          have hsum : ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ) = 1 + u := by
            simp [Finset.sum_range_succ, Nat.factorial]
          rw [hsum] at hb
          have hc : ((2 : ℕ).succ : ℝ) / ((Nat.factorial 2 : ℝ) * 2) ≤ 4 := by
            norm_num [Nat.factorial]
          have h1e : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
          calc |Real.exp u - (1 + u)| ≤ |u| ^ 2 * _ := hb
            _ ≤ |u| ^ 2 * 4 := mul_le_mul_of_nonneg_left hc (by positivity)
            _ ≤ 4 * Real.exp |u| * |u| ^ 2 := by nlinarith [sq_nonneg |u|]
        · push Not at hu
          have h1e : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
          have h1 : |Real.exp u| ≤ Real.exp |u| := by
            rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (le_abs_self u)
          have h2 : |1 + u| ≤ 1 + |u| := by
            have := abs_add_le (1 : ℝ) u; rwa [abs_one] at this
          have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
          have hlin : |u| ≤ |u| ^ 2 := by nlinarith
          have hone : 1 ≤ |u| ^ 2 := by nlinarith
          nlinarith
      have hxb := hexp2 (a * (X q - X p))
      have hsq : |a * (X q - X p)| ^ 2 ≤ |a| ^ 2 * C_X ^ 2 * (q - p) ^ (2 * γ) := by
        rw [abs_mul, mul_pow]
        have hx := hX p q hp hpq hq
        have hs : |X q - X p| ^ 2 ≤ (C_X * (q - p) ^ γ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        have hpow : ((q - p) ^ γ) ^ 2 = (q - p) ^ (2 * γ) := by
          rw [← Real.rpow_natCast ((q - p) ^ γ) 2, ← Real.rpow_mul (sub_nonneg.mpr hpq)]
          congr 1; ring
        have heq : (C_X * (q - p) ^ γ) ^ 2 = C_X ^ 2 * (q - p) ^ (2 * γ) := by rw [mul_pow, hpow]
        exact (mul_le_mul_of_nonneg_left (hs.trans_eq heq) (sq_nonneg _)).trans_eq (by ring)
      calc |a| * |Y p| * |Real.exp (a * (X q - X p)) - (1 + a * (X q - X p))|
          ≤ |a| * M_Y * (4 * Real.exp |a * (X q - X p)| * |a * (X q - X p)| ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hY_bd p ⟨hp, hpq.trans hq⟩) (abs_nonneg _))
              hxb (abs_nonneg _) (by positivity)
        _ ≤ |a| * M_Y * (4 * Real.exp (|a| * M_X) * (|a| ^ 2 * C_X ^ 2 * (q - p) ^ (2 * γ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxp) (by norm_num))
                hsq (by positivity) (by positivity))
              (by positivity)
        _ = 4 * |a| * M_Y * Real.exp (|a| * M_X) * |a| ^ 2 * C_X ^ 2 * (q - p) ^ (2 * γ) := by ring
    · intro p q hp hpq hq
      have heq : Z' q - Z' p = a ^ 2 * (Y q - Y p) := by dsimp [Z']; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg a)]
      rw [show |a| ^ 2 = a ^ 2 by rw [sq_abs]]
      exact (mul_le_mul_of_nonneg_left (hY_lip p q hp hpq hq) (sq_nonneg a)).trans_eq
        (by rw [show a ^ 2 = |a| ^ 2 by rw [sq_abs]]; ring)
  have hri := state_rough_integral_exists_unique hRP hCtrl
  -- Telescoping error of dyadic Riemann sums against `Y t - Y₀` is `O((t - t₀)/2^n)^{3γ - 1} → 0`!
  set K_e : ℝ := 4 * M_Y * Real.exp (|a| * M_X) * |a| ^ 3 * C_X ^ 3
  have hKe_nn : 0 ≤ K_e := by positivity
  have herr : ∀ n : ℕ, |Y t - Y₀ - dyadicSum (stateRoughGerm Z Z' X 𝕏) t₀ t n| ≤
      K_e * ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ - 1) * (t - t₀) := by
    intro n
    have htel : Y t - Y₀ = ∑ k ∈ Finset.range (2 ^ n),
        (Y (dyadicPt t₀ t n (k + 1)) - Y (dyadicPt t₀ t n k)) := by
      have h0 : Y t₀ = Y₀ := by simp [Y]
      have hs := Finset.sum_range_sub (fun k ↦ Y (dyadicPt t₀ t n k)) (2 ^ n)
      rw [dyadicPt_end, dyadicPt_zero, h0] at hs
      exact hs.symm
    rw [htel, dyadicSum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range (2 ^ n),
            (Y (dyadicPt t₀ t n (k + 1)) - Y (dyadicPt t₀ t n k) -
              stateRoughGerm Z Z' X 𝕏 (dyadicPt t₀ t n k) (dyadicPt t₀ t n (k + 1)))|
        ≤ ∑ k ∈ Finset.range (2 ^ n),
            |Y (dyadicPt t₀ t n (k + 1)) - Y (dyadicPt t₀ t n k) -
              stateRoughGerm Z Z' X 𝕏 (dyadicPt t₀ t n k) (dyadicPt t₀ t n (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (2 ^ n), K_e * ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          set p := dyadicPt t₀ t n k
          set q := dyadicPt t₀ t n (k + 1)
          have hpk : t₀ ≤ p := by
            have := dyadicPt_mono ht0 n (Nat.zero_le k); rwa [dyadicPt_zero] at this
          have hpq : p ≤ q := dyadicPt_mono ht0 n (by omega)
          have hqk : q ≤ t₁ :=
            ((dyadicPt_mono ht0 n (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans
              (by rw [dyadicPt_end])).trans ht1
          have hlen : q - p = (t - t₀) / (2 : ℝ) ^ n := dyadicPt_sub t₀ t n k
          have hfac : Y q - Y p - stateRoughGerm Z Z' X 𝕏 p q =
              Y p * (Real.exp (a * (X q - X p)) -
                (1 + a * (X q - X p) + (a * (X q - X p)) ^ 2 / 2)) := by
            dsimp [stateRoughGerm, Z, Z', 𝕏, Y]
            have : Real.exp (a * (X q - X t₀)) =
                Real.exp (a * (X p - X t₀)) * Real.exp (a * (X q - X p)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this]; ring
          rw [hfac, abs_mul]
          have hxp : |a * (X q - X p)| ≤ |a| * M_X := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hX p q hpk hpq hqk).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (sub_nonneg.mpr hpq) (by linarith) (by linarith)) hCX))
              (abs_nonneg _)
          have hcub : |a * (X q - X p)| ^ 3 ≤ |a| ^ 3 * C_X ^ 3 * (q - p) ^ (3 * γ) := by
            rw [abs_mul, mul_pow]
            have hx := hX p q hpk hpq hqk
            have hs : |X q - X p| ^ 3 ≤ (C_X * (q - p) ^ γ) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) hx 3
            have hpow : ((q - p) ^ γ) ^ 3 = (q - p) ^ (3 * γ) := by
              rw [← Real.rpow_natCast ((q - p) ^ γ) 3, ← Real.rpow_mul (sub_nonneg.mpr hpq)]
              congr 1; ring
            have heq : (C_X * (q - p) ^ γ) ^ 3 = C_X ^ 3 * (q - p) ^ (3 * γ) := by
              rw [mul_pow, hpow]
            exact (mul_le_mul_of_nonneg_left (hs.trans_eq heq) (by positivity)).trans_eq (by ring)
          rw [← hlen]
          calc |Y p| * |Real.exp (a * (X q - X p)) -
                  (1 + a * (X q - X p) + (a * (X q - X p)) ^ 2 / 2)|
              ≤ M_Y * (4 * Real.exp |a * (X q - X p)| * |a * (X q - X p)| ^ 3) :=
                mul_le_mul (hY_bd p ⟨hpk, hpq.trans hqk⟩) (hexp3 _) (abs_nonneg _) hM_Y_nn
            _ ≤ M_Y * (4 * Real.exp (|a| * M_X) * (|a| ^ 3 * C_X ^ 3 * (q - p) ^ (3 * γ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxp) (by norm_num))
                    hcub (by positivity) (by positivity)) hM_Y_nn
            _ = K_e * (q - p) ^ (3 * γ) := by dsimp [K_e]; ring
      _ = (2 : ℝ) ^ n * (K_e * ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ)) := by simp
      _ = K_e * ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ - 1) * (t - t₀) := by
          rcases eq_or_lt_of_le ht0 with rfl | hlt
          · simp [Real.zero_rpow (by linarith : 3 * γ ≠ 0)]
          · have hsp : 0 < (t - t₀) / (2 : ℝ) ^ n := div_pos (sub_pos.mpr hlt) (by positivity)
            have hsplit : ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ) =
                ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ - 1) * ((t - t₀) / (2 : ℝ) ^ n) := by
              conv_rhs => rhs; rw [← Real.rpow_one ((t - t₀) / (2 : ℝ) ^ n)]
              rw [← Real.rpow_add hsp]; congr 1; ring
            rw [hsplit]
            have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [hne]
  have ht0_lim : Tendsto (fun n : ℕ ↦ K_e * ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ - 1) * (t - t₀))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (t - t₀) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := t - t₀)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    have h1 : Tendsto (fun n : ℕ ↦ ((t - t₀) / (2 : ℝ) ^ n) ^ (3 * γ - 1)) atTop (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ (3 * γ - 1)) :=
        Real.continuous_rpow_const (by linarith : 0 ≤ 3 * γ - 1)
      simpa [Function.comp_def, Real.zero_rpow (by linarith : 3 * γ - 1 ≠ 0)] using
        (hc.tendsto 0).comp hdiv
    simpa using (h1.const_mul K_e).mul_const (t - t₀)
  have hc1 : Tendsto (fun n ↦ Y t - Y₀ - dyadicSum (stateRoughGerm Z Z' X 𝕏) t₀ t n)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using herr n) ht0_lim)
  have hc2 : Tendsto (fun n ↦ Y t - Y₀ - dyadicSum (stateRoughGerm Z Z' X 𝕏) t₀ t n)
      atTop (𝓝 (Y t - Y₀ - sewingGerm (stateRoughGerm Z Z' X 𝕏) t₀ t)) :=
    tendsto_const_nhds.sub (tendsto_dyadicSum_sewingGerm hri.1 le_rfl ht0 ht1)
  exact (sub_eq_zero.mp (tendsto_nhds_unique hc2 hc1)).symm

/-- Instantiation of `rough_ode_fixed_point` on the zero vector field `σ = 0`. -/
example (X : ℝ → ℝ) (𝕏 : ℝ → ℝ → ℝ) (t₀ t₁ γ C_X C_𝕏 Y₀ : ℝ)
    (ht : t₀ ≤ t₁) (hRP : IsScalarRoughPath X 𝕏 t₀ t₁ γ C_X C_𝕏) :
    ∃! pair : (ℝ → ℝ) × (ℝ → ℝ),
      pair.1 t₀ = Y₀ ∧ pair.2 t₀ = 0 ∧
      IsStateControlled X pair.1 pair.2 t₀ t₁ γ 0 0 ∧
      (∀ t ∈ Icc t₀ t₁,
        pair.1 t = (roughPicard (fun _ ↦ 0) (fun _ ↦ 0) X 𝕏 t₀ Y₀ pair.1 pair.2).1 t) ∧
      (∀ t ∈ Icc t₀ t₁, pair.2 t = 0) ∧
      (∀ t ∉ Icc t₀ t₁, pair.1 t = Y₀ ∧ pair.2 t = 0) := by
  have hσ : HasC2VectorFieldBound (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ 0) 0 0 0 :=
    ⟨le_rfl, le_rfl, le_rfl, fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hzero : ∀ (Y Y' : ℝ → ℝ) (r : ℝ), t₀ ≤ r → r ≤ t₁ →
      sewingGerm (stateRoughGerm (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) X 𝕏) t₀ r = 0 := by
    intro _ _ r hr0 hr1
    have hbd : HasSewingBound (stateRoughGerm (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) X 𝕏)
        t₀ t₁ (3 * γ) 0 :=
      ⟨by linarith [hRP.hγ], le_rfl, fun _ _ _ _ _ _ _ ↦ by
        simp [seamDefect, stateRoughGerm]⟩
    have ht0 : ∀ n : ℕ,
        dyadicSum (stateRoughGerm (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) X 𝕏) t₀ r n = 0 :=
      fun n ↦ by simp [dyadicSum, stateRoughGerm]
    exact tendsto_nhds_unique
      ((tendsto_dyadicSum_sewingGerm hbd le_rfl hr0 hr1).congr ht0) tendsto_const_nhds
  exact rough_ode_fixed_point hσ ht le_rfl le_rfl hRP
    (fun Y Y' _ _ _ ↦ ⟨by simp [roughPicard, hzero Y Y' t₀ le_rfl ht], rfl,
      ⟨le_rfl, le_rfl,
        fun s t h1 h2 h3 ↦ by
          simp [roughPicard, hzero Y Y' s h1 (h2.trans h3), hzero Y Y' t (h1.trans h2) h3],
        fun _ _ _ _ _ ↦ by simp [roughPicard]⟩⟩)
    (fun {Y₁ Y₁' Y₂ Y₂' D} hD _ _ _ _ _ _ _ ↦
      ⟨by linarith, by linarith,
        fun s t h1 h2 h3 ↦ by
          dsimp [roughPicard]
          simp only [_root_.zero_apply, hzero Y₁ Y₁' t (h1.trans h2) h3,
            hzero Y₁ Y₁' s h1 (h2.trans h3), add_zero, sub_self, mul_zero, abs_zero]
          exact mul_nonneg (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr h2) _),
        fun _ _ _ h2 _ ↦ by
          dsimp [roughPicard]
          simp only [sub_self, abs_zero]
          exact mul_nonneg (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr h2) _)⟩)
