/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.SewingLemma

/-!
Smoke tests for the Gubinelli–Feyel–de La Pradelle Sewing Lemma and Young integration:
exact identification `∫_s^t id d(id) = (t² - s²) / 2` and explicit Young–Loève estimate.
-/

open OptimizationDynamics.Foundations.Analysis Set

/-- **Exact Young integral of `t` against `dt`:** `sewingGerm (youngGerm id id) s t = (t² - s²)/2`,
proved by applying uniqueness in `sewing_lemma` against the exact additive antiderivative. -/
example {a b s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    sewingGerm (youngGerm (fun x : ℝ ↦ x) (fun x : ℝ ↦ x)) s t = (t ^ 2 - s ^ 2) / 2 := by
  have hy := young_integral_exists_unique (E := ℝ)
    (Y := fun x : ℝ ↦ x) (X := fun x : ℝ ↦ x)
    (a := a) (b := b) (α := 1) (β := 1) (C_Y := 1) (C_X := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x y _ hxy _ ↦ by simp [abs_of_nonneg (sub_nonneg.mpr hxy)])
    (fun x y _ hxy _ ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)])
  obtain ⟨I, _, huniq⟩ := sewing_lemma hy.1
  let J : ℝ → ℝ → ℝ := fun x y ↦ if a ≤ x ∧ x ≤ y ∧ y ≤ b then (y ^ 2 - x ^ 2) / 2 else 0
  have hJ_eq : J = I := huniq J ⟨
    fun x hx ↦ by simp [J, hx.1, hx.2],
    fun x u y hax hxu huy hyb ↦ by
      simp only [J, hax, hxu, huy, hax.trans hxu, huy.trans hyb, hxu.trans huy, hyb, and_self,
        ite_true]
      ring,
    fun x y hax hxy hyb ↦ by
      simp only [J, hax, hxy, hyb, and_self, ite_true, youngGerm, smul_eq_mul, Real.norm_eq_abs]
      have halg : (y ^ 2 - x ^ 2) / 2 - x * (y - x) = (y - x) ^ 2 / 2 := by ring
      rw [halg, abs_of_nonneg (by positivity)]
      have hden : (1 : ℝ) - (2 : ℝ) ^ (1 - ((1 : ℝ) + 1)) = 1 / 2 := by norm_num
      have hpow : (y - x) ^ ((1 : ℝ) + 1) = (y - x) ^ 2 := by norm_cast
      rw [hden, hpow]
      nlinarith [sq_nonneg (y - x)],
    fun x y hnot ↦ by simp [J, hnot]⟩
  let I_wrap : ℝ → ℝ → ℝ := fun x y ↦
    if a ≤ x ∧ x ≤ y ∧ y ≤ b then
      sewingGerm (youngGerm (fun z : ℝ ↦ z) (fun z : ℝ ↦ z)) x y
    else 0
  have hI_eq : I_wrap = I :=
    huniq I_wrap ⟨
      fun x hx ↦ by simp [I_wrap, hx.1, hx.2, sewingGerm_self hy.1 hx.1 hx.2],
      fun x u y hax hxu huy hyb ↦ by
        simp only [I_wrap, hax, hxu, huy, hax.trans hxu, huy.trans hyb, hxu.trans huy, hyb,
          and_self, ite_true]
        exact hy.2.1 x u y hax hxu huy hyb,
      fun x y hax hxy hyb ↦ by
        simp only [I_wrap, hax, hxy, hyb, and_self, ite_true]
        exact hy.2.2 x y hax hxy hyb,
      fun x y hnot ↦ by simp [I_wrap, hnot]⟩
  have heq := congrFun (congrFun (hJ_eq.trans hI_eq.symm) s) t
  simp only [J, I_wrap, has, hst, htb, and_self, ite_true] at heq
  exact heq.symm

/-- Non-trivial Hölder exponent check (`α = β = 3/4`, `α + β = 3/2 > 1`) in a Banach space. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : ℝ → ℝ} {X : ℝ → E} {a b C_Y C_X : ℝ} (hCY : 0 ≤ C_Y) (hCX : 0 ≤ C_X)
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ C_Y * (t - s) ^ ((3 : ℝ) / 4))
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ C_X * (t - s) ^ ((3 : ℝ) / 4))
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖sewingGerm (youngGerm Y X) s t - Y s • (X t - X s)‖ ≤
      (C_Y * C_X / (1 - 2 ^ (1 - ((3 : ℝ) / 2)))) * (t - s) ^ ((3 : ℝ) / 2) := by
  have hy := young_integral_exists_unique (by norm_num : (1 : ℝ) < 3 / 4 + 3 / 4)
    (by norm_num) (by norm_num) hCY hCX hY hX
  have h := hy.2.2 s t has hst htb
  simpa [show (3 : ℝ) / 4 + 3 / 4 = 3 / 2 by norm_num] using h
