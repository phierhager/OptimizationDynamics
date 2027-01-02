/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.WeakKAMExistence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Smoke tests for Fathi's Weak KAM existence theorem and the Mañé–CIP critical-value formula:
1. Non-trivial periodic potential kernel `h(y, x) = cos(2π x) - cos(2π y) + c₀`:
   proves `IsPeriodicActionKernel h (2π)`, exact Mañé constant `maneConst h = -c₀`,
   and verifies Fathi's Weak KAM existence + backward calibrated curve!
2. Mechanical pendulum `V(x) = 1 - cos(2π x)`: verifies exact Mañé–CIP critical value `c = 2`.
-/

open OptimizationDynamics.PDE.HamiltonJacobi Set

/-- Coboundary periodic kernel `h(y, x) = cos(2π x) - cos(2π y) + c₀`:
satisfies `IsPeriodicActionKernel h (2π)`, has exact `maneConst h = -c₀`, and admits a
periodic Weak KAM solution with a backward calibrated orbit from every point. -/
example (c₀ : ℝ) :
    let h : ℝ → ℝ → ℝ := fun y x ↦ Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) + c₀
    IsPeriodicActionKernel h (2 * Real.pi) ∧
    maneConst h = -c₀ ∧
    (∃ u : ℝ → ℝ, IsPeriodic1 u ∧
      (∀ x : ℝ, laxOleinikPer h u x + (-c₀) = u x)) := by
  intro h
  have hK_nn : 0 ≤ 2 * Real.pi := by positivity
  have hcos_per : ∀ x : ℝ, Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
    intro x
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi _
  have hker : IsPeriodicActionKernel h (2 * Real.pi) := by
    refine ⟨hK_nn, ?_, ?_, ?_, ?_⟩
    · dsimp [h, Function.uncurry]; fun_prop
    · intro y x; dsimp [h]; rw [hcos_per y]
    · intro y x; dsimp [h]; rw [hcos_per x]
    · intro y x₁ x₂
      dsimp [h]
      have hsub : Real.cos (2 * Real.pi * x₁) - Real.cos (2 * Real.pi * y) + c₀ -
          (Real.cos (2 * Real.pi * x₂) - Real.cos (2 * Real.pi * y) + c₀) =
          Real.cos (2 * Real.pi * x₁) - Real.cos (2 * Real.pi * x₂) := by ring
      rw [hsub]
      calc |Real.cos (2 * Real.pi * x₁) - Real.cos (2 * Real.pi * x₂)|
          ≤ |2 * Real.pi * x₁ - 2 * Real.pi * x₂| := by
            have := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * x₁) (2 * Real.pi * x₂)
            simpa [Real.dist_eq] using this
        _ = 2 * Real.pi * |x₁ - x₂| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hK_nn]
  -- Exact formula for the `n`-step iterate: `T_h^n 0 x = cos(2π x) - 1 + n * c₀`!
  have hiter : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      laxOleinikIter h n 0 x = Real.cos (2 * Real.pi * x) - 1 + (n : ℝ) * c₀ := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      intro x
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · -- `n = 1`: `min_{y ∈ [0,1]} (-cos(2π y)) = -1` (attained at `y = 0`).
        simp only [Nat.cast_one, zero_add, one_mul]
        change laxOleinikPer h 0 x = Real.cos (2 * Real.pi * x) - 1 + c₀
        obtain ⟨y, _, hy_eq⟩ := laxOleinikPer_exists_min hker (u := 0) continuous_const x
        rw [hy_eq]
        have hbdd : BddBelow (range fun z : Icc (0 : ℝ) 1 ↦ h z.1 x + (0 : ℝ → ℝ) z.1) :=
          ⟨Real.cos (2 * Real.pi * x) - 1 + c₀, by
            rintro _ ⟨z, rfl⟩
            change Real.cos (2 * Real.pi * x) - 1 + c₀ ≤
              Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * z.1) + c₀ + 0
            linarith [Real.cos_le_one (2 * Real.pi * z.1)]⟩
        apply le_antisymm
        · have h0 := ciInf_le hbdd ⟨0, left_mem_Icc.mpr zero_le_one⟩
          change laxOleinikPer h 0 x ≤ _ at h0
          rw [hy_eq] at h0
          simpa [h] using h0
        · dsimp [h]; linarith [Real.cos_le_one (2 * Real.pi * y)]
      · -- `n = k + 1`: `cos(2π y)` cancels identically!
        have hprev : laxOleinikIter h k 0 =
            fun y ↦ Real.cos (2 * Real.pi * y) - 1 + (k : ℝ) * c₀ := funext (ih hkpos)
        change laxOleinikPer h (laxOleinikIter h k 0) x = _
        rw [hprev]
        have hc_prev : Continuous (fun y : ℝ ↦ Real.cos (2 * Real.pi * y) - 1 + (k : ℝ) * c₀) := by
          fun_prop
        obtain ⟨y, _, hy_eq⟩ := laxOleinikPer_exists_min hker hc_prev x
        rw [hy_eq]
        dsimp [h]; push_cast; ring
  have hmc : maneConst h = -c₀ := by
    have huniq := (fathi_mane_constant_exists hker).2 (-c₀) fun n hn x ↦ by
      rw [hiter n hn x]
      have : Real.cos (2 * Real.pi * x) - 1 + (n : ℝ) * c₀ + -c₀ * (n : ℝ) =
          Real.cos (2 * Real.pi * x) - 1 := by ring
      rw [this, abs_le]
      constructor
      · linarith [Real.neg_one_le_cos (2 * Real.pi * x), Real.pi_gt_three]
      · linarith [Real.cos_le_one (2 * Real.pi * x), Real.pi_gt_three]
    exact huniq.symm
  obtain ⟨u, hper, _, _, hsol⟩ := fathi_weakKAM_existence hker
  exact ⟨hker, hmc, u, hper, by simpa [hmc] using hsol⟩

/-- **Mechanical pendulum `V(x) = 1 - cos(2π x)`:** exact Mañé–CIP critical value equals `2`. -/
example :
    (⨆ x : Icc (0 : ℝ) 1, (1 - Real.cos (2 * Real.pi * x.1))) = 2 := by
  have hle : ∀ x : Icc (0 : ℝ) 1, 1 - Real.cos (2 * Real.pi * x.1) ≤ 2 := fun x ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * x.1)]
  apply le_antisymm (ciSup_le hle)
  have hbdd : BddAbove (range fun x : Icc (0 : ℝ) 1 ↦ 1 - Real.cos (2 * Real.pi * x.1)) :=
    ⟨2, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  have := le_ciSup hbdd ⟨1 / 2, by norm_num⟩
  have hval : 1 - Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = 2 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
  rwa [hval] at this
