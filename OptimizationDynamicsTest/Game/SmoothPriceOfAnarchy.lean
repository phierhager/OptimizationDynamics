/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.SmoothPriceOfAnarchy

/-!
# Tests for Roughgarden `(λ, μ)`-Smoothness and Tight Congestion PoA

Concrete instantiations:
1. 3-player Christodoulou–Koutsoupias game achieves exact `PoA = 5 / 2` and forces
   `5 / 2 ≤ λ / (1 - μ)` for every `(λ, μ)`-smoothness certificate.
2. Pointwise `(5/3, 1/3)` smoothness verified on `(x, y) = (2, 1)` (tight!).
3. Pigou's network achieves exact `PoA = 4 / 3`, and degree-`1` generalized Pigou reproduces
   `x* = 1/2` and `OPT = 3/4`.
4. Degree-`2` nonatomic polynomial smoothness inequality verified.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Learning.SmoothPoA

open OptimizationDynamics.Game.Learning.SmoothPoA

/-- Exact `(5/3, 1/3)` tightness at `(x, y) = (2, 1)`: `1 * 3 = 3 = (5/3)*1 + (1/3)*4`. -/
theorem atomic_affine_tight_two_one :
    (1 : ℝ) * ((2 : ℝ) + 1) = (5 / 3 : ℝ) * (1 : ℝ) ^ 2 + (1 / 3 : ℝ) * (2 : ℝ) ^ 2 := by
  norm_num

/-- Exact Christodoulou–Koutsoupias `5/2` tightness and global optimality of `(5/3, 1/3)`. -/
theorem ck_triangle_summary :
    triangleAffineGame.socialCost ckNash / triangleAffineGame.socialCost ckOpt = 5 / 2 ∧
    (∀ lam mu : ℝ, IsLambdaMuSmooth triangleAffineGame lam mu → 5 / 2 ≤ lam / (1 - mu)) :=
  ⟨triangleAffineGame_poa_eq_five_halves.2.2.2,
   fun _ _ hs ↦ triangleAffineGame_smooth_ratio_ge_five_halves hs⟩

/-- Generalized Pigou at `d = 1` recovers exact Pigou `OPT = 3 / 4` and `4 / 3` ratio. -/
theorem genPigou_deg1_recovers_pigou :
    genPigouCost 1 (((1 : ℝ) + 1) ^ (-(1 : ℝ) / (1 : ℝ))) = 3 / 4 ∧
    pigouCost 1 / pigouCost (1 / 2) = 4 / 3 := by
  refine ⟨?_, pigou_exact_four_thirds.2.2.2⟩
  have h := (generalized_pigou_tight_anarchy_value (d := 1) le_rfl).2.2.2.1
  norm_num at h ⊢
  exact h

/-- Degree-2 nonatomic polynomial smoothness bound for all `x, y ≥ 0`. -/
theorem nonatomic_quadratic_smooth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * x ^ 2 ≤ y ^ 3 + (2 / (3 : ℝ) ^ (3 / 2 : ℝ)) * x ^ 3 := by
  have h := nonatomic_poly_smooth_ineq (d := 2) (by omega) hx hy
  have h1 : (2 : ℝ) + 1 = 3 := by norm_num
  have h2 : (1 : ℝ) + 1 / (2 : ℝ) = 3 / 2 := by norm_num
  simpa only [Nat.cast_ofNat, h1, h2] using h

end OptimizationDynamics.Test.Game.Learning.SmoothPoA
