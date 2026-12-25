/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.SignatureAlgebra

/-!
Smoke tests for arbitrary-depth truncated tensor-algebra signatures:
1. **Depth `N = 3` unit-square loop** `[e₁, e₂, -e₁, -e₂]` in `ℝ²`:
   - projects via `toStep2` to the exact `RoughPathStability.pathSig2` signature,
   - level-0 entry equals `1`, level-1 displacement vanishes (`0`),
   - exact Green's-theorem Lévy signed area `+1` at level `2`!
2. **Exact depth-3 reversal cancellation:** `pathSigN γ * pathSigN (γ.reverse.map Neg.neg) = 1`!
3. **Exact `1 / 3!` cubic formula** for a single segment `segSigN v` at level `3`.
4. **Truncated `tExp` / `tLog` bijection** on a level-1 vector in `T^{(3)}(ℝ²)`.
-/

open OptimizationDynamics.Foundations.Analysis

/-- **Depth-3 unit-square loop in `ℝ²`:** exact `toStep2` bridge, level-1 cancellation `0`,
and Lévy signed area `+1`! -/
example :
    let e₁ : Fin 2 → ℝ := ![1, 0]
    let e₂ : Fin 2 → ℝ := ![0, 1]
    let sq : List (Fin 2 → ℝ) := [e₁, e₂, -e₁, -e₂]
    let S3 : TruncTensor 3 2 := pathSigN sq
    S3.c 0 emptyWord = 1 ∧
    (toStep2 (by norm_num : 2 ≤ 3) S3).2.1 = 0 ∧
    levyArea (toStep2 (by norm_num : 2 ≤ 3) S3) 0 1 = 1 := by
  intro e₁ e₂ sq S3
  have hbr : toStep2 (by norm_num : 2 ≤ 3) S3 = pathSig2 sq := toStep2_pathSigN (by norm_num) sq
  have h0 : S3.c 0 emptyWord = 1 := by
    have := congrArg Prod.fst hbr
    simpa [toStep2] using this.trans (pathSig2_shuffle sq).1
  rw [hbr]
  have h1 : (pathSig2 sq).2.1 = 0 := by
    funext i; fin_cases i <;>
      simp [sq, pathSig2, step2Mul, step2One, segSig2, e₁, e₂]
  have harea : levyArea (pathSig2 sq) 0 1 = 1 := by
    simp [sq, levyArea, pathSig2, step2Mul, step2One, segSig2, e₁, e₂]
  exact ⟨h0, h1, harea⟩

/-- **Exact depth-3 reversal inverse** on a non-commuting 2-segment path `[e₁, e₂]`. -/
example :
    let γ : List (Fin 2 → ℝ) := [![1, 0], ![0, 1]]
    pathSigN (N := 3) γ * pathSigN (N := 3) (γ.reverse.map Neg.neg) = 1 :=
  sigN_mul_reverse_neg _

/-- **Exact `1 / 3!` level-3 formula** for a single segment `v = ![2, 3]`:
`(segSigN v)_3(![0, 1, 0]) = (2 * 3 * 2) / 6 = 2`. -/
example :
    (segSigN (N := 3) (![2, 3] : Fin 2 → ℝ)).c ⟨3, by norm_num⟩ ![0, 1, 0] = 2 := by
  rw [segSigN_apply]
  change (1 / ((3 : ℕ).factorial : ℝ)) * ∏ i : Fin 3, ![2, 3] (![0, 1, 0] i) = 2
  rw [Fin.prod_univ_three]
  norm_num [Nat.factorial]

/-- **Exact truncated `tExp (tLog u) = 1 + u`** in `T^{(3)}(ℝ²)` for any level-1 vector. -/
example (v : Fin 2 → ℝ) :
    tExp (tLog (lift1 (N := 3) v)) = 1 + lift1 (N := 3) v :=
  tExp_tLog (lift1_isAugIdeal v)
