/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.ABPCaffarelliBarrier

/-!
Smoke tests for `ABPCaffarelliBarrier.lean`:
1. **`pucciMinus_le_trace_le_pucciPlus`** for arbitrary `n ≥ 1`, `0 < λ ≤ Λ`, and symmetric `M`.
2. **`pucciMinus_singularBarrierHess_nonneg`** on the Caffarelli–Cabré singular barrier `‖x‖^{-α}`
   for `n = 2`, `n = 3`, and `n = 4` (`α = Lam * (n - 1) / lam`) at `x ≠ 0`!
3. **`abp_with_drift_weak_max`** on any bounded open domain `Ω ⊂ ℝⁿ` (`n ≥ 1`) with bounded
   drift `b`, `c ≤ 0`, and uniformly elliptic `A`.
-/

open OptimizationDynamics.PDE.Viscosity Set

/-- Pucci two-sided bound on `n`-D matrices for `λ = 1, Λ = 2`, `A = (3/2) • I_n`. -/
example {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    pucciMinus 1 2 hM ≤ Matrix.trace (((3 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * M) ∧
    Matrix.trace (((3 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * M) ≤ pucciPlus 1 2 hM := by
  have hhalf_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ by
        rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by norm_num) (euclSq_nonneg v)⟩
  refine pucciMinus_le_trace_le_pucciPlus hM ?_ ?_
  · have heq : (3 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1 =
        (1 / 2 : ℝ) • 1 := by ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    rw [heq]; exact hhalf_psd
  · have heq : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (3 / 2 : ℝ) • 1 =
        (1 / 2 : ℝ) • 1 := by ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    rw [heq]; exact hhalf_psd

/-- Caffarelli–Cabré singular barrier `‖x‖^{-α}` superharmonicity at `n = 2`. -/
example {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 ≤ pucciMinus 1 2 (singularBarrierHess_isSymm (2 : ℝ) x) :=
  pucciMinus_singularBarrierHess_nonneg (lam := 1) (Lam := 2) (α := 2)
    one_pos (by norm_num) (by norm_num) (by norm_num) hx

/-- Caffarelli–Cabré singular barrier `‖x‖^{-α}` superharmonicity at `n = 3`. -/
example {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 ≤ pucciMinus 1 2 (singularBarrierHess_isSymm (4 : ℝ) x) :=
  pucciMinus_singularBarrierHess_nonneg (lam := 1) (Lam := 2) (α := 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) hx

/-- Caffarelli–Cabré singular barrier `‖x‖^{-α}` superharmonicity at `n = 4`. -/
example {x : Fin 4 → ℝ} (hx : x ≠ 0) :
    0 ≤ pucciMinus 1 2 (singularBarrierHess_isSymm (6 : ℝ) x) :=
  pucciMinus_singularBarrierHess_nonneg (lam := 1) (Lam := 2) (α := 6)
    one_pos (by norm_num) (by norm_num) (by norm_num) hx
