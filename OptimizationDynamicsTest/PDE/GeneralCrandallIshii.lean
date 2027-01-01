/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.GeneralCrandallIshii
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Smoke tests for `GeneralCrandallIshii.lean`:
1. `crandall_ishii_general` (renamed from `crandall_ishii_theorem_general`) on a bounded,
   genuinely non-semiconvex AND non-`C¹` pair on `ℝ¹`.
2. `crandall_ishii_c2` on an **unbounded**, non-semiconvex pair `u(x) = -|x₀|`, `v(y) = |y₀|`
   with a **non-quadratic `C²` coupling** `φ(x, y) = (x₀ - y₀)² / 2 + (x₀ - y₀)⁴`.
3. `crandall_ishii_sums` for **`k = 3` unbounded non-semiconvex functions** with a coupled
   `C²` test function `φ(x, y, z) = (x - y)² + (y - z)² + (z - x)²`.
-/

open OptimizationDynamics.PDE.Viscosity

example :
    ∃ (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      memSuperjet2Closure (fun x : Fin 1 → ℝ ↦ max (-1) (-|x 0|)) 0 0 X ∧
      memSubjet2Closure (fun y : Fin 1 → ℝ ↦ min 1 |y 0|) 0 0 Y ∧
      (Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-((3 : ℝ) • 1))
          (-((3 : ℝ) • 1)) ((3 : ℝ) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (X + (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Y).PosSemidef ∧
      (Y - X).PosSemidef := by
  have hu_bd : ∀ x : Fin 1 → ℝ, |max (-1 : ℝ) (-|x 0|)| ≤ 1 := fun x ↦ by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (by linarith [abs_nonneg (x 0)])
  have hv_bd : ∀ y : Fin 1 → ℝ, |min (1 : ℝ) (|y 0|)| ≤ 1 := fun y ↦ by
    rw [abs_le]; constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min (by norm_num) (abs_nonneg _))
    · exact min_le_left _ _
  have hu_c : Continuous (fun x : Fin 1 → ℝ ↦ max (-1 : ℝ) (-|x 0|)) :=
    continuous_const.max (continuous_abs.comp (continuous_apply 0)).neg
  have hv_c : Continuous (fun y : Fin 1 → ℝ ↦ min (1 : ℝ) |y 0|) :=
    continuous_const.min (continuous_abs.comp (continuous_apply 0))
  have hmax : ∀ x y : Fin 1 → ℝ,
      max (-1 : ℝ) (-|x 0|) - min (1 : ℝ) |y 0| - (1 / 2 : ℝ) * euclSq (x - y) ≤
      max (-1 : ℝ) (-|(0 : Fin 1 → ℝ) 0|) - min (1 : ℝ) |(0 : Fin 1 → ℝ) 0| -
        (1 / 2 : ℝ) * euclSq ((0 : Fin 1 → ℝ) - 0) := fun x y ↦ by
    have h1 : max (-1 : ℝ) (-|x 0|) ≤ 0 := max_le (by norm_num) (by linarith [abs_nonneg (x 0)])
    have h2 : 0 ≤ min (1 : ℝ) |y 0| := le_min (by norm_num) (abs_nonneg _)
    have h0 : euclSq (0 : Fin 1 → ℝ) = 0 := by simp [euclSq]
    simp only [Pi.zero_apply, abs_zero, neg_zero, sub_self, h0, mul_zero,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    linarith [euclSq_nonneg (x - y)]
  obtain ⟨X, Y, h1, h2, h3, h4, h5, h6⟩ :=
    crandall_ishii_general (M := 1) (α := 1) (δ := 1)
      zero_le_one one_pos one_pos hu_bd hv_bd hu_c.upperSemicontinuous hv_c.lowerSemicontinuous hmax
  norm_num at h1 h2 h3 h4 h5 h6
  exact ⟨X, Y, h1, h2, by convert h3, by convert h4, by convert h5, h6⟩

example :
    let φ : (Fin (1 + 1) → ℝ) → ℝ := fun z ↦ (z 0 - z 1) ^ 2 / 2 + (z 0 - z 1) ^ 4
    let z₀ : Fin (1 + 1) → ℝ := 0
    let p : Fin (1 + 1) → ℝ := fun i ↦ fderiv ℝ φ z₀ (Pi.single i 1)
    let A : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) z₀ (Pi.single i 1) (Pi.single j 1)
    ∃ (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      let DXY := (Matrix.fromBlocks X 0 0 (-Y)).reindex finSumFinEquiv finSumFinEquiv
      memSuperjet2Closure (fun x : Fin 1 → ℝ ↦ -|x 0|) 0
        (fun j ↦ p (finSumFinEquiv (Sum.inl j))) X ∧
      memSubjet2Closure (fun y : Fin 1 → ℝ ↦ |y 0|) 0
        (fun j ↦ -p (finSumFinEquiv (Sum.inr j))) Y ∧
      (DXY + (1 + euclOpNorm A) • (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).PosSemidef ∧
      (A + A * A - DXY).PosSemidef := by
  intro φ z₀ p A
  have hu_c : Continuous (fun x : Fin 1 → ℝ ↦ -|x 0|) :=
    (continuous_abs.comp (continuous_apply 0)).neg
  have hv_c : Continuous (fun y : Fin 1 → ℝ ↦ |y 0|) :=
    continuous_abs.comp (continuous_apply 0)
  have hφ : ContDiffAt ℝ 2 φ (fun a ↦ Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)
      (finSumFinEquiv.symm a)) := by
    have hd : ContDiff ℝ 2 (fun z : Fin (1 + 1) → ℝ ↦ z 0 - z 1) :=
      (contDiff_apply ℝ ℝ (0 : Fin 2)).sub (contDiff_apply ℝ ℝ (1 : Fin 2))
    exact (((hd.pow 2).div_const 2).add (hd.pow 4)).contDiffAt
  have hmax : ∀ z ∈ Metric.closedBall
      (fun a ↦ Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm a)) 1,
      -|z (finSumFinEquiv (Sum.inl 0))| - |z (finSumFinEquiv (Sum.inr 0))| - φ z ≤
        -|(0 : Fin 1 → ℝ) 0| - |(0 : Fin 1 → ℝ) 0| -
          φ (fun a ↦ Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm a)) := by
    intro z _
    have hz0 : (fun a ↦ Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm a)) = 0 := by
      funext a; cases finSumFinEquiv.symm a <;> rfl
    rw [hz0]
    have hφ_nn : 0 ≤ φ z := by dsimp [φ]; positivity
    have hφ_0 : φ 0 = 0 := by simp [φ]
    rw [hφ_0]; simp only [Pi.zero_apply, abs_zero, neg_zero, sub_zero]
    linarith [abs_nonneg (z (finSumFinEquiv (Sum.inl 0))),
      abs_nonneg (z (finSumFinEquiv (Sum.inr 0)))]
  have hres := crandall_ishii_c2 (n := 1) (m := 1) (u := fun x ↦ -|x 0|) (v := fun y ↦ |y 0|)
    (φ := φ) (x₀ := 0) (y₀ := 0) (ε := 1) (r := 1) one_pos one_pos
    (hu_c.upperSemicontinuous.upperSemicontinuousOn _)
    (hv_c.lowerSemicontinuous.lowerSemicontinuousOn _) hφ hmax
  have hz0 : (fun a ↦ Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm a)) = z₀ := by
    funext a; cases finSumFinEquiv.symm a <;> rfl
  obtain ⟨X, Y, h1, h2, h3, h4⟩ := hres
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · simpa only [hz0, p] using h1
  · simpa only [hz0, p, Pi.neg_def] using h2
  · simpa only [hz0, A, div_one, one_smul] using h3
  · simpa only [hz0, A, div_one, one_smul] using h4

example :
    let N : Fin 3 → ℕ := fun _ ↦ 1
    let e : (Σ i : Fin 3, Fin (N i)) ≃ Fin 3 :=
      { toFun := fun s ↦ s.1
        invFun := fun i ↦ ⟨i, 0⟩
        left_inv := fun ⟨i, j⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by
          have hj : j.val < 1 := j.isLt
          change (0 : ℕ) = j.val; omega)))
        right_inv := fun _ ↦ rfl }
    let φ : (Fin 3 → ℝ) → ℝ := fun z ↦ (z 0 - z 1) ^ 2 + (z 1 - z 2) ^ 2 + (z 2 - z 0) ^ 2
    let p : Fin 3 → ℝ := fun i ↦ fderiv ℝ φ 0 (Pi.single i 1)
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) 0 (Pi.single i 1) (Pi.single j 1)
    ∃ X : ∀ i : Fin 3, Matrix (Fin (N i)) (Fin (N i)) ℝ,
      (∀ i : Fin 3, memSuperjet2Closure (fun x : Fin (N i) → ℝ ↦ -|x 0|)
        (blockGet e i 0) (blockGet e i p) (X i)) ∧
      (blockDiagMat e X + (1 + euclOpNorm A) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef ∧
      (A + A * A - blockDiagMat e X).PosSemidef := by
  intro N e φ p A
  have hu_usc : ∀ i : Fin 3, UpperSemicontinuousOn (fun x : Fin (N i) → ℝ ↦ -|x 0|)
      (Metric.closedBall (blockGet e i 0) 1) := fun i ↦
    ((continuous_abs.comp (continuous_apply (0 : Fin (N i)))).neg).upperSemicontinuous
      |>.upperSemicontinuousOn _
  have hφ : ContDiffAt ℝ 2 φ 0 := by
    have h0 : ContDiff ℝ 2 (fun z : Fin 3 → ℝ ↦ z 0) := contDiff_apply ℝ ℝ 0
    have h1 : ContDiff ℝ 2 (fun z : Fin 3 → ℝ ↦ z 1) := contDiff_apply ℝ ℝ 1
    have h2 : ContDiff ℝ 2 (fun z : Fin 3 → ℝ ↦ z 2) := contDiff_apply ℝ ℝ 2
    exact ((((h0.sub h1).pow 2).add ((h1.sub h2).pow 2)).add ((h2.sub h0).pow 2)).contDiffAt
  have hmax : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
      (∑ i : Fin 3, -|blockGet e i z 0|) - φ z ≤ (∑ i : Fin 3, -|blockGet e i 0 0|) - φ 0 := by
    intro z _
    have hφ_nn : 0 ≤ φ z := by dsimp [φ]; positivity
    have hφ_0 : φ 0 = 0 := by simp [φ]
    rw [hφ_0]; simp only [blockGet, Pi.zero_apply, abs_zero, neg_zero, Finset.sum_const_zero,
      sub_zero]
    have hs : ∑ i : Fin 3, -|z (e ⟨i, 0⟩)| ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ neg_nonpos.mpr (abs_nonneg _)
    linarith
  simpa [p, A, div_one, one_smul] using
    crandall_ishii_sums e (u := fun _ x ↦ -|x 0|) (φ := φ) (x₀ := 0) (ε := 1) (r := 1)
      one_pos one_pos hu_usc hφ hmax
