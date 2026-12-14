/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.ZeroSum
public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Game.Bilinear
import OptimizationDynamics.Game.MixedExtension

/-!
# Continuous fictitious play in zero-sum games

The best-response inclusion uses the pure-action value envelopes of the
matrix game. An absolutely continuous curve has velocity given by mixed
best responses minus the current profile almost everywhere.
-/

@[expose] public section

open Set Finset Filter Topology MeasureTheory Matrix

namespace OptimizationDynamics.Game

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Expected loss of each pure row against the column mixture. -/
noncomputable def matrixRowLosses (M : Matrix I J ℝ) : (J → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j, M i j • ContinuousLinearMap.proj j

/-- Expected loss against each pure column under the row mixture. -/
noncomputable def matrixColumnLosses (M : Matrix I J ℝ) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ∑ i, M i j • ContinuousLinearMap.proj i

omit [Fintype I] in
private theorem matrixRowLosses_apply (M : Matrix I J ℝ) (y : J → ℝ) (i : I) :
    matrixRowLosses M y i = ∑ j, M i j * y j := by
  simp [matrixRowLosses, smul_eq_mul]

omit [Fintype J] in
private theorem matrixColumnLosses_apply (M : Matrix I J ℝ) (x : I → ℝ) (j : J) :
    matrixColumnLosses M x j = ∑ i, M i j * x i := by
  simp [matrixColumnLosses, smul_eq_mul]

/-- The two sums for the matrix loss agree after exchanging the order of summation. -/
theorem sum_mul_matrixLosses (M : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    (∑ i, x i * matrixRowLosses M y i) = ∑ j, y j * matrixColumnLosses M x j := by
  simp only [matrixRowLosses_apply, matrixColumnLosses_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

private theorem matrixLoss_eq_rowPair (M : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    x ⬝ᵥ M *ᵥ y = ∑ i, x i * matrixRowLosses M y i := by
  simp only [Matrix.mulVec, dotProduct, matrixRowLosses_apply]

variable [Nonempty I] [Nonempty J]

/-- The upper value envelope, where the column player maximizes the loss. -/
noncomputable def matrixGameUpperValue (M : Matrix I J ℝ) (x : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty (matrixColumnLosses M x)

/-- The lower value envelope, where the row player minimizes the loss. -/
noncomputable def matrixGameLowerValue (M : Matrix I J ℝ) (y : J → ℝ) : ℝ :=
  -(univ.sup' univ_nonempty (fun i ↦ -matrixRowLosses M y i))

omit [Nonempty I] in
/-- The upper value envelope bounds the loss against every mixed column. -/
theorem matrixLoss_le_upperValue (M : Matrix I J ℝ) (x : I → ℝ) {v : J → ℝ}
    (hv : v ∈ simplex J) : x ⬝ᵥ M *ᵥ v ≤ matrixGameUpperValue M x := by
  rw [matrixLoss_eq_rowPair, sum_mul_matrixLosses]
  calc
    _ ≤ ∑ j, v j * matrixGameUpperValue M x := sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (le_sup' (matrixColumnLosses M x) (mem_univ j)) (hv.1 j)
    _ = _ := by rw [← sum_mul, hv.2, one_mul]

omit [Nonempty J] in
/-- The lower value envelope bounds the loss below against every mixed row. -/
theorem matrixLowerValue_le_loss (M : Matrix I J ℝ) (y : J → ℝ) {u : I → ℝ}
    (hu : u ∈ simplex I) : matrixGameLowerValue M y ≤ u ⬝ᵥ M *ᵥ y := by
  rw [matrixLoss_eq_rowPair]
  calc
    _ = ∑ i, u i * matrixGameLowerValue M y := by rw [← sum_mul, hu.2, one_mul]
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (neg_le.mp (le_sup' (fun k ↦ -matrixRowLosses M y k) (mem_univ i))) (hu.1 i)

/-- The upper and lower value envelopes give the mixed-strategy duality gap
for the same matrix game used in the minimax theorem. -/
theorem dualityGap_matrix_eq (M : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) x y =
      matrixGameUpperValue M x - matrixGameLowerValue M y := by
  classical
  have hUpper : IsGreatest ((fun v ↦ x ⬝ᵥ M *ᵥ v) '' simplex J) (matrixGameUpperValue M x) := by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (matrixColumnLosses M x)
    refine ⟨⟨Pi.single j 1, single_mem_simplex j, ?_⟩, ?_⟩
    · change x ⬝ᵥ M *ᵥ Pi.single j 1 = _
      rw [dotProduct_mulVec_single, matrixGameUpperValue, hj, matrixColumnLosses_apply]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rintro _ ⟨v, hv, rfl⟩
      exact matrixLoss_le_upperValue M x hv
  have hLower : IsLeast ((fun u ↦ u ⬝ᵥ M *ᵥ y) '' simplex I) (matrixGameLowerValue M y) := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ -matrixRowLosses M y i)
    refine ⟨⟨Pi.single i 1, single_mem_simplex i, ?_⟩, ?_⟩
    · change Pi.single i 1 ⬝ᵥ M *ᵥ y = _
      rw [matrixLoss_eq_rowPair, matrixGameLowerValue, hi, neg_neg]
      simp [Pi.single_apply]
    · rintro _ ⟨u, hu, rfl⟩
      exact matrixLowerValue_le_loss M y hu
  rw [dualityGap, hUpper.csSup_eq, hLower.csInf_eq]

private theorem lipschitzWith_sup'_univ {K : Type*} [Fintype K] [Nonempty K] :
    LipschitzWith 1 (fun z : K → ℝ ↦ univ.sup' univ_nonempty z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, abs_le]
  have h (x y : K → ℝ) :
      univ.sup' univ_nonempty x - univ.sup' univ_nonempty y ≤ dist x y := by
    rw [sub_le_iff_le_add']
    apply sup'_le
    intro i hi
    have hh := norm_le_pi_norm (x - y) i
    rw [Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hh
    linarith only [le_sup' y hi, le_abs_self (x i - y i), hh]
  exact ⟨by linarith only [h y x, dist_comm x y], h x y⟩

omit [Nonempty I] in
/-- The upper value envelope is Lipschitz with the norm of the column-loss map. -/
theorem matrixGameUpperValue_lipschitz (M : Matrix I J ℝ) :
    LipschitzWith (1 * ‖matrixColumnLosses M‖₊) (matrixGameUpperValue M) :=
  lipschitzWith_sup'_univ.comp (matrixColumnLosses M).lipschitzWith

omit [Nonempty J] in
/-- The lower value envelope is Lipschitz with the norm of the row-loss map. -/
theorem matrixGameLowerValue_lipschitz (M : Matrix I J ℝ) :
    LipschitzWith (1 * ‖(-matrixRowLosses M)‖₊) (matrixGameLowerValue M) :=
  (lipschitzWith_sup'_univ.comp (-matrixRowLosses M).lipschitzWith).neg

/-- An absolutely continuous solution of the zero-sum best-response
inclusion. The derivative uses any mixtures supported on optimal actions,
so the definition includes arbitrary selections at ties. -/
structure IsZeroSumBestResponseSolution (M : Matrix I J ℝ)
    (x : ℝ → I → ℝ) (y : ℝ → J → ℝ) : Prop where
  feasible : ∀ t, 0 ≤ t → x t ∈ simplex I ∧ y t ∈ simplex J
  absolutelyContinuous : ∀ t, 0 ≤ t →
    AbsolutelyContinuousOnInterval x 0 t ∧ AbsolutelyContinuousOnInterval y 0 t
  velocity : ∀ᵐ t : ℝ, 0 ≤ t → ∃ a b, a ∈ simplex I ∧ b ∈ simplex J ∧
    HasDerivAt x (a - x t) t ∧ HasDerivAt y (b - y t) t ∧
    (∀ i, 0 < a i → matrixRowLosses M (y t) i = matrixGameLowerValue M (y t)) ∧
    (∀ j, 0 < b j → matrixColumnLosses M (x t) j = matrixGameUpperValue M (x t))

end OptimizationDynamics.Game
