/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.SecondOrderElliptic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Compactness.Compact

/-!
# Crandall–Ishii Lemma, Sup-Convolution & Jensen's Maximum Principle on `ℝⁿ`

This module formalizes the analytic core of the Crandall–Ishii–Lions *User's Guide*
(Bull. AMS 27, 1992, §3 & Appendix) on `Fin n → ℝ`:

1. **Sup-convolution & inf-convolution regularization (CIL Lemma A.5):**
   - `supConv`, `infConv`, `le_supConv`, `infConv_le`.
   - **`supConv_attained`**: exact attainment inside `euclSq (x - y*) ≤ 4 * ε * M`
     for bounded upper-semicontinuous `u`.
   - **`supConv_isSemiconvex`**: `x ↦ supConv ε u x + (1 / (2 * ε)) * euclSq x` is convex on `univ`.
   - **`memSuperjet2_of_supConv_memSuperjet2`**: exact jet transfer — if
     `(p, X) ∈ J^{2,+} (supConv ε u) x` and `y*` attains `supConv ε u x`, then
     `p = (1 / ε) • (y* - x)`, `(p, X) ∈ J^{2,+} u y*`, and `(X + (1 / ε) • 1).PosSemidef`.
2. **Lipschitz null-set preservation via Hausdorff measure:**
   - **`volume_image_le_of_lipschitz`**: `volume (g '' s) ≤ K ^ n * volume s` on `Fin n → ℝ`.
   - **`volume_image_zero_of_lipschitz`**: every Lipschitz map preserves Lebesgue null sets.
3. **`C^{1,1}` Rademacher second-order Taylor jets a.e.:**
   - **`memJet2_of_fderiv_grad`**: at any differentiability point of `∇φ`, the symmetrized Jacobian
     `symmPart (clmToMatrix L)` belongs to `J^{2,+} φ(x) ∩ J^{2,-} φ(x)` (via MVT along rays).
4. **Jensen's Maximum-Principle Lemma for `C^{1,1}` functions (CIL Lemma A.3):**
   - **`jensen_lemma_c11`**: for any `C^{1,1}` function `φ` with strict local max at `x₀` on
     `closedBall x₀ r` and any `δ > 0`, there exists `x ∈ ball x₀ r` and symmetric `H ⪯ 0` with
     `‖g x‖ < δ` and `(g x, H) ∈ J^{2,+} φ(x) ∩ J^{2,-} φ(x)`.
5. **Crandall–Ishii Lemma for `C^{1,1}` functions (CIL Theorem 3.2) & `hCI` Discharge:**
   - **`crandall_ishii_lemma_c11`**: exact `2n × 2n` block inequality
     `fromBlocks X 0 0 (-Y) ⪯ fromBlocks (α • 1) (-(α • 1)) (-(α • 1)) (α • 1)` and
     `(Y - X).PosSemidef` for `(p, X) ∈ J̄^{2,+} u(x₀)`, `(p, Y) ∈ J̄^{2,-} v(y₀)`.
   - **`crandall_ishii_diagonal_c11`** & **`second_order_comparison_no_hCI`**: unconditionally
     discharges `hCI` in `second_order_comparison_principle` for `C^{1,1}` viscosity solutions.

## References

* [crandallishii1992], Theorem 3.2, Lemma A.3 (Jensen), and Lemma A.5 (sup-convolution).
* [evans2010], Chapter 10 (viscosity solutions and comparison principles).
-/

set_option linter.style.longFile 1600

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset MeasureTheory
open scoped BigOperators NNReal ENNReal

section Helpers

variable {n m : ℕ}

/-- Linear functional `v ↦ dotProduct g v` as a continuous linear map on `Fin n → ℝ`. -/
noncomputable def dotCLM (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dotProduct g v
      map_add' := fun u v ↦ dotProduct_add g u v
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }

/-- Symmetrized matrix `½ (M + Mᵀ)`. -/
noncomputable def symmPart (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem symmPart_isSymm (M : Matrix (Fin n) (Fin n) ℝ) : (symmPart M).IsSymm := by
  ext i j; simp [symmPart, Matrix.transpose_apply]; ring

theorem quadForm_symmPart (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (symmPart M) v = quadForm M v := by
  simp only [symmPart, quadForm, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  have ht : dotProduct v (Mᵀ.mulVec v) = dotProduct v (M.mulVec v) := by
    simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Matrix representing a continuous linear map `L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)`. -/
def clmToMatrix (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ L (Pi.single j 1) i

theorem clmToMatrix_mulVec (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) :
    (clmToMatrix L).mulVec v = L v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  funext i
  conv_rhs => rw [hv, map_sum]
  simp only [mulVec, dotProduct, clmToMatrix, Matrix.of_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem pi_norm_sq_le_euclSq (v : Fin m → ℝ) : ‖v‖ ^ 2 ≤ euclSq v := by
  by_cases hm : m = 0
  · subst hm; simp [euclSq, Subsingleton.elim v 0]
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m ↦ ‖v j‖₊)
    have hni : ‖v‖ = |v i| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi]
      simp [Real.norm_eq_abs]
    rw [hni, sq_abs]
    have hs := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
    unfold euclSq dotProduct; nlinarith

private theorem abs_dotProduct_le_card_mul_norm (a b : Fin m → ℝ) :
    |dotProduct a b| ≤ (Fintype.card (Fin m) : ℝ) * ‖a‖ * ‖b‖ := by
  unfold dotProduct
  calc |∑ i : Fin m, a i * b i|
      ≤ ∑ i : Fin m, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (‖a‖ * ‖b‖) := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card (Fin m) : ℝ) * ‖a‖ * ‖b‖ := by simp; ring

private theorem euclSq_hasFDerivAt (a : Fin n → ℝ) :
    HasFDerivAt (euclSq : (Fin n → ℝ) → ℝ) (dotCLM ((2 : ℝ) • a)) a := by
  have hsum : HasFDerivAt (fun b : Fin n → ℝ ↦ ∑ i : Fin n, b i * b i)
      (∑ i : Fin n, (a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i +
        a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) a :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt (x := a)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt (x := a))
  have heq_d : (∑ i : Fin n, (a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i +
      a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) =
      dotCLM ((2 : ℝ) • a) := by
    ext h
    simp only [dotCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact heq_d ▸ hsum

private theorem quadForm_bound_of_lipschitz {f' : (Fin n → ℝ) → (Fin n → ℝ)} {K' : ℝ≥0}
    {a : Fin n → ℝ} (hf' : LipschitzWith K' f') (w : Fin n → ℝ) :
    |quadForm (symmPart (clmToMatrix (fderiv ℝ f' a))) w| ≤
      (K' : ℝ) * (Fintype.card (Fin n) : ℝ) * euclSq w := by
  rw [quadForm_symmPart, quadForm, clmToMatrix_mulVec]
  have hL_bd : ‖fderiv ℝ f' a w‖ ≤ (K' : ℝ) * ‖w‖ :=
    ((fderiv ℝ f' a).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf') (norm_nonneg _))
  calc |dotProduct w (fderiv ℝ f' a w)|
      ≤ (Fintype.card (Fin n) : ℝ) * ‖w‖ * ‖fderiv ℝ f' a w‖ :=
        abs_dotProduct_le_card_mul_norm _ _
    _ ≤ (Fintype.card (Fin n) : ℝ) * ‖w‖ * ((K' : ℝ) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hL_bd (by positivity)
    _ = (K' : ℝ) * (Fintype.card (Fin n) : ℝ) * ‖w‖ ^ 2 := by ring
    _ ≤ (K' : ℝ) * (Fintype.card (Fin n) : ℝ) * euclSq w :=
        mul_le_mul_of_nonneg_left (pi_norm_sq_le_euclSq w) (by positivity)

private theorem matrix_entry_bound_of_quadForm {M : Matrix (Fin n) (Fin n) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hsym : M.IsSymm) (hdiag : ∀ w : Fin n → ℝ, |quadForm M w| ≤ B * euclSq w) :
    ∀ i j : Fin n, M i j ∈ Set.Icc (-(2 * B)) (2 * B) := by
  intro i j
  rw [Set.mem_Icc, ← abs_le]
  have hi := hdiag (Pi.single i 1)
  have hj := hdiag (Pi.single j 1)
  have hij := hdiag (Pi.single i 1 + Pi.single j 1)
  have hsym_ij : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym i) j
  have heu_s : ∀ a : Fin n, euclSq (Pi.single a (1 : ℝ)) = 1 := fun a ↦ by
    simp [euclSq, dotProduct_single]
  by_cases heq : i = j
  · subst heq; rw [heu_s] at hi
    have : |M i i| ≤ B := by simpa [quadForm, mulVec_single, dotProduct_single] using hi
    linarith
  · have hq_s : ∀ a b : Fin n,
        dotProduct (Pi.single a (1 : ℝ)) (M.mulVec (Pi.single b (1 : ℝ))) = M a b := fun a b ↦ by
      simp [mulVec_single, single_dotProduct]
    have hpol : 2 * M i j = quadForm M (Pi.single i 1 + Pi.single j 1) -
        quadForm M (Pi.single i 1) - quadForm M (Pi.single j 1) := by
      simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hq_s, hsym_ij]; ring
    have heu_add : euclSq (Pi.single i (1 : ℝ) + Pi.single j 1) = 2 := by
      have hd1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = 0 := by
        simp [dotProduct_single, Ne.symm heq]
      have hd2 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) = 0 := by
        simp [dotProduct_single, heq]
      rw [euclSq, dotProduct_add, add_dotProduct, add_dotProduct, hd1, hd2]
      have h1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := heu_s i
      have h2 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 := heu_s j
      linarith
    rw [heu_s] at hi hj; rw [heu_add] at hij
    have h1 := abs_sub (quadForm M (Pi.single i 1 + Pi.single j 1) -
      quadForm M (Pi.single i 1)) (quadForm M (Pi.single j 1))
    have h2 := abs_sub (quadForm M (Pi.single i 1 + Pi.single j 1))
      (quadForm M (Pi.single i 1))
    have htri : |2 * M i j| ≤ 4 * B := by rw [hpol]; linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith

private theorem matrix_pair_tendsto_subseq {BX BY : ℝ} (hBX : 0 ≤ BX) (hBY : 0 ≤ BY)
    {Xs Ys : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hXs : ∀ k, (Xs k).IsSymm) (hYs : ∀ k, (Ys k).IsSymm)
    (hXbd : ∀ k w, |quadForm (Xs k) w| ≤ BX * euclSq w)
    (hYbd : ∀ k w, |quadForm (Ys k) w| ≤ BY * euclSq w) :
    ∃ (X Y : Matrix (Fin n) (Fin n) ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j ↦ Xs (φ j)) atTop (𝓝 X) ∧
      Tendsto (fun j ↦ Ys (φ j)) atTop (𝓝 Y) := by
  let SX : Set (Fin n → Fin n → ℝ) :=
    Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Set.Icc (-(2 * BX)) (2 * BX)
  let SY : Set (Fin n → Fin n → ℝ) :=
    Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Set.Icc (-(2 * BY)) (2 * BY)
  have hcompX : IsCompact SX := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcompY : IsCompact SY := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k, ((fun i j ↦ Xs k i j), (fun i j ↦ Ys k i j)) ∈ SX ×ˢ SY := fun k ↦
    ⟨fun i _ j _ ↦ matrix_entry_bound_of_quadForm hBX (hXs k) (hXbd k) i j,
     fun i _ j _ ↦ matrix_entry_bound_of_quadForm hBY (hYs k) (hYbd k) i j⟩
  obtain ⟨⟨X, Y⟩, _, φ, hφ_mono, hφ_lim⟩ := (hcompX.prod hcompY).tendsto_subseq hmem
  exact ⟨Matrix.of X, Matrix.of Y, φ, hφ_mono,
    (continuous_fst.tendsto _).comp hφ_lim, (continuous_snd.tendsto _).comp hφ_lim⟩

end Helpers

section SupConvolution

variable {n : ℕ}

/-- **Sup-convolution** `u^ε(x) = sup_y (u(y) - (1 / (2 ε)) ‖x - y‖²)`. -/
noncomputable def supConv (ε : ℝ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup (range fun y : Fin n → ℝ ↦ u y - (1 / (2 * ε)) * euclSq (x - y))

/-- **Inf-convolution** `v_ε(x) = inf_y (v(y) + (1 / (2 ε)) ‖x - y‖²) = -(-v)^ε(x)`. -/
noncomputable def infConv (ε : ℝ) (v : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -supConv ε (fun y ↦ -v y) x

private theorem supConv_bddAbove {ε M : ℝ} (hε : 0 < ε) {u : (Fin n → ℝ) → ℝ}
    (hM : ∀ y, u y ≤ M) (x : Fin n → ℝ) :
    BddAbove (range fun y : Fin n → ℝ ↦ u y - (1 / (2 * ε)) * euclSq (x - y)) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : 0 ≤ (1 / (2 * ε)) * euclSq (x - y) :=
    mul_nonneg (by positivity) (euclSq_nonneg _)
  linarith [hM y]

/-- Pointwise dominance: `u x ≤ supConv ε u x` for bounded-above `u` and `ε > 0`. -/
theorem le_supConv {ε M : ℝ} (hε : 0 < ε) {u : (Fin n → ℝ) → ℝ}
    (hM : ∀ y, u y ≤ M) (x : Fin n → ℝ) : u x ≤ supConv ε u x := by
  have h := le_csSup (supConv_bddAbove hε hM x) ⟨x, rfl⟩
  dsimp only at h
  have hz : euclSq (x - x) = 0 := by simp [euclSq]
  rwa [hz, mul_zero, sub_zero] at h

/-- Pointwise dominance: `infConv ε v x ≤ v x` for bounded-below `v` and `ε > 0`. -/
theorem infConv_le {ε M : ℝ} (hε : 0 < ε) {v : (Fin n → ℝ) → ℝ}
    (hM : ∀ y, -M ≤ v y) (x : Fin n → ℝ) : infConv ε v x ≤ v x := by
  unfold infConv
  have h := le_supConv hε (u := fun y ↦ -v y) (M := M) (fun y ↦ by linarith [hM y]) x
  linarith

/-- **Exact attainment of sup-convolution (CIL Lemma A.5):**
if `u` is upper semicontinuous and `|u y| ≤ M` everywhere, then for every `ε > 0` and `x`,
there exists `y*` attaining `supConv ε u x` with **`euclSq (x - y*) ≤ 4 * ε * M`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Lemma A.5, Attainment of sup-convolution"
  (relation := adapted)]
theorem supConv_attained {ε M : ℝ} (hε : 0 < ε) (hM_nn : 0 ≤ M) {u : (Fin n → ℝ) → ℝ}
    (husc : UpperSemicontinuous u) (hM : ∀ y, |u y| ≤ M) (x : Fin n → ℝ) :
    ∃ ystar : Fin n → ℝ,
      euclSq (x - ystar) ≤ 4 * ε * M ∧
      u ystar - (1 / (2 * ε)) * euclSq (x - ystar) = supConv ε u x := by
  let R : ℝ := Real.sqrt (4 * ε * M)
  let K : Set (Fin n → ℝ) := Metric.closedBall x R
  have hK_comp : IsCompact K := isCompact_closedBall x R
  have hK_ne : K.Nonempty := ⟨x, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ u y - (1 / (2 * ε)) * euclSq (x - y)
  have hcont_pen : Continuous fun y : Fin n → ℝ ↦ -(1 / (2 * ε)) * euclSq (x - y) := by
    unfold euclSq dotProduct; fun_prop
  have hφ_usc : UpperSemicontinuous φ := by
    have : φ = fun y ↦ u y + -(1 / (2 * ε)) * euclSq (x - y) := by funext y; dsimp [φ]; ring
    rw [this]; exact husc.add hcont_pen.upperSemicontinuous
  obtain ⟨ystar, _, hys_max⟩ := (hφ_usc.upperSemicontinuousOn K).exists_isMaxOn hK_ne hK_comp
  have hφx : -M ≤ φ x := by
    dsimp [φ]; simp only [sub_self, euclSq, zero_dotProduct, mul_zero, sub_zero]
    exact (abs_le.mp (hM x)).1
  have hmax_all : ∀ y : Fin n → ℝ, φ y ≤ φ ystar := fun y ↦ by
    by_cases hy : y ∈ K
    · exact hys_max hy
    · have hdist : R < dist y x := by simpa [K, Metric.mem_closedBall, not_le] using hy
      have hsq : 4 * ε * M < dist y x ^ 2 := by
        rw [← Real.sq_sqrt (show 0 ≤ 4 * ε * M by positivity)]
        exact pow_lt_pow_left₀ hdist (Real.sqrt_nonneg _) two_ne_zero
      have hpi : dist y x ^ 2 ≤ euclSq (x - y) := by
        rw [dist_eq_norm, show ‖y - x‖ = ‖x - y‖ by rw [norm_sub_rev]]
        exact pi_norm_sq_le_euclSq (x - y)
      have h1 : 2 * M < (1 / (2 * ε)) * euclSq (x - y) := by
        have hm := mul_lt_mul_of_pos_left (hsq.trans_le hpi) (by positivity : 0 < 1 / (2 * ε))
        have hcan : (1 / (2 * ε)) * (4 * ε * M) = 2 * M := by field_simp [hε.ne']; ring
        linarith
      have hφy : φ y < -M := by dsimp [φ]; linarith [(abs_le.mp (hM y)).2]
      exact (hφy.le.trans hφx).trans (hys_max (Metric.mem_closedBall_self (Real.sqrt_nonneg _)))
  have hsup_eq : φ ystar = supConv ε u x :=
    le_antisymm
      (le_csSup (supConv_bddAbove hε (fun y ↦ (abs_le.mp (hM y)).2) x) ⟨ystar, rfl⟩)
      (csSup_le (range_nonempty φ) (by rintro _ ⟨y, rfl⟩; exact hmax_all y))
  have hbound : euclSq (x - ystar) ≤ 4 * ε * M := by
    have hge : -M ≤ φ ystar := hφx.trans (hmax_all x)
    dsimp [φ] at hge
    have hle : (1 / (2 * ε)) * euclSq (x - ystar) ≤ 2 * M := by linarith [(abs_le.mp (hM ystar)).2]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * ε)
    have hcan : (2 * ε) * ((1 / (2 * ε)) * euclSq (x - ystar)) = euclSq (x - ystar) := by
      field_simp [hε.ne']
    linarith
  exact ⟨ystar, hbound, hsup_eq⟩

/-- **Exact semiconvexity of `supConv` (CIL Lemma A.5):**
`x ↦ supConv ε u x + (1 / (2 * ε)) * euclSq x` is convex on all of `Fin n → ℝ`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Lemma A.5, Semiconvexity of sup-convolution"
  (relation := adapted)]
theorem supConv_isSemiconvex {ε M : ℝ} (hε : 0 < ε) {u : (Fin n → ℝ) → ℝ}
    (hM : ∀ y, u y ≤ M) :
    ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ supConv ε u x + (1 / (2 * ε)) * euclSq x) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hid : ∀ x y : Fin n → ℝ,
      (1 / ε) * dotProduct x y + (u y - (1 / (2 * ε)) * euclSq y) =
      (u y - (1 / (2 * ε)) * euclSq (x - y)) + (1 / (2 * ε)) * euclSq x := fun x y ↦ by
    have hexp : euclSq (x - y) = euclSq x - 2 * dotProduct x y + euclSq y := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]; field_simp [hε.ne']; ring
  have hbdd_lin : ∀ x : Fin n → ℝ, BddAbove (range fun z : Fin n → ℝ ↦
      (1 / ε) * dotProduct x z + (u z - (1 / (2 * ε)) * euclSq z)) := fun x ↦ by
    refine ⟨M + (1 / (2 * ε)) * euclSq x, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only; rw [hid x z]
    have hz : 0 ≤ (1 / (2 * ε)) * euclSq (x - z) := mul_nonneg (by positivity) (euclSq_nonneg _)
    linarith [hM z]
  have hsup_eq : ∀ x, supConv ε u x + (1 / (2 * ε)) * euclSq x =
      sSup (range fun y : Fin n → ℝ ↦
        (1 / ε) * dotProduct x y + (u y - (1 / (2 * ε)) * euclSq y)) := fun x ↦ by
    apply le_antisymm
    · have h1 : supConv ε u x ≤ sSup (range fun y : Fin n → ℝ ↦
          (1 / ε) * dotProduct x y + (u y - (1 / (2 * ε)) * euclSq y)) -
          (1 / (2 * ε)) * euclSq x :=
        csSup_le (range_nonempty _) (by
          rintro _ ⟨y, rfl⟩
          have h := le_csSup (hbdd_lin x) ⟨y, rfl⟩
          dsimp only at h ⊢; rw [hid x y] at h; linarith)
      linarith
    · refine csSup_le (range_nonempty _) (by
        rintro _ ⟨y, rfl⟩
        dsimp only; rw [hid x y]
        exact add_le_add_left (le_csSup (supConv_bddAbove hε hM x) ⟨y, rfl⟩) _)
  dsimp only
  rw [hsup_eq (a • x₁ + b • x₂), hsup_eq x₁, hsup_eq x₂]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  dsimp only
  have hlin : (1 / ε) * dotProduct (a • x₁ + b • x₂) y + (u y - (1 / (2 * ε)) * euclSq y) =
      a * ((1 / ε) * dotProduct x₁ y + (u y - (1 / (2 * ε)) * euclSq y)) +
      b * ((1 / ε) * dotProduct x₂ y + (u y - (1 / (2 * ε)) * euclSq y)) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have : a * (u y - (1 / (2 * ε)) * euclSq y) + b * (u y - (1 / (2 * ε)) * euclSq y) =
        u y - (1 / (2 * ε)) * euclSq y := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd_lin x₁) ⟨y, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd_lin x₂) ⟨y, rfl⟩) hb)

/-- **Exact superjet transfer for sup-convolution (CIL Lemma A.5):**
if `(p, X) ∈ J^{2,+} (supConv ε u) x` and `y*` attains `supConv ε u x`, then:
1. `p = (1 / ε) • (y* - x)`;
2. `(p, X) ∈ J^{2,+} u y*`;
3. `(X + (1 / ε) • 1).PosSemidef`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Lemma A.5, Superjet transfer from sup-convolution to original function" (relation := adapted)]
theorem memSuperjet2_of_supConv_memSuperjet2 {ε M : ℝ} (hε : 0 < ε)
    {u : (Fin n → ℝ) → ℝ} (hM : ∀ y, u y ≤ M)
    {x ystar p : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hatt : u ystar - (1 / (2 * ε)) * euclSq (x - ystar) = supConv ε u x)
    (hjet : memSuperjet2 (supConv ε u) x p X) :
    p = (1 / ε) • (ystar - x) ∧
    memSuperjet2 u ystar p X ∧
    (X + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hsub : memSubjet2 (supConv ε u) x ((1 / ε) • (ystar - x))
      (-(1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    refine ⟨?_, fun η hη ↦ Filter.Eventually.of_forall fun z ↦ ?_⟩
    · exact Matrix.isSymm_one.smul (-(1 / ε))
    · have hle : u ystar - (1 / (2 * ε)) * euclSq (z - ystar) ≤ supConv ε u z :=
        le_csSup (supConv_bddAbove hε hM z) ⟨ystar, rfl⟩
      have hexp : euclSq (z - ystar) = euclSq (x - ystar) + 2 * dotProduct (x - ystar) (z - x) +
          euclSq (z - x) := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdp : dotProduct ((1 / ε) • (ystar - x)) (z - x) =
          -(1 / ε) * dotProduct (x - ystar) (z - x) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hqf : quadForm (-(1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) (z - x) =
          -(1 / ε) * euclSq (z - x) := by
        simp only [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          euclSq]
      have hnn : 0 ≤ η * euclSq (z - x) := mul_nonneg hη.le (euclSq_nonneg _)
      have hhalf : (1 / 2 : ℝ) * (-(1 / ε) * euclSq (z - x)) =
          -(1 / (2 * ε)) * euclSq (z - x) := by field_simp [hε.ne']
      have hscale : (1 / (2 * ε)) * euclSq (z - ystar) =
          (1 / (2 * ε)) * euclSq (x - ystar) +
          (1 / ε) * dotProduct (x - ystar) (z - x) +
          (1 / (2 * ε)) * euclSq (z - x) := by
        rw [hexp]; field_simp [hε.ne']
      rw [hdp, hqf, hhalf, ← hatt]; linarith [hscale, hle, hnn]
  obtain ⟨hp_eq, hpsd⟩ := jet2_order_of_mem hjet hsub
  have hpsd' : (X + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    convert hpsd using 1; ext i j; simp [sub_eq_add_neg]
  have hjet_u : memSuperjet2 u ystar p X := by
    refine ⟨hjet.1, fun η hη ↦ ?_⟩
    have hshift : Tendsto (fun w : Fin n → ℝ ↦ x + (w - ystar)) (𝓝 ystar) (𝓝 x) := by
      have h1 : Tendsto (fun w : Fin n → ℝ ↦ x + (w - ystar)) (𝓝 ystar)
          (𝓝 (x + (ystar - ystar))) :=
        tendsto_const_nhds.add (tendsto_id.sub tendsto_const_nhds)
      simpa using h1
    filter_upwards [hshift.eventually (hjet.2 η hη)] with w hw
    have hdx : x + (w - ystar) - x = w - ystar := by abel
    have hdiff : (x + (w - ystar)) - w = x - ystar := by abel
    rw [hdx] at hw
    have hle : u w - (1 / (2 * ε)) * euclSq (x - ystar) ≤ supConv ε u (x + (w - ystar)) := by
      have := le_csSup (supConv_bddAbove hε hM (x + (w - ystar))) ⟨w, rfl⟩
      dsimp only at this; rwa [hdiff] at this
    linarith [hatt]
  exact ⟨hp_eq, hjet_u, hpsd'⟩

end SupConvolution

section RademacherAndJensen

variable {n m : ℕ}

/-- **Lipschitz maps preserve Lebesgue measure up to `K ^ n` (via Hausdorff measure).**
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Lemma A.3, Lipschitz image measure bound via Hausdorff measure" (relation := adapted)]
theorem volume_image_le_of_lipschitz {K : ℝ≥0} {g : (Fin m → ℝ) → (Fin m → ℝ)}
    (hg : LipschitzWith K g) (s : Set (Fin m → ℝ)) :
    volume (g '' s) ≤ (K : ℝ≥0∞) ^ (m : ℝ) * volume s := by
  have h := hg.hausdorffMeasure_image_le (d := (m : ℝ)) (Nat.cast_nonneg m) s
  have hv : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
    simpa [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin m))
  rwa [hv] at h

theorem volume_image_zero_of_lipschitz {K : ℝ≥0} {g : (Fin m → ℝ) → (Fin m → ℝ)}
    (hg : LipschitzWith K g) {s : Set (Fin m → ℝ)} (hs : volume s = 0) :
    volume (g '' s) = 0 :=
  nonpos_iff_eq_zero.mp <| (volume_image_le_of_lipschitz hg s).trans_eq (by rw [hs, mul_zero])

/-- **Exact `C^{1,1}` second-order Taylor jet at any differentiability point of `∇φ`:**
if `φ` has gradient `g` everywhere and `g` is Fréchet-differentiable at `x` with Jacobian `L`,
then `H := symmPart (clmToMatrix L)` belongs to `J^{2,+} φ(x) ∩ J^{2,-} φ(x)`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "§3, Second-order Taylor jet at Rademacher differentiability points of the gradient"
  (relation := adapted)]
theorem memJet2_of_fderiv_grad {φ : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hφ : ∀ y : Fin n → ℝ, HasFDerivAt φ (dotCLM (g y)) y)
    (hg : HasFDerivAt g L x) :
    let H := symmPart (clmToMatrix L)
    memSuperjet2 φ x (g x) H ∧ memSubjet2 φ x (g x) H := by
  intro H
  have hsym : H.IsSymm := symmPart_isSymm _
  have hbound : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
      |φ y - φ x - dotProduct (g x) (y - x) - (1 / 2 : ℝ) * quadForm H (y - x)| ≤
        ε * euclSq (y - x) := by
    intro ε hε
    have hn_pos : 0 < (Fintype.card (Fin n) : ℝ) + 1 := by positivity
    set η : ℝ := ε / ((Fintype.card (Fin n) : ℝ) + 1)
    have hη : 0 < η := div_pos hε hn_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hg.isLittleO) hη)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    set h : Fin n → ℝ := y - x
    let ψ : ℝ → ℝ := fun t ↦
      φ (x + t • h) - φ x - t * dotProduct (g x) h - (t ^ 2 / 2) * quadForm H h
    have hψ_d : ∀ t : ℝ, HasDerivAt ψ
        (dotProduct (g (x + t • h) - g x - L (t • h)) h) t := fun t ↦ by
      have hray : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      have hd1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • h)) (dotProduct (g (x + t • h)) h) t := by
        exact (hφ (x + t • h)).comp_hasDerivAt t hray
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * dotProduct (g x) h) (dotProduct (g x) h) t := by
        simpa using (hasDerivAt_id t).mul_const (dotProduct (g x) h)
      have hd3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * quadForm H h) (t * quadForm H h) t := by
        have h1 := ((hasDerivAt_pow 2 t).div_const 2).mul_const (quadForm H h)
        exact (by ring : (2 : ℝ) * t ^ 1 / 2 * quadForm H h = t * quadForm H h) ▸ h1
      have hcomb := ((hd1.sub_const (φ x)).sub hd2).sub hd3
      have hval : dotProduct (g (x + t • h)) h - dotProduct (g x) h - t * quadForm H h =
          dotProduct (g (x + t • h) - g x - L (t • h)) h := by
        have hqh : quadForm H h = dotProduct (L h) h := by
          rw [quadForm_symmPart, quadForm, clmToMatrix_mulVec, dotProduct_comm h (L h)]
        rw [hqh, map_smul, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      exact hval ▸ hcomb
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
      (f' := fun t ↦ dotProduct (g (x + t • h) - g x - L (t • h)) h)
      (s := Icc (0 : ℝ) 1) (C := ε * euclSq h)
      (fun t _ ↦ (hψ_d t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have hdist_t : dist (x + t • h) x < δ := by
          rw [dist_eq_norm, show x + t • h - x = t • h by abel, norm_smul,
            Real.norm_of_nonneg ht.1]
          have hdx : ‖h‖ < δ := by rwa [dist_eq_norm] at hy
          calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ = ‖h‖ := one_mul _
            _ < δ := hdx
        have herr : ‖g (x + t • h) - g x - L (t • h)‖ ≤ η * ‖h‖ := by
          have hb := hball hdist_t
          rw [show x + t • h - x = t • h by abel, norm_smul, Real.norm_of_nonneg ht.1] at hb
          calc ‖g (x + t • h) - g x - L (t • h)‖ ≤ η * (t * ‖h‖) := hb
            _ ≤ η * (1 * ‖h‖) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) hη.le
            _ = η * ‖h‖ := by ring
        calc |dotProduct (g (x + t • h) - g x - L (t • h)) h|
            ≤ (Fintype.card (Fin n) : ℝ) * ‖g (x + t • h) - g x - L (t • h)‖ * ‖h‖ :=
              abs_dotProduct_le_card_mul_norm _ _
          _ ≤ (Fintype.card (Fin n) : ℝ) * (η * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)) (norm_nonneg _)
          _ = ((Fintype.card (Fin n) : ℝ) * η) * ‖h‖ ^ 2 := by ring
          _ ≤ ε * ‖h‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              dsimp [η]; rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith
          _ ≤ ε * euclSq h := mul_le_mul_of_nonneg_left (pi_norm_sq_le_euclSq h) hε.le)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = φ y - φ x - dotProduct (g x) h - (1 / 2 : ℝ) * quadForm H h := by
      simp [ψ, h]
    rw [hψ0, hψ1, sub_zero] at hmvt; exact hmvt
  refine ⟨⟨hsym, fun ε hε ↦ (hbound ε hε).mono fun y hy ↦ by linarith [(abs_le.mp hy).2]⟩,
    ⟨hsym, fun ε hε ↦ (hbound ε hε).mono fun y hy ↦ by linarith [(abs_le.mp hy).1]⟩⟩

/-- **Shared Jensen contact-set lemma avoiding any Lebesgue null set `N`.** -/
private theorem jensen_contact_avoiding_null {φ : (Fin m → ℝ) → ℝ}
    {g : (Fin m → ℝ) → (Fin m → ℝ)} {K : ℝ≥0} {x₀ : Fin m → ℝ} {r δ : ℝ}
    {N : Set (Fin m → ℝ)} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ)
    (hφ : ∀ y, HasFDerivAt φ (dotCLM (g y)) y) (hg : LipschitzWith K g)
    (hstrict : ∀ y ∈ Metric.sphere x₀ r, φ y < φ x₀) (hN : volume N = 0) :
    ∃ x ∈ Metric.ball x₀ r, x ∉ N ∧ ‖g x‖ < δ ∧
      ∀ y ∈ Metric.closedBall x₀ r, φ y - dotProduct (g x) y ≤ φ x - dotProduct (g x) x := by
  have hsphere_ne : (Metric.sphere x₀ r).Nonempty := by
    let e0 : Fin m := ⟨0, hm⟩
    refine ⟨x₀ + Pi.single e0 r, ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, show x₀ + Pi.single e0 r - x₀ = Pi.single e0 r by abel]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
        simp only [Pi.single_apply]; split_ifs <;> simp [Real.norm_of_nonneg hr.le, hr.le])
      (by
        have h := norm_le_pi_norm (Pi.single e0 r : Fin m → ℝ) e0
        simpa [Pi.single_eq_same, Real.norm_of_nonneg hr.le] using h)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y ↦ (hφ y).continuousAt
  obtain ⟨ys, hys_mem, hys_max⟩ :=
    (isCompact_sphere x₀ r).exists_isMaxOn hsphere_ne hφ_cont.continuousOn
  set drop : ℝ := φ x₀ - φ ys
  have hdrop_pos : 0 < drop := sub_pos.mpr (hstrict ys hys_mem)
  set ε : ℝ := min δ (drop / (2 * ((Fintype.card (Fin m) : ℝ) + 1) * r))
  have hε_pos : 0 < ε := lt_min hδ (div_pos hdrop_pos (by positivity))
  let Kset : Set (Fin m → ℝ) := { x ∈ Metric.ball x₀ r | ‖g x‖ < ε ∧
    ∀ y ∈ Metric.closedBall x₀ r, φ y - dotProduct (g x) y ≤ φ x - dotProduct (g x) x }
  have hball_sub : Metric.ball (0 : Fin m → ℝ) ε ⊆ g '' Kset := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    let ψ : (Fin m → ℝ) → ℝ := fun y ↦ φ y - dotProduct q y
    obtain ⟨xq, hxq_cl, hxq_max⟩ :=
      (isCompact_closedBall x₀ r).exists_isMaxOn ⟨x₀, Metric.mem_closedBall_self hr.le⟩
        (hφ_cont.sub (dotCLM q).continuous).continuousOn
    have hxq_ball : xq ∈ Metric.ball x₀ r := by
      by_contra hnot
      have hxq_sph : xq ∈ Metric.sphere x₀ r := by
        rw [Metric.mem_closedBall] at hxq_cl; rw [Metric.mem_ball, not_lt] at hnot
        exact Metric.mem_sphere.mpr (le_antisymm hxq_cl hnot)
      have hφ_drop : φ xq ≤ φ x₀ - drop := by
        have hle : φ xq ≤ φ ys := hys_max hxq_sph
        dsimp [drop]; linarith
      have hlin_bd : |dotProduct q (xq - x₀)| < drop := by
        have hsum := abs_dotProduct_le_card_mul_norm q (xq - x₀)
        have hn_xq : ‖xq - x₀‖ = r := by rwa [Metric.mem_sphere, dist_eq_norm] at hxq_sph
        rw [hn_xq] at hsum
        have hq_lt : ‖q‖ < drop / (2 * ((Fintype.card (Fin m) : ℝ) + 1) * r) :=
          hq.trans_le (min_le_right _ _)
        have hc_pos : 0 < ((Fintype.card (Fin m) : ℝ) + 1) * r := by positivity
        calc |dotProduct q (xq - x₀)|
            ≤ (Fintype.card (Fin m) : ℝ) * ‖q‖ * r := hsum
          _ ≤ ((Fintype.card (Fin m) : ℝ) + 1) * ‖q‖ * r := by nlinarith [norm_nonneg q]
          _ < ((Fintype.card (Fin m) : ℝ) + 1) *
              (drop / (2 * ((Fintype.card (Fin m) : ℝ) + 1) * r)) * r := by nlinarith
          _ = drop / 2 := by field_simp [hc_pos.ne']
          _ < drop := by linarith
      have hge : φ x₀ - dotProduct q x₀ ≤ φ xq - dotProduct q xq :=
        hxq_max (Metric.mem_closedBall_self hr.le)
      rw [dotProduct_sub] at hlin_bd
      linarith [(abs_lt.mp hlin_bd).1]
    have hgrad_eq : g xq = q := by
      have hloc : IsLocalMax ψ xq :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxq_ball)
          fun y hy ↦ hxq_max (Metric.ball_subset_closedBall hy)
      have hzero : dotCLM (g xq) - dotCLM q = 0 :=
        hloc.hasFDerivAt_eq_zero ((hφ xq).sub (dotCLM q).hasFDerivAt)
      funext i
      have hi := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
      simp [dotCLM, dotProduct_single] at hi; linarith
    exact ⟨xq, ⟨hxq_ball, by rwa [hgrad_eq], fun y hy ↦ by
      rw [hgrad_eq]; exact hxq_max hy⟩, hgrad_eq⟩
  have hK_pos : volume Kset ≠ 0 := fun hz ↦
    (Metric.measure_ball_pos volume 0 hε_pos).ne'
      (nonpos_iff_eq_zero.mp ((measure_mono hball_sub).trans_eq
        (volume_image_zero_of_lipschitz hg hz)))
  have hne : (Kset \ N).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hK_pos (measure_mono_null hemp hN)
  obtain ⟨x, ⟨hxb, hxn, hxm⟩, hxN⟩ := hne
  exact ⟨x, hxb, hxN, hxn.trans_le (min_le_left _ _), hxm⟩

/-- **Jensen's Maximum-Principle Lemma for `C^{1,1}` functions (CIL Lemma A.3):**
if `φ : (Fin n → ℝ) → ℝ` has a `K`-Lipschitz gradient `g` and attains a strict maximum at `x₀`
on `closedBall x₀ r` (`∀ y ∈ sphere x₀ r, φ y < φ x₀`), then for every `δ > 0` there exists
`x ∈ ball x₀ r` and symmetric `H` with `‖g x‖ < δ`,
`memSuperjet2 φ x (g x) H`, `memSubjet2 φ x (g x) H`, and **`(-H).PosSemidef`** (`H ⪯ 0`)!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Lemma A.3, Jensen's maximum principle lemma for C^{1,1} functions" (relation := adapted)]
theorem jensen_lemma_c11 {φ : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : ℝ≥0} {x₀ : Fin n → ℝ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hφ : ∀ y : Fin n → ℝ, HasFDerivAt φ (dotCLM (g y)) y)
    (hg : LipschitzWith K g)
    (hstrict : ∀ y ∈ Metric.sphere x₀ r, φ y < φ x₀) :
    ∃ (x : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      x ∈ Metric.ball x₀ r ∧ ‖g x‖ < δ ∧
      memSuperjet2 φ x (g x) H ∧ memSubjet2 φ x (g x) H ∧ (-H).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    have hg0 : g x₀ = 0 := Subsingleton.elim _ _
    have hd : HasFDerivAt g (0 : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)) x₀ := by
      have : g = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [this]; exact hasFDerivAt_const 0 x₀
    have hj := memJet2_of_fderiv_grad hφ hd
    exact ⟨x₀, symmPart (clmToMatrix 0), Metric.mem_ball_self hr, by
        rw [hg0, norm_zero]; exact hδ, hj.1, hj.2,
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(symmPart_isSymm _).neg, fun v ↦ by simp [Subsingleton.elim v 0]⟩⟩
  have hrad : volume { x : Fin n → ℝ | ¬ DifferentiableAt ℝ g x } = 0 :=
    ae_iff.mp (hg.ae_differentiableAt (μ := volume))
  obtain ⟨x, hxb, hxN, hxn, hxm⟩ :=
    jensen_contact_avoiding_null (Nat.pos_of_ne_zero hn) hr hδ hφ hg hstrict hrad
  have hdiff : DifferentiableAt ℝ g x := by simpa using hxN
  have hj := memJet2_of_fderiv_grad hφ hdiff.hasFDerivAt
  set H := symmPart (clmToMatrix (fderiv ℝ g x))
  have hH_neg : (-H).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨(symmPart_isSymm _).neg, fun v ↦ ?_⟩
    have hdir : ∀ η > 0, (1 / 2 : ℝ) * quadForm H v ≤ η * euclSq v := fun η hη ↦ by
      have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
        have h1 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • v)) :=
          tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
        simpa using h1
      obtain ⟨t, ht_ne, ht_b, ht_j⟩ :=
        ((eventually_nhdsWithin_of_forall fun s (hs : s ∈ ({(0 : ℝ)}ᶜ)) ↦ hs).and
          (nhdsWithin_le_nhds ((htend.eventually (Metric.isOpen_ball.mem_nhds hxb)).and
            (htend.eventually (hj.2.2 η hη))))).exists
      have hmt := hxm (x + t • v) (Metric.ball_subset_closedBall ht_b)
      rw [show x + t • v - x = t • v by abel] at ht_j
      have hdp : dotProduct (g x) (t • v) = dotProduct (g x) (x + t • v) - dotProduct (g x) x := by
        rw [← dotProduct_sub, show x + t • v - x = t • v by abel]
      have hqf_s : quadForm H (t • v) = t ^ 2 * quadForm H v := by
        simp only [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have heu_s : euclSq (t • v) = t ^ 2 * euclSq v := by
        simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hqf_s, heu_s] at ht_j
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; exact pow_pos (abs_pos.mpr ht_ne) 2
      exact le_of_mul_le_mul_left (by linarith) ht2
    have hle : quadForm H v ≤ 0 := by
      by_contra hpos; push Not at hpos
      have h1 := hdir (quadForm H v / (4 * (euclSq v + 1)))
        (div_pos hpos (by linarith [euclSq_nonneg v]))
      have h2 : quadForm H v / (4 * (euclSq v + 1)) * euclSq v ≤ quadForm H v / 4 :=
        (mul_le_mul_of_nonneg_left (by linarith : euclSq v ≤ euclSq v + 1)
          (div_nonneg hpos.le (by linarith [euclSq_nonneg v]))).trans_eq
          (by field_simp [show euclSq v + 1 ≠ 0 by linarith [euclSq_nonneg v]])
      linarith
    simpa [quadForm, Matrix.neg_mulVec, dotProduct_neg, star_trivial] using hle
  exact ⟨x, H, hxb, hxn, hj.1, hj.2, hH_neg⟩

end RademacherAndJensen

section CrandallIshiiTheorem

variable {n : ℕ}

/-- First `Fin n → ℝ` block of a `Fin (n + n) → ℝ` vector. -/
def splitFst (z : Fin (n + n) → ℝ) : Fin n → ℝ := fun i ↦ z (Fin.castAdd n i)

/-- Second `Fin n → ℝ` block of a `Fin (n + n) → ℝ` vector. -/
def splitSnd (z : Fin (n + n) → ℝ) : Fin n → ℝ := fun i ↦ z (Fin.natAdd n i)

/-- Concatenate two `Fin n → ℝ` vectors into `Fin (n + n) → ℝ`. -/
def joinPair (x y : Fin n → ℝ) : Fin (n + n) → ℝ := Fin.addCases x y

@[simp] theorem splitFst_joinPair (x y : Fin n → ℝ) : splitFst (joinPair x y) = x := by
  funext i; simp [splitFst, joinPair]

@[simp] theorem splitSnd_joinPair (x y : Fin n → ℝ) : splitSnd (joinPair x y) = y := by
  funext i
  change Fin.addCases x y (Fin.natAdd n i) = y i
  rw [Fin.addCases_right]

@[simp] theorem joinPair_split (z : Fin (n + n) → ℝ) :
    joinPair (splitFst z) (splitSnd z) = z := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · change Fin.addCases (splitFst z) (splitSnd z) (Fin.castAdd n j) = z (Fin.castAdd n j)
    rw [Fin.addCases_left]; rfl
  · change Fin.addCases (splitFst z) (splitSnd z) (Fin.natAdd n j) = z (Fin.natAdd n j)
    rw [Fin.addCases_right]; rfl

theorem dotProduct_joinPair (a b x y : Fin n → ℝ) :
    dotProduct (joinPair a b) (joinPair x y) = dotProduct a x + dotProduct b y := by
  unfold dotProduct joinPair
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      change Fin.addCases a b (Fin.castAdd n i) * Fin.addCases x y (Fin.castAdd n i) = a i * x i
      rw [Fin.addCases_left, Fin.addCases_left]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      change Fin.addCases a b (Fin.natAdd n i) * Fin.addCases x y (Fin.natAdd n i) = b i * y i
      rw [Fin.addCases_right, Fin.addCases_right]

private theorem volume_null_splitFst {s : Set (Fin n → ℝ)} (hs : volume s = 0) :
    volume { z : Fin (n + n) → ℝ | splitFst z ∈ s } = 0 := by
  let p : Fin (n + n) → Prop := fun i ↦ i.val < n
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  let eqL : Fin n ≃ { i : Fin (n + n) // p i } :=
    { toFun := fun i ↦ ⟨Fin.castAdd n i, i.isLt⟩
      invFun := fun i ↦ ⟨i.1.val, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eL := MeasurableEquiv.piCongrLeft (fun _ : { i : Fin (n + n) // p i } ↦ ℝ) eqL
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  have hmpL : MeasurePreserving eL volume volume :=
    measurePreserving_piCongrLeft (fun _ : { i : Fin (n + n) // p i } ↦ (volume : Measure ℝ)) eqL
  have hL0 : volume (eL '' s) = 0 :=
    (hmpL.measure_preimage_emb eL.measurableEmbedding (eL '' s)).symm.trans (by
      rwa [Set.preimage_image_eq s eL.injective])
  have heq : { z : Fin (n + n) → ℝ | splitFst z ∈ s } = e1 ⁻¹' ((eL '' s) ×ˢ univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_image]
    constructor
    · intro hz
      refine ⟨splitFst z, hz, ?_⟩
      funext ⟨i, hi⟩
      change splitFst z (eqL.symm ⟨i, hi⟩) = z i
      rfl
    · rintro ⟨x, hx, hxeq⟩
      have : splitFst z = x := by
        funext i
        have := congrFun hxeq (eqL i)
        change x (eqL.symm (eqL i)) = z (Fin.castAdd n i) at this
        simpa [splitFst] using this.symm
      rwa [this]
  rw [heq, hmp1.measure_preimage_emb e1.measurableEmbedding, Measure.prod_prod, hL0, zero_mul]

private theorem volume_null_splitSnd {s : Set (Fin n → ℝ)} (hs : volume s = 0) :
    volume { z : Fin (n + n) → ℝ | splitSnd z ∈ s } = 0 := by
  let p : Fin (n + n) → Prop := fun i ↦ i.val < n
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  let eqR : Fin n ≃ { i : Fin (n + n) // ¬ p i } :=
    { toFun := fun i ↦ ⟨Fin.natAdd n i, by simp [p]⟩
      invFun := fun i ↦ ⟨i.1.val - n, by have := i.1.isLt; have := i.2; dsimp [p] at *; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun i ↦ by ext; have := i.2; dsimp [p] at *; omega }
  let eR := MeasurableEquiv.piCongrLeft (fun _ : { i : Fin (n + n) // ¬ p i } ↦ ℝ) eqR
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  have hmpR : MeasurePreserving eR volume volume :=
    measurePreserving_piCongrLeft (fun _ : { i : Fin (n + n) // ¬ p i } ↦ (volume : Measure ℝ)) eqR
  have hR0 : volume (eR '' s) = 0 :=
    (hmpR.measure_preimage_emb eR.measurableEmbedding (eR '' s)).symm.trans (by
      rwa [Set.preimage_image_eq s eR.injective])
  have heq : { z : Fin (n + n) → ℝ | splitSnd z ∈ s } = e1 ⁻¹' (univ ×ˢ (eR '' s)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_image]
    constructor
    · intro hz
      refine ⟨splitSnd z, hz, (eR.eq_symm_apply.mp ?_)⟩
      funext j
      rfl
    · rintro ⟨x, hx, hxeq⟩
      have : splitSnd z = x := by
        funext i
        have h := congrFun hxeq (eqR i)
        rw [show eR = MeasurableEquiv.piCongrLeft
            (fun _ : { i : Fin (n + n) // ¬ p i } ↦ ℝ) eqR from rfl] at h
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at h
        simpa [e1, eqR, splitSnd, MeasurableEquiv.piEquivPiSubtypeProd] using h.symm
      rwa [this]
  rw [heq, hmp1.measure_preimage_emb e1.measurableEmbedding, Measure.prod_prod, hR0, mul_zero]

/-- **Crandall–Ishii Lemma for `C^{1,1}` functions (Crandall–Ishii–Lions Theorem 3.2):**
if `u, v` have `Ku`- and `Kv`-Lipschitz gradients `gu, gv` and `(x₀, y₀)` maximizes
`u x - v y - (α / 2) * euclSq (x - y)` on `closedBall x₀ r ×ˢ closedBall y₀ r` (`α, r > 0`),
then unconditionally there exist `p ∈ ℝⁿ` and symmetric matrices `X, Y` with:
1. `memSuperjet2Closure u x₀ p X`,
2. `memSubjet2Closure v y₀ p Y`,
3. `(fromBlocks (α • 1) (-(α • 1)) (-(α • 1)) (α • 1) - fromBlocks X 0 0 (-Y)).PosSemidef`,
4. `(Y - X).PosSemidef`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, Crandall–Ishii lemma for C^{1,1} functions" (relation := adapted)]
theorem crandall_ishii_lemma_c11 {u v : (Fin n → ℝ) → ℝ}
    {gu gv : (Fin n → ℝ) → (Fin n → ℝ)} {Ku Kv : ℝ≥0} {α r : ℝ}
    {x₀ y₀ : Fin n → ℝ} (hα : 0 < α) (hr : 0 < r)
    (hu : ∀ x, HasFDerivAt u (dotCLM (gu x)) x)
    (hv : ∀ y, HasFDerivAt v (dotCLM (gv y)) y)
    (hgu : LipschitzWith Ku gu) (hgv : LipschitzWith Kv gv)
    (hmax : ∀ x y, dist x x₀ ≤ r → dist y y₀ ≤ r →
      u x - v y - (α / 2) * euclSq (x - y) ≤ u x₀ - v y₀ - (α / 2) * euclSq (x₀ - y₀)) :
    ∃ (p : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ),
      memSuperjet2Closure u x₀ p X ∧
      memSubjet2Closure v y₀ p Y ∧
      (Matrix.fromBlocks (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
          (-(α • 1)) (α • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (Y - X).PosSemidef := by
  set z₀ : Fin (n + n) → ℝ := joinPair x₀ y₀
  have hNbad : volume ({ z : Fin (n + n) → ℝ | ¬ DifferentiableAt ℝ gu (splitFst z) } ∪
      { z : Fin (n + n) → ℝ | ¬ DifferentiableAt ℝ gv (splitSnd z) }) = 0 :=
    measure_union_null (volume_null_splitFst (ae_iff.mp (hgu.ae_differentiableAt (μ := volume))))
      (volume_null_splitSnd (ae_iff.mp (hgv.ae_differentiableAt (μ := volume))))
  have hstep : ∀ k : ℕ, ∃ (xk yk : Fin n → ℝ) (Xk Yk : Matrix (Fin n) (Fin n) ℝ),
      dist xk x₀ < min r (1 / ((k : ℝ) + 1)) ∧
      dist yk y₀ < min r (1 / ((k : ℝ) + 1)) ∧
      memSuperjet2 u xk (gu xk) Xk ∧ memSubjet2 v yk (gv yk) Yk ∧
      (∀ w₁, |quadForm Xk w₁| ≤ (Ku : ℝ) * (Fintype.card (Fin n) : ℝ) * euclSq w₁) ∧
      (∀ w₂, |quadForm Yk w₂| ≤ (Kv : ℝ) * (Fintype.card (Fin n) : ℝ) * euclSq w₂) ∧
      (Matrix.fromBlocks ((α + 1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
          (-(α • 1)) ((α + 1 / ((k : ℝ) + 1)) • 1) -
        Matrix.fromBlocks Xk 0 0 (-Yk)).PosSemidef := by
    intro k
    set δk : ℝ := 1 / ((k : ℝ) + 1); have hδk : 0 < δk := by positivity
    set rk : ℝ := min r δk; have hrk : 0 < rk := lt_min hr hδk
    let w : (Fin (n + n) → ℝ) → ℝ := fun z ↦
      u (splitFst z) - v (splitSnd z) - (α / 2) * euclSq (splitFst z - splitSnd z) -
        (δk / 2) * (euclSq (splitFst z - x₀) + euclSq (splitSnd z - y₀))
    let gw : (Fin (n + n) → ℝ) → (Fin (n + n) → ℝ) := fun z ↦
      joinPair (gu (splitFst z) - α • (splitFst z - splitSnd z) - δk • (splitFst z - x₀))
        (-gv (splitSnd z) + α • (splitFst z - splitSnd z) - δk • (splitSnd z - y₀))
    have hw_d : ∀ z, HasFDerivAt w (dotCLM (gw z)) z := fun z ↦ by
      let p1 : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
        { toFun := splitFst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let p2 : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
        { toFun := splitSnd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have h1 := (hu (splitFst z)).comp z p1.hasFDerivAt
      have h2 := (hv (splitSnd z)).comp z p2.hasFDerivAt
      have h3 := ((euclSq_hasFDerivAt (splitFst z - splitSnd z)).comp z
        (p1.hasFDerivAt.sub p2.hasFDerivAt)).const_mul (α / 2)
      have h4 := (((euclSq_hasFDerivAt (splitFst z - x₀)).comp z
        (p1.hasFDerivAt.sub_const x₀)).add
        ((euclSq_hasFDerivAt (splitSnd z - y₀)).comp z
          (p2.hasFDerivAt.sub_const y₀))).const_mul (δk / 2)
      convert ((h1.sub h2).sub h3).sub h4 using 1
      · funext y; rfl
      · ext h
        have hj := dotProduct_joinPair
          (gu (splitFst z) - α • (splitFst z - splitSnd z) - δk • (splitFst z - x₀))
          (-gv (splitSnd z) + α • (splitFst z - splitSnd z) - δk • (splitSnd z - y₀))
          (splitFst h) (splitSnd h)
        rw [joinPair_split h] at hj
        change dotProduct (gw z) h =
          dotProduct (gu (splitFst z)) (splitFst h) - dotProduct (gv (splitSnd z)) (splitSnd h) -
          (α / 2) * dotProduct ((2 : ℝ) • (splitFst z - splitSnd z)) (splitFst h - splitSnd h) -
          (δk / 2) * (dotProduct ((2 : ℝ) • (splitFst z - x₀)) (splitFst h) +
            dotProduct ((2 : ℝ) • (splitSnd z - y₀)) (splitSnd h))
        dsimp only [gw]; rw [hj]
        simp only [sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct, dotProduct_sub,
          smul_eq_mul]; ring
    set Kw : ℝ≥0 := Ku + Kv + ⟨2 * α + δk, by positivity⟩
    have hgw_lip : LipschitzWith Kw gw := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      have hf1 : dist (splitFst z₁) (splitFst z₂) ≤ dist z₁ z₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm (z₁ - z₂) _
      have hf2 : dist (splitSnd z₁) (splitSnd z₂) ≤ dist z₁ z₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm (z₁ - z₂) _
      have hgu_d := (hgu.dist_le_mul (splitFst z₁) (splitFst z₂)).trans
        (mul_le_mul_of_nonneg_left hf1 Ku.coe_nonneg)
      have hgv_d := (hgv.dist_le_mul (splitSnd z₁) (splitSnd z₂)).trans
        (mul_le_mul_of_nonneg_left hf2 Kv.coe_nonneg)
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg Kw.coe_nonneg dist_nonneg)).mpr fun i ↦ ?_
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [gw, joinPair, Pi.sub_apply, Fin.addCases_left, Real.norm_eq_abs,
          Pi.smul_apply, smul_eq_mul]
        have h1 : |gu (splitFst z₁) j - gu (splitFst z₂) j| ≤ Ku * dist z₁ z₂ :=
          (norm_le_pi_norm (gu (splitFst z₁) - gu (splitFst z₂)) j).trans
            (by simpa [dist_eq_norm] using hgu_d)
        have h2 : |splitFst z₁ j - splitFst z₂ j| ≤ dist z₁ z₂ :=
          (norm_le_pi_norm (splitFst z₁ - splitFst z₂) j).trans (by simpa [dist_eq_norm] using hf1)
        have h3 : |splitSnd z₁ j - splitSnd z₂ j| ≤ dist z₁ z₂ :=
          (norm_le_pi_norm (splitSnd z₁ - splitSnd z₂) j).trans (by simpa [dist_eq_norm] using hf2)
        have hrew : (gu (splitFst z₁) j - α * (splitFst z₁ j - splitSnd z₁ j) -
            δk * (splitFst z₁ j - x₀ j)) - (gu (splitFst z₂) j -
            α * (splitFst z₂ j - splitSnd z₂ j) - δk * (splitFst z₂ j - x₀ j)) =
            (gu (splitFst z₁) j - gu (splitFst z₂) j) - α * (splitFst z₁ j - splitFst z₂ j) +
            α * (splitSnd z₁ j - splitSnd z₂ j) + -(δk * (splitFst z₁ j - splitFst z₂ j)) := by ring
        rw [hrew]
        have ha := abs_add_le
          ((gu (splitFst z₁) j - gu (splitFst z₂) j) - α * (splitFst z₁ j - splitFst z₂ j) +
            α * (splitSnd z₁ j - splitSnd z₂ j)) (-(δk * (splitFst z₁ j - splitFst z₂ j)))
        have hb := abs_add_le
          ((gu (splitFst z₁) j - gu (splitFst z₂) j) - α * (splitFst z₁ j - splitFst z₂ j))
          (α * (splitSnd z₁ j - splitSnd z₂ j))
        have hc := abs_sub (gu (splitFst z₁) j - gu (splitFst z₂) j)
          (α * (splitFst z₁ j - splitFst z₂ j))
        rw [abs_neg, abs_mul, abs_of_pos hδk] at ha
        rw [abs_mul, abs_of_pos hα] at hb hc
        have hK : (Kw : ℝ) = Ku + Kv + 2 * α + δk := by
          change (Ku : ℝ) + (Kv : ℝ) + (2 * α + δk) = Ku + Kv + 2 * α + δk; ring
        nlinarith [Kv.coe_nonneg, dist_nonneg (x := z₁) (y := z₂)]
      · simp only [gw, joinPair, Pi.sub_apply, Fin.addCases_right, Real.norm_eq_abs, Pi.add_apply,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : |gv (splitSnd z₁) j - gv (splitSnd z₂) j| ≤ Kv * dist z₁ z₂ :=
          (norm_le_pi_norm (gv (splitSnd z₁) - gv (splitSnd z₂)) j).trans
            (by simpa [dist_eq_norm] using hgv_d)
        have h2 : |splitFst z₁ j - splitFst z₂ j| ≤ dist z₁ z₂ :=
          (norm_le_pi_norm (splitFst z₁ - splitFst z₂) j).trans (by simpa [dist_eq_norm] using hf1)
        have h3 : |splitSnd z₁ j - splitSnd z₂ j| ≤ dist z₁ z₂ :=
          (norm_le_pi_norm (splitSnd z₁ - splitSnd z₂) j).trans (by simpa [dist_eq_norm] using hf2)
        have hrew : (-gv (splitSnd z₁) j + α * (splitFst z₁ j - splitSnd z₁ j) -
            δk * (splitSnd z₁ j - y₀ j)) - (-gv (splitSnd z₂) j +
            α * (splitFst z₂ j - splitSnd z₂ j) - δk * (splitSnd z₂ j - y₀ j)) =
            -(gv (splitSnd z₁) j - gv (splitSnd z₂) j) + α * (splitFst z₁ j - splitFst z₂ j) -
            α * (splitSnd z₁ j - splitSnd z₂ j) + -(δk * (splitSnd z₁ j - splitSnd z₂ j)) := by ring
        rw [hrew]
        have ha := abs_add_le
          (-(gv (splitSnd z₁) j - gv (splitSnd z₂) j) + α * (splitFst z₁ j - splitFst z₂ j) -
            α * (splitSnd z₁ j - splitSnd z₂ j)) (-(δk * (splitSnd z₁ j - splitSnd z₂ j)))
        have hb := abs_sub
          (-(gv (splitSnd z₁) j - gv (splitSnd z₂) j) + α * (splitFst z₁ j - splitFst z₂ j))
          (α * (splitSnd z₁ j - splitSnd z₂ j))
        have hc := abs_add_le (-(gv (splitSnd z₁) j - gv (splitSnd z₂) j))
          (α * (splitFst z₁ j - splitFst z₂ j))
        rw [abs_neg, abs_mul, abs_of_pos hδk] at ha
        rw [abs_mul, abs_of_pos hα] at hb hc
        rw [abs_neg] at hc
        have hK : (Kw : ℝ) = Ku + Kv + 2 * α + δk := by
          change (Ku : ℝ) + (Kv : ℝ) + (2 * α + δk) = Ku + Kv + 2 * α + δk; ring
        nlinarith [Ku.coe_nonneg, dist_nonneg (x := z₁) (y := z₂)]
    have hstrict_w : ∀ z ∈ Metric.sphere z₀ rk, w z < w z₀ := fun z hz ↦ by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hx : dist (splitFst z) x₀ ≤ r := by
        rw [dist_eq_norm]
        exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
          have heq : (splitFst z - x₀) i = (z - z₀) (Fin.castAdd n i) := by
            simp [splitFst, z₀, joinPair]
          rw [heq]; exact ((norm_le_pi_norm (z - z₀) (Fin.castAdd n i)).trans hz.le).trans
            (min_le_left _ _)
      have hy : dist (splitSnd z) y₀ ≤ r := by
        rw [dist_eq_norm]
        exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
          have heq : (splitSnd z - y₀) i = (z - z₀) (Fin.natAdd n i) := by
            change z (Fin.natAdd n i) - y₀ i =
              z (Fin.natAdd n i) - Fin.addCases x₀ y₀ (Fin.natAdd n i)
            rw [Fin.addCases_right]
          rw [heq]; exact ((norm_le_pi_norm (z - z₀) (Fin.natAdd n i)).trans hz.le).trans
            (min_le_left _ _)
      have hm := hmax (splitFst z) (splitSnd z) hx hy
      have hne : splitFst z - x₀ ≠ 0 ∨ splitSnd z - y₀ ≠ 0 := by
        by_contra h; push Not at h
        have heq : z = z₀ := by
          rw [← joinPair_split z]; congr 1 <;> exact sub_eq_zero.mp (by tauto)
        rw [heq, sub_self, norm_zero] at hz; linarith
      have hpos : 0 < euclSq (splitFst z - x₀) + euclSq (splitSnd z - y₀) := by
        rcases hne with h1 | h2
        · exact add_pos_of_pos_of_nonneg
            (lt_of_le_of_ne (euclSq_nonneg _) (Ne.symm (by rwa [ne_eq, euclSq_eq_zero_iff])))
            (euclSq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (euclSq_nonneg _)
            (lt_of_le_of_ne (euclSq_nonneg _) (Ne.symm (by rwa [ne_eq, euclSq_eq_zero_iff])))
      have h0x : euclSq (x₀ - x₀) = 0 := by simp [euclSq]
      have h0y : euclSq (y₀ - y₀) = 0 := by simp [euclSq]
      dsimp [w]; simp only [z₀, splitFst_joinPair, splitSnd_joinPair, h0x, h0y]; nlinarith
    have ⟨z, hz_ball, hdu, hdv, hmax_z⟩ :
        ∃ z ∈ Metric.ball z₀ rk, DifferentiableAt ℝ gu (splitFst z) ∧
          DifferentiableAt ℝ gv (splitSnd z) ∧
          ∀ z' ∈ Metric.closedBall z₀ rk,
            w z' - dotProduct (gw z) z' ≤ w z - dotProduct (gw z) z := by
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨z₀, Metric.mem_ball_self hrk, ?_, ?_, fun z' _ ↦ by
          rw [show z' = z₀ from funext fun i ↦ Fin.elim0 i]⟩
        · have : gu = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
          rw [this]; exact differentiableAt_const 0
        · have : gv = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
          rw [this]; exact differentiableAt_const 0
      obtain ⟨z, hzb, hzN, _, hzm⟩ := jensen_contact_avoiding_null (by omega) hrk one_pos hw_d
        hgw_lip hstrict_w hNbad
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hzN
      exact ⟨z, hzb, hzN.1, hzN.2, hzm⟩
    set xk := splitFst z; set yk := splitSnd z
    set Xk := symmPart (clmToMatrix (fderiv ℝ gu xk))
    set Yk := symmPart (clmToMatrix (fderiv ℝ gv yk))
    have hju := memJet2_of_fderiv_grad hu hdu.hasFDerivAt
    have hjv := memJet2_of_fderiv_grad hv hdv.hasFDerivAt
    have hdx_lt : dist xk x₀ < rk := by
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball; rw [dist_eq_norm]
      refine (pi_norm_lt_iff hrk).mpr fun i ↦ ?_
      have heq : (xk - x₀) i = (z - z₀) (Fin.castAdd n i) := by
        simp [xk, splitFst, z₀, joinPair]
      rw [heq]; exact lt_of_le_of_lt (norm_le_pi_norm (z - z₀) (Fin.castAdd n i)) hz_ball
    have hdy_lt : dist yk y₀ < rk := by
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball; rw [dist_eq_norm]
      refine (pi_norm_lt_iff hrk).mpr fun i ↦ ?_
      have heq : (yk - y₀) i = (z - z₀) (Fin.natAdd n i) := by
        change z (Fin.natAdd n i) - y₀ i = z (Fin.natAdd n i) - Fin.addCases x₀ y₀ (Fin.natAdd n i)
        rw [Fin.addCases_right]
      rw [heq]; exact lt_of_le_of_lt (norm_le_pi_norm (z - z₀) (Fin.natAdd n i)) hz_ball
    have hblk : (Matrix.fromBlocks ((α + δk) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
        (-(α • 1)) ((α + δk) • 1) - Matrix.fromBlocks Xk 0 0 (-Yk)).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun s ↦ ?_⟩
      · refine Matrix.IsSymm.sub ?_ ?_
        · ext (i | i) (j | j) <;> simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
        · ext (i | i) (j | j)
          · exact congrFun (congrFun hju.1.1 i) j
          · simp [Matrix.transpose_apply]
          · simp [Matrix.transpose_apply]
          · exact congrArg Neg.neg (congrFun (congrFun hjv.2.1 i) j)
      · let a : Fin n → ℝ := fun i ↦ s (Sum.inl i)
        let b : Fin n → ℝ := fun i ↦ s (Sum.inr i)
        have hs_eq : s = Sum.elim a b := by funext i; cases i <;> rfl
        rw [hs_eq]
        have htest : quadForm Xk a - quadForm Yk b ≤
            (α + δk) * euclSq a - 2 * α * dotProduct a b + (α + δk) * euclSq b := by
          have hdir : ∀ η > 0, (1 / 2 : ℝ) * (quadForm Xk a - quadForm Yk b -
              ((α + δk) * euclSq a - 2 * α * dotProduct a b + (α + δk) * euclSq b)) ≤
              η * (euclSq a + euclSq b) := fun η hη ↦ by
            have htend : Tendsto (fun t : ℝ ↦ z + t • joinPair a b) (𝓝 (0 : ℝ)) (𝓝 z) := by
              have h1 : Tendsto (fun t : ℝ ↦ z + t • joinPair a b) (𝓝 (0 : ℝ))
                  (𝓝 (z + (0 : ℝ) • joinPair a b)) :=
                tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
              simpa using h1
            have ht_u : Tendsto (fun t : ℝ ↦ xk + t • a) (𝓝 (0 : ℝ)) (𝓝 xk) := by
              have h1 : Tendsto (fun t : ℝ ↦ xk + t • a) (𝓝 (0 : ℝ)) (𝓝 (xk + (0 : ℝ) • a)) :=
                tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
              simpa using h1
            have ht_v : Tendsto (fun t : ℝ ↦ yk + t • b) (𝓝 (0 : ℝ)) (𝓝 yk) := by
              have h1 : Tendsto (fun t : ℝ ↦ yk + t • b) (𝓝 (0 : ℝ)) (𝓝 (yk + (0 : ℝ) • b)) :=
                tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
              simpa using h1
            obtain ⟨t, ht_ne, ht_b, ht_ju, ht_jv⟩ :=
              ((eventually_nhdsWithin_of_forall fun r (hr : r ∈ ({(0 : ℝ)}ᶜ)) ↦ hr).and
                (nhdsWithin_le_nhds ((htend.eventually (Metric.isOpen_ball.mem_nhds hz_ball)).and
                  ((ht_u.eventually (hju.2.2 η hη)).and (ht_v.eventually (hjv.1.2 η hη)))))).exists
            have hmz := hmax_z (z + t • joinPair a b) (Metric.ball_subset_closedBall ht_b)
            have hfx : splitFst (z + t • joinPair a b) = xk + t • a := by
              funext i; simp [splitFst, joinPair, xk]
            have hfy : splitSnd (z + t • joinPair a b) = yk + t • b := by
              funext i
              change z (Fin.natAdd n i) + t * Fin.addCases a b (Fin.natAdd n i) = yk i + t * b i
              rw [Fin.addCases_right]; rfl
            dsimp [w] at hmz; rw [hfx, hfy] at hmz
            have hgw_d : dotProduct (gw z) (z + t • joinPair a b) - dotProduct (gw z) z =
                t * (dotProduct (gu xk) a - dotProduct (gv yk) b -
                  α * dotProduct (xk - yk) (a - b) -
                  δk * dotProduct (xk - x₀) a - δk * dotProduct (yk - y₀) b) := by
              rw [← dotProduct_sub, show z + t • joinPair a b - z = t • joinPair a b by abel,
                dotProduct_smul, smul_eq_mul]
              congr 1; simp only [gw, dotProduct_joinPair, sub_dotProduct, add_dotProduct,
                neg_dotProduct, smul_dotProduct, dotProduct_sub, smul_eq_mul]; ring
            have heu_diff : euclSq ((xk + t • a) - (yk + t • b)) =
                euclSq (xk - yk) + 2 * t * dotProduct (xk - yk) (a - b) +
                t ^ 2 * euclSq (a - b) := by
              simp only [euclSq, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            have heu_x : euclSq (xk + t • a - x₀) =
                euclSq (xk - x₀) + 2 * t * dotProduct (xk - x₀) a + t ^ 2 * euclSq a := by
              simp only [euclSq, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            have heu_y : euclSq (yk + t • b - y₀) =
                euclSq (yk - y₀) + 2 * t * dotProduct (yk - y₀) b + t ^ 2 * euclSq b := by
              simp only [euclSq, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            have heu_ab : euclSq (a - b) = euclSq a - 2 * dotProduct a b + euclSq b := by
              simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            rw [show xk + t • a - xk = t • a by abel] at ht_ju
            rw [show yk + t • b - yk = t • b by abel] at ht_jv
            have hq_s : ∀ M : Matrix (Fin n) (Fin n) ℝ, ∀ c : Fin n → ℝ,
                quadForm M (t • c) = t ^ 2 * quadForm M c := fun M c ↦ by
              simp only [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
                smul_eq_mul]; ring
            have hdp_s : ∀ c d : Fin n → ℝ, dotProduct c (t • d) = t * dotProduct c d :=
              fun c d ↦ by rw [dotProduct_smul, smul_eq_mul]
            have heu_s : ∀ c : Fin n → ℝ, euclSq (t • c) = t ^ 2 * euclSq c :=
              fun c ↦ by simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
            rw [hdp_s, hq_s, heu_s] at ht_ju ht_jv
            have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; exact pow_pos (abs_pos.mpr ht_ne) 2
            change u xk + t * dotProduct (gu xk) a + 1 / 2 * (t ^ 2 * quadForm Xk a) -
                η * (t ^ 2 * euclSq a) ≤ u (xk + t • a) at ht_ju
            change v (yk + t • b) ≤ v yk + t * dotProduct (gv yk) b +
                1 / 2 * (t ^ 2 * quadForm Yk b) + η * (t ^ 2 * euclSq b) at ht_jv
            rw [heu_diff, heu_x, heu_y, heu_ab] at hmz
            have hc1 : α / 2 * (2 * t * dotProduct (xk - yk) (a - b)) =
                t * (α * dotProduct (xk - yk) (a - b)) := by ring
            have hc2 : δk / 2 * (2 * t * dotProduct (xk - x₀) a) =
                t * (δk * dotProduct (xk - x₀) a) := by ring
            have hc3 : δk / 2 * (2 * t * dotProduct (yk - y₀) b) =
                t * (δk * dotProduct (yk - y₀) b) := by ring
            exact le_of_mul_le_mul_left
              (by linarith [hmz, hgw_d, ht_ju, ht_jv, hc1, hc2, hc3]) ht2
          by_contra hbad; push Not at hbad
          set D := quadForm Xk a - quadForm Yk b -
            ((α + δk) * euclSq a - 2 * α * dotProduct a b + (α + δk) * euclSq b)
          have hD : 0 < D := by dsimp [D]; linarith
          set η := D / (4 * (euclSq a + euclSq b + 1))
          have hη : 0 < η := div_pos hD (by linarith [euclSq_nonneg a, euclSq_nonneg b])
          have h1 := hdir η hη
          have h2 : η * (euclSq a + euclSq b) ≤ D / 4 :=
            (mul_le_mul_of_nonneg_left (by linarith : euclSq a + euclSq b ≤ euclSq a + euclSq b + 1)
              hη.le).trans_eq (by
                have hne : euclSq a + euclSq b + 1 ≠ 0 := by
                  linarith [euclSq_nonneg a, euclSq_nonneg b]
                dsimp [η]; field_simp [hne])
          linarith
        have hblk_eval : ∀ (P Q R S : Matrix (Fin n) (Fin n) ℝ),
            dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
            dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
              dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S ↦ by
          simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mulVec,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            mul_add, Finset.sum_add_distrib]
          ring
        rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hblk_eval, hblk_eval]
        simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
          dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul]
        have hab_c : dotProduct b a = dotProduct a b := dotProduct_comm b a
        simp only [quadForm, euclSq] at htest; rw [hab_c]; linarith
    exact ⟨xk, yk, Xk, Yk, hdx_lt, hdy_lt, hju.1, hjv.2,
      quadForm_bound_of_lipschitz hgu, quadForm_bound_of_lipschitz hgv, hblk⟩
  choose xs ys Xs Ys hdx hdy hXu hYv hXbd hYbd hblk using hstep
  obtain ⟨X, Y, φ, hφ_mono, hX_lim, hY_lim⟩ := matrix_pair_tendsto_subseq
    (by positivity) (by positivity) (fun k ↦ (hXu k).1) (fun k ↦ (hYv k).1) hXbd hYbd
  have hx_lim : Tendsto xs atTop (𝓝 x₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hdx k).trans <| (min_le_right _ _).trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    linarith [(div_lt_iff₀ hε).mp (hN.trans_le hk')]
  have hy_lim : Tendsto ys atTop (𝓝 y₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hdy k).trans <| (min_le_right _ _).trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    linarith [(div_lt_iff₀ hε).mp (hN.trans_le hk')]
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y ↦ (hv y).continuousAt
  have hx_sub := hx_lim.comp hφ_mono.tendsto_atTop
  have hy_sub := hy_lim.comp hφ_mono.tendsto_atTop
  have hp_eq : gu x₀ = gv y₀ := by
    have hf_d : HasFDerivAt (fun z : Fin (n + n) → ℝ ↦
        u (splitFst z) - v (splitSnd z) - (α / 2) * euclSq (splitFst z - splitSnd z))
        (dotCLM (joinPair (gu x₀ - α • (x₀ - y₀)) (-gv y₀ + α • (x₀ - y₀)))) z₀ := by
      let p1 : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
        { toFun := splitFst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let p2 : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
        { toFun := splitSnd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have h1 := (hu (splitFst z₀)).comp z₀ p1.hasFDerivAt
      have h2 := (hv (splitSnd z₀)).comp z₀ p2.hasFDerivAt
      have h3 := ((euclSq_hasFDerivAt (splitFst z₀ - splitSnd z₀)).comp z₀
        (p1.hasFDerivAt.sub p2.hasFDerivAt)).const_mul (α / 2)
      convert (h1.sub h2).sub h3 using 1
      · funext y; rfl
      · ext h
        have hj := dotProduct_joinPair (gu x₀ - α • (x₀ - y₀)) (-gv y₀ + α • (x₀ - y₀))
          (splitFst h) (splitSnd h)
        rw [joinPair_split h] at hj
        change dotProduct (joinPair (gu x₀ - α • (x₀ - y₀)) (-gv y₀ + α • (x₀ - y₀))) h =
          dotProduct (gu (splitFst z₀)) (splitFst h) - dotProduct (gv (splitSnd z₀)) (splitSnd h) -
          (α / 2) * dotProduct ((2 : ℝ) • (splitFst z₀ - splitSnd z₀)) (splitFst h - splitSnd h)
        rw [hj]; simp only [z₀, splitFst_joinPair, splitSnd_joinPair, sub_dotProduct,
          add_dotProduct, neg_dotProduct, smul_dotProduct, dotProduct_sub, smul_eq_mul]; ring
    have hloc : IsLocalMax (fun z : Fin (n + n) → ℝ ↦
        u (splitFst z) - v (splitSnd z) - (α / 2) * euclSq (splitFst z - splitSnd z)) z₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hx : dist (splitFst z) x₀ ≤ r := by
          rw [dist_eq_norm]
          exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
            have heq : (splitFst z - x₀) i = (z - z₀) (Fin.castAdd n i) := by
              simp [splitFst, z₀, joinPair]
            rw [heq]; exact (norm_le_pi_norm (z - z₀) (Fin.castAdd n i)).trans hz.le
        have hy : dist (splitSnd z) y₀ ≤ r := by
          rw [dist_eq_norm]
          exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
            have heq : (splitSnd z - y₀) i = (z - z₀) (Fin.natAdd n i) := by
              change z (Fin.natAdd n i) - y₀ i =
                z (Fin.natAdd n i) - Fin.addCases x₀ y₀ (Fin.natAdd n i)
              rw [Fin.addCases_right]
            rw [heq]; exact (norm_le_pi_norm (z - z₀) (Fin.natAdd n i)).trans hz.le
        simpa [z₀] using hmax (splitFst z) (splitSnd z) hx hy
    have hzero := hloc.hasFDerivAt_eq_zero hf_d
    funext i
    have h1 := congrArg (fun L : (Fin (n + n) → ℝ) →L[ℝ] ℝ ↦ L (joinPair (Pi.single i 1) 0)) hzero
    have h2 := congrArg (fun L : (Fin (n + n) → ℝ) →L[ℝ] ℝ ↦ L (joinPair 0 (Pi.single i 1))) hzero
    simp [dotCLM, dotProduct_joinPair, dotProduct_single] at h1 h2; linarith
  have hX_symm : X.IsSymm :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hX_lim (Filter.Eventually.of_forall fun j ↦ (hXu (φ j)).1)
  have hY_symm : Y.IsSymm :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hY_lim (Filter.Eventually.of_forall fun j ↦ (hYv (φ j)).1)
  have hδ_lim : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hblk_exact : (Matrix.fromBlocks (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
      (-(α • 1)) (α • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun s ↦ ?_⟩
    · refine Matrix.IsSymm.sub ?_ ?_
      · ext (i | i) (j | j) <;>
          simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
      · ext (i | i) (j | j)
        · exact congrFun (congrFun hX_symm i) j
        · simp [Matrix.transpose_apply]
        · simp [Matrix.transpose_apply]
        · exact congrArg Neg.neg (congrFun (congrFun hY_symm i) j)
    · have hcont_q : Continuous
          fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
          star s ⬝ᵥ (Matrix.fromBlocks ((α + q.2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
            (-(α • 1)) ((α + q.2) • 1) - Matrix.fromBlocks q.1.1 0 0 (-q.1.2)).mulVec s := by
        simp only [dotProduct, mulVec]; fun_prop
      have hlim :=
        hcont_q.continuousAt.tendsto.comp ((hX_lim.prodMk_nhds hY_lim).prodMk_nhds hδ_lim)
      simpa [add_zero] using ge_of_tendsto hlim
        (Filter.Eventually.of_forall fun j ↦
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hblk (φ j))).2 s)
  exact ⟨gu x₀, X, Y,
    ⟨xs ∘ φ, gu ∘ xs ∘ φ, Xs ∘ φ, fun j ↦ hXu (φ j), hx_sub,
      hu_cont.continuousAt.tendsto.comp hx_sub,
      hgu.continuous.continuousAt.tendsto.comp hx_sub, hX_lim⟩,
    ⟨ys ∘ φ, gv ∘ ys ∘ φ, Ys ∘ φ, fun j ↦ hYv (φ j), hy_sub,
      hv_cont.continuousAt.tendsto.comp hy_sub,
      hp_eq ▸ hgv.continuous.continuousAt.tendsto.comp hy_sub, hY_lim⟩,
    hblk_exact, crandall_ishii_block_imp_le hX_symm hY_symm hblk_exact⟩

/-- **Unconditional Diagonal Crandall–Ishii Lemma (`hCI` directly discharged):**
if `u, v : (Fin n → ℝ) → ℝ` are `C^{1,1}` and `u - v` attains a local maximum at `x₀`,
then unconditionally there exist `p, X, Y` with `memSuperjet2Closure u x₀ p X`,
`memSubjet2Closure v x₀ p Y`, and `(Y - X).PosSemidef`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, Unconditional diagonal Crandall–Ishii jet extraction" (relation := adapted)]
theorem crandall_ishii_diagonal_c11 {u v : (Fin n → ℝ) → ℝ}
    {gu gv : (Fin n → ℝ) → (Fin n → ℝ)} {Ku Kv : ℝ≥0} {x₀ : Fin n → ℝ}
    (hu : ∀ x, HasFDerivAt u (dotCLM (gu x)) x) (hv : ∀ y, HasFDerivAt v (dotCLM (gv y)) y)
    (hgu : LipschitzWith Ku gu) (hgv : LipschitzWith Kv gv)
    (hmax : IsLocalMax (fun x ↦ u x - v x) x₀) :
    ∃ (p : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ),
      memSuperjet2Closure u x₀ p X ∧ memSubjet2Closure v x₀ p Y ∧ (Y - X).PosSemidef := by
  obtain ⟨r₀, hr₀, hball_max⟩ := Metric.eventually_nhds_iff.mp hmax
  set r : ℝ := r₀ / 2; have hr : 0 < r := by positivity
  have hmax_cl : ∀ x ∈ Metric.closedBall x₀ r, u x - v x ≤ u x₀ - v x₀ := fun x hx ↦
    hball_max (lt_of_le_of_lt hx (by dsimp [r]; linarith))
  have hNbad : volume ({ x : Fin n → ℝ | ¬ DifferentiableAt ℝ gu x } ∪
      { x : Fin n → ℝ | ¬ DifferentiableAt ℝ gv x }) = 0 :=
    measure_union_null (ae_iff.mp (hgu.ae_differentiableAt (μ := volume)))
      (ae_iff.mp (hgv.ae_differentiableAt (μ := volume)))
  have hstep : ∀ k : ℕ, ∃ (xk : Fin n → ℝ) (Xk Yk : Matrix (Fin n) (Fin n) ℝ),
      dist xk x₀ < min r (1 / ((k : ℝ) + 1)) ∧
      memSuperjet2 u xk (gu xk) Xk ∧ memSubjet2 v xk (gv xk) Yk ∧
      (∀ w, |quadForm Xk w| ≤ (Ku : ℝ) * (Fintype.card (Fin n) : ℝ) * euclSq w) ∧
      (∀ w, |quadForm Yk w| ≤ (Kv : ℝ) * (Fintype.card (Fin n) : ℝ) * euclSq w) ∧
      (Yk + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) - Xk).PosSemidef := by
    intro k
    set δk : ℝ := 1 / ((k : ℝ) + 1); have hδk : 0 < δk := by positivity
    set rk : ℝ := min r δk; have hrk : 0 < rk := lt_min hr hδk
    let φk : (Fin n → ℝ) → ℝ := fun x ↦ u x - v x - (δk / 2) * euclSq (x - x₀)
    let gφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ gu x - gv x - δk • (x - x₀)
    have hφ_d : ∀ x, HasFDerivAt φk (dotCLM (gφ x)) x := fun x ↦ by
      have h3 := ((euclSq_hasFDerivAt (x - x₀)).comp x ((hasFDerivAt_id x).sub_const x₀)).const_mul
        (δk / 2)
      convert ((hu x).sub (hv x)).sub h3 using 1
      · funext y; rfl
      · ext h
        change dotProduct (gφ x) h = dotProduct (gu x) h - dotProduct (gv x) h -
          (δk / 2) * dotProduct ((2 : ℝ) • (x - x₀)) h
        simp only [gφ, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    set Kφ : ℝ≥0 := Ku + Kv + ⟨δk, hδk.le⟩
    have hgφ_lip : LipschitzWith Kφ gφ := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg Kφ.coe_nonneg dist_nonneg)).mpr fun i ↦ ?_
      simp only [gφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have ha := abs_add_le ((gu x₁ i - gu x₂ i) - (gv x₁ i - gv x₂ i)) (-(δk * (x₁ i - x₂ i)))
      have hb := abs_sub (gu x₁ i - gu x₂ i) (gv x₁ i - gv x₂ i)
      rw [abs_neg, abs_mul, abs_of_pos hδk] at ha
      have h1 : |gu x₁ i - gu x₂ i| ≤ Ku * dist x₁ x₂ :=
        (norm_le_pi_norm (gu x₁ - gu x₂) i).trans
          (by simpa [dist_eq_norm] using hgu.dist_le_mul x₁ x₂)
      have h2 : |gv x₁ i - gv x₂ i| ≤ Kv * dist x₁ x₂ :=
        (norm_le_pi_norm (gv x₁ - gv x₂) i).trans
          (by simpa [dist_eq_norm] using hgv.dist_le_mul x₁ x₂)
      have h3 : |x₁ i - x₂ i| ≤ dist x₁ x₂ :=
        (norm_le_pi_norm (x₁ - x₂) i).trans (by rw [dist_eq_norm])
      have hK : (Kφ : ℝ) = Ku + Kv + δk := by
        change ((Ku : ℝ) + (Kv : ℝ) + δk) = Ku + Kv + δk; rfl
      have hrew : (gu x₁ i - gv x₁ i - δk * (x₁ i - x₀ i)) -
          (gu x₂ i - gv x₂ i - δk * (x₂ i - x₀ i)) =
          (gu x₁ i - gu x₂ i) - (gv x₁ i - gv x₂ i) + -(δk * (x₁ i - x₂ i)) := by ring
      have h3' : δk * |x₁ i - x₂ i| ≤ δk * dist x₁ x₂ := mul_le_mul_of_nonneg_left h3 hδk.le
      have hsum : (Ku : ℝ) * dist x₁ x₂ + (Kv : ℝ) * dist x₁ x₂ + δk * dist x₁ x₂ =
          (Kφ : ℝ) * dist x₁ x₂ := by rw [hK]; ring
      rw [hrew]; linarith
    have hstrict : ∀ x ∈ Metric.sphere x₀ rk, φk x < φk x₀ := fun x hx ↦ by
      rw [Metric.mem_sphere] at hx
      have hcl : x ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall, hx]; exact min_le_left _ _
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ by rw [heq, dist_self] at hx; linarith
      have hpos : 0 < euclSq (x - x₀) :=
        lt_of_le_of_ne (euclSq_nonneg _) (Ne.symm (by rwa [ne_eq, euclSq_eq_zero_iff]))
      have hm := hmax_cl x hcl
      have h0 : euclSq (x₀ - x₀) = 0 := by simp [euclSq]
      dsimp [φk]; rw [h0]; nlinarith
    have ⟨xk, hxk_b, hdu, hdv, hxk_max⟩ :
        ∃ xk ∈ Metric.ball x₀ rk, DifferentiableAt ℝ gu xk ∧ DifferentiableAt ℝ gv xk ∧
          ∀ y ∈ Metric.closedBall x₀ rk,
            φk y - dotProduct (gφ xk) y ≤ φk xk - dotProduct (gφ xk) xk := by
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨x₀, Metric.mem_ball_self hrk, ?_, ?_, fun y _ ↦ by rw [Subsingleton.elim y x₀]⟩
        · have : gu = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
          rw [this]; exact differentiableAt_const 0
        · have : gv = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
          rw [this]; exact differentiableAt_const 0
      obtain ⟨x, hxb, hxN, _, hxm⟩ :=
        jensen_contact_avoiding_null (Nat.pos_of_ne_zero hn0) hrk one_pos hφ_d hgφ_lip hstrict hNbad
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hxN
      exact ⟨x, hxb, hxN.1, hxN.2, hxm⟩
    set Xk := symmPart (clmToMatrix (fderiv ℝ gu xk))
    set Yk := symmPart (clmToMatrix (fderiv ℝ gv xk))
    have hju := memJet2_of_fderiv_grad hu hdu.hasFDerivAt
    have hjv := memJet2_of_fderiv_grad hv hdv.hasFDerivAt
    have hpsd_k : (Yk + δk • (1 : Matrix (Fin n) (Fin n) ℝ) - Xk).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(hjv.2.1.add (Matrix.isSymm_one.smul δk)).sub hju.1.1, fun d ↦ ?_⟩
      have hdir : ∀ η > 0, (1 / 2 : ℝ) * (quadForm Xk d - quadForm Yk d - δk * euclSq d) ≤
          η * euclSq d := fun η hη ↦ by
        have htend : Tendsto (fun t : ℝ ↦ xk + t • d) (𝓝 (0 : ℝ)) (𝓝 xk) := by
          have h1 : Tendsto (fun t : ℝ ↦ xk + t • d) (𝓝 (0 : ℝ)) (𝓝 (xk + (0 : ℝ) • d)) :=
            tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
          simpa using h1
        obtain ⟨t, ht_ne, ht_b, ht_ju, ht_jv⟩ :=
          ((eventually_nhdsWithin_of_forall fun s (hs : s ∈ ({(0 : ℝ)}ᶜ)) ↦ hs).and
            (nhdsWithin_le_nhds ((htend.eventually (Metric.isOpen_ball.mem_nhds hxk_b)).and
              ((htend.eventually (hju.2.2 (η / 2) (by linarith))).and
                (htend.eventually (hjv.1.2 (η / 2) (by linarith))))))).exists
        have hmx := hxk_max (xk + t • d) (Metric.ball_subset_closedBall ht_b)
        rw [show xk + t • d - xk = t • d by abel] at ht_ju ht_jv
        have hq_s : ∀ M : Matrix (Fin n) (Fin n) ℝ, quadForm M (t • d) = t ^ 2 * quadForm M d :=
          fun M ↦ by
            simp only [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
        have hdp_s : ∀ c : Fin n → ℝ, dotProduct c (t • d) = t * dotProduct c d :=
          fun c ↦ by rw [dotProduct_smul, smul_eq_mul]
        have heu_s : euclSq (t • d) = t ^ 2 * euclSq d := by
          simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        rw [hdp_s, hq_s, heu_s] at ht_ju ht_jv
        have hg_d : dotProduct (gφ xk) (xk + t • d) - dotProduct (gφ xk) xk =
            t * (dotProduct (gu xk) d - dotProduct (gv xk) d - δk * dotProduct (xk - x₀) d) := by
          rw [← dotProduct_sub, show xk + t • d - xk = t • d by abel, dotProduct_smul, smul_eq_mul]
          congr 1; simp only [gφ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        have heu_x : euclSq (xk + t • d - x₀) =
            euclSq (xk - x₀) + 2 * t * dotProduct (xk - x₀) d + t ^ 2 * euclSq d := by
          simp only [euclSq, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        dsimp [φk] at hmx
        have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; exact pow_pos (abs_pos.mpr ht_ne) 2
        have hlin_c : (δk / 2) * (2 * t * dotProduct (xk - x₀) d) =
            t * (δk * dotProduct (xk - x₀) d) := by ring
        have h1 : t ^ 2 * ((1 / 2 : ℝ) * (quadForm Xk d - quadForm Yk d - δk * euclSq d)) ≤
            t ^ 2 * (η * euclSq d) := by
          change u xk + t * dotProduct (gu xk) d + 1 / 2 * (t ^ 2 * quadForm Xk d) -
              η / 2 * (t ^ 2 * euclSq d) ≤ u (xk + t • d) at ht_ju
          change v (xk + t • d) ≤ v xk + t * dotProduct (gv xk) d +
              1 / 2 * (t ^ 2 * quadForm Yk d) + η / 2 * (t ^ 2 * euclSq d) at ht_jv
          rw [heu_x] at hmx
          have hcancel :
              u xk - v xk - δk / 2 * (euclSq (xk - x₀) + 2 * t * dotProduct (xk - x₀) d +
                t ^ 2 * euclSq d) - (dotProduct (gφ xk) xk +
                t * (dotProduct (gu xk) d - dotProduct (gv xk) d -
                  δk * dotProduct (xk - x₀) d)) =
              u xk - v xk - δk / 2 * euclSq (xk - x₀) - dotProduct (gφ xk) xk -
                t * dotProduct (gu xk) d + t * dotProduct (gv xk) d -
                δk / 2 * (t ^ 2 * euclSq d) := by ring
          linarith [hmx, hg_d, ht_ju, ht_jv, hlin_c]
        exact le_of_mul_le_mul_left h1 ht2
      have hle : quadForm Xk d - quadForm Yk d - δk * euclSq d ≤ 0 := by
        by_contra hpos; push Not at hpos
        set D := quadForm Xk d - quadForm Yk d - δk * euclSq d
        have h1 := hdir (D / (4 * (euclSq d + 1))) (div_pos hpos (by linarith [euclSq_nonneg d]))
        have h2 : D / (4 * (euclSq d + 1)) * euclSq d ≤ D / 4 :=
          (mul_le_mul_of_nonneg_left (by linarith : euclSq d ≤ euclSq d + 1)
            (div_nonneg hpos.le (by linarith [euclSq_nonneg d]))).trans_eq
            (by field_simp [show euclSq d + 1 ≠ 0 by linarith [euclSq_nonneg d]])
        linarith
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp only [quadForm, euclSq] at hle; linarith
    exact ⟨xk, Xk, Yk, by simpa [Metric.mem_ball] using hxk_b, hju.1, hjv.2,
      quadForm_bound_of_lipschitz hgu, quadForm_bound_of_lipschitz hgv, hpsd_k⟩
  choose xs Xs Ys hdx hXu hYv hXbd hYbd hpsd using hstep
  obtain ⟨X, Y, φ, hφ_mono, hX_lim, hY_lim⟩ := matrix_pair_tendsto_subseq
    (by positivity) (by positivity) (fun k ↦ (hXu k).1) (fun k ↦ (hYv k).1) hXbd hYbd
  have hx_lim : Tendsto xs atTop (𝓝 x₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hdx k).trans <| (min_le_right _ _).trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    have hmul : 1 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (hN.trans_le hk')
    linarith
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y ↦ (hv y).continuousAt
  have hx_sub := hx_lim.comp hφ_mono.tendsto_atTop
  have hp_eq : gu x₀ = gv x₀ := by
    have hzero := hmax.hasFDerivAt_eq_zero ((hu x₀).sub (hv x₀))
    funext i
    have hi := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
    simp [dotCLM, dotProduct_single] at hi; linarith
  have hX_symm : X.IsSymm :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hX_lim (Filter.Eventually.of_forall fun j ↦ (hXu (φ j)).1)
  have hY_symm : Y.IsSymm :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hY_lim (Filter.Eventually.of_forall fun j ↦ (hYv (φ j)).1)
  have hδ_lim : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hXY : (Y - X).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hY_symm.sub hX_symm, fun d ↦ ?_⟩
    have hcont_q : Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
        star d ⬝ᵥ (q.1.2 + q.2 • (1 : Matrix (Fin n) (Fin n) ℝ) - q.1.1).mulVec d := by
      simp only [dotProduct, mulVec]; fun_prop
    have hlim := hcont_q.continuousAt.tendsto.comp ((hX_lim.prodMk_nhds hY_lim).prodMk_nhds hδ_lim)
    simpa [add_zero] using ge_of_tendsto hlim
      (Filter.Eventually.of_forall fun j ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd (φ j))).2 d)
  exact ⟨gu x₀, X, Y,
    ⟨xs ∘ φ, gu ∘ xs ∘ φ, Xs ∘ φ, fun j ↦ hXu (φ j), hx_sub,
      hu_cont.continuousAt.tendsto.comp hx_sub,
      hgu.continuous.continuousAt.tendsto.comp hx_sub, hX_lim⟩,
    ⟨xs ∘ φ, gv ∘ xs ∘ φ, Ys ∘ φ, fun j ↦ hYv (φ j), hx_sub,
      hv_cont.continuousAt.tendsto.comp hx_sub,
      hp_eq ▸ hgv.continuous.continuousAt.tendsto.comp hx_sub, hY_lim⟩,
    hXY⟩

/-- **Unconditional Second-Order Comparison Principle (NO `hCI` Hypothesis!):**
on any compact set `K ⊆ ℝⁿ` with open interior `K \ Γ`, for any jointly continuous strictly
proper degenerate-elliptic operator `F` and any `C^{1,1}` viscosity subsolution `u` and
supersolution `v` with `u ≤ v` on `Γ`, **`∀ x ∈ K, u x ≤ v x`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 3.3, Comparison principle with Crandall–Ishii discharged for C^{1,1} solutions"
  (relation := adapted)]
theorem second_order_comparison_no_hCI
    {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {γ : ℝ} (hProp : IsStrictlyProperWith γ F) (hEll : IsDegenerateElliptic F)
    (hF_cont : Continuous fun p : (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : (Fin n → ℝ) → ℝ} {gu gv : (Fin n → ℝ) → (Fin n → ℝ)} {Ku Kv : ℝ≥0}
    (hu : ∀ x, HasFDerivAt u (dotCLM (gu x)) x)
    (hv : ∀ y, HasFDerivAt v (dotCLM (gv y)) y)
    (hgu : LipschitzWith Ku gu) (hgv : LipschitzWith Kv gv)
    (hbdy : ∀ x ∈ Γ, u x ≤ v x)
    (hsub : IsVisc2Subsolution F (K \ Γ) u)
    (hsup : IsVisc2Supersolution F (K \ Γ) v) :
    ∀ x ∈ K, u x ≤ v x := by
  intro x₀ hx₀
  have hcont_uv : ContinuousOn (fun x ↦ u x - v x) K :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hu x).continuousAt.sub (hv x).continuousAt).continuousOn
  obtain ⟨xm, hxm_K, hxm_max⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hcont_uv
  by_contra hlt; push Not at hlt
  have hpos : v xm < u xm := by have := hxm_max hx₀; dsimp at this; linarith
  have hxm_int : xm ∈ K \ Γ := ⟨hxm_K, fun hmem ↦ by linarith [hbdy xm hmem]⟩
  have hloc : IsLocalMax (fun x ↦ u x - v x) xm :=
    Filter.eventually_of_mem (hopen.mem_nhds hxm_int) fun y hy ↦ hxm_max hy.1
  obtain ⟨p, X, Y, hXu, hYv, hXY⟩ := crandall_ishii_diagonal_c11 hu hv hgu hgv hloc
  have h1 : F xm (u xm) p X ≤ 0 := by
    obtain ⟨xs, ps, Xs, hJ, hxs, hu_lim, hps, hXs⟩ := hXu
    exact le_of_tendsto
      (hF_cont.continuousAt.tendsto.comp
        (hxs.prodMk_nhds (hu_lim.prodMk_nhds (hps.prodMk_nhds hXs))))
      ((hxs.eventually (hopen.mem_nhds hxm_int)).mono fun k hk ↦ hsub _ hk _ _ (hJ k))
  have h2 : 0 ≤ F xm (v xm) p Y := by
    obtain ⟨ys, ps, Ys, hJ, hys, hv_lim, hps, hYs⟩ := hYv
    exact ge_of_tendsto
      (hF_cont.continuousAt.tendsto.comp
        (hys.prodMk_nhds (hv_lim.prodMk_nhds (hps.prodMk_nhds hYs))))
      ((hys.eventually (hopen.mem_nhds hxm_int)).mono fun k hk ↦ hsup _ hk _ _ (hJ k))
  have h3 : F xm (v xm) p Y ≤ F xm (v xm) p X := hEll xm (v xm) p X Y hXY
  have h4 : γ * (u xm - v xm) ≤ F xm (u xm) p X - F xm (v xm) p X :=
    hProp.2 xm (v xm) (u xm) p X hpos.le
  have h5 : 0 < γ * (u xm - v xm) := mul_pos hProp.1 (sub_pos.mpr hpos)
  linarith

end CrandallIshiiTheorem

end OptimizationDynamics.PDE.Viscosity
