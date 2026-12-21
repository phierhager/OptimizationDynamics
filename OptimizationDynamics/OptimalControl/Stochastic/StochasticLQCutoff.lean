/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
public import OptimizationDynamics.OptimalControl.Stochastic.StochasticLyapunov

/-! # C² Quintic Radial Cutoff and Quadratic Test Functions for Stochastic LQ

Internal helper module providing the globally `C²` quintic Hermite cutoff `cutC2`,
compactly supported `C¹` matrix curve extension `matExt`, and `C^{1,2}_b` quadratic cutoff
test functions `quadCutoffData : MultiItoSmoothData d` used to deduce the quadratic Dynkin
formula in `StochasticLQ.lean` from `multi_sde_dynkin_trace`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section MultiLQSetup

variable {d k m : ℕ}

/-- Action of a real `r × c` matrix on `MultiState c` producing `MultiState r`. -/
def matMulState {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (x : MultiState c) : MultiState r :=
  WithLp.toLp 2 (M.mulVec (fun i ↦ x i))

/-- Matrix quadratic form `⟨x, M x⟩` on `MultiState d`. -/
def lqMatQuad (M : Matrix (Fin d) (Fin d) ℝ) (x : MultiState d) : ℝ :=
  ⟪x, matMulState M x⟫_ℝ

lemma matMulState_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (x : MultiState c) (i : Fin r) :
    matMulState M x i = ∑ j : Fin c, M i j * x j := rfl

lemma matMulState_zero {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matMulState M 0 = 0 := by
  ext i; simp [matMulState_apply]

lemma matMulState_add {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (x y : MultiState c) :
    matMulState M (x + y) = matMulState M x + matMulState M y := by
  ext i; simp [matMulState_apply, mul_add, Finset.sum_add_distrib]

lemma matMulState_sub {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (x y : MultiState c) :
    matMulState M (x - y) = matMulState M x - matMulState M y := by
  ext i; simp [matMulState_apply, mul_sub, Finset.sum_sub_distrib]

lemma matMulState_smul {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (a : ℝ) (x : MultiState c) :
    matMulState M (a • x) = a • matMulState M x := by
  ext i; simp [matMulState_apply, Finset.mul_sum, mul_left_comm]

lemma matMulState_norm_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (x : MultiState c) :
    ‖matMulState M x‖ ≤ frobNorm M * ‖x‖ := by
  have hsq : ‖matMulState M x‖ ^ 2 ≤ (frobNorm M * ‖x‖) ^ 2 := by
    rw [mul_pow, frobNorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin r, ‖matMulState M x i‖ ^ 2
        = ∑ i : Fin r, (∑ j : Fin c, M i j * x j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
      _ ≤ ∑ i : Fin r, (∑ j : Fin c, (M i j) ^ 2) * (∑ j : Fin c, (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
      _ = frobInner M M * ∑ j : Fin c, ‖x j‖ ^ 2 := by
          rw [← Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by rw [sq]
          · exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  exact (abs_le.mp (abs_le_of_sq_le_sq hsq (mul_nonneg (frobNorm_nonneg M) (norm_nonneg x)))).2

lemma matMulState_lipschitzWith {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    LipschitzWith (Real.toNNReal (frobNorm M)) (matMulState M) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← matMulState_sub,
      Real.coe_toNNReal _ (frobNorm_nonneg M)]
    exact matMulState_norm_le M (x - y)

/-- Continuous linear map induced by a matrix `M : Matrix (Fin r) (Fin c) ℝ`. -/
def matToCLM {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    MultiState c →L[ℝ] MultiState r :=
  LinearMap.mkContinuous
    { toFun := matMulState M
      map_add' := matMulState_add M
      map_smul' := fun a x ↦ by simpa using matMulState_smul M a x }
    (frobNorm M) (matMulState_norm_le M)

lemma matQuad_eq_dotProduct (M : Matrix (Fin d) (Fin d) ℝ) (x : MultiState d) :
    lqMatQuad M x = dotProduct (fun i ↦ x i) (M.mulVec (fun i ↦ x i)) := by
  simp only [lqMatQuad, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    matMulState_apply, Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma matQuad_nonneg_of_psd {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (x : MultiState d) : 0 ≤ lqMatQuad M x := by
  rw [matQuad_eq_dotProduct]; simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (fun i ↦ x i)

lemma matQuad_abs_le (M : Matrix (Fin d) (Fin d) ℝ) (x : MultiState d) :
    |lqMatQuad M x| ≤ frobNorm M * ‖x‖ ^ 2 := by
  calc |⟪x, matMulState M x⟫_ℝ|
      ≤ ‖x‖ * ‖matMulState M x‖ := abs_real_inner_le_norm x (matMulState M x)
    _ ≤ ‖x‖ * (frobNorm M * ‖x‖) := mul_le_mul_of_nonneg_left (matMulState_norm_le M x)
        (norm_nonneg x)
    _ = frobNorm M * ‖x‖ ^ 2 := by ring

lemma matQuad_symm_inner {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (x y : MultiState d) : ⟪matMulState M x, y⟫_ℝ = ⟪x, matMulState M y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    matMulState_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : M j i = M i j := hM.apply i j
  rw [hji]; ring

lemma matQuad_mul_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (P : Matrix (Fin r) (Fin r) ℝ) (x : MultiState c) :
    lqMatQuad (Mᵀ * P * M) x = lqMatQuad P (matMulState M x) := by
  rw [matQuad_eq_dotProduct, matQuad_eq_dotProduct]
  change dotProduct (fun i ↦ x i) ((Mᵀ * P * M).mulVec (fun i ↦ x i)) =
    dotProduct (M.mulVec (fun i ↦ x i)) (P.mulVec (M.mulVec (fun i ↦ x i)))
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

lemma matQuad_trace_eq (P : Matrix (Fin d) (Fin d) ℝ)
    (σ : Fin m → MultiState d) :
    Matrix.trace (P * ((Matrix.of fun r j ↦ σ j r) * (Matrix.of fun r j ↦ σ j r)ᵀ)) =
      ∑ j : Fin m, lqMatQuad P (σ j) := by
  calc Matrix.trace (P * ((Matrix.of fun r j ↦ σ j r) * (Matrix.of fun r j ↦ σ j r)ᵀ))
      = ∑ r : Fin d, ∑ c : Fin d, ∑ j : Fin m, P r c * (σ j c * σ j r) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Finset.mul_sum]
    _ = ∑ j : Fin m, ∑ r : Fin d, ∑ c : Fin d, P r c * (σ j c * σ j r) := by
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ j : Fin m, lqMatQuad P (σ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [lqMatQuad, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          matMulState_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

lemma matQuad_trace_eq_symm {P : Matrix (Fin d) (Fin d) ℝ} (_hP : P.IsSymm)
    (σ : Fin m → MultiState d) :
    (1 / 2 : ℝ) * Matrix.trace ((2 : ℝ) • P *
      ((Matrix.of fun r j ↦ σ j r) * (Matrix.of fun r j ↦ σ j r)ᵀ)) =
      ∑ j : Fin m, lqMatQuad P (σ j) := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  norm_num
  exact matQuad_trace_eq P σ

end MultiLQSetup

section QuadraticDynkin

variable {d : ℕ}

/-- Quintic Hermite bump polynomial `h(s) = s³ (10 - 15 s + 6 s²)`. -/
def quinticH (s : ℝ) : ℝ := s ^ 3 * (10 - 15 * s + 6 * s ^ 2)
/-- First derivative of `quinticH`: `h'(s) = 30 s² (1 - s)²`. -/
def quinticH' (s : ℝ) : ℝ := 30 * s ^ 2 * (1 - s) ^ 2
/-- Second derivative of `quinticH`: `h''(s) = 60 s (1 - s) (1 - 2 s)`. -/
def quinticH'' (s : ℝ) : ℝ := 60 * s * (1 - s) * (1 - 2 * s)

lemma hasDerivAt_quinticH (s : ℝ) : HasDerivAt quinticH (quinticH' s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by
    simpa using hasDerivAt_pow 3 s
  have h2 : HasDerivAt (fun x : ℝ ↦ 10 - 15 * x + 6 * x ^ 2) (-15 + 12 * s) s := by
    have ha : HasDerivAt (fun x : ℝ ↦ 10 - 15 * x) (-15) s := by
      simpa only [id_eq, zero_sub, mul_one] using
        (hasDerivAt_const s (10 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul (15 : ℝ))
    have hb : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 2) (12 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (6 : ℝ) using 1; ring
    exact ha.add hb
  exact (h1.mul h2).congr_deriv (by unfold quinticH'; ring)

lemma hasDerivAt_quinticH' (s : ℝ) : HasDerivAt quinticH' (quinticH'' s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 30 * x ^ 2) (60 * s) s := by
    convert (hasDerivAt_pow 2 s).const_mul (30 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - s)) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    convert hsub.pow 2 using 1; ring
  exact (h1.mul h2).congr_deriv (by unfold quinticH''; ring)

/-- Globally `C²` cutoff function `χ(r) = 1` for `r ≤ 1`, `χ(r) = 0` for `r ≥ 2`,
and `0 ≤ χ(r) ≤ 1` everywhere. -/
def cutC2 (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 else if 2 ≤ r then 0 else quinticH (2 - r)

/-- First derivative of the `C²` cutoff function `cutC2`. -/
def cutC2' (r : ℝ) : ℝ :=
  if r ≤ 1 then 0 else if 2 ≤ r then 0 else -quinticH' (2 - r)

/-- Second derivative of the `C²` cutoff function `cutC2`. -/
def cutC2'' (r : ℝ) : ℝ :=
  if r ≤ 1 then 0 else if 2 ≤ r then 0 else quinticH'' (2 - r)

lemma cutC2_bounds (r : ℝ) :
    0 ≤ cutC2 r ∧ cutC2 r ≤ 1 ∧ |cutC2' r| ≤ 2 ∧ |cutC2'' r| ≤ 10 := by
  unfold cutC2 cutC2' cutC2''
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    let s := 2 - r
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hq0 : 0 ≤ quinticH s := by
      unfold quinticH
      exact mul_nonneg (pow_nonneg hs0 3) (by nlinarith [sq_nonneg (s - 5 / 4)])
    have hq1 : quinticH s ≤ 1 := by
      unfold quinticH
      have hfac : 1 - s ^ 3 * (10 - 15 * s + 6 * s ^ 2) =
          (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by ring
      have hpos : 0 ≤ (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) :=
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) 3) (by nlinarith [sq_nonneg s])
      linarith
    have hqp : |(-quinticH' s)| ≤ 2 := by
      rw [abs_neg]; unfold quinticH'
      rw [abs_of_nonneg (by positivity)]
      have hmid : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hsq : (s * (1 - s)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hs0 (sub_nonneg.mpr hs1)) hmid 2
      nlinarith
    have hqpp : |quinticH'' s| ≤ 10 := by
      unfold quinticH''
      let t : ℝ := 2 * s - 1
      have hrew : 60 * s * (1 - s) * (1 - 2 * s) = -15 * t * (1 - t ^ 2) := by dsimp [t]; ring
      have hsq : (-15 * t * (1 - t ^ 2)) ^ 2 ≤ 10 ^ 2 := by
        have h1t : (1 - t ^ 2) ^ 2 * t ^ 2 ≤ 4 / 27 := by
          have : 4 / 27 - (1 - t ^ 2) ^ 2 * t ^ 2 =
              (t ^ 2 - 1 / 3) ^ 2 * (4 / 3 - t ^ 2) := by ring
          have ht2 : t ^ 2 ≤ 1 := by dsimp [t]; nlinarith
          nlinarith [sq_nonneg (t ^ 2 - 1 / 3)]
        nlinarith
      rw [hrew]
      nlinarith [sq_abs (-15 * t * (1 - t ^ 2)), abs_nonneg (-15 * t * (1 - t ^ 2))]
    exact ⟨hq0, hq1, hqp, hqpp⟩

lemma hasDerivAt_cutC2 (r : ℝ) : HasDerivAt cutC2 (cutC2' r) r := by
  by_cases h1 : r < 1
  · have hev : cutC2 =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h1) fun x (hx : x < 1) ↦ by
        simp [cutC2, le_of_lt hx]
    simpa [cutC2', le_of_lt h1] using (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : 2 < r
    · have hev : cutC2 =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) fun x (hx : 2 < x) ↦ by
          simp [cutC2, show ¬(x ≤ 1) by linarith, le_of_lt hx]
      simpa [cutC2', show ¬(r ≤ 1) by linarith, le_of_lt h2] using
        (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases heq1 : r = 1
      · subst heq1
        have hleft : HasDerivWithinAt cutC2 0 (Iic 1) 1 :=
          (hasDerivWithinAt_const 1 (Iic 1) (1 : ℝ)).congr_of_mem
            (fun x (hx : x ≤ 1) ↦ by simp [cutC2, hx]) (by simp)
        have hright : HasDerivWithinAt cutC2 0 (Ici 1) 1 := by
          have hd : HasDerivAt (fun x ↦ quinticH (2 - x)) (-quinticH' 1) 1 := by
            have h := (hasDerivAt_quinticH (2 - 1)).comp 1
              ((hasDerivAt_const 1 2).sub (hasDerivAt_id 1))
            simpa only [Function.comp_def, zero_sub, mul_neg, mul_one,
              show (2 : ℝ) - 1 = 1 by norm_num] using h
          have h0 : -quinticH' 1 = 0 := by simp [quinticH']
          rw [h0] at hd
          refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by norm_num [cutC2, quinticH])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
            self_mem_nhdsWithin] with x (hx2 : x < 2) (hx1 : 1 ≤ x)
          by_cases hxl : x = 1
          · subst hxl; norm_num [cutC2, quinticH]
          · simp [cutC2, not_le.mpr (lt_of_le_of_ne hx1 (Ne.symm hxl)), show ¬(2 ≤ x) by linarith]
        have := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
        simpa [cutC2'] using this
      · by_cases heq2 : r = 2
        · subst heq2
          have hright : HasDerivWithinAt cutC2 0 (Ici 2) 2 :=
            (hasDerivWithinAt_const 2 (Ici 2) (0 : ℝ)).congr_of_mem
              (fun x (hx : 2 ≤ x) ↦ by simp [cutC2, show ¬(x ≤ 1) by linarith, hx])
              (by norm_num [cutC2])
          have hleft : HasDerivWithinAt cutC2 0 (Iic 2) 2 := by
            have hd : HasDerivAt (fun x ↦ quinticH (2 - x)) (-quinticH' 0) 2 := by
              have h := (hasDerivAt_quinticH (2 - 2)).comp 2
                ((hasDerivAt_const 2 2).sub (hasDerivAt_id 2))
              simpa only [Function.comp_def, zero_sub, mul_neg, mul_one, sub_self] using h
            have h0 : -quinticH' 0 = 0 := by simp [quinticH']
            rw [h0] at hd
            refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by norm_num [cutC2, quinticH])
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
              self_mem_nhdsWithin] with x (hx1 : 1 < x) (hx2 : x ≤ 2)
            by_cases hxl : x = 2
            · subst hxl; norm_num [cutC2, quinticH]
            · simp [cutC2, show ¬(x ≤ 1) by linarith, not_le.mpr (lt_of_le_of_ne hx2 hxl)]
          have := hleft.union hright
          rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
          simpa [cutC2'] using this
        · have hr1 : 1 < r := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm heq1)
          have hr2 : r < 2 := lt_of_le_of_ne (le_of_not_gt h2) heq2
          have hd : HasDerivAt (fun x ↦ quinticH (2 - x)) (-quinticH' (2 - r)) r := by
            have h := (hasDerivAt_quinticH (2 - r)).comp r
              ((hasDerivAt_const r 2).sub (hasDerivAt_id r))
            simpa only [Function.comp_def, mul_neg, mul_one, zero_sub] using h
          have hev : cutC2 =ᶠ[𝓝 r] fun x ↦ quinticH (2 - x) :=
            Filter.eventually_of_mem (Ioo_mem_nhds hr1 hr2) fun x hx ↦ by
              simp [cutC2, show ¬(x ≤ 1) by linarith [hx.1], show ¬(2 ≤ x) by linarith [hx.2]]
          simpa [cutC2', show ¬(r ≤ 1) by linarith, show ¬(2 ≤ r) by linarith] using
            hd.congr_of_eventuallyEq hev

lemma hasDerivAt_cutC2' (r : ℝ) : HasDerivAt cutC2' (cutC2'' r) r := by
  by_cases h1 : r < 1
  · have hev : cutC2' =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h1) fun x (hx : x < 1) ↦ by
        simp [cutC2', le_of_lt hx]
    simpa [cutC2'', le_of_lt h1] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : 2 < r
    · have hev : cutC2' =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) fun x (hx : 2 < x) ↦ by
          simp [cutC2', show ¬(x ≤ 1) by linarith, le_of_lt hx]
      simpa [cutC2'', show ¬(r ≤ 1) by linarith, le_of_lt h2] using
        (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases heq1 : r = 1
      · subst heq1
        have hleft : HasDerivWithinAt cutC2' 0 (Iic 1) 1 :=
          (hasDerivWithinAt_const 1 (Iic 1) (0 : ℝ)).congr_of_mem
            (fun x (hx : x ≤ 1) ↦ by simp [cutC2', hx]) (by simp)
        have hright : HasDerivWithinAt cutC2' 0 (Ici 1) 1 := by
          have hd : HasDerivAt (fun x ↦ -quinticH' (2 - x)) (quinticH'' 1) 1 := by
            have h := ((hasDerivAt_quinticH' (2 - 1)).comp 1
              ((hasDerivAt_const 1 2).sub (hasDerivAt_id 1))).neg
            simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, zero_sub, neg_neg,
              show (2 : ℝ) - 1 = 1 by norm_num] using h
          have h0 : quinticH'' 1 = 0 := by simp [quinticH'']
          rw [h0] at hd
          refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by norm_num [cutC2', quinticH'])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
            self_mem_nhdsWithin] with x (hx2 : x < 2) (hx1 : 1 ≤ x)
          by_cases hxl : x = 1
          · subst hxl; norm_num [cutC2', quinticH']
          · simp [cutC2', not_le.mpr (lt_of_le_of_ne hx1 (Ne.symm hxl)), show ¬(2 ≤ x) by linarith]
        have := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
        simpa [cutC2''] using this
      · by_cases heq2 : r = 2
        · subst heq2
          have hright : HasDerivWithinAt cutC2' 0 (Ici 2) 2 :=
            (hasDerivWithinAt_const 2 (Ici 2) (0 : ℝ)).congr_of_mem
              (fun x (hx : 2 ≤ x) ↦ by simp [cutC2', show ¬(x ≤ 1) by linarith, hx])
              (by norm_num [cutC2'])
          have hleft : HasDerivWithinAt cutC2' 0 (Iic 2) 2 := by
            have hd : HasDerivAt (fun x ↦ -quinticH' (2 - x)) (quinticH'' 0) 2 := by
              have h := ((hasDerivAt_quinticH' (2 - 2)).comp 2
                ((hasDerivAt_const 2 2).sub (hasDerivAt_id 2))).neg
              simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, zero_sub, neg_neg,
                sub_self] using h
            have h0 : quinticH'' 0 = 0 := by simp [quinticH'']
            rw [h0] at hd
            refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by norm_num [cutC2', quinticH'])
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
              self_mem_nhdsWithin] with x (hx1 : 1 < x) (hx2 : x ≤ 2)
            by_cases hxl : x = 2
            · subst hxl; norm_num [cutC2', quinticH']
            · simp [cutC2', show ¬(x ≤ 1) by linarith, not_le.mpr (lt_of_le_of_ne hx2 hxl)]
          have := hleft.union hright
          rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
          simpa [cutC2''] using this
        · have hr1 : 1 < r := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm heq1)
          have hr2 : r < 2 := lt_of_le_of_ne (le_of_not_gt h2) heq2
          have hd : HasDerivAt (fun x ↦ -quinticH' (2 - x)) (quinticH'' (2 - r)) r := by
            have h := ((hasDerivAt_quinticH' (2 - r)).comp r
              ((hasDerivAt_const r 2).sub (hasDerivAt_id r))).neg
            simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, zero_sub, neg_neg] using h
          have hev : cutC2' =ᶠ[𝓝 r] fun x ↦ -quinticH' (2 - x) :=
            Filter.eventually_of_mem (Ioo_mem_nhds hr1 hr2) fun x hx ↦ by
              simp [cutC2', show ¬(x ≤ 1) by linarith [hx.1], show ¬(2 ≤ x) by linarith [hx.2]]
          simpa [cutC2'', show ¬(r ≤ 1) by linarith, show ¬(2 ≤ r) by linarith] using
            hd.congr_of_eventuallyEq hev

lemma continuous_cutC2 : Continuous cutC2 :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_cutC2 r).continuousAt

lemma continuous_cutC2' : Continuous cutC2' :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_cutC2' r).continuousAt

lemma continuous_cutC2'' : Continuous cutC2'' := by
  have h1 : ∀ r, ContinuousAt cutC2'' r := fun r ↦ by
    by_cases h1 : r < 1
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds h1)
        fun x (hx : x < 1) ↦ by simp [cutC2'', le_of_lt hx])
    · by_cases h2 : 2 < r
      · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Ioi_mem_nhds h2)
          fun x (hx : 2 < x) ↦ by simp [cutC2'', show ¬(x ≤ 1) by linarith, le_of_lt hx])
      · by_cases heq1 : r = 1
        · subst heq1
          have hcont : Continuous (fun x : ℝ ↦ quinticH'' (2 - x)) := by
            unfold quinticH''; fun_prop
          refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
          · exact (continuousWithinAt_const (b := (0 : ℝ))).congr
              (fun x (hx : x < 1) ↦ by simp [cutC2'', le_of_lt hx]) (by simp [cutC2''])
          · refine (hcont.continuousAt.continuousWithinAt.mono
              (Ioi_subset_Ici_self)).congr_of_eventuallyEq
              ?_ (by norm_num [cutC2'', quinticH''])
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
              self_mem_nhdsWithin] with x (hx2 : x < 2) (hx1 : 1 < x)
            simp [cutC2'', show ¬(x ≤ 1) by linarith, show ¬(2 ≤ x) by linarith]
        · by_cases heq2 : r = 2
          · subst heq2
            have hcont : Continuous (fun x : ℝ ↦ quinticH'' (2 - x)) := by
              unfold quinticH''; fun_prop
            refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
            · refine (hcont.continuousAt.continuousWithinAt.mono (Iio_subset_Iic_self)
                ).congr_of_eventuallyEq ?_ (by norm_num [cutC2'', quinticH''])
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
                self_mem_nhdsWithin] with x (hx1 : 1 < x) (hx2 : x < 2)
              simp [cutC2'', show ¬(x ≤ 1) by linarith, show ¬(2 ≤ x) by linarith]
            · exact (continuousWithinAt_const (b := (0 : ℝ))).congr
                (fun x (hx : 2 < x) ↦ by simp [cutC2'', show ¬(x ≤ 1) by linarith, le_of_lt hx])
                (by norm_num [cutC2''])
          · have hr1 : 1 < r := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm heq1)
            have hr2 : r < 2 := lt_of_le_of_ne (le_of_not_gt h2) heq2
            have hcont : Continuous (fun x : ℝ ↦ quinticH'' (2 - x)) := by
              unfold quinticH''; fun_prop
            exact hcont.continuousAt.congr (Filter.eventually_of_mem (Ioo_mem_nhds hr1 hr2)
              fun x hx ↦ by simp [cutC2'', show ¬(x ≤ 1) by linarith [hx.1],
                show ¬(2 ≤ x) by linarith [hx.2]])
  exact continuous_iff_continuousAt.mpr h1

/-- Globally `C¹` time extension of a `C¹` matrix curve on `[0, T]` with compactly supported
bounded values and derivative (multiplied by `cutC2` outside `[0, T]`). -/
def matExt (T : ℝ) (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if t ≤ 0 then cutC2 (1 - t) • (P 0 + t • P' 0)
  else if T ≤ t then cutC2 (1 + (t - T)) • (P T + (t - T) • P' T)
  else P t

/-- Derivative of the globally `C¹` compactly supported matrix extension `matExt`. -/
def matExt' (T : ℝ) (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if t ≤ 0 then (-cutC2' (1 - t)) • (P 0 + t • P' 0) + cutC2 (1 - t) • P' 0
  else if T ≤ t then cutC2' (1 + (t - T)) • (P T + (t - T) • P' T) + cutC2 (1 + (t - T)) • P' T
  else P' t

lemma matExt_eq_on {T : ℝ} (hT : 0 ≤ T) (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : matExt T P P' t = P t := by
  unfold matExt
  by_cases h0 : t ≤ 0
  · have : t = 0 := le_antisymm h0 ht.1
    subst this; simp [cutC2]
  · by_cases h1 : T ≤ t
    · have : t = T := le_antisymm ht.2 h1
      subst this; simp [h0, cutC2]
    · simp [h0, h1]

lemma matExt'_eq_on {T : ℝ} (hT : 0 ≤ T) (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : matExt' T P P' t = P' t := by
  unfold matExt'
  by_cases h0 : t ≤ 0
  · have : t = 0 := le_antisymm h0 ht.1
    subst this; simp [cutC2, cutC2']
  · by_cases h1 : T ≤ t
    · have : t = T := le_antisymm ht.2 h1
      subst this; simp [h0, cutC2, cutC2']
    · simp [h0, h1]

lemma matExt_hasDerivAt {T : ℝ} (hT : 0 < T)
    {P P' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hder : ∀ t ∈ Icc 0 T, MatHasDerivWithinAt P (P' t) (Icc 0 T) t) (t : ℝ)
    (i j : Fin d) :
    HasDerivAt (fun u ↦ matExt T P P' u i j) (matExt' T P P' t i j) t := by
  have hleft_ext : ∀ s, HasDerivAt (fun u ↦ cutC2 (1 - u) * (P 0 i j + u * P' 0 i j))
      ((-cutC2' (1 - s)) * (P 0 i j + s * P' 0 i j) + cutC2 (1 - s) * P' 0 i j) s := fun s ↦ by
    have hc : HasDerivAt (fun u ↦ cutC2 (1 - u)) (-cutC2' (1 - s)) s := by
      have h := (hasDerivAt_cutC2 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using h
    have hp : HasDerivAt (fun u ↦ P 0 i j + u * P' 0 i j) (P' 0 i j) s := by
      simpa using ((hasDerivAt_id s).mul_const (P' 0 i j)).const_add (P 0 i j)
    exact hc.mul hp
  have hright_ext : ∀ s, HasDerivAt (fun u ↦ cutC2 (1 + (u - T)) * (P T i j + (u - T) * P' T i j))
      (cutC2' (1 + (s - T)) * (P T i j + (s - T) * P' T i j) +
        cutC2 (1 + (s - T)) * P' T i j) s := fun s ↦ by
    have hc : HasDerivAt (fun u ↦ cutC2 (1 + (u - T))) (cutC2' (1 + (s - T))) s := by
      have h := (hasDerivAt_cutC2 (1 + (s - T))).comp s
        (((hasDerivAt_id s).fun_sub (hasDerivAt_const s T)).const_add 1)
      simpa only [Function.comp_def, id_eq, sub_zero, mul_one] using h
    have hp : HasDerivAt (fun u ↦ P T i j + (u - T) * P' T i j) (P' T i j) s := by
      have h1 := ((hasDerivAt_id s).fun_sub (hasDerivAt_const s T)).mul_const (P' T i j)
      simpa using h1.const_add (P T i j)
    exact hc.mul hp
  by_cases h0 : t < 0
  · have hev : (fun u ↦ matExt T P P' u i j) =ᶠ[𝓝 t]
        fun u ↦ cutC2 (1 - u) * (P 0 i j + u * P' 0 i j) :=
      Filter.eventually_of_mem (Iio_mem_nhds h0) fun u (hu : u < 0) ↦ by
        simp [matExt, le_of_lt hu]
    exact ((hleft_ext t).congr_of_eventuallyEq hev).congr_deriv (by
      simp only [matExt', le_of_lt h0, ↓reduceIte, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul])
  · by_cases h1 : T < t
    · have hev : (fun u ↦ matExt T P P' u i j) =ᶠ[𝓝 t]
          fun u ↦ cutC2 (1 + (u - T)) * (P T i j + (u - T) * P' T i j) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h1) fun u (hu : T < u) ↦ by
          simp [matExt, show ¬(u ≤ 0) by linarith, le_of_lt hu]
      exact ((hright_ext t).congr_of_eventuallyEq hev).congr_deriv (by
        simp only [matExt', show ¬(t ≤ 0) by linarith, le_of_lt h1, ↓reduceIte,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul])
    · by_cases heq0 : t = 0
      · subst heq0
        have hl : HasDerivWithinAt (fun u ↦ matExt T P P' u i j) (P' 0 i j) (Iic 0) 0 := by
          have hd := hleft_ext 0
          rw [show cutC2 (1 - 0) = 1 by simp [cutC2],
            show cutC2' (1 - 0) = 0 by simp [cutC2']] at hd
          have hd' : HasDerivAt (fun u ↦ cutC2 (1 - u) * (P 0 i j + u * P' 0 i j)) (P' 0 i j) 0 :=
            hd.congr_deriv (by ring)
          exact hd'.hasDerivWithinAt.congr_of_mem
            (fun u (hu : u ≤ 0) ↦ by simp [matExt, hu]) (by simp)
        have hr : HasDerivWithinAt (fun u ↦ matExt T P P' u i j) (P' 0 i j) (Ici 0) 0 := by
          have hd := (hder 0 ⟨le_rfl, hT.le⟩ i j).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
          refine hd.congr_of_eventuallyEq ?_ (congrFun (congrFun
            (matExt_eq_on hT.le P P' ⟨le_rfl, hT.le⟩) i) j)
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hT), self_mem_nhdsWithin] with
            u (huT : u < T) (hu0 : 0 ≤ u)
          exact congrFun (congrFun (matExt_eq_on hT.le P P' ⟨hu0, huT.le⟩) i) j
        have := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
        simpa [matExt', cutC2, cutC2'] using this
      · by_cases heqT : t = T
        · have htT : t = T := heqT
          rw [htT]
          have hr : HasDerivWithinAt (fun u ↦ matExt T P P' u i j) (P' T i j) (Ici T) T := by
            have hd := hright_ext T
            rw [show cutC2 (1 + (T - T)) = 1 by simp [cutC2],
              show cutC2' (1 + (T - T)) = 0 by simp [cutC2']] at hd
            have hd' : HasDerivAt (fun u ↦ cutC2 (1 + (u - T)) * (P T i j + (u - T) * P' T i j))
                (P' T i j) T := hd.congr_deriv (by ring)
            exact hd'.hasDerivWithinAt.congr_of_mem
              (fun u (hu : T ≤ u) ↦ by simp [matExt, show ¬(u ≤ 0) by linarith, hu])
              (by simp)
          have hl : HasDerivWithinAt (fun u ↦ matExt T P P' u i j) (P' T i j) (Iic T) T := by
            have hd := (hder T ⟨hT.le, le_rfl⟩ i j).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)
            refine hd.congr_of_eventuallyEq ?_ (congrFun (congrFun
              (matExt_eq_on hT.le P P' ⟨hT.le, le_rfl⟩) i) j)
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT),
              self_mem_nhdsWithin] with u (hu0 : 0 < u) (huT : u ≤ T)
            exact congrFun (congrFun (matExt_eq_on hT.le P P' ⟨hu0.le, huT⟩) i) j
          have := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
          simpa [matExt', show ¬(T ≤ 0) by linarith, cutC2, cutC2'] using this
        · have ht0 : 0 < t := lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm heq0)
          have htT : t < T := lt_of_le_of_ne (le_of_not_gt h1) heqT
          have hd := (hder t ⟨ht0.le, htT.le⟩ i j).hasDerivAt (Icc_mem_nhds ht0 htT)
          have hev : (fun u ↦ matExt T P P' u i j) =ᶠ[𝓝 t] fun u ↦ P u i j :=
            Filter.eventually_of_mem (Ioo_mem_nhds ht0 htT) fun u hu ↦
              congrFun (congrFun (matExt_eq_on hT.le P P' ⟨hu.1.le, hu.2.le⟩) i) j
          simpa [matExt', show ¬(t ≤ 0) by linarith, show ¬(T ≤ t) by linarith] using
            hd.congr_of_eventuallyEq hev

lemma matExt_norm_bound {T : ℝ} (hT : 0 ≤ T)
    {P P' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPc : ContinuousOn P (Icc 0 T)) (hP'c : ContinuousOn P' (Icc 0 T)) :
    Continuous (matExt T P P') ∧ Continuous (matExt' T P P') ∧
    ∃ M ≥ (0 : ℝ), ∀ t : ℝ, frobNorm (matExt T P P' t) ≤ M ∧ frobNorm (matExt' T P P' t) ≤ M := by
  have hbd_c : ∀ {f : ℝ → Matrix (Fin d) (Fin d) ℝ}, ContinuousOn f (Icc 0 T) →
      ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, frobNorm (f t) ≤ M := fun {f} hf ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_frobNorm.comp_continuousOn hf)).isBounded.subset_closedBall 0
    refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have h1 := hM ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    change ‖frobNorm (f t)‖ ≤ M at h1
    rw [Real.norm_of_nonneg (frobNorm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨MP, hMP_nn, hMP⟩ := hbd_c hPc
  obtain ⟨MP', hMP'_nn, hMP'⟩ := hbd_c hP'c
  let M : ℝ := 3 * (MP + MP')
  have hsmul_bd : ∀ (a : ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
      frobNorm (a • A) = |a| * frobNorm A := fun a A ↦ by
    simp only [frobNorm, frobInner, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin d, ∑ j : Fin d, a * A i j * (a * A i j) =
        a ^ 2 * ∑ i : Fin d, ∑ j : Fin d, A i j * A i j := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  have hcont_ext : Continuous (matExt T P P') := by
    have hL : Continuous (fun u : ℝ ↦ cutC2 (1 - u) • (P 0 + u • P' 0)) :=
      (continuous_cutC2.comp (continuous_const.sub continuous_id)).smul
        (continuous_const.add (continuous_id.smul continuous_const))
    have hR : Continuous (fun u : ℝ ↦ cutC2 (1 + (u - T)) • (P T + (u - T) • P' T)) :=
      (continuous_cutC2.comp (continuous_const.add (continuous_id.sub continuous_const))).smul
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    by_cases h0 : t < 0
    · exact hL.continuousAt.congr (Filter.eventually_of_mem (Iio_mem_nhds h0)
        fun u (hu : u < 0) ↦ by simp [matExt, le_of_lt hu])
    · by_cases h1 : T < t
      · exact hR.continuousAt.congr (Filter.eventually_of_mem (Ioi_mem_nhds h1)
          fun u (hu : T < u) ↦ by simp [matExt, show ¬(u ≤ 0) by linarith, le_of_lt hu])
      · by_cases hT0 : T = 0
        · have ht0 : t = 0 := by linarith
          rw [ht0]
          refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
          · exact hL.continuousAt.continuousWithinAt.congr
              (fun u (hu : u < 0) ↦ by simp [matExt, le_of_lt hu])
              (by simp [matExt, cutC2])
          · exact hR.continuousAt.continuousWithinAt.congr
              (fun u (hu : 0 < u) ↦ by
                simp [matExt, hT0, show ¬(u ≤ 0) by linarith, le_of_lt hu])
              (by simp [matExt, hT0, cutC2])
        · have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
          by_cases heq0 : t = 0
          · rw [heq0]
            refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
            · exact hL.continuousAt.continuousWithinAt.congr
                (fun u (hu : u < 0) ↦ by simp [matExt, le_of_lt hu]) (by simp [matExt, cutC2])
            · have hc : ContinuousWithinAt P (Ioi 0) 0 :=
                ((hPc 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hTp)).mono
                  Ioi_subset_Ici_self
              exact hc.congr_of_eventuallyEq (by
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hTp),
                  self_mem_nhdsWithin] with u (huT : u < T) (hu0 : 0 < u)
                exact matExt_eq_on hT P P' ⟨hu0.le, huT.le⟩)
                (matExt_eq_on hT P P' ⟨le_rfl, hT⟩)
          · by_cases heqT : t = T
            · rw [heqT]
              refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
              · have hc : ContinuousWithinAt P (Iio T) T :=
                  ((hPc T ⟨hT, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hTp)).mono
                    Iio_subset_Iic_self
                exact hc.congr_of_eventuallyEq (by
                  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hTp),
                    self_mem_nhdsWithin] with u (hu0 : 0 < u) (huT : u < T)
                  exact matExt_eq_on hT P P' ⟨hu0.le, huT.le⟩)
                  (matExt_eq_on hT P P' ⟨hT, le_rfl⟩)
              · exact hR.continuousAt.continuousWithinAt.congr
                  (fun u (hu : T < u) ↦ by simp [matExt, show ¬(u ≤ 0) by linarith, le_of_lt hu])
                  (by simp [matExt, show ¬(T ≤ 0) by linarith, cutC2])
            · have ht0 : 0 < t := lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm heq0)
              have htT : t < T := lt_of_le_of_ne (le_of_not_gt h1) heqT
              exact ((hPc t ⟨ht0.le, htT.le⟩).continuousAt (Icc_mem_nhds ht0 htT)).congr
                (Filter.eventually_of_mem (Ioo_mem_nhds ht0 htT) fun u hu ↦
                  (matExt_eq_on hT P P' ⟨hu.1.le, hu.2.le⟩).symm)
  have hcont_ext' : Continuous (matExt' T P P') := by
    have hL : Continuous (fun u : ℝ ↦
        (-cutC2' (1 - u)) • (P 0 + u • P' 0) + cutC2 (1 - u) • P' 0) :=
      ((continuous_cutC2'.comp (continuous_const.sub continuous_id)).neg.smul
        (continuous_const.add (continuous_id.smul continuous_const))).add
        ((continuous_cutC2.comp (continuous_const.sub continuous_id)).smul continuous_const)
    have hR : Continuous (fun u : ℝ ↦
        cutC2' (1 + (u - T)) • (P T + (u - T) • P' T) + cutC2 (1 + (u - T)) • P' T) :=
      ((continuous_cutC2'.comp (continuous_const.add (continuous_id.sub continuous_const))).smul
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))).add
        ((continuous_cutC2.comp (continuous_const.add (continuous_id.sub continuous_const))).smul
          continuous_const)
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    by_cases h0 : t < 0
    · exact hL.continuousAt.congr (Filter.eventually_of_mem (Iio_mem_nhds h0)
        fun u (hu : u < 0) ↦ by simp [matExt', le_of_lt hu])
    · by_cases h1 : T < t
      · exact hR.continuousAt.congr (Filter.eventually_of_mem (Ioi_mem_nhds h1)
          fun u (hu : T < u) ↦ by simp [matExt', show ¬(u ≤ 0) by linarith, le_of_lt hu])
      · by_cases hT0 : T = 0
        · have ht0 : t = 0 := by linarith
          rw [ht0]
          refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
          · exact hL.continuousAt.continuousWithinAt.congr
              (fun u (hu : u < 0) ↦ by simp [matExt', le_of_lt hu])
              (by simp [matExt', cutC2, cutC2'])
          · exact hR.continuousAt.continuousWithinAt.congr
              (fun u (hu : 0 < u) ↦ by
                simp [matExt', hT0, show ¬(u ≤ 0) by linarith, le_of_lt hu])
              (by simp [matExt', hT0, cutC2, cutC2'])
        · have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
          by_cases heq0 : t = 0
          · rw [heq0]
            refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
            · exact hL.continuousAt.continuousWithinAt.congr
                (fun u (hu : u < 0) ↦ by simp [matExt', le_of_lt hu])
                (by simp [matExt', cutC2, cutC2'])
            · have hc : ContinuousWithinAt P' (Ioi 0) 0 :=
                ((hP'c 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hTp)).mono
                  Ioi_subset_Ici_self
              exact hc.congr_of_eventuallyEq (by
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hTp),
                  self_mem_nhdsWithin] with u (huT : u < T) (hu0 : 0 < u)
                exact matExt'_eq_on hT P P' ⟨hu0.le, huT.le⟩)
                (matExt'_eq_on hT P P' ⟨le_rfl, hT⟩)
          · by_cases heqT : t = T
            · rw [heqT]
              refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
              · have hc : ContinuousWithinAt P' (Iio T) T :=
                  ((hP'c T ⟨hT, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hTp)).mono
                    Iio_subset_Iic_self
                exact hc.congr_of_eventuallyEq (by
                  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hTp),
                    self_mem_nhdsWithin] with u (hu0 : 0 < u) (huT : u < T)
                  exact matExt'_eq_on hT P P' ⟨hu0.le, huT.le⟩)
                  (matExt'_eq_on hT P P' ⟨hT, le_rfl⟩)
              · exact hR.continuousAt.continuousWithinAt.congr
                  (fun u (hu : T < u) ↦ by simp [matExt', show ¬(u ≤ 0) by linarith, le_of_lt hu])
                  (by simp [matExt', show ¬(T ≤ 0) by linarith, cutC2, cutC2'])
            · have ht0 : 0 < t := lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm heq0)
              have htT : t < T := lt_of_le_of_ne (le_of_not_gt h1) heqT
              exact ((hP'c t ⟨ht0.le, htT.le⟩).continuousAt (Icc_mem_nhds ht0 htT)).congr
                (Filter.eventually_of_mem (Ioo_mem_nhds ht0 htT) fun u hu ↦
                  (matExt'_eq_on hT P P' ⟨hu.1.le, hu.2.le⟩).symm)
  refine ⟨hcont_ext, hcont_ext', M, by dsimp [M]; positivity, fun t ↦ ?_⟩
  by_cases h0 : t ≤ 0
  · simp only [matExt, matExt', h0, ↓reduceIte]
    have hb := cutC2_bounds (1 - t)
    by_cases hfar : 2 ≤ 1 - t
    · simp only [cutC2, cutC2', hfar, show ¬(1 - t ≤ 1) by linarith, ↓reduceIte,
        zero_smul, neg_zero, add_zero, frobNorm_zero]
      exact ⟨by dsimp [M]; positivity, by dsimp [M]; positivity⟩
    · have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hlin : frobNorm (P 0 + t • P' 0) ≤ MP + MP' :=
        (frobNorm_add_le _ _).trans (add_le_add (hMP 0 ⟨le_rfl, hT⟩) (by
          rw [hsmul_bd]; nlinarith [hMP' 0 ⟨le_rfl, hT⟩, frobNorm_nonneg (P' 0)]))
      constructor
      · rw [hsmul_bd, abs_of_nonneg hb.1]
        nlinarith [frobNorm_nonneg (P 0 + t • P' 0), hb.2.1]
      · refine (frobNorm_add_le _ _).trans ?_
        rw [hsmul_bd, hsmul_bd, abs_neg, abs_of_nonneg hb.1]
        nlinarith [hb.2.1, hb.2.2.1, hMP' 0 ⟨le_rfl, hT⟩, frobNorm_nonneg (P 0 + t • P' 0),
          frobNorm_nonneg (P' 0)]
  · by_cases h1 : T ≤ t
    · simp only [matExt, matExt', h0, h1, ↓reduceIte]
      have hb := cutC2_bounds (1 + (t - T))
      by_cases hfar : 2 ≤ 1 + (t - T)
      · simp only [cutC2, cutC2', hfar, show ¬(1 + (t - T) ≤ 1) by linarith, ↓reduceIte,
          zero_smul, add_zero, frobNorm_zero]
        exact ⟨by dsimp [M]; positivity, by dsimp [M]; positivity⟩
      · have ht1 : |t - T| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hlin : frobNorm (P T + (t - T) • P' T) ≤ MP + MP' :=
          (frobNorm_add_le _ _).trans (add_le_add (hMP T ⟨hT, le_rfl⟩) (by
            rw [hsmul_bd]; nlinarith [hMP' T ⟨hT, le_rfl⟩, frobNorm_nonneg (P' T)]))
        constructor
        · rw [hsmul_bd, abs_of_nonneg hb.1]
          nlinarith [frobNorm_nonneg (P T + (t - T) • P' T), hb.2.1]
        · refine (frobNorm_add_le _ _).trans ?_
          rw [hsmul_bd, hsmul_bd, abs_of_nonneg hb.1]
          nlinarith [hb.2.1, hb.2.2.1, hMP' T ⟨hT, le_rfl⟩,
            frobNorm_nonneg (P T + (t - T) • P' T), frobNorm_nonneg (P' T)]
    · have htI : t ∈ Icc 0 T := ⟨le_of_not_ge h0, le_of_not_ge h1⟩
      simp only [matExt, matExt', h0, h1, ↓reduceIte]
      constructor
      · linarith [hMP t htI, hMP'_nn]
      · linarith [hMP' t htI, hMP_nn]

/-- Real-linear inner-product bilinear map `MultiState d →L[ℝ] MultiState d →L[ℝ] ℝ`. -/
noncomputable def innerBL (d : ℕ) : MultiState d →L[ℝ] MultiState d →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (MultiState d)).toContinuousLinearMap

@[simp] lemma innerBL_apply (x y : MultiState d) : innerBL d x y = ⟪x, y⟫_ℝ := rfl

private lemma hasFDerivAt_normSq_div {R : ℝ} (x : MultiState d) :
    HasFDerivAt (fun y : MultiState d ↦ ‖y‖ ^ 2 / R ^ 2) ((2 / R ^ 2) • innerBL d x) x := by
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (R ^ 2)⁻¹
  have hfun : (fun y : MultiState d ↦ (R ^ 2)⁻¹ * ⟪id y, id y⟫_ℝ) =
      fun y ↦ ‖y‖ ^ 2 / R ^ 2 := by
    ext y; simp only [id_eq, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [hfun] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerBL_apply,
    smul_eq_mul, fderivInnerCLM_apply, id_eq]
  rw [real_inner_comm x v]; ring

private lemma hasFDerivAt_matQuad_symm {P : Matrix (Fin d) (Fin d) ℝ} (hPs : P.IsSymm)
    (x : MultiState d) :
    HasFDerivAt (fun y : MultiState d ↦ lqMatQuad P y)
      ((2 : ℝ) • innerBL d (matMulState P x)) x := by
  have h := (hasFDerivAt_id x).inner ℝ ((matToCLM P).hasFDerivAt)
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_apply, innerBL_apply,
    smul_eq_mul, fderivInnerCLM_apply, id_eq]
  have hsym := matQuad_symm_inner hPs x v
  change ⟪x, matMulState P v⟫_ℝ + ⟪v, matMulState P x⟫_ℝ = 2 * ⟪matMulState P x, v⟫_ℝ
  rw [← hsym, real_inner_comm v (matMulState P x)]; ring

private lemma quadCutoff_fxx_opNorm_le {P : Matrix (Fin d) (Fin d) ℝ} {M R : ℝ}
    (hM_nn : 0 ≤ M) (hPM : frobNorm P ≤ M) (hR : 1 ≤ R) (x : MultiState d) :
    ‖(cutC2 (‖x‖ ^ 2 / R ^ 2) * 2) • ((innerBL d).comp (matToCLM P)) +
      (cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2)) •
        (ContinuousLinearMap.smulRight (innerBL d x) (innerBL d (matMulState P x))) +
      (cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2)) •
        (ContinuousLinearMap.smulRight (innerBL d (matMulState P x)) (innerBL d x)) +
      (cutC2'' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 4) * lqMatQuad P x) •
        (ContinuousLinearMap.smulRight (innerBL d x) (innerBL d x)) +
      (cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad P x) • (innerBL d)‖ ≤ 202 * M := by
  by_cases hfar : 2 * R ^ 2 ≤ ‖x‖ ^ 2
  · have hr2 : 2 ≤ ‖x‖ ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hfar
    simp only [cutC2, cutC2', cutC2'', hr2, show ¬(‖x‖ ^ 2 / R ^ 2 ≤ 1) by linarith,
      ↓reduceIte, zero_mul, zero_smul, add_zero, norm_zero]
    positivity
  · push Not at hfar
    have hb := cutC2_bounds (‖x‖ ^ 2 / R ^ 2)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, innerBL_apply, smul_eq_mul]
    have hpx := (matMulState_norm_le P x).trans (mul_le_mul_of_nonneg_right hPM (norm_nonneg x))
    have hpv := (matMulState_norm_le P v).trans (mul_le_mul_of_nonneg_right hPM (norm_nonneg v))
    have hq := (matQuad_abs_le P x).trans (mul_le_mul_of_nonneg_right hPM (sq_nonneg _))
    have hdiv1 : ‖x‖ ^ 2 / R ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hdiv2 : ‖x‖ ^ 4 / R ^ 4 ≤ 4 := by
      calc ‖x‖ ^ 4 / R ^ 4 = (‖x‖ ^ 2 / R ^ 2) ^ 2 := by ring
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hdiv1 2
        _ = 4 := by norm_num
    have hvw : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg v) (norm_nonneg w)
    have hmv : ‖(matToCLM P) v‖ ≤ M * ‖v‖ := hpv
    have hb1 : |cutC2 (‖x‖ ^ 2 / R ^ 2) * 2 * ⟪(matToCLM P) v, w⟫_ℝ| ≤ 2 * M * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc _ ≤ 1 * 2 * (M * ‖v‖ * ‖w‖) := by
            gcongr
            · exact hb.2.1
            · exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right hmv (norm_nonneg w))
        _ = 2 * M * (‖v‖ * ‖w‖) := by ring
    have hb2 : |cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2) *
        (⟪x, v⟫_ℝ * ⟪matMulState P x, w⟫_ℝ)| ≤ 16 * M * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / R ^ 2)]
      calc _ ≤ 2 * (4 / R ^ 2) * ((‖x‖ * ‖v‖) * (M * ‖x‖ * ‖w‖)) := by
            gcongr
            · exact hb.2.2.1
            · exact abs_real_inner_le_norm x v
            · exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right hpx (norm_nonneg w))
        _ = 8 * M * (‖x‖ ^ 2 / R ^ 2) * (‖v‖ * ‖w‖) := by ring
        _ ≤ 16 * M * (‖v‖ * ‖w‖) := by nlinarith [mul_nonneg hM_nn hvw]
    have hb3 : |cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2) *
        (⟪matMulState P x, v⟫_ℝ * ⟪x, w⟫_ℝ)| ≤ 16 * M * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / R ^ 2)]
      calc _ ≤ 2 * (4 / R ^ 2) * ((M * ‖x‖ * ‖v‖) * (‖x‖ * ‖w‖)) := by
            gcongr
            · exact hb.2.2.1
            · exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right hpx (norm_nonneg v))
            · exact abs_real_inner_le_norm x w
        _ = 8 * M * (‖x‖ ^ 2 / R ^ 2) * (‖v‖ * ‖w‖) := by ring
        _ ≤ 16 * M * (‖v‖ * ‖w‖) := by nlinarith [mul_nonneg hM_nn hvw]
    have hb4 : |cutC2'' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 4) * lqMatQuad P x *
        (⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ)| ≤ 160 * M * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / R ^ 4)]
      calc _ ≤ 10 * (4 / R ^ 4) * (M * ‖x‖ ^ 2) * ((‖x‖ * ‖v‖) * (‖x‖ * ‖w‖)) := by
            gcongr
            · exact hb.2.2.2
            · exact abs_real_inner_le_norm x v
            · exact abs_real_inner_le_norm x w
        _ = 40 * M * (‖x‖ ^ 4 / R ^ 4) * (‖v‖ * ‖w‖) := by ring
        _ ≤ 160 * M * (‖v‖ * ‖w‖) := by nlinarith [mul_nonneg hM_nn hvw]
    have hb5 : |cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad P x * ⟪v, w⟫_ℝ| ≤
        8 * M * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / R ^ 2)]
      calc _ ≤ 2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * (‖v‖ * ‖w‖) := by
            gcongr
            · exact hb.2.2.1
            · exact abs_real_inner_le_norm v w
        _ = 4 * M * (‖x‖ ^ 2 / R ^ 2) * (‖v‖ * ‖w‖) := by ring
        _ ≤ 8 * M * (‖v‖ * ‖w‖) := by nlinarith [mul_nonneg hM_nn hvw]
    have hsum : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
      fun a b c d e ↦ by
        linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
          abs_add_le (a + b) c, abs_add_le a b]
    linarith [hsum
      (cutC2 (‖x‖ ^ 2 / R ^ 2) * 2 * ⟪(matToCLM P) v, w⟫_ℝ)
      (cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2) * (⟪x, v⟫_ℝ * ⟪matMulState P x, w⟫_ℝ))
      (cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2) * (⟪matMulState P x, v⟫_ℝ * ⟪x, w⟫_ℝ))
      (cutC2'' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 4) * lqMatQuad P x * (⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ))
      (cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad P x * ⟪v, w⟫_ℝ)]

/-- Smooth compactly supported `C^{1,2}_b` radial cutoff `F_R(t, x) = χ(‖x‖² / R²) ⟨x, P(t) x⟩`
for a globally `C¹` bounded symmetric matrix curve `P`. -/
def quadCutoffData {P P' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPs : ∀ t, (P t).IsSymm)
    (hPc : Continuous P) (hP'c : Continuous P')
    (hder : ∀ t i j, HasDerivAt (fun s ↦ P s i j) (P' t i j) t)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ t, frobNorm (P t) ≤ M ∧ frobNorm (P' t) ≤ M)
    {R : ℝ} (hR : 1 ≤ R) : MultiItoSmoothData d where
  f t x := cutC2 (‖x‖ ^ 2 / R ^ 2) * lqMatQuad (P t) x
  ft t x := cutC2 (‖x‖ ^ 2 / R ^ 2) * lqMatQuad (P' t) x
  fx t x :=
    (cutC2 (‖x‖ ^ 2 / R ^ 2) * 2) • (innerBL d (matMulState (P t) x)) +
    (cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad (P t) x) • (innerBL d x)
  fxx t x :=
    (cutC2 (‖x‖ ^ 2 / R ^ 2) * 2) • ((innerBL d).comp (matToCLM (P t))) +
    (cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2)) •
      (ContinuousLinearMap.smulRight (innerBL d x) (innerBL d (matMulState (P t) x))) +
    (cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2)) •
      (ContinuousLinearMap.smulRight (innerBL d (matMulState (P t) x)) (innerBL d x)) +
    (cutC2'' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 4) * lqMatQuad (P t) x) •
      (ContinuousLinearMap.smulRight (innerBL d x) (innerBL d x)) +
    (cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad (P t) x) • (innerBL d)
  hasDerivAt_t t x := by
    have hq : HasDerivAt (fun s ↦ lqMatQuad (P s) x) (lqMatQuad (P' t) x) t := by
      simp only [matQuad_eq_dotProduct, dotProduct, Matrix.mulVec]
      exact HasDerivAt.fun_sum fun i _ ↦ (HasDerivAt.fun_sum fun j _ ↦
        ((hder t i j).mul_const (x j))).const_mul (x i)
    exact hq.const_mul (cutC2 (‖x‖ ^ 2 / R ^ 2))
  hasFDerivAt_x t x := by
    have hns := hasFDerivAt_normSq_div (R := R) x
    have hc : HasFDerivAt (fun y : MultiState d ↦ cutC2 (‖y‖ ^ 2 / R ^ 2))
        ((cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2)) • innerBL d x) x := by
      have h0 := (hasDerivAt_cutC2 (‖x‖ ^ 2 / R ^ 2)).hasFDerivAt.comp x hns
      exact h0.congr_fderiv (by
        ext v; simp only [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, innerBL_apply, smul_eq_mul]; ring)
    have hq := hasFDerivAt_matQuad_symm (hPs t) x
    exact (hc.mul hq).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, innerBL_apply, smul_eq_mul]; ring)
  hasFDerivAt_xx t x := by
    have hns := hasFDerivAt_normSq_div (R := R) x
    have hc0 : HasFDerivAt (fun y : MultiState d ↦ cutC2 (‖y‖ ^ 2 / R ^ 2) * 2)
        ((cutC2' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 2)) • innerBL d x) x := by
      have h0 := (hasDerivAt_cutC2 (‖x‖ ^ 2 / R ^ 2)).hasFDerivAt.comp x hns
      exact (h0.mul_const 2).congr_fderiv (by
        ext v; simp only [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, innerBL_apply, smul_eq_mul]; ring)
    have hq := hasFDerivAt_matQuad_symm (hPs t) x
    have hc1 : HasFDerivAt (fun y : MultiState d ↦ cutC2' (‖y‖ ^ 2 / R ^ 2) * (2 / R ^ 2))
        ((cutC2'' (‖x‖ ^ 2 / R ^ 2) * (4 / R ^ 4)) • innerBL d x) x := by
      have h0 := (hasDerivAt_cutC2' (‖x‖ ^ 2 / R ^ 2)).hasFDerivAt.comp x hns
      exact (h0.mul_const (2 / R ^ 2)).congr_fderiv (by
        ext v; simp only [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, innerBL_apply, smul_eq_mul]; ring)
    have ht1 := hc0.smul (((innerBL d).comp (matToCLM (P t))).hasFDerivAt)
    have ht2 := (hc1.mul hq).smul (innerBL d).hasFDerivAt
    exact (ht1.add ht2).congr_fderiv (by
      ext v w
      simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, innerBL_apply, smul_eq_mul, matToCLM,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      ring)
  continuous_ft :=
    (continuous_cutC2.comp ((continuous_snd.norm.pow 2).div_const _)).mul
      (continuous_iff_continuousAt.mpr fun _ ↦ by
        have h : Continuous (fun q : ℝ × MultiState d ↦ lqMatQuad (P' q.1) q.2) := by
          simp only [matQuad_eq_dotProduct, dotProduct, Matrix.mulVec]
          exact continuous_finsetSum _ fun i _ ↦
            ((EuclideanSpace.proj i).continuous.comp continuous_snd).mul
              (continuous_finsetSum _ fun j _ ↦
                ((continuous_mat_entry i j).comp (hP'c.comp continuous_fst)).mul
                  ((EuclideanSpace.proj j).continuous.comp continuous_snd))
        exact h.continuousAt)
  continuous_fx := by
    have hP_cont : Continuous (fun q : ℝ × MultiState d ↦ matMulState (P q.1) q.2) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by
          change Continuous (fun q : ℝ × MultiState d ↦ ∑ j : Fin d, P q.1 i j * q.2 j)
          exact continuous_finsetSum _ fun j _ ↦
            ((continuous_mat_entry i j).comp (hPc.comp continuous_fst)).mul
              ((EuclideanSpace.proj j).continuous.comp continuous_snd))
    have hQ_cont : Continuous (fun q : ℝ × MultiState d ↦ lqMatQuad (P q.1) q.2) :=
      continuous_snd.inner hP_cont
    have hr : Continuous (fun q : ℝ × MultiState d ↦ ‖q.2‖ ^ 2 / R ^ 2) :=
      (continuous_snd.norm.pow 2).div_const _
    exact (((continuous_cutC2.comp hr).mul continuous_const).smul
      ((innerBL d).continuous.comp hP_cont)).add
      ((((continuous_cutC2'.comp hr).mul continuous_const).mul hQ_cont).smul
        ((innerBL d).continuous.comp continuous_snd))
  continuous_fxx := by
    have hP_cont : Continuous (fun q : ℝ × MultiState d ↦ matMulState (P q.1) q.2) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by
          change Continuous (fun q : ℝ × MultiState d ↦ ∑ j : Fin d, P q.1 i j * q.2 j)
          exact continuous_finsetSum _ fun j _ ↦
            ((continuous_mat_entry i j).comp (hPc.comp continuous_fst)).mul
              ((EuclideanSpace.proj j).continuous.comp continuous_snd))
    have hM_cont : Continuous (fun q : ℝ × MultiState d ↦ matToCLM (P q.1)) := by
      refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      let N : ℝ := (d : ℝ) * (d : ℝ) + 1
      have hN : 0 < N := by positivity
      have hδ_ex : ∀ i j, ∃ δ > 0, ∀ t : ℝ, dist t p.1 < δ → |P t i j - P p.1 i j| < ε / N :=
        fun i j ↦ Metric.continuousAt_iff.mp
          (((continuous_mat_entry i j).comp hPc).continuousAt (x := p.1)) (ε / N) (by positivity)
      choose δ hδ_pos hδ using hδ_ex
      by_cases hd : Nonempty (Fin d × Fin d)
      · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ
          (fun x : Fin d × Fin d ↦ δ x.1 x.2) ⟨hd.some, Finset.mem_univ _⟩
        refine ⟨δ p₀.1 p₀.2, hδ_pos p₀.1 p₀.2, fun q hq ↦ ?_⟩
        rw [dist_eq_norm]
        have hd1 : dist q.1 p.1 < δ p₀.1 p₀.2 :=
          (max_lt_iff.mp (by simpa [Prod.dist_eq] using hq)).1
        have hsub : ‖matToCLM (P q.1) - matToCLM (P p.1)‖ ≤ frobNorm (P q.1 - P p.1) :=
          ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg _) fun v ↦ by
            have heq : (matToCLM (P q.1) - matToCLM (P p.1)) v = matMulState (P q.1 - P p.1) v := by
              ext i
              change ∑ j : Fin d, P q.1 i j * v j - ∑ j : Fin d, P p.1 i j * v j =
                ∑ j : Fin d, (P q.1 i j - P p.1 i j) * v j
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [heq]; exact matMulState_norm_le (P q.1 - P p.1) v
        refine hsub.trans_lt ?_
        calc frobNorm (P q.1 - P p.1)
            ≤ ∑ i : Fin d, ∑ j : Fin d, |P q.1 i j - P p.1 i j| := frobNorm_le_sum_entry_abs _
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ε / N := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦
                (hδ i j q.1 (hd1.trans_le (hp₀ (i, j) (Finset.mem_univ _)))).le
          _ = ((d : ℝ) * (d : ℝ)) * (ε / N) := by simp; ring
          _ < N * (ε / N) := mul_lt_mul_of_pos_right (by dsimp [N]; linarith) (by positivity)
          _ = ε := mul_div_cancel₀ ε hN.ne'
      · refine ⟨1, one_pos, fun q _ ↦ ?_⟩
        have : P q.1 = P p.1 := by ext i j; exact (hd ⟨(i, j)⟩).elim
        simpa [this] using hε
    have hQ_cont : Continuous (fun q : ℝ × MultiState d ↦ lqMatQuad (P q.1) q.2) :=
      continuous_snd.inner hP_cont
    have hr : Continuous (fun q : ℝ × MultiState d ↦ ‖q.2‖ ^ 2 / R ^ 2) :=
      (continuous_snd.norm.pow 2).div_const _
    have hinner_s : Continuous (fun q : ℝ × MultiState d ↦ innerBL d q.2) :=
      (innerBL d).continuous.comp continuous_snd
    have hinner_p : Continuous (fun q : ℝ × MultiState d ↦ innerBL d (matMulState (P q.1) q.2)) :=
      (innerBL d).continuous.comp hP_cont
    have hsr : Continuous (fun p : (MultiState d →L[ℝ] ℝ) × (MultiState d →L[ℝ] ℝ) ↦
        ContinuousLinearMap.smulRight p.1 p.2) :=
      (ContinuousLinearMap.smulRightL ℝ (MultiState d)
        (MultiState d →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
    have hcompL : Continuous (fun A : MultiState d →L[ℝ] MultiState d ↦
        (innerBL d).comp A) :=
      (ContinuousLinearMap.compL ℝ (MultiState d) (MultiState d)
        (MultiState d →L[ℝ] ℝ) (innerBL d)).continuous
    exact (((((continuous_cutC2.comp hr).mul continuous_const).smul (hcompL.comp hM_cont)).add
      (((continuous_cutC2'.comp hr).mul continuous_const).smul
        (hsr.comp (hinner_s.prodMk hinner_p)))).add
      (((continuous_cutC2'.comp hr).mul continuous_const).smul
        (hsr.comp (hinner_p.prodMk hinner_s)))).add
      ((((continuous_cutC2''.comp hr).mul continuous_const).mul hQ_cont).smul
        (hsr.comp (hinner_s.prodMk hinner_s))) |>.add
      ((((continuous_cutC2'.comp hr).mul continuous_const).mul hQ_cont).smul continuous_const)
  bound := 1000 * (M + 1) * R ^ 2
  bound_nonneg := by positivity
  ft_bound t x := by
    by_cases hfar : 2 * R ^ 2 ≤ ‖x‖ ^ 2
    · have hr2 : 2 ≤ ‖x‖ ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hfar
      simp only [cutC2, hr2, show ¬(‖x‖ ^ 2 / R ^ 2 ≤ 1) by linarith, ↓reduceIte,
        zero_mul, abs_zero]
      positivity
    · push Not at hfar
      have hb := cutC2_bounds (‖x‖ ^ 2 / R ^ 2)
      rw [abs_mul, abs_of_nonneg hb.1]
      calc cutC2 (‖x‖ ^ 2 / R ^ 2) * |lqMatQuad (P' t) x|
          ≤ 1 * (M * ‖x‖ ^ 2) := mul_le_mul hb.2.1
            ((matQuad_abs_le _ _).trans (mul_le_mul_of_nonneg_right (hM t).2 (sq_nonneg _)))
            (abs_nonneg _) zero_le_one
        _ ≤ 1000 * (M + 1) * R ^ 2 := by nlinarith
  fx_bound t x := by
    by_cases hfar : 2 * R ^ 2 ≤ ‖x‖ ^ 2
    · have hr2 : 2 ≤ ‖x‖ ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hfar
      simp only [cutC2, cutC2', hr2, show ¬(‖x‖ ^ 2 / R ^ 2 ≤ 1) by linarith, ↓reduceIte,
        zero_mul, zero_smul, add_zero, norm_zero]
      positivity
    · push Not at hfar
      have hb := cutC2_bounds (‖x‖ ^ 2 / R ^ 2)
      have hR1 : 1 ≤ R ^ 2 := by nlinarith
      have hxn : ‖x‖ ≤ 2 * R := by nlinarith [norm_nonneg x]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [add_apply, smul_apply, innerBL_apply, smul_eq_mul]
      calc |cutC2 (‖x‖ ^ 2 / R ^ 2) * 2 * ⟪matMulState (P t) x, v⟫_ℝ +
              cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad (P t) x * ⟪x, v⟫_ℝ|
          ≤ |cutC2 (‖x‖ ^ 2 / R ^ 2) * 2 * ⟪matMulState (P t) x, v⟫_ℝ| +
            |cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad (P t) x * ⟪x, v⟫_ℝ| :=
            abs_add_le _ _
        _ ≤ (2 * (M * ‖x‖) + 2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * ‖x‖) * ‖v‖ := by
            have h1 : |cutC2 (‖x‖ ^ 2 / R ^ 2) * 2 * ⟪matMulState (P t) x, v⟫_ℝ| ≤
                2 * (M * ‖x‖) * ‖v‖ := by
              rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              calc cutC2 (‖x‖ ^ 2 / R ^ 2) * 2 * |⟪matMulState (P t) x, v⟫_ℝ|
                  ≤ 1 * 2 * (‖matMulState (P t) x‖ * ‖v‖) := by
                    gcongr
                    · exact hb.2.1
                    · exact abs_real_inner_le_norm _ _
                _ ≤ 2 * (M * ‖x‖) * ‖v‖ := by
                    have := (matMulState_norm_le (P t) x).trans
                      (mul_le_mul_of_nonneg_right (hM t).1 (norm_nonneg x))
                    nlinarith [norm_nonneg v]
            have h2 : |cutC2' (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * lqMatQuad (P t) x * ⟪x, v⟫_ℝ| ≤
                2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * ‖x‖ * ‖v‖ := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / R ^ 2)]
              have := (matQuad_abs_le (P t) x).trans
                (mul_le_mul_of_nonneg_right (hM t).1 (sq_nonneg _))
              calc |cutC2' (‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) * |lqMatQuad (P t) x| * |⟪x, v⟫_ℝ|
                  ≤ 2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * (‖x‖ * ‖v‖) := by
                    gcongr
                    · exact hb.2.2.1
                    · exact abs_real_inner_le_norm x v
                _ = _ := by ring
            linarith
        _ ≤ 1000 * (M + 1) * R ^ 2 * ‖v‖ := by
            have hdiv : 2 / R ^ 2 * ‖x‖ ^ 2 ≤ 4 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
            have h1 : 2 * (M * ‖x‖) ≤ 4 * M * R := by nlinarith [norm_nonneg x]
            have h2 : 2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * ‖x‖ ≤ 16 * M * R := by
              calc 2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * ‖x‖
                  = 2 * M * (2 / R ^ 2 * ‖x‖ ^ 2) * ‖x‖ := by ring
                _ ≤ 2 * M * 4 * (2 * R) := by gcongr
                _ = 16 * M * R := by ring
            have hR_le : R ≤ R ^ 2 := by nlinarith
            have hcoeff : 2 * (M * ‖x‖) + 2 * (2 / R ^ 2) * (M * ‖x‖ ^ 2) * ‖x‖ ≤
                1000 * (M + 1) * R ^ 2 := by nlinarith [mul_nonneg hM_nn (by linarith : 0 ≤ R ^ 2)]
            exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)
  fxx_bound t x := by
    refine (quadCutoff_fxx_opNorm_le hM_nn (hM t).1 hR x).trans ?_
    have hR1 : 1 ≤ R ^ 2 := by nlinarith
    nlinarith

/-- Uniform (`R`-independent!) bound `‖(quadCutoffData ...).fxx t x‖ ≤ 202 * M`. -/
lemma quadCutoffData_fxx_unif_bound {P P' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPs : ∀ t, (P t).IsSymm)
    (hPc : Continuous P) (hP'c : Continuous P')
    (hder : ∀ t i j, HasDerivAt (fun s ↦ P s i j) (P' t i j) t)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ t, frobNorm (P t) ≤ M ∧ frobNorm (P' t) ≤ M)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) (x : MultiState d) :
    ‖(quadCutoffData hPs hPc hP'c hder hM_nn hM hR).fxx t x‖ ≤ 202 * M :=
  quadCutoff_fxx_opNorm_le hM_nn (hM t).1 hR x

end QuadraticDynkin

end OptimizationDynamics.OptimalControl.Stochastic
