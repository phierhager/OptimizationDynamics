/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regression tests for Compact Self-Adjoint Spectral Theory

Verifies:
1. **Diagonal compact self-adjoint operator on `ℓ²(ℕ; ℂ)`** (`(T x)_n = x_n / (n + 1)`):
   compactness (operator-norm limit of finite-rank truncations), self-adjointness, positivity,
   exact operator norm `‖T‖ = 1`, exact spectral theorem and Courant–Fischer eigenvalues
   `eigValSeq T k = 1 / (k + 1)` tending to `0`, and positive square root `S * S = T`.
2. **Real symmetric matrix `[[2, 1], [1, 2]]` on `EuclideanSpace ℝ (Fin 2)`**:
   exact operator norm `3`, eigenvalues `3` and `1` (via `courant_fischer_max_min`).
3. **Counterexample: non-self-adjoint nilpotent `[[0, 1], [0, 0]]` on `EuclideanSpace ℂ (Fin 2)`**:
   compact with `‖T‖ = 1`, yet `0` is the only eigenvalue (proving self-adjointness is necessary
   for `exists_eigenvalue_eq_norm`).
-/

open Metric Set Filter Topology Module
open scoped BigOperators ENNReal InnerProductSpace
open OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral

section DiagonalEll2

/-- Complex `ℓ²(ℕ; ℂ)` Hilbert space. -/
abbrev Ell2C : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma two_toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma inv_nat_add_one_norm (n : ℕ) :
    ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma inv_nat_add_one_le_one (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma memℓp_diagInv (x : Ell2C) :
    Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((memℓp_gen_iff two_toReal_pos).mp x.2)
  rw [norm_mul, inv_nat_add_one_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one (by positivity) (inv_nat_add_one_le_one n) (by norm_num))

private lemma norm_diag_le (x : Ell2C) (y : Ell2C)
    (hpt : ∀ n : ℕ, ‖y.1 n‖ ≤ ‖x.1 n‖) : ‖y‖ ≤ ‖x‖ := by
  have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
    simpa [two_toReal] using (memℓp_gen_iff two_toReal_pos).mp y.2
  have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
    simpa [two_toReal] using (memℓp_gen_iff two_toReal_pos).mp x.2
  have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
    rw [← two_toReal, lp.norm_rpow_eq_tsum two_toReal_pos y,
      lp.norm_rpow_eq_tsum two_toReal_pos x, two_toReal]
    exact Summable.tsum_le_tsum (fun n ↦
      Real.rpow_le_rpow (norm_nonneg _) (hpt n) (by norm_num)) hsy hsx
  have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simpa only [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one] using h

/-- Diagonal operator `(T x)_n = x_n / (n + 1)` on `ℓ²(ℕ; ℂ)`. -/
noncomputable def diagInvC : Ell2C →L[ℂ] Ell2C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n, memℓp_diagInv x⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (c * x.1 n) =
          c * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n)
        ring) }
    1 fun x ↦ by
      rw [one_mul]
      refine norm_diag_le x _ fun n ↦ ?_
      change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n‖ ≤ ‖x.1 n‖
      rw [norm_mul, inv_nat_add_one_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_nat_add_one_le_one n)

/-- Finite-rank truncation of `diagInvC` to the first `N` coordinates. -/
noncomputable def diagInvCTrunc (N : ℕ) : Ell2C →L[ℂ] Ell2C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toReal_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toReal_pos).mp (memℓp_diagInv x))
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow two_toReal_pos.ne']; positivity⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        change (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (x.1 n + y.1 n) else 0) =
          (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0) +
          (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * y.1 n else 0)
        split_ifs <;> simp [mul_add])
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (c * x.1 n) else 0) =
          c * (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0)
        split_ifs <;> [ring; simp]) }
    1 fun x ↦ by
      rw [one_mul]
      refine norm_diag_le x _ fun n ↦ ?_
      change ‖if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0‖ ≤ ‖x.1 n‖
      split_ifs
      · rw [norm_mul, inv_nat_add_one_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_nat_add_one_le_one n)
      · simp

lemma isCompactOperator_diagInvC : IsCompactOperator diagInvC := by
  have hcomp_trunc : ∀ N : ℕ, IsCompactOperator (diagInvCTrunc N) := fun N ↦ by
    let g : Fin N → Ell2C := fun j ↦ lp.single 2 j.1 1
    have hsub : LinearMap.range (diagInvCTrunc N).toLinearMap ≤
        Submodule.span ℂ (Set.range g) := by
      rintro _ ⟨x, rfl⟩
      have heq : diagInvCTrunc N x =
          ∑ j : Fin N, (((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 j.1) • g j := by
        refine lp.ext (funext fun n ↦ ?_)
        change (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0) =
          (∑ j : Fin N, (((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 j.1) • g j).1 n
        rw [lp.coeFn_sum, Finset.sum_apply]
        by_cases hn : n < N
        · rw [ite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
          · simp [g, lp.single_apply]
          · intro j _ hjn
            have hne : n ≠ j.1 := fun h ↦ hjn (Fin.ext h.symm)
            simp [g, lp.single_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hn, Finset.sum_eq_zero]
          intro j _
          have hne : n ≠ j.1 := fun h ↦ hn (h ▸ j.2)
          simp [g, lp.single_apply, hne]
      change diagInvCTrunc N x ∈ Submodule.span ℂ (Set.range g)
      rw [heq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hRg_fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range g)
    have : FiniteDimensional ℂ (LinearMap.range (diagInvCTrunc N).toLinearMap) :=
      Submodule.finiteDimensional_of_le hsub
    have : ProperSpace (LinearMap.range (diagInvCTrunc N).toLinearMap) :=
      FiniteDimensional.proper ℂ _
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (diagInvCTrunc N).toLinearMap zero_lt_one).mpr ?_
    have hsub_ball : diagInvCTrunc N '' closedBall 0 1 ⊆
        Subtype.val '' closedBall (0 : LinearMap.range (diagInvCTrunc N).toLinearMap)
          ‖diagInvCTrunc N‖ := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨diagInvCTrunc N x, ⟨x, rfl⟩⟩, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
      exact ((diagInvCTrunc N).le_opNorm x).trans (by nlinarith [norm_nonneg (diagInvCTrunc N)])
    have hcomp := (isCompact_closedBall
      (0 : LinearMap.range (diagInvCTrunc N).toLinearMap) ‖diagInvCTrunc N‖).image
      continuous_subtype_val
    exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub_ball hcomp.isClosed)
  have htend : Tendsto diagInvCTrunc atTop (𝓝 diagInvC) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
    refine ⟨N, fun M hM ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖diagInvCTrunc M - diagInvC‖ ≤ ((M : ℝ) + 1)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hsy : Summable (fun n ↦ ‖((diagInvCTrunc M - diagInvC) x).1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toReal] using
          (memℓp_gen_iff two_toReal_pos).mp ((diagInvCTrunc M - diagInvC) x).2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toReal] using (memℓp_gen_iff two_toReal_pos).mp x.2
      have hsq : ‖(diagInvCTrunc M - diagInvC) x‖ ^ (2 : ℝ) ≤
          (((M : ℝ) + 1)⁻¹ * ‖x‖) ^ (2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg x), ← two_toReal,
          lp.norm_rpow_eq_tsum two_toReal_pos, lp.norm_rpow_eq_tsum two_toReal_pos,
          two_toReal, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy (hsx.mul_left _)
        change ‖(if n < M then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0) -
          ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n‖ ^ (2 : ℝ) ≤
          (((M : ℝ) + 1)⁻¹) ^ (2 : ℝ) * ‖x.1 n‖ ^ (2 : ℝ)
        by_cases hn : n < M
        · rw [ite_eq_left hn, sub_self, norm_zero, Real.zero_rpow (by norm_num)]; positivity
        · push Not at hn
          rw [ite_eq_right (by omega), zero_sub, norm_neg, norm_mul, inv_nat_add_one_norm,
            Real.mul_rpow (by positivity) (norm_nonneg _)]
          have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hinv (by norm_num)) (by positivity)
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (by positivity : 0 ≤ ((M : ℝ) + 1)⁻¹ * ‖x‖)] at h
      norm_num at h
      exact h
    have hlt : ((M : ℝ) + 1)⁻¹ < ε := by
      have hM' : (N : ℝ) ≤ M := by exact_mod_cast hM
      have h1 : ε⁻¹ < (M : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      exact (inv_lt_comm₀ hε (by positivity)).mp h1
    exact hle.trans_lt hlt
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto htend (Eventually.of_forall hcomp_trunc)

lemma isSelfAdjoint_diagInvC : IsSelfAdjoint diagInvC := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  change inner ℂ (diagInvC x) y = inner ℂ x (diagInvC y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext n
  change inner ℂ (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n) (y.1 n) =
    inner ℂ (x.1 n) (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * y.1 n)
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma diagInvC_pos (x : Ell2C) : 0 ≤ RCLike.re (inner ℂ (diagInvC x) x) := by
  rw [lp.inner_eq_tsum]
  have hsum := lp.summable_inner (𝕜 := ℂ) (diagInvC x) x
  have hre : RCLike.re (∑' n : ℕ, inner ℂ ((diagInvC x).1 n) (x.1 n)) =
      ∑' n : ℕ, RCLike.re (inner ℂ ((diagInvC x).1 n) (x.1 n)) :=
    (RCLike.reCLM.hasSum hsum.hasSum).tsum_eq.symm
  rw [hre]
  refine tsum_nonneg fun n ↦ ?_
  change 0 ≤ Complex.re (x.1 n * starRingEnd ℂ (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n))
  rw [map_mul, Complex.conj_ofReal,
    show x.1 n * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (x.1 n)) =
      ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (x.1 n) * x.1 n) by ring]
  have hcm : starRingEnd ℂ (x.1 n) * x.1 n = ((‖x.1 n‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using RCLike.conj_mul (x.1 n)
  rw [hcm, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- Full spectral theorem and positive square root verified on `diag((n + 1)⁻¹)` on `ℓ²(ℕ; ℂ)`:
`‖diagInvC‖ = 1`, `eigValSeq diagInvC 0 = 1`, `eigValSeq → 0`, and `S * S = diagInvC`. -/
theorem diagInvC_spectral_and_sqrt :
    ‖diagInvC‖ = 1 ∧
      eigValSeq diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC 0 = 1 ∧
      Tendsto (eigValSeq diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC)
        atTop (𝓝 0) ∧
      (let S := spectralSqrt diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC
       IsSelfAdjoint S ∧ (∀ x : Ell2C, 0 ≤ RCLike.re (inner ℂ (S x) x)) ∧ S * S = diagInvC) := by
  have hnorm : ‖diagInvC‖ = 1 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    have he0 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
      simp [lp.norm_single]
    have hTe0 : diagInvC (lp.single 2 0 1) = lp.single 2 0 1 :=
      lp.ext (funext fun n ↦ by
        change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 n =
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 n
        cases n <;> simp [lp.single_apply])
    have h := diagInvC.le_opNorm (lp.single 2 0 1)
    rwa [hTe0, he0, mul_one] at h
  have h0 : eigValSeq diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC 0 = 1 := by
    have hnn := eigValSeq_nonneg_of_pos diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC
      diagInvC_pos 0
    have habs := eigValSeq_abs_eq_norm_restrict diagInvC isCompactOperator_diagInvC
      isSelfAdjoint_diagInvC 0
    rw [abs_of_nonneg hnn] at habs
    rw [habs, ← hnorm]
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hU : listOrth (𝕜 := ℂ)
        (histList diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC 0) = ⊤ := by
      ext y; simp [histList, deflationHist, listOrth]
    exact (restrictCLM diagInvC _
      (histList_inv diagInvC isCompactOperator_diagInvC isSelfAdjoint_diagInvC 0)).le_opNorm
      ⟨x, hU ▸ trivial⟩
  exact ⟨hnorm, h0, tendsto_eigValSeq_zero _ _ _,
    spectralSqrt_spec _ _ _ diagInvC_pos⟩

end DiagonalEll2

section SymMatrix

/-- Real symmetric matrix `[[2, 1], [1, 2]]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def symMat2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then 2 * x.ofLp 0 + x.ofLp 1 else x.ofLp 0 + 2 * x.ofLp 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
    3 fun x ↦ by
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then 2 * x.ofLp 0 + x.ofLp 1 else x.ofLp 0 + 2 * x.ofLp 1)
      change ‖y‖ ≤ 3 * ‖x‖
      have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hy : ‖y‖ ^ 2 = (2 * x.ofLp 0 + x.ofLp 1) ^ 2 + (x.ofLp 0 + 2 * x.ofLp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1), norm_nonneg y, norm_nonneg x]

lemma isCompactOperator_symMat2 : IsCompactOperator symMat2 := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one).mpr ?_
  have : ProperSpace (EuclideanSpace ℝ (Fin 2)) := FiniteDimensional.proper ℝ _
  have hsub : symMat2 '' closedBall 0 1 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖symMat2‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (symMat2.le_opNorm x).trans (by nlinarith [norm_nonneg symMat2])
  exact (isCompact_closedBall 0 ‖symMat2‖).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

lemma isSelfAdjoint_symMat2 : IsSelfAdjoint symMat2 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change inner ℝ (symMat2 x) y = inner ℝ x (symMat2 y)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [symMat2]; ring

lemma symMat2_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ RCLike.re (inner ℝ (symMat2 x) x) := by
  change 0 ≤ inner ℝ (symMat2 x) x
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, symMat2, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero]
  nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0 - x.ofLp 1)]

/-- `[[2, 1], [1, 2]]` has exact norm `3` and Courant–Fischer eigenvalues `μ₀ = 3`, `μ₁ = 1`. -/
theorem symMat2_eigenvalues :
    ‖symMat2‖ = 3 ∧
      eigValSeq symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 0 = 3 ∧
      eigValSeq symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 1 = 1 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (Real.sqrt 2)⁻¹
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v₀, Real.norm_eq_abs, sq_abs]; norm_num
    nlinarith [norm_nonneg v₀]
  have hTv₀ : symMat2 v₀ = (3 : ℝ) • v₀ := by
    ext i; fin_cases i <;> simp [symMat2, v₀] <;> ring
  have hnorm : ‖symMat2‖ = 3 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_
    have h := symMat2.le_opNorm v₀
    rw [hTv₀, norm_smul, hv₀_norm, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num)] at h
    exact h
  have h0 : eigValSeq symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 0 = 3 := by
    have hnn := eigValSeq_nonneg_of_pos symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2
      symMat2_pos 0
    have habs := eigValSeq_abs_eq_norm_restrict symMat2 isCompactOperator_symMat2
      isSelfAdjoint_symMat2 0
    rw [abs_of_nonneg hnn] at habs
    rw [habs, ← hnorm]
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hU : listOrth (𝕜 := ℝ)
        (histList symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 0) = ⊤ := by
      ext y; simp [histList, deflationHist, listOrth]
    exact (restrictCLM symMat2 _
      (histList_inv symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 0)).le_opNorm
      ⟨x, hU ▸ trivial⟩
  have h1 : eigValSeq symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 1 = 1 := by
    have hfd_v0 : FiniteDimensional ℝ (ℝ ∙ v₀) :=
      Module.Finite.span_of_finite ℝ (Set.finite_singleton v₀)
    have hfin_v0 : Module.finrank ℝ (ℝ ∙ v₀) = 1 :=
      finrank_span_singleton (fun h ↦ by simp [h] at hv₀_norm)
    have hk : ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 :=
      ⟨ℝ ∙ v₀, hfd_v0, hfin_v0⟩
    rw [courant_fischer_max_min symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2
      symMat2_pos hk]
    have hray_bdd : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        BddAbove (range fun x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ Sᗮ ∧ ‖x‖ ≤ 1} ↦
          inner ℝ (symMat2 x.1) x.1) := fun S ↦ by
      refine ⟨‖symMat2‖, ?_⟩
      rintro _ ⟨⟨x, _, hx1⟩, rfl⟩
      calc inner ℝ (symMat2 x) x ≤ ‖inner ℝ (symMat2 x) x‖ := le_abs_self _
        _ ≤ ‖symMat2 x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖symMat2‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (symMat2.le_opNorm x) (norm_nonneg x)
        _ ≤ ‖symMat2‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)) hx1 (norm_nonneg x)
              (by positivity)
        _ = ‖symMat2‖ := by ring
    have hbdd_below : BddBelow (range fun
        S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
          FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1} ↦ maxRayleigh symMat2 S.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨S, rfl⟩
      exact le_ciSup_of_le (hray_bdd S.1) ⟨0, S.1ᗮ.zero_mem, by simp⟩ (by simp)
    have : Nonempty {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1} := ⟨⟨ℝ ∙ v₀, hfd_v0, hfin_v0⟩⟩
    refine le_antisymm ?_ ?_
    · refine ciInf_le_of_le hbdd_below ⟨ℝ ∙ v₀, hfd_v0, hfin_v0⟩ ?_
      have : Nonempty {x : EuclideanSpace ℝ (Fin 2) // x ∈ (ℝ ∙ v₀)ᗮ ∧ ‖x‖ ≤ 1} :=
        ⟨⟨0, (ℝ ∙ v₀)ᗮ.zero_mem, by simp⟩⟩
      refine ciSup_le fun ⟨x, hx, hx1⟩ ↦ ?_
      have horth : inner ℝ v₀ x = 0 := hx v₀ (Submodule.subset_span (Set.mem_singleton v₀))
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth
      simp only [star_trivial, v₀] at horth
      have hsum0 : x.ofLp 0 + x.ofLp 1 = 0 := by
        have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
        nlinarith
      have hsqx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      change inner ℝ (symMat2 x) x ≤ 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, symMat2, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [norm_nonneg x]
    · refine le_ciInf fun S ↦ ?_
      have : FiniteDimensional ℝ S.1 := S.2.1
      have : CompleteSpace S.1 := FiniteDimensional.complete ℝ S.1
      let proj : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] S.1 := S.1.orthogonalProjectionOnto.toLinearMap
      have hker_nt : LinearMap.ker proj ≠ ⊥ := fun hbot ↦ by
        have hrn := LinearMap.finrank_range_add_finrank_ker proj
        have hrg : Module.finrank ℝ (LinearMap.range proj) ≤ 1 :=
          (Submodule.finrank_le _).trans_eq S.2.2
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
        rw [hbot, finrank_bot, add_zero, hdim] at hrn; omega
      obtain ⟨x, hx_ker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nt
      set y := ‖x‖⁻¹ • x
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have hy_orth : y ∈ S.1ᗮ :=
        S.1ᗮ.smul_mem _ (S.1.orthogonalProjectionOnto_eq_zero_iff.mp (by simpa [proj] using hx_ker))
      have hge : 1 ≤ inner ℝ (symMat2 y) y := by
        have hsqy : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [star_trivial, symMat2, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero]
        nlinarith [sq_nonneg (y.ofLp 0 + y.ofLp 1)]
      exact hge.trans (le_ciSup (hray_bdd S.1) ⟨y, hy_orth, hy_norm.le⟩)
  exact ⟨hnorm, h0, h1⟩

end SymMatrix

section Counterexample

/-- Non-self-adjoint nilpotent matrix `[[0, 1], [0, 0]]` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def nilp2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x.ofLp 1 else 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
    1 fun x ↦ by
      rw [one_mul]
      let y : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x.ofLp 1 else 0)
      change ‖y‖ ≤ ‖x‖
      have hx : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hy : ‖y‖ ^ 2 = ‖x.ofLp 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y]
      nlinarith [norm_nonneg x, sq_nonneg ‖x.ofLp 0‖, norm_nonneg y]

/-- **Counterexample**: `[[0, 1], [0, 0]]` is compact with `‖nilp2‖ = 1`, is NOT self-adjoint,
and has NO eigenvalue with `|μ| = ‖nilp2‖` (only `μ = 0`), proving self-adjointness is strictly
necessary for `exists_eigenvalue_eq_norm`. -/
theorem nilp2_no_norm_eigenvalue :
    IsCompactOperator nilp2 ∧
      ‖nilp2‖ = 1 ∧
      ¬ IsSelfAdjoint nilp2 ∧
      ¬ (∃ μ : ℝ, |μ| = ‖nilp2‖ ∧
          ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧ nilp2 v = (μ : ℂ) • v) := by
  have hcomp : IsCompactOperator nilp2 := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one).mpr ?_
    have : ProperSpace (EuclideanSpace ℂ (Fin 2)) := FiniteDimensional.proper ℂ _
    have hsub : nilp2 '' closedBall 0 1 ⊆ closedBall (0 : EuclideanSpace ℂ (Fin 2)) ‖nilp2‖ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
      exact (nilp2.le_opNorm x).trans (by nlinarith [norm_nonneg nilp2])
    exact (isCompact_closedBall 0 ‖nilp2‖).of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_closedBall)
  have hnorm : ‖nilp2‖ = 1 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
    have he₁ : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
      nlinarith [norm_nonneg e₁]
    have hTe₁ : ‖nilp2 e₁‖ = 1 := by
      have hsq : ‖nilp2 e₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [nilp2, e₁]
      nlinarith [norm_nonneg (nilp2 e₁)]
    have h := nilp2.le_opNorm e₁
    rwa [hTe₁, he₁, mul_one] at h
  have hnsa : ¬ IsSelfAdjoint nilp2 := fun hSA ↦ by
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
    have hsym := hSA.isSymmetric.apply_clm e₁ e₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at hsym
    simp [nilp2, e₀, e₁] at hsym
  have hno : ¬ (∃ μ : ℝ, |μ| = ‖nilp2‖ ∧
      ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧ nilp2 v = (μ : ℂ) • v) := by
    rintro ⟨μ, hμ, v, hv_norm, hve⟩
    have hμ_ne : (μ : ℂ) ≠ 0 := by
      rw [hnorm] at hμ
      exact Complex.ofReal_ne_zero.mpr (fun h ↦ by simp [h] at hμ)
    have h1 : (0 : ℂ) = (μ : ℂ) * v.ofLp 1 := by
      have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp 1) hve
      simpa [nilp2] using this
    have hv1 : v.ofLp 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
    have h0 : v.ofLp 1 = (μ : ℂ) * v.ofLp 0 := by
      have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp 0) hve
      simpa [nilp2] using this
    rw [hv1] at h0
    have hv0 : v.ofLp 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hμ_ne
    have hv_zero : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1]
    simp [hv_zero] at hv_norm
  exact ⟨hcomp, hnorm, hnsa, hno⟩

end Counterexample

section IndefSymMatrix

/-- Indefinite non-diagonal real symmetric `2 × 2` matrix `[[1, 2], [2, 1]]` with eigenvalues
`3` and `-1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def indefSym2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then x.ofLp 0 + 2 * x.ofLp 1 else 2 * x.ofLp 0 + x.ofLp 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
    3 fun x ↦ by
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then x.ofLp 0 + 2 * x.ofLp 1 else 2 * x.ofLp 0 + x.ofLp 1)
      change ‖y‖ ≤ 3 * ‖x‖
      have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hy : ‖y‖ ^ 2 =
          (x.ofLp 0 + 2 * x.ofLp 1) ^ 2 + (2 * x.ofLp 0 + x.ofLp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [y, Real.norm_eq_abs, sq_abs]
      have hsq : ‖y‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
        rw [mul_pow, hx, hy]
        nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
      nlinarith [norm_nonneg y, norm_nonneg x]

private lemma isCompactOperator_indefSym2 : IsCompactOperator indefSym2 := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one).mpr ?_
  have : ProperSpace (EuclideanSpace ℝ (Fin 2)) := FiniteDimensional.proper ℝ _
  have hsub : indefSym2 '' closedBall 0 1 ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖indefSym2‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (indefSym2.le_opNorm x).trans (by nlinarith [norm_nonneg indefSym2])
  exact (isCompact_closedBall 0 ‖indefSym2‖).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

private lemma isSelfAdjoint_indefSym2 : IsSelfAdjoint indefSym2 := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [indefSym2]
  ring

/-- **Indefinite operator test (general Courant–Fischer & Weyl without `hpos`)**:
`indefSym2 = [[1, 2], [2, 1]]` is **not** positive semidefinite, has exact positive spectrum
`(3, 0)` (via `courant_fischer_pos_max_min`), exact negative spectrum `(-1, 0)` (via
`courant_fischer_neg_min_max`), and satisfies the general Weyl perturbation bounds against `0`
and `symMat2` (`[[2, 1], [1, 2]]`). -/
theorem indefSym2_general_courant_fischer_and_weyl :
    ¬ (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ inner ℝ (indefSym2 x) x) ∧
    posEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 0 = 3 ∧
    posEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 1 = 0 ∧
    negEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 0 = -1 ∧
    negEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 1 = 0 ∧
    |posEigValSeq symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 1 -
      posEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 1| ≤
      ‖symMat2 - indefSym2‖ ∧
    |negEigValSeq symMat2 isCompactOperator_symMat2 isSelfAdjoint_symMat2 0 -
      negEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 0| ≤
      ‖symMat2 - indefSym2‖ := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (Real.sqrt 2)⁻¹)
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹)
  have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v₀, Real.norm_eq_abs, sq_abs]; norm_num
    nlinarith [norm_nonneg v₀]
  have hv₁_norm : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v₁, Real.norm_eq_abs, sq_abs]; norm_num
    nlinarith [norm_nonneg v₁]
  have hq : ∀ x : EuclideanSpace ℝ (Fin 2),
      inner ℝ (indefSym2 x) x =
        x.ofLp 0 ^ 2 + 4 * x.ofLp 0 * x.ofLp 1 + x.ofLp 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [indefSym2]; ring
  have hsqn : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnot_pos : ¬ (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ inner ℝ (indefSym2 x) x) := fun hp ↦ by
    have h := hp v₁
    rw [hq] at h
    simp [v₁, hsq2] at h
    nlinarith [hsq2]
  have hray_bdd : ∀ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      BddAbove (range fun x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ Sᗮ ∧ ‖x‖ ≤ 1} ↦
        inner ℝ (A x.1) x.1) := fun A S ↦ by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨⟨x, _, hx1⟩, rfl⟩
    calc inner ℝ (A x) x ≤ ‖inner ℝ (A x) x‖ := le_abs_self _
      _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
      _ ≤ ‖A‖ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)) hx1 (norm_nonneg x)
            (by positivity)
      _ = ‖A‖ := by ring
  have hpos0 : posEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 0 =
      3 := by
    have hk0 : ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0 := ⟨⊥, inferInstance, finrank_bot _ _⟩
    rw [courant_fischer_pos_max_min _ _ _ hk0]
    have : Nonempty {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0} := ⟨⟨⊥, inferInstance, finrank_bot _ _⟩⟩
    have hS0 : ∀ S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0}, S.1 = ⊥ := fun S ↦ by
      have : FiniteDimensional ℝ S.1 := S.2.1
      exact Submodule.finrank_eq_zero.mp S.2.2
    have hmr : ∀ S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0}, maxRayleigh indefSym2 S.1 = 3 := by
      intro S
      rw [hS0 S]
      have : Nonempty {x : EuclideanSpace ℝ (Fin 2) // x ∈ (⊥ : Submodule ℝ _)ᗮ ∧ ‖x‖ ≤ 1} :=
        ⟨⟨0, Submodule.zero_mem _, by simp⟩⟩
      refine le_antisymm (ciSup_le fun ⟨x, _, hx1⟩ ↦ ?_) ?_
      · change inner ℝ (indefSym2 x) x ≤ 3
        rw [hq]
        nlinarith [hsqn x, sq_nonneg (x.ofLp 0 - x.ofLp 1), norm_nonneg x]
      · refine le_ciSup_of_le (hray_bdd indefSym2 ⊥) ⟨v₀, by simp, hv₀_norm.le⟩ ?_
        change (3 : ℝ) ≤ inner ℝ (indefSym2 v₀) v₀
        rw [hq]; simp [v₀]; nlinarith [hsq2]
    simp_rw [hmr, ciInf_const]
  have hpos1 : posEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 1 =
      0 := by
    have hfd_v0 : FiniteDimensional ℝ (ℝ ∙ v₀) :=
      Module.Finite.span_of_finite ℝ (Set.finite_singleton v₀)
    have hfin_v0 : Module.finrank ℝ (ℝ ∙ v₀) = 1 :=
      finrank_span_singleton (fun h ↦ by simp [h] at hv₀_norm)
    have hk1 : ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 := ⟨ℝ ∙ v₀, hfd_v0, hfin_v0⟩
    refine le_antisymm ?_ (posEigValSeq_nonneg _ _ _ 1)
    rw [courant_fischer_pos_max_min _ _ _ hk1]
    have hbdd_inf : BddBelow (range fun
        S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
          FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1} ↦ maxRayleigh indefSym2 S.1) :=
      ⟨0, by
        rintro _ ⟨S, rfl⟩
        exact le_ciSup_of_le (hray_bdd indefSym2 S.1) ⟨0, S.1ᗮ.zero_mem, by simp⟩ (by simp)⟩
    refine ciInf_le_of_le hbdd_inf ⟨ℝ ∙ v₀, hfd_v0, hfin_v0⟩ ?_
    have : Nonempty {x : EuclideanSpace ℝ (Fin 2) // x ∈ (ℝ ∙ v₀)ᗮ ∧ ‖x‖ ≤ 1} :=
      ⟨⟨0, (ℝ ∙ v₀)ᗮ.zero_mem, by simp⟩⟩
    refine ciSup_le fun ⟨x, hx, _⟩ ↦ ?_
    have horth : inner ℝ v₀ x = 0 := hx v₀ (Submodule.subset_span (Set.mem_singleton v₀))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth
    simp only [star_trivial, v₀] at horth
    have hsum0 : x.ofLp 0 + x.ofLp 1 = 0 := by
      have hp : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      nlinarith
    change inner ℝ (indefSym2 x) x ≤ 0
    rw [hq]; nlinarith [sq_nonneg (x.ofLp 0)]
  have hneg0 : negEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 0 =
      -1 := by
    have hk0 : ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0 := ⟨⊥, inferInstance, finrank_bot _ _⟩
    rw [courant_fischer_neg_min_max _ _ _ hk0]
    have : Nonempty {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0} := ⟨⟨⊥, inferInstance, finrank_bot _ _⟩⟩
    have hS0 : ∀ S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0}, S.1 = ⊥ := fun S ↦ by
      have : FiniteDimensional ℝ S.1 := S.2.1
      exact Submodule.finrank_eq_zero.mp S.2.2
    have hmr : ∀ S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 0}, minRayleigh indefSym2 S.1 = -1 := by
      intro S
      rw [hS0 S]
      have : Nonempty {x : EuclideanSpace ℝ (Fin 2) // x ∈ (⊥ : Submodule ℝ _)ᗮ ∧ ‖x‖ ≤ 1} :=
        ⟨⟨0, Submodule.zero_mem _, by simp⟩⟩
      have hbdd_lo : BddBelow (range fun x :
          {x : EuclideanSpace ℝ (Fin 2) // x ∈ (⊥ : Submodule ℝ _)ᗮ ∧ ‖x‖ ≤ 1} ↦
          inner ℝ (indefSym2 x.1) x.1) := ⟨-1, by
        rintro _ ⟨⟨x, _, hx1⟩, rfl⟩
        dsimp only
        rw [hq]
        nlinarith [hsqn x, sq_nonneg (x.ofLp 0 + x.ofLp 1), norm_nonneg x]⟩
      refine le_antisymm ?_ (le_ciInf fun ⟨x, _, hx1⟩ ↦ ?_)
      · refine ciInf_le_of_le hbdd_lo ⟨v₁, by simp, hv₁_norm.le⟩ ?_
        change inner ℝ (indefSym2 v₁) v₁ ≤ -1
        rw [hq]; simp [v₁]; nlinarith [hsq2]
      · change -1 ≤ inner ℝ (indefSym2 x) x
        rw [hq]
        nlinarith [hsqn x, sq_nonneg (x.ofLp 0 + x.ofLp 1), norm_nonneg x]
    simp_rw [hmr, ciSup_const]
  have hneg1 : negEigValSeq indefSym2 isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 1 =
      0 := by
    have hfd_v1 : FiniteDimensional ℝ (ℝ ∙ v₁) :=
      Module.Finite.span_of_finite ℝ (Set.finite_singleton v₁)
    have hfin_v1 : Module.finrank ℝ (ℝ ∙ v₁) = 1 :=
      finrank_span_singleton (fun h ↦ by simp [h] at hv₁_norm)
    have hk1 : ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1 := ⟨ℝ ∙ v₁, hfd_v1, hfin_v1⟩
    refine le_antisymm (negEigValSeq_nonpos _ _ _ 1) ?_
    rw [courant_fischer_neg_min_max _ _ _ hk1]
    have hbdd_sup : BddAbove (range fun
        S : {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) //
          FiniteDimensional ℝ S ∧ Module.finrank ℝ S = 1} ↦ minRayleigh indefSym2 S.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨S, rfl⟩
      dsimp only
      rw [minRayleigh_eq_neg_maxRayleigh_neg]
      exact neg_nonpos.mpr (le_ciSup_of_le (hray_bdd (-indefSym2) S.1)
        ⟨0, S.1ᗮ.zero_mem, by simp⟩ (by simp))
    refine le_ciSup_of_le hbdd_sup ⟨ℝ ∙ v₁, hfd_v1, hfin_v1⟩ ?_
    have : Nonempty {x : EuclideanSpace ℝ (Fin 2) // x ∈ (ℝ ∙ v₁)ᗮ ∧ ‖x‖ ≤ 1} :=
      ⟨⟨0, (ℝ ∙ v₁)ᗮ.zero_mem, by simp⟩⟩
    refine le_ciInf fun ⟨x, hx, _⟩ ↦ ?_
    have horth : inner ℝ v₁ x = 0 := hx v₁ (Submodule.subset_span (Set.mem_singleton v₁))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth
    simp only [star_trivial, v₁, ↓reduceIte, one_ne_zero] at horth
    have hdiff0 : x.ofLp 0 - x.ofLp 1 = 0 := by
      have hp : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      nlinarith
    change 0 ≤ inner ℝ (indefSym2 x) x
    rw [hq]; nlinarith [sq_nonneg (x.ofLp 0)]
  exact ⟨hnot_pos, hpos0, hpos1, hneg0, hneg1,
    weyl_pos_eigenvalue_diff_le symMat2 indefSym2
      isCompactOperator_symMat2 isSelfAdjoint_symMat2
      isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 1,
    weyl_neg_eigenvalue_diff_le symMat2 indefSym2
      isCompactOperator_symMat2 isSelfAdjoint_symMat2
      isCompactOperator_indefSym2 isSelfAdjoint_indefSym2 0⟩

end IndefSymMatrix
