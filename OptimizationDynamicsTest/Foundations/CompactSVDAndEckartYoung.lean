/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Regression tests for Compact SVD, Polar Decomposition, Eckart–Young–Mirsky, and Weyl

Verifies:
1. **Hilbert–Schmidt diagonal operator on `ℓ²(ℕ; ℂ)`** (`(T x)_n = x_n / (n + 1)`):
   exact `singValSeq T k = 1 / (k + 1)` for **all** `k : ℕ`, exact Hilbert–Schmidt norm
   `hsNormSqENN T = ENNReal.ofReal (π² / 6)` (via `hsNormSqENN_eq_tsum_basis` + `hasSum_zeta_two`),
   and exact truncated-SVD error `‖T - T_k‖ = 1 / (k + 1)` for **all** `k : ℕ`.
2. **Rectangular `2 × 3` matrix** `[[3, 0, 0], [0, 0, 4]]` from `EuclideanSpace ℝ (Fin 3)` to
   `EuclideanSpace ℝ (Fin 2)`: polar decomposition `T = U ∘ |T|`, exact singular values
   `σ₀ = 4`, `σ₁ = 3`, `σ₂ = 0`, and exact rank-`1` Eckart–Young–Mirsky optimum in both operator
   norm (`3`) and Hilbert–Schmidt squared norm (`9`).
3. **Sharpness of Weyl singular value perturbation**: a rank-`1` perturbation `S` with `‖S‖ = 1`
   on `EuclideanSpace ℝ (Fin 2)` that shifts `σ₀` by exactly `1`, saturating
   `weyl_singVal_diff_le`.
-/

open Metric Set Filter Topology Module
open scoped BigOperators ENNReal InnerProductSpace
open OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral
open OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung

section DiagonalEll2SVD

/-- Complex `ℓ²(ℕ; ℂ)` Hilbert space. -/
abbrev Ell2CS : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma two_toRealS : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
private lemma two_toRealS_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma inv_succ_norm (n : ℕ) :
    ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma inv_succ_le_one (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma memℓp_diagInvS (x : Ell2CS) :
    Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n) 2 := by
  rw [memℓp_gen_iff two_toRealS_pos]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((memℓp_gen_iff two_toRealS_pos).mp x.2)
  rw [norm_mul, inv_succ_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one (by positivity) (inv_succ_le_one n) (by norm_num))

/-- Diagonal operator `(T x)_n = x_n / (n + 1)` on `ℓ²(ℕ; ℂ)`. -/
noncomputable def diagInvS : Ell2CS →L[ℂ] Ell2CS :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n, memℓp_diagInvS x⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (c * x.1 n) =
          c * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n)
        ring) }
    1 fun x ↦ by
      rw [one_mul]
      let y : Ell2CS := ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n, memℓp_diagInvS x⟩
      have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealS] using (memℓp_gen_iff two_toRealS_pos).mp y.2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealS] using (memℓp_gen_iff two_toRealS_pos).mp x.2
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        rw [← two_toRealS, lp.norm_rpow_eq_tsum two_toRealS_pos y,
          lp.norm_rpow_eq_tsum two_toRealS_pos x, two_toRealS]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy hsx
        change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n‖ ^ (2 : ℝ) ≤ ‖x.1 n‖ ^ (2 : ℝ)
        rw [norm_mul, inv_succ_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (by positivity) (inv_succ_le_one n) (by norm_num))
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
      norm_num at h
      exact h

/-- Finite-rank truncation of `diagInvS` to the first `N` coordinates. -/
noncomputable def diagInvSTrunc (N : ℕ) : Ell2CS →L[ℂ] Ell2CS :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toRealS_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toRealS_pos).mp (memℓp_diagInvS x))
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow two_toRealS_pos.ne']; positivity⟩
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
      let y : Ell2CS :=
        ⟨fun n ↦ if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toRealS_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toRealS_pos).mp (memℓp_diagInvS x))
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow two_toRealS_pos.ne']; positivity⟩
      have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealS] using (memℓp_gen_iff two_toRealS_pos).mp y.2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealS] using (memℓp_gen_iff two_toRealS_pos).mp x.2
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        rw [← two_toRealS, lp.norm_rpow_eq_tsum two_toRealS_pos y,
          lp.norm_rpow_eq_tsum two_toRealS_pos x, two_toRealS]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy hsx
        change ‖if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0‖ ^ (2 : ℝ) ≤
          ‖x.1 n‖ ^ (2 : ℝ)
        split_ifs
        · rw [norm_mul, inv_succ_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
          exact mul_le_of_le_one_left (by positivity)
            (Real.rpow_le_one (by positivity) (inv_succ_le_one n) (by norm_num))
        · rw [norm_zero, Real.zero_rpow (by norm_num)]; positivity
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
      norm_num at h
      exact h

lemma norm_diagInvSTrunc_sub (M : ℕ) :
    ‖diagInvS - diagInvSTrunc M‖ ≤ ((M : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsy : Summable (fun n ↦ ‖((diagInvS - diagInvSTrunc M) x).1 n‖ ^ (2 : ℝ)) := by
    simpa [two_toRealS] using
      (memℓp_gen_iff two_toRealS_pos).mp ((diagInvS - diagInvSTrunc M) x).2
  have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
    simpa [two_toRealS] using (memℓp_gen_iff two_toRealS_pos).mp x.2
  have hsq : ‖(diagInvS - diagInvSTrunc M) x‖ ^ (2 : ℝ) ≤
      (((M : ℝ) + 1)⁻¹ * ‖x‖) ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg x), ← two_toRealS,
      lp.norm_rpow_eq_tsum two_toRealS_pos, lp.norm_rpow_eq_tsum two_toRealS_pos,
      two_toRealS, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy (hsx.mul_left _)
    change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n -
      (if n < M then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0)‖ ^ (2 : ℝ) ≤
      (((M : ℝ) + 1)⁻¹) ^ (2 : ℝ) * ‖x.1 n‖ ^ (2 : ℝ)
    by_cases hn : n < M
    · rw [ite_eq_left hn, sub_self, norm_zero, Real.zero_rpow (by norm_num)]; positivity
    · push Not at hn
      rw [ite_eq_right (by omega), sub_zero, norm_mul, inv_succ_norm,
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

lemma finrank_range_diagInvSTrunc_le (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (diagInvSTrunc N).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range (diagInvSTrunc N).toLinearMap) ≤ N := by
  let g : Fin N → Ell2CS := fun j ↦ lp.single 2 j.1 1
  have hsub : LinearMap.range (diagInvSTrunc N).toLinearMap ≤
      Submodule.span ℂ (Set.range g) := by
    rintro _ ⟨x, rfl⟩
    have heq : diagInvSTrunc N x =
        ∑ j : Fin N, (((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 j.1) • g j := by
      refine lp.ext (funext fun n ↦ ?_)
      change (if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0) =
        (∑ j : Fin N, (((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 j.1) • g j).1 n
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hn : n < N
      · rw [ite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
        · simp [g, lp.single_apply]
        · intro j _ hjn
          simp [g, lp.single_apply, show n ≠ j.1 from fun h ↦ hjn (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hn, Finset.sum_eq_zero]
        intro j _
        simp [g, lp.single_apply, show n ≠ j.1 from fun h ↦ hn (h ▸ j.2)]
    change diagInvSTrunc N x ∈ Submodule.span ℂ (Set.range g)
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range g)
  exact ⟨Submodule.finiteDimensional_of_le hsub,
    (Submodule.finrank_mono hsub).trans ((finrank_range_le_card g).trans_eq (Fintype.card_fin N))⟩

lemma isCompactOperator_diagInvS : IsCompactOperator diagInvS := by
  have htend : Tendsto diagInvSTrunc atTop (𝓝 diagInvS) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun M hM ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hM' : (N : ℝ) ≤ M := by exact_mod_cast hM
    exact (norm_diagInvSTrunc_sub M).trans_lt ((inv_lt_comm₀ hε (by positivity)).mp
      (lt_of_lt_of_le hN (by linarith)))
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto htend
    (Eventually.of_forall fun N ↦
      isCompactOperator_of_finiteDimensional_range' (finrank_range_diagInvSTrunc_le N).1)

/-- Standard Hilbert basis of `ℓ²(ℕ; ℂ)`. -/
noncomputable def stdBasisC : HilbertBasis ℕ ℂ Ell2CS :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n ↦ lp.single 2 n (1 : ℂ))
    (orthonormal_iff_ite.mpr fun i j ↦ by
      rw [lp.inner_eq_tsum]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, tsum_eq_single i]
        · simp [lp.single_apply]
        · intro n hn; simp [lp.single_apply, hn]
      · rw [ite_eq_right hij]
        convert tsum_zero with n
        by_cases hni : n = i
        · subst hni; simp [lp.single_apply, hij]
        · simp [lp.single_apply, hni])
    (eq_bot_iff.mpr fun x hx ↦ lp.ext (funext fun n ↦ by
      have h0 : inner ℂ (lp.single 2 n (1 : ℂ)) x = 0 :=
        hx _ (Submodule.subset_span (Set.mem_range_self n))
      rw [lp.inner_eq_tsum, tsum_eq_single n] at h0
      · simpa [lp.single_apply] using h0
      · intro m hm; simp [lp.single_apply, hm]))

/-- **Exact SVD & Hilbert–Schmidt Norm on `ℓ²(ℕ; ℂ)`**:
1. For ALL `k : ℕ`, `singValSeq diagInvS k = (k + 1)⁻¹`.
2. For ALL `k : ℕ`, `‖diagInvS - truncSVD diagInvS k‖ = (k + 1)⁻¹`.
3. `hsNormSqENN diagInvS = ENNReal.ofReal (Real.pi ^ 2 / 6)`. -/
theorem diagInvS_svd_and_hs :
    (∀ k : ℕ, singValSeq diagInvS isCompactOperator_diagInvS k = ((k : ℝ) + 1)⁻¹) ∧
      (∀ k : ℕ, ‖diagInvS - truncSVD diagInvS isCompactOperator_diagInvS k‖ = ((k : ℝ) + 1)⁻¹) ∧
      hsNormSqENN diagInvS isCompactOperator_diagInvS = ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  have hsing : ∀ k : ℕ, singValSeq diagInvS isCompactOperator_diagInvS k = ((k : ℝ) + 1)⁻¹ := by
    intro k
    refine le_antisymm ?_ ?_
    · have ⟨hfd, hrk⟩ := finrank_range_diagInvSTrunc_le k
      exact (singValSeq_le_norm_sub_of_rank_le diagInvS isCompactOperator_diagInvS
        (diagInvSTrunc k) hfd hrk).trans (norm_diagInvSTrunc_sub k)
    · by_contra hlt; push Not at hlt
      let v : Fin (k + 1) → Ell2CS := fun j ↦ lp.single 2 j.1 (1 : ℂ)
      have hv_orth : Orthonormal ℂ v := by
        refine orthonormal_iff_ite.mpr fun i j ↦ ?_
        have := orthonormal_iff_ite.mp stdBasisC.orthonormal i.1 j.1
        by_cases hij : i = j
        · subst hij; simp [v, stdBasisC] at this ⊢
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simpa [v, stdBasisC, hij, hne] using this
      set W : Submodule ℂ Ell2CS := Submodule.span ℂ (Set.range v)
      have hW_fin : Module.finrank ℂ W = k + 1 := by
        rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
      have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
      set A := truncSVD diagInvS isCompactOperator_diagInvS k
      have ⟨hA_fd, hA_rk⟩ := finrank_range_truncSVD_le diagInvS isCompactOperator_diagInvS k
      let f : W →ₗ[ℂ] LinearMap.range A.toLinearMap :=
        (A.toLinearMap.rangeRestrict).comp W.subtype
      have hker_nt : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        have hrg : Module.finrank ℂ (LinearMap.range f) ≤ k :=
          (Submodule.finrank_le _).trans hA_rk
        rw [hbot, finrank_bot, add_zero, hW_fin] at hrn; omega
      obtain ⟨⟨x, hxW⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nt
      have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
      have hAx : A x = 0 := by simpa [f] using congrArg Subtype.val hx_ker
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxW
      have hnorm_sq : ‖x‖ ^ 2 = ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
        have hre : RCLike.re (inner ℂ x x) = ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
          rw [← hc, sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right]
          have hsimp : ∀ j : Fin (k + 1),
              ∑ l : Fin (k + 1), starRingEnd ℂ (c j) * (c l * inner ℂ (v j) (v l)) =
                ((‖c j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
            rw [Finset.sum_eq_single j]
            · have hvv : inner ℂ (v j) (v j) = 1 := by
                rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
              rw [hvv, mul_one, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl
            · intro l _ hlj
              simp [(orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)]
            · intro h; exact absurd (Finset.mem_univ j) h
          simp_rw [hsimp]; rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact RCLike.ofReal_re _
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
        exact hre
      have hTx_ge : ((k : ℝ) + 1)⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ ‖diagInvS x‖ ^ 2 := by
        have hTx_eq : diagInvS x =
            ∑ j : Fin (k + 1), (c j * ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ)) • v j := by
          rw [← hc, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, show diagInvS (v j) = ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) • v j from
            lp.ext (funext fun n ↦ by
              change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 1 n =
                ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 1 n
              by_cases hnj : n = j.1
              · subst hnj; simp
              · simp [lp.single_apply, hnj]), smul_smul]
        have hsq : ‖diagInvS x‖ ^ 2 = ∑ j : Fin (k + 1), ((j.1 : ℝ) + 1)⁻¹ ^ 2 * ‖c j‖ ^ 2 := by
          have hre : RCLike.re (inner ℂ (diagInvS x) (diagInvS x)) =
              ∑ j : Fin (k + 1), ((j.1 : ℝ) + 1)⁻¹ ^ 2 * ‖c j‖ ^ 2 := by
            rw [hTx_eq, sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right]
            have hsimp : ∀ j : Fin (k + 1),
                ∑ l : Fin (k + 1),
                  starRingEnd ℂ (c j * ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ)) *
                    (c l * ((((l.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * inner ℂ (v j) (v l)) =
                  ((((j.1 : ℝ) + 1)⁻¹ ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
              rw [Finset.sum_eq_single j]
              · have hvv : inner ℂ (v j) (v j) = 1 := by
                  rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
                rw [hvv, mul_one, map_mul, Complex.conj_ofReal]
                calc starRingEnd ℂ (c j) * ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
                      (c j * ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ))
                    = ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) ^ 2 * (starRingEnd ℂ (c j) * c j) := by ring
                  _ = ((((j.1 : ℝ) + 1)⁻¹ ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
                      have hcm : starRingEnd ℂ (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
                        simpa [Complex.ofReal_pow] using RCLike.conj_mul (c j)
                      rw [hcm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
              · intro l _ hlj
                simp [(orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)]
              · intro h; exact absurd (Finset.mem_univ j) h
            simp_rw [hsimp]; rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact RCLike.ofReal_re _
          rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
          exact hre
        rw [hsq, hnorm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hjk : ((k : ℝ) + 1)⁻¹ ≤ ((j.1 : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp j.2) 1)
        exact pow_le_pow_left₀ (by positivity) hjk 2
      have hTx_le : ‖diagInvS x‖ ≤ singValSeq diagInvS isCompactOperator_diagInvS k * ‖x‖ := by
        have h := (diagInvS - A).le_opNorm x
        rw [sub_apply, hAx, sub_zero, norm_sub_truncSVD] at h
        exact h
      have hTx_sq_le : ‖diagInvS x‖ ^ 2 ≤
          singValSeq diagInvS isCompactOperator_diagInvS k ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hTx_le 2
        rwa [mul_pow] at this
      have hpos_x : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hlt_sq : singValSeq diagInvS isCompactOperator_diagInvS k ^ 2 <
          ((k : ℝ) + 1)⁻¹ ^ 2 := by
        nlinarith [singValSeq_nonneg diagInvS isCompactOperator_diagInvS k,
          show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      nlinarith
  have hhs : hsNormSqENN diagInvS isCompactOperator_diagInvS =
      ENNReal.ofReal (Real.pi ^ 2 / 6) := by
    rw [← hsNormSqENN_eq_tsum_basis stdBasisC diagInvS isCompactOperator_diagInvS]
    have hpt : ∀ n : ℕ, ‖diagInvS (stdBasisC n)‖ ^ 2 = ((n : ℝ) + 1)⁻¹ ^ 2 := fun n ↦ by
      have hTe : diagInvS (stdBasisC n) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • stdBasisC n :=
        lp.ext (funext fun m ↦ by
          have hb : ∀ k : ℕ, (stdBasisC k).1 m = lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 m := fun k ↦
            by simp [stdBasisC]
          change ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (stdBasisC n).1 m =
            ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (stdBasisC n).1 m
          rw [hb n]
          by_cases hmn : m = n
          · subst hmn; simp
          · simp [lp.single_apply, hmn])
      rw [hTe, norm_smul, inv_succ_norm, stdBasisC.orthonormal.1 n, mul_one]
    simp_rw [hpt]
    have hzeta : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) (Real.pi ^ 2 / 6) := by
      have h2 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, sub_zero] at h2
      exact h2.congr_fun fun n ↦ by push_cast; rw [one_div, inv_pow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hzeta.summable, hzeta.tsum_eq]
  exact ⟨hsing, fun k ↦ by rw [norm_sub_truncSVD, hsing k], hhs⟩

end DiagonalEll2SVD

section RectMatrix

/-- Rectangular `2 × 3` matrix `[[3, 0, 0], [0, 0, 4]]` from `ℝ³` to `ℝ²`. -/
noncomputable def rect23 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then 3 * x.ofLp 0 else 4 * x.ofLp 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
    4 fun x ↦ by
      let y : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 3 * x.ofLp 0 else 4 * x.ofLp 2)
      change ‖y‖ ≤ 4 * ‖x‖
      have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      have hy : ‖y‖ ^ 2 = (3 * x.ofLp 0) ^ 2 + (4 * x.ofLp 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

lemma isCompactOperator_rect23 : IsCompactOperator rect23 :=
  isCompactOperator_of_finiteDimensional_range' (by infer_instance)

/-- Verifies polar decomposition, exact singular values `(4, 3, 0)`, and exact rank-`1`
Eckart–Young–Mirsky error in operator norm (`3`) for `[[3, 0, 0], [0, 0, 4]]`. -/
theorem rect23_polar_and_svd :
    (∃! U : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      rect23 = U.comp (opAbs rect23 isCompactOperator_rect23) ∧
      (∀ x ∈ LinearMap.ker rect23.toLinearMap, U x = 0) ∧
      (∀ x ∈ (LinearMap.ker rect23.toLinearMap)ᗮ, ‖U x‖ = ‖x‖) ∧
      U.adjoint.comp U = (LinearMap.ker rect23.toLinearMap)ᗮ.starProjection ∧
      U.comp U.adjoint = (LinearMap.range rect23.toLinearMap).topologicalClosure.starProjection) ∧
      singValSeq rect23 isCompactOperator_rect23 0 = 4 ∧
      singValSeq rect23 isCompactOperator_rect23 1 = 3 ∧
      singValSeq rect23 isCompactOperator_rect23 2 = 0 ∧
      ‖rect23 - truncSVD rect23 isCompactOperator_rect23 1‖ = 3 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 2 then 1 else 0
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e₂]
    nlinarith [norm_nonneg e₂]
  have hnorm : ‖rect23‖ = 4 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_
    have h := rect23.le_opNorm e₂
    have hTe₂ : ‖rect23 e₂‖ = 4 := by
      have hsq : ‖rect23 e₂‖ ^ 2 = 16 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [rect23, e₂]; norm_num
      nlinarith [norm_nonneg (rect23 e₂)]
    rwa [hTe₂, he₂_norm, mul_one] at h
  have hσ0 : singValSeq rect23 isCompactOperator_rect23 0 = 4 :=
    (singValSeq_zero_eq_norm rect23 isCompactOperator_rect23).trans hnorm
  have hσ2 : singValSeq rect23 isCompactOperator_rect23 2 = 0 := by
    refine le_antisymm ?_ (singValSeq_nonneg _ _ 2)
    have hfd : FiniteDimensional ℝ (LinearMap.range rect23.toLinearMap) := inferInstance
    have hrk : Module.finrank ℝ (LinearMap.range rect23.toLinearMap) ≤ 2 :=
      (Submodule.finrank_le _).trans (by simp)
    simpa using singValSeq_le_norm_sub_of_rank_le rect23 isCompactOperator_rect23 rect23 hfd hrk
  have hσ1 : singValSeq rect23 isCompactOperator_rect23 1 = 3 := by
    refine le_antisymm ?_ ?_
    · let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.mkContinuous
          { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 4 * x.ofLp 2
            map_add' := fun _ _ ↦ by
              ext i; fin_cases i
              · simp
              · simp; ring
            map_smul' := fun _ _ ↦ by
              ext i; fin_cases i
              · simp
              · simp; ring }
          4 fun x ↦ by
            let y : EuclideanSpace ℝ (Fin 2) :=
              WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 4 * x.ofLp 2
            change ‖y‖ ≤ 4 * ‖x‖
            have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp only [Real.norm_eq_abs, sq_abs]
            have hy : ‖y‖ ^ 2 = (4 * x.ofLp 2) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
              ring
            nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
      have hsub : LinearMap.range A.toLinearMap ≤ ℝ ∙ u₁ := by
        rintro _ ⟨x, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨4 * x.ofLp 2, by
          ext i; fin_cases i <;> simp [A, u₁]⟩
      have hfd : FiniteDimensional ℝ (LinearMap.range A.toLinearMap) := inferInstance
      have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h
        change (1 : ℝ) = 0 at this; norm_num at this
      have hrk : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ 1 :=
        (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton hu₁_ne)
      have hdiff : ‖rect23 - A‖ ≤ 3 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
        have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
        have hy : ‖(rect23 - A) x‖ ^ 2 = (3 * x.ofLp 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [sub_apply, rect23, A, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk, WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
            sub_zero, sub_self, Real.norm_eq_abs, sq_abs]
          ring
        nlinarith [norm_nonneg ((rect23 - A) x), norm_nonneg x,
          sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
      exact (singValSeq_le_norm_sub_of_rank_le rect23 isCompactOperator_rect23 A hfd hrk).trans
        hdiff
    · by_contra hlt; push Not at hlt
      set A := truncSVD rect23 isCompactOperator_rect23 1
      have ⟨_, hA_rk⟩ := finrank_range_truncSVD_le rect23 isCompactOperator_rect23 1
      let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j ↦ if j = 0 then e₀ else e₂
      have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
        fin_cases i <;> fin_cases j
        · change inner ℝ e₀ e₀ = 1
          rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [e₀]
        · simp [v, e₀, e₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        · simp [v, e₀, e₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        · change inner ℝ e₂ e₂ = 1
          rw [real_inner_self_eq_norm_sq, he₂_norm]; norm_num
      set W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range v)
      have hW_fin : Module.finrank ℝ W = 2 := by
        rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
      let f : W →ₗ[ℝ] LinearMap.range A.toLinearMap := (A.toLinearMap.rangeRestrict).comp W.subtype
      have hker_nt : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        have hrg : Module.finrank ℝ (LinearMap.range f) ≤ 1 := (Submodule.finrank_le _).trans hA_rk
        rw [hbot, finrank_bot, add_zero, hW_fin] at hrn; omega
      obtain ⟨⟨x, hxW⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nt
      have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
      have hAx : A x = 0 := by simpa [f] using congrArg Subtype.val hx_ker
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxW
      have hx_eq : x.ofLp 1 = 0 := by
        rw [← hc, Fin.sum_univ_two]; simp [v, e₀, e₂]
      have hx_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [hx_eq, Real.norm_eq_abs, sq_abs]; ring
      have hTx_sq : ‖rect23 x‖ ^ 2 = 9 * x.ofLp 0 ^ 2 + 16 * x.ofLp 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [rect23, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
        ring
      have hle := (rect23 - A).le_opNorm x
      rw [sub_apply, hAx, sub_zero, norm_sub_truncSVD] at hle
      have hle_sq : ‖rect23 x‖ ^ 2 ≤
          singValSeq rect23 isCompactOperator_rect23 1 ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow] at this
      have hpos_x : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hlt_sq : singValSeq rect23 isCompactOperator_rect23 1 ^ 2 < 9 := by
        nlinarith [singValSeq_nonneg rect23 isCompactOperator_rect23 1]
      nlinarith
  exact ⟨polar_decomposition isCompactOperator_rect23, hσ0, hσ1, hσ2,
    (norm_sub_truncSVD rect23 isCompactOperator_rect23 1).trans hσ1⟩

/-- **Sharpness of Weyl singular value perturbation**: a rank-1 perturbation of `rect23` with
`‖S‖ = 1` shifts `σ₀` from `4` to `3`, saturating `weyl_singVal_diff_le`. -/
theorem weyl_singVal_sharp :
    let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else -x.ofLp 2
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
        1 fun x ↦ by
          let y : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else -x.ofLp 2
          change ‖y‖ ≤ 1 * ‖x‖
          have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]
          have hy : ‖y‖ ^ 2 = x.ofLp 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
            ring
          nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    let hS : IsCompactOperator S := isCompactOperator_of_finiteDimensional_range' inferInstance
    |singValSeq rect23 isCompactOperator_rect23 0 -
      singValSeq (rect23 + S) (isCompactOperator_rect23.add hS) 0| = ‖rect23 - (rect23 + S)‖ := by
  dsimp only
  set S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else -x.ofLp 2
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
      1 fun x ↦ by
        let y : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else -x.ofLp 2
        change ‖y‖ ≤ 1 * ‖x‖
        have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
        have hy : ‖y‖ ^ 2 = x.ofLp 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
          ring
        nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hS : IsCompactOperator S := isCompactOperator_of_finiteDimensional_range' inferInstance
  have h0 : singValSeq rect23 isCompactOperator_rect23 0 = 4 := rect23_polar_and_svd.2.1
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 2 then 1 else 0
  have hTS : singValSeq (rect23 + S) (isCompactOperator_rect23.add hS) 0 = 3 := by
    rw [singValSeq_zero_eq_norm]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_) ?_
    · have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      have hy : ‖(rect23 + S) x‖ ^ 2 = (3 * x.ofLp 0) ^ 2 + (3 * x.ofLp 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [add_apply, rect23, S, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
          add_zero, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg ((rect23 + S) x), norm_nonneg x, sq_nonneg (x.ofLp 1)]
    · have h := (rect23 + S).le_opNorm e₀
      have he₀ : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e₀]
        nlinarith [norm_nonneg e₀]
      have hTe₀ : ‖(rect23 + S) e₀‖ = 3 := by
        have hsq : ‖(rect23 + S) e₀‖ ^ 2 = 9 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [rect23, S, e₀]; norm_num
        nlinarith [norm_nonneg ((rect23 + S) e₀)]
      rwa [hTe₀, he₀, mul_one] at h
  have hdiff : ‖rect23 - (rect23 + S)‖ = 1 := by
    rw [sub_add_cancel_left, norm_neg]
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    have h := S.le_opNorm e₂
    have he₂ : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e₂]
      nlinarith [norm_nonneg e₂]
    have hSe₂ : ‖S e₂‖ = 1 := by
      have hsq : ‖S e₂‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [S, e₂]
      nlinarith [norm_nonneg (S e₂)]
    rwa [hSe₂, he₂, mul_one] at h
  rw [h0, hTS, hdiff]; norm_num

end RectMatrix
