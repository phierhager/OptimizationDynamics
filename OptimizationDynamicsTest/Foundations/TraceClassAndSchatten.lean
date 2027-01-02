/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Normed.TraceClassAndSchatten
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ZetaValues

/-!
# Regression tests for Ky Fan Norms, Schatten `p`-Norms, Mirsky's Theorem, and Trace-Class

Verifies:
1. **Geometric diagonal operator `diag(2^{-n})` on `ℓ²(ℕ; ℂ)`**:
   compact, trace-class, exact `singValSeq T k = 2^{-k}` for **all** `k : ℕ`, exact
   `Tr(T) = 2`, exact `‖T‖₁ = 2`, exact `‖T‖_p = (1 - 2^{-p})^{-1/p}` for **all** `p > 0`, and
   exact rank-`k` Mirsky error `2^{-k} (1 - 2^{-p})^{-1/p}` for **all** `k : ℕ` and `p > 0`.
2. **Strict inclusion `𝔖₁ ⊊ 𝔖₂`**: `diag((n + 1)⁻¹)` on `ℓ²(ℕ; ℂ)` has
   `hsNormSqENN T = π² / 6 < ⊤` (`‖T‖₂ < ⊤`) yet `¬ IsTraceClass T` (harmonic series diverges).
3. **Non-commuting `2 × 2` matrix `T = [[0, 2], [3, 0]]` on `EuclideanSpace ℝ (Fin 2)`**:
   `Tr(T) = 0`, `‖T‖₁ = 5`, exact duality attained by `B = [[0, 1], [1, 0]]` (`‖B‖ = 1`,
   `Tr(B ∘ T) = 5`), and exact trace cyclicity `Tr(B ∘ T) = Tr(T ∘ B)`.
-/

open Metric Set Filter Topology Module
open scoped BigOperators ENNReal InnerProductSpace
open OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral
open OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung
open OptimizationDynamics.Foundations.Analysis.Normed.TraceClassAndSchatten

section GeometricEll2

/-- Complex `ℓ²(ℕ; ℂ)` Hilbert space. -/
abbrev Ell2CT : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma two_toRealT : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
private lemma two_toRealT_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma half_pow_norm (n : ℕ) :
    ‖(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)‖ = (2 : ℝ)⁻¹ ^ n := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma half_pow_le_one (n : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma memℓp_diagGeom (x : Ell2CT) :
    Memℓp (fun n : ℕ ↦ (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n) 2 := by
  rw [memℓp_gen_iff two_toRealT_pos]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((memℓp_gen_iff two_toRealT_pos).mp x.2)
  rw [norm_mul, half_pow_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one (by positivity) (half_pow_le_one n) (by norm_num))

/-- Geometric diagonal operator `(T x)_n = 2^{-n} x_n` on `ℓ²(ℕ; ℂ)`. -/
noncomputable def diagGeom : Ell2CT →L[ℂ] Ell2CT :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n, memℓp_diagGeom x⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * (c * x.1 n) =
          c * ((((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n)
        ring) }
    1 fun x ↦ by
      rw [one_mul]
      let y : Ell2CT := ⟨fun n ↦ (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n, memℓp_diagGeom x⟩
      have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp y.2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp x.2
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        rw [← two_toRealT, lp.norm_rpow_eq_tsum two_toRealT_pos y,
          lp.norm_rpow_eq_tsum two_toRealT_pos x, two_toRealT]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy hsx
        change ‖(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n‖ ^ (2 : ℝ) ≤ ‖x.1 n‖ ^ (2 : ℝ)
        rw [norm_mul, half_pow_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (by positivity) (half_pow_le_one n) (by norm_num))
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
      norm_num at h; exact h

/-- Finite-rank truncation of `diagGeom` to the first `N` coordinates. -/
noncomputable def diagGeomTrunc (N : ℕ) : Ell2CT →L[ℂ] Ell2CT :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toRealT_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toRealT_pos).mp (memℓp_diagGeom x))
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow two_toRealT_pos.ne']; positivity⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        change (if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * (x.1 n + y.1 n) else 0) =
          (if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0) +
          (if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * y.1 n else 0)
        split_ifs <;> simp [mul_add])
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change (if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * (c * x.1 n) else 0) =
          c * (if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0)
        split_ifs <;> [ring; simp]) }
    1 fun x ↦ by
      rw [one_mul]
      let y : Ell2CT :=
        ⟨fun n ↦ if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toRealT_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toRealT_pos).mp (memℓp_diagGeom x))
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow two_toRealT_pos.ne']; positivity⟩
      have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp y.2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp x.2
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        rw [← two_toRealT, lp.norm_rpow_eq_tsum two_toRealT_pos y,
          lp.norm_rpow_eq_tsum two_toRealT_pos x, two_toRealT]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy hsx
        change ‖if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0‖ ^ (2 : ℝ) ≤
          ‖x.1 n‖ ^ (2 : ℝ)
        split_ifs
        · rw [norm_mul, half_pow_norm, Real.mul_rpow (by positivity) (norm_nonneg _)]
          exact mul_le_of_le_one_left (by positivity)
            (Real.rpow_le_one (by positivity) (half_pow_le_one n) (by norm_num))
        · rw [norm_zero, Real.zero_rpow (by norm_num)]; positivity
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
      norm_num at h; exact h

lemma norm_diagGeom_sub_trunc (M : ℕ) :
    ‖diagGeom - diagGeomTrunc M‖ ≤ (2 : ℝ)⁻¹ ^ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsy : Summable (fun n ↦ ‖((diagGeom - diagGeomTrunc M) x).1 n‖ ^ (2 : ℝ)) := by
    simpa [two_toRealT] using
      (memℓp_gen_iff two_toRealT_pos).mp ((diagGeom - diagGeomTrunc M) x).2
  have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
    simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp x.2
  have hsq : ‖(diagGeom - diagGeomTrunc M) x‖ ^ (2 : ℝ) ≤
      ((2 : ℝ)⁻¹ ^ M * ‖x‖) ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg x), ← two_toRealT,
      lp.norm_rpow_eq_tsum two_toRealT_pos, lp.norm_rpow_eq_tsum two_toRealT_pos,
      two_toRealT, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy (hsx.mul_left _)
    change ‖(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n -
      (if n < M then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0)‖ ^ (2 : ℝ) ≤
      ((2 : ℝ)⁻¹ ^ M) ^ (2 : ℝ) * ‖x.1 n‖ ^ (2 : ℝ)
    by_cases hn : n < M
    · rw [ite_eq_left hn, sub_self, norm_zero, Real.zero_rpow (by norm_num)]; positivity
    · push Not at hn
      rw [ite_eq_right (by omega), sub_zero, norm_mul, half_pow_norm,
        Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num))
        (by positivity)
  have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ M * ‖x‖)] at h
  norm_num at h; simpa [one_div] using h

lemma finrank_range_diagGeomTrunc_le (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (diagGeomTrunc N).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range (diagGeomTrunc N).toLinearMap) ≤ N := by
  let g : Fin N → Ell2CT := fun j ↦ lp.single 2 j.1 1
  have hsub : LinearMap.range (diagGeomTrunc N).toLinearMap ≤ Submodule.span ℂ (Set.range g) := by
    rintro _ ⟨x, rfl⟩
    have heq : diagGeomTrunc N x =
        ∑ j : Fin N, ((((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ) * x.1 j.1) • g j := by
      refine lp.ext (funext fun n ↦ ?_)
      change (if n < N then (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * x.1 n else 0) =
        (∑ j : Fin N, ((((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ) * x.1 j.1) • g j).1 n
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
    change diagGeomTrunc N x ∈ Submodule.span ℂ (Set.range g)
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range g)
  exact ⟨Submodule.finiteDimensional_of_le hsub,
    (Submodule.finrank_mono hsub).trans ((finrank_range_le_card g).trans_eq (Fintype.card_fin N))⟩

lemma isCompactOperator_diagGeom : IsCompactOperator diagGeom := by
  have htend : Tendsto diagGeomTrunc atTop (𝓝 diagGeom) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num))) ε hε
    refine ⟨N, fun M hM ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_diagGeom_sub_trunc M).trans_lt
      (by simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ M)] using hN M hM)
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto htend
    (Eventually.of_forall fun N ↦
      isCompactOperator_of_finiteDimensional_range' (finrank_range_diagGeomTrunc_le N).1)

/-- Standard Hilbert basis of `ℓ²(ℕ; ℂ)`. -/
noncomputable def stdBasisCT : HilbertBasis ℕ ℂ Ell2CT :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n ↦ lp.single 2 n (1 : ℂ))
    (orthonormal_iff_ite.mpr fun i j ↦ by
      rw [lp.inner_eq_tsum]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, tsum_eq_single i]
        · simp [lp.single_apply]
        · intro n hn; simp [lp.single_apply, hn]
      · rw [ite_eq_right hij]; convert tsum_zero with n
        by_cases hni : n = i
        · subst hni; simp [lp.single_apply, hij]
        · simp [lp.single_apply, hni])
    (eq_bot_iff.mpr fun x hx ↦ lp.ext (funext fun n ↦ by
      have h0 : inner ℂ (lp.single 2 n (1 : ℂ)) x = 0 :=
        hx _ (Submodule.subset_span (Set.mem_range_self n))
      rw [lp.inner_eq_tsum, tsum_eq_single n] at h0
      · simpa [lp.single_apply] using h0
      · intro m hm; simp [lp.single_apply, hm]))

/-- **Exact Schatten `p`-norms, Trace, and Mirsky Error for `diag(2^{-n})`**:
1. For ALL `k : ℕ`, `singValSeq diagGeom k = 2^{-k}`.
2. `IsTraceClass diagGeom`, `‖diagGeom‖₁ = 2`, and `spectralTrace diagGeom = 2`.
3. For ALL `p > 0`, `‖diagGeom‖_p = (1 - 2^{-p})^{-1/p}`.
4. For ALL `k : ℕ` and `p > 0`, the Mirsky rank-`k` error equals `2^{-k} (1 - 2^{-p})^{-1/p}`. -/
theorem diagGeom_schatten_trace_mirsky :
    (∀ k : ℕ, singValSeq diagGeom isCompactOperator_diagGeom k = (2 : ℝ)⁻¹ ^ k) ∧
      IsTraceClass diagGeom isCompactOperator_diagGeom ∧
      schattenNormENN diagGeom isCompactOperator_diagGeom 1 = ENNReal.ofReal 2 ∧
      spectralTrace diagGeom isCompactOperator_diagGeom = 2 ∧
      (∀ {p : ℝ}, 0 < p →
        schattenNormENN diagGeom isCompactOperator_diagGeom p =
          ENNReal.ofReal ((1 - (2 : ℝ)⁻¹ ^ p)⁻¹ ^ p⁻¹)) ∧
      (∀ (k : ℕ) {p : ℝ}, 0 < p →
        schattenNormENN (diagGeom - truncSVD diagGeom isCompactOperator_diagGeom k)
          (isCompactOperator_diagGeom.sub (isCompactOperator_of_finiteDimensional_range'
            (finrank_range_truncSVD_le diagGeom isCompactOperator_diagGeom k).1)) p =
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k * (1 - (2 : ℝ)⁻¹ ^ p)⁻¹ ^ p⁻¹)) := by
  have hsing : ∀ k : ℕ, singValSeq diagGeom isCompactOperator_diagGeom k = (2 : ℝ)⁻¹ ^ k := by
    intro k
    refine le_antisymm ?_ ?_
    · have ⟨hfd, hrk⟩ := finrank_range_diagGeomTrunc_le k
      exact (singValSeq_le_norm_sub_of_rank_le diagGeom isCompactOperator_diagGeom
        (diagGeomTrunc k) hfd hrk).trans (norm_diagGeom_sub_trunc k)
    · by_contra hlt; push Not at hlt
      let v : Fin (k + 1) → Ell2CT := fun j ↦ lp.single 2 j.1 (1 : ℂ)
      have hv_orth : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j ↦ by
        have := orthonormal_iff_ite.mp stdBasisCT.orthonormal i.1 j.1
        by_cases hij : i = j
        · subst hij; simp [v, stdBasisCT] at this ⊢
        · simpa [v, stdBasisCT, hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)] using this
      set W : Submodule ℂ Ell2CT := Submodule.span ℂ (Set.range v)
      have hW_fin : Module.finrank ℂ W = k + 1 := by
        rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
      have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
      set A := truncSVD diagGeom isCompactOperator_diagGeom k
      have ⟨_, hA_rk⟩ := finrank_range_truncSVD_le diagGeom isCompactOperator_diagGeom k
      let f : W →ₗ[ℂ] LinearMap.range A.toLinearMap := (A.toLinearMap.rangeRestrict).comp W.subtype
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
          exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre; exact hre
      have hTx_ge : ((2 : ℝ)⁻¹ ^ k) ^ 2 * ‖x‖ ^ 2 ≤ ‖diagGeom x‖ ^ 2 := by
        have hTx_eq : diagGeom x =
            ∑ j : Fin (k + 1), (c j * (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ)) • v j := by
          rw [← hc, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, show diagGeom (v j) = (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ) • v j from
            lp.ext (funext fun n ↦ by
              change (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 1 n =
                (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 1 n
              by_cases hnj : n = j.1
              · subst hnj; simp
              · simp [lp.single_apply, hnj]), smul_smul]
        have hsq : ‖diagGeom x‖ ^ 2 = ∑ j : Fin (k + 1), ((2 : ℝ)⁻¹ ^ j.1) ^ 2 * ‖c j‖ ^ 2 := by
          have hre : RCLike.re (inner ℂ (diagGeom x) (diagGeom x)) =
              ∑ j : Fin (k + 1), ((2 : ℝ)⁻¹ ^ j.1) ^ 2 * ‖c j‖ ^ 2 := by
            rw [hTx_eq, sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right]
            have hsimp : ∀ j : Fin (k + 1),
                ∑ l : Fin (k + 1),
                  starRingEnd ℂ (c j * (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ)) *
                    (c l * (((2 : ℝ)⁻¹ ^ l.1 : ℝ) : ℂ) * inner ℂ (v j) (v l)) =
                  ((((2 : ℝ)⁻¹ ^ j.1) ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
              rw [Finset.sum_eq_single j]
              · have hvv : inner ℂ (v j) (v j) = 1 := by
                  rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
                rw [hvv, mul_one, map_mul, Complex.conj_ofReal]
                calc starRingEnd ℂ (c j) * (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ) *
                      (c j * (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ))
                    = (((2 : ℝ)⁻¹ ^ j.1 : ℝ) : ℂ) ^ 2 * (starRingEnd ℂ (c j) * c j) := by ring
                  _ = ((((2 : ℝ)⁻¹ ^ j.1) ^ 2 * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
                      have hcm : starRingEnd ℂ (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
                        simpa [Complex.ofReal_pow] using RCLike.conj_mul (c j)
                      rw [hcm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
              · intro l _ hlj
                simp [(orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)]
              · intro h; exact absurd (Finset.mem_univ j) h
            simp_rw [hsimp]; rw [map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
          rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre; exact hre
        rw [hsq, hnorm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_succ_iff.mp j.2)) 2
      have hTx_le : ‖diagGeom x‖ ≤ singValSeq diagGeom isCompactOperator_diagGeom k * ‖x‖ := by
        have h := (diagGeom - A).le_opNorm x
        rw [sub_apply, hAx, sub_zero, norm_sub_truncSVD] at h; exact h
      have hTx_sq : ‖diagGeom x‖ ^ 2 ≤
          singValSeq diagGeom isCompactOperator_diagGeom k ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hTx_le 2; rwa [mul_pow] at this
      have hpos_x : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hlt_sq : singValSeq diagGeom isCompactOperator_diagGeom k ^ 2 <
          ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
        nlinarith [singValSeq_nonneg diagGeom isCompactOperator_diagGeom k,
          show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
      nlinarith
  have hgeom_p : ∀ {p : ℝ}, 0 < p →
      ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ^ p = ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ p)⁻¹ := by
    intro p hp
    have hr_lt : (2 : ℝ)⁻¹ ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
    have hr_nn : 0 ≤ (2 : ℝ)⁻¹ ^ p := Real.rpow_nonneg (by norm_num) p
    have hpt : ∀ n : ℕ, ((2 : ℝ)⁻¹ ^ n) ^ p = ((2 : ℝ)⁻¹ ^ p) ^ n := fun n ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hsum := hasSum_geometric_of_lt_one hr_nn hr_lt
    calc ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ^ p
        = ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ p) ^ n) :=
          tsum_congr fun n ↦ by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, hpt n]
      _ = ENNReal.ofReal (∑' n : ℕ, ((2 : ℝ)⁻¹ ^ p) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hr_nn _) hsum.summable).symm
      _ = ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ p)⁻¹ := by rw [hsum.tsum_eq]
  have hschat : ∀ {p : ℝ}, 0 < p →
      schattenNormENN diagGeom isCompactOperator_diagGeom p =
        ENNReal.ofReal ((1 - (2 : ℝ)⁻¹ ^ p)⁻¹ ^ p⁻¹) := fun {p} hp ↦ by
    unfold schattenNormENN
    simp_rw [hsing]
    rw [hgeom_p hp, ENNReal.ofReal_rpow_of_nonneg
      (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) hp.le)))
      (inv_nonneg.mpr hp.le)]
  have h1 : schattenNormENN diagGeom isCompactOperator_diagGeom 1 = ENNReal.ofReal 2 := by
    rw [hschat zero_lt_one]; norm_num
  have hTC : IsTraceClass diagGeom isCompactOperator_diagGeom := by
    unfold IsTraceClass; rw [h1]; exact ENNReal.ofReal_lt_top
  have htr : spectralTrace diagGeom isCompactOperator_diagGeom = 2 := by
    rw [← (opTrace_eq_tsum_basis stdBasisCT hTC).2]
    have hpt : ∀ n : ℕ, inner ℂ (stdBasisCT n) (diagGeom (stdBasisCT n)) =
        (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := fun n ↦ by
      have hTe : diagGeom (stdBasisCT n) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) • stdBasisCT n :=
        lp.ext (funext fun m ↦ by
          have hb : ∀ k : ℕ, (stdBasisCT k).1 m = lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 m :=
            fun k ↦ by simp [stdBasisCT]
          change (((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * (stdBasisCT n).1 m =
            (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * (stdBasisCT n).1 m
          rw [hb n]; by_cases hmn : m = n
          · subst hmn; simp
          · simp [lp.single_apply, hmn])
      rw [hTe, inner_smul_right, inner_self_eq_norm_sq_to_K, stdBasisCT.orthonormal.1 n]; simp
    simp_rw [hpt]
    have hsum := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    have hc := (Complex.ofRealCLM.hasSum hsum).tsum_eq
    change ∑' n : ℕ, Complex.ofRealCLM ((2 : ℝ)⁻¹ ^ n) = 2
    rw [hc]; change (((1 - (2 : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) = 2; norm_num
  have hmir : ∀ (k : ℕ) {p : ℝ}, 0 < p →
      schattenNormENN (diagGeom - truncSVD diagGeom isCompactOperator_diagGeom k)
        (isCompactOperator_diagGeom.sub (isCompactOperator_of_finiteDimensional_range'
          (finrank_range_truncSVD_le diagGeom isCompactOperator_diagGeom k).1)) p =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k * (1 - (2 : ℝ)⁻¹ ^ p)⁻¹ ^ p⁻¹) := fun k {p} hp ↦ by
    rw [(mirsky_eckart_young_schatten diagGeom isCompactOperator_diagGeom k hp).2.2.1]
    simp_rw [hsing, pow_add, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k),
      ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [ENNReal.tsum_mul_left, hgeom_p hp,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg
        (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) hp.le)))
        (inv_nonneg.mpr hp.le),
      ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨hsing, hTC, h1, htr, hschat, hmir⟩

end GeometricEll2

section StrictInclusion

/-- Diagonal operator `(T x)_n = x_n / (n + 1)` on `ℓ²(ℕ; ℂ)` is Hilbert–Schmidt
(`‖T‖₂² = π² / 6 < ⊤`) yet NOT trace-class (`‖T‖₁ = ⊤`, harmonic series diverges). -/
noncomputable def diagHarm : Ell2CT →L[ℂ] Ell2CT :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toRealT_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toRealT_pos).mp x.2)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
            Real.mul_rpow (by positivity) (norm_nonneg _)]
          exact mul_le_of_le_one_left (by positivity)
            (Real.rpow_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (c * x.1 n) =
          c * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n); ring) }
    1 fun x ↦ by
      rw [one_mul]
      let y : Ell2CT := ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n, by
        change Memℓp _ 2
        rw [memℓp_gen_iff two_toRealT_pos]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          ((memℓp_gen_iff two_toRealT_pos).mp x.2)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))⟩
      have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp y.2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp x.2
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        rw [← two_toRealT, lp.norm_rpow_eq_tsum two_toRealT_pos y,
          lp.norm_rpow_eq_tsum two_toRealT_pos x, two_toRealT]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy hsx
        change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n‖ ^ (2 : ℝ) ≤ ‖x.1 n‖ ^ (2 : ℝ)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
      norm_num at h; exact h

lemma isCompactOperator_diagHarm : IsCompactOperator diagHarm := by
  let trunc : ℕ → Ell2CT →L[ℂ] Ell2CT := fun N ↦
    LinearMap.mkContinuous
      { toFun := fun x ↦
          ⟨fun n ↦ if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0, by
            change Memℓp _ 2
            rw [memℓp_gen_iff two_toRealT_pos]
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
              ((memℓp_gen_iff two_toRealT_pos).mp (diagHarm x).2)
            split_ifs
            · exact le_rfl
            · rw [norm_zero, Real.zero_rpow two_toRealT_pos.ne']; positivity⟩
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
        let y : Ell2CT := ⟨fun n ↦ if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0, by
          change Memℓp _ 2
          rw [memℓp_gen_iff two_toRealT_pos]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
            ((memℓp_gen_iff two_toRealT_pos).mp (diagHarm x).2)
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow two_toRealT_pos.ne']; positivity⟩
        have hsy : Summable (fun n ↦ ‖y.1 n‖ ^ (2 : ℝ)) := by
          simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp y.2
        have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
          simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp x.2
        have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
          rw [← two_toRealT, lp.norm_rpow_eq_tsum two_toRealT_pos y,
            lp.norm_rpow_eq_tsum two_toRealT_pos x, two_toRealT]
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy hsx
          change ‖if n < N then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0‖ ^ (2 : ℝ) ≤
            ‖x.1 n‖ ^ (2 : ℝ)
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
              Real.mul_rpow (by positivity) (norm_nonneg _)]
            exact mul_le_of_le_one_left (by positivity)
              (Real.rpow_le_one (by positivity)
                (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num))
          · rw [norm_zero, Real.zero_rpow (by norm_num)]; positivity
        have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at h
        norm_num at h; exact h
  have hcomp : ∀ N : ℕ, IsCompactOperator (trunc N) := fun N ↦ by
    let g : Fin N → Ell2CT := fun j ↦ lp.single 2 j.1 1
    have hsub : LinearMap.range (trunc N).toLinearMap ≤ Submodule.span ℂ (Set.range g) := by
      rintro _ ⟨x, rfl⟩
      have heq : trunc N x = ∑ j : Fin N, (((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 j.1) • g j := by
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
          intro j _; simp [g, lp.single_apply, show n ≠ j.1 from fun h ↦ hn (h ▸ j.2)]
      change trunc N x ∈ _; rw [heq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range g)
    exact isCompactOperator_of_finiteDimensional_range' (Submodule.finiteDimensional_of_le hsub)
  have htend : Tendsto trunc atTop (𝓝 diagHarm) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun M hM ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle : ‖diagHarm - trunc M‖ ≤ ((M : ℝ) + 1)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hsy : Summable (fun n ↦ ‖((diagHarm - trunc M) x).1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp ((diagHarm - trunc M) x).2
      have hsx : Summable (fun n ↦ ‖x.1 n‖ ^ (2 : ℝ)) := by
        simpa [two_toRealT] using (memℓp_gen_iff two_toRealT_pos).mp x.2
      have hsq : ‖(diagHarm - trunc M) x‖ ^ (2 : ℝ) ≤ (((M : ℝ) + 1)⁻¹ * ‖x‖) ^ (2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg x), ← two_toRealT,
          lp.norm_rpow_eq_tsum two_toRealT_pos, lp.norm_rpow_eq_tsum two_toRealT_pos,
          two_toRealT, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsy (hsx.mul_left _)
        change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n -
          (if n < M then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x.1 n else 0)‖ ^ (2 : ℝ) ≤
          (((M : ℝ) + 1)⁻¹) ^ (2 : ℝ) * ‖x.1 n‖ ^ (2 : ℝ)
        by_cases hn : n < M
        · rw [ite_eq_left hn, sub_self, norm_zero, Real.zero_rpow (by norm_num)]; positivity
        · push Not at hn
          rw [ite_eq_right (by omega), sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity)
              (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
              (by norm_num)) (by positivity)
      have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (by positivity : 0 ≤ ((M : ℝ) + 1)⁻¹ * ‖x‖)] at h
      norm_num at h; exact h
    have hM' : (N : ℝ) ≤ M := by exact_mod_cast hM
    exact hle.trans_lt ((inv_lt_comm₀ hε (by positivity)).mp (lt_of_lt_of_le hN (by linarith)))
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto htend (Eventually.of_forall hcomp)

/-- **Strict inclusion `𝔖₁ ⊊ 𝔖₂`**: `diag((n + 1)⁻¹)` is Hilbert–Schmidt
(`schattenNormENN T 2 < ⊤`) yet NOT trace-class (`¬ IsTraceClass T`). -/
theorem diagHarm_hs_not_traceClass :
    schattenNormENN diagHarm isCompactOperator_diagHarm 2 < ⊤ ∧
      ¬ IsTraceClass diagHarm isCompactOperator_diagHarm := by
  have hhs : hsNormSqENN diagHarm isCompactOperator_diagHarm =
      ENNReal.ofReal (Real.pi ^ 2 / 6) := by
    rw [← hsNormSqENN_eq_tsum_basis stdBasisCT diagHarm isCompactOperator_diagHarm]
    have hpt : ∀ n : ℕ, ‖diagHarm (stdBasisCT n)‖ ^ 2 = ((n : ℝ) + 1)⁻¹ ^ 2 := fun n ↦ by
      have hTe : diagHarm (stdBasisCT n) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • stdBasisCT n :=
        lp.ext (funext fun m ↦ by
          have hb : ∀ k : ℕ, (stdBasisCT k).1 m = lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 m :=
            fun k ↦ by simp [stdBasisCT]
          change ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (stdBasisCT n).1 m =
            ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (stdBasisCT n).1 m
          rw [hb n]; by_cases hmn : m = n
          · subst hmn; simp
          · simp [lp.single_apply, hmn])
      rw [hTe, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        stdBasisCT.orthonormal.1 n, mul_one]
    simp_rw [hpt]
    have h2 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h2
    have hzeta : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) (Real.pi ^ 2 / 6) :=
      h2.congr_fun fun n ↦ by push_cast; rw [one_div, inv_pow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hzeta.summable, hzeta.tsum_eq]
  have h2_lt : schattenNormENN diagHarm isCompactOperator_diagHarm 2 < ⊤ := by
    by_contra htop; push Not at htop
    have : schattenNormENN diagHarm isCompactOperator_diagHarm 2 ^ 2 = ⊤ := by
      rw [top_le_iff.mp htop]; simp
    rw [schattenNormENN_two_sq, hhs] at this
    exact ENNReal.ofReal_ne_top this
  have hnot_tc : ¬ IsTraceClass diagHarm isCompactOperator_diagHarm := fun htc ↦ by
    have hsum_k : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
      have hs : Summable (singValSeq diagHarm isCompactOperator_diagHarm) :=
        summable_of_sum_le (singValSeq_nonneg diagHarm isCompactOperator_diagHarm)
          (c := (schattenNormENN diagHarm isCompactOperator_diagHarm 1).toReal) fun s ↦ by
          have h1 : ENNReal.ofReal (∑ k ∈ s, singValSeq diagHarm isCompactOperator_diagHarm k) ≤
              schattenNormENN diagHarm isCompactOperator_diagHarm 1 := by
            rw [schattenNormENN_one, ENNReal.ofReal_sum_of_nonneg
              fun k _ ↦ singValSeq_nonneg _ _ k]
            exact ENNReal.sum_le_tsum s
          have h2 := ENNReal.toReal_mono htc.ne h1
          rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ singValSeq_nonneg _ _ k)] at h2
      have hge : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ ≤ singValSeq diagHarm isCompactOperator_diagHarm k := by
        intro k
        by_contra hlt; push Not at hlt
        let v : Fin (k + 1) → Ell2CT := fun j ↦ lp.single 2 j.1 (1 : ℂ)
        have hv_orth : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j ↦ by
          have := orthonormal_iff_ite.mp stdBasisCT.orthonormal i.1 j.1
          by_cases hij : i = j
          · subst hij; simp [v, stdBasisCT] at this ⊢
          · simpa [v, stdBasisCT, hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)] using this
        set W : Submodule ℂ Ell2CT := Submodule.span ℂ (Set.range v)
        have hW_fin : Module.finrank ℂ W = k + 1 := by
          rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
        have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
        set A := truncSVD diagHarm isCompactOperator_diagHarm k
        have ⟨_, hA_rk⟩ := finrank_range_truncSVD_le diagHarm isCompactOperator_diagHarm k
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
            exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
          rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre; exact hre
        have hTx_ge : ((k : ℝ) + 1)⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ ‖diagHarm x‖ ^ 2 := by
          have hTx_eq : diagHarm x =
              ∑ j : Fin (k + 1), (c j * ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ)) • v j := by
            rw [← hc, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, show diagHarm (v j) = ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) • v j from
              lp.ext (funext fun n ↦ by
                change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 1 n =
                  ((((j.1 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.1 1 n
                by_cases hnj : n = j.1
                · subst hnj; simp
                · simp [lp.single_apply, hnj]), smul_smul]
          have hsq : ‖diagHarm x‖ ^ 2 = ∑ j : Fin (k + 1), ((j.1 : ℝ) + 1)⁻¹ ^ 2 * ‖c j‖ ^ 2 := by
            have hre : RCLike.re (inner ℂ (diagHarm x) (diagHarm x)) =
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
              exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
            rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
            exact hre
          rw [hsq, hnorm_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity)
            (inv_anti₀ (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp j.2) 1)) 2
        have hTx_le : ‖diagHarm x‖ ≤ singValSeq diagHarm isCompactOperator_diagHarm k * ‖x‖ := by
          have h := (diagHarm - A).le_opNorm x
          rw [sub_apply, hAx, sub_zero, norm_sub_truncSVD] at h; exact h
        have hTx_sq : ‖diagHarm x‖ ^ 2 ≤
            singValSeq diagHarm isCompactOperator_diagHarm k ^ 2 * ‖x‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hTx_le 2; rwa [mul_pow] at this
        have hpos_x : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
        have hlt_sq : singValSeq diagHarm isCompactOperator_diagHarm k ^ 2 <
            ((k : ℝ) + 1)⁻¹ ^ 2 := by
          nlinarith [singValSeq_nonneg diagHarm isCompactOperator_diagHarm k,
            show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
        nlinarith
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge hs
    have hnot : ¬ Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := fun h ↦ by
      have h1 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
        (summable_nat_add_iff 1).mp (by simpa [one_div] using h)
      exact Real.not_summable_natCast_inv h1
    exact hnot hsum_k
  exact ⟨h2_lt, hnot_tc⟩

end StrictInclusion

section NonComm2x2

/-- Non-commuting matrix `T = [[0, 2], [3, 0]]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mat0230 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * x.ofLp 1 else 3 * x.ofLp 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring) }
    3 fun x ↦ by
      let y : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * x.ofLp 1 else 3 * x.ofLp 0
      change ‖y‖ ≤ 3 * ‖x‖
      have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      have hy : ‖y‖ ^ 2 = (2 * x.ofLp 1) ^ 2 + (3 * x.ofLp 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (x.ofLp 1)]

/-- Swap matrix `B = [[0, 1], [1, 0]]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def swap2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x.ofLp 1 else x.ofLp 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
    1 fun x ↦ by
      let y : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x.ofLp 1 else x.ofLp 0
      change ‖y‖ ≤ 1 * ‖x‖
      have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      have hy : ‖y‖ ^ 2 = x.ofLp 1 ^ 2 + x.ofLp 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg y, norm_nonneg x]

lemma isCompactOperator_mat0230 : IsCompactOperator mat0230 :=
  isCompactOperator_of_finiteDimensional_range' inferInstance

/-- Verifies `Tr(T) = 0`, `‖T‖₁ = 5`, exact cyclicity `Tr(B ∘ T) = Tr(T ∘ B) = 5`, and
saturation of `traceNorm_eq_sup_dual` on the non-commuting pair `T = [[0, 2], [3, 0]]`,
`B = [[0, 1], [1, 0]]`. -/
theorem mat0230_trace_cyclicity_duality :
    let hT := isCompactOperator_mat0230
    spectralTrace mat0230 hT = 0 ∧
      spectralTrace (swap2.comp mat0230) (hT.clm_comp swap2) = 5 ∧
      spectralTrace (mat0230.comp swap2) (hT.comp_clm swap2) = 5 ∧
      schattenNormENN mat0230 hT 1 = ENNReal.ofReal 5 := by
  have hT := isCompactOperator_mat0230
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    WithLp.toLp 2 fun i ↦ if i = j then 1 else 0
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    HilbertBasis.mkOfOrthogonalEqBot (v := e)
      (orthonormal_iff_ite.mpr fun i j ↦ by
        fin_cases i <;> fin_cases j
        · change inner ℝ (e 0) (e 0) = 1
          rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e]
        · simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        · simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        · change inner ℝ (e 1) (e 1) = 1
          rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e])
      (eq_bot_iff.mpr fun x hx ↦ by
        ext i
        have h0 : inner ℝ (e i) x = 0 := hx _ (Submodule.subset_span (Set.mem_range_self i))
        fin_cases i <;>
          simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h0)
  have hTC : IsTraceClass mat0230 hT := by
    have : ∀ k ≥ 2, singValSeq mat0230 hT k = 0 := fun k hk ↦ by
      refine le_antisymm ?_ (singValSeq_nonneg _ _ k)
      have hrk : Module.finrank ℝ (LinearMap.range mat0230.toLinearMap) ≤ k :=
        (Submodule.finrank_le _).trans (by simpa using hk)
      simpa using singValSeq_le_norm_sub_of_rank_le mat0230 hT mat0230 inferInstance hrk
    unfold IsTraceClass; rw [schattenNormENN_one]
    have hfin : ∑' k : ℕ, ENNReal.ofReal (singValSeq mat0230 hT k) =
        ∑ k ∈ Finset.range 2, ENNReal.ofReal (singValSeq mat0230 hT k) :=
      tsum_eq_sum fun k hk ↦ by
        have hge : 2 ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
        simp [this k hge]
    rw [hfin]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have htr : spectralTrace mat0230 hT = 0 := by
    rw [← (opTrace_eq_tsum_basis b hTC).2, tsum_fintype, Fin.sum_univ_two]
    simp [b, e, mat0230, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have htr_BT : spectralTrace (swap2.comp mat0230) (hT.clm_comp swap2) = 5 := by
    rw [← (opTrace_eq_tsum_basis b (isTraceClass_comp_left swap2 hTC)).2,
      tsum_fintype, Fin.sum_univ_two]
    simp [b, e, mat0230, swap2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num
  have htr_TB : spectralTrace (mat0230.comp swap2) (hT.comp_clm swap2) = 5 := by
    rw [← opTrace_comp_comm swap2 hTC, htr_BT]
  have hnorm1 : schattenNormENN mat0230 hT 1 = ENNReal.ofReal 5 := by
    have hge : ENNReal.ofReal 5 ≤ schattenNormENN mat0230 hT 1 := by
      have hB1 : ‖swap2‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc ENNReal.ofReal 5
          = ENNReal.ofReal ‖spectralTrace (swap2.comp mat0230) (hT.clm_comp swap2)‖ := by
            rw [htr_BT]; norm_num
        _ ≤ ENNReal.ofReal ‖swap2‖ * schattenNormENN mat0230 hT 1 :=
            norm_opTrace_comp_le swap2 hTC
        _ ≤ 1 * schattenNormENN mat0230 hT 1 :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hB1) zero_le
        _ = schattenNormENN mat0230 hT 1 := one_mul _
    have hle : schattenNormENN mat0230 hT 1 ≤ ENNReal.ofReal 5 := by
      let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.mkContinuous
          { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 3 * x.ofLp 0
            map_add' := fun _ _ ↦ by
              ext i; fin_cases i
              · simp
              · simp; ring
            map_smul' := fun _ _ ↦ by
              ext i; fin_cases i
              · simp
              · simp; ring }
          3 fun x ↦ by
            let y : EuclideanSpace ℝ (Fin 2) :=
              WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 3 * x.ofLp 0
            change ‖y‖ ≤ 3 * ‖x‖
            have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
            have hy : ‖y‖ ^ 2 = (3 * x.ofLp 0) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [y, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]; ring
            nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (x.ofLp 1)]
      have h0 : singValSeq mat0230 hT 0 ≤ 3 := by
        rw [singValSeq_zero_eq_norm]; exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
      have h1 : singValSeq mat0230 hT 1 ≤ 2 := by
        have hsub : LinearMap.range A.toLinearMap ≤ ℝ ∙ e 1 := by
          rintro _ ⟨x, rfl⟩
          exact Submodule.mem_span_singleton.mpr ⟨3 * x.ofLp 0, by
            ext i; fin_cases i <;> simp [A, e]⟩
        have he1_ne : e 1 ≠ 0 := fun h ↦ by
          have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h
          change (1 : ℝ) = 0 at this; norm_num at this
        have hrk : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ 1 :=
          (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton he1_ne)
        have hdiff : ‖mat0230 - A‖ ≤ 2 :=
          ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
            have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
            have hy : ‖(mat0230 - A) x‖ ^ 2 = (2 * x.ofLp 1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [sub_apply, mat0230, A, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
                AddHom.coe_mk, WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue, ↓reduceIte,
                one_ne_zero, sub_zero, sub_self, Real.norm_eq_abs, sq_abs]; ring
            nlinarith [norm_nonneg ((mat0230 - A) x), norm_nonneg x, sq_nonneg (x.ofLp 0)]
        exact (singValSeq_le_norm_sub_of_rank_le mat0230 hT A inferInstance hrk).trans hdiff
      have hge2 : ∀ k ≥ 2, singValSeq mat0230 hT k = 0 := fun k hk ↦ by
        refine le_antisymm ?_ (singValSeq_nonneg _ _ k)
        have hrk : Module.finrank ℝ (LinearMap.range mat0230.toLinearMap) ≤ k :=
          (Submodule.finrank_le _).trans (by simpa using hk)
        simpa using singValSeq_le_norm_sub_of_rank_le mat0230 hT mat0230 inferInstance hrk
      rw [schattenNormENN_one, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        have hge : 2 ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
        simp [hge2 k hge], Finset.sum_range_succ, Finset.sum_range_one]
      rw [← ENNReal.ofReal_add (singValSeq_nonneg _ _ 0) (singValSeq_nonneg _ _ 1)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact le_antisymm hle hge
  exact ⟨htr, htr_BT, htr_TB, hnorm1⟩

end NonComm2x2
