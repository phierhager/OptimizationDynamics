/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regression tests for Riesz–Schauder–Fredholm theory

Verifies:
1. **Non-compact counterexample**: the unilateral right shift on `ℓ²(ℕ; ℝ)` is injective, not
   surjective, and therefore `1 - rightShift` is not compact (proving `IsCompactOperator` is
   strictly necessary).
2. **Compact diagonal operator `diag((n + 1)⁻¹)` on `ℓ²(ℕ; 𝕜)`** (for BOTH `𝕜 = ℝ` and `𝕜 = ℂ`):
   - `IsCompactOperator` (operator-norm limit of finite-rank truncations).
   - `0 ∈ spectrum 𝕜 diagInv` (since `ℓ²(ℕ; 𝕜)` is infinite-dimensional).
   - `μ = 1`: `finrank ker (1 - diagInv) = finrank ker (1 - diagInv*) = 1` (exact Fredholm index
     `0`).
   - `μ = 2`: `IsUnit (1 - (2⁻¹ • diagInv))`.
-/

open Metric Set Filter Topology Module
open scoped BigOperators ENNReal
open OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm

section RieszSchauderTests

private lemma two_toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_shift {f : ℕ → ℝ} (hf : Memℓp f 2) :
    Memℓp (fun n : ℕ ↦ match n with | 0 => (0 : ℝ) | k + 1 => f k) 2 := by
  rw [memℓp_gen_iff two_toReal_pos] at hf ⊢
  exact (summable_nat_add_iff 1).mp (by simpa using hf)

/-- Unilateral right shift on `ℓ²(ℕ; ℝ)`. -/
noncomputable def rightShift : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ match n with | 0 => 0 | k + 1 => x.1 k, memℓp_shift x.2⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        cases n
        · change (0 : ℝ) = 0 + 0; simp
        · rfl)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        cases n
        · change (0 : ℝ) = c * 0; simp
        · rfl) }
    1 fun x ↦ by
      rw [one_mul]
      let sx : lp (fun _ : ℕ ↦ ℝ) 2 :=
        ⟨fun n ↦ match n with | 0 => 0 | k + 1 => x.1 k, memℓp_shift x.2⟩
      have hss : Summable (fun i : ℕ ↦ ‖sx.1 i‖ ^ (2 : ℝ)) := by
        have h := (memℓp_gen_iff two_toReal_pos).mp sx.2
        rwa [two_toReal] at h
      have hsq : ‖sx‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
        have h1 := lp.norm_rpow_eq_tsum two_toReal_pos sx
        have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
        rw [two_toReal] at h1 h2
        rw [h1, h2, hss.tsum_eq_zero_add]
        simp [sx]
      have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) hsq
      simp only [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at hpow
      exact hpow.le

/-- `1 - (1 - rightShift) = rightShift` is injective, not surjective, and hence
`1 - rightShift` is NOT compact. -/
theorem id_sub_rightShift_not_compact :
    ¬ IsCompactOperator ((1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) - rightShift) := by
  intro hcomp
  have hinj : Function.Injective
      ((1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) -
        ((1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) - rightShift)) := by
    rw [sub_sub_cancel]
    intro x y hxy
    refine lp.ext (funext fun n ↦ ?_)
    have hv := congrFun (congrArg Subtype.val hxy) (n + 1)
    simpa [rightShift] using hv
  have hsurj := (injective_iff_surjective_id_sub hcomp).mp hinj
  rw [sub_sub_cancel] at hsurj
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  obtain ⟨x, hx⟩ := hsurj e0
  have hv := congrFun (congrArg Subtype.val hx) 0
  simp [rightShift, e0, lp.single_apply] at hv

private lemma inv_succ_le_one (n : ℕ) : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private lemma memℓp_diag {𝕜 : Type*} [RCLike 𝕜] {f : ℕ → 𝕜} (hf : Memℓp f 2) :
    Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : 𝕜)⁻¹) * f n) 2 := by
  rw [memℓp_gen_iff two_toReal_pos] at hf ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hf
  rw [norm_mul, norm_inv, RCLike.norm_natCast]
  have hm := mul_le_mul_of_nonneg_right (inv_succ_le_one n) (norm_nonneg (f n))
  exact Real.rpow_le_rpow (by positivity) (by simpa using hm) (by positivity)

/-- Diagonal compact operator `diag((n + 1)⁻¹)` on `ℓ²(ℕ; 𝕜)` over any `[RCLike 𝕜]`. -/
noncomputable def diagInv {𝕜 : Type*} [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (((n + 1 : ℕ) : 𝕜)⁻¹) * x.1 n, memℓp_diag x.2⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ mul_add _ (x.1 n) (y.1 n))
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change (((n + 1 : ℕ) : 𝕜)⁻¹) * (c * x.1 n) = c * ((((n + 1 : ℕ) : 𝕜)⁻¹) * x.1 n)
        ring) }
    1 fun x ↦ by
      rw [one_mul]
      let dx : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun n ↦ (((n + 1 : ℕ) : 𝕜)⁻¹) * x.1 n, memℓp_diag x.2⟩
      have hx := (memℓp_gen_iff two_toReal_pos).mp x.2
      have hdx := (memℓp_gen_iff two_toReal_pos).mp dx.2
      rw [two_toReal] at hx hdx
      have hsq : ‖dx‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        have h1 := lp.norm_rpow_eq_tsum two_toReal_pos dx
        have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
        rw [two_toReal] at h1 h2
        rw [h1, h2]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hdx hx
        change ‖(((n + 1 : ℕ) : 𝕜)⁻¹) * x.1 n‖ ^ (2 : ℝ) ≤ ‖x.1 n‖ ^ (2 : ℝ)
        rw [norm_mul, norm_inv, RCLike.norm_natCast]
        have hm := mul_le_mul_of_nonneg_right (inv_succ_le_one n) (norm_nonneg (x.1 n))
        exact Real.rpow_le_rpow (by positivity) (by simpa using hm) (by norm_num)
      have hpow := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simp only [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at hpow
      exact hpow

/-- Coordinate evaluation functional on `ℓ²(ℕ; 𝕜)`. -/
noncomputable def coordCLM {𝕜 : Type*} [RCLike 𝕜] (i : ℕ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.1 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x i

/-- Finite-rank truncation of `diagInv` keeping coordinates `n < N`. -/
noncomputable def diagInvTrunc {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ∑ i ∈ Finset.range N,
    (coordCLM (𝕜 := 𝕜) i).smulRight (lp.single 2 i (((i + 1 : ℕ) : 𝕜)⁻¹))

private lemma diagInvTrunc_apply_coord {𝕜 : Type*} [RCLike 𝕜] (k n : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (diagInvTrunc (𝕜 := 𝕜) k x).1 n =
      ∑ j ∈ Finset.range k, x.1 j * (lp.single 2 j (((j + 1 : ℕ) : 𝕜)⁻¹) :
        lp (fun _ : ℕ ↦ 𝕜) 2).1 n := by
  induction k with
  | zero => simp [diagInvTrunc]
  | succ m ih =>
    have hsplit : diagInvTrunc (𝕜 := 𝕜) (m + 1) =
        diagInvTrunc (𝕜 := 𝕜) m +
          (coordCLM (𝕜 := 𝕜) m).smulRight (lp.single 2 m (((m + 1 : ℕ) : 𝕜)⁻¹)) := by
      simp [diagInvTrunc, Finset.sum_range_succ]
    rw [hsplit, add_apply, lp.coeFn_add, Pi.add_apply, ih,
      Finset.sum_range_succ]
    rfl

theorem isCompactOperator_diagInv {𝕜 : Type*} [RCLike 𝕜] :
    IsCompactOperator (diagInv (𝕜 := 𝕜)) := by
  have htrunc_comp : ∀ N : ℕ, IsCompactOperator (diagInvTrunc (𝕜 := 𝕜) N) := fun N ↦ by
    refine isCompactOperator_of_finiteDimensional_range ?_
    let S : Set (lp (fun _ : ℕ ↦ 𝕜) 2) :=
      (fun i : ℕ ↦ (lp.single 2 i (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)) '' (Finset.range N : Set ℕ)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 S) :=
      FiniteDimensional.span_of_finite 𝕜 ((Finset.range N).finite_toSet.image _)
    refine Submodule.finiteDimensional_of_le
      (S₁ := LinearMap.range (diagInvTrunc (𝕜 := 𝕜) N).toLinearMap)
      (S₂ := Submodule.span 𝕜 S) ?_
    rintro _ ⟨x, rfl⟩
    change diagInvTrunc (𝕜 := 𝕜) N x ∈ Submodule.span 𝕜 S
    rw [diagInvTrunc, sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply]
    have heq : lp.single 2 i (((i + 1 : ℕ) : 𝕜)⁻¹) =
        (((i + 1 : ℕ) : 𝕜)⁻¹) • (lp.single 2 i (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) :=
      lp.ext (funext fun j ↦ by
        by_cases hij : j = i <;> simp [lp.single_apply, hij])
    rw [heq, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have htend : Tendsto (fun N : ℕ ↦ diagInvTrunc (𝕜 := 𝕜) N) atTop (𝓝 (diagInv (𝕜 := 𝕜))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖diagInvTrunc (𝕜 := 𝕜) k - diagInv (𝕜 := 𝕜)‖ ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      set y := (diagInvTrunc (𝕜 := 𝕜) k - diagInv (𝕜 := 𝕜)) x
      have hcoord : ∀ n : ℕ,
          y.1 n = if n < k then 0 else -((((n + 1 : ℕ) : 𝕜)⁻¹) * x.1 n) := fun n ↦ by
        have hy : y.1 n = (diagInvTrunc (𝕜 := 𝕜) k x).1 n - (diagInv (𝕜 := 𝕜) x).1 n := rfl
        rw [hy, diagInvTrunc_apply_coord]
        by_cases hn : n < k
        · rw [ite_eq_left hn, Finset.sum_eq_single n]
          · simp [diagInv, lp.single_apply, mul_comm]
          · intro j _ hne; simp [lp.single_apply, hne.symm]
          · intro hm; exact absurd (Finset.mem_range.mpr hn) hm
        · rw [ite_eq_right hn, Finset.sum_eq_zero]
          · simp [diagInv]
          · intro j hj
            have hne : n ≠ j := by have := Finset.mem_range.mp hj; omega
            simp [lp.single_apply, hne]
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ((1 / ((k + 1 : ℕ) : ℝ)) * ‖x‖) ^ (2 : ℝ) := by
        have hy_s := (memℓp_gen_iff two_toReal_pos).mp y.2
        have hx_s := (memℓp_gen_iff two_toReal_pos).mp x.2
        have h1 := lp.norm_rpow_eq_tsum two_toReal_pos y
        have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
        rw [two_toReal] at h1 h2 hy_s hx_s
        rw [Real.mul_rpow (by positivity) (norm_nonneg _), h1, h2, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hy_s (hx_s.mul_left _)
        rw [hcoord n]
        by_cases hn : n < k
        · rw [ite_eq_left hn, norm_zero, Real.zero_rpow (by norm_num)]
          positivity
        · rw [ite_eq_right hn, norm_neg, norm_mul, norm_inv, RCLike.norm_natCast]
          have hinv : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [one_div]
            exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ n + 1))
          have hm := mul_le_mul_of_nonneg_right hinv (norm_nonneg (x.1 n))
          calc ((((n + 1 : ℕ) : ℝ)⁻¹) * ‖x.1 n‖) ^ (2 : ℝ)
              ≤ (1 / ((k + 1 : ℕ) : ℝ) * ‖x.1 n‖) ^ (2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hm (by norm_num)
            _ = (1 / ((k + 1 : ℕ) : ℝ)) ^ (2 : ℝ) * ‖x.1 n‖ ^ (2 : ℝ) :=
                Real.mul_rpow (by positivity) (norm_nonneg _)
      have hpow := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hmul_nn : (0 : ℝ) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ‖x‖ := by positivity
      rw [← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul hmul_nn,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hpow
      exact hpow
    have hlt : 1 / ((k + 1 : ℕ) : ℝ) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : N + 1 ≤ k + 1))).trans_lt hN
    exact hle.trans_lt hlt
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall htrunc_comp)

/-- `ℓ²(ℕ; 𝕜)` is infinite-dimensional, so `0 ∈ spectrum 𝕜 (diagInv (𝕜 := 𝕜))`. -/
theorem zero_mem_spectrum_diagInv {𝕜 : Type*} [RCLike 𝕜] :
    (0 : 𝕜) ∈ spectrum 𝕜 (diagInv (𝕜 := 𝕜)) := by
  refine zero_mem_spectrum_of_not_finiteDimensional isCompactOperator_diagInv fun hfin ↦ ?_
  let M : ℕ := Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) + 1
  have hli : LinearIndependent 𝕜
      (fun i : Fin M ↦ (lp.single 2 i.1 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv := congrFun (congrArg Subtype.val hc) i.1
    change (∑ j : Fin M, c j • (lp.single 2 j.1 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)).1 i.1 = 0 at hv
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply] at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ hne
      have hne' : j.1 ≠ i.1 := fun he ↦ hne (Fin.ext he)
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Exact Fredholm index `0` at `μ = 1` for `diagInv` over both `ℝ` and `ℂ`. -/
theorem finrank_ker_diagInv_one {𝕜 : Type*} [RCLike 𝕜] :
    Module.finrank 𝕜 (LinearMap.ker
      ((1 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) - diagInv).toLinearMap) = 1 ∧
    Module.finrank 𝕜 (LinearMap.ker
      ((1 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) -
        clmDual diagInv).toLinearMap) = 1 := by
  let D : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := diagInv
  let I : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := 1
  have h1 : Module.finrank 𝕜 (LinearMap.ker (I - D).toLinearMap) = 1 := by
    have hker : LinearMap.ker (I - D).toLinearMap =
        Submodule.span 𝕜 {(lp.single 2 0 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)} := by
      ext x; constructor
      · intro hx
        have h0 : (I - D) x = 0 := hx
        refine Submodule.mem_span_singleton.mpr ⟨x.1 0, lp.ext (funext fun n ↦ ?_)⟩
        cases n with
        | zero => simp [lp.single_apply]
        | succ k =>
          have hv := congrFun (congrArg Subtype.val h0) (k + 1)
          change x.1 (k + 1) - (((k + 2 : ℕ) : 𝕜)⁻¹) * x.1 (k + 1) = 0 at hv
          have hfac : (1 - (((k + 2 : ℕ) : 𝕜)⁻¹)) * x.1 (k + 1) = 0 := by
            rw [sub_mul, one_mul]; exact hv
          have hne : (1 : 𝕜) - (((k + 2 : ℕ) : 𝕜)⁻¹) ≠ 0 := by
            intro heq
            have hinv : (((k + 2 : ℕ) : 𝕜)⁻¹) = 1 := (sub_eq_zero.mp heq).symm
            have hcast : ((k + 2 : ℕ) : 𝕜) = 1 := by
              have := congrArg Inv.inv hinv; simpa using this
            have hnat : k + 2 = 1 := by exact_mod_cast hcast
            omega
          simp [lp.single_apply, (mul_eq_zero.mp hfac).resolve_left hne]
      · intro hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change (I - D) (c • lp.single 2 0 (1 : 𝕜)) = 0
        refine lp.ext (funext fun n ↦ ?_)
        change c * (lp.single 2 0 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2).1 n -
          (((n + 1 : ℕ) : 𝕜)⁻¹) * (c * (lp.single 2 0 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2).1 n) = 0
        cases n <;> simp [lp.single_apply]
    rw [hker, finrank_span_singleton]
    intro h0
    have hv := congrFun (congrArg Subtype.val h0) 0
    simp [lp.single_apply] at hv
  exact ⟨h1,
    (finrank_ker_eq_finrank_ker_dual (T := D) isCompactOperator_diagInv).symm.trans h1⟩

/-- `2` is in the resolvent set: `IsUnit (1 - (2⁻¹ • diagInv))` over both `ℝ` and `ℂ`. -/
theorem isUnit_diagInv_two {𝕜 : Type*} [RCLike 𝕜] :
    IsUnit ((1 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) -
      (2 : 𝕜)⁻¹ • diagInv) := by
  let D : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := diagInv
  let I : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := 1
  have hcomp : IsCompactOperator ((2 : 𝕜)⁻¹ • D) :=
    isCompactOperator_diagInv.smul (2 : 𝕜)⁻¹
  refine (isUnit_iff_injective_id_sub hcomp).mpr fun a b hab ↦ ?_
  have h0 : (I - (2 : 𝕜)⁻¹ • D) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  refine sub_eq_zero.mp (lp.ext (funext fun n ↦ ?_))
  have hv := congrFun (congrArg Subtype.val h0) n
  change (a - b).1 n - (2 : 𝕜)⁻¹ * ((((n + 1 : ℕ) : 𝕜)⁻¹) * (a - b).1 n) = 0 at hv
  have hfac : (1 - (2 : 𝕜)⁻¹ * (((n + 1 : ℕ) : 𝕜)⁻¹)) * (a - b).1 n = 0 := by
    rw [sub_mul, one_mul, mul_assoc]; exact hv
  have hne : (1 : 𝕜) - (2 : 𝕜)⁻¹ * (((n + 1 : ℕ) : 𝕜)⁻¹) ≠ 0 := by
    intro heq
    have hmul : (2 : 𝕜)⁻¹ * (((n + 1 : ℕ) : 𝕜)⁻¹) = 1 := (sub_eq_zero.mp heq).symm
    have hprod : (2 * (n + 1) : ℕ) = 1 := by
      have h1 : ((2 * (n + 1) : ℕ) : 𝕜) = 1 := by
        have h2 : (((2 * (n + 1) : ℕ) : 𝕜))⁻¹ = 1 := by
          push_cast at hmul ⊢; rw [mul_inv]; exact hmul
        have := congrArg Inv.inv h2; simpa using this
      exact_mod_cast h1
    omega
  exact (mul_eq_zero.mp hfac).resolve_left hne

-- Instantiate over both `ℝ` and `ℂ`.
example : (0 : ℝ) ∈ spectrum ℝ (diagInv (𝕜 := ℝ)) := zero_mem_spectrum_diagInv
example : (0 : ℂ) ∈ spectrum ℂ (diagInv (𝕜 := ℂ)) := zero_mem_spectrum_diagInv
example := finrank_ker_diagInv_one (𝕜 := ℝ)
example := finrank_ker_diagInv_one (𝕜 := ℂ)
example := isUnit_diagInv_two (𝕜 := ℝ)
example := isUnit_diagInv_two (𝕜 := ℂ)

end RieszSchauderTests
