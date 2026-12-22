/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.SetValued
public import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Solodov–Svaiter hybrid proximal extragradient (HPE) methods

This module formalizes the relative-error hybrid proximal extragradient (HPE) framework of
[solodov1999] and its non-asymptotic pointwise and ergodic complexity bounds of [monteiro2010] on
arbitrary real Hilbert spaces:

* `SetValuedOperator.enlargement`: the Brøndsted–Rockafellar / Burachik–Iusem–Svaiter
  `ε`-enlargement `A^ε(y) = {v | ∀ z w, w ∈ A z → ⟪v - w, y - z⟫_ℝ ≥ -ε}`.
* `IsHPESeq`: a sequence `(x, y, v)` with stepsizes `lam` and enlargements `ε` satisfying
  `v k ∈ A^{ε k}(y k)`, the relative-error criterion
  `‖lam k • v k + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2`, and the
  extragradient update `x (k + 1) = x k - lam k • v k`.
* `hpe_fejer_monotone_and_step_sum`: exact one-step Lyapunov contraction, Fejér monotonicity
  relative to `A.zeros`, and summable squared step displacements.
* `hpe_weak_convergence`: weak convergence of both `(x k)` and `(y k)` to a zero of a maximally
  monotone operator `A` when `0 < c ≤ lam k`, together with `‖y k - x k‖ → 0`, `‖v k‖ → 0`, and
  `ε k → 0`.
* `hpe_pointwise_best_iterate_rate`: `O(1 / √N)` best-iterate dual residual and `O(1 / N)`
  enlargement bound.
* `hpe_ergodic_rate`: `O(1 / Λ_N)` ergodic residual and `O(1 / Λ_N)` ergodic enlargement bound
  with exact membership of the ergodic pair `(ȳ N, v̄ N)` in the graph of `A^{ε̄ N}`.
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section Enlargement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `ε`-enlargement `A^ε(y)` of a set-valued operator `A`: vectors `v` satisfying
`⟪v - w, y - z⟫_ℝ ≥ -ε` for every pair `(z, w)` in the graph of `A`. When `ε = 0` and `A` is
maximally monotone, `A^0 = A`. -/
def SetValuedOperator.enlargement (A : SetValuedOperator H) (ε : ℝ) (y : H) : Set H :=
  {v : H | ∀ ⦃z w : H⦄, w ∈ A z → -ε ≤ ⟪v - w, y - z⟫_ℝ}

/-- Every element of `A y` lies in `A^ε(y)` for every `ε ≥ 0` when `A` is monotone. -/
@[folklore, nolint taxonomy]
theorem SetValuedOperator.IsMonotone.mem_enlargement {A : SetValuedOperator H}
    (hA : A.IsMonotone) {ε : ℝ} (hε : 0 ≤ ε) {y v : H} (hv : v ∈ A y) :
    v ∈ A.enlargement ε y :=
  fun _ _ hw ↦ (neg_nonpos.mpr hε).trans (hA hv hw)

/-- Weak–strong closedness of the `ε`-enlargement graph of a maximally monotone operator:
if `y k ⇀ p`, `v k → b` strongly, `ε k → 0`, and `v k ∈ A^{ε k}(y k)`, then `b ∈ A p`. -/
@[folklore, nolint taxonomy]
theorem SetValuedOperator.IsMaximallyMonotone.mem_of_tendsto_enlargement
    [CompleteSpace H] {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone)
    {y v : ℕ → H} {ε : ℕ → ℝ} {p b : H}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ H (y n)) atTop (𝓝 (toWeakSpace ℝ H p)))
    (hv : Tendsto v atTop (𝓝 b))
    (hε : Tendsto ε atTop (𝓝 0))
    (hmem : ∀ n, v n ∈ A.enlargement (ε n) (y n)) : b ∈ A p := by
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto_toWeakSpace hy).exists_norm_le
  apply hA.mem_of_related
  intro z w hw
  have hsmall : Tendsto (fun n ↦ ⟪v n - b, y n - z⟫_ℝ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ ‖v n - b‖ * (C + ‖z‖)) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul] using (hv.sub_const b).norm.mul_const (C + ‖z‖)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with n
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hC _ (mem_range_self n)) le_rfl)) (norm_nonneg _))
  have hweak : Tendsto (fun n ↦ ⟪b - w, y n - z⟫_ℝ) atTop (𝓝 ⟪b - w, p - z⟫_ℝ) := by
    have h1 := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy (b - w)
    have h2 : Tendsto (fun n ↦ ⟪y n, b - w⟫_ℝ - ⟪z, b - w⟫_ℝ) atTop
        (𝓝 (⟪p, b - w⟫_ℝ - ⟪z, b - w⟫_ℝ)) := h1.sub_const _
    simpa only [← inner_sub_left, real_inner_comm _ (b - w)] using h2
  have he (n : ℕ) : ⟪v n - w, y n - z⟫_ℝ = ⟪v n - b, y n - z⟫_ℝ + ⟪b - w, y n - z⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  have hlim : Tendsto (fun n ↦ ⟪v n - w, y n - z⟫_ℝ) atTop (𝓝 ⟪b - w, p - z⟫_ℝ) := by
    simp_rw [he]
    simpa only [zero_add] using hsmall.add hweak
  have hneg : Tendsto (fun n ↦ -ε n) atTop (𝓝 0) := by simpa using hε.neg
  exact le_of_tendsto_of_tendsto hneg hlim (Eventually.of_forall fun n ↦ hmem n hw)

end Enlargement

section HPE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A **Solodov–Svaiter hybrid proximal extragradient (HPE)** sequence for a set-valued operator
`A` with relative error tolerance `σ`, stepsizes `lam`, enlargement errors `ε`, outer iterates
`x`, proximal trial points `y`, and approximate operator values `v`. -/
def IsHPESeq (A : SetValuedOperator H) (σ : ℝ) (lam ε : ℕ → ℝ) (x y v : ℕ → H) : Prop :=
  (∀ k, 0 < lam k) ∧
  (∀ k, 0 ≤ ε k) ∧
  (∀ k, v k ∈ A.enlargement (ε k) (y k)) ∧
  (∀ k, ‖lam k • v k + y k - x k‖ ^ 2 + 2 * lam k * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2) ∧
  (∀ k, x (k + 1) = x k - lam k • v k)

/-- Fundamental one-step HPE descent inequality against any zero `z ∈ A.zeros` ([solodov1999]):
`‖x (k + 1) - z‖ ^ 2 + (1 - σ ^ 2) * ‖y k - x k‖ ^ 2 ≤ ‖x k - z‖ ^ 2`. -/
@[cite solodov1999 "Lemma 4.1, one-step HPE descent" (relation := exact), nolint taxonomy]
theorem hpe_one_step_le {A : SetValuedOperator H} {σ : ℝ} {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hh : IsHPESeq A σ lam ε x y v) {z : H} (hz : z ∈ A.zeros) (k : ℕ) :
    ‖x (k + 1) - z‖ ^ 2 + (1 - σ ^ 2) * ‖y k - x k‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
  have hlam : 0 < lam k := hh.1 k
  have hmono : -ε k ≤ ⟪v k, y k - z⟫_ℝ := by
    have h := hh.2.2.1 k (show (0 : H) ∈ A z from hz)
    simpa only [sub_zero] using h
  have hrel := hh.2.2.2.1 k
  have hupd : x (k + 1) - z = (x k - z) - lam k • v k := by
    rw [hh.2.2.2.2 k]; abel
  have hexp1 : ‖x (k + 1) - z‖ ^ 2 =
      ‖x k - z‖ ^ 2 - 2 * lam k * ⟪v k, x k - z⟫_ℝ + ‖lam k • v k‖ ^ 2 := by
    rw [hupd, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x k - z) (v k)]
    ring
  have hsplit : ⟪v k, x k - z⟫_ℝ = ⟪v k, y k - z⟫_ℝ - ⟪v k, y k - x k⟫_ℝ := by
    rw [← inner_sub_right, show (y k - z) - (y k - x k) = x k - z by abel]
  have hexp2 : ‖lam k • v k + y k - x k‖ ^ 2 =
      ‖lam k • v k‖ ^ 2 + 2 * lam k * ⟪v k, y k - x k⟫_ℝ + ‖y k - x k‖ ^ 2 := by
    rw [show lam k • v k + y k - x k = lam k • v k + (y k - x k) by abel,
      norm_add_sq_real, real_inner_smul_left]
    ring
  have hmono_scaled := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * lam k)
  nlinarith [hexp1, hsplit, hexp2, hrel, hmono_scaled]

/-- **Fejér monotonicity and step-displacement summability for HPE ([solodov1999]).**
For `σ ∈ [0, 1)`, any HPE sequence is Fejér monotone relative to `A.zeros`, satisfies
`(1 - σ ^ 2) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2`, and has summable squared
displacements `∑ ‖y k - x k‖ ^ 2 < ∞`. -/
@[cite solodov1999 "Proposition 4.1, Fejér monotonicity of HPE" (relation := exact),
  nolint taxonomy]
theorem hpe_fejer_monotone_and_step_sum {A : SetValuedOperator H} {σ : ℝ} {lam ε : ℕ → ℝ}
    {x y v : ℕ → H} (hh : IsHPESeq A σ lam ε x y v) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    FejerMonotone x A.zeros ∧
      (∀ z ∈ A.zeros, ∀ N : ℕ,
        (1 - σ ^ 2) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2) ∧
      (A.zeros.Nonempty → Summable (fun k ↦ ‖y k - x k‖ ^ 2)) := by
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hfejer : FejerMonotone x A.zeros := fun z hz k ↦ by
    have hstep := hpe_one_step_le hh hz k
    have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
      nlinarith [mul_nonneg h1σ.le (sq_nonneg ‖y k - x k‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsum_le (z : H) (hz : z ∈ A.zeros) (N : ℕ) :
      (1 - σ ^ 2) * ∑ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2 := by
    have htel : ∀ M : ℕ,
        ‖x M - z‖ ^ 2 + (1 - σ ^ 2) * ∑ k ∈ range M, ‖y k - x k‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [hpe_one_step_le hh hz m]
    linarith [htel N, sq_nonneg ‖x N - z‖]
  refine ⟨hfejer, hsum_le, fun ⟨z, hz⟩ ↦ ?_⟩
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖x 0 - z‖ ^ 2 / (1 - σ ^ 2))
    fun N ↦ ?_
  rw [le_div_iff₀ h1σ]
  linarith [hsum_le z hz N]

/-- **Weak convergence of Solodov–Svaiter HPE ([solodov1999], Theorem 4.2).**
For a maximally monotone operator `A` on an arbitrary real Hilbert space with `A.zeros.Nonempty`,
relative error `σ ∈ [0, 1)`, and stepsizes bounded below by `c > 0`, both the outer iterates
`(x k)` and proximal trial points `(y k)` converge weakly to a common zero `z ∈ A.zeros`, while
`‖y k - x k‖ → 0`, `‖v k‖ → 0`, and `ε k → 0` strongly. -/
@[main_result, cite solodov1999 "Theorem 4.2, weak convergence of HPE" (relation := exact),
  convergence (problem := monotone) (algorithm := proximalPoint) (mode := lastIterate)]
theorem hpe_weak_convergence [CompleteSpace H] {A : SetValuedOperator H}
    (hA : A.IsMaximallyMonotone) (hzero : A.zeros.Nonempty)
    {σ c : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hc : 0 < c)
    {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hh : IsHPESeq A σ lam ε x y v) (hlam : ∀ k, c ≤ lam k) :
    (∃ z ∈ A.zeros,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z))) ∧
    Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) ∧
    Tendsto ε atTop (𝓝 0) := by
  obtain ⟨hfejer, _, hsum⟩ := hpe_fejer_monotone_and_step_sum hh hσ0 hσ1
  have hdisp : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    simpa using (hsum hzero).tendsto_atTop_zero.sqrt
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ hh.2.1 k) (fun k ↦ ?_)
      (by simpa using (hsum hzero).tendsto_atTop_zero.const_mul (σ ^ 2 / (2 * c)))
    have hrel := hh.2.2.2.1 k
    have h1 : 2 * c * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2 := by
      have hmul : 2 * c * ε k ≤ 2 * lam k * ε k := by
        nlinarith [hlam k, hh.2.1 k]
      linarith [sq_nonneg ‖lam k • v k + y k - x k‖]
    have h2 : ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2 / (2 * c) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show σ ^ 2 * ‖y k - x k‖ ^ 2 / (2 * c) = (σ ^ 2 / (2 * c)) * ‖y k - x k‖ ^ 2 by ring]
  have hv_lim : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg (v _)) (fun k ↦ ?_)
      (by simpa using hdisp.const_mul ((1 + σ) / c))
    have hrel := hh.2.2.2.1 k
    have hres_sq : ‖lam k • v k + y k - x k‖ ^ 2 ≤ (σ * ‖y k - x k‖) ^ 2 := by
      rw [mul_pow]
      nlinarith [hh.1 k, hh.2.1 k]
    have hres : ‖lam k • v k + y k - x k‖ ≤ σ * ‖y k - x k‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ0 (norm_nonneg _))).mp hres_sq
    have htri : lam k * ‖v k‖ ≤ ‖lam k • v k + y k - x k‖ + ‖y k - x k‖ := by
      have heq : lam k • v k = (lam k • v k + y k - x k) - (y k - x k) := by abel
      have hnorm : ‖lam k • v k‖ ≤ ‖lam k • v k + y k - x k‖ + ‖y k - x k‖ := by
        calc ‖lam k • v k‖ = ‖(lam k • v k + y k - x k) - (y k - x k)‖ := congrArg norm heq
          _ ≤ ‖lam k • v k + y k - x k‖ + ‖y k - x k‖ := norm_sub_le _ _
      rwa [norm_smul, Real.norm_of_nonneg (hh.1 k).le] at hnorm
    have hcl : c * ‖v k‖ ≤ (1 + σ) * ‖y k - x k‖ := by
      nlinarith [hlam k, norm_nonneg (v k)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [hcl]
  have hweak_x : ∃ z ∈ A.zeros,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    refine hfejer.weak_convergence hzero fun φ hφ p hp ↦ ?_
    have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y (φ k))) atTop (𝓝 (toWeakSpace ℝ H p)) := by
      rw [tendsto_toWeakSpace_iff_forall_tendsto_inner]
      intro w
      have hx_in := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hp w
      have hdiff_in : Tendsto (fun k ↦ ⟪y (φ k) - x (φ k), w⟫_ℝ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_)
          (by simpa using (hdisp.comp hφ.tendsto_atTop).mul_const ‖w‖)
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
      have := hdiff_in.add hx_in
      simpa only [inner_sub_left, sub_add_cancel, zero_add] using this
    have hv_zero : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hv_lim.comp hφ.tendsto_atTop)
    exact hA.mem_of_tendsto_enlargement hy_weak hv_zero (hε_lim.comp hφ.tendsto_atTop)
      (fun k ↦ hh.2.2.1 (φ k))
  obtain ⟨z, hz, hx_z⟩ := hweak_x
  have hy_z : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    rw [tendsto_toWeakSpace_iff_forall_tendsto_inner]
    intro w
    have hx_in := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hx_z w
    have hdiff_in : Tendsto (fun k ↦ ⟪y k - x k, w⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hdisp.mul_const ‖w‖)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    have := hdiff_in.add hx_in
    simpa only [inner_sub_left, sub_add_cancel, zero_add] using this
  exact ⟨⟨z, hz, hx_z, hy_z⟩, hdisp, hv_lim, hε_lim⟩

/-- **Pointwise best-iterate complexity of HPE ([monteiro2010], Theorem 4.4).**
For any `N ≥ 1`, `σ ∈ [0, 1)`, and stepsizes `lam k ≥ c > 0`, there exists `k < N` such that
`v k ∈ A^{ε k}(y k)` with `‖v k‖ = O(1 / √N)` and `ε k = O(1 / N)`. -/
@[main_result, cite monteiro2010 "Theorem 4.4, pointwise O(1/sqrt(N)) complexity of HPE"
  (relation := exact),
  convergence (problem := monotone) (algorithm := proximalPoint) (mode := bestIterate)
    (rate := "O(1/sqrt(N)) dual residual and O(1/N) enlargement")]
theorem hpe_pointwise_best_iterate_rate {A : SetValuedOperator H}
    {σ c : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hc : 0 < c)
    {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hh : IsHPESeq A σ lam ε x y v) (hlam : ∀ k, c ≤ lam k)
    {z : H} (hz : z ∈ A.zeros) {N : ℕ} (hN : 1 ≤ N) :
    ∃ k < N, v k ∈ A.enlargement (ε k) (y k) ∧
      ‖v k‖ ≤ ((1 + σ) / (c * Real.sqrt (1 - σ ^ 2))) * ‖x 0 - z‖ / Real.sqrt (N : ℝ) ∧
      ε k ≤ (σ ^ 2 / (2 * c * (1 - σ ^ 2))) * ‖x 0 - z‖ ^ 2 / (N : ℝ) := by
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := (hpe_fejer_monotone_and_step_sum hh hσ0 hσ1).2.1 z hz N
  have hex : ∃ k ∈ range N, ‖y k - x k‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2 / ((1 - σ ^ 2) * (N : ℝ)) := by
    by_contra h
    push Not at h
    have hlt : ∑ k ∈ range N, (‖x 0 - z‖ ^ 2 / ((1 - σ ^ 2) * (N : ℝ))) <
        ∑ k ∈ range N, ‖y k - x k‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hN⟩ h
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have heq : (1 - σ ^ 2) * ((N : ℝ) * (‖x 0 - z‖ ^ 2 / ((1 - σ ^ 2) * (N : ℝ)))) =
        ‖x 0 - z‖ ^ 2 := by
      field_simp [h1σ.ne', hN_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left hlt h1σ]
  obtain ⟨k, hkN, hdk_sq⟩ := hex
  refine ⟨k, mem_range.mp hkN, hh.2.2.1 k, ?_, ?_⟩
  · have hdk : ‖y k - x k‖ ≤ ‖x 0 - z‖ / (Real.sqrt (1 - σ ^ 2) * Real.sqrt (N : ℝ)) := by
      have hsq : ‖y k - x k‖ ^ 2 ≤
          (‖x 0 - z‖ / (Real.sqrt (1 - σ ^ 2) * Real.sqrt (N : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt h1σ.le, Real.sq_sqrt hN_pos.le]
        exact hdk_sq
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hrel := hh.2.2.2.1 k
    have hres_sq : ‖lam k • v k + y k - x k‖ ^ 2 ≤ (σ * ‖y k - x k‖) ^ 2 := by
      rw [mul_pow]; nlinarith [hh.1 k, hh.2.1 k]
    have hres : ‖lam k • v k + y k - x k‖ ≤ σ * ‖y k - x k‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ0 (norm_nonneg _))).mp hres_sq
    have htri : lam k * ‖v k‖ ≤ ‖lam k • v k + y k - x k‖ + ‖y k - x k‖ := by
      have heq : lam k • v k = (lam k • v k + y k - x k) - (y k - x k) := by abel
      have hnorm : ‖lam k • v k‖ ≤ ‖lam k • v k + y k - x k‖ + ‖y k - x k‖ := by
        calc ‖lam k • v k‖ = ‖(lam k • v k + y k - x k) - (y k - x k)‖ := congrArg norm heq
          _ ≤ ‖lam k • v k + y k - x k‖ + ‖y k - x k‖ := norm_sub_le _ _
      rwa [norm_smul, Real.norm_of_nonneg (hh.1 k).le] at hnorm
    have hvk : ‖v k‖ ≤ ((1 + σ) / c) * ‖y k - x k‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [hlam k, norm_nonneg (v k)]
    calc ‖v k‖ ≤ ((1 + σ) / c) * (‖x 0 - z‖ / (Real.sqrt (1 - σ ^ 2) * Real.sqrt (N : ℝ))) :=
          hvk.trans (mul_le_mul_of_nonneg_left hdk (by positivity))
      _ = ((1 + σ) / (c * Real.sqrt (1 - σ ^ 2))) * ‖x 0 - z‖ / Real.sqrt (N : ℝ) := by
          field_simp [hc.ne', (Real.sqrt_pos.mpr h1σ).ne', (Real.sqrt_pos.mpr hN_pos).ne']
  · have hrel := hh.2.2.2.1 k
    have h1 : 2 * c * ε k ≤ σ ^ 2 * ‖y k - x k‖ ^ 2 := by
      have hmul : 2 * c * ε k ≤ 2 * lam k * ε k := by nlinarith [hlam k, hh.2.1 k]
      linarith [sq_nonneg ‖lam k • v k + y k - x k‖]
    have h2 : ε k ≤ (σ ^ 2 / (2 * c)) * ‖y k - x k‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ε k ≤ (σ ^ 2 / (2 * c)) * (‖x 0 - z‖ ^ 2 / ((1 - σ ^ 2) * (N : ℝ))) :=
          h2.trans (mul_le_mul_of_nonneg_left hdk_sq (by positivity))
      _ = (σ ^ 2 / (2 * c * (1 - σ ^ 2))) * ‖x 0 - z‖ ^ 2 / (N : ℝ) := by
          field_simp [hc.ne', h1σ.ne', hN_pos.ne']

/-- **Ergodic `O(1 / Λ_N)` complexity of HPE ([monteiro2010], Theorem 4.7).**
Let `Λ_N = ∑_{k<N} lam k`, `ȳ_N = Λ_N⁻¹ ∑ lam k • y k`, `v̄_N = Λ_N⁻¹ ∑ lam k • v k`, and
`ε̄_N = Λ_N⁻¹ ∑ lam k * (ε k + ⟪v k, y k - ȳ_N⟫_ℝ)`. Then `v̄_N ∈ A^{ε̄_N}(ȳ_N)` with
`‖v̄_N‖ ≤ 2 * ‖x 0 - z‖ / Λ_N` and `ε̄_N ≤ (2 + (√(1 - σ ^ 2))⁻¹) ^ 2 * ‖x 0 - z‖ ^ 2 / (2 * Λ_N)`.
When `lam k ≥ c > 0`, `Λ_N ≥ c * N`, giving the full `O(1 / N)` ergodic complexity. -/
@[main_result, cite monteiro2010 "Theorem 4.7, ergodic O(1/N) complexity of HPE"
  (relation := exact),
  convergence (problem := monotone) (algorithm := proximalPoint) (mode := ergodic)
    (rate := "O(1/N) ergodic dual residual and enlargement")]
theorem hpe_ergodic_rate {A : SetValuedOperator H}
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {lam ε : ℕ → ℝ} {x y v : ℕ → H}
    (hh : IsHPESeq A σ lam ε x y v) {z : H} (hz : z ∈ A.zeros) {N : ℕ} (hN : 1 ≤ N) :
    let Λ := ∑ k ∈ range N, lam k
    let yBar := Λ⁻¹ • ∑ k ∈ range N, lam k • y k
    let vBar := Λ⁻¹ • ∑ k ∈ range N, lam k • v k
    let εBar := Λ⁻¹ * ∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ)
    0 < Λ ∧
      vBar ∈ A.enlargement εBar yBar ∧
      ‖vBar‖ ≤ 2 * ‖x 0 - z‖ / Λ ∧
      εBar ≤ (2 + (Real.sqrt (1 - σ ^ 2))⁻¹) ^ 2 * ‖x 0 - z‖ ^ 2 / (2 * Λ) := by
  dsimp only
  set Λ := ∑ k ∈ range N, lam k
  set yBar := Λ⁻¹ • ∑ k ∈ range N, lam k • y k
  set vBar := Λ⁻¹ • ∑ k ∈ range N, lam k • v k
  set εBar := Λ⁻¹ * ∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ)
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hΛ_pos : 0 < Λ := Finset.sum_pos (fun k _ ↦ hh.1 k) ⟨0, mem_range.mpr hN⟩
  obtain ⟨hfejer, hsum_disp, _⟩ := hpe_fejer_monotone_and_step_sum hh hσ0 hσ1
  have hx_bd (k : ℕ) : ‖x k - z‖ ≤ ‖x 0 - z‖ := hfejer.antitone_norm_sub hz (Nat.zero_le k)
  refine ⟨hΛ_pos, ?_, ?_, ?_⟩
  · intro u w hw
    have hsum_in : -∑ k ∈ range N, lam k * ε k ≤
        ∑ k ∈ range N, lam k * ⟪v k - w, y k - u⟫_ℝ := by
      have hle : ∑ k ∈ range N, lam k * (-ε k) ≤ ∑ k ∈ range N, lam k * ⟪v k - w, y k - u⟫_ℝ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hh.2.2.1 k hw) (hh.1 k).le
      simpa only [mul_neg, Finset.sum_neg_distrib] using hle
    have hid : ∑ k ∈ range N, lam k * ⟪v k - w, y k - u⟫_ℝ =
        (∑ k ∈ range N, lam k * ⟪v k, y k - yBar⟫_ℝ) + Λ * ⟪vBar - w, yBar - u⟫_ℝ := by
      have h1 : ∀ k, lam k * ⟪v k - w, y k - u⟫_ℝ =
          lam k * ⟪v k, y k - yBar⟫_ℝ + lam k * ⟪v k, yBar - u⟫_ℝ -
            lam k * ⟪w, y k - u⟫_ℝ := by
        intro k
        rw [inner_sub_left,
          show y k - u = (y k - yBar) + (yBar - u) by abel,
          inner_add_right]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hv_sum : ∑ k ∈ range N, lam k * ⟪v k, yBar - u⟫_ℝ = Λ * ⟪vBar, yBar - u⟫_ℝ := by
        dsimp only [vBar]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul,
          sum_inner]
        exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
      have hw_sum : ∑ k ∈ range N, lam k * ⟪w, y k - u⟫_ℝ = Λ * ⟪w, yBar - u⟫_ℝ := by
        have hy_sum : ∑ k ∈ range N, lam k • (y k - u) = Λ • (yBar - u) := by
          calc ∑ k ∈ range N, lam k • (y k - u)
              = (∑ k ∈ range N, lam k • y k) - (∑ k ∈ range N, lam k) • u := by
                  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
            _ = Λ • (Λ⁻¹ • ∑ k ∈ range N, lam k • y k) - Λ • u := by
                  rw [smul_smul, mul_inv_cancel₀ hΛ_pos.ne', one_smul]
            _ = Λ • (yBar - u) := by rw [← smul_sub]
        calc ∑ k ∈ range N, lam k * ⟪w, y k - u⟫_ℝ
            = ⟪w, ∑ k ∈ range N, lam k • (y k - u)⟫_ℝ := by
                rw [inner_sum]
                exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_right _ _ _).symm
          _ = ⟪w, Λ • (yBar - u)⟫_ℝ := by rw [hy_sum]
          _ = Λ * ⟪w, yBar - u⟫_ℝ := real_inner_smul_right _ _ _
      rw [hv_sum, hw_sum, inner_sub_left]
      ring
    have hΛ_ineq : -(∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ)) ≤
        Λ * ⟪vBar - w, yBar - u⟫_ℝ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hΛ_ineq (inv_nonneg.mpr hΛ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hΛ_pos.ne', one_mul, mul_neg] at hmul
    exact hmul
  · have htel_v : ∑ k ∈ range N, lam k • v k = x 0 - x N := by
      have hstep (k : ℕ) : lam k • v k = x k - x (k + 1) := by
        rw [hh.2.2.2.2 k]; abel
      simp_rw [hstep]
      have htele : ∀ M : ℕ, ∑ k ∈ range M, (x k - x (k + 1)) = x 0 - x M := by
        intro M
        induction M with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; abel
      exact htele N
    have hnorm_v : ‖∑ k ∈ range N, lam k • v k‖ ≤ 2 * ‖x 0 - z‖ := by
      rw [htel_v, show x 0 - x N = (x 0 - z) - (x N - z) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hx_bd N])
    dsimp only [vBar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ_pos.le), le_div_iff₀ hΛ_pos]
    have hmul : Λ⁻¹ * ‖∑ k ∈ range N, lam k • v k‖ * Λ = ‖∑ k ∈ range N, lam k • v k‖ := by
      field_simp [hΛ_pos.ne']
    linarith
  · have hstep_eps (k : ℕ) :
        2 * lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ) ≤ ‖x k - yBar‖ ^ 2 - ‖x (k + 1) - yBar‖ ^ 2 := by
      have hrel := hh.2.2.2.1 k
      have hupd : x k - x (k + 1) = lam k • v k := by rw [hh.2.2.2.2 k]; abel
      have hexp1 : ‖lam k • v k + y k - x k‖ ^ 2 =
          ‖lam k • v k‖ ^ 2 + 2 * lam k * ⟪v k, y k - x k⟫_ℝ + ‖y k - x k‖ ^ 2 := by
        rw [show lam k • v k + y k - x k = lam k • v k + (y k - x k) by abel,
          norm_add_sq_real, real_inner_smul_left]
        ring
      have hexp2 : ‖x (k + 1) - yBar‖ ^ 2 =
          ‖x k - yBar‖ ^ 2 - 2 * lam k * ⟪v k, x k - yBar⟫_ℝ + ‖lam k • v k‖ ^ 2 := by
        rw [show x (k + 1) - yBar = (x k - yBar) - lam k • v k by rw [hh.2.2.2.2 k]; abel,
          norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x k - yBar) (v k)]
        ring
      have hsplit : ⟪v k, y k - yBar⟫_ℝ = ⟪v k, y k - x k⟫_ℝ + ⟪v k, x k - yBar⟫_ℝ := by
        rw [← inner_add_right, show (y k - x k) + (x k - yBar) = y k - yBar by abel]
      have h2 := congrArg (2 * lam k * ·) hsplit
      nlinarith [hrel, hexp1, hexp2, h2, h1σ, sq_nonneg ‖y k - x k‖]
    have htel_eps : 2 * ∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ) ≤
        ‖x 0 - yBar‖ ^ 2 := by
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ range N) ↦ hstep_eps k
      have hmul : ∑ k ∈ range N, 2 * lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ) =
          2 * ∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have htele : ∀ M : ℕ, ∑ k ∈ range M, (‖x k - yBar‖ ^ 2 - ‖x (k + 1) - yBar‖ ^ 2) =
          ‖x 0 - yBar‖ ^ 2 - ‖x M - yBar‖ ^ 2 := by
        intro M
        induction M with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hmul, htele N] at hsum
      linarith [sq_nonneg ‖x N - yBar‖]
    have hdisp_bd (k : ℕ) (hk : k ∈ range N) :
        ‖y k - x k‖ ≤ (Real.sqrt (1 - σ ^ 2))⁻¹ * ‖x 0 - z‖ := by
      have hsingle : ‖y k - x k‖ ^ 2 ≤ ∑ j ∈ range N, ‖y j - x j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖y j - x j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk
      have hsq : ‖y k - x k‖ ^ 2 ≤ ((Real.sqrt (1 - σ ^ 2))⁻¹ * ‖x 0 - z‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt h1σ.le]
        rw [inv_mul_eq_div, le_div_iff₀ h1σ]
        nlinarith [hsum_disp z hz N, hsingle]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hyBar_bd : ‖yBar - z‖ ≤ (1 + (Real.sqrt (1 - σ ^ 2))⁻¹) * ‖x 0 - z‖ := by
      have hy_sub : yBar - z = Λ⁻¹ • ∑ k ∈ range N, lam k • (y k - z) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hΛ_pos.ne', one_smul]
      rw [hy_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ_pos.le)]
      have hnorm_sum : ‖∑ k ∈ range N, lam k • (y k - z)‖ ≤
          ∑ k ∈ range N, lam k * ((1 + (Real.sqrt (1 - σ ^ 2))⁻¹) * ‖x 0 - z‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hh.1 k).le]
        refine mul_le_mul_of_nonneg_left ?_ (hh.1 k).le
        have htri : ‖y k - z‖ ≤ ‖y k - x k‖ + ‖x k - z‖ := by
          rw [show y k - z = (y k - x k) + (x k - z) by abel]; exact norm_add_le _ _
        linarith [hdisp_bd k hk, hx_bd k]
      rw [← Finset.sum_mul] at hnorm_sum
      calc Λ⁻¹ * ‖∑ k ∈ range N, lam k • (y k - z)‖
          ≤ Λ⁻¹ * (Λ * ((1 + (Real.sqrt (1 - σ ^ 2))⁻¹) * ‖x 0 - z‖)) :=
            mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hΛ_pos.le)
        _ = (1 + (Real.sqrt (1 - σ ^ 2))⁻¹) * ‖x 0 - z‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ hΛ_pos.ne', one_mul]
    have hx0_yBar : ‖x 0 - yBar‖ ≤ (2 + (Real.sqrt (1 - σ ^ 2))⁻¹) * ‖x 0 - z‖ := by
      have htri : ‖x 0 - yBar‖ ≤ ‖x 0 - z‖ + ‖yBar - z‖ := by
        rw [show x 0 - yBar = (x 0 - z) - (yBar - z) by abel]; exact norm_sub_le _ _
      linarith
    have hx0_sq : ‖x 0 - yBar‖ ^ 2 ≤ (2 + (Real.sqrt (1 - σ ^ 2))⁻¹) ^ 2 * ‖x 0 - z‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hx0_yBar
    dsimp only [εBar]
    rw [le_div_iff₀ (by positivity)]
    have hmul : Λ⁻¹ * (∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ)) * (2 * Λ) =
        2 * ∑ k ∈ range N, lam k * (ε k + ⟪v k, y k - yBar⟫_ℝ) := by
      field_simp [hΛ_pos.ne']
    linarith

end HPE

end OptimizationDynamics
