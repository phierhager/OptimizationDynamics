/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import OptimizationDynamics.Operator.SmoothGradient

/-! # Finite-Sum Variance Reduction Foundations (`8.17`–`8.20`)

Shared Hilbert-space infrastructure for finite-sum stochastic variance-reduced gradient methods
(`SVRG`, `SAGA`, `SARAH`, `SPIDER`) on an arbitrary complete real Hilbert space `E` with finite
component index `Fin n` (`[NeZero n]`):

* `FiniteSumProblem n E`: finite-sum objective `avgObj x = (1 / n) * ∑ i, f i x` and gradient
  `avgGrad x = (1 / n) • ∑ i, F i x`, with componentwise Fréchet gradients and `L`-smoothness.
* `HasUniformCondSample`: conditional uniform sampling `μ[1_{I = i} | m] =ᵐ 1 / n` on an
  arbitrary probability space `(Ω, mΩ, μ)` (no `Fintype Ω` restriction).
* Exact conditional-expectation identities (`condExp_sample_eq_avg`, `condExp_sample_sq_eq_avg`)
  and variance bounds (`avg_sq_norm_sub_mean_le`, `avg_sq_norm_grad_sub_le_bregman`,
  `avg_sq_norm_grad_sub_le_sq`, `variance_sub_mean_eq`, `avg_grad_sq_min_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite-sum optimization problem `f(x) = (1 / n) * ∑ i : Fin n, f_i(x)` on a real Hilbert
space `E` with `L`-Lipschitz component gradients `F_i = ∇f_i`. -/
structure FiniteSumProblem (n : ℕ) [NeZero n] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Component objective functions `f_i : E → ℝ`. -/
  f : Fin n → E → ℝ
  /-- Component gradient maps `F_i : E → E`. -/
  F : Fin n → E → E
  /-- Common componentwise gradient Lipschitz constant `L`. -/
  L : NNReal
  /-- Positivity of `L`. -/
  hL_pos : 0 < (L : ℝ)
  /-- Each `F_i` is the Fréchet gradient of `f_i` everywhere on `E`. -/
  hasFDeriv : ∀ (i : Fin n) (x : E), HasFDerivAt (f i) (innerSL ℝ (F i x)) x
  /-- Each `F_i` is globally `L`-Lipschitz. -/
  lip : ∀ i : Fin n, LipschitzWith L (F i)

attribute [nolint provenance taxonomy]
  FiniteSumProblem.mk.injEq
  FiniteSumProblem.mk.sizeOf_spec
  FiniteSumProblem.mk.inj
  FiniteSumProblem.hL_pos
  FiniteSumProblem.hasFDeriv
  FiniteSumProblem.lip

namespace FiniteSumProblem

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- Finite-sum average objective `f(x) = (1 / n) * ∑ i, f_i(x)`. -/
noncomputable def avgObj (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, P.f i x

/-- Finite-sum average gradient `F(x) = (1 / n) • ∑ i, F_i(x)`. -/
noncomputable def avgGrad (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, P.F i x

/-- Component Bregman divergence `D_{f_i}(x, y) = f_i(x) - f_i(y) - ⟪F_i(y), x - y⟫`. -/
noncomputable def compBregman (i : Fin n) (x y : E) : ℝ :=
  P.f i x - P.f i y - ⟪P.F i y, x - y⟫_ℝ

/-- Average Bregman divergence `D_f(x, y) = (1 / n) * ∑ i, D_{f_i}(x, y)`. -/
noncomputable def avgBregman (x y : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, P.compBregman i x y

include P in
@[original, nolint taxonomy]
lemma card_pos : (0 : ℝ) < (n : ℝ) := by
  cases P; exact Nat.cast_pos.mpr (NeZero.pos n)

include P in
@[original, nolint taxonomy]
lemma inv_card_pos : (0 : ℝ) < (n : ℝ)⁻¹ :=
  inv_pos.mpr P.card_pos

@[original, nolint taxonomy]
lemma hasFDeriv_avgObj (x : E) :
    HasFDerivAt P.avgObj (innerSL ℝ (P.avgGrad x)) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, P.f i z)
      (∑ i : Fin n, innerSL ℝ (P.F i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ P.hasFDeriv i x
  refine (hsum.const_mul (n : ℝ)⁻¹).congr_fderiv ?_
  ext h
  simp [avgGrad, innerSL_apply_apply]

@[original, nolint taxonomy]
lemma lip_avgGrad : LipschitzWith P.L P.avgGrad := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : P.avgGrad x - P.avgGrad y = (n : ℝ)⁻¹ • ∑ i : Fin n, (P.F i x - P.F i y) := by
    simp [avgGrad, ← smul_sub, Finset.sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_of_nonneg P.inv_card_pos.le]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (P.F i x - P.F i y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) P.inv_card_pos.le
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (P.L : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ (P.lip i).norm_sub_le x y) P.inv_card_pos.le
    _ = (P.L : ℝ) * ‖x - y‖ := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, P.card_pos.ne']

@[folklore, nolint taxonomy]
lemma descent_avgObj (x y : E) :
    P.avgObj y ≤ P.avgObj x + ⟪P.avgGrad x, y - x⟫_ℝ + (P.L : ℝ) * ‖y - x‖ ^ 2 / 2 :=
  descentLemma convex_univ (mem_univ x) (mem_univ y) (fun z _ ↦ P.hasFDeriv_avgObj z)
    P.lip_avgGrad.lipschitzOnWith

@[original, nolint taxonomy]
lemma avgBregman_eq_sub_of_grad_eq_zero {xStar : E} (hopt : P.avgGrad xStar = 0) (x : E) :
    P.avgBregman x xStar = P.avgObj x - P.avgObj xStar := by
  unfold avgBregman compBregman avgObj
  simp only [Finset.sum_sub_distrib, ← sum_inner]
  have hinner : ∑ i : Fin n, ⟪P.F i xStar, x - xStar⟫_ℝ = 0 := by
    have : ⟪P.avgGrad xStar, x - xStar⟫_ℝ = 0 := by rw [hopt, inner_zero_left]
    rw [avgGrad, inner_smul_left, RCLike.conj_to_real, sum_inner] at this
    exact (mul_eq_zero.mp this).resolve_left P.inv_card_pos.ne'
  rw [sum_inner, hinner, sub_zero, mul_sub]

@[original, nolint taxonomy]
lemma compBregman_nonneg (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    (i : Fin n) (x y : E) : 0 ≤ P.compBregman i x y := by
  have h := smoothConvex_interpolationInequality (hconv i) (P.hasFDeriv i) (P.lip i) P.hL_pos y x
  have hnn : 0 ≤ (P.L : ℝ)⁻¹ * ‖P.F i x - P.F i y‖ ^ 2 / 2 := by positivity
  exact hnn.trans h

@[folklore, nolint taxonomy]
lemma avg_sq_norm_grad_sub_le_bregman (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    (x y : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i y‖ ^ 2 ≤ 2 * (P.L : ℝ) * P.avgBregman x y := by
  have hterm (i : Fin n) : ‖P.F i x - P.F i y‖ ^ 2 ≤ 2 * (P.L : ℝ) * P.compBregman i x y := by
    have h := smoothConvex_interpolationInequality (hconv i) (P.hasFDeriv i) (P.lip i) P.hL_pos y x
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (P.L : ℝ))
    have hLne : (P.L : ℝ) ≠ 0 := P.hL_pos.ne'
    calc ‖P.F i x - P.F i y‖ ^ 2
        = 2 * (P.L : ℝ) * ((P.L : ℝ)⁻¹ * ‖P.F i x - P.F i y‖ ^ 2 / 2) := by field_simp [hLne]
      _ ≤ 2 * (P.L : ℝ) * P.compBregman i x y := hmul
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i y‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (P.L : ℝ) * P.compBregman i x y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) P.inv_card_pos.le
    _ = 2 * (P.L : ℝ) * P.avgBregman x y := by
        rw [← Finset.mul_sum]; unfold avgBregman; ring

@[folklore, nolint taxonomy]
lemma avg_sq_norm_grad_sub_le_opt (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    {xStar : E} (hopt : P.avgGrad xStar = 0) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i xStar‖ ^ 2 ≤
      2 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar) := by
  rw [← P.avgBregman_eq_sub_of_grad_eq_zero hopt x]
  exact P.avg_sq_norm_grad_sub_le_bregman hconv x xStar

@[folklore, nolint taxonomy]
lemma avg_sq_norm_grad_sub_le_sq (x y : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i y‖ ^ 2 ≤ (P.L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i y‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ((P.L : ℝ) * ‖x - y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((P.lip i).norm_sub_le x y) 2) P.inv_card_pos.le
    _ = (P.L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, P.card_pos.ne',
          mul_pow]

@[folklore, nolint taxonomy]
lemma avg_sq_norm_sub_mean_eq (u : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - (n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖u i‖ ^ 2) - ‖(n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 := by
  set ū : E := (n : ℝ)⁻¹ • ∑ j : Fin n, u j
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_u : ∑ i : Fin n, u i = (n : ℝ) • ū := by
    simp [ū, smul_smul, hnpos.ne']
  have hexp (i : Fin n) : ‖u i - ū‖ ^ 2 = ‖u i‖ ^ 2 - 2 * ⟪u i, ū⟫_ℝ + ‖ū‖ ^ 2 :=
    norm_sub_sq_real (u i) ū
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, hsum_u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  field_simp [hne]
  ring

@[folklore, nolint taxonomy]
lemma avg_sq_norm_sub_mean_le (u : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - (n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
  rw [avg_sq_norm_sub_mean_eq u]
  linarith [sq_nonneg ‖(n : ℝ)⁻¹ • ∑ j : Fin n, u j‖]

end FiniteSumProblem

/-- Conditional uniform sampling predicate: given a sub-σ-algebra `m ≤ mΩ`, the index random
variable `I : Ω → Fin n` satisfies `μ[1_{I = i} | m] =ᵐ[μ] 1 / n` for every `i : Fin n`. -/
def HasUniformCondSample {mΩ : MeasurableSpace Ω} {n : ℕ} (m : MeasurableSpace Ω)
    (μ : Measure[mΩ] Ω) (I : Ω → Fin n) : Prop :=
  (∀ i : Fin n, MeasurableSet[mΩ] {ω | I ω = i}) ∧
  ∀ i : Fin n, μ[Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
    fun _ ↦ (n : ℝ)⁻¹

section UniformSampling

variable {n : ℕ} [NeZero n] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [NeZero n] in
@[original, nolint taxonomy]
lemma condExp_sample_vec_eq_avg [CompleteSpace E] (hm : m ≤ mΩ) {I : Ω → Fin n}
    (hI : HasUniformCondSample m μ I) (u : Fin n → Ω → E)
    (hu_m : ∀ i, StronglyMeasurable[m] (u i)) (hu_int : ∀ i, Integrable (u i) μ) :
    μ[fun ω ↦ u (I ω) ω | m] =ᵐ[μ] fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, u i ω := by
  have hdecomp : (fun ω ↦ u (I ω) ω) =
      fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ)) ω • u i ω := by
    ext ω
    rw [Finset.sum_eq_single (I ω)]
    · simp
    · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm_int (i : Fin n) :
      Integrable (fun ω ↦ Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ)) ω • u i ω) μ := by
    refine (hu_int i).mono
      (((stronglyMeasurable_const.indicator (hI.1 i)).smul
        ((hu_m i).mono (m := mΩ) (m' := m) hm)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : I ω = i <;> simp [hω]
  have hind_int (i : Fin n) :
      Integrable (Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hI.1 i)
  have hpull (i : Fin n) :
      μ[fun ω ↦ Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ)) ω • u i ω | m] =ᵐ[μ]
        fun ω ↦ (n : ℝ)⁻¹ • u i ω := by
    have h1 := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hu_m i) (hterm_int i) (hind_int i)
    filter_upwards [h1, hI.2 i] with ω hω1 hω2
    simpa [hω2] using hω1
  rw [hdecomp]
  have hsum := condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hterm_int i) m
  have hfn : (fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ)) ω • u i ω) =
      ∑ i : Fin n, fun ω ↦ Set.indicator {ω | I ω = i} (fun _ ↦ (1 : ℝ)) ω • u i ω := by
    ext ω; simp
  rw [hfn]
  filter_upwards [hsum, ae_all_iff.mpr hpull] with ω hs hp
  rw [hs, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hp i

omit [NeZero n] in
@[original, nolint taxonomy]
lemma condExp_sample_real_eq_avg (hm : m ≤ mΩ) {I : Ω → Fin n}
    (hI : HasUniformCondSample m μ I) (u : Fin n → Ω → ℝ)
    (hu_m : ∀ i, StronglyMeasurable[m] (u i)) (hu_int : ∀ i, Integrable (u i) μ) :
    μ[fun ω ↦ u (I ω) ω | m] =ᵐ[μ] fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u i ω := by
  simpa [smul_eq_mul] using condExp_sample_vec_eq_avg hm hI u hu_m hu_int

omit [NeZero n] in
@[original, nolint taxonomy]
lemma integral_sample_real_eq_avg (hm : m ≤ mΩ) {I : Ω → Fin n}
    (hI : HasUniformCondSample m μ I) (u : Fin n → Ω → ℝ)
    (hu_m : ∀ i, StronglyMeasurable[m] (u i)) (hu_int : ∀ i, Integrable (u i) μ) :
    ∫ ω, u (I ω) ω ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, u i ω ∂μ := by
  have h1 := integral_condExp (μ := μ) (f := fun ω ↦ u (I ω) ω) hm
  rw [← h1, integral_congr_ae (condExp_sample_real_eq_avg hm hI u hu_m hu_int),
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hu_int i]

omit [NeZero n] in
@[original, nolint taxonomy]
lemma integral_sample_vec_eq_avg [CompleteSpace E] (hm : m ≤ mΩ) {I : Ω → Fin n}
    (hI : HasUniformCondSample m μ I) (u : Fin n → Ω → E)
    (hu_m : ∀ i, StronglyMeasurable[m] (u i)) (hu_int : ∀ i, Integrable (u i) μ) :
    ∫ ω, u (I ω) ω ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, u i ω ∂μ := by
  have h1 := integral_condExp (μ := μ) (f := fun ω ↦ u (I ω) ω) hm
  rw [← h1, integral_congr_ae (condExp_sample_vec_eq_avg hm hI u hu_m hu_int),
    integral_smul, integral_finsetSum _ fun i _ ↦ hu_int i]

omit [IsProbabilityMeasure μ] in
/-- Expectation identity for a finite-batch average of conditionally uniform independent samples:
for any `S : ℕ` (`0 < S`) conditionally uniform indices `I : Fin S → Ω → Fin n` whose errors
`u (I k ω) ω - ū ω` are pairwise orthogonal in expectation,
`𝔼[‖(1/S) ∑_k u(I_k) - ū‖²] = (1 / S²) * ∑_k 𝔼[‖e_k‖²]`. -/
@[folklore, nolint taxonomy]
lemma minibatch_variance_le {S : ℕ} (hS : 0 < S) {e : Fin S → Ω → E}
    (hcross : ∀ k l : Fin S, k ≠ l → ∫ ω, ⟪e k ω, e l ω⟫_ℝ ∂μ = 0)
    (hpair_int : ∀ k l : Fin S, Integrable (fun ω ↦ ⟪e k ω, e l ω⟫_ℝ) μ) :
    ∫ ω, ‖(S : ℝ)⁻¹ • ∑ k : Fin S, e k ω‖ ^ 2 ∂μ =
      (S : ℝ)⁻¹ ^ 2 * ∑ k : Fin S, ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hexp (ω : Ω) : ‖(S : ℝ)⁻¹ • ∑ k : Fin S, e k ω‖ ^ 2 =
      (S : ℝ)⁻¹ ^ 2 * ∑ k : Fin S, ∑ l : Fin S, ⟪e k ω, e l ω⟫_ℝ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSpos.le), mul_pow]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ inner_sum _ _ _
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hpair_int k l]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hpair_int k l, Finset.sum_eq_single k]
  · simp_rw [real_inner_self_eq_norm_sq]
  · intro l _ hl; exact hcross k l hl.symm
  · intro h; exact absurd (Finset.mem_univ _) h

omit [IsProbabilityMeasure μ] in
@[original, nolint taxonomy]
lemma condExp_inner_of_stronglyMeasurable_left [CompleteSpace E]
    {u : Ω → E} (hu_m : StronglyMeasurable[m] u) {v : Ω → E}
    (huv_int : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ) (hv_int : Integrable v μ) :
    μ[fun ω ↦ ⟪u ω, v ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪u ω, μ[v | m] ω⟫_ℝ :=
  condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_m huv_int hv_int

/-- Finite-sum minimum iterate bound: the best expected value over `range T` is at most the
average. -/
@[folklore, nolint taxonomy]
lemma exists_min_le_avg_finset {T : ℕ} (hT : 0 < T) (a : ℕ → ℝ) :
    ∃ t ∈ range T, a t ≤ (T : ℝ)⁻¹ * ∑ k ∈ range T, a k := by
  have hne : (range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (range T) a hne
  refine ⟨t, ht, ?_⟩
  have hsum : (T : ℝ) * a t ≤ ∑ k ∈ range T, a k := by
    calc (T : ℝ) * a t = ∑ _k ∈ range T, a t := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range T, a k := Finset.sum_le_sum fun k hk ↦ hmin k hk
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rwa [le_inv_mul_iff₀ hTpos]

end UniformSampling

end OptimizationDynamics.StochasticOptimization
