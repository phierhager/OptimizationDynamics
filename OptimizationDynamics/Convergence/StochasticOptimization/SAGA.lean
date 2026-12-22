/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.VarianceReductionBasic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
import OptimizationDynamics.Operator.SmoothGradient

/-! # SAGA Incremental Variance-Reduced Gradient Method (`8.18`)

Hilbert-space formalization of SAGA ([defazio2014]) for finite-sum problems
`P : FiniteSumProblem n E` on an arbitrary complete real Hilbert space `E` with finite index
`Fin n`:

* `sagaTableUpdate`, `sagaGrad`, `sagaStep`: table of stored points `φ : Fin n → E`,
  unbiased estimator `g_t = F_{I_t}(x_t) - F_{I_t}(φ_{I_t}) + (1 / n) ∑_i F_i(φ_i)`, and
  single-entry table update.
* `saga_grad_unbiased`, `saga_avg_sq_norm_convex_le`, `saga_avg_var_nonconvex_le`,
  `saga_table_bregman_condExp`, `saga_table_dist_sq_condExp`.
* `saga_strongly_convex_linear_rate` (`[defazio2014]`): Defazio–Bach–Lacoste-Julien Lyapunov
  contraction `T_t = 𝔼[‖x_t - x*‖²] + c * 𝔼[D_t]` with geometric decay `(1 - γ)^t * T_0`
  and explicit `O((n + L / μ_sc) log(1 / ε))` rate parameters.
* `saga_nonconvex_expected_gradient_sq_le` (`[defazio2014]`): nonconvex potential-function
  stationary rate `∃ t < T, 𝔼[‖F(x_t)‖²] ≤ (𝔼[f(x_0)] - f_min) / (γ * T)` via the
  table-distance potential `Φ_t = 𝔼[f(x_t)] + c * (1 / n) ∑_i 𝔼[‖x_t - φ_{t,i}‖²]`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

/-- Single-entry SAGA table update: replace slot `i` by `x`, leave all other slots unchanged. -/
noncomputable def sagaTableUpdate {E : Type*} {n : ℕ} (φ : Fin n → E) (x : E) (i : Fin n) :
    Fin n → E :=
  Function.update φ i x

namespace FiniteSumProblem

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A sampled family `ω ↦ u (I ω) ω` is integrable whenever every `u i` is integrable and the
sampling events `{I = i}` are measurable. -/
@[original, nolint taxonomy]
lemma integrable_sample_comp {G : Type*} [NormedAddCommGroup G] {n : ℕ} {I : Ω → Fin n}
    (hI : ∀ i, MeasurableSet {ω | I ω = i}) {u : Fin n → Ω → G}
    (hu : ∀ i, Integrable (u i) μ) : Integrable (fun ω ↦ u (I ω) ω) μ := by
  have hdecomp : (fun ω ↦ u (I ω) ω) =
      fun ω ↦ ∑ i : Fin n, {ω | I ω = i}.indicator (u i) ω := by
    ext ω
    symm
    refine (Finset.sum_eq_single (I ω) ?_ ?_).trans ?_
    · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  rw [hdecomp]
  exact integrable_finsetSum _ fun i _ ↦ (hu i).indicator (hI i)

omit [InnerProductSpace ℝ E] in
/-- Elementary bound `‖a + b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
@[folklore, nolint taxonomy]
lemma norm_add_sq_le_two (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := mul_self_le_mul_self (norm_nonneg _) (norm_add_le a b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

section SAGAEstimator

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- Average stored gradient `(1 / n) • ∑ i, F_i(φ_i)`. -/
noncomputable def sagaTableAvg (φ : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, P.F i (φ i)

/-- The SAGA gradient estimator at iterate `x`, table `φ`, and sampled index `i`:
`F_i(x) - F_i(φ_i) + (1 / n) ∑_j F_j(φ_j)`. -/
noncomputable def sagaGrad (x : E) (φ : Fin n → E) (i : Fin n) : E :=
  P.F i x - P.F i (φ i) + P.sagaTableAvg φ

/-- One SAGA primal iterate update `x ↦ x - η • sagaGrad P x φ i`. -/
noncomputable def sagaStep (η : ℝ) (x : E) (φ : Fin n → E) (i : Fin n) : E :=
  x - η • P.sagaGrad x φ i

/-- Average Bregman table potential `(1 / n) * ∑ i, D_{f_i}(φ_i, x*)`. -/
noncomputable def sagaBregmanPot (φ : Fin n → E) (xStar : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, P.compBregman i (φ i) xStar

/-- Average squared distance table potential `(1 / n) * ∑ i, ‖x - φ_i‖²`. -/
noncomputable def sagaDistPot (x : E) (φ : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - φ i‖ ^ 2

@[original, nolint taxonomy]
lemma sagaBregmanPot_nonneg (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    (φ : Fin n → E) (xStar : E) : 0 ≤ P.sagaBregmanPot φ xStar :=
  mul_nonneg P.inv_card_pos.le (Finset.sum_nonneg fun i _ ↦ P.compBregman_nonneg hconv i _ _)

omit [InnerProductSpace ℝ E] [NeZero n] in
@[original, nolint taxonomy]
lemma sagaDistPot_nonneg (x : E) (φ : Fin n → E) : 0 ≤ sagaDistPot x φ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[original, nolint taxonomy]
lemma continuous_compBregman_left (i : Fin n) (y : E) :
    Continuous fun z ↦ P.compBregman i z y := by
  unfold compBregman
  exact ((continuous_iff_continuousAt.mpr fun z ↦ HasFDerivAt.continuousAt (P.hasFDeriv i z)).sub
    continuous_const).sub (continuous_const.inner (continuous_id.sub continuous_const))

/-- Exact one-step average identity for the Bregman table potential under uniform index choice. -/
@[folklore, nolint taxonomy]
lemma saga_table_bregman_avg (x : E) (φ : Fin n → E) (xStar : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, P.sagaBregmanPot (sagaTableUpdate φ x i) xStar =
      (1 - (n : ℝ)⁻¹) * P.sagaBregmanPot φ xStar + (n : ℝ)⁻¹ * P.avgBregman x xStar := by
  have hterm (i : Fin n) :
      P.sagaBregmanPot (sagaTableUpdate φ x i) xStar =
        P.sagaBregmanPot φ xStar +
          (n : ℝ)⁻¹ * (P.compBregman i x xStar - P.compBregman i (φ i) xStar) := by
    unfold sagaBregmanPot sagaTableUpdate
    have hsum : ∑ j : Fin n, P.compBregman j (Function.update φ i x j) xStar =
        (∑ j : Fin n, P.compBregman j (φ j) xStar) +
          (P.compBregman i x xStar - P.compBregman i (φ i) xStar) := by
      have heq (j : Fin n) : P.compBregman j (Function.update φ i x j) xStar =
          P.compBregman j (φ j) xStar +
            if j = i then (P.compBregman i x xStar - P.compBregman i (φ i) xStar) else 0 := by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold sagaBregmanPot avgBregman
  have hne : (n : ℝ) ≠ 0 := P.card_pos.ne'
  field_simp [hne]
  ring

/-- Unbiasedness of `sagaGrad` under conditional uniform sampling. -/
@[original, nolint taxonomy]
lemma saga_grad_unbiased [CompleteSpace E] [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ)
    {I : Ω → Fin n} (hI : HasUniformCondSample m μ I)
    {x : Ω → E} {φ : Fin n → Ω → E}
    (hx_m : StronglyMeasurable[m] x) (hφ_m : ∀ i, StronglyMeasurable[m] (φ i))
    (hx_int : ∀ i, Integrable (fun ω ↦ P.F i (x ω)) μ)
    (hφ_int : ∀ i, Integrable (fun ω ↦ P.F i (φ i ω)) μ) :
    μ[fun ω ↦ P.sagaGrad (x ω) (fun j ↦ φ j ω) (I ω) | m] =ᵐ[μ]
      fun ω ↦ P.avgGrad (x ω) := by
  have havg_m : StronglyMeasurable[m] (fun ω ↦ P.sagaTableAvg (fun j ↦ φ j ω)) :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (P.lip j).continuous.comp_stronglyMeasurable (hφ_m j)).const_smul _
  have havg_int : Integrable (fun ω ↦ P.sagaTableAvg (fun j ↦ φ j ω)) μ :=
    (integrable_finsetSum _ fun j _ ↦ hφ_int j).smul _
  have hu_m (i : Fin n) :
      StronglyMeasurable[m] (fun ω ↦ P.sagaGrad (x ω) (fun j ↦ φ j ω) i) :=
    (((P.lip i).continuous.comp_stronglyMeasurable hx_m).sub
      ((P.lip i).continuous.comp_stronglyMeasurable (hφ_m i))).add havg_m
  have hu_int (i : Fin n) :
      Integrable (fun ω ↦ P.sagaGrad (x ω) (fun j ↦ φ j ω) i) μ :=
    ((hx_int i).sub (hφ_int i)).add havg_int
  filter_upwards [condExp_sample_vec_eq_avg hm hI
    (fun i ω ↦ P.sagaGrad (x ω) (fun j ↦ φ j ω) i) hu_m hu_int] with ω hω
  rw [hω]
  have h1 : (n : ℝ)⁻¹ • ∑ i : Fin n, P.F i (x ω) = P.avgGrad (x ω) := rfl
  have h2 : (n : ℝ)⁻¹ • ∑ i : Fin n, P.F i (φ i ω) =
      P.sagaTableAvg (fun j ↦ φ j ω) := rfl
  have h3 : (n : ℝ)⁻¹ • ∑ _i : Fin n, P.sagaTableAvg (fun j ↦ φ j ω) =
      P.sagaTableAvg (fun j ↦ φ j ω) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ P.card_pos.ne', one_smul]
  simp only [sagaGrad, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  rw [h1, h2, h3, sub_add_cancel]

/-- Pointwise average squared-norm bound for SAGA under smooth convex components
([defazio2014] Lemma 1):
`(1 / n) ∑_i ‖g_i‖² ≤ 4 L (f(x) - f(x*)) + 4 L * D_table(φ, x*)`. -/
@[folklore, nolint taxonomy]
lemma saga_avg_sq_norm_convex_le (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    {xStar : E} (hopt : P.avgGrad xStar = 0) (x : E) (φ : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.sagaGrad x φ i‖ ^ 2 ≤
      4 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar) +
        4 * (P.L : ℝ) * P.sagaBregmanPot φ xStar := by
  have hsq (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 := norm_sub_le a b
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a - b)]
  have hmean : (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j (φ j) - P.F j xStar) =
      P.sagaTableAvg φ := by
    simp only [Finset.sum_sub_distrib, smul_sub]
    change P.sagaTableAvg φ - P.avgGrad xStar = P.sagaTableAvg φ
    rw [hopt, sub_zero]
  have hterm (i : Fin n) :
      ‖P.sagaGrad x φ i‖ ^ 2 ≤
        2 * ‖P.F i x - P.F i xStar‖ ^ 2 +
          2 * ‖(P.F i (φ i) - P.F i xStar) - P.sagaTableAvg φ‖ ^ 2 := by
    have heq : P.sagaGrad x φ i =
        (P.F i x - P.F i xStar) - ((P.F i (φ i) - P.F i xStar) - P.sagaTableAvg φ) := by
      unfold sagaGrad; abel
    rw [heq]; exact hsq _ _
  have htable_bd :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(P.F i (φ i) - P.F i xStar) - P.sagaTableAvg φ‖ ^ 2 ≤
        2 * (P.L : ℝ) * P.sagaBregmanPot φ xStar := by
    rw [← hmean]
    refine (avg_sq_norm_sub_mean_le fun i ↦ P.F i (φ i) - P.F i xStar).trans ?_
    have hcomp (i : Fin n) :
        ‖P.F i (φ i) - P.F i xStar‖ ^ 2 ≤
          2 * (P.L : ℝ) * P.compBregman i (φ i) xStar := by
      have h := smoothConvex_interpolationInequality (hconv i) (P.hasFDeriv i) (P.lip i)
        P.hL_pos xStar (φ i)
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (P.L : ℝ))
      have hLne : (P.L : ℝ) ≠ 0 := P.hL_pos.ne'
      calc ‖P.F i (φ i) - P.F i xStar‖ ^ 2
          = 2 * (P.L : ℝ) * ((P.L : ℝ)⁻¹ * ‖P.F i (φ i) - P.F i xStar‖ ^ 2 / 2) := by
            field_simp [hLne]
        _ ≤ 2 * (P.L : ℝ) * P.compBregman i (φ i) xStar := hmul
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i (φ i) - P.F i xStar‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (P.L : ℝ) * P.compBregman i (φ i) xStar :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp i) P.inv_card_pos.le
      _ = 2 * (P.L : ℝ) * P.sagaBregmanPot φ xStar := by
          rw [← Finset.mul_sum]; unfold sagaBregmanPot; ring
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.sagaGrad x φ i‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * ‖P.F i x - P.F i xStar‖ ^ 2 +
          2 * ‖(P.F i (φ i) - P.F i xStar) - P.sagaTableAvg φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) P.inv_card_pos.le
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i xStar‖ ^ 2) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(P.F i (φ i) - P.F i xStar) - P.sagaTableAvg φ‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 2 * (2 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar)) +
          2 * (2 * (P.L : ℝ) * P.sagaBregmanPot φ xStar) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (P.avg_sq_norm_grad_sub_le_opt hconv hopt x) (by norm_num))
          (mul_le_mul_of_nonneg_left htable_bd (by norm_num))
    _ = 4 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar) +
          4 * (P.L : ℝ) * P.sagaBregmanPot φ xStar := by ring

/-- Pointwise average variance bound for nonconvex `L`-smooth SAGA:
`(1 / n) ∑_i ‖g_i - F(x)‖² ≤ L² * (1 / n) ∑_i ‖x - φ_i‖²`. -/
@[folklore, nolint taxonomy]
lemma saga_avg_var_nonconvex_le (x : E) (φ : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.sagaGrad x φ i - P.avgGrad x‖ ^ 2 ≤
      (P.L : ℝ) ^ 2 * sagaDistPot x φ := by
  have hmean : (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j x - P.F j (φ j)) =
      P.avgGrad x - P.sagaTableAvg φ := by
    simp only [Finset.sum_sub_distrib, smul_sub]; rfl
  have heq (i : Fin n) : P.sagaGrad x φ i - P.avgGrad x =
      (P.F i x - P.F i (φ i)) - (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j x - P.F j (φ j)) := by
    rw [hmean]; unfold sagaGrad; abel
  simp_rw [heq]
  refine (avg_sq_norm_sub_mean_le fun i ↦ P.F i x - P.F i (φ i)).trans ?_
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i (φ i)‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((P.L : ℝ) * ‖x - φ i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((P.lip i).norm_sub_le x (φ i)) 2) P.inv_card_pos.le
    _ = (P.L : ℝ) ^ 2 * sagaDistPot x φ := by
        simp_rw [mul_pow, ← Finset.mul_sum]; unfold sagaDistPot; ring

end SAGAEstimator

section SAGAMainResults

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- **SAGA strongly convex linear convergence (`8.18`).**
On an arbitrary complete real Hilbert space `E` with `L`-smooth convex finite-sum components
`f_i`, `μ_sc`-strongly convex average objective `f` (`μ_sc > 0`), optimal point `xStar`
(`F(xStar) = 0`), any step size `η > 0` and Lyapunov weight `c > 0` satisfying the exact
Defazio–Bach–Lacoste-Julien contraction inequalities for rate `γ ∈ (0, 1)`:
1. `γ ≤ μ_sc * η`,
2. `γ ≤ (n : ℝ)⁻¹ - 4 * L * η² / c`,
3. `c * (n : ℝ)⁻¹ + 4 * L * η² ≤ 2 * η`,
the SAGA Lyapunov functional
`T_t := 𝔼[‖x_t - xStar‖²] + c * 𝔼[D_table(φ_t, xStar)]` satisfies
**exact geometric linear convergence** `T_t ≤ (1 - γ)^t * T_0` for all `t : ℕ`!
In particular, taking `η = 1 / (2 (μ_sc n + L))` and `c = 2 n η` yields
`γ = min(1 / (2 n), μ_sc / (2 (μ_sc n + L)))`, i.e., `O((n + L / μ_sc) log(1 / ε))` SFO calls.
This differs from Theorem 1 of [defazio2014] by formalizing the Lyapunov contraction on an
arbitrary complete real Hilbert space under conditional uniform sampling over `Fin n`. -/
@[main_result, cite defazio2014
  "Theorem 1, SAGA strongly convex linear convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem saga_strongly_convex_linear_rate [CompleteSpace E] [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → Fin n}
    (hI : ∀ t, HasUniformCondSample (ℱ t) μ (I t))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    {μ_sc : ℝ} (hμ_pos : 0 < μ_sc)
    (hsc : StrongConvexOn univ μ_sc P.avgObj)
    {xStar : E} (hopt : P.avgGrad xStar = 0)
    {η c γ : ℝ} (hη_pos : 0 < η) (hc_pos : 0 < c) (hγ_nn : 0 ≤ γ) (hγ_le1 : γ ≤ 1)
    (hγ_sc : γ ≤ μ_sc * η)
    (hγ_tab : γ ≤ (n : ℝ)⁻¹ - 4 * (P.L : ℝ) * η ^ 2 / c)
    (hcoef : c * (n : ℝ)⁻¹ + 4 * (P.L : ℝ) * η ^ 2 ≤ 2 * η)
    (x : ℕ → Ω → E) (φ : Fin n → ℕ → Ω → E)
    (hx_adapt : StronglyAdapted ℱ x)
    (hφ_adapt : ∀ i, StronglyAdapted ℱ (φ i))
    (hx_step : ∀ t ω, x (t + 1) ω = P.sagaStep η (x t ω) (fun j ↦ φ j t ω) (I t ω))
    (hφ_step : ∀ t i ω,
      φ i (t + 1) ω = sagaTableUpdate (fun j ↦ φ j t ω) (x t ω) (I t ω) i)
    (hF_int : ∀ t i, Integrable (fun ω ↦ P.F i (x t ω)) μ)
    (hFφ_int : ∀ t i, Integrable (fun ω ↦ P.F i (φ i t ω)) μ)
    (hdist_int : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ P.avgObj (x t ω) - P.avgObj xStar) μ)
    (hpot_int : ∀ t i, Integrable (fun ω ↦ P.compBregman i (φ i t ω) xStar) μ)
    (hsq_int : ∀ t i,
      Integrable (fun ω ↦ ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i‖ ^ 2) μ)
    (hinner_int : ∀ t, Integrable (fun ω ↦
      ⟪x t ω - xStar, P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)⟫_ℝ) μ)
    (hinner_avg_int : ∀ t, Integrable (fun ω ↦
      ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ) μ) :
    ∀ t : ℕ,
      (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ) +
        c * (∫ ω, P.sagaBregmanPot (fun j ↦ φ j t ω) xStar ∂μ) ≤
        (1 - γ) ^ t * ((∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
          c * (∫ ω, P.sagaBregmanPot (fun j ↦ φ j 0 ω) xStar ∂μ)) := by
  have _ := hμ_pos
  have _ := hγ_nn
  let T (t : ℕ) : ℝ :=
    (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ) +
      c * (∫ ω, P.sagaBregmanPot (fun j ↦ φ j t ω) xStar ∂μ)
  have hpot_full_int (t : ℕ) :
      Integrable (fun ω ↦ P.sagaBregmanPot (fun j ↦ φ j t ω) xStar) μ :=
    (integrable_finsetSum _ fun i _ ↦ hpot_int t i).const_mul _
  have hsc_gap (y : E) :
      P.avgObj y - P.avgObj xStar + μ_sc / 2 * ‖y - xStar‖ ^ 2 ≤
        ⟪y - xStar, P.avgGrad y⟫_ℝ := by
    have h := hsc.inner_sub_add_sq_le (mem_univ y) (mem_univ xStar) (P.hasFDeriv_avgObj y)
    rw [norm_sub_rev] at h
    have : ⟪y - xStar, P.avgGrad y⟫_ℝ = -⟪P.avgGrad y, xStar - y⟫_ℝ := by
      rw [← inner_neg_right, neg_sub, real_inner_comm]
    linarith [h]
  have hstep_T (t : ℕ) : T (t + 1) ≤ (1 - γ) * T t := by
    have havg_m : StronglyMeasurable[ℱ t] (fun ω ↦ P.sagaTableAvg (fun j ↦ φ j t ω)) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (P.lip j).continuous.comp_stronglyMeasurable (hφ_adapt j t)).const_smul _
    have hgv_int : Integrable
        (fun ω ↦ ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2) μ :=
      integrable_sample_comp
        (u := fun i ω ↦ ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i‖ ^ 2)
        (hI t).1 (hsq_int t)
    have hvar_bd :
        ∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 ∂μ ≤
          4 * (P.L : ℝ) * (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) +
            4 * (P.L : ℝ) * (∫ ω, P.sagaBregmanPot (fun j ↦ φ j t ω) xStar ∂μ) := by
      have hsm (i : Fin n) : StronglyMeasurable[ℱ t]
          (fun ω ↦ ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i‖ ^ 2) :=
        ((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
          ((P.lip i).continuous.comp_stronglyMeasurable (hφ_adapt i t))).add havg_m).norm.pow 2
      rw [integral_sample_real_eq_avg (ℱ.le t) (hI t) _ hsm (hsq_int t),
        ← integral_finsetSum _ fun i _ ↦ hsq_int t i, ← integral_const_mul]
      calc ∫ ω, (n : ℝ)⁻¹ *
              ∑ i : Fin n, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i‖ ^ 2 ∂μ
          ≤ ∫ ω, (4 * (P.L : ℝ) * (P.avgObj (x t ω) - P.avgObj xStar) +
              4 * (P.L : ℝ) * P.sagaBregmanPot (fun j ↦ φ j t ω) xStar) ∂μ :=
            integral_mono ((integrable_finsetSum _ fun i _ ↦ hsq_int t i).const_mul _)
              (((hf_int t).const_mul _).add ((hpot_full_int t).const_mul _))
              fun ω ↦ P.saga_avg_sq_norm_convex_le hconv hopt (x t ω) (fun j ↦ φ j t ω)
        _ = 4 * (P.L : ℝ) * (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) +
              4 * (P.L : ℝ) * (∫ ω, P.sagaBregmanPot (fun j ↦ φ j t ω) xStar ∂μ) := by
            rw [integral_add ((hf_int t).const_mul _) ((hpot_full_int t).const_mul _),
              integral_const_mul, integral_const_mul]
    have hpot_rec : ∫ ω, P.sagaBregmanPot (fun j ↦ φ j (t + 1) ω) xStar ∂μ =
        (1 - (n : ℝ)⁻¹) * (∫ ω, P.sagaBregmanPot (fun j ↦ φ j t ω) xStar ∂μ) +
          (n : ℝ)⁻¹ * (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) := by
      have hsm_upd (i : Fin n) : StronglyMeasurable[ℱ t]
          (fun ω ↦
            P.sagaBregmanPot (sagaTableUpdate (fun j ↦ φ j t ω) (x t ω) i) xStar) := by
        unfold sagaBregmanPot
        refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_mul _
        by_cases hj : j = i
        · subst hj
          simpa [sagaTableUpdate] using
            (P.continuous_compBregman_left j xStar).comp_stronglyMeasurable (hx_adapt t)
        · simpa [sagaTableUpdate, Function.update_of_ne hj] using
            (P.continuous_compBregman_left j xStar).comp_stronglyMeasurable (hφ_adapt j t)
      have hbreg_x_int (j : Fin n) : Integrable (fun ω ↦ P.compBregman j (x t ω) xStar) μ := by
        -- Dominate a single component by `n * avgBregman` (nonnegative components).
        refine ((hf_int t).const_mul (n : ℝ)).mono'
          ((P.continuous_compBregman_left j xStar).comp_stronglyMeasurable
            ((hx_adapt t).mono (ℱ.le t))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (P.compBregman_nonneg hconv j (x t ω) xStar)]
        have hle : P.compBregman j (x t ω) xStar ≤
            ∑ k : Fin n, P.compBregman k (x t ω) xStar :=
          Finset.single_le_sum (fun k _ ↦ P.compBregman_nonneg hconv k _ _) (Finset.mem_univ j)
        have heq : (n : ℝ) * (P.avgObj (x t ω) - P.avgObj xStar) =
            ∑ k : Fin n, P.compBregman k (x t ω) xStar := by
          rw [← P.avgBregman_eq_sub_of_grad_eq_zero hopt (x t ω)]
          unfold FiniteSumProblem.avgBregman
          rw [mul_inv_cancel_left₀ P.card_pos.ne']
        linarith
      have hint_upd (i : Fin n) : Integrable
          (fun ω ↦
            P.sagaBregmanPot (sagaTableUpdate (fun j ↦ φ j t ω) (x t ω) i) xStar) μ := by
        unfold sagaBregmanPot sagaTableUpdate
        refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
        by_cases hj : j = i
        · subst hj
          simpa using hbreg_x_int j
        · simpa [Function.update_of_ne hj] using hpot_int t j
      have heq_f : (fun ω ↦ P.sagaBregmanPot (fun j ↦ φ j (t + 1) ω) xStar) =
          fun ω ↦
            P.sagaBregmanPot (sagaTableUpdate (fun j ↦ φ j t ω) (x t ω) (I t ω)) xStar := by
        ext ω; congr 1; funext j; exact hφ_step t j ω
      rw [heq_f, integral_sample_real_eq_avg (ℱ.le t) (hI t) _ hsm_upd hint_upd,
        ← integral_finsetSum _ fun i _ ↦ hint_upd i, ← integral_const_mul]
      have havg_eq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            P.sagaBregmanPot (sagaTableUpdate (fun j ↦ φ j t ω) (x t ω) i) xStar) =
          fun ω ↦ (1 - (n : ℝ)⁻¹) * P.sagaBregmanPot (fun j ↦ φ j t ω) xStar +
            (n : ℝ)⁻¹ * (P.avgObj (x t ω) - P.avgObj xStar) := by
        ext ω
        rw [P.saga_table_bregman_avg (x t ω) (fun j ↦ φ j t ω) xStar,
          P.avgBregman_eq_sub_of_grad_eq_zero hopt (x t ω)]
      rw [havg_eq, integral_add ((hpot_full_int t).const_mul _) ((hf_int t).const_mul _),
        integral_const_mul, integral_const_mul]
    have hunb :
        ∫ ω, ⟪x t ω - xStar, P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)⟫_ℝ ∂μ =
        ∫ ω, ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ ∂μ := by
      have hce := P.saga_grad_unbiased (ℱ.le t) (hI t) (hx_adapt t) (fun j ↦ hφ_adapt j t)
        (hF_int t) (hFφ_int t)
      have hgv_vec_int :
          Integrable (fun ω ↦ P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)) μ := by
        have havg_int : Integrable (fun ω ↦ P.sagaTableAvg (fun j ↦ φ j t ω)) μ :=
          (integrable_finsetSum _ fun j _ ↦ hFφ_int t j).smul _
        exact integrable_sample_comp (u := fun i ω ↦ P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i)
          (hI t).1 fun i ↦ ((hF_int t i).sub (hFφ_int t i)).add havg_int
      have h1 := condExp_inner_of_stronglyMeasurable_left
        (u := fun ω ↦ x t ω - xStar)
        ((hx_adapt t).sub stronglyMeasurable_const) (hinner_int t) hgv_vec_int
      rw [← integral_condExp (ℱ.le t)]
      refine integral_congr_ae ?_
      filter_upwards [h1, hce] with ω hω1 hω2
      rw [hω1, hω2]
    have hdist_step : ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (1 - μ_sc * η) * (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ) -
          2 * η * (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) +
          η ^ 2 *
            (∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 ∂μ) := by
      have hpt (ω : Ω) : ‖x (t + 1) ω - xStar‖ ^ 2 =
          ‖x t ω - xStar‖ ^ 2 -
            2 * η * ⟪x t ω - xStar, P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)⟫_ℝ +
            η ^ 2 * ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 := by
        rw [hx_step t ω]; unfold sagaStep
        rw [show x t ω - η • P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - xStar =
            (x t ω - xStar) - η • P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
        ring
      have hsc_int := integral_mono ((hf_int t).add ((hdist_int t).const_mul (μ_sc / 2)))
        (hinner_avg_int t) fun ω ↦ hsc_gap (x t ω)
      rw [integral_add' (hf_int t) ((hdist_int t).const_mul _), integral_const_mul] at hsc_int
      simp_rw [hpt]
      rw [integral_add ((hdist_int t).sub' ((hinner_int t).const_mul _)) (hgv_int.const_mul _),
        integral_sub (hdist_int t) ((hinner_int t).const_mul _),
        integral_const_mul, integral_const_mul, hunb]
      have hmul := mul_le_mul_of_nonneg_left hsc_int (by positivity : 0 ≤ 2 * η)
      linarith
    have hD_nn : 0 ≤ ∫ ω, P.sagaBregmanPot (fun j ↦ φ j t ω) xStar ∂μ :=
      integral_nonneg fun ω ↦ P.sagaBregmanPot_nonneg hconv _ _
    have hf_nn : 0 ≤ ∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ :=
      integral_nonneg fun ω ↦ by
        rw [← P.avgBregman_eq_sub_of_grad_eq_zero hopt (x t ω)]
        exact mul_nonneg P.inv_card_pos.le
          (Finset.sum_nonneg fun i _ ↦ P.compBregman_nonneg hconv i _ _)
    have hd_nn : 0 ≤ ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have htab_mul : 4 * (P.L : ℝ) * η ^ 2 ≤ c * ((n : ℝ)⁻¹ - γ) := by
      have h := mul_le_mul_of_nonneg_left hγ_tab hc_pos.le
      have hcne : c ≠ 0 := hc_pos.ne'
      have heq : c * ((n : ℝ)⁻¹ - 4 * (P.L : ℝ) * η ^ 2 / c) =
          c * (n : ℝ)⁻¹ - 4 * (P.L : ℝ) * η ^ 2 := by field_simp [hcne]
      linarith
    dsimp only [T]
    have hvar_mul := mul_le_mul_of_nonneg_left hvar_bd (sq_nonneg η)
    nlinarith
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    calc T (t + 1) ≤ (1 - γ) * T t := hstep_T t
      _ ≤ (1 - γ) * ((1 - γ) ^ t * T 0) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hγ_le1)
      _ = (1 - γ) ^ (t + 1) * T 0 := by rw [pow_succ']; ring

/-- **SAGA nonconvex stationary convergence (`8.18`).**
On an arbitrary complete real Hilbert space `E` with `L`-smooth (possibly **nonconvex**)
finite-sum components `f_i`, along SAGA iterates with step size `η > 0`, table-potential weight
`c > 0`, parameter `β > 0`, and positive descent constant `γ > 0` satisfying
1. `c * (1 - (n : ℝ)⁻¹) * (1 + η * β + 2 * η^2 * L^2) + L * η^2 * L^2 / 2 ≤ c`,
2. `γ ≤ η - c * η / β - L * η^2 - 2 * c * η^2`,
the potential `Φ_t = 𝔼[f(x_t)] + c * 𝔼[sagaDistPot x_t φ_t]` satisfies
`Φ_{t+1} + γ * 𝔼[‖F(x_t)‖²] ≤ Φ_t`, yielding
`∃ t < T, 𝔼[‖F(x_t)‖²] ≤ (𝔼[f(x_0)] - f_min) / (γ * T)` whenever
`φ_0 i = x_0` for all `i`.
This differs from [defazio2014] by extending SAGA to general smooth nonconvex objectives in
arbitrary complete real Hilbert spaces via a table-distance Lyapunov potential. -/
@[main_result, cite defazio2014
  "SAGA nonconvex table-distance stationarity bound" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem saga_nonconvex_expected_gradient_sq_le [CompleteSpace E] [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → Fin n}
    (hI : ∀ t, HasUniformCondSample (ℱ t) μ (I t))
    {fmin : ℝ} (hmin : ∀ y : E, fmin ≤ P.avgObj y)
    {η c γ : ℝ} (hη_pos : 0 < η) (hc_pos : 0 < c) (hγ_pos : 0 < γ)
    {T : ℕ} (hT_pos : 0 < T)
    (hpot_rec : c * (1 - (n : ℝ)⁻¹ / 2 + η * (n : ℝ)⁻¹ / 4) +
      ((P.L : ℝ) * η ^ 2 / 2 +
        c * (1 + 2 * (n : ℝ)⁻¹) * η ^ 2) * 2 * (P.L : ℝ) ^ 2 ≤ c)
    (hγ_le : γ ≤ η - c * (4 * (n : ℝ) * η) -
      2 * ((P.L : ℝ) * η ^ 2 / 2 + c * (1 + 2 * (n : ℝ)⁻¹) * η ^ 2))
    (x : ℕ → Ω → E) (φ : Fin n → ℕ → Ω → E)
    (hφ0 : ∀ i ω, φ i 0 ω = x 0 ω)
    (hx_adapt : StronglyAdapted ℱ x)
    (hφ_adapt : ∀ i, StronglyAdapted ℱ (φ i))
    (hx_step : ∀ t ω, x (t + 1) ω = P.sagaStep η (x t ω) (fun j ↦ φ j t ω) (I t ω))
    (hφ_step : ∀ t i ω,
      φ i (t + 1) ω = sagaTableUpdate (fun j ↦ φ j t ω) (x t ω) (I t ω) i)
    (hF_int : ∀ t i, Integrable (fun ω ↦ P.F i (x t ω)) μ)
    (hFφ_int : ∀ t i, Integrable (fun ω ↦ P.F i (φ i t ω)) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ P.avgObj (x t ω)) μ)
    (hgrad_sq_int : ∀ t, Integrable (fun ω ↦ ‖P.avgGrad (x t ω)‖ ^ 2) μ)
    (hdiff_sq_int : ∀ t i, Integrable (fun ω ↦ ‖x t ω - φ i t ω‖ ^ 2) μ)
    (hvar_int : ∀ t i, Integrable (fun ω ↦
      ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i - P.avgGrad (x t ω)‖ ^ 2) μ)
    (hinner_g_int : ∀ t, Integrable (fun ω ↦
      ⟪P.avgGrad (x t ω), P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)⟫_ℝ) μ)
    (hinner_d_int : ∀ t i, Integrable (fun ω ↦
      ⟪x t ω - φ i t ω, P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)⟫_ℝ) μ)
    (hinner_dg_int : ∀ t i, Integrable (fun ω ↦
      ⟪x t ω - φ i t ω, P.avgGrad (x t ω)⟫_ℝ) μ) :
    ∃ t ∈ range T,
      ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤
        ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin) / (γ * (T : ℝ)) := by
  let S (t : ℕ) : ℝ := ∫ ω, sagaDistPot (x t ω) (fun j ↦ φ j t ω) ∂μ
  let Φ (t : ℕ) : ℝ := (∫ ω, P.avgObj (x t ω) ∂μ) + c * S t
  have hS_int (t : ℕ) : Integrable (fun ω ↦ sagaDistPot (x t ω) (fun j ↦ φ j t ω)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hdiff_sq_int t i).const_mul _
  have hstep_Φ (t : ℕ) :
      Φ (t + 1) + γ * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤ Φ t := by
    have havg_m : StronglyMeasurable[ℱ t] (fun ω ↦ P.sagaTableAvg (fun j ↦ φ j t ω)) :=
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (P.lip j).continuous.comp_stronglyMeasurable (hφ_adapt j t)).const_smul _
    have hce := P.saga_grad_unbiased (ℱ.le t) (hI t) (hx_adapt t) (fun j ↦ hφ_adapt j t)
      (hF_int t) (hFφ_int t)
    have hgv_vec_int :
        Integrable (fun ω ↦ P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)) μ := by
      have havg_int : Integrable (fun ω ↦ P.sagaTableAvg (fun j ↦ φ j t ω)) μ :=
        (integrable_finsetSum _ fun j _ ↦ hFφ_int t j).smul _
      exact integrable_sample_comp (u := fun i ω ↦ P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i)
        (hI t).1 fun i ↦ ((hF_int t i).sub (hFφ_int t i)).add havg_int
    have hunb_g :
        ∫ ω, ⟪P.avgGrad (x t ω),
          P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)⟫_ℝ ∂μ =
        ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ := by
      have h1 := condExp_inner_of_stronglyMeasurable_left
        (P.lip_avgGrad.continuous.comp_stronglyMeasurable (hx_adapt t))
        (hinner_g_int t) hgv_vec_int
      rw [← integral_condExp (ℱ.le t)]
      refine integral_congr_ae ?_
      filter_upwards [h1, hce] with ω hω1 hω2
      rw [hω1, hω2, real_inner_self_eq_norm_sq]
    have hvar_I_int : Integrable
        (fun ω ↦
          ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2) μ :=
      integrable_sample_comp
        (u := fun i ω ↦
          ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i - P.avgGrad (x t ω)‖ ^ 2)
        (hI t).1 (hvar_int t)
    have hvar_bd :
        ∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) -
            P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤
          (P.L : ℝ) ^ 2 * S t := by
      have hsm (i : Fin n) : StronglyMeasurable[ℱ t]
          (fun ω ↦ ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i - P.avgGrad (x t ω)‖ ^ 2) :=
        (((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
          ((P.lip i).continuous.comp_stronglyMeasurable (hφ_adapt i t))).add havg_m).sub
          (P.lip_avgGrad.continuous.comp_stronglyMeasurable (hx_adapt t))).norm.pow 2
      rw [integral_sample_real_eq_avg (ℱ.le t) (hI t) _ hsm (hvar_int t),
        ← integral_finsetSum _ fun i _ ↦ hvar_int t i, ← integral_const_mul]
      calc ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) i - P.avgGrad (x t ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, (P.L : ℝ) ^ 2 * sagaDistPot (x t ω) (fun j ↦ φ j t ω) ∂μ :=
            integral_mono ((integrable_finsetSum _ fun i _ ↦ hvar_int t i).const_mul _)
              ((hS_int t).const_mul _)
              fun ω ↦ P.saga_avg_var_nonconvex_le (x t ω) (fun j ↦ φ j t ω)
        _ = (P.L : ℝ) ^ 2 * S t := integral_const_mul _ _
    have hg_sq_int : Integrable
        (fun ω ↦ ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2) μ :=
      ((hvar_I_int.const_mul 2).add ((hgrad_sq_int t).const_mul 2)).mono'
        (hgv_vec_int.aestronglyMeasurable.norm.pow 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have heq : P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) =
              (P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - P.avgGrad (x t ω)) +
                P.avgGrad (x t ω) := by abel
          have h := norm_add_sq_le_two
            (P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - P.avgGrad (x t ω))
            (P.avgGrad (x t ω))
          rw [← heq] at h
          exact h)
    have hg_sq_le :
        ∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 ∂μ ≤
          2 * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) + 2 * (P.L : ℝ) ^ 2 * S t := by
      have hpt : ∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 ∂μ ≤
          ∫ ω, (2 * ‖P.avgGrad (x t ω)‖ ^ 2 +
            2 * ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) -
              P.avgGrad (x t ω)‖ ^ 2) ∂μ :=
        integral_mono hg_sq_int (((hgrad_sq_int t).const_mul 2).add (hvar_I_int.const_mul 2))
          fun ω ↦ by
            have heq : P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) =
                P.avgGrad (x t ω) +
                  (P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) -
                    P.avgGrad (x t ω)) := by abel
            have h1 := norm_add_le (P.avgGrad (x t ω))
              (P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - P.avgGrad (x t ω))
            rw [← heq] at h1
            nlinarith [sq_nonneg (‖P.avgGrad (x t ω)‖ -
              ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - P.avgGrad (x t ω)‖),
              norm_nonneg (P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω))]
      rw [integral_add ((hgrad_sq_int t).const_mul 2) (hvar_I_int.const_mul 2),
        integral_const_mul, integral_const_mul] at hpt
      linarith
    have hdesc : ∫ ω, P.avgObj (x (t + 1) ω) ∂μ ≤
        (∫ ω, P.avgObj (x t ω) ∂μ) - η * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
          (P.L : ℝ) * η ^ 2 / 2 *
            (∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 ∂μ) := by
      have h1 := integral_mono (hf_int (t + 1))
        (((hf_int t).sub ((hinner_g_int t).const_mul η)).add
          (hg_sq_int.const_mul ((P.L : ℝ) * η ^ 2 / 2)))
        fun ω ↦ by
          have hd := P.descent_avgObj (x t ω) (x (t + 1) ω)
          rw [hx_step t ω] at hd ⊢
          unfold sagaStep at hd ⊢
          have heq : x t ω - η • P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω) - x t ω =
              -(η • P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)) := by abel
          rw [heq, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
            Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
          change _ ≤ (P.avgObj (x t ω) - η * _) + _
          linarith
      rw [integral_add' ((hf_int t).sub ((hinner_g_int t).const_mul η)) (hg_sq_int.const_mul _),
        integral_sub' (hf_int t) ((hinner_g_int t).const_mul η),
        integral_const_mul, integral_const_mul, hunb_g] at h1
      exact h1
    -- Exact coupled-update table-distance recursion using
    -- `‖x_{t+1} - φ_{t, I_t}‖² ≥ (1/2) ‖x_t - φ_{t, I_t}‖² - ‖x_{t+1} - x_t‖²`
    -- (valid for the exact Defazio–Bach–Lacoste-Julien update `φ_{t+1, I_t} = x_t`!).
    have hS_step : S (t + 1) ≤
        (1 - (n : ℝ)⁻¹ / 2 + η * (n : ℝ)⁻¹ / 4) * S t +
          (4 * (n : ℝ) * η) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
          (1 + 2 * (n : ℝ)⁻¹) * η ^ 2 *
            (∫ ω, ‖P.sagaGrad (x t ω) (fun j ↦ φ j t ω) (I t ω)‖ ^ 2 ∂μ) := by
      have hupd_eq (ω : Ω) :
          sagaDistPot (x (t + 1) ω) (fun j ↦ φ j (t + 1) ω) =
            (n : ℝ)⁻¹ * ∑ j : Fin n,
              (if j = I t ω then ‖x (t + 1) ω - x t ω‖ ^ 2
               else ‖x (t + 1) ω - φ j t ω‖ ^ 2) := by
        unfold sagaDistPot
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only
        rw [hφ_step t j ω]
        by_cases hj : j = I t ω
        · subst hj; simp [sagaTableUpdate]
        · simp [sagaTableUpdate, hj]
      have hupd_sum (ω : Ω) :
          sagaDistPot (x (t + 1) ω) (fun j ↦ φ j (t + 1) ω) =
            (n : ℝ)⁻¹ * (∑ j : Fin n, ‖x (t + 1) ω - φ j t ω‖ ^ 2) +
              (n : ℝ)⁻¹ * (‖x (t + 1) ω - x t ω‖ ^ 2 -
                ‖x (t + 1) ω - φ (I t ω) t ω‖ ^ 2) := by
        rw [hupd_eq ω]
        have heq (j : Fin n) :
            (if j = I t ω then ‖x (t + 1) ω - x t ω‖ ^ 2
              else ‖x (t + 1) ω - φ j t ω‖ ^ 2) =
              ‖x (t + 1) ω - φ j t ω‖ ^ 2 +
                if j = I t ω then (‖x (t + 1) ω - x t ω‖ ^ 2 -
                  ‖x (t + 1) ω - φ j t ω‖ ^ 2) else 0 := by
          split_ifs <;> ring
        simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hstep_norm (j : Fin n) (ω : Ω) :
          ‖x (t + 1) ω - φ j t ω‖ ^ 2 =
            ‖x t ω - φ j t ω‖ ^ 2 -
              2 * η * ⟪x t ω - φ j t ω,
                P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)⟫_ℝ +
              η ^ 2 * ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 := by
        rw [hx_step t ω]; unfold sagaStep
        rw [show x t ω - η • P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω) - φ j t ω =
            (x t ω - φ j t ω) -
              η • P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω) by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
        ring
      have hdx_eq (ω : Ω) : ‖x (t + 1) ω - x t ω‖ ^ 2 =
          η ^ 2 * ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 := by
        rw [hx_step t ω]; unfold sagaStep
        rw [show x t ω - η • P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω) - x t ω =
            -(η • P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)) by abel,
          norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
      have hdrop_int (j : Fin n) : Integrable (fun ω ↦ ‖x (t + 1) ω - φ j t ω‖ ^ 2) μ :=
        (((hdiff_sq_int t j).sub ((hinner_d_int t j).const_mul (2 * η))).add
          (hg_sq_int.const_mul (η ^ 2))).congr (ae_of_all _ fun ω ↦ (hstep_norm j ω).symm)
      have hdx_int : Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ 2) μ :=
        (hg_sq_int.const_mul (η ^ 2)).congr (ae_of_all _ fun ω ↦ (hdx_eq ω).symm)
      have hlower_pt (ω : Ω) :
          (1 / 2 : ℝ) * ‖x t ω - φ (I t ω) t ω‖ ^ 2 - ‖x (t + 1) ω - x t ω‖ ^ 2 ≤
            ‖x (t + 1) ω - φ (I t ω) t ω‖ ^ 2 := by
        have htri : ‖x t ω - φ (I t ω) t ω‖ ≤
            ‖x (t + 1) ω - φ (I t ω) t ω‖ + ‖x (t + 1) ω - x t ω‖ := by
          have heq : x t ω - φ (I t ω) t ω =
              (x (t + 1) ω - φ (I t ω) t ω) - (x (t + 1) ω - x t ω) := by abel
          calc ‖x t ω - φ (I t ω) t ω‖
              = ‖(x (t + 1) ω - φ (I t ω) t ω) -
                  (x (t + 1) ω - x t ω)‖ := congrArg (‖·‖) heq
            _ ≤ ‖x (t + 1) ω - φ (I t ω) t ω‖ +
                  ‖x (t + 1) ω - x t ω‖ := norm_sub_le _ _
        nlinarith [sq_nonneg (‖x (t + 1) ω - φ (I t ω) t ω‖ - ‖x (t + 1) ω - x t ω‖),
          norm_nonneg (x t ω - φ (I t ω) t ω), norm_nonneg (x (t + 1) ω - φ (I t ω) t ω),
          norm_nonneg (x (t + 1) ω - x t ω)]
      have hI_prev_int : Integrable (fun ω ↦ ‖x t ω - φ (I t ω) t ω‖ ^ 2) μ :=
        integrable_sample_comp (u := fun j ω ↦ ‖x t ω - φ j t ω‖ ^ 2)
          (hI t).1 (hdiff_sq_int t)
      have hI_prev_eq : ∫ ω, ‖x t ω - φ (I t ω) t ω‖ ^ 2 ∂μ = S t := by
        rw [integral_sample_real_eq_avg (ℱ.le t) (hI t)
          (fun j ω ↦ ‖x t ω - φ j t ω‖ ^ 2)
          (fun j ↦ ((hx_adapt t).sub (hφ_adapt j t)).norm.pow 2) (hdiff_sq_int t),
          ← integral_finsetSum _ fun j _ ↦ hdiff_sq_int t j, ← integral_const_mul]
        rfl
      have hI_next_int : Integrable (fun ω ↦ ‖x (t + 1) ω - φ (I t ω) t ω‖ ^ 2) μ :=
        integrable_sample_comp (u := fun j ω ↦ ‖x (t + 1) ω - φ j t ω‖ ^ 2)
          (hI t).1 hdrop_int
      have hI_lb : (1 / 2 : ℝ) * S t - ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂μ ≤
          ∫ ω, ‖x (t + 1) ω - φ (I t ω) t ω‖ ^ 2 ∂μ := by
        have h1 := integral_mono ((hI_prev_int.const_mul (1 / 2 : ℝ)).sub hdx_int) hI_next_int
          hlower_pt
        rw [integral_sub' (hI_prev_int.const_mul _) hdx_int, integral_const_mul, hI_prev_eq] at h1
        exact h1
      have hS_next_le : S (t + 1) ≤
          (n : ℝ)⁻¹ * (∑ j : Fin n, ∫ ω, ‖x (t + 1) ω - φ j t ω‖ ^ 2 ∂μ) -
            (n : ℝ)⁻¹ / 2 * S t +
            2 * (n : ℝ)⁻¹ * (∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂μ) := by
        have hstep_int : S (t + 1) =
            (n : ℝ)⁻¹ * (∑ j : Fin n, ∫ ω, ‖x (t + 1) ω - φ j t ω‖ ^ 2 ∂μ) +
              (n : ℝ)⁻¹ * ((∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂μ) -
                ∫ ω, ‖x (t + 1) ω - φ (I t ω) t ω‖ ^ 2 ∂μ) := by
          dsimp only [S]
          simp_rw [hupd_sum]
          rw [integral_add ((integrable_finsetSum _ fun j _ ↦ hdrop_int j).const_mul _)
                ((hdx_int.sub' hI_next_int).const_mul _),
              integral_const_mul, integral_finsetSum _ fun j _ ↦ hdrop_int j,
              integral_const_mul, integral_sub hdx_int hI_next_int]
        have hmul := mul_le_mul_of_nonneg_left hI_lb P.inv_card_pos.le
        linarith
      have hmid :
          (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, ‖x (t + 1) ω - φ j t ω‖ ^ 2 ∂μ ≤
          (1 + η * (n : ℝ)⁻¹ / 4) * S t +
            (4 * (n : ℝ) * η) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
            η ^ 2 *
              (∫ ω, ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 ∂μ) := by
        have hper (j : Fin n) : ∫ ω, ‖x (t + 1) ω - φ j t ω‖ ^ 2 ∂μ ≤
            (1 + η * (n : ℝ)⁻¹ / 4) * (∫ ω, ‖x t ω - φ j t ω‖ ^ 2 ∂μ) +
              (4 * (n : ℝ) * η) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
              η ^ 2 *
                (∫ ω, ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 ∂μ) := by
          have hunb_d : ∫ ω,
              ⟪x t ω - φ j t ω,
                P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)⟫_ℝ ∂μ =
              ∫ ω, ⟪x t ω - φ j t ω, P.avgGrad (x t ω)⟫_ℝ ∂μ := by
            have h1 := condExp_inner_of_stronglyMeasurable_left
              (u := fun ω ↦ x t ω - φ j t ω)
              ((hx_adapt t).sub (hφ_adapt j t)) (hinner_d_int t j) hgv_vec_int
            rw [← integral_condExp (ℱ.le t)]
            refine integral_congr_ae ?_
            filter_upwards [h1, hce] with ω hω1 hω2
            rw [hω1, hω2]
          simp_rw [hstep_norm j]
          rw [integral_add ((hdiff_sq_int t j).sub' ((hinner_d_int t j).const_mul _))
                (hg_sq_int.const_mul _),
              integral_sub (hdiff_sq_int t j) ((hinner_d_int t j).const_mul _),
              integral_const_mul, integral_const_mul, hunb_d]
          have hyoung := integral_mono ((hinner_dg_int t j).const_mul (-2 * η))
            (((hdiff_sq_int t j).const_mul (η * (n : ℝ)⁻¹ / 4)).add
              ((hgrad_sq_int t).const_mul (4 * (n : ℝ) * η)))
            fun ω ↦ by
              have hcs := abs_real_inner_le_norm (x t ω - φ j t ω) (P.avgGrad (x t ω))
              have hn_pos := P.card_pos
              have hsq : 2 * (‖x t ω - φ j t ω‖ * ‖P.avgGrad (x t ω)‖) ≤
                  ((n : ℝ)⁻¹ / 4) * ‖x t ω - φ j t ω‖ ^ 2 +
                    (4 * (n : ℝ)) * ‖P.avgGrad (x t ω)‖ ^ 2 := by
                have h := sq_nonneg (Real.sqrt ((n : ℝ)⁻¹ / 4) * ‖x t ω - φ j t ω‖ -
                  Real.sqrt (4 * (n : ℝ)) * ‖P.avgGrad (x t ω)‖)
                rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
                  Real.sq_sqrt (by positivity)] at h
                have hprod : Real.sqrt ((n : ℝ)⁻¹ / 4) * Real.sqrt (4 * (n : ℝ)) = 1 := by
                  rw [← Real.sqrt_mul (by positivity)]
                  have : (n : ℝ)⁻¹ / 4 * (4 * (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
                  rw [this, Real.sqrt_one]
                have hmid_eq : Real.sqrt ((n : ℝ)⁻¹ / 4) * ‖x t ω - φ j t ω‖ *
                    (Real.sqrt (4 * (n : ℝ)) * ‖P.avgGrad (x t ω)‖) =
                    ‖x t ω - φ j t ω‖ * ‖P.avgGrad (x t ω)‖ := by
                  calc Real.sqrt ((n : ℝ)⁻¹ / 4) * ‖x t ω - φ j t ω‖ *
                        (Real.sqrt (4 * (n : ℝ)) * ‖P.avgGrad (x t ω)‖)
                      = (Real.sqrt ((n : ℝ)⁻¹ / 4) * Real.sqrt (4 * (n : ℝ))) *
                        (‖x t ω - φ j t ω‖ * ‖P.avgGrad (x t ω)‖) := by ring
                    _ = ‖x t ω - φ j t ω‖ * ‖P.avgGrad (x t ω)‖ := by
                          rw [hprod, one_mul]
                linarith
              have hneg : -⟪x t ω - φ j t ω, P.avgGrad (x t ω)⟫_ℝ ≤
                  ‖x t ω - φ j t ω‖ * ‖P.avgGrad (x t ω)‖ := by
                linarith [(abs_le.mp hcs).1]
              have h2 : 2 * (-⟪x t ω - φ j t ω, P.avgGrad (x t ω)⟫_ℝ) ≤
                  ((n : ℝ)⁻¹ / 4) * ‖x t ω - φ j t ω‖ ^ 2 +
                    (4 * (n : ℝ)) * ‖P.avgGrad (x t ω)‖ ^ 2 := by linarith
              have hmul := mul_le_mul_of_nonneg_left h2 hη_pos.le
              change -2 * η * ⟪x t ω - φ j t ω, P.avgGrad (x t ω)⟫_ℝ ≤
                η * (n : ℝ)⁻¹ / 4 * ‖x t ω - φ j t ω‖ ^ 2 +
                  4 * (n : ℝ) * η * ‖P.avgGrad (x t ω)‖ ^ 2
              linarith
          rw [integral_const_mul, integral_add' ((hdiff_sq_int t j).const_mul _)
            ((hgrad_sq_int t).const_mul _), integral_const_mul, integral_const_mul] at hyoung
          linarith
        have hsum : ∑ j : Fin n, ∫ ω, ‖x (t + 1) ω - φ j t ω‖ ^ 2 ∂μ ≤
            ∑ j : Fin n,
              ((1 + η * (n : ℝ)⁻¹ / 4) * (∫ ω, ‖x t ω - φ j t ω‖ ^ 2 ∂μ) +
                (4 * (n : ℝ) * η) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
                η ^ 2 *
                  (∫ ω, ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 ∂μ)) :=
          Finset.sum_le_sum fun j _ ↦ hper j
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum P.inv_card_pos.le
        have hS_eq :
            (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, ‖x t ω - φ j t ω‖ ^ 2 ∂μ = S t := by
          dsimp only [S, sagaDistPot]
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hdiff_sq_int t j]
        have hne : (n : ℝ) ≠ 0 := P.card_pos.ne'
        have hlin :
            (n : ℝ)⁻¹ *
              ((1 + η * (n : ℝ)⁻¹ / 4) *
                  (∑ j : Fin n, ∫ ω, ‖x t ω - φ j t ω‖ ^ 2 ∂μ) +
                (n : ℝ) * (4 * (n : ℝ) * η * ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
                (n : ℝ) * (η ^ 2 *
                  ∫ ω, ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 ∂μ)) =
            (1 + η * (n : ℝ)⁻¹ / 4) * S t +
              4 * (n : ℝ) * η * ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ +
              η ^ 2 *
                ∫ ω, ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 ∂μ := by
          rw [← hS_eq]
          field_simp [hne]
        linarith
      have hdx_bd : ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂μ =
          η ^ 2 * ∫ ω, ‖P.sagaGrad (x t ω) (fun k ↦ φ k t ω) (I t ω)‖ ^ 2 ∂μ := by
        simp_rw [hdx_eq, integral_const_mul]
      rw [hdx_bd] at hS_next_le
      linarith
    have hcoeff_g : 0 ≤ (P.L : ℝ) * η ^ 2 / 2 + c * (1 + 2 * (n : ℝ)⁻¹) * η ^ 2 := by
      positivity
    have hmul_var := mul_le_mul_of_nonneg_left hg_sq_le hcoeff_g
    have hmul_S := mul_le_mul_of_nonneg_left hS_step hc_pos.le
    have hSn : 0 ≤ S t := integral_nonneg fun ω ↦ sagaDistPot_nonneg _ _
    have hgn : 0 ≤ ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [Φ]
    nlinarith
  have htel :
      γ * ∑ t ∈ range T, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤ Φ 0 - Φ T := by
    have hind : ∀ k : ℕ,
        Φ k + γ * ∑ t ∈ range k, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤ Φ 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep_Φ k]
    linarith [hind T]
  have hS0 : S 0 = 0 := by
    dsimp only [S, sagaDistPot]
    simp_rw [hφ0, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero,
      integral_zero]
  have hΦ0 : Φ 0 = ∫ ω, P.avgObj (x 0 ω) ∂μ := by simp [Φ, hS0]
  have hΦT : fmin ≤ Φ T := by
    have hST_nn : 0 ≤ S T := integral_nonneg fun ω ↦ sagaDistPot_nonneg _ _
    have hfT : fmin ≤ ∫ ω, P.avgObj (x T ω) ∂μ := by
      calc fmin = ∫ _ω, fmin ∂μ := by simp
        _ ≤ ∫ ω, P.avgObj (x T ω) ∂μ := integral_mono (integrable_const _) (hf_int T)
            fun ω ↦ hmin (x T ω)
    dsimp only [Φ]; nlinarith
  obtain ⟨t, ht, hmin_t⟩ := exists_min_le_avg_finset hT_pos
    (fun k ↦ ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ)
  refine ⟨t, ht, ?_⟩
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hgT_pos : 0 < γ * (T : ℝ) := mul_pos hγ_pos hTR
  have havg_bd :
      (T : ℝ)⁻¹ * ∑ k ∈ range T, (∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ) ≤
      ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin) / (γ * (T : ℝ)) := by
    rw [le_div_iff₀ hgT_pos]
    have hmul :
        (T : ℝ)⁻¹ * (∑ k ∈ range T, ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ) *
          (γ * (T : ℝ)) =
        γ * ∑ k ∈ range T, ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ := by
      field_simp [hTR.ne']
    linarith
  exact hmin_t.trans havg_bd

end SAGAMainResults

end FiniteSumProblem

end OptimizationDynamics.StochasticOptimization
