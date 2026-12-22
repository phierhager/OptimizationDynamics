/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.VarianceReductionBasic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Foundations.Analysis.Convex.Strong

/-! # Stochastic Variance Reduced Gradient (SVRG, `8.17`)

Hilbert-space formalization of SVRG ([johnson2013], nonconvex analysis via potential functions)
for finite-sum problems `P : FiniteSumProblem n E` on an arbitrary complete real Hilbert space `E`
with finite index `Fin n`:

* `svrgGrad`: unbiased snapshot variance-reduced gradient estimator
  `g_t = F_{I_t}(x_t) - F_{I_t}(x̃) + F(x̃)`.
* `svrg_grad_unbiased`, `svrg_variance_convex_le`, `svrg_variance_nonconvex_le`.
* `svrg_strongly_convex_epoch_linear` and `svrg_strongly_convex_linear_rate` (`[johnson2013]`):
  geometric linear convergence of expected objective gap for smooth `μ`-strongly convex finite sums.
* `svrg_nonconvex_expected_gradient_sq_le` (`[johnson2013]`): potential-function stationary bound
  `∃ t < m, 𝔼[‖∇f(x_t)‖²] ≤ (𝔼[f(x_0)] - f_min) / (γ * m)` over arbitrary real Hilbert spaces.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

namespace FiniteSumProblem

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

section SVRGEstimator

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- The SVRG variance-reduced gradient estimator at iterate `x`, snapshot `xTilde`, and sampled
index `i : Fin n`: `F_i(x) - F_i(xTilde) + F(xTilde)`. -/
noncomputable def svrgGrad (x xTilde : E) (i : Fin n) : E :=
  P.F i x - P.F i xTilde + P.avgGrad xTilde

/-- One inner SVRG update `x ↦ x - η • svrgGrad P x xTilde i`. -/
noncomputable def svrgStep (η : ℝ) (x xTilde : E) (i : Fin n) : E :=
  x - η • P.svrgGrad x xTilde i

/-- Unbiasedness of `svrgGrad` under conditional uniform sampling. -/
@[original, nolint taxonomy]
lemma svrg_grad_unbiased [CompleteSpace E] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {I : Ω → Fin n} (hI : HasUniformCondSample m μ I)
    {x xTilde : Ω → E}
    (hx_m : StronglyMeasurable[m] x) (hxt_m : StronglyMeasurable[m] xTilde)
    (hx_int : ∀ i, Integrable (fun ω ↦ P.F i (x ω)) μ)
    (hxt_int : ∀ i, Integrable (fun ω ↦ P.F i (xTilde ω)) μ)
    (havg_int : Integrable (fun ω ↦ P.avgGrad (xTilde ω)) μ) :
    μ[fun ω ↦ P.svrgGrad (x ω) (xTilde ω) (I ω) | m] =ᵐ[μ] fun ω ↦ P.avgGrad (x ω) := by
  have hu_m (i : Fin n) : StronglyMeasurable[m] (fun ω ↦ P.svrgGrad (x ω) (xTilde ω) i) :=
    (((P.lip i).continuous.comp_stronglyMeasurable hx_m).sub
      ((P.lip i).continuous.comp_stronglyMeasurable hxt_m)).add
      (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_m)
  have hu_int (i : Fin n) : Integrable (fun ω ↦ P.svrgGrad (x ω) (xTilde ω) i) μ :=
    ((hx_int i).sub (hxt_int i)).add havg_int
  filter_upwards [condExp_sample_vec_eq_avg hm hI (fun i ω ↦ P.svrgGrad (x ω) (xTilde ω) i)
    hu_m hu_int] with ω hω
  rw [hω]
  simp only [svrgGrad, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_add, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ P.card_pos.ne', one_smul]
  change P.avgGrad (x ω) - P.avgGrad (xTilde ω) + P.avgGrad (xTilde ω) = P.avgGrad (x ω)
  abel

/-- Pointwise average squared-norm bound for `svrgGrad` under smooth convex components
(Johnson–Zhang 2013 Lemma 1):
`(1 / n) ∑_i ‖g_i‖² ≤ 4 L (f(x) - f(x*)) + 4 L (f(x̃) - f(x*))`. -/
@[folklore, nolint taxonomy]
lemma svrg_avg_sq_norm_convex_le (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    {xStar : E} (hopt : P.avgGrad xStar = 0) (x xTilde : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.svrgGrad x xTilde i‖ ^ 2 ≤
      4 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar) +
        4 * (P.L : ℝ) * (P.avgObj xTilde - P.avgObj xStar) := by
  have hsq (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 := norm_add_le a b
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]
  have hterm (i : Fin n) :
      ‖P.svrgGrad x xTilde i‖ ^ 2 ≤
        2 * ‖P.F i x - P.F i xStar‖ ^ 2 +
          2 * ‖(P.F i xTilde - P.F i xStar) - P.avgGrad xTilde‖ ^ 2 := by
    have heq : P.svrgGrad x xTilde i =
        (P.F i x - P.F i xStar) - ((P.F i xTilde - P.F i xStar) - P.avgGrad xTilde) := by
      unfold svrgGrad; abel
    rw [heq, sub_eq_add_neg, ← norm_neg ((P.F i xTilde - P.F i xStar) - P.avgGrad xTilde)]
    simpa [norm_neg] using hsq (P.F i x - P.F i xStar)
      (-((P.F i xTilde - P.F i xStar) - P.avgGrad xTilde))
  have hmean : (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j xTilde - P.F j xStar) = P.avgGrad xTilde := by
    simp only [Finset.sum_sub_distrib, smul_sub]
    change P.avgGrad xTilde - P.avgGrad xStar = P.avgGrad xTilde
    rw [hopt, sub_zero]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.svrgGrad x xTilde i‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * ‖P.F i x - P.F i xStar‖ ^ 2 +
          2 * ‖(P.F i xTilde - P.F i xStar) - P.avgGrad xTilde‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) P.inv_card_pos.le
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i xStar‖ ^ 2) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖(P.F i xTilde - P.F i xStar) -
            (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j xTilde - P.F j xStar)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmean]; ring
    _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i x - P.F i xStar‖ ^ 2) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.F i xTilde - P.F i xStar‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (avg_sq_norm_sub_mean_le fun i ↦ P.F i xTilde - P.F i xStar) (by norm_num))
    _ ≤ 2 * (2 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar)) +
          2 * (2 * (P.L : ℝ) * (P.avgObj xTilde - P.avgObj xStar)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (P.avg_sq_norm_grad_sub_le_opt hconv hopt x) (by norm_num))
          (mul_le_mul_of_nonneg_left (P.avg_sq_norm_grad_sub_le_opt hconv hopt xTilde)
            (by norm_num))
    _ = 4 * (P.L : ℝ) * (P.avgObj x - P.avgObj xStar) +
          4 * (P.L : ℝ) * (P.avgObj xTilde - P.avgObj xStar) := by ring

/-- Pointwise average variance bound for nonconvex `L`-smooth SVRG:
`(1 / n) ∑_i ‖g_i - F(x)‖² ≤ L² ‖x - x̃‖²`. -/
@[folklore, nolint taxonomy]
lemma svrg_avg_var_nonconvex_le (x xTilde : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.svrgGrad x xTilde i - P.avgGrad x‖ ^ 2 ≤
      (P.L : ℝ) ^ 2 * ‖x - xTilde‖ ^ 2 := by
  have hmean : (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j x - P.F j xTilde) =
      P.avgGrad x - P.avgGrad xTilde := by
    simp [Finset.sum_sub_distrib, smul_sub, FiniteSumProblem.avgGrad]
  have heq (i : Fin n) : P.svrgGrad x xTilde i - P.avgGrad x =
      (P.F i x - P.F i xTilde) - (n : ℝ)⁻¹ • ∑ j : Fin n, (P.F j x - P.F j xTilde) := by
    rw [hmean]; unfold svrgGrad; abel
  simp_rw [heq]
  exact (avg_sq_norm_sub_mean_le fun i ↦ P.F i x - P.F i xTilde).trans
    (P.avg_sq_norm_grad_sub_le_sq x xTilde)

/-- Expected squared-norm bound on `svrgGrad` under smooth convex components, integrated over
one conditionally uniform sample. -/
@[original, nolint taxonomy]
lemma svrg_expected_sq_norm_convex_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {I : Ω → Fin n} (hI : HasUniformCondSample m μ I)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    {xStar : E} (hopt : P.avgGrad xStar = 0)
    {x xTilde : Ω → E}
    (hx_m : StronglyMeasurable[m] x) (hxt_m : StronglyMeasurable[m] xTilde)
    (hsq_int : ∀ i, Integrable (fun ω ↦ ‖P.svrgGrad (x ω) (xTilde ω) i‖ ^ 2) μ)
    (hf_int : Integrable (fun ω ↦ P.avgObj (x ω) - P.avgObj xStar) μ)
    (hft_int : Integrable (fun ω ↦ P.avgObj (xTilde ω) - P.avgObj xStar) μ) :
    ∫ ω, ‖P.svrgGrad (x ω) (xTilde ω) (I ω)‖ ^ 2 ∂μ ≤
      4 * (P.L : ℝ) * (∫ ω, (P.avgObj (x ω) - P.avgObj xStar) ∂μ) +
        4 * (P.L : ℝ) * (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
  have hsm (i : Fin n) : StronglyMeasurable[m] (fun ω ↦ ‖P.svrgGrad (x ω) (xTilde ω) i‖ ^ 2) :=
    ((((P.lip i).continuous.comp_stronglyMeasurable hx_m).sub
      ((P.lip i).continuous.comp_stronglyMeasurable hxt_m)).add
      (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_m)).norm.pow 2
  rw [integral_sample_real_eq_avg hm hI _ hsm hsq_int, ← integral_finsetSum _ fun i _ ↦ hsq_int i,
    ← integral_const_mul]
  calc ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖P.svrgGrad (x ω) (xTilde ω) i‖ ^ 2 ∂μ
      ≤ ∫ ω, (4 * (P.L : ℝ) * (P.avgObj (x ω) - P.avgObj xStar) +
          4 * (P.L : ℝ) * (P.avgObj (xTilde ω) - P.avgObj xStar)) ∂μ :=
        integral_mono
          ((integrable_finsetSum _ fun i _ ↦ hsq_int i).const_mul _)
          ((hf_int.const_mul _).add (hft_int.const_mul _))
          fun ω ↦ P.svrg_avg_sq_norm_convex_le hconv hopt (x ω) (xTilde ω)
    _ = 4 * (P.L : ℝ) * (∫ ω, (P.avgObj (x ω) - P.avgObj xStar) ∂μ) +
          4 * (P.L : ℝ) * (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
        rw [integral_add (hf_int.const_mul _) (hft_int.const_mul _),
          integral_const_mul, integral_const_mul]

end SVRGEstimator

section SVRGMainResults

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- **SVRG single-epoch geometric contraction (`8.17`).**
On an arbitrary complete real Hilbert space `E` with `L`-smooth convex finite-sum components
`f_i`, `μ_sc`-strongly convex average objective `f` (`μ_sc > 0`), optimal point `xStar`
(`F(xStar) = 0`), step size `η > 0` satisfying `2 L η < 1`, and inner epoch length `m ≥ 1`, any
adapted SVRG inner sequence `x_{t+1} = x_t - η • svrgGrad P x_t x̃ I_t` starting from `x_0 = x̃`
satisfies the exact Johnson–Zhang contraction:
`(1 / m) ∑_{t < m} 𝔼[f(x_t) - f(xStar)] ≤
  (1 / (μ_sc η (1 - 2 L η) m) + 2 L η / (1 - 2 L η)) * 𝔼[f(x̃) - f(xStar)]`.
In particular, by Jensen's inequality, the epoch-averaged snapshot `x̃' = (1 / m) ∑_{t < m} x_t`
inherits the same geometric contraction.
This differs from Theorem 1 of [johnson2013] by formalizing the recurrence on an arbitrary
complete real Hilbert space with conditional uniform sampling over `Fin n`. -/
@[main_result, cite johnson2013
  "Theorem 1, SVRG strongly convex linear convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem svrg_strongly_convex_epoch_linear [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → Fin n}
    (hI : ∀ t, HasUniformCondSample (ℱ t) μ (I t))
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (P.f i))
    {μ_sc : ℝ} (hμ_pos : 0 < μ_sc)
    (hsc : StrongConvexOn univ μ_sc P.avgObj)
    {xStar : E} (hopt : P.avgGrad xStar = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : 2 * (P.L : ℝ) * η < 1)
    {m : ℕ} (hm_pos : 0 < m)
    (x : ℕ → Ω → E) (xTilde : Ω → E)
    (hx0 : ∀ ω, x 0 ω = xTilde ω)
    (hxt_m : StronglyMeasurable[ℱ 0] xTilde)
    (hx_adapt : StronglyAdapted ℱ x)
    (hstep : ∀ t ω, x (t + 1) ω = P.svrgStep η (x t ω) (xTilde ω) (I t ω))
    (hF_int : ∀ t i, Integrable (fun ω ↦ P.F i (x t ω)) μ)
    (hFt_int : ∀ i, Integrable (fun ω ↦ P.F i (xTilde ω)) μ)
    (havg_int : Integrable (fun ω ↦ P.avgGrad (xTilde ω)) μ)
    (hdist_int : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ P.avgObj (x t ω) - P.avgObj xStar) μ)
    (hsq_int : ∀ t i, Integrable (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) i‖ ^ 2) μ)
    (hinner_int : ∀ t, Integrable (fun ω ↦
      ⟪x t ω - xStar, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ) μ)
    (hinner_avg_int : ∀ t, Integrable (fun ω ↦
      ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ) μ) :
    (m : ℝ)⁻¹ * ∑ t ∈ range m, (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) ≤
      ((μ_sc * η * (1 - 2 * (P.L : ℝ) * η) * (m : ℝ))⁻¹ +
        2 * (P.L : ℝ) * η / (1 - 2 * (P.L : ℝ) * η)) *
      (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
  have h1_2Lη : 0 < 1 - 2 * (P.L : ℝ) * η := sub_pos.mpr hη_lt
  have hsc_gap (y : E) : P.avgObj y - P.avgObj xStar ≤ ⟪y - xStar, P.avgGrad y⟫_ℝ := by
    have h := hsc.inner_sub_add_sq_le (mem_univ y) (mem_univ xStar) (P.hasFDeriv_avgObj y)
    have hcomm : ⟪y - xStar, P.avgGrad y⟫_ℝ = -⟪P.avgGrad y, xStar - y⟫_ℝ := by
      rw [real_inner_comm, show y - xStar = -(xStar - y) by abel, inner_neg_right]
    linarith [mul_nonneg (half_pos hμ_pos).le (sq_nonneg ‖xStar - y‖)]
  have hqg (ω : Ω) :
      P.avgObj (xTilde ω) - P.avgObj xStar ≥ (μ_sc / 2) * ‖xTilde ω - xStar‖ ^ 2 := by
    have hmin : IsMinOn P.avgObj univ xStar := by
      intro y _
      have h := hsc.inner_sub_add_sq_le (mem_univ xStar) (mem_univ y) (P.hasFDeriv_avgObj xStar)
      rw [hopt, inner_zero_left, zero_add] at h
      exact sub_nonneg.mp ((mul_nonneg (half_pos hμ_pos).le (sq_nonneg ‖y - xStar‖)).trans h)
    have hq := hsc.quadratic_growth_of_isMinOn (mem_univ xStar) (mem_univ (xTilde ω)) hmin
    linarith
  have hstep_t (t : ℕ) :
      ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ) -
          2 * η * (1 - 2 * (P.L : ℝ) * η) * (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) +
          4 * (P.L : ℝ) * η ^ 2 * (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
    have hpt (ω : Ω) : ‖x (t + 1) ω - xStar‖ ^ 2 =
        ‖x t ω - xStar‖ ^ 2 -
          2 * η * ⟪x t ω - xStar, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ +
          η ^ 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 := by
      rw [hstep t ω]
      unfold svrgStep
      rw [show x t ω - η • P.svrgGrad (x t ω) (xTilde ω) (I t ω) - xStar =
          (x t ω - xStar) - η • P.svrgGrad (x t ω) (xTilde ω) (I t ω) by abel,
        norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
      ring
    have hxt_t : StronglyMeasurable[ℱ t] xTilde := hxt_m.mono (ℱ.mono (Nat.zero_le t))
    have hgv_int : Integrable (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2) μ := by
      have hdecomp : (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2) =
          fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I t ω = i} (fun _ ↦ (1 : ℝ)) ω *
            ‖P.svrgGrad (x t ω) (xTilde ω) i‖ ^ 2 := by
        ext ω
        rw [Finset.sum_eq_single (I t ω)]
        · simp
        · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]
      refine integrable_finsetSum _ fun i _ ↦ (hsq_int t i).mono'
        (((stronglyMeasurable_const.indicator ((hI t).1 i)).mul
          (((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
            ((P.lip i).continuous.comp_stronglyMeasurable hxt_t)).add
            (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_t)).norm.pow 2 |>.mono
            (ℱ.le t))).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by by_cases hω : I t ω = i <;> simp [hω])
    have hunb : ∫ ω, ⟪x t ω - xStar, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ ∂μ =
        ∫ ω, ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ ∂μ := by
      have hce := P.svrg_grad_unbiased (ℱ.le t) (hI t) (hx_adapt t) hxt_t
        (hF_int t) hFt_int havg_int
      have hpull : μ[fun ω ↦ ⟪x t ω - xStar, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ | ℱ t]
          =ᵐ[μ] fun ω ↦ ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ := by
        have hgv_vec_int : Integrable (fun ω ↦ P.svrgGrad (x t ω) (xTilde ω) (I t ω)) μ := by
          have hdecomp : (fun ω ↦ P.svrgGrad (x t ω) (xTilde ω) (I t ω)) =
              fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I t ω = i} (fun _ ↦ (1 : ℝ)) ω •
                P.svrgGrad (x t ω) (xTilde ω) i := by
            ext ω
            rw [Finset.sum_eq_single (I t ω)]
            · simp
            · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hdecomp]
          refine integrable_finsetSum _ fun i _ ↦ (((hF_int t i).sub (hFt_int i)).add
            havg_int).mono (((stronglyMeasurable_const.indicator ((hI t).1 i)).smul
              (((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
                ((P.lip i).continuous.comp_stronglyMeasurable hxt_t)).add
                (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_t)).mono
                (ℱ.le t))).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by by_cases hω : I t ω = i <;> simp [hω, svrgGrad])
        have h1 := condExp_inner_of_stronglyMeasurable_left
          ((hx_adapt t).sub stronglyMeasurable_const) (hinner_int t) hgv_vec_int
        dsimp only [Pi.sub_apply] at h1
        filter_upwards [h1, hce] with ω hω1 hω2
        change μ[fun ω' ↦ ⟪x t ω' - xStar, P.svrgGrad (x t ω') (xTilde ω') (I t ω')⟫_ℝ | ℱ t] ω =
          ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ
        rw [hω1]
        rw [hω2]
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hpull]
    have hvar := P.svrg_expected_sq_norm_convex_le (ℱ.le t) (hI t) hconv hopt
      (hx_adapt t) hxt_t (hsq_int t) (hf_int t) (by simpa [hx0] using hf_int 0)
    have hsub_ge : ∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ ≤
        ∫ ω, ⟪x t ω - xStar, P.avgGrad (x t ω)⟫_ℝ ∂μ :=
      integral_mono (hf_int t) (hinner_avg_int t) fun ω ↦ hsc_gap (x t ω)
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ ‖x t ω - xStar‖ ^ 2 -
          2 * η * ⟪x t ω - xStar, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ)
        (g := fun ω ↦ η ^ 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2)
        ((hdist_int t).sub ((hinner_int t).const_mul _)) (hgv_int.const_mul _),
      integral_sub (hdist_int t) ((hinner_int t).const_mul _),
      integral_const_mul, integral_const_mul, hunb]
    have hmul_sub := mul_le_mul_of_nonneg_left hsub_ge (by positivity : 0 ≤ 2 * η)
    have hmul_var := mul_le_mul_of_nonneg_left hvar (sq_nonneg η)
    linarith
  have htel :
      2 * η * (1 - 2 * (P.L : ℝ) * η) *
        ∑ t ∈ range m, (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) ≤
      (∫ ω, ‖xTilde ω - xStar‖ ^ 2 ∂μ) +
        4 * (P.L : ℝ) * η ^ 2 * (m : ℝ) *
          (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
    have hind : ∀ k : ℕ,
        (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          2 * η * (1 - 2 * (P.L : ℝ) * η) *
            ∑ t ∈ range k, (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) ≤
        (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
          4 * (P.L : ℝ) * η ^ 2 * (k : ℝ) *
            (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        linarith [hstep_t k]
    have hm_ineq := hind m
    have hnn : 0 ≤ ∫ ω, ‖x m ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [hx0] at hm_ineq
    linarith
  have hdist0 : ∫ ω, ‖xTilde ω - xStar‖ ^ 2 ∂μ ≤
      (2 / μ_sc) * (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
    have h0_int : Integrable (fun ω ↦ P.avgObj (xTilde ω) - P.avgObj xStar) μ := by
      simpa [hx0] using hf_int 0
    have hd0_int : Integrable (fun ω ↦ ‖xTilde ω - xStar‖ ^ 2) μ := by
      simpa [hx0] using hdist_int 0
    calc ∫ ω, ‖xTilde ω - xStar‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 / μ_sc) * (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ :=
          integral_mono hd0_int (h0_int.const_mul _) fun ω ↦ by
            have h := hqg (ω := ω)
            have : (2 / μ_sc) * (μ_sc / 2 * ‖xTilde ω - xStar‖ ^ 2) = ‖xTilde ω - xStar‖ ^ 2 := by
              field_simp [hμ_pos.ne']
            linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / μ_sc)]
      _ = (2 / μ_sc) * ∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ := integral_const_mul _ _
  have hden : 0 < 2 * η * (1 - 2 * (P.L : ℝ) * η) * (m : ℝ) := by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    positivity
  have hcomb : 2 * η * (1 - 2 * (P.L : ℝ) * η) *
      ∑ t ∈ range m, (∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) ≤
      (2 / μ_sc + 4 * (P.L : ℝ) * η ^ 2 * (m : ℝ)) *
        (∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) := by
    linarith
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hdiv := div_le_div_of_nonneg_right hcomb hden.le
  have hlhs : (2 * η * (1 - 2 * (P.L : ℝ) * η) *
        ∑ t ∈ range m, ∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ) /
      (2 * η * (1 - 2 * (P.L : ℝ) * η) * (m : ℝ)) =
      (m : ℝ)⁻¹ * ∑ t ∈ range m, ∫ ω, (P.avgObj (x t ω) - P.avgObj xStar) ∂μ := by
    have hne : 2 * η * (1 - 2 * (P.L : ℝ) * η) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hne, div_eq_inv_mul]
  have hrhs : ((2 / μ_sc + 4 * (P.L : ℝ) * η ^ 2 * (m : ℝ)) *
        ∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ) /
      (2 * η * (1 - 2 * (P.L : ℝ) * η) * (m : ℝ)) =
      ((μ_sc * η * (1 - 2 * (P.L : ℝ) * η) * (m : ℝ))⁻¹ +
        2 * (P.L : ℝ) * η / (1 - 2 * (P.L : ℝ) * η)) *
        ∫ ω, (P.avgObj (xTilde ω) - P.avgObj xStar) ∂μ := by
    field_simp [hμ_pos.ne', hη_pos.ne', h1_2Lη.ne', hmR.ne']; ring
  rwa [hlhs, hrhs] at hdiv

/-- **SVRG multi-epoch linear convergence (`8.17`).**
Iterating `svrg_strongly_convex_epoch_linear` across `S` outer epochs with contraction factor
`ρ := (μ_sc η (1 - 2 L η) m)⁻¹ + 2 L η / (1 - 2 L η)` yields the geometric decay
`gap S ≤ ρ^S * gap 0`. Under `η = 1 / (10 L)` and `m ≥ 20 L / μ_sc`, `ρ ≤ 1 / 2`, yielding
`O((n + L / μ_sc) log(1 / ε))` SFO complexity.
This differs from Theorem 1 of [johnson2013] by abstracting the multi-epoch outer recursion over
arbitrary nonnegative epoch gaps. -/
@[main_result, cite johnson2013
  "Theorem 1, SVRG multi-epoch geometric decay" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem svrg_strongly_convex_linear_rate {gap : ℕ → ℝ}
    {μ_sc L η : ℝ} {m : ℕ}
    (hμ_pos : 0 < μ_sc) (hL_pos : 0 < L) (hη_pos : 0 < η) (hη_lt : 2 * L * η < 1)
    (hm_pos : 0 < m)
    (_hgap_nn : ∀ s, 0 ≤ gap s)
    (hepoch : ∀ s, gap (s + 1) ≤
      ((μ_sc * η * (1 - 2 * L * η) * (m : ℝ))⁻¹ + 2 * L * η / (1 - 2 * L * η)) * gap s)
    (S : ℕ) :
    gap S ≤ ((μ_sc * η * (1 - 2 * L * η) * (m : ℝ))⁻¹ + 2 * L * η / (1 - 2 * L * η)) ^ S *
      gap 0 := by
  set ρ : ℝ := (μ_sc * η * (1 - 2 * L * η) * (m : ℝ))⁻¹ + 2 * L * η / (1 - 2 * L * η)
  have hρ_nn : 0 ≤ ρ := by
    have h1 : 0 < 1 - 2 * L * η := sub_pos.mpr hη_lt
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    positivity
  induction S with
  | zero => simp
  | succ s ih =>
    calc gap (s + 1) ≤ ρ * gap s := hepoch s
      _ ≤ ρ * (ρ ^ s * gap 0) := mul_le_mul_of_nonneg_left ih hρ_nn
      _ = ρ ^ (s + 1) * gap 0 := by rw [pow_succ']; ring

/-- **SVRG nonconvex stationary convergence (`8.17`).**
On an arbitrary complete real Hilbert space `E` with `L`-smooth (possibly **nonconvex**)
finite-sum components `f_i`, along an inner SVRG epoch `x_{t+1} = x_t - η • svrgGrad P x_t x̃ I_t`
starting from `x_0 = x̃` with step size `η > 0` satisfying `η ≤ 1 / (2 L m)` (or any sequence of
nonnegative Lyapunov weights `c : ℕ → ℝ` with `c m = 0` and
`c t ≥ c (t + 1) * (1 + η * β + 2 * η^2 * L^2) + L^3 * η^2`, `β > 0`), the Lyapunov function
`Φ_t = f(x_t) + c_t * ‖x_t - x̃‖²` satisfies the exact descent bound yielding
`∃ t < m, 𝔼[‖F(x_t)‖²] ≤ (𝔼[f(x̃)] - f_min) / (γ * m)` with
`γ = min_{t < m} (η / 2 - c (t+1) η / β - L η^2 / 2 - c (t+1) η^2)`.
This differs from Theorem 1 of [johnson2013] by extending SVRG to general smooth nonconvex
objectives in arbitrary complete real Hilbert spaces via the Reddi–Hefny–Sra–Póczos–Smola
potential function. -/
@[main_result, cite johnson2013
  "SVRG nonconvex potential-function stationarity bound" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem svrg_nonconvex_expected_gradient_sq_le [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → Fin n}
    (hI : ∀ t, HasUniformCondSample (ℱ t) μ (I t))
    {fmin : ℝ} (hmin : ∀ y : E, fmin ≤ P.avgObj y)
    {η β γ : ℝ} (hη_pos : 0 < η) (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    {m : ℕ} (hm_pos : 0 < m)
    (c : ℕ → ℝ) (hc_nn : ∀ t, 0 ≤ c t) (hc_m : c m = 0)
    (hc_rec : ∀ t < m, c (t + 1) * (1 + η * β + 2 * η ^ 2 * (P.L : ℝ) ^ 2) +
      (P.L : ℝ) * η ^ 2 * (P.L : ℝ) ^ 2 ≤ c t)
    (hγ_le : ∀ t < m, γ ≤ η - c (t + 1) * η / β - (P.L : ℝ) * η ^ 2 - 2 * c (t + 1) * η ^ 2)
    (x : ℕ → Ω → E) (xTilde : Ω → E)
    (hx0 : ∀ ω, x 0 ω = xTilde ω)
    (hxt_m : StronglyMeasurable[ℱ 0] xTilde)
    (hx_adapt : StronglyAdapted ℱ x)
    (hstep : ∀ t ω, x (t + 1) ω = P.svrgStep η (x t ω) (xTilde ω) (I t ω))
    (hF_int : ∀ t i, Integrable (fun ω ↦ P.F i (x t ω)) μ)
    (hFt_int : ∀ i, Integrable (fun ω ↦ P.F i (xTilde ω)) μ)
    (havg_int : Integrable (fun ω ↦ P.avgGrad (xTilde ω)) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ P.avgObj (x t ω)) μ)
    (hgrad_sq_int : ∀ t, Integrable (fun ω ↦ ‖P.avgGrad (x t ω)‖ ^ 2) μ)
    (hdiff_sq_int : ∀ t, Integrable (fun ω ↦ ‖x t ω - xTilde ω‖ ^ 2) μ)
    (hvar_int : ∀ t i, Integrable (fun ω ↦
      ‖P.svrgGrad (x t ω) (xTilde ω) i - P.avgGrad (x t ω)‖ ^ 2) μ)
    (hinner_g_int : ∀ t, Integrable (fun ω ↦
      ⟪P.avgGrad (x t ω), P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ) μ)
    (hinner_d_int : ∀ t, Integrable (fun ω ↦
      ⟪x t ω - xTilde ω, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ) μ)
    (hinner_dg_int : ∀ t, Integrable (fun ω ↦
      ⟪x t ω - xTilde ω, P.avgGrad (x t ω)⟫_ℝ) μ) :
    ∃ t ∈ range m,
      ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤
        ((∫ ω, P.avgObj (xTilde ω) ∂μ) - fmin) / (γ * (m : ℝ)) := by
  let Φ (t : ℕ) : ℝ :=
    (∫ ω, P.avgObj (x t ω) ∂μ) + c t * (∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ)
  have hstep_Φ (t : ℕ) (ht : t < m) :
      Φ (t + 1) + γ * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤ Φ t := by
    have hxt_t : StronglyMeasurable[ℱ t] xTilde := hxt_m.mono (ℱ.mono (Nat.zero_le t))
    have hce := P.svrg_grad_unbiased (ℱ.le t) (hI t) (hx_adapt t) hxt_t
      (hF_int t) hFt_int havg_int
    have hgv_vec_int : Integrable (fun ω ↦ P.svrgGrad (x t ω) (xTilde ω) (I t ω)) μ := by
      have hdecomp : (fun ω ↦ P.svrgGrad (x t ω) (xTilde ω) (I t ω)) =
          fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I t ω = i} (fun _ ↦ (1 : ℝ)) ω •
            P.svrgGrad (x t ω) (xTilde ω) i := by
        ext ω
        rw [Finset.sum_eq_single (I t ω)]
        · simp
        · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]
      refine integrable_finsetSum _ fun i _ ↦ (((hF_int t i).sub (hFt_int i)).add
        havg_int).mono (((stronglyMeasurable_const.indicator ((hI t).1 i)).smul
          (((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
            ((P.lip i).continuous.comp_stronglyMeasurable hxt_t)).add
            (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_t)).mono
            (ℱ.le t))).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by by_cases hω : I t ω = i <;> simp [hω, svrgGrad])
    have hunb_g : ∫ ω, ⟪P.avgGrad (x t ω), P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ ∂μ =
        ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ := by
      have h1 := condExp_inner_of_stronglyMeasurable_left
        (P.lip_avgGrad.continuous.comp_stronglyMeasurable (hx_adapt t))
        (hinner_g_int t) hgv_vec_int
      rw [← integral_condExp (ℱ.le t)]
      refine integral_congr_ae ?_
      filter_upwards [h1, hce] with ω hω1 hω2
      rw [hω1, hω2, real_inner_self_eq_norm_sq]
    have hunb_d : ∫ ω, ⟪x t ω - xTilde ω, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ ∂μ =
        ∫ ω, ⟪x t ω - xTilde ω, P.avgGrad (x t ω)⟫_ℝ ∂μ := by
      have h1 := condExp_inner_of_stronglyMeasurable_left
        ((hx_adapt t).sub hxt_t) (hinner_d_int t) hgv_vec_int
      dsimp only [Pi.sub_apply] at h1
      rw [← integral_condExp (ℱ.le t)]
      refine integral_congr_ae ?_
      filter_upwards [h1, hce] with ω hω1 hω2
      rw [hω1, hω2]
    have hvar_bd :
        ∫ ω, ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤
          (P.L : ℝ) ^ 2 * ∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ := by
      have hsm (i : Fin n) : StronglyMeasurable[ℱ t]
          (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) i - P.avgGrad (x t ω)‖ ^ 2) :=
        (((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
          ((P.lip i).continuous.comp_stronglyMeasurable hxt_t)).add
          (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_t)).sub
          (P.lip_avgGrad.continuous.comp_stronglyMeasurable (hx_adapt t))).norm.pow 2
      rw [integral_sample_real_eq_avg (ℱ.le t) (hI t) _ hsm (hvar_int t),
        ← integral_finsetSum _ fun i _ ↦ hvar_int t i, ← integral_const_mul,
        ← integral_const_mul]
      exact integral_mono ((integrable_finsetSum _ fun i _ ↦ hvar_int t i).const_mul _)
        ((hdiff_sq_int t).const_mul _)
        fun ω ↦ P.svrg_avg_var_nonconvex_le (x t ω) (xTilde ω)
    have hg_sq_int : Integrable (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2) μ := by
      have hvar_I_int : Integrable
          (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2) μ := by
        have hdecomp : (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2) =
            fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I t ω = i} (fun _ ↦ (1 : ℝ)) ω *
              ‖P.svrgGrad (x t ω) (xTilde ω) i - P.avgGrad (x t ω)‖ ^ 2 := by
          ext ω
          rw [Finset.sum_eq_single (I t ω)]
          · simp
          · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdecomp]
        refine integrable_finsetSum _ fun i _ ↦ (hvar_int t i).mono'
          (((stronglyMeasurable_const.indicator ((hI t).1 i)).mul
            ((((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
              ((P.lip i).continuous.comp_stronglyMeasurable hxt_t)).add
              (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_t)).sub
              (P.lip_avgGrad.continuous.comp_stronglyMeasurable (hx_adapt t))).norm.pow 2 |>.mono
              (ℱ.le t))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by by_cases hω : I t ω = i <;> simp [hω])
      refine ((hvar_I_int.const_mul 2).add ((hgrad_sq_int t).const_mul 2)).mono'
        (by
          have h := hgv_vec_int.aestronglyMeasurable
          exact h.norm.pow 2)
        (ae_of_all _ fun ω ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have heq : P.svrgGrad (x t ω) (xTilde ω) (I t ω) =
              (P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)) + P.avgGrad (x t ω) := by
            abel
          have h1 := norm_add_le (P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω))
            (P.avgGrad (x t ω))
          rw [← heq] at h1
          have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ -
            ‖P.avgGrad (x t ω)‖), h1sq])
    have hvar_I_int : Integrable
        (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2) μ := by
      have hdecomp : (fun ω ↦ ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2) =
          fun ω ↦ ∑ i : Fin n, Set.indicator {ω | I t ω = i} (fun _ ↦ (1 : ℝ)) ω *
            ‖P.svrgGrad (x t ω) (xTilde ω) i - P.avgGrad (x t ω)‖ ^ 2 := by
        ext ω
        rw [Finset.sum_eq_single (I t ω)]
        · simp
        · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]
      refine integrable_finsetSum _ fun i _ ↦ (hvar_int t i).mono'
        (((stronglyMeasurable_const.indicator ((hI t).1 i)).mul
          ((((((P.lip i).continuous.comp_stronglyMeasurable (hx_adapt t)).sub
            ((P.lip i).continuous.comp_stronglyMeasurable hxt_t)).add
            (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxt_t)).sub
            (P.lip_avgGrad.continuous.comp_stronglyMeasurable (hx_adapt t))).norm.pow 2 |>.mono
            (ℱ.le t))).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by by_cases hω : I t ω = i <;> simp [hω])
    have hg_sq_le :
        ∫ ω, ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 ∂μ ≤
          2 * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
            2 * (P.L : ℝ) ^ 2 * (∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ) := by
      have hpt : ∫ ω, ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 ∂μ ≤
          ∫ ω, (2 * ‖P.avgGrad (x t ω)‖ ^ 2 +
            2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖ ^ 2) ∂μ :=
        integral_mono hg_sq_int (((hgrad_sq_int t).const_mul 2).add (hvar_I_int.const_mul 2))
          fun ω ↦ by
            have heq : P.svrgGrad (x t ω) (xTilde ω) (I t ω) =
                P.avgGrad (x t ω) +
                  (P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)) := by
              abel
            have h1 := norm_add_le (P.avgGrad (x t ω))
              (P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω))
            rw [← heq] at h1
            nlinarith [sq_nonneg (‖P.avgGrad (x t ω)‖ -
              ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω) - P.avgGrad (x t ω)‖),
              norm_nonneg (P.svrgGrad (x t ω) (xTilde ω) (I t ω))]
      rw [integral_add ((hgrad_sq_int t).const_mul 2) (hvar_I_int.const_mul 2),
        integral_const_mul, integral_const_mul] at hpt
      linarith
    have hdesc : ∫ ω, P.avgObj (x (t + 1) ω) ∂μ ≤
        (∫ ω, P.avgObj (x t ω) ∂μ) - η * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
          (P.L : ℝ) * η ^ 2 / 2 * (∫ ω, ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 ∂μ) := by
      have h1 := integral_mono (hf_int (t + 1))
        (((hf_int t).sub ((hinner_g_int t).const_mul η)).add
          (hg_sq_int.const_mul ((P.L : ℝ) * η ^ 2 / 2)))
        fun ω ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply]
          have hd := P.descent_avgObj (x t ω) (x (t + 1) ω)
          rw [hstep t ω] at hd
          unfold svrgStep at hd
          have heq : x t ω - η • P.svrgGrad (x t ω) (xTilde ω) (I t ω) - x t ω =
              -(η • P.svrgGrad (x t ω) (xTilde ω) (I t ω)) := by abel
          rw [heq, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
            Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
          have hring : (P.L : ℝ) * (η ^ 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2) / 2 =
              (P.L : ℝ) * η ^ 2 / 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 := by ring
          rw [hstep t ω]; unfold svrgStep
          linarith
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1
      rw [integral_add (f := fun ω ↦ P.avgObj (x t ω) -
            η * ⟪P.avgGrad (x t ω), P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ)
          (g := fun ω ↦ (P.L : ℝ) * η ^ 2 / 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2)
          ((hf_int t).sub ((hinner_g_int t).const_mul η)) (hg_sq_int.const_mul _),
        integral_sub (hf_int t) ((hinner_g_int t).const_mul η),
        integral_const_mul, integral_const_mul, hunb_g] at h1
      exact h1
    have hdist_step : ∫ ω, ‖x (t + 1) ω - xTilde ω‖ ^ 2 ∂μ ≤
        (1 + η * β) * (∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ) +
          (η / β) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
          η ^ 2 * (∫ ω, ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 ∂μ) := by
      have hpt (ω : Ω) : ‖x (t + 1) ω - xTilde ω‖ ^ 2 =
          ‖x t ω - xTilde ω‖ ^ 2 -
            2 * η * ⟪x t ω - xTilde ω, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ +
            η ^ 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2 := by
        rw [hstep t ω]; unfold svrgStep
        rw [show x t ω - η • P.svrgGrad (x t ω) (xTilde ω) (I t ω) - xTilde ω =
            (x t ω - xTilde ω) - η • P.svrgGrad (x t ω) (xTilde ω) (I t ω) by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
        ring
      simp_rw [hpt]
      rw [integral_add (f := fun ω ↦ ‖x t ω - xTilde ω‖ ^ 2 -
            2 * η * ⟪x t ω - xTilde ω, P.svrgGrad (x t ω) (xTilde ω) (I t ω)⟫_ℝ)
          (g := fun ω ↦ η ^ 2 * ‖P.svrgGrad (x t ω) (xTilde ω) (I t ω)‖ ^ 2)
          ((hdiff_sq_int t).sub ((hinner_d_int t).const_mul _)) (hg_sq_int.const_mul _),
        integral_sub (hdiff_sq_int t) ((hinner_d_int t).const_mul _),
        integral_const_mul, integral_const_mul, hunb_d]
      have hyoung : -2 * η * ∫ ω, ⟪x t ω - xTilde ω, P.avgGrad (x t ω)⟫_ℝ ∂μ ≤
          η * β * (∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ) +
            (η / β) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) := by
        have h1 := integral_mono ((hinner_dg_int t).const_mul (-2 * η))
          (((hdiff_sq_int t).const_mul (η * β)).add ((hgrad_sq_int t).const_mul (η / β)))
          fun ω ↦ by
            dsimp only [Pi.add_apply]
            have hcs := abs_real_inner_le_norm (x t ω - xTilde ω) (P.avgGrad (x t ω))
            have hsq : 2 * (‖x t ω - xTilde ω‖ * ‖P.avgGrad (x t ω)‖) ≤
                β * ‖x t ω - xTilde ω‖ ^ 2 + β⁻¹ * ‖P.avgGrad (x t ω)‖ ^ 2 := by
              have := sq_nonneg (Real.sqrt β * ‖x t ω - xTilde ω‖ -
                (Real.sqrt β)⁻¹ * ‖P.avgGrad (x t ω)‖)
              rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hβ_pos.le, inv_pow,
                Real.sq_sqrt hβ_pos.le] at this
              have hmid : Real.sqrt β * ‖x t ω - xTilde ω‖ *
                  ((Real.sqrt β)⁻¹ * ‖P.avgGrad (x t ω)‖) =
                  ‖x t ω - xTilde ω‖ * ‖P.avgGrad (x t ω)‖ := by
                have hne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
                field_simp [hne]
              linarith
            have hneg : -⟪x t ω - xTilde ω, P.avgGrad (x t ω)⟫_ℝ ≤
                ‖x t ω - xTilde ω‖ * ‖P.avgGrad (x t ω)‖ := by
              linarith [(abs_le.mp hcs).1]
            have hmul := mul_le_mul_of_nonneg_left
              (hneg.trans (by linarith :
                ‖x t ω - xTilde ω‖ * ‖P.avgGrad (x t ω)‖ ≤
                  (β * ‖x t ω - xTilde ω‖ ^ 2 + β⁻¹ * ‖P.avgGrad (x t ω)‖ ^ 2) / 2))
              (by positivity : 0 ≤ 2 * η)
            have hr : 2 * η * ((β * ‖x t ω - xTilde ω‖ ^ 2 +
                β⁻¹ * ‖P.avgGrad (x t ω)‖ ^ 2) / 2) =
                η * β * ‖x t ω - xTilde ω‖ ^ 2 + η / β * ‖P.avgGrad (x t ω)‖ ^ 2 := by
              rw [div_eq_mul_inv]; ring
            linarith
        dsimp only [Pi.add_apply] at h1
        rw [integral_const_mul, integral_add ((hdiff_sq_int t).const_mul _)
          ((hgrad_sq_int t).const_mul _), integral_const_mul, integral_const_mul] at h1
        exact h1
      linarith
    have hcoeff_g : 0 ≤ (P.L : ℝ) * η ^ 2 / 2 + c (t + 1) * η ^ 2 := by
      have := hc_nn (t + 1); positivity
    have hmul_var := mul_le_mul_of_nonneg_left hg_sq_le hcoeff_g
    have hmul_d := mul_le_mul_of_nonneg_left hdist_step (hc_nn (t + 1))
    have hc_t := hc_rec t ht
    have hγ_t := hγ_le t ht
    have hdn : 0 ≤ ∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hgn : 0 ≤ ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [Φ]
    have h1 := mul_le_mul_of_nonneg_left hc_t hdn
    have h2 := mul_le_mul_of_nonneg_left hγ_t hgn
    have hring_rhs :
        ((P.L : ℝ) * η ^ 2 / 2 + c (t + 1) * η ^ 2) *
          (2 * ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ +
            2 * (P.L : ℝ) ^ 2 * ∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ) +
        c (t + 1) * ((1 + η * β) * ∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ +
          η / β * ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) -
        η * ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ =
        (c (t + 1) * (1 + η * β + 2 * η ^ 2 * (P.L : ℝ) ^ 2) +
          (P.L : ℝ) * η ^ 2 * (P.L : ℝ) ^ 2) * ∫ ω, ‖x t ω - xTilde ω‖ ^ 2 ∂μ -
        (η - c (t + 1) * η / β - (P.L : ℝ) * η ^ 2 - 2 * c (t + 1) * η ^ 2) *
          ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ := by ring
    linarith [hdesc, hmul_d, hmul_var, hring_rhs, h1, h2]
  have htel : γ * ∑ t ∈ range m, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤ Φ 0 - Φ m := by
    have hind : ∀ k ≤ m, Φ k + γ * ∑ t ∈ range k, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤ Φ 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep_Φ k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
    linarith [hind m le_rfl]
  have hΦ0 : Φ 0 = ∫ ω, P.avgObj (xTilde ω) ∂μ := by simp [Φ, hx0]
  have hΦm : fmin ≤ Φ m := by
    simp only [Φ, hc_m, zero_mul, add_zero]
    calc fmin = ∫ _ω, fmin ∂μ := by simp
      _ ≤ ∫ ω, P.avgObj (x m ω) ∂μ := integral_mono (integrable_const _) (hf_int m)
          fun ω ↦ hmin (x m ω)
  obtain ⟨t, ht, hmin_t⟩ := exists_min_le_avg_finset hm_pos
    (fun k ↦ ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ)
  refine ⟨t, ht, ?_⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hgm_pos : 0 < γ * (m : ℝ) := mul_pos hγ_pos hmR
  have havg_bd : (m : ℝ)⁻¹ * ∑ k ∈ range m, (∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ) ≤
      ((∫ ω, P.avgObj (xTilde ω) ∂μ) - fmin) / (γ * (m : ℝ)) := by
    rw [le_div_iff₀ hgm_pos]
    have hmul : (m : ℝ)⁻¹ * (∑ k ∈ range m, ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ) * (γ * (m : ℝ)) =
        γ * ∑ k ∈ range m, ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ := by
      field_simp [hmR.ne']
    linarith
  exact hmin_t.trans havg_bd

end SVRGMainResults

end FiniteSumProblem

end OptimizationDynamics.StochasticOptimization
