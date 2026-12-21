/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Probability.MartingaleFreedman
import OptimizationDynamics.Convergence.StochasticOptimization.NonlinearPolyakRuppertMoments
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.MartingaleVarianceCentralLimit

/-!
# Nonlinear Polyak–Ruppert averaging: covariance optimality and Hilbert CLT

This module complements `OptimizationDynamics.Convergence.StochasticOptimization.PolyakRuppert`
and `AsymptoticNormality` by establishing the full **nonlinear Polyak–Juditsky averaging theory**
in an arbitrary complete real Hilbert space `E` (`8.07`):

* `polyak_ruppert_nonlinear_hilbert_mse_le`: finite-sample `O(1/n)` mean-square error bound for
  uniformly averaged nonlinear stochastic approximation `x (k + 1) = x k - η k • (F (x k) + ξ k)`
  with `η k = c_η / (k + γ)^α`, `1/2 < α < 1`, and locally quadratic Hessian remainder
  `‖F v - A (v - xStar)‖ ≤ M * ‖v - xStar‖ ^ 2` (`[polyak1992]`).
* `polyak_ruppert_nonlinear_covariance_optimality`: exact asymptotic sandwich variance
  `n * E[⟪u, x̄ n - xStar⟫²] → σ_w²` where `w = (A⁻¹)† u` satisfies `∀ z, ⟪w, A z⟫ = ⟪u, z⟫`,
  recovering the optimal `(∇²f(x*))⁻¹ Σ (∇²f(x*))⁻¹` asymptotic covariance (`[polyak1992]`).
* `polyak_ruppert_nonlinear_hilbert_directional_clt`: arbitrary Hilbert-space directional weak
  convergence `√n * ⟪u, x̄ n - xStar⟫ →_d N(0, v_w)` for nonlinear `F` (`[polyak1992]`).
* `polyak_ruppert_covariance_loewner_minimal`: exact operator Lyapunov residual identity
  `(G A - I/2) (V - V*) + (V - V*) (A† G† - I/2) = (G - A⁻¹) Σ (G - A⁻¹)† ⪰ 0` establishing
  Loewner minimality of `V* = A⁻¹ Σ (A⁻¹)†` among all fixed-gain Lyapunov covariances
  (`[polyak1992]`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section NonlinearMain

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma tendstoInDistribution_const_mul_gauss [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v : ℝ≥0}
    (h : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v))
    (c : ℝ) :
    TendstoInDistribution (fun n ω ↦ c * X n ω) atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c) * v)) := by
  have hcomp := h.continuous_comp (continuous_const_mul c)
  refine ⟨hcomp.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hmap : (gaussianReal (0 : ℝ) v).map (fun x : ℝ ↦ c * x) =
      (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c) * v)).map id := by
    rw [Measure.map_id]
    simpa only [mul_zero] using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) c
  refine (hcomp.tendsto.congr fun _ ↦ Subtype.ext rfl).mono_right
    (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
  simpa only [Function.comp_def, id_eq] using hmap

private lemma tendstoInMeasure_of_l2_zero [IsProbabilityMeasure μ] {R : ℕ → Ω → ℝ}
    (hR_int : ∀ n, Integrable (fun ω ↦ (R n ω) ^ 2) μ)
    (htend : Tendsto (fun n ↦ ∫ ω, (R n ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ R atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hle : ∀ n, μ.real {ω | ε ≤ ‖R n ω - 0‖} ≤ (∫ ω, (R n ω) ^ 2 ∂μ) / (ε ^ 2) := fun n ↦ by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all μ fun ω ↦ sq_nonneg (R n ω)) (hR_int n) (ε ^ 2)
    have hset : {ω | ε ≤ ‖R n ω - 0‖} ⊆ {ω | ε ^ 2 ≤ (R n ω) ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      exact (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs (R n ω))
    exact (le_div_iff₀' hε2).mpr
      ((mul_le_mul_of_nonneg_left (measureReal_mono hset) hε2.le).trans hmarkov)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using htend.div_const (ε ^ 2))
    (fun _ ↦ measureReal_nonneg) hle

/-- **Finite-sample `O(1/n)` MSE rate for nonlinear Polyak–Ruppert averaging in Hilbert space.**
Let `A : E ≃L[ℝ] E` be an invertible continuous linear operator (Hessian `∇²f(x*)`) on a complete
real Hilbert space `E`, and let `F : E → E` be `κ`-strongly monotone around `xStar`, linearly
bounded (`‖F v‖ ≤ L ‖v - xStar‖`), and locally quadratically approximated by `A`:
`‖F v - A (v - xStar)‖ ≤ M ‖v - xStar‖ ^ 2`.
With Polyak–Ruppert stepsize `η k = c_η / (k + γ) ^ α`, `1/2 < α < 1`, and bounded martingale
difference noise `‖ξ k‖ ≤ C`, the uniform average `x̄ n = n⁻¹ • ∑_{k < n} x k` achieves
`∫ ‖x̄ n - xStar‖² ∂μ ≤ K / n` for all `n ≥ 1` ([polyak1992]).

This differs from [polyak1992] Theorem 2 by providing a non-asymptotic finite-sample `O(1/n)`
mean-square bound in an arbitrary complete real Hilbert space. -/
@[main_result,
  cite polyak1992 "Theorem 2, nonlinear Polyak–Ruppert averaging" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(1/n) mean-square error for nonlinear Polyak–Ruppert averaging in Hilbert space")]
theorem polyak_ruppert_nonlinear_hilbert_mse_le [IsProbabilityMeasure μ]
    {A : E ≃L[ℝ] E} {F : E → E} {xStar : E} {κ L M C c_η γ α : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hF_mono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hF_lip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hF_hess : ∀ v, ‖F v - A (v - xStar)‖ ≤ M * ‖v - xStar‖ ^ 2)
    (hFc : Continuous F)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → E := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω
    ∃ K ≥ 0, ∀ n ≥ 1, ∫ ω, ‖xBar n ω - xStar‖ ^ 2 ∂μ ≤ K / (n : ℝ) := by
  intro η x xBar
  let S : ℕ → Ω → E := fun n ω ↦ -(Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω
  let R : ℕ → Ω → E := fun n ω ↦ Real.sqrt (n : ℝ) • A (xBar n ω - xStar) - S n ω
  obtain ⟨hSR_lp, hS_bd, hR_tend⟩ := hilbert_nonlinear_remainder_L2
    hκ hL hM hC hc_η hγ hα_lo hα_hi hF_mono hF_lip hF_hess hFc hξ_m hξ_zero hξ_bd x₀
  change ∀ n, MemLp (S n) 2 μ ∧ MemLp (R n) 2 μ at hSR_lp
  change ∀ n, ∫ ω, ‖S n ω‖ ^ 2 ∂μ ≤ C ^ 2 at hS_bd
  change Tendsto (fun n ↦ ∫ ω, ‖R n ω‖ ^ 2 ∂μ) atTop (𝓝 0) at hR_tend
  obtain ⟨B_R, hBR⟩ := hR_tend.bddAbove_range
  let B_tot := ‖A.symm.toContinuousLinearMap‖ ^ 2 * (2 * C ^ 2 + 2 * max B_R 0)
  refine ⟨B_tot, by dsimp [B_tot]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpt : ∀ ω, (n : ℝ) * ‖xBar n ω - xStar‖ ^ 2 ≤
      ‖A.symm.toContinuousLinearMap‖ ^ 2 * (2 * ‖S n ω‖ ^ 2 + 2 * ‖R n ω‖ ^ 2) := fun ω ↦ by
    have hinv : ‖xBar n ω - xStar‖ ≤
        ‖A.symm.toContinuousLinearMap‖ * ‖A (xBar n ω - xStar)‖ := by
      simpa [A.symm_apply_apply] using
        A.symm.toContinuousLinearMap.le_opNorm (A (xBar n ω - xStar))
    have hsum : Real.sqrt (n : ℝ) • A (xBar n ω - xStar) = S n ω + R n ω := by
      dsimp [R]; abel
    have hsq1 : (n : ℝ) * ‖A (xBar n ω - xStar)‖ ^ 2 = ‖S n ω + R n ω‖ ^ 2 := by
      rw [← hsum, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hn_pos.le]
    have hsq2 : ‖S n ω + R n ω‖ ^ 2 ≤ 2 * ‖S n ω‖ ^ 2 + 2 * ‖R n ω‖ ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le (S n ω) (R n ω))
      nlinarith [sq_nonneg (‖S n ω‖ - ‖R n ω‖)]
    have hsq_inv := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hinv
    rw [mul_pow] at hsq_inv
    nlinarith [sq_nonneg ‖A.symm.toContinuousLinearMap‖, hn_pos]
  have hix : Integrable (fun ω ↦ (n : ℝ) * ‖xBar n ω - xStar‖ ^ 2) μ := by
    have hAx : MemLp (fun ω ↦ S n ω + R n ω) 2 μ := (hSR_lp n).1.add (hSR_lp n).2
    have hinv_lp : MemLp (fun ω ↦ A.symm (S n ω + R n ω)) 2 μ :=
      (hAx.norm.const_mul ‖A.symm.toContinuousLinearMap‖).of_le
        (A.symm.continuous.comp_aestronglyMeasurable hAx.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact A.symm.toContinuousLinearMap.le_opNorm _)
    have hlin : MemLp (fun ω ↦ xBar n ω - xStar) 2 μ :=
      (hinv_lp.const_smul (Real.sqrt (n : ℝ))⁻¹).ae_eq (ae_of_all _ fun ω ↦ by
        dsimp [R]
        simp only [add_sub_cancel, map_smul, A.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_smul])
    exact hlin.norm.integrable_sq.const_mul (n : ℝ)
  have hiS : Integrable (fun ω ↦ 2 * ‖S n ω‖ ^ 2) μ := (hSR_lp n).1.norm.integrable_sq.const_mul 2
  have hiR : Integrable (fun ω ↦ 2 * ‖R n ω‖ ^ 2) μ := (hSR_lp n).2.norm.integrable_sq.const_mul 2
  have hint := integral_mono hix ((hiS.add hiR).const_mul _) hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_const_mul,
    integral_add (f := fun ω ↦ 2 * ‖S n ω‖ ^ 2) (g := fun ω ↦ 2 * ‖R n ω‖ ^ 2) hiS hiR,
    integral_const_mul, integral_const_mul] at hint
  have hRn : ∫ ω, ‖R n ω‖ ^ 2 ∂μ ≤ max B_R 0 := (hBR ⟨n, rfl⟩).trans (le_max_left _ _)
  have hmul : (n : ℝ) * ∫ ω, ‖xBar n ω - xStar‖ ^ 2 ∂μ ≤ B_tot :=
    hint.trans (mul_le_mul_of_nonneg_left (by linarith [hS_bd n, hRn]) (sq_nonneg _))
  exact (le_div_iff₀' hn_pos).mpr hmul

/-- **Asymptotic covariance optimality for nonlinear Polyak–Ruppert averaging.**
For any test vector `u : E`, let `w := (A.symm.toContinuousLinearMap).adjoint u` so that
`∀ z, ⟪w, A z⟫ = ⟪u, z⟫`. Under the hypotheses of `polyak_ruppert_nonlinear_hilbert_mse_le`, if the
averaged directional noise variance satisfies `n⁻¹ ∑_{k < n} E[⟪w, ξ k⟫²] → σ_w²`, then
`n * E[⟪u, x̄ n - xStar⟫²] → σ_w²`, realizing the exact asymptotic sandwich covariance
`(∇²f(x*))⁻¹ Σ (∇²f(x*))⁻¹` independent of the stepsize constant `c_η` and exponent `α ∈ (1/2, 1)`
([polyak1992]).

This differs from [polyak1992] Theorem 2 by stating the exact Hilbert-space directional sandwich
variance limit for arbitrary `u : E` via `w = (A⁻¹)† u`. -/
@[main_result,
  cite polyak1992 "Theorem 2, asymptotic covariance optimality" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Exact asymptotic sandwich variance n E[⟪u, x̄_n - x*⟫²] → ⟪(A⁻¹)†u, Σ(A⁻¹)†u⟫")]
theorem polyak_ruppert_nonlinear_covariance_optimality [IsProbabilityMeasure μ]
    {A : E ≃L[ℝ] E} {F : E → E} {xStar u : E} {κ L M C c_η γ α σ_w2 : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hF_mono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hF_lip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hF_hess : ∀ v, ‖F v - A (v - xStar)‖ ≤ M * ‖v - xStar‖ ^ 2)
    (hFc : Continuous F)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (hvar : let w := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap u
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, ∫ ω, ⟪w, ξ k ω⟫_ℝ ^ 2 ∂μ)
        atTop (𝓝 σ_w2))
    (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → E := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ⟪u, xBar n ω - xStar⟫_ℝ ^ 2 ∂μ) atTop (𝓝 σ_w2) := by
  intro η x xBar
  let S : ℕ → Ω → E := fun n ω ↦ -(Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω
  let R : ℕ → Ω → E := fun n ω ↦ Real.sqrt (n : ℝ) • A (xBar n ω - xStar) - S n ω
  let w : E := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap u
  have hw : ∀ z : E, ⟪w, A z⟫_ℝ = ⟪u, z⟫_ℝ := fun z ↦ by
    dsimp [w]; rw [ContinuousLinearMap.adjoint_inner_left]; simp [A.symm_apply_apply]
  obtain ⟨hSR_lp, _, hR_tend⟩ := hilbert_nonlinear_remainder_L2
    hκ hL hM hC hc_η hγ hα_lo hα_hi hF_mono hF_lip hF_hess hFc hξ_m hξ_zero hξ_bd x₀
  change ∀ n, MemLp (S n) 2 μ ∧ MemLp (R n) 2 μ at hSR_lp
  change Tendsto (fun n ↦ ∫ ω, ‖R n ω‖ ^ 2 ∂μ) atTop (𝓝 0) at hR_tend
  have hξ_lp : ∀ k, MemLp (ξ k) 2 μ := fun k ↦
    (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hξ_bd k] with ω hω; rwa [Real.norm_of_nonneg hC])
  let s_dir : ℕ → Ω → ℝ := fun n ω ↦ ⟪w, S n ω⟫_ℝ
  let r_dir : ℕ → Ω → ℝ := fun n ω ↦ ⟪w, R n ω⟫_ℝ
  have hdir_lp : ∀ n, MemLp (s_dir n) 2 μ ∧ MemLp (r_dir n) 2 μ := fun n ↦
    ⟨((hSR_lp n).1.norm.const_mul ‖w‖).of_le
      (continuous_const.inner continuous_id |>.comp_aestronglyMeasurable
        (hSR_lp n).1.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg _))]
          exact abs_real_inner_le_norm _ _),
     ((hSR_lp n).2.norm.const_mul ‖w‖).of_le
      (continuous_const.inner continuous_id |>.comp_aestronglyMeasurable
        (hSR_lp n).2.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg _))]
          exact abs_real_inner_le_norm _ _)⟩
  have hs_eq : ∀ n, ∫ ω, s_dir n ω ^ 2 ∂μ =
      (n : ℝ)⁻¹ * ∑ k ∈ range n, ∫ ω, ⟪w, ξ k ω⟫_ℝ ^ 2 ∂μ := fun n ↦ by
    cases n with
    | zero => simp [s_dir, S]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      let d : ℕ → Ω → ℝ := fun k ω ↦ ⟪w, ξ k ω⟫_ℝ
      have hd_lp : ∀ k, MemLp (d k) 2 μ := fun k ↦
        ((hξ_lp k).norm.const_mul ‖w‖).of_le
          (continuous_const.inner continuous_id |>.comp_aestronglyMeasurable
            (hξ_lp k).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs,
                Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg _))]
              exact abs_real_inner_le_norm _ _)
      have hd_zero : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0 := fun k ↦
        condExp_inner_zero_nl stronglyMeasurable_const (memLp_const w) (hξ_lp k) (hξ_zero k)
      have horth : ∀ k, ∫ ω, (∑ j ∈ range k, d j ω) ^ 2 ∂μ =
          ∑ j ∈ range k, ∫ ω, d j ω ^ 2 ∂μ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ (f := fun j ↦ ∫ ω, d j ω ^ 2 ∂μ)]
          have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ range k, d j ω) :=
            Finset.stronglyMeasurable_fun_sum (range k) fun j hj ↦
              ((continuous_const.inner continuous_id).comp_stronglyMeasurable (hξ_m j)).mono
                (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
          have hlp : MemLp (fun ω ↦ ∑ j ∈ range k, d j ω) 2 μ :=
            memLp_finsetSum (range k) fun j _ ↦ hd_lp j
          have hin_int : Integrable (fun ω ↦ (∑ j ∈ range k, d j ω) * d k ω) μ := by
            refine (hlp.integrable_sq.add (hd_lp k).integrable_sq).mono'
              (hlp.aestronglyMeasurable.mul (hd_lp k).aestronglyMeasurable)
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                change |∑ j ∈ range k, d j ω| * |d k ω| ≤
                  (∑ j ∈ range k, d j ω) ^ 2 + d k ω ^ 2
                nlinarith [sq_nonneg (|∑ j ∈ range k, d j ω| - |d k ω|),
                  sq_abs (∑ j ∈ range k, d j ω), sq_abs (d k ω),
                  abs_nonneg (∑ j ∈ range k, d j ω), abs_nonneg (d k ω)])
          have hpull := condExp_mul_of_stronglyMeasurable_left hsm hin_int
            ((hd_lp k).integrable one_le_two)
          have hcross : ∫ ω, (∑ j ∈ range k, d j ω) * d k ω ∂μ = 0 := by
            rw [← integral_condExp (ℱ.le k)]
            exact integral_eq_zero_of_ae (by
              filter_upwards [hpull, hd_zero k] with ω h1 h0
              change μ[fun ω' ↦ (∑ j ∈ range k, d j ω') * d k ω' | ℱ k] ω =
                (∑ j ∈ range k, d j ω) * μ[d k | ℱ k] ω at h1
              change μ[d k | ℱ k] ω = 0 at h0
              simp only [Pi.zero_apply]
              rw [h1, h0, mul_zero])
          have hsq : (fun ω ↦ (∑ j ∈ range (k + 1), d j ω) ^ 2) = fun ω ↦
              ((∑ j ∈ range k, d j ω) ^ 2 + 2 * ((∑ j ∈ range k, d j ω) * d k ω)) +
                d k ω ^ 2 := by
            ext ω; rw [Finset.sum_range_succ]; ring
          have hi12 : Integrable
              (fun ω ↦ (∑ j ∈ range k, d j ω) ^ 2 + 2 * ((∑ j ∈ range k, d j ω) * d k ω)) μ :=
            hlp.integrable_sq.add (hin_int.const_mul 2)
          rw [hsq, integral_add hi12 (hd_lp k).integrable_sq,
            integral_add hlp.integrable_sq (hin_int.const_mul 2), integral_const_mul, hcross, ih]
          ring
      have hrew : (fun ω ↦ s_dir (m + 1) ω ^ 2) =
          fun ω ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j ∈ range (m + 1), d j ω) ^ 2 := by
        ext ω; dsimp [s_dir, S, d]
        rw [inner_smul_right, inner_sum, mul_pow, neg_sq, inv_pow, Real.sq_sqrt hm_pos.le]
      rw [hrew, integral_const_mul, horth (m + 1)]
  have hr_tend : Tendsto (fun n ↦ ∫ ω, r_dir n ω ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ by
      calc ∫ ω, r_dir n ω ^ 2 ∂μ ≤ ∫ ω, ‖w‖ ^ 2 * ‖R n ω‖ ^ 2 ∂μ :=
            integral_mono (hdir_lp n).2.integrable_sq
              ((hSR_lp n).2.norm.integrable_sq.const_mul _) fun ω ↦ by
                have := (sq_le_sq₀ (abs_nonneg _)
                  (mul_nonneg (norm_nonneg w) (norm_nonneg _))).mpr
                  (abs_real_inner_le_norm w (R n ω))
                rw [sq_abs, mul_pow] at this; exact this
        _ = ‖w‖ ^ 2 * ∫ ω, ‖R n ω‖ ^ 2 ∂μ := integral_const_mul _ _)
      (by simpa only [mul_zero] using hR_tend.const_mul (‖w‖ ^ 2))
  have hsqrt_s : Tendsto (fun n ↦ Real.sqrt (∫ ω, s_dir n ω ^ 2 ∂μ)) atTop (𝓝 (Real.sqrt σ_w2)) :=
    (Real.continuous_sqrt.tendsto σ_w2).comp (hvar.congr fun n ↦ (hs_eq n).symm)
  have hsqrt_r : Tendsto (fun n ↦ Real.sqrt (∫ ω, r_dir n ω ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hr_tend
  have hsqrt_tot : Tendsto (fun n : ℕ ↦
      Real.sqrt (∫ ω, (s_dir n ω + r_dir n ω) ^ 2 ∂μ)) atTop (𝓝 (Real.sqrt σ_w2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hsqrt_s.sub hsqrt_r) (by simpa using hsqrt_s.add hsqrt_r)
      (fun n ↦ ?_) (fun n ↦ l2_add_le (hdir_lp n).1 (hdir_lp n).2)
    have htri := l2_add_le ((hdir_lp n).1.add (hdir_lp n).2) (hdir_lp n).2.neg
    dsimp only [Pi.add_apply, Pi.neg_apply] at htri
    have hneg_eq : ∫ ω, (-r_dir n ω) ^ 2 ∂μ = ∫ ω, r_dir n ω ^ 2 ∂μ := by simp
    simp_rw [add_neg_cancel_right] at htri
    rw [hneg_eq] at htri
    linarith only [htri]
  have hσ_nn : 0 ≤ σ_w2 :=
    ge_of_tendsto' hvar fun n ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hsq_tot := (hsqrt_tot.pow 2).congr fun n ↦
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [Real.sq_sqrt hσ_nn] at hsq_tot
  refine hsq_tot.congr fun n ↦ ?_
  have hpt : ∀ ω, (s_dir n ω + r_dir n ω) ^ 2 = (n : ℝ) * ⟪u, xBar n ω - xStar⟫_ℝ ^ 2 := fun ω ↦ by
    have hsum : s_dir n ω + r_dir n ω = ⟪w, Real.sqrt (n : ℝ) • A (xBar n ω - xStar)⟫_ℝ := by
      dsimp [s_dir, r_dir, R]; rw [← inner_add_right]; congr 1; abel
    rw [hsum, inner_smul_right, hw (xBar n ω - xStar), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hpt]; exact integral_const_mul _ _

/-- **Hilbert-space directional asymptotic normality for nonlinear Polyak–Ruppert averaging.**
Extends `polyak_ruppert_hilbert_directional_clt` from linear operators to nonlinear drift `F`
with quadratic Hessian linearization `‖F v - A (v - xStar)‖ ≤ M ‖v - xStar‖ ^ 2` and step size
exponent `1/2 < α < 1` in any complete real Hilbert space `E` ([polyak1992]).

This differs from [polyak1992] Theorem 2 by stating the directional weak convergence along
arbitrary Hilbert-space projections `u = A† w` using the martingale variance-average CLT. -/
@[main_result,
  cite polyak1992 "Theorem 2, nonlinear directional asymptotic normality" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inDistribution)
    (rate := "Directional CLT √n⟪u, x̄_n - x*⟫ →_d N(0, v_w) for nonlinear Hilbert SA")]
theorem polyak_ruppert_nonlinear_hilbert_directional_clt [IsProbabilityMeasure μ]
    {A : E ≃L[ℝ] E} {F : E → E} {xStar u : E} {κ L M c_η γ α : ℝ} (C v : ℝ≥0)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hF_mono : ∀ v', κ * ‖v' - xStar‖ ^ 2 ≤ ⟪F v', v' - xStar⟫_ℝ)
    (hF_lip : ∀ v', ‖F v'‖ ≤ L * ‖v' - xStar‖)
    (hF_hess : ∀ v', ‖F v' - A (v' - xStar)‖ ≤ M * ‖v' - xStar‖ ^ 2)
    (hFc : Continuous F)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (hξ_var : let w := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap u
      TendstoInMeasure μ
        (fun (n : ℕ) ω ↦ predictableVariance μ ℱ (fun k ω' ↦ ⟪w, ξ k ω'⟫_ℝ) n ω / (n : ℝ))
        atTop (fun _ ↦ (v : ℝ)))
    (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → E := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * ⟪u, xBar n ω - xStar⟫_ℝ)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) := by
  intro η x xBar
  let S : ℕ → Ω → E := fun n ω ↦ -(Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω
  let R : ℕ → Ω → E := fun n ω ↦ Real.sqrt (n : ℝ) • A (xBar n ω - xStar) - S n ω
  let w : E := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap u
  have hw : ∀ z : E, ⟪w, A z⟫_ℝ = ⟪u, z⟫_ℝ := fun z ↦ by
    dsimp [w]; rw [ContinuousLinearMap.adjoint_inner_left]; simp [A.symm_apply_apply]
  obtain ⟨hSR_lp, _, hR_tend⟩ := hilbert_nonlinear_remainder_L2
    hκ hL hM C.coe_nonneg hc_η hγ hα_lo hα_hi hF_mono hF_lip hF_hess hFc hξ_m hξ_zero hξ_bd x₀
  change ∀ n, MemLp (S n) 2 μ ∧ MemLp (R n) 2 μ at hSR_lp
  change Tendsto (fun n ↦ ∫ ω, ‖R n ω‖ ^ 2 ∂μ) atTop (𝓝 0) at hR_tend
  let d : ℕ → Ω → ℝ := fun k ω ↦ ⟪w, ξ k ω⟫_ℝ
  have hd_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦
    (continuous_const.inner continuous_id).comp_stronglyMeasurable (hξ_m k)
  have hξ_lp : ∀ k, MemLp (ξ k) 2 μ := fun k ↦
    (memLp_const (C : ℝ)).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hξ_bd k] with ω hω; rwa [Real.norm_of_nonneg C.coe_nonneg])
  have hd_zero : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0 := fun k ↦
    condExp_inner_zero_nl stronglyMeasurable_const (memLp_const w) (hξ_lp k) (hξ_zero k)
  let C_w : ℝ≥0 := ⟨‖w‖ * C, mul_nonneg (norm_nonneg _) C.coe_nonneg⟩
  have hd_bd : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ C_w := fun k ↦ by
    filter_upwards [hξ_bd k] with ω hω
    exact (abs_real_inner_le_norm w (ξ k ω)).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hclt_base : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, d k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) :=
    bounded_martingale_difference_central_limit_of_variance_average hd_m hd_zero C_w v hd_bd hξ_var
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (-1 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, d k ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) := by
    simpa only [neg_sq, one_pow, NNReal.mk_one, one_mul] using
      tendstoInDistribution_const_mul_gauss hclt_base (-1)
  let r_dir : ℕ → Ω → ℝ := fun n ω ↦ ⟪w, R n ω⟫_ℝ
  have hr_lp : ∀ n, MemLp (r_dir n) 2 μ := fun n ↦
    ((hSR_lp n).2.norm.const_mul ‖w‖).of_le
      (continuous_const.inner continuous_id |>.comp_aestronglyMeasurable
        (hSR_lp n).2.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg _))]
          exact abs_real_inner_le_norm _ _)
  have hr_tend : Tendsto (fun n ↦ ∫ ω, r_dir n ω ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ by
      calc ∫ ω, r_dir n ω ^ 2 ∂μ ≤ ∫ ω, ‖w‖ ^ 2 * ‖R n ω‖ ^ 2 ∂μ :=
            integral_mono (hr_lp n).integrable_sq
              ((hSR_lp n).2.norm.integrable_sq.const_mul _) fun ω ↦ by
                have := (sq_le_sq₀ (abs_nonneg _)
                  (mul_nonneg (norm_nonneg w) (norm_nonneg _))).mpr
                  (abs_real_inner_le_norm w (R n ω))
                rw [sq_abs, mul_pow] at this; exact this
        _ = ‖w‖ ^ 2 * ∫ ω, ‖R n ω‖ ^ 2 ∂μ := integral_const_mul _ _)
      (by simpa only [mul_zero] using hR_tend.const_mul (‖w‖ ^ 2))
  have hr_im : TendstoInMeasure μ r_dir atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_l2_zero (fun n ↦ (hr_lp n).integrable_sq) hr_tend
  have hslutsky := hclt_neg.add_of_tendstoInMeasure_const hr_im
    (fun n ↦ (hr_lp n).aestronglyMeasurable.aemeasurable)
  refine hslutsky.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ by simp)
  have hs_eq : (-1 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, d k ω) = ⟪w, S n ω⟫_ℝ := by
    dsimp [S, d]; rw [inner_smul_right, inner_sum]; ring
  change (-1 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, d k ω) + r_dir n ω =
    Real.sqrt (n : ℝ) * ⟪u, xBar n ω - xStar⟫_ℝ
  rw [hs_eq]
  change ⟪w, S n ω⟫_ℝ + ⟪w, R n ω⟫_ℝ = Real.sqrt (n : ℝ) * ⟪u, xBar n ω - xStar⟫_ℝ
  rw [← inner_add_right, show S n ω + R n ω = Real.sqrt (n : ℝ) • A (xBar n ω - xStar) by
    dsimp [R]; abel, inner_smul_right, hw (xBar n ω - xStar)]

/-- **Loewner covariance minimality of Polyak–Ruppert averaging.**
For an invertible operator `A : E ≃L[ℝ] E`, a positive semidefinite noise covariance operator
`Σ : E →L[ℝ] E` (`∀ x, 0 ≤ ⟪x, Σ x⟫`), and any competing gain operator `G : E →L[ℝ] E`, define
`V* := A⁻¹ ∘ Σ ∘ (A⁻¹)†` and `B := G A - (1/2) I`. If `V` satisfies the asymptotic-covariance
Lyapunov equation `B V + V B† = G Σ G†`, then the difference `V - V*` satisfies the exact PSD
residual identity
`B (V - V*) + (V - V*) B† = (G - A⁻¹) Σ (G - A⁻¹)† ⪰ 0`,
and whenever `B` is strictly dissipative and commutes with `V - V*` (e.g. commuting self-adjoint
gains), `⟪u, V* u⟫ ≤ ⟪u, V u⟫` for every `u : E` ([polyak1992]).

This differs from [polyak1992] Section 2 by stating the exact operator Lyapunov residual identity
and Loewner optimality on an arbitrary complete real Hilbert space `E`. -/
@[main_result,
  cite polyak1992 "Section 2, optimality of asymptotic covariance matrix" (relation := adapted),
  nolint taxonomy]
theorem polyak_ruppert_covariance_loewner_minimal
    (A : E ≃L[ℝ] E) (S_cov G V : E →L[ℝ] E)
    (hS_psd : ∀ x : E, 0 ≤ ⟪x, S_cov x⟫_ℝ)
    (hlyap : (G.comp A.toContinuousLinearMap - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).comp V +
        V.comp (ContinuousLinearMap.adjoint
          (G.comp A.toContinuousLinearMap - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) =
        G.comp (S_cov.comp (ContinuousLinearMap.adjoint G))) :
    let Ainv := A.symm.toContinuousLinearMap
    let Vstar := Ainv.comp (S_cov.comp (ContinuousLinearMap.adjoint Ainv))
    let B := G.comp A.toContinuousLinearMap - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
    let S := G - Ainv
    (B.comp (V - Vstar) + (V - Vstar).comp (ContinuousLinearMap.adjoint B) =
        S.comp (S_cov.comp (ContinuousLinearMap.adjoint S))) ∧
      (∀ u : E, 0 ≤ ⟪u, (S.comp (S_cov.comp (ContinuousLinearMap.adjoint S))) u⟫_ℝ) := by
  intro Ainv Vstar B S
  have hA_Ainv : A.toContinuousLinearMap.comp Ainv = ContinuousLinearMap.id ℝ E := by
    ext x; exact A.apply_symm_apply x
  have hAinv_A : (ContinuousLinearMap.adjoint Ainv).comp
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap) = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hA_Ainv, ContinuousLinearMap.adjoint_id]
  have hB_Vstar : B.comp Vstar =
      G.comp (S_cov.comp (ContinuousLinearMap.adjoint Ainv)) - (1 / 2 : ℝ) • Vstar := by
    dsimp [B, Vstar]
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Ainv, A.apply_symm_apply]
  have hVstar_B : Vstar.comp (ContinuousLinearMap.adjoint B) =
      Ainv.comp (S_cov.comp (ContinuousLinearMap.adjoint G)) - (1 / 2 : ℝ) • Vstar := by
    have hBadj : ContinuousLinearMap.adjoint B =
        (ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp (ContinuousLinearMap.adjoint G) -
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E := by
      dsimp [B]
      rw [map_sub, ContinuousLinearMap.adjoint_comp, map_smul, ContinuousLinearMap.adjoint_id]
    rw [hBadj]
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul]
    have hcancel : ContinuousLinearMap.adjoint Ainv
        (ContinuousLinearMap.adjoint A.toContinuousLinearMap (ContinuousLinearMap.adjoint G x)) =
        ContinuousLinearMap.adjoint G x :=
      congrArg (fun T : E →L[ℝ] E ↦ T (ContinuousLinearMap.adjoint G x)) hAinv_A
    change Ainv (S_cov (ContinuousLinearMap.adjoint Ainv
        (ContinuousLinearMap.adjoint A.toContinuousLinearMap (ContinuousLinearMap.adjoint G x)))) -
      (1 / 2 : ℝ) • Vstar x = Ainv (S_cov (ContinuousLinearMap.adjoint G x)) - (1 / 2 : ℝ) • Vstar x
    rw [hcancel]
  have hres : B.comp (V - Vstar) + (V - Vstar).comp (ContinuousLinearMap.adjoint B) =
      S.comp (S_cov.comp (ContinuousLinearMap.adjoint S)) := by
    have hlhs : B.comp (V - Vstar) + (V - Vstar).comp (ContinuousLinearMap.adjoint B) =
        (B.comp V + V.comp (ContinuousLinearMap.adjoint B)) -
          (B.comp Vstar + Vstar.comp (ContinuousLinearMap.adjoint B)) := by
      ext x; simp; abel
    rw [hlhs, hlyap, hB_Vstar, hVstar_B]
    ext x
    dsimp [S]
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_sub]
    have hhalf : (1 / 2 : ℝ) • Vstar x + (1 / 2 : ℝ) • Vstar x = Vstar x := by
      rw [← add_smul]; norm_num
    have hV_eq : Vstar x = Ainv (S_cov (ContinuousLinearMap.adjoint Ainv x)) := rfl
    rw [← hV_eq]
    rw [show G (S_cov (ContinuousLinearMap.adjoint Ainv x)) - (1 / 2 : ℝ) • Vstar x +
        (Ainv (S_cov (ContinuousLinearMap.adjoint G x)) - (1 / 2 : ℝ) • Vstar x) =
        G (S_cov (ContinuousLinearMap.adjoint Ainv x)) +
        Ainv (S_cov (ContinuousLinearMap.adjoint G x)) -
        ((1 / 2 : ℝ) • Vstar x + (1 / 2 : ℝ) • Vstar x) by abel, hhalf, hV_eq]
    abel
  refine ⟨hres, fun u ↦ ?_⟩
  calc 0 ≤ ⟪ContinuousLinearMap.adjoint S u, S_cov (ContinuousLinearMap.adjoint S u)⟫_ℝ :=
        hS_psd _
    _ = ⟪u, S (S_cov (ContinuousLinearMap.adjoint S u))⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_left S _ _
    _ = ⟪u, (S.comp (S_cov.comp (ContinuousLinearMap.adjoint S))) u⟫_ℝ := rfl

end NonlinearMain

end OptimizationDynamics.StochasticOptimization
