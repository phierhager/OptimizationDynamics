/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Probability.MartingaleFreedman
import OptimizationDynamics.Probability.MartingaleVarianceCentralLimit

/-!
# Asymptotic normality for Robbins–Monro and Polyak–Ruppert averaging (`8.08`)

Central limit theorems for stochastic approximation and Polyak–Ruppert iterate averaging along
`x (k + 1) = x k - η k • (F (x k) + ξ k)` driven by bounded martingale difference noise `ξ`,
reusing `OptimizationDynamics.bounded_martingale_difference_central_limit_of_variance_average`:

1. **Robbins–Monro asymptotic normality (`robbins_monro_asymptotic_normality`)**:
   With gain `η k = (a * (k + γ))⁻¹` and locally smooth strongly monotone drift `f`
   (`(x - x*) * f x ≥ μ_f * (x - x*)^2` with `7 * a ≤ 8 * μ_f`,
   `|f x - a * (x - x*)| ≤ M * (x - x*)^2`),
   fourth-moment control `E[(x k - x*)^4] = O(k^{-4/3})` yields
   `√n * (x n - x*) →_d N(0, v / a^2)` (`[robbins1951]`, `[polyak1992]`).
2. **Linear Polyak–Ruppert averaging CLT (`polyak_ruppert_linear_asymptotic_normality`)**:
   For `η k = c_η / (k + γ)^α` (`0 < α < 1`) and `x (k + 1) = x k - η k * (a * (x k - x*) + ξ k)`,
   Abel summation eliminates the boundary and difference remainders in `L²`, giving
   `√n * ((1/n) ∑_{k<n} x k - x*) →_d N(0, v / a^2)` (`[polyak1992]`).
3. **Nonlinear Polyak–Ruppert averaging CLT (`polyak_ruppert_nonlinear_asymptotic_normality`)**:
   For `1/2 < α < 1` and nonlinear drift `|f x - a * (x - x*)| ≤ M * (x - x*)^2`,
   fourth-moment bounds `E[(x k - x*)^4] = O(k^{-2α})` make the Hessian remainder
   `O(n^{1/2 - α}) → 0` in `L²`, yielding `√n * ((1/n) ∑_{k<n} x k - x*) →_d N(0, v / a^2)`
   (`[polyak1992]`).
4. **Hilbert-space directional Polyak–Ruppert CLT (`polyak_ruppert_hilbert_directional_clt`)**:
   For strongly monotone linear operator `A` in a real Hilbert space `E` and adjoint test pair
   `⟪w, A v⟫ = ⟪u, v⟫`, `√n * ⟪u, x̄ n - x*⟫ →_d N(0, v)` (`[polyak1992]`).
-/

@[expose] public section

set_option linter.style.longFile 2500

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace OptimizationDynamics.StochasticOptimization

section Helpers

private lemma tendstoInDistribution_const_mul_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {v : ℝ≥0}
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

private lemma tendstoInMeasure_of_integral_sq_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ → Ω → ℝ}
    (_hR_m : ∀ n, AEStronglyMeasurable (R n) μ)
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
    have hm := (mul_le_mul_of_nonneg_left (measureReal_mono hset) hε2.le).trans hmarkov
    exact (le_div_iff₀' hε2).mpr hm
  have htop : Tendsto (fun n ↦ (∫ ω, (R n ω) ^ 2 ∂μ) / (ε ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_div] using htend.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun _ ↦ measureReal_nonneg) hle

private lemma l2_add_sqrt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  let A := Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ)
  let B := Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ)
  have hf_int : Integrable (fun ω ↦ (f ω) ^ 2) μ := hf.integrable_sq
  have hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ := hg.integrable_sq
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) μ := by
    refine (hf_int.add hg_int).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |f ω| * |g ω| ≤ f ω ^ 2 + g ω ^ 2
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  have hA_sq : A ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hB_sq : B ^ 2 = ∫ ω, (g ω) ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hcs : ∫ ω, f ω * g ω ∂μ ≤ A * B := by
    by_cases hA0 : A = 0
    · have hfz : ∫ ω, (f ω) ^ 2 ∂μ = 0 := by rw [← hA_sq, hA0, zero_pow two_ne_zero]
      have hfae : (fun ω ↦ (f ω) ^ 2) =ᵐ[μ] fun _ ↦ 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf_int).mp hfz
      have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hfae] with ω hω
        have : f ω = 0 := sq_eq_zero_iff.mp hω
        simp [this]
      rw [integral_congr_ae hfg0, integral_zero, hA0, zero_mul]
    · by_cases hB0 : B = 0
      · have hgz : ∫ ω, (g ω) ^ 2 ∂μ = 0 := by rw [← hB_sq, hB0, zero_pow two_ne_zero]
        have hgae : (fun ω ↦ (g ω) ^ 2) =ᵐ[μ] fun _ ↦ 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg_int).mp hgz
        have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[μ] fun _ ↦ 0 := by
          filter_upwards [hgae] with ω hω
          have : g ω = 0 := sq_eq_zero_iff.mp hω
          simp [this]
        rw [integral_congr_ae hfg0, integral_zero, hB0, mul_zero]
      · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hpt : ∀ ω, 2 * A * B * (f ω * g ω) ≤ B ^ 2 * (f ω) ^ 2 + A ^ 2 * (g ω) ^ 2 :=
          fun ω ↦ by nlinarith [sq_nonneg (B * f ω - A * g ω)]
        have hi1 : Integrable (fun ω ↦ B ^ 2 * (f ω) ^ 2) μ := hf_int.const_mul (B ^ 2)
        have hi2 : Integrable (fun ω ↦ A ^ 2 * (g ω) ^ 2) μ := hg_int.const_mul (A ^ 2)
        have hint := integral_mono (hfg_int.const_mul (2 * A * B)) (hi1.add hi2) hpt
        simp only [Pi.add_apply] at hint
        rw [integral_const_mul, integral_add hi1 hi2, integral_const_mul,
          integral_const_mul] at hint
        rw [← hA_sq, ← hB_sq] at hint
        nlinarith [mul_pos hAp hBp]
  have hsum_sq : ∫ ω, (f ω + g ω) ^ 2 ∂μ =
      ∫ ω, (f ω) ^ 2 ∂μ + 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, (g ω) ^ 2 ∂μ := by
    have heq : (fun ω ↦ (f ω + g ω) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 + 2 * (f ω * g ω)) + (g ω) ^ 2 := by
      ext ω; ring
    have h2 : Integrable (fun ω ↦ 2 * (f ω * g ω)) μ := hfg_int.const_mul 2
    have h12 : Integrable (fun ω ↦ (f ω) ^ 2 + 2 * (f ω * g ω)) μ := hf_int.add h2
    rw [heq, integral_add h12 hg_int, integral_add hf_int h2, integral_const_mul]
  rw [Real.sqrt_le_left (add_nonneg hA_nn hB_nn)]
  nlinarith [hsum_sq, hcs, hA_sq, hB_sq]

private lemma l2_sum_sqrt_le {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Real.sqrt (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ) ≤
      ∑ i ∈ s, Real.sqrt (∫ ω, (f i ω) ^ 2 ∂μ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha2 : MemLp (f a) 2 μ := hf a (mem_insert_self a s)
    have hs2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ :=
      memLp_finsetSum s fun i hi ↦ hf i (mem_insert_of_mem hi)
    simp_rw [sum_insert ha]
    exact (l2_add_sqrt_le ha2 hs2).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

private lemma sum_rpow_sub_one_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) ^ (p - 1) ≤ 1 + ((n : ℝ) + 1) ^ p / p := by
  cases n with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_add, Real.one_rpow]
    positivity
  | succ m =>
    rw [sum_range_succ']
    have h0 : (((0 : ℕ) : ℝ) + 1) ^ (p - 1) = 1 := by simp
    have h_mvt : ∀ k : ℕ,
        (((k + 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤
          (((k : ℝ) + 2) ^ p - ((k : ℝ) + 1) ^ p) / p := fun k ↦ by
      have ha : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hab : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
      have hdiff : ∀ x ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
          HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := fun x hx ↦
        Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha hx.1).ne')
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
        fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hab hcont fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx)
      have hsub : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
      rw [hsub, div_one] at hslope
      have hc_pos : 0 < c := lt_trans ha hc.1
      have hcr : ((k : ℝ) + 2) ^ (p - 1) ≤ c ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (sub_nonpos.mpr hp1)
      have heq : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [heq, le_div_iff₀ hp0, mul_comm, ← hslope]
      exact mul_le_mul_of_nonneg_left hcr hp0.le
    have hsum : ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤
        ∑ k ∈ range m, (((k : ℝ) + 2) ^ p - ((k : ℝ) + 1) ^ p) / p :=
      sum_le_sum fun k _ ↦ h_mvt k
    have htele : ∑ k ∈ range m, (((k : ℝ) + 2) ^ p - ((k : ℝ) + 1) ^ p) / p =
        (((m : ℝ) + 1) ^ p - 1) / p := by
      rw [← sum_div]
      congr 1
      have heq : (fun k : ℕ ↦ ((k : ℝ) + 2) ^ p - ((k : ℝ) + 1) ^ p) =
          fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 1) ^ p - ((k : ℝ) + 1) ^ p := by
        ext k; congr 2; push_cast; ring
      rw [heq, sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p) m]
      simp
    have hmon : ((m : ℝ) + 1) ^ p - 1 ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ p := by
      have hm1 : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith
      have hr := Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm1 hp0.le
      linarith
    rw [h0]
    linarith [hsum, htele, div_le_div_of_nonneg_right hmon hp0.le]

private lemma rpow_diff_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 1 ≤ γ) (k : ℕ) :
    ((k : ℝ) + 1 + γ) ^ α - ((k : ℝ) + γ) ^ α ≤ α * ((k : ℝ) + γ) ^ (α - 1) := by
  have ha : (0 : ℝ) < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hab : (k : ℝ) + γ < (k : ℝ) + 1 + γ := by linarith
  have hdiff : ∀ x ∈ Set.Icc ((k : ℝ) + γ) ((k : ℝ) + 1 + γ),
      HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha hx.1).ne')
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc ((k : ℝ) + γ) ((k : ℝ) + 1 + γ)) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
    (fun t : ℝ ↦ α * t ^ (α - 1)) hab hcont fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx)
  have hsub : ((k : ℝ) + 1 + γ) - ((k : ℝ) + γ) = 1 := by ring
  rw [hsub, div_one] at hslope
  rw [← hslope]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ha hc.1.le (sub_nonpos.mpr hα1)) hα0.le

private lemma abel_summation_identity (u η : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (u k - u (k + 1)) / η k =
      u 0 / η 0 - u (n + 1) / η n +
        ∑ k ∈ range n, (1 / η (k + 1) - 1 / η k) * u (k + 1) := by
  induction n with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

private lemma martingale_diff_sum_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} (hd_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_zero : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) {C : ℝ} (hC_nn : 0 ≤ C)
    (hd_bd : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ C) :
    ∀ n, Integrable (fun ω ↦ (∑ k ∈ range n, d k ω) ^ 2) μ ∧
      ∫ ω, (∑ k ∈ range n, d k ω) ^ 2 ∂μ ≤ (n : ℝ) * C ^ 2 := by
  have hd_lp : ∀ k, MemLp (d k) 2 μ := fun k ↦
    (memLp_const C).of_le ((hd_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hd_bd k] with ω hω
      simpa only [Real.norm_of_nonneg hC_nn] using hω)
  intro n
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, zero_pow two_ne_zero, Nat.cast_zero, zero_mul]
    exact ⟨integrable_zero _ _ _, by simp⟩
  | succ m ih =>
    rcases ih with ⟨ih_int, ih_bd⟩
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ range m, d k ω
    have hS_m : StronglyMeasurable[ℱ m] S :=
      (range m).stronglyMeasurable_fun_sum fun k hk ↦ (hd_m k).mono (ℱ.mono (mem_range.mp hk))
    have hS_lp : MemLp S 2 μ :=
      memLp_finsetSum (range m) fun k _ ↦ hd_lp k
    have hSd_int : Integrable (fun ω ↦ S ω * d m ω) μ := by
      refine (ih_int.add (hd_lp m).integrable_sq).mono'
        ((hS_m.mono (ℱ.le m)).aestronglyMeasurable.mul (hd_lp m).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      change |S ω| * |d m ω| ≤ S ω ^ 2 + d m ω ^ 2
      nlinarith [sq_nonneg (|S ω| - |d m ω|), sq_abs (S ω), sq_abs (d m ω)]
    have hSd_zero : ∫ ω, S ω * d m ω ∂μ = 0 := by
      have hce :=
        condExp_mul_of_stronglyMeasurable_left hS_m hSd_int ((hd_lp m).integrable one_le_two)
      have hce0 : μ[fun ω ↦ S ω * d m ω | ℱ m] =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hce, hd_zero m] with ω hω h0
        change μ[fun ω' ↦ S ω' * d m ω' | ℱ m] ω = S ω * μ[d m | ℱ m] ω at hω
        change μ[d m | ℱ m] ω = 0 at h0
        rw [hω, h0, mul_zero]
      rw [← integral_condExp (ℱ.le m), integral_congr_ae hce0, integral_zero]
    have hdm_sq : ∫ ω, (d m ω) ^ 2 ∂μ ≤ C ^ 2 := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (d m ω))
        (integrable_const (C ^ 2)) ?_).trans (by simp)
      filter_upwards [hd_bd m] with ω hω
      rw [Real.norm_eq_abs] at hω
      calc d m ω ^ 2 = |d m ω| ^ 2 := (sq_abs (d m ω)).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
    have heq : (fun ω ↦ (∑ k ∈ range (m + 1), d k ω) ^ 2) =
        fun ω ↦ ((S ω) ^ 2 + 2 * (S ω * d m ω)) + (d m ω) ^ 2 := by
      ext ω; simp only [S, sum_range_succ]; ring
    have h2Sd : Integrable (fun ω ↦ 2 * (S ω * d m ω)) μ := hSd_int.const_mul 2
    have hS2 : Integrable (fun ω ↦ S ω ^ 2) μ := ih_int
    have hS2d : Integrable (fun ω ↦ S ω ^ 2 + 2 * (S ω * d m ω)) μ := hS2.add h2Sd
    have hint : Integrable (fun ω ↦ (∑ k ∈ range (m + 1), d k ω) ^ 2) μ := by
      rw [heq]; exact hS2d.add (hd_lp m).integrable_sq
    refine ⟨hint, ?_⟩
    rw [heq, integral_add hS2d (hd_lp m).integrable_sq, integral_add hS2 h2Sd,
      integral_const_mul, hSd_zero]
    push_cast
    linarith [ih_bd, hdm_sq]

private lemma rpow43_step_le {γ C_n : ℝ} (hγ : 4 ≤ γ) (hCn : 0 ≤ C_n)
    {s : ℕ → ℝ} (hs_nn : ∀ k, 0 ≤ s k) (K₀ : ℕ)
    (hstep : ∀ k ≥ K₀, s (k + 1) ≤
      (1 - 7 / (4 * ((k : ℝ) + γ))) * s k + C_n / ((k : ℝ) + γ) ^ (7 / 3 : ℝ)) :
    ∃ M ≥ 0, ∀ n, s n ≤ M / ((n : ℝ) + γ) ^ (4 / 3 : ℝ) := by
  let M₀ : ℝ := (range (K₀ + 1)).sup' nonempty_range_add_one
    (fun k ↦ ((k : ℝ) + γ) ^ (4 / 3 : ℝ) * s k)
  let M : ℝ := max M₀ (8 * C_n)
  have hM_nn : 0 ≤ M := (mul_nonneg (by norm_num) hCn).trans (le_max_right _ _)
  have hγ_pos : 0 < γ := by linarith
  have hZ : ∀ n : ℕ, ((n : ℝ) + γ) ^ (4 / 3 : ℝ) * s n ≤ M := by
    intro n
    induction n with
    | zero =>
      exact (Finset.le_sup' (s := range (K₀ + 1)) (fun k ↦ ((k : ℝ) + γ) ^ (4 / 3 : ℝ) * s k)
        (mem_range.mpr (Nat.zero_lt_succ K₀))).trans (le_max_left _ _)
    | succ k ih =>
      by_cases hk : k + 1 ≤ K₀
      · exact (Finset.le_sup' (s := range (K₀ + 1)) (fun m ↦ ((m : ℝ) + γ) ^ (4 / 3 : ℝ) * s m)
          (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
      · have hk_ge : K₀ ≤ k := by omega
        let t : ℝ := (k : ℝ) + γ
        have ht4 : 4 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have ht0 : 0 < t := by linarith
        have htr : 0 < t ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
        have hx_nn : 0 ≤ 1 / t := by positivity
        have hx_le : 1 / t ≤ 1 / 2 := by rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith
        have hpoly : (1 + 1 / t) ^ (4 : ℕ) ≤ (1 + 3 / (2 * t)) ^ (3 : ℕ) := by
          have hx3 : (1 / t) ^ 3 ≤ (1 / 2) ^ 2 * (1 / t) := by
            nlinarith [sq_nonneg (1 / t)]
          have hx4 : (1 / t) ^ 4 ≤ (1 / 2) ^ 3 * (1 / t) := by
            nlinarith [sq_nonneg (1 / t)]
          have heq3 : (1 + 3 / (2 * t)) ^ 3 =
              1 + 9 / 2 * (1 / t) + 27 / 4 * (1 / t) ^ 2 + 27 / 8 * (1 / t) ^ 3 := by
            field_simp; ring
          have heq4 : (1 + 1 / t) ^ 4 =
              1 + 4 * (1 / t) + 6 * (1 / t) ^ 2 + 4 * (1 / t) ^ 3 + (1 / t) ^ 4 := by ring
          rw [heq3, heq4]
          nlinarith [sq_nonneg (1 / t)]
        have hratio_le : ((t + 1) / t) ^ (4 / 3 : ℝ) ≤ 1 + 3 / (2 * t) := by
          have h13 := Real.rpow_le_rpow (pow_nonneg (by positivity) 4) hpoly
            (by norm_num : 0 ≤ (1 / 3 : ℝ))
          rw [← Real.rpow_natCast (1 + 1 / t) 4, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (1 + 3 / (2 * t)) 3, ← Real.rpow_mul (by positivity)] at h13
          norm_num at h13
          rw [show (t + 1) / t = 1 + 1 / t by field_simp]
          simpa only [one_div] using h13
        have hcoef : ((t + 1) / t) ^ (4 / 3 : ℝ) * (1 - 7 / (4 * t)) ≤ 1 - 1 / (4 * t) := by
          have hnn : 0 ≤ 1 - 7 / (4 * t) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
          have hprod : (1 + 3 / (2 * t)) * (1 - 7 / (4 * t)) ≤ 1 - 1 / (4 * t) := by
            rw [show (1 + 3 / (2 * t)) * (1 - 7 / (4 * t)) =
              (1 - 1 / (4 * t)) - 21 / (8 * t ^ 2) by field_simp; ring]
            exact sub_le_self _ (by positivity)
          exact (mul_le_mul_of_nonneg_right hratio_le hnn).trans hprod
        have hratio_2 : ((t + 1) / t) ^ (4 / 3 : ℝ) ≤ 2 := by
          have : 3 / (2 * t) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith [hratio_le]
        have hpow_73 :
            (t + 1) ^ (4 / 3 : ℝ) / t ^ (7 / 3 : ℝ) = ((t + 1) / t) ^ (4 / 3 : ℝ) / t := by
          have h73 : t ^ (7 / 3 : ℝ) = t ^ (4 / 3 : ℝ) * t := by
            conv_rhs => enter [2]; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht0]; norm_num
          rw [h73, Real.div_rpow (by linarith) ht0.le]; field_simp
        have ht1_eq : ((k + 1 : ℕ) : ℝ) + γ = t + 1 := by dsimp [t]; push_cast; ring
        have hst := mul_le_mul_of_nonneg_left (hstep k hk_ge)
          (Real.rpow_nonneg (by linarith : 0 ≤ t + 1) (4 / 3 : ℝ))
        have hterm1 : (t + 1) ^ (4 / 3 : ℝ) * ((1 - 7 / (4 * t)) * s k) ≤
            (1 - 1 / (4 * t)) * (t ^ (4 / 3 : ℝ) * s k) := by
          have heq : (t + 1) ^ (4 / 3 : ℝ) = ((t + 1) / t) ^ (4 / 3 : ℝ) * t ^ (4 / 3 : ℝ) := by
            rw [Real.div_rpow (by linarith) ht0.le, div_mul_cancel₀ _ htr.ne']
          calc (t + 1) ^ (4 / 3 : ℝ) * ((1 - 7 / (4 * t)) * s k)
              = (((t + 1) / t) ^ (4 / 3 : ℝ) * (1 - 7 / (4 * t))) * (t ^ (4 / 3 : ℝ) * s k) := by
                rw [heq]; ring
            _ ≤ (1 - 1 / (4 * t)) * (t ^ (4 / 3 : ℝ) * s k) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg htr.le (hs_nn k))
        have hterm2 : (t + 1) ^ (4 / 3 : ℝ) * (C_n / t ^ (7 / 3 : ℝ)) ≤ 2 * C_n / t := by
          rw [show (t + 1) ^ (4 / 3 : ℝ) * (C_n / t ^ (7 / 3 : ℝ)) =
            ((t + 1) ^ (4 / 3 : ℝ) / t ^ (7 / 3 : ℝ)) * C_n by ring, hpow_73, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hratio_2 hCn) ht0.le
        have h14_nn : 0 ≤ 1 - 1 / (4 * t) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
        have h8Cn : 8 * C_n ≤ M := le_max_right _ _
        rw [ht1_eq]
        calc (t + 1) ^ (4 / 3 : ℝ) * s (k + 1)
            ≤ (1 - 1 / (4 * t)) * (t ^ (4 / 3 : ℝ) * s k) + 2 * C_n / t := by
              change (t + 1) ^ (4 / 3 : ℝ) * s (k + 1) ≤ _ at hst
              linarith [hst, hterm1, hterm2]
          _ ≤ (1 - 1 / (4 * t)) * M + M / (4 * t) := by
              refine add_le_add (mul_le_mul_of_nonneg_left ih h14_nn) ?_
              rw [show 2 * C_n / t = (8 * C_n) / (4 * t) by field_simp; ring]
              exact div_le_div_of_nonneg_right h8Cn (by linarith)
          _ = M := by field_simp; ring
  refine ⟨M, hM_nn, fun n ↦ ?_⟩
  have htr : 0 < ((n : ℝ) + γ) ^ (4 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  exact (le_div_iff₀' htr).mpr (hZ n)

private lemma sa_rpow_moment_bound {q α γ c_dec C_dec : ℝ}
    (hq : 0 < q) (hα0 : 0 < α) (hα1 : α < 1) (hγ : 1 ≤ γ)
    (hc : 0 < c_dec) (hCn : 0 ≤ C_dec) {s : ℕ → ℝ} (hs_nn : ∀ k, 0 ≤ s k) (K₀ : ℕ)
    (hstep : ∀ k ≥ K₀, s (k + 1) ≤
      (1 - c_dec / ((k : ℝ) + γ) ^ α) * s k + C_dec / ((k : ℝ) + γ) ^ (q + α)) :
    ∃ M ≥ 0, ∀ n, s n ≤ M / ((n : ℝ) + γ) ^ q := by
  let D : ℝ := q * max 1 ((2 : ℝ) ^ (q - 1))
  have hD_pos : 0 < D := mul_pos hq (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htend1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop h1α).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_a : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_t : Tendsto (fun k : ℕ ↦ (k : ℝ) + γ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htend1.eventually_ge_atTop (2 * D / c_dec))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (htend_t.eventually_ge_atTop D)
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp (htend_a.eventually_ge_atTop c_dec)
  let K : ℕ := max K₀ (max K₁ (max K₂ K₃))
  let M₀ : ℝ := (range (K + 1)).sup' nonempty_range_add_one
    (fun k ↦ ((k : ℝ) + γ) ^ q * s k)
  let M : ℝ := max M₀ (4 * C_dec / c_dec)
  have hM_nn : 0 ≤ M := (by positivity : 0 ≤ 4 * C_dec / c_dec).trans (le_max_right _ _)
  have hZ : ∀ n : ℕ, ((n : ℝ) + γ) ^ q * s n ≤ M := by
    intro n
    induction n with
    | zero =>
      exact (Finset.le_sup' (s := range (K + 1)) (fun k ↦ ((k : ℝ) + γ) ^ q * s k)
        (mem_range.mpr (Nat.zero_lt_succ K))).trans (le_max_left _ _)
    | succ k ih =>
      by_cases hk : k + 1 ≤ K
      · exact (Finset.le_sup' (s := range (K + 1)) (fun m ↦ ((m : ℝ) + γ) ^ q * s m)
          (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
      · have hk_not : ¬ k + 1 ≤ K := hk
        have hK_lt : K < k + 1 := Nat.lt_of_not_le hk_not
        have hk_K : K ≤ k := Nat.le_of_lt_succ hK_lt
        have hk_K₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk_K
        have hk_K₁ : K₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_K)
        have hk_K₂ : K₂ ≤ k := le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_K))
        have hk_K₃ : K₃ ≤ k := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_K))
        let t : ℝ := (k : ℝ) + γ
        have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have ht0 : 0 < t := by linarith
        have hta : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
        have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht0 q
        have hD_t : D ≤ t := hK₂ k hk_K₂
        have hca_le1 : c_dec / t ^ α ≤ 1 := (div_le_one hta).mpr (hK₃ k hk_K₃)
        have hmvt : ((t + 1) / t) ^ q - 1 ≤ D / t := by
          have ha1 : (1 : ℝ) < 1 + 1 / t := by linarith [div_pos zero_lt_one ht0]
          have hdiff : ∀ x ∈ Set.Icc (1 : ℝ) (1 + 1 / t),
              HasDerivAt (fun r : ℝ ↦ r ^ q) (q * x ^ (q - 1)) x := fun x hx ↦
            Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne')
          have hcont : ContinuousOn (fun r : ℝ ↦ r ^ q) (Set.Icc (1 : ℝ) (1 + 1 / t)) :=
            fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ q)
            (fun r : ℝ ↦ q * r ^ (q - 1)) ha1 hcont fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx)
          have hsub : (1 + 1 / t) - 1 = 1 / t := by ring
          rw [hsub, Real.one_rpow, eq_div_iff (one_div_ne_zero ht0.ne')] at hslope
          have hc1 : 1 ≤ c := hc.1.le
          have hc2 : c ≤ 2 := hc.2.le.trans (by linarith [(div_le_one ht0).mpr ht1])
          have hcr : c ^ (q - 1) ≤ max 1 ((2 : ℝ) ^ (q - 1)) := by
            by_cases hq1 : q ≤ 1
            · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hc1 (sub_nonpos.mpr hq1)).trans
                (by rw [Real.one_rpow]; exact le_max_left _ _)
            · exact (Real.rpow_le_rpow (by linarith) hc2 (sub_nonneg.mpr (le_of_not_ge hq1))).trans
                (le_max_right _ _)
          rw [show (t + 1) / t = 1 + 1 / t by field_simp, ← hslope]
          calc q * c ^ (q - 1) * (1 / t)
              ≤ D * (1 / t) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcr hq.le) (by positivity)
            _ = D / t := by ring
        have hratio_2 : ((t + 1) / t) ^ q ≤ 2 := by
          have : D / t ≤ 1 := (div_le_one ht0).mpr hD_t
          linarith [hmvt]
        have hDt_le : D / t ≤ (c_dec / 2) / t ^ α := by
          have h1a := hK₁ k hk_K₁
          change 2 * D / c_dec ≤ t ^ (1 - α) at h1a
          have hmul : 2 * D ≤ c_dec * t ^ (1 - α) := by
            linarith [(div_le_iff₀ hc).mp h1a]
          rw [div_le_div_iff₀ ht0 hta]
          have hsub : t ^ (1 - α) * t ^ α = t := by
            rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
          have heq : t * (c_dec / 2) = (c_dec * t ^ (1 - α)) * t ^ α / 2 := by
            calc t * (c_dec / 2) = (t ^ (1 - α) * t ^ α) * (c_dec / 2) := by rw [hsub]
              _ = (c_dec * t ^ (1 - α)) * t ^ α / 2 := by ring
          rw [mul_comm (c_dec / 2) t, heq, le_div_iff₀ (by norm_num)]
          exact (mul_le_mul_of_nonneg_right hmul hta.le).trans_eq' (by ring)
        have hcoef : ((t + 1) / t) ^ q * (1 - c_dec / t ^ α) ≤ 1 - (c_dec / 2) / t ^ α := by
          have hnn : 0 ≤ 1 - c_dec / t ^ α := sub_nonneg.mpr hca_le1
          have h1 : ((t + 1) / t) ^ q ≤ 1 + (c_dec / 2) / t ^ α := by linarith [hmvt, hDt_le]
          have h2 : (1 + (c_dec / 2) / t ^ α) * (1 - c_dec / t ^ α) ≤ 1 - (c_dec / 2) / t ^ α := by
            rw [show (1 + (c_dec / 2) / t ^ α) * (1 - c_dec / t ^ α) =
              (1 - (c_dec / 2) / t ^ α) - (c_dec ^ 2 / 2) / (t ^ α) ^ 2 by ring]
            exact sub_le_self _ (by positivity)
          exact (mul_le_mul_of_nonneg_right h1 hnn).trans h2
        have hpow_qa : (t + 1) ^ q / t ^ (q + α) = ((t + 1) / t) ^ q / t ^ α := by
          rw [Real.rpow_add ht0, Real.div_rpow (by linarith) ht0.le]; field_simp
        have hst := mul_le_mul_of_nonneg_left (hstep k hk_K₀)
          (Real.rpow_nonneg (by linarith : 0 ≤ t + 1) q)
        have hterm1 : (t + 1) ^ q * ((1 - c_dec / t ^ α) * s k) ≤
            (1 - (c_dec / 2) / t ^ α) * (t ^ q * s k) := by
          have heq : (t + 1) ^ q = ((t + 1) / t) ^ q * t ^ q := by
            rw [Real.div_rpow (by linarith) ht0.le, div_mul_cancel₀ _ htq.ne']
          calc (t + 1) ^ q * ((1 - c_dec / t ^ α) * s k)
              = (((t + 1) / t) ^ q * (1 - c_dec / t ^ α)) * (t ^ q * s k) := by rw [heq]; ring
            _ ≤ (1 - (c_dec / 2) / t ^ α) * (t ^ q * s k) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg htq.le (hs_nn k))
        have hterm2 : (t + 1) ^ q * (C_dec / t ^ (q + α)) ≤ 2 * C_dec / t ^ α := by
          rw [show (t + 1) ^ q * (C_dec / t ^ (q + α)) =
            ((t + 1) ^ q / t ^ (q + α)) * C_dec by ring, hpow_qa, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hratio_2 hCn) hta.le
        have hca2_nn : 0 ≤ 1 - (c_dec / 2) / t ^ α := by
          rw [sub_nonneg, div_le_one hta]
          have : c_dec / 2 ≤ c_dec := by linarith
          exact this.trans ((div_le_one hta).mp hca_le1)
        have ht1_eq : ((k + 1 : ℕ) : ℝ) + γ = t + 1 := by dsimp [t]; push_cast; ring
        have h4C : 4 * C_dec / c_dec ≤ M := le_max_right _ _
        rw [ht1_eq]
        calc (t + 1) ^ q * s (k + 1)
            ≤ (1 - (c_dec / 2) / t ^ α) * (t ^ q * s k) + 2 * C_dec / t ^ α := by
              rw [mul_add] at hst
              exact hst.trans (add_le_add hterm1 hterm2)
          _ ≤ (1 - (c_dec / 2) / t ^ α) * M + ((c_dec / 2) / t ^ α) * M := by
              refine add_le_add (mul_le_mul_of_nonneg_left ih hca2_nn) ?_
              rw [show (c_dec / 2) / t ^ α * M = (c_dec * M / 2) / t ^ α by ring]
              refine div_le_div_of_nonneg_right ?_ hta.le
              have hmulc := mul_le_mul_of_nonneg_left h4C hc.le
              rw [mul_div_cancel₀ _ hc.ne'] at hmulc
              linarith
          _ = M := by ring
  refine ⟨M, hM_nn, fun n ↦ ?_⟩
  have htq : 0 < ((n : ℝ) + γ) ^ q :=
    Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) q
  exact (le_div_iff₀' htq).mpr (hZ n)

private lemma scalar_sgd_regularity_memLp4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : ℝ → ℝ} (hf_cont : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x, ‖f x‖ ≤ L * ‖x‖)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    {C : ℝ} (hC : 0 ≤ C) (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C) :
    let x := robbinsMonro f η ξ (fun _ ↦ x₀)
    (∀ n, StronglyMeasurable[ℱ n] (x n)) ∧ (∀ n, MemLp (x n) 4 μ) := by
  let x := robbinsMonro f η ξ (fun _ ↦ x₀)
  have hmain : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧ MemLp (x n) 4 μ := by
    intro n
    induction n with
    | zero =>
      simp only [x, robbinsMonro_zero]
      exact ⟨stronglyMeasurable_const, memLp_const x₀⟩
    | succ k ih =>
      rcases ih with ⟨hx_m, hx_lp⟩
      have hfm : StronglyMeasurable[ℱ k] (fun ω ↦ f (x k ω)) :=
        hf_cont.comp_stronglyMeasurable hx_m
      have hstep : x (k + 1) = fun ω ↦ x k ω - η k * (f (x k ω) + ξ k ω) := by
        ext ω; simp only [x, robbinsMonro_succ, smul_eq_mul]
      have hsm_next : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        rw [hstep]
        exact (hx_m.mono (ℱ.mono (Nat.le_succ k))).sub
          (((hfm.mono (ℱ.mono (Nat.le_succ k))).add (hξ_m k)).const_mul (η k))
      have hf_lp : MemLp (fun ω ↦ f (x k ω)) 4 μ := by
        refine (hx_lp.norm.const_mul L).of_le
          (hfm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]
        exact hf_lip (x k ω)
      have hξ_lp : MemLp (ξ k) 4 μ :=
        (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
          filter_upwards [hξ_bd k] with ω hω
          simpa only [Real.norm_of_nonneg hC] using hω)
      refine ⟨hsm_next, ?_⟩
      rw [hstep]
      exact hx_lp.sub ((hf_lp.add hξ_lp).const_mul (η k))
  exact ⟨fun n ↦ (hmain n).1, fun n ↦ (hmain n).2⟩

private lemma scalar_sgd_step_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : ℝ → ℝ} (hf_cont : Continuous f) {μ_f L C : ℝ} (hμ_f : 0 < μ_f) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hf_mono : ∀ x, μ_f * x ^ 2 ≤ x * f x)
    (hf_lip : ∀ x, |f x| ≤ L * |x|)
    (η : ℕ → ℝ) (hη_nn : ∀ k, 0 ≤ η k) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C) :
    let x := robbinsMonro f η ξ (fun _ ↦ x₀)
    (∀ k, Integrable (fun ω ↦ x k ω ^ 2) μ ∧ Integrable (fun ω ↦ x k ω ^ 4) μ) ∧
    (∀ k, ∫ ω, x (k + 1) ω ^ 2 ∂μ ≤
      (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * ∫ ω, x k ω ^ 2 ∂μ + η k ^ 2 * C ^ 2) ∧
    (∀ k, 8 * L ^ 2 * η k ≤ μ_f → 8 * μ_f * η k ≤ 1 →
      ∫ ω, x (k + 1) ω ^ 4 ∂μ ≤ (1 - 2 * μ_f * η k) * ∫ ω, x k ω ^ 4 ∂μ +
        (33 * C ^ 4 / μ_f) * η k ^ 3) := by
  let x := robbinsMonro f η ξ (fun _ ↦ x₀)
  obtain ⟨hx_sm, hx_lp4⟩ := scalar_sgd_regularity_memLp4 hf_cont hL
    (fun z ↦ by simpa only [Real.norm_eq_abs] using hf_lip z) η ξ x₀ hξ_m hC hξ_bd
  have hx_lp2 : ∀ k, MemLp (x k) 2 μ := fun k ↦ (hx_lp4 k).mono_exponent (by norm_num)
  have hint_sq : ∀ k, Integrable (fun ω ↦ x k ω ^ 2) μ := fun k ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using (hx_lp2 k).integrable_sq
  have hint_4 : ∀ k, Integrable (fun ω ↦ x k ω ^ 4) μ := fun k ↦ by
    have hpow := (hx_lp4 k).integrable_norm_rpow'
    refine hpow.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change |x k ω| ^ (4 : ℕ) = x k ω ^ 4
    rw [show |x k ω| ^ 4 = (|x k ω| ^ 2) ^ 2 by ring, sq_abs]; ring
  have h_quad : ∀ k, ∫ ω, x (k + 1) ω ^ 2 ∂μ ≤
      (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * ∫ ω, x k ω ^ 2 ∂μ + η k ^ 2 * C ^ 2 := fun k ↦ by
    let A : Ω → ℝ := fun ω ↦ x k ω - η k * f (x k ω)
    have hA_sm : StronglyMeasurable[ℱ k] A :=
      (hx_sm k).sub ((hf_cont.comp_stronglyMeasurable (hx_sm k)).const_mul (η k))
    have hA_lp : MemLp A 2 μ := by
      have hfm : MemLp (fun ω ↦ f (x k ω)) 2 μ :=
        ((hx_lp2 k).norm.const_mul L).of_le
          ((hf_cont.comp_stronglyMeasurable (hx_sm k)).mono (ℱ.le k)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _)), Real.norm_eq_abs]
            exact hf_lip (x k ω))
      exact (hx_lp2 k).sub (hfm.const_mul (η k))
    have hξ_lp : MemLp (ξ k) 2 μ :=
      (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
        filter_upwards [hξ_bd k] with ω hω; simpa only [Real.norm_of_nonneg hC] using hω)
    have hAξ_int : Integrable (fun ω ↦ A ω * ξ k ω) μ := by
      refine (hA_lp.integrable_sq.add hξ_lp.integrable_sq).mono'
        ((hA_sm.mono (ℱ.le k)).aestronglyMeasurable.mul hξ_lp.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      change |A ω| * |ξ k ω| ≤ A ω ^ 2 + ξ k ω ^ 2
      nlinarith [sq_nonneg (|A ω| - |ξ k ω|), sq_abs (A ω), sq_abs (ξ k ω)]
    have hAξ_zero : ∫ ω, A ω * ξ k ω ∂μ = 0 := by
      have hce := condExp_mul_of_stronglyMeasurable_left hA_sm hAξ_int (hξ_lp.integrable one_le_two)
      have hce0 : μ[fun ω ↦ A ω * ξ k ω | ℱ k] =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hce, hξ_zero k] with ω hω h0
        change μ[fun ω' ↦ A ω' * ξ k ω' | ℱ k] ω = A ω * μ[ξ k | ℱ k] ω at hω
        change μ[ξ k | ℱ k] ω = 0 at h0
        rw [hω, h0, mul_zero]
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce0, integral_zero]
    have hpt : ∀ᵐ ω ∂μ, x (k + 1) ω ^ 2 ≤
        (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * x k ω ^ 2 - 2 * η k * (A ω * ξ k ω) +
          η k ^ 2 * C ^ 2 := by
      filter_upwards [hξ_bd k] with ω hω
      rw [Real.norm_eq_abs] at hω
      have hξ2 : ξ k ω ^ 2 ≤ C ^ 2 :=
        (sq_abs (ξ k ω)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hω 2
      have hx1 : x (k + 1) ω = A ω - η k * ξ k ω := by
        dsimp [x, A]; rw [robbinsMonro_succ, smul_eq_mul]; ring
      have hf2 : f (x k ω) ^ 2 ≤ L ^ 2 * x k ω ^ 2 := by
        calc f (x k ω) ^ 2 = |f (x k ω)| ^ 2 := (sq_abs _).symm
          _ ≤ (L * |x k ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_lip (x k ω)) 2
          _ = L ^ 2 * x k ω ^ 2 := by rw [mul_pow, sq_abs]
      have hA2 : A ω ^ 2 ≤ (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * x k ω ^ 2 := by
        have hm := hf_mono (x k ω)
        dsimp [A]
        nlinarith [hη_nn k, sq_nonneg (η k)]
      rw [hx1]
      nlinarith [sq_nonneg (η k)]
    have hi1 : Integrable (fun ω ↦ (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * x k ω ^ 2) μ :=
      (hint_sq k).const_mul _
    have hi2 : Integrable (fun ω ↦ 2 * η k * (A ω * ξ k ω)) μ := hAξ_int.const_mul (2 * η k)
    have hi12 : Integrable (fun ω ↦
        (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * x k ω ^ 2 - 2 * η k * (A ω * ξ k ω)) μ :=
      (hi1.sub hi2).congr (ae_of_all _ fun _ ↦ rfl)
    have hi_rhs : Integrable (fun ω ↦
        (1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2) * x k ω ^ 2 - 2 * η k * (A ω * ξ k ω) +
          η k ^ 2 * C ^ 2) μ :=
      hi12.add (integrable_const _)
    have hint := integral_mono_ae (hint_sq (k + 1)) hi_rhs hpt
    rw [integral_add hi12 (integrable_const _), integral_sub hi1 hi2, integral_const_mul,
      integral_const_mul, hAξ_zero, mul_zero, sub_zero, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
    exact hint
  have h_four : ∀ k, 8 * L ^ 2 * η k ≤ μ_f → 8 * μ_f * η k ≤ 1 →
      ∫ ω, x (k + 1) ω ^ 4 ∂μ ≤ (1 - 2 * μ_f * η k) * ∫ ω, x k ω ^ 4 ∂μ +
        (33 * C ^ 4 / μ_f) * η k ^ 3 := fun k hηL hημ ↦ by
    let A : Ω → ℝ := fun ω ↦ x k ω - η k * f (x k ω)
    have hA_sm : StronglyMeasurable[ℱ k] A :=
      (hx_sm k).sub ((hf_cont.comp_stronglyMeasurable (hx_sm k)).const_mul (η k))
    have hA_lp4 : MemLp A 4 μ := by
      have hfm : MemLp (fun ω ↦ f (x k ω)) 4 μ :=
        ((hx_lp4 k).norm.const_mul L).of_le
          ((hf_cont.comp_stronglyMeasurable (hx_sm k)).mono (ℱ.le k)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _)), Real.norm_eq_abs]
            exact hf_lip (x k ω))
      exact (hx_lp4 k).sub (hfm.const_mul (η k))
    have hA4_int : Integrable (fun ω ↦ A ω ^ 4) μ := by
      have hpow := hA_lp4.integrable_norm_rpow'
      refine hpow.congr (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show |A ω| ^ 4 = (|A ω| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hξ_int : Integrable (ξ k) μ :=
      ((memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
        filter_upwards [hξ_bd k] with ω hω
        simpa only [Real.norm_of_nonneg hC] using hω)).integrable one_le_two
    have hA3ξ_int : Integrable (fun ω ↦ A ω ^ 3 * ξ k ω) μ := by
      refine ((hA4_int.add (integrable_const (1 : ℝ))).const_mul C).mono'
        (((hA_sm.pow 3).mono (ℱ.le k)).aestronglyMeasurable.mul
          ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable) ?_
      filter_upwards [hξ_bd k] with ω hω
      rw [Real.norm_eq_abs] at hω
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have ha3 : |A ω| ^ 3 ≤ A ω ^ 4 + 1 := by
        have h1 : |A ω| ^ 3 ≤ |A ω| ^ 4 + 1 := by
          by_cases h : |A ω| ≤ 1
          · exact (pow_le_one₀ (abs_nonneg _) h).trans
              (by linarith [pow_nonneg (abs_nonneg (A ω)) 4])
          · have hgt : 1 ≤ |A ω| := le_of_not_ge h
            have := mul_le_mul_of_nonneg_left hgt (pow_nonneg (abs_nonneg (A ω)) 3)
            linarith [show |A ω| ^ 3 * |A ω| = |A ω| ^ 4 by ring]
        rwa [show |A ω| ^ 4 = A ω ^ 4 by
          rw [show |A ω| ^ 4 = (|A ω| ^ 2) ^ 2 by ring, sq_abs]; ring] at h1
      calc |A ω| ^ 3 * |ξ k ω|
          ≤ (A ω ^ 4 + 1) * C := mul_le_mul ha3 hω (abs_nonneg _) (by positivity)
        _ = C * (A ω ^ 4 + 1) := by ring
    have hA3ξ_zero : ∫ ω, A ω ^ 3 * ξ k ω ∂μ = 0 := by
      have hce := condExp_mul_of_stronglyMeasurable_left (hA_sm.pow 3) hA3ξ_int hξ_int
      have hce0 : μ[fun ω ↦ A ω ^ 3 * ξ k ω | ℱ k] =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hce, hξ_zero k] with ω hω h0
        change μ[fun ω' ↦ A ω' ^ 3 * ξ k ω' | ℱ k] ω = A ω ^ 3 * μ[ξ k | ℱ k] ω at hω
        change μ[ξ k | ℱ k] ω = 0 at h0
        rw [hω, h0, mul_zero]
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce0, integral_zero]
    have hpt : ∀ᵐ ω ∂μ, x (k + 1) ω ^ 4 ≤
        (1 - 2 * μ_f * η k) * x k ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω) +
          (33 * C ^ 4 / μ_f) * η k ^ 3 := by
      filter_upwards [hξ_bd k] with ω hω
      rw [Real.norm_eq_abs] at hω
      have hξ2 : ξ k ω ^ 2 ≤ C ^ 2 :=
        (sq_abs (ξ k ω)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hω 2
      have hξ4 : ξ k ω ^ 4 ≤ C ^ 4 := by
        calc ξ k ω ^ 4 = (ξ k ω ^ 2) ^ 2 := by ring
          _ ≤ (C ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hξ2 2
          _ = C ^ 4 := by ring
      have hx1 : x (k + 1) ω = A ω - η k * ξ k ω := by
        dsimp [x, A]; rw [robbinsMonro_succ, smul_eq_mul]; ring
      have hf2 : f (x k ω) ^ 2 ≤ L ^ 2 * x k ω ^ 2 := by
        calc f (x k ω) ^ 2 = |f (x k ω)| ^ 2 := (sq_abs _).symm
          _ ≤ (L * |x k ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_lip (x k ω)) 2
          _ = L ^ 2 * x k ω ^ 2 := by rw [mul_pow, sq_abs]
      have hA2_le : A ω ^ 2 ≤ (1 - 15 / 8 * μ_f * η k) * x k ω ^ 2 := by
        have hm := hf_mono (x k ω)
        have hL_term : L ^ 2 * η k ^ 2 * x k ω ^ 2 ≤ (1 / 8 * μ_f * η k) * x k ω ^ 2 := by
          have h1 : L ^ 2 * η k ≤ μ_f / 8 := by linarith
          have h2 : L ^ 2 * η k ^ 2 ≤ (μ_f / 8) * η k := by
            calc L ^ 2 * η k ^ 2 = (L ^ 2 * η k) * η k := by ring
              _ ≤ (μ_f / 8) * η k := mul_le_mul_of_nonneg_right h1 (hη_nn k)
          exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg (x k ω))).trans_eq (by ring)
        dsimp [A]
        nlinarith [hη_nn k, hL_term]
      have hA2_ex : A ω ^ 2 ≤ x k ω ^ 2 := by
        have hm : 0 ≤ 15 / 8 * μ_f * η k := mul_nonneg (mul_nonneg (by norm_num) hμ_f.le) (hη_nn k)
        exact hA2_le.trans (by nlinarith [sq_nonneg (x k ω)])
      have hA4_le : A ω ^ 4 ≤ (1 - 11 / 4 * μ_f * η k) * x k ω ^ 4 := by
        have hc_nn : 0 ≤ 1 - 15 / 8 * μ_f * η k := by linarith
        have hsq : (A ω ^ 2) ^ 2 ≤ ((1 - 15 / 8 * μ_f * η k) * x k ω ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hA2_le 2
        have hu : (1 - 15 / 8 * μ_f * η k) ^ 2 ≤ 1 - 11 / 4 * μ_f * η k := by
          have : 0 ≤ μ_f * η k := mul_nonneg hμ_f.le (hη_nn k)
          nlinarith [hημ]
        calc A ω ^ 4 = (A ω ^ 2) ^ 2 := by ring
          _ ≤ (1 - 15 / 8 * μ_f * η k) ^ 2 * x k ω ^ 4 := hsq.trans_eq (by ring)
          _ ≤ (1 - 11 / 4 * μ_f * η k) * x k ω ^ 4 :=
              mul_le_mul_of_nonneg_right hu (by positivity)
      have hcross : -4 * A ω * η k ^ 3 * ξ k ω ^ 3 ≤
          2 * A ω ^ 2 * η k ^ 2 * ξ k ω ^ 2 + 2 * η k ^ 4 * ξ k ω ^ 4 := by
        nlinarith [sq_nonneg (A ω * η k * ξ k ω + η k ^ 2 * ξ k ω ^ 2)]
      have hnoise_mid : 8 * A ω ^ 2 * η k ^ 2 * ξ k ω ^ 2 ≤ 8 * x k ω ^ 2 * η k ^ 2 * C ^ 2 := by
        have h1 : 8 * A ω ^ 2 * η k ^ 2 * ξ k ω ^ 2 ≤ 8 * x k ω ^ 2 * η k ^ 2 * ξ k ω ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA2_ex (by norm_num)) (sq_nonneg (η k))) (sq_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_left hξ2 (by positivity))
      have hyoung : 8 * x k ω ^ 2 * η k ^ 2 * C ^ 2 ≤
          (1 / 2 * μ_f * η k) * x k ω ^ 4 + (32 * C ^ 4 / μ_f) * η k ^ 3 := by
        have h0 : 0 ≤ η k * (μ_f * x k ω ^ 2 - 8 * C ^ 2 * η k) ^ 2 / (2 * μ_f) :=
          div_nonneg (mul_nonneg (hη_nn k) (sq_nonneg _)) (by positivity)
        have hid : η k * (μ_f * x k ω ^ 2 - 8 * C ^ 2 * η k) ^ 2 / (2 * μ_f) =
            (1 / 2 * μ_f * η k) * x k ω ^ 4 + (32 * C ^ 4 / μ_f) * η k ^ 3 -
              8 * x k ω ^ 2 * η k ^ 2 * C ^ 2 := by
          field_simp; ring
        linarith
      have hquartic_noise : 3 * η k ^ 4 * ξ k ω ^ 4 ≤ (C ^ 4 / μ_f) * η k ^ 3 := by
        have h1 : 3 * η k ^ 4 * ξ k ω ^ 4 ≤ 3 * η k ^ 4 * C ^ 4 :=
          mul_le_mul_of_nonneg_left hξ4 (mul_nonneg (by norm_num) (pow_nonneg (hη_nn k) 4))
        have h2 : 3 * η k ≤ 1 / μ_f := (le_div_iff₀ hμ_f).mpr (by linarith)
        calc 3 * η k ^ 4 * ξ k ω ^ 4 ≤ (3 * η k) * (C ^ 4 * η k ^ 3) := h1.trans_eq (by ring)
          _ ≤ (1 / μ_f) * (C ^ 4 * η k ^ 3) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hC 4) (pow_nonneg (hη_nn k) 3))
          _ = (C ^ 4 / μ_f) * η k ^ 3 := by ring
      have hexp : x (k + 1) ω ^ 4 = A ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω) +
          6 * A ω ^ 2 * η k ^ 2 * ξ k ω ^ 2 - 4 * A ω * η k ^ 3 * ξ k ω ^ 3 +
          η k ^ 4 * ξ k ω ^ 4 := by
        rw [hx1]; ring
      have h_mu_pos : 0 ≤ (1 / 4 : ℝ) * (μ_f * η k * x k ω ^ 4) :=
        mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hμ_f.le (hη_nn k)) (by positivity))
      calc x (k + 1) ω ^ 4
          ≤ A ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω) + 8 * A ω ^ 2 * η k ^ 2 * ξ k ω ^ 2 +
              3 * η k ^ 4 * ξ k ω ^ 4 := by linarith [hexp, hcross]
        _ ≤ (1 - 11 / 4 * μ_f * η k) * x k ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω) +
              (1 / 2 * μ_f * η k * x k ω ^ 4 + 32 * C ^ 4 / μ_f * η k ^ 3) +
              C ^ 4 / μ_f * η k ^ 3 := by linarith [hA4_le, hnoise_mid, hyoung, hquartic_noise]
        _ = (1 - 2 * μ_f * η k) * x k ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω) +
              (33 * C ^ 4 / μ_f) * η k ^ 3 - (1 / 4 : ℝ) * (μ_f * η k * x k ω ^ 4) := by ring
        _ ≤ _ := sub_le_self _ h_mu_pos
    have h4_1 : Integrable (fun ω ↦ (1 - 2 * μ_f * η k) * x k ω ^ 4) μ := (hint_4 k).const_mul _
    have h4_2 : Integrable (fun ω ↦ 4 * η k * (A ω ^ 3 * ξ k ω)) μ :=
      hA3ξ_int.const_mul (4 * η k)
    have h4_12 : Integrable (fun ω ↦
        (1 - 2 * μ_f * η k) * x k ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω)) μ :=
      (h4_1.sub h4_2).congr (ae_of_all _ fun _ ↦ rfl)
    have hi_rhs : Integrable (fun ω ↦
        (1 - 2 * μ_f * η k) * x k ω ^ 4 - 4 * η k * (A ω ^ 3 * ξ k ω) +
          (33 * C ^ 4 / μ_f) * η k ^ 3) μ :=
      h4_12.add (integrable_const _)
    have hint := integral_mono_ae (hint_4 (k + 1)) hi_rhs hpt
    rw [integral_add h4_12 (integrable_const _), integral_sub h4_1 h4_2, integral_const_mul,
      integral_const_mul, hA3ξ_zero, mul_zero, sub_zero, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
    exact hint
  exact ⟨fun k ↦ ⟨hint_sq k, hint_4 k⟩, h_quad, h_four⟩

private lemma condExp_inner_zero {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {u ξ : Ω → E} (hu_m : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hξ : MemLp ξ 2 μ)
    (hξ₀ : μ[ξ | m] =ᵐ[μ] 0) : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | m] =ᵐ[μ] fun _ ↦ 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hξ.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hξ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪u ω, ξ ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ ω‖ ^ 2
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ ω‖)])
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := m) (innerSL ℝ)
    hu_m hint (hξ.integrable one_le_two)
  filter_upwards [h1, hξ₀] with ω hω h0
  change μ[fun ω' ↦ ⟪u ω', ξ ω'⟫_ℝ | m] ω = ⟪u ω, μ[ξ | m] ω⟫_ℝ at hω
  change μ[ξ | m] ω = 0 at h0
  rw [hω, h0, inner_zero_right]

private lemma hilbert_sgd_moment_two {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {A : E →L[ℝ] E} {xStar : E} {κ L C c_η γ α : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (hA_mono : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hA_lip : ∀ v, ‖A v‖ ≤ L * ‖v‖)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C) (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro (fun z ↦ A (z - xStar)) η ξ (fun _ ↦ x₀)
    (∀ k, StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 μ) ∧
    (∃ M₂ ≥ 0, ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ M₂ / ((k : ℝ) + γ) ^ α) := by
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let x := robbinsMonro (fun z ↦ A (z - xStar)) η ξ (fun _ ↦ x₀)
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp [η]
    exact div_nonneg hc_η.le (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _)
  have hreg : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧ MemLp (x n) 2 μ := fun n ↦ by
    induction n with
    | zero =>
      simp only [x, robbinsMonro_zero]
      exact ⟨stronglyMeasurable_const, memLp_const x₀⟩
    | succ k ih =>
      rcases ih with ⟨hx_m, hx_lp⟩
      have hfm : StronglyMeasurable[ℱ k] (fun ω ↦ A (x k ω - xStar)) :=
        A.continuous.comp_stronglyMeasurable (hx_m.sub stronglyMeasurable_const)
      have hstep : x (k + 1) = fun ω ↦ x k ω - η k • (A (x k ω - xStar) + ξ k ω) := by
        ext ω; simp only [x, robbinsMonro_succ]
      have hsm_next : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        rw [hstep]
        exact (hx_m.mono (ℱ.mono (Nat.le_succ k))).sub
          (((hfm.mono (ℱ.mono (Nat.le_succ k))).add (hξ_m k)).const_smul (η k))
      have hflp : MemLp (fun ω ↦ A (x k ω - xStar)) 2 μ := by
        refine (((hx_lp.sub (memLp_const xStar)).norm.const_mul L)).of_le
          (hfm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]
        exact hA_lip (x k ω - xStar)
      have hξlp : MemLp (ξ k) 2 μ :=
        (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
          filter_upwards [hξ_bd k] with ω hω
          simpa only [Real.norm_of_nonneg hC] using hω)
      refine ⟨hsm_next, ?_⟩
      rw [hstep]
      exact hx_lp.sub ((hflp.add hξlp).const_smul (η k))
  have htend_η : Tendsto η atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := c_η)).mul hpow.inv_tendsto_atTop
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by simp only [η, Pi.inv_apply, div_eq_mul_inv]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (htend_η.eventually_le_const (half_pos (div_pos hκ (by positivity : 0 < L ^ 2 + 1))))
  have hrec : ∀ k ≥ K₀, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - (κ * c_η) / ((k : ℝ) + γ) ^ α) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
        (c_η ^ 2 * C ^ 2) / ((k : ℝ) + γ) ^ (α + α) := by
    intro k hk
    let B : Ω → E := fun ω ↦ (x k ω - xStar) - η k • A (x k ω - xStar)
    have hB_sm : StronglyMeasurable[ℱ k] B :=
      ((hreg k).1.sub stronglyMeasurable_const).sub
        ((A.continuous.comp_stronglyMeasurable
          ((hreg k).1.sub stronglyMeasurable_const)).const_smul (η k))
    have hB_lp : MemLp B 2 μ := by
      have hflp : MemLp (fun ω ↦ A (x k ω - xStar)) 2 μ :=
        (((hreg k).2.sub (memLp_const xStar)).norm.const_mul L).of_le
          ((A.continuous.comp_stronglyMeasurable ((hreg k).1.sub stronglyMeasurable_const)).mono
            (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]
            exact hA_lip (x k ω - xStar))
      exact ((hreg k).2.sub (memLp_const xStar)).sub (hflp.const_smul (η k))
    have hξlp : MemLp (ξ k) 2 μ :=
      (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
        filter_upwards [hξ_bd k] with ω hω; simpa only [Real.norm_of_nonneg hC] using hω)
    have hBξ_int : Integrable (fun ω ↦ ⟪B ω, ξ k ω⟫_ℝ) μ := by
      refine (hB_lp.norm.integrable_sq.add hξlp.norm.integrable_sq).mono'
        ((hB_lp.aestronglyMeasurable).inner hξlp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      change |⟪B ω, ξ k ω⟫_ℝ| ≤ ‖B ω‖ ^ 2 + ‖ξ k ω‖ ^ 2
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖B ω‖ - ‖ξ k ω‖)]
    have hBξ_zero : ∫ ω, ⟪B ω, ξ k ω⟫_ℝ ∂μ = 0 := by
      have hce0 := condExp_inner_zero hB_sm hB_lp hξlp (hξ_zero k)
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce0, integral_zero]
    have hη_L : η k * L ^ 2 ≤ κ := by
      have hlt := hK₀ k hk
      have hpos : 0 < L ^ 2 + 1 := by positivity
      have hle : κ / (L ^ 2 + 1) ≤ κ / (L ^ 2 + 1) := le_rfl
      have h1 : η k ≤ κ / (L ^ 2 + 1) := hlt.trans (by
        have := div_pos hκ hpos
        linarith)
      calc η k * L ^ 2 ≤ (κ / (L ^ 2 + 1)) * L ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ (κ / (L ^ 2 + 1)) * (L ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hκ.le hpos.le)
        _ = κ := div_mul_cancel₀ κ hpos.ne'
    have hpt : ∀ᵐ ω ∂μ, ‖x (k + 1) ω - xStar‖ ^ 2 ≤
        (1 - κ * η k) * ‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪B ω, ξ k ω⟫_ℝ + η k ^ 2 * C ^ 2 := by
      filter_upwards [hξ_bd k] with ω hω
      have hx1 : x (k + 1) ω - xStar = B ω - η k • ξ k ω := by
        dsimp [x, B]; rw [robbinsMonro_succ, smul_add]; abel
      have hξ2 : ‖ξ k ω‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
      have hB2 : ‖B ω‖ ^ 2 ≤ (1 - κ * η k) * ‖x k ω - xStar‖ ^ 2 := by
        dsimp [B]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (hη_nn k),
          mul_pow]
        have hm := hA_mono (x k ω - xStar)
        rw [real_inner_comm] at hm
        have hA2 : ‖A (x k ω - xStar)‖ ^ 2 ≤ L ^ 2 * ‖x k ω - xStar‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hA_lip _) 2).trans_eq (by ring)
        have hL2 : η k ^ 2 * ‖A (x k ω - xStar)‖ ^ 2 ≤ (κ * η k) * ‖x k ω - xStar‖ ^ 2 := by
          have : η k ^ 2 * L ^ 2 ≤ κ * η k := by nlinarith [hη_nn k, hη_L]
          exact (mul_le_mul_of_nonneg_left hA2 (sq_nonneg (η k))).trans
            ((mul_assoc (η k ^ 2) (L ^ 2) _).symm ▸ mul_le_mul_of_nonneg_right this (sq_nonneg _))
        nlinarith [hη_nn k]
      rw [hx1, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (hη_nn k),
        mul_pow]
      nlinarith [sq_nonneg (η k)]
    have ix_cur : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
      ((hreg k).2.sub (memLp_const xStar)).norm.integrable_sq
    have ix_next : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ :=
      ((hreg (k + 1)).2.sub (memLp_const xStar)).norm.integrable_sq
    have hb1 : Integrable (fun ω ↦ (1 - κ * η k) * ‖x k ω - xStar‖ ^ 2) μ := ix_cur.const_mul _
    have hb2 : Integrable (fun ω ↦ 2 * η k * ⟪B ω, ξ k ω⟫_ℝ) μ := hBξ_int.const_mul _
    have hb12 : Integrable (fun ω ↦
        (1 - κ * η k) * ‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪B ω, ξ k ω⟫_ℝ) μ :=
      (hb1.sub hb2).congr (ae_of_all _ fun _ ↦ rfl)
    have hi_rhs : Integrable (fun ω ↦
        (1 - κ * η k) * ‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪B ω, ξ k ω⟫_ℝ + η k ^ 2 * C ^ 2) μ :=
      hb12.add (integrable_const _)
    have hint := integral_mono_ae ix_next hi_rhs hpt
    rw [integral_add hb12 (integrable_const _), integral_sub hb1 hb2, integral_const_mul,
      integral_const_mul, hBξ_zero, mul_zero, sub_zero, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
    refine hint.trans_eq ?_
    have hη2 : η k ^ 2 = c_η ^ 2 / ((k : ℝ) + γ) ^ (α + α) := by
      dsimp [η]; rw [div_pow, ← Real.rpow_natCast (((k : ℝ) + γ) ^ α) 2,
        ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      congr 2; ring
    rw [hη2]
    dsimp [η]; ring
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := sa_rpow_moment_bound (s := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ)
    hα0 hα0 hα1 hγ (mul_pos hκ hc_η) (by positivity : 0 ≤ c_η ^ 2 * C ^ 2)
    (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _) K₀ hrec
  exact ⟨hreg, ⟨M₂, hM₂_nn, hM₂⟩⟩

private lemma memLp_div_const_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {g : Ω → ℝ} (hg : MemLp g 2 μ) (c : ℝ) : MemLp (fun ω ↦ g ω / c) 2 μ :=
  (hg.const_mul c⁻¹).ae_eq (ae_of_all _ fun ω ↦ (div_eq_inv_mul (g ω) c).symm)

private lemma abel_summation_L2_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu_lp : ∀ k, MemLp (u k) 2 μ)
    {c_η γ α M₂ : ℝ} (hc_η : 0 < c_η) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hM₂ : 0 ≤ M₂)
    (hu_bd : ∀ k, ∫ ω, u k ω ^ 2 ∂μ ≤ M₂ / ((k : ℝ) + γ) ^ α) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let T : ℕ → Ω → ℝ := fun n ω ↦
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (u k ω - u (k + 1) ω) / η k
    ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (∫ ω, T n ω ^ 2 ∂μ) ≤
        (Real.sqrt M₂ / c_η) * ((γ ^ (α / 2) + ((n : ℝ) + γ) ^ (α / 2)) / Real.sqrt (n : ℝ) +
          α * (1 + ((n : ℝ) + 1) ^ (α / 2) / (α / 2)) / Real.sqrt (n : ℝ)) := by
  dsimp only
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let T : ℕ → Ω → ℝ := fun n ω ↦
    (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (u k ω - u (k + 1) ω) / η k
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    div_pos hc_η (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) α)
  intro n hn1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
  have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_eq : ∀ f : Ω → ℝ, MemLp f 2 μ →
      Real.sqrt (∫ ω, ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * f ω) ^ 2 ∂μ) =
        (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
    intro f _
    have heq : (fun ω ↦ ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * f ω) ^ 2) =
        fun ω ↦ ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹) ^ 2 * f ω ^ 2 := by
      ext ω; ring
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hsqrt_pos.le)]
  have habel : (fun ω ↦ ∑ k ∈ range (m + 1), (u k ω - u (k + 1) ω) / η k) =
      fun ω ↦ (u 0 ω / η 0 - u (m + 1) ω / η m) +
        ∑ k ∈ range m, (1 / η (k + 1) - 1 / η k) * u (k + 1) ω := by
    ext ω; exact abel_summation_identity (fun k ↦ u k ω) η m
  have h_u0_lp : MemLp (fun ω ↦ u 0 ω / η 0) 2 μ := memLp_div_const_real (hu_lp 0) _
  have h_um_lp : MemLp (fun ω ↦ u (m + 1) ω / η m) 2 μ := memLp_div_const_real (hu_lp (m + 1)) _
  have h_um_neg_lp : MemLp (fun ω ↦ -u (m + 1) ω / η m) 2 μ :=
    h_um_lp.neg.ae_eq (ae_of_all _ fun ω ↦ (neg_div _ _).symm)
  have h_sum_lp : MemLp (fun ω ↦ ∑ k ∈ range m, (1 / η (k + 1) - 1 / η k) * u (k + 1) ω) 2 μ :=
    memLp_finsetSum (range m) fun k _ ↦ (hu_lp (k + 1)).const_mul _
  have hT_split : Real.sqrt (∫ ω, T (m + 1) ω ^ 2 ∂μ) ≤
      (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
        ((Real.sqrt (∫ ω, (u 0 ω / η 0) ^ 2 ∂μ) +
          Real.sqrt (∫ ω, (u (m + 1) ω / η m) ^ 2 ∂μ)) +
          ∑ k ∈ range m, Real.sqrt (∫ ω, ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2 ∂μ)) := by
    have hTd : T (m + 1) = fun ω ↦ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
        (((fun ω ↦ u 0 ω / η 0) + (fun ω ↦ -u (m + 1) ω / η m)) +
          (fun ω ↦ ∑ k ∈ range m, (1 / η (k + 1) - 1 / η k) * u (k + 1) ω)) ω := by
      ext ω; simp only [T, Pi.add_apply]; rw [congr_fun habel ω]; ring
    rw [hTd, hsqrt_eq _ ((h_u0_lp.add h_um_neg_lp).add h_sum_lp)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
    have h1 := l2_add_sqrt_le (h_u0_lp.add h_um_neg_lp) h_sum_lp
    have h2 := l2_add_sqrt_le h_u0_lp h_um_neg_lp
    have hneg : ∫ ω, (-u (m + 1) ω / η m) ^ 2 ∂μ = ∫ ω, (u (m + 1) ω / η m) ^ 2 ∂μ := by
      congr 1; ext ω; ring
    have h3 := l2_sum_sqrt_le (range m) (fun k ω ↦ (1 / η (k + 1) - 1 / η k) * u (k + 1) ω)
      fun k _ ↦ (hu_lp (k + 1)).const_mul _
    rw [hneg] at h2
    exact h1.trans (add_le_add h2 h3)
  have h_l2_uk : ∀ k, Real.sqrt (∫ ω, u k ω ^ 2 ∂μ) ≤
      Real.sqrt M₂ / ((k : ℝ) + γ) ^ (α / 2) := fun k ↦ by
    have htk : 0 ≤ (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv := Real.sqrt_le_sqrt (hu_bd k)
    rw [Real.sqrt_div hM₂] at hdiv
    refine hdiv.trans_eq ?_
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htk]
    ring_nf
  have h0_bd : Real.sqrt (∫ ω, (u 0 ω / η 0) ^ 2 ∂μ) ≤ (Real.sqrt M₂ / c_η) * γ ^ (α / 2) := by
    have heq : (fun ω ↦ (u 0 ω / η 0) ^ 2) = fun ω ↦ (η 0)⁻¹ ^ 2 * u 0 ω ^ 2 := by
      ext ω; ring
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr (hη_pos 0).le)]
    have h0 := h_l2_uk 0
    simp only [Nat.cast_zero, zero_add] at h0
    have hm := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (hη_pos 0).le)
    refine hm.trans_eq ?_
    have hγ_pos : 0 < γ := by linarith
    have hsub : γ ^ α / γ ^ (α / 2) = γ ^ (α / 2) := by
      rw [← Real.rpow_sub hγ_pos]; ring_nf
    dsimp [η]; simp only [Nat.cast_zero, zero_add]
    calc (c_η / γ ^ α)⁻¹ * (Real.sqrt M₂ / γ ^ (α / 2))
        = (Real.sqrt M₂ / c_η) * (γ ^ α / γ ^ (α / 2)) := by field_simp
      _ = (Real.sqrt M₂ / c_η) * γ ^ (α / 2) := by rw [hsub]
  have hm_bd : Real.sqrt (∫ ω, (u (m + 1) ω / η m) ^ 2 ∂μ) ≤
      (Real.sqrt M₂ / c_η) * ((m + 1 : ℕ) + γ) ^ (α / 2) := by
    have heq : (fun ω ↦ (u (m + 1) ω / η m) ^ 2) = fun ω ↦ (η m)⁻¹ ^ 2 * u (m + 1) ω ^ 2 := by
      ext ω; ring
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr (hη_pos m).le)]
    have hm_le : ((m : ℝ) + γ) ^ α ≤ (((m + 1 : ℕ) : ℝ) + γ) ^ α :=
      Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith) hα0.le
    have h1 := mul_le_mul_of_nonneg_left (h_l2_uk (m + 1)) (inv_nonneg.mpr (hη_pos m).le)
    have hm_pos : 0 < ((m + 1 : ℕ) : ℝ) + γ := by positivity
    have hsub : (((m + 1 : ℕ) : ℝ) + γ) ^ α / (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2) =
        (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2) := by
      rw [← Real.rpow_sub hm_pos]; ring_nf
    refine h1.trans ?_
    calc (η m)⁻¹ * (Real.sqrt M₂ / (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2))
        ≤ ((((m + 1 : ℕ) : ℝ) + γ) ^ α / c_η) *
            (Real.sqrt M₂ / (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [η]; rw [inv_div]
          exact div_le_div_of_nonneg_right hm_le hc_η.le
      _ = (Real.sqrt M₂ / c_η) * ((((m + 1 : ℕ) : ℝ) + γ) ^ α /
            (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2)) := by ring
      _ = (Real.sqrt M₂ / c_η) * (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2) := by rw [hsub]
  have hsum_terms : ∑ k ∈ range m,
      Real.sqrt (∫ ω, ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2 ∂μ) ≤
      (Real.sqrt M₂ / c_η) * (α * (1 + ((m : ℝ) + 1) ^ (α / 2) / (α / 2))) := by
    have hterm : ∀ k ∈ range m,
        Real.sqrt (∫ ω, ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2 ∂μ) ≤
          (Real.sqrt M₂ / c_η) * (α * ((k : ℝ) + 1) ^ (α / 2 - 1)) := fun k _ ↦ by
      have hdiff_nn : 0 ≤ 1 / η (k + 1) - 1 / η k := by
        dsimp [η]; simp only [one_div, inv_div]
        rw [sub_nonneg]
        refine div_le_div_of_nonneg_right ?_ hc_η.le
        exact Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by push_cast; linarith) hα0.le
      have heq : (fun ω ↦ ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2) =
          fun ω ↦ (1 / η (k + 1) - 1 / η k) ^ 2 * u (k + 1) ω ^ 2 := by
        ext ω; ring
      rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdiff_nn]
      have hdiff_bd : 1 / η (k + 1) - 1 / η k ≤
          (α / c_η) * ((k : ℝ) + γ) ^ (α - 1) := by
        dsimp [η]; simp only [one_div, inv_div]
        rw [← sub_div, show ((k + 1 : ℕ) : ℝ) + γ = (k : ℝ) + 1 + γ by push_cast; ring]
        calc (((k : ℝ) + 1 + γ) ^ α - ((k : ℝ) + γ) ^ α) / c_η
            ≤ (α * ((k : ℝ) + γ) ^ (α - 1)) / c_η :=
              div_le_div_of_nonneg_right (rpow_diff_le hα0 hα1.le hγ k) hc_η.le
          _ = (α / c_η) * ((k : ℝ) + γ) ^ (α - 1) := by ring
      have h1 : (1 / η (k + 1) - 1 / η k) * Real.sqrt (∫ ω, u (k + 1) ω ^ 2 ∂μ) ≤
          ((α / c_η) * ((k : ℝ) + γ) ^ (α - 1)) *
            (Real.sqrt M₂ / (((k + 1 : ℕ) : ℝ) + γ) ^ (α / 2)) :=
        mul_le_mul hdiff_bd (h_l2_uk (k + 1)) (Real.sqrt_nonneg _) (by positivity)
      have hk_pos : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1_le_γ : (k : ℝ) + 1 ≤ (k : ℝ) + γ := by linarith
      have h2_le : ((k : ℝ) + γ) ^ (α - 1) / (((k + 1 : ℕ) : ℝ) + γ) ^ (α / 2) ≤
          ((k : ℝ) + γ) ^ (α / 2 - 1) := by
        have hden : ((k : ℝ) + γ) ^ (α / 2) ≤ (((k + 1 : ℕ) : ℝ) + γ) ^ (α / 2) :=
          Real.rpow_le_rpow hk_pos.le (by push_cast; linarith) (by positivity)
        have hpow : ((k : ℝ) + γ) ^ (α - 1) / ((k : ℝ) + γ) ^ (α / 2) =
            ((k : ℝ) + γ) ^ (α / 2 - 1) := by
          rw [← Real.rpow_sub hk_pos]; ring_nf
        exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hk_pos.le _)
          (Real.rpow_pos_of_pos hk_pos _) hden).trans_eq hpow
      have h3_le : ((k : ℝ) + γ) ^ (α / 2 - 1) ≤ ((k : ℝ) + 1) ^ (α / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
          h1_le_γ (by linarith)
      calc (1 / η (k + 1) - 1 / η k) * Real.sqrt (∫ ω, u (k + 1) ω ^ 2 ∂μ)
          ≤ (Real.sqrt M₂ / c_η) * (α * (((k : ℝ) + γ) ^ (α - 1) /
              (((k + 1 : ℕ) : ℝ) + γ) ^ (α / 2))) := h1.trans_eq (by ring)
        _ ≤ (Real.sqrt M₂ / c_η) * (α * ((k : ℝ) + 1) ^ (α / 2 - 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2_le.trans h3_le) hα0.le)
              (by positivity)
    calc ∑ k ∈ range m, Real.sqrt (∫ ω, ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2 ∂μ)
        ≤ ∑ k ∈ range m, (Real.sqrt M₂ / c_η) * (α * ((k : ℝ) + 1) ^ (α / 2 - 1)) :=
          sum_le_sum hterm
      _ = (Real.sqrt M₂ / c_η) * (α * ∑ k ∈ range m, ((k : ℝ) + 1) ^ (α / 2 - 1)) := by
          rw [← mul_sum, ← mul_sum]
      _ ≤ (Real.sqrt M₂ / c_η) * (α * (1 + ((m : ℝ) + 1) ^ (α / 2) / (α / 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hα0.le) (by positivity)
          exact sum_rpow_sub_one_le (half_pos hα0) (by linarith) m
  have hmon_m : ((m : ℝ) + 1) ^ (α / 2) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (α / 2) :=
    Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith)
      (by positivity)
  have hsum_terms' : ∑ k ∈ range m,
      Real.sqrt (∫ ω, ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2 ∂μ) ≤
      (Real.sqrt M₂ / c_η) * (α * (1 + (((m + 1 : ℕ) : ℝ) + 1) ^ (α / 2) / (α / 2))) := by
    refine hsum_terms.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hα0.le)
      (by positivity))
    gcongr
  refine hT_split.trans ?_
  calc (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
        ((Real.sqrt (∫ ω, (u 0 ω / η 0) ^ 2 ∂μ) +
          Real.sqrt (∫ ω, (u (m + 1) ω / η m) ^ 2 ∂μ)) +
          ∑ k ∈ range m, Real.sqrt (∫ ω, ((1 / η (k + 1) - 1 / η k) * u (k + 1) ω) ^ 2 ∂μ))
      ≤ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
        (((Real.sqrt M₂ / c_η) * γ ^ (α / 2) +
          (Real.sqrt M₂ / c_η) * (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2)) +
          (Real.sqrt M₂ / c_η) * (α * (1 + (((m + 1 : ℕ) : ℝ) + 1) ^ (α / 2) / (α / 2)))) := by
        gcongr
    _ = (Real.sqrt M₂ / c_η) * ((γ ^ (α / 2) + (((m + 1 : ℕ) : ℝ) + γ) ^ (α / 2)) /
          Real.sqrt ((m + 1 : ℕ) : ℝ) +
          α * (1 + (((m + 1 : ℕ) : ℝ) + 1) ^ (α / 2) / (α / 2)) /
            Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring

private lemma abel_summation_remainder_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu_lp : ∀ k, MemLp (u k) 2 μ)
    {c_η γ α M₂ : ℝ} (hc_η : 0 < c_η) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hM₂ : 0 ≤ M₂)
    (hu_bd : ∀ k, ∫ ω, u k ω ^ 2 ∂μ ≤ M₂ / ((k : ℝ) + γ) ^ α) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let T : ℕ → Ω → ℝ := fun n ω ↦
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (u k ω - u (k + 1) ω) / η k
    (∀ n, Integrable (fun ω ↦ T n ω ^ 2) μ) ∧
      Tendsto (fun n ↦ ∫ ω, T n ω ^ 2 ∂μ) atTop (𝓝 0) := by
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let T : ℕ → Ω → ℝ := fun n ω ↦
    (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (u k ω - u (k + 1) ω) / η k
  have hT_lp : ∀ n, MemLp (T n) 2 μ := fun n ↦
    (memLp_finsetSum (range n) fun k _ ↦
      memLp_div_const_real ((hu_lp k).sub (hu_lp (k + 1))) (η k)).const_mul _
  have hint : ∀ n, Integrable (fun ω ↦ T n ω ^ 2) μ := fun n ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using (hT_lp n).integrable_sq
  have hbound := abel_summation_L2_bound hu_lp hc_η hγ hα0 hα1 hM₂ hu_bd
  have htend_rhs : Tendsto (fun n : ℕ ↦
      (Real.sqrt M₂ / c_η) * ((γ ^ (α / 2) + ((n : ℝ) + γ) ^ (α / 2)) / Real.sqrt (n : ℝ) +
        α * (1 + ((n : ℝ) + 1) ^ (α / 2) / (α / 2)) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have htend_pow : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) ^ (α / 2) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) := fun c ↦ by
      have h_eq : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + c) ^ (α / 2) / Real.sqrt (n : ℝ) =
            ((1 + c / (n : ℝ)) ^ (α / 2)) * (n : ℝ) ^ (α / 2 - 1 / 2) := by
        refine eventually_atTop.mpr ⟨max 1 (Nat.ceil (-c) + 1), fun n hn ↦ ?_⟩
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_left _ _) hn)
        have hnc : (0 : ℝ) ≤ (n : ℝ) + c := by
          have : -c ≤ (n : ℝ) := (Nat.le_ceil (-c)).trans
            (by exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hn))
          linarith
        have h1 : (n : ℝ) + c = (n : ℝ) * (1 + c / (n : ℝ)) := by field_simp
        have h1c : 0 ≤ 1 + c / (n : ℝ) := by
          have := div_nonneg hnc hn0.le
          rwa [h1, mul_div_cancel_left₀ _ hn0.ne'] at this
        rw [h1, Real.mul_rpow hn0.le h1c,
          Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn0.le]
        calc (n : ℝ) ^ (α / 2) * (1 + c / (n : ℝ)) ^ (α / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            = (1 + c / (n : ℝ)) ^ (α / 2) *
                ((n : ℝ) ^ (α / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = (1 + c / (n : ℝ)) ^ (α / 2) * (n : ℝ) ^ (α / 2 - 1 / 2) := by
              rw [← Real.rpow_add hn0]; ring_nf
      have hbase : Tendsto (fun n : ℕ ↦ (1 + c / (n : ℝ)) ^ (α / 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 + c / (n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
        simpa only [Real.one_rpow] using h0.rpow_const (Or.inl one_ne_zero)
      have hdecay : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α / 2 - 1 / 2)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(α / 2 - 1 / 2))).comp
          tendsto_natCast_atTop_atTop |>.congr fun n ↦ by simp only [Function.comp_apply]; ring_nf
      have hprod := hbase.mul hdecay
      rw [mul_zero] at hprod
      exact hprod.congr' (EventuallyEq.symm h_eq)
    have ht1 : Tendsto (fun n : ℕ ↦ (γ ^ (α / 2) + ((n : ℝ) + γ) ^ (α / 2)) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) := by
      have hsplit : (fun n : ℕ ↦ (γ ^ (α / 2) + ((n : ℝ) + γ) ^ (α / 2)) / Real.sqrt (n : ℝ)) =
          fun n : ℕ ↦ γ ^ (α / 2) / Real.sqrt (n : ℝ) +
            ((n : ℝ) + γ) ^ (α / 2) / Real.sqrt (n : ℝ) := by
        ext n; ring
      rw [hsplit]
      have ha : Tendsto (fun n : ℕ ↦ γ ^ (α / 2) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := γ ^ (α / 2))).div_atTop
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
            tendsto_natCast_atTop_atTop)).congr fun n ↦ by
              simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]
      simpa only [add_zero] using ha.add (htend_pow γ)
    have ht2 : Tendsto (fun n : ℕ ↦
        α * (1 + ((n : ℝ) + 1) ^ (α / 2) / (α / 2)) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsplit : (fun n : ℕ ↦ α * (1 + ((n : ℝ) + 1) ^ (α / 2) / (α / 2)) / Real.sqrt (n : ℝ)) =
          fun n : ℕ ↦ α / Real.sqrt (n : ℝ) +
            2 * (((n : ℝ) + 1) ^ (α / 2) / Real.sqrt (n : ℝ)) := by
        ext n; field_simp
      rw [hsplit]
      have ha : Tendsto (fun n : ℕ ↦ α / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := α)).div_atTop
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
            tendsto_natCast_atTop_atTop)).congr fun n ↦ by
              simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]
      simpa only [mul_zero, add_zero] using ha.add (tendsto_const_nhds.mul (htend_pow 1))
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (ht1.add ht2)
  have htend_sqrt : Tendsto (fun n ↦ Real.sqrt (∫ ω, T n ω ^ 2 ∂μ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (eventually_atTop.mpr ⟨1, hbound⟩)
  have htend_sq : Tendsto (fun n ↦ ∫ ω, T n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpow := htend_sqrt.pow 2
    rw [zero_pow two_ne_zero] at hpow
    exact hpow.congr fun n ↦ Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
  exact ⟨hint, htend_sq⟩

end Helpers

/-- **Robbins–Monro asymptotic normality (`8.08`).**
Along scalar stochastic approximation `x (k + 1) = x k - η k * (f (x k) + ξ k)` with gain
`η k = (a * (k + γ))⁻¹` (`γ ≥ 4`), continuous strongly monotone drift
`(x - x*) * f x ≥ μ_f * (x - x*)^2`
(`7 * a ≤ 8 * μ_f`), linear growth `|f x| ≤ L * |x - x*|`, local quadratic Taylor remainder
`|f x - a * (x - x*)| ≤ M * (x - x*)^2`, and uniformly bounded martingale difference noise `ξ`
with averaged predictable variance converging in probability to `v`, the normalized iterates
`√n * (x n - x*)` converge in distribution to `gaussianReal 0 (v / a^2)`. This adapts
[robbins1951] and differs from [polyak1992] Theorem 1 by establishing fourth-moment decay for
nonlinear `1/k` Robbins–Monro steps directly before applying the martingale CLT without
averaging. -/
@[main_result,
  cite robbins1951 "Robbins–Monro asymptotic normality under 1/k gain" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inDistribution)
    (rate := "Asymptotic normality √n(x_n - x*) →_d N(0, v/a^2)")]
theorem robbins_monro_asymptotic_normality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : ℝ → ℝ} {xStar a μ_f L M γ : ℝ} (C v : ℝ≥0)
    (hf_cont : Continuous f)
    (ha : 0 < a) (hμ_f : 0 < μ_f) (hL : 0 ≤ L) (hM : 0 ≤ M) (hγ : 4 ≤ γ)
    (h_gain : 7 * a ≤ 8 * μ_f)
    (hf_mono : ∀ x, μ_f * (x - xStar) ^ 2 ≤ (x - xStar) * f x)
    (hf_lip : ∀ x, |f x| ≤ L * |x - xStar|)
    (hf_quad : ∀ x, |f x - a * (x - xStar)| ≤ M * (x - xStar) ^ 2)
    {ξ : ℕ → Ω → ℝ} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (hξ_var : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ predictableVariance μ ℱ ξ n ω / (n : ℝ)) atTop (fun _ ↦ (v : ℝ)))
    (x₀ : ℝ) :
    let η : ℕ → ℝ := fun k ↦ (a * ((k : ℝ) + γ))⁻¹
    let x := robbinsMonro f η ξ (fun _ ↦ x₀)
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (x n ω - xStar))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk ((1 / a) ^ 2) (sq_nonneg _) * v)) := by
  dsimp only
  let η : ℕ → ℝ := fun k ↦ (a * ((k : ℝ) + γ))⁻¹
  let x := robbinsMonro f η ξ (fun _ ↦ x₀)
  let f₀ : ℝ → ℝ := fun z ↦ f (z + xStar)
  have hf₀_cont : Continuous f₀ := hf_cont.comp (continuous_add_const xStar)
  have hf₀_mono : ∀ z, μ_f * z ^ 2 ≤ z * f₀ z := fun z ↦ by
    simpa only [f₀, add_sub_cancel_right] using hf_mono (z + xStar)
  have hf₀_lip : ∀ z, |f₀ z| ≤ L * |z| := fun z ↦ by
    simpa only [f₀, add_sub_cancel_right] using hf_lip (z + xStar)
  let e := robbinsMonro f₀ η ξ (fun _ ↦ x₀ - xStar)
  have he_eq : ∀ n ω, e n ω = x n ω - xStar := fun n ω ↦ by
    induction n with
    | zero => simp only [e, x, robbinsMonro_zero]
    | succ k ih =>
      simp only [e, x, robbinsMonro_succ, smul_eq_mul]
      change e k ω - η k * (f₀ (e k ω) + ξ k ω) = x k ω - η k * (f (x k ω) + ξ k ω) - xStar
      rw [ih]; dsimp [f₀]; rw [sub_add_cancel]; ring
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp [η]; positivity
  obtain ⟨hint_moms, _, h_four⟩ := scalar_sgd_step_moments hf₀_cont hμ_f hL C.coe_nonneg
    hf₀_mono hf₀_lip η hη_nn ξ (x₀ - xStar) hξ_m hξ_zero hξ_bd
  have htend_η : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ a * ((k : ℝ) + γ)) atTop atTop :=
      Tendsto.const_mul_atTop ha (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.inv_tendsto_atTop
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (htend_η.eventually_le_const (div_pos hμ_f (by positivity : 0 < 8 * (L ^ 2 + 1))))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    (htend_η.eventually_le_const (div_pos one_pos (by positivity : 0 < 8 * μ_f)))
  let K₀ := max K₁ K₂
  have h4_rec : ∀ k ≥ K₀, ∫ ω, e (k + 1) ω ^ 4 ∂μ ≤
      (1 - 7 / (4 * ((k : ℝ) + γ))) * ∫ ω, e k ω ^ 4 ∂μ +
        (33 * (C : ℝ) ^ 4 / (μ_f * a ^ 3)) / ((k : ℝ) + γ) ^ (7 / 3 : ℝ) := by
    intro k hk
    have hηL : 8 * L ^ 2 * η k ≤ μ_f := by
      have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
      have hpos : 0 < 8 * (L ^ 2 + 1) := by positivity
      calc 8 * L ^ 2 * η k ≤ 8 * (L ^ 2 + 1) * η k :=
            mul_le_mul_of_nonneg_right (by linarith) (hη_nn k)
        _ ≤ 8 * (L ^ 2 + 1) * (μ_f / (8 * (L ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = μ_f := mul_div_cancel₀ _ hpos.ne'
    have hημ : 8 * μ_f * η k ≤ 1 := by
      have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
      have hpos : 0 < 8 * μ_f := by positivity
      exact (mul_le_mul_of_nonneg_left h2 hpos.le).trans_eq (mul_div_cancel₀ 1 hpos.ne')
    have hf := h_four k hηL hημ
    have hc_le : 1 - 2 * μ_f * η k ≤ 1 - 7 / (4 * ((k : ℝ) + γ)) := by
      dsimp [η]
      rw [show 2 * μ_f * (a * ((k : ℝ) + γ))⁻¹ = (2 * μ_f / a) / ((k : ℝ) + γ) by
        field_simp]
      refine sub_le_sub_left ?_ 1
      rw [show (7 : ℝ) / (4 * ((k : ℝ) + γ)) = (7 / 4) / ((k : ℝ) + γ) by field_simp]
      refine div_le_div_of_nonneg_right ?_ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [div_le_div_iff₀ (by norm_num) ha]; linarith
    have hnoise_le : (33 * (C : ℝ) ^ 4 / μ_f) * η k ^ 3 ≤
        (33 * (C : ℝ) ^ 4 / (μ_f * a ^ 3)) / ((k : ℝ) + γ) ^ (7 / 3 : ℝ) := by
      have htk1 : 1 ≤ (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow : ((k : ℝ) + γ) ^ (7 / 3 : ℝ) ≤ ((k : ℝ) + γ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((k : ℝ) + γ) 3]
        exact Real.rpow_le_rpow_of_exponent_le htk1 (by norm_num)
      have hη3 : η k ^ 3 ≤ (a ^ 3)⁻¹ / ((k : ℝ) + γ) ^ (7 / 3 : ℝ) := by
        dsimp [η]; rw [inv_pow, mul_pow, ← one_div, mul_comm (a ^ 3) _]
        calc 1 / (((k : ℝ) + γ) ^ 3 * a ^ 3)
            ≤ 1 / (((k : ℝ) + γ) ^ (7 / 3 : ℝ) * a ^ 3) :=
              one_div_le_one_div_of_le
                (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos ha 3))
                (mul_le_mul_of_nonneg_right hpow (pow_nonneg ha.le 3))
          _ = (a ^ 3)⁻¹ / ((k : ℝ) + γ) ^ (7 / 3 : ℝ) := by ring
      calc (33 * (C : ℝ) ^ 4 / μ_f) * η k ^ 3
          ≤ (33 * (C : ℝ) ^ 4 / μ_f) * ((a ^ 3)⁻¹ / ((k : ℝ) + γ) ^ (7 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hη3 (by positivity)
        _ = (33 * (C : ℝ) ^ 4 / (μ_f * a ^ 3)) / ((k : ℝ) + γ) ^ (7 / 3 : ℝ) := by ring
    exact hf.trans (add_le_add (mul_le_mul_of_nonneg_right hc_le
      (integral_nonneg fun ω ↦ by positivity)) hnoise_le)
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := rpow43_step_le (s := fun k ↦ ∫ ω, e k ω ^ 4 ∂μ)
    (C_n := 33 * (C : ℝ) ^ 4 / (μ_f * a ^ 3)) hγ (by positivity)
    (fun k ↦ integral_nonneg fun ω ↦ by positivity) K₀ h4_rec
  have hclt_base : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) :=
    bounded_martingale_difference_central_limit_of_variance_average hξ_m hξ_zero C v hξ_bd hξ_var
  have hclt_scaled : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -(1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk ((1 / a) ^ 2) (sq_nonneg _) * v)) := by
    have h := tendstoInDistribution_const_mul_gaussian hclt_base (-(1 / a))
    simpa only [neg_sq] using h
  let Main : ℕ → Ω → ℝ := fun n ω ↦ -(1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω)
  let R : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * e n ω - Main n ω
  let r : ℕ → Ω → ℝ := fun k ω ↦ f₀ (e k ω) - a * e k ω
  have hstep_e : ∀ (k : ℕ) ω, ((k : ℝ) + γ) * e (k + 1) ω =
      ((k : ℝ) + γ - 1) * e k ω - (1 / a) * r k ω - (1 / a) * ξ k ω := fun k ω ↦ by
    have htk : (k : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha0 : a ≠ 0 := ha.ne'
    change ((k : ℝ) + γ) * (e k ω - (a * ((k : ℝ) + γ))⁻¹ * (f₀ (e k ω) + ξ k ω)) = _
    have hf0 : f₀ (e k ω) = a * e k ω + r k ω := by dsimp [r]; ring
    rw [hf0]
    field_simp
    ring
  have htele : ∀ (n : ℕ) ω, ((n : ℝ) + γ - 1) * e n ω =
      (γ - 1) * (x₀ - xStar) - (1 / a) * ∑ k ∈ range n, r k ω -
        (1 / a) * ∑ k ∈ range n, ξ k ω := fun n ω ↦ by
    induction n with
    | zero => simp [e]
    | succ m ih =>
      have hm1 : ((m + 1 : ℕ) : ℝ) + γ - 1 = (m : ℝ) + γ := by push_cast; ring
      rw [hm1, hstep_e m ω, ih, sum_range_succ, sum_range_succ]
      ring
  have he_sm : ∀ k, StronglyMeasurable[ℱ k] (e k) := fun k ↦ by
    have he' : e k = fun ω ↦ x k ω - xStar := funext (he_eq k)
    exact ((scalar_sgd_regularity_memLp4 hf₀_cont hL
      (fun z ↦ by simpa only [Real.norm_eq_abs] using hf₀_lip z) η ξ (x₀ - xStar)
      hξ_m C.coe_nonneg hξ_bd).1 k)
  have he_lp4 : ∀ k, MemLp (e k) 4 μ := fun k ↦
    (scalar_sgd_regularity_memLp4 hf₀_cont hL
      (fun z ↦ by simpa only [Real.norm_eq_abs] using hf₀_lip z) η ξ (x₀ - xStar)
      hξ_m C.coe_nonneg hξ_bd).2 k
  have hr_lp2 : ∀ k, MemLp (r k) 2 μ := fun k ↦ by
    have hrm : StronglyMeasurable[ℱ k] (r k) :=
      (hf₀_cont.comp_stronglyMeasurable (he_sm k)).sub ((he_sm k).const_mul a)
    have hsq : MemLp (fun ω ↦ M * e k ω ^ 2) 2 μ := by
      have he2 : MemLp (fun ω ↦ ‖e k ω‖ ^ 2) 2 μ := by
        have hm : AEStronglyMeasurable (fun ω ↦ ‖e k ω‖ ^ 2) μ :=
          (((he_sm k).mono (ℱ.le k)).aestronglyMeasurable.norm.pow 2).congr
            (ae_of_all _ fun _ ↦ rfl)
        rw [memLp_two_iff_integrable_sq_norm hm]
        have hint4 := (hint_moms k).2
        refine hint4.congr (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _), show (‖e k ω‖ ^ 2) ^ 2 = ‖e k ω‖ ^ 4 by ring,
          Real.norm_eq_abs, show |e k ω| ^ 4 = (|e k ω| ^ 2) ^ 2 by ring, sq_abs]; ring
      refine (he2.const_mul M).ae_eq (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, sq_abs]
    refine hsq.of_le (hrm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hM (sq_nonneg _))]
    have hq := hf_quad (x k ω)
    rw [show x k ω - xStar = e k ω from (he_eq k ω).symm,
      show x k ω = e k ω + xStar by linarith [he_eq k ω]] at hq
    exact hq
  have hξ_lp2 : ∀ k, MemLp (ξ k) 2 μ := fun k ↦
    (memLp_const (C : ℝ)).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hξ_bd k] with ω hω; simpa only [Real.norm_of_nonneg C.coe_nonneg] using hω)
  have hR_lp2 : ∀ n, MemLp (R n) 2 μ := fun n ↦
    ((he_lp4 n).mono_exponent (by norm_num) |>.const_mul _).sub
      (((memLp_finsetSum (range n) fun k _ ↦ hξ_lp2 k).const_mul _).const_mul _)
  have hr_l2_bd : ∀ k, Real.sqrt (∫ ω, r k ω ^ 2 ∂μ) ≤
      (M * Real.sqrt M₄) / ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := fun k ↦ by
    have hr2 : ∫ ω, r k ω ^ 2 ∂μ ≤ M ^ 2 * ∫ ω, e k ω ^ 4 ∂μ := by
      have hpt : ∀ ω, r k ω ^ 2 ≤ M ^ 2 * e k ω ^ 4 := fun ω ↦ by
        have hq := hf_quad (x k ω)
        rw [show f (x k ω) - a * (x k ω - xStar) = r k ω by
          dsimp [r, f₀]; rw [he_eq, sub_add_cancel]] at hq
        rw [← he_eq k ω] at hq
        calc r k ω ^ 2 = |r k ω| ^ 2 := (sq_abs _).symm
          _ ≤ (M * e k ω ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
          _ = M ^ 2 * e k ω ^ 4 := by ring
      exact (integral_mono (hr_lp2 k).integrable_sq ((hint_moms k).2.const_mul (M ^ 2)) hpt)
        |>.trans_eq (integral_const_mul _ _)
    have h1 := Real.sqrt_le_sqrt (hr2.trans (mul_le_mul_of_nonneg_left (hM₄ k) (sq_nonneg M)))
    have htk : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_div hM₄_nn,
      ← mul_div_assoc] at h1
    refine h1.trans_eq ?_
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htk.le]; norm_num
  have hR_bound : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (∫ ω, R n ω ^ 2 ∂μ) ≤
        ((γ - 1) * (C : ℝ) / a / ((n : ℝ) + γ - 1) +
          (Real.sqrt ((n : ℝ)) / ((n : ℝ) + γ - 1)) * (γ - 1) * |x₀ - xStar| +
          (Real.sqrt ((n : ℝ)) / ((n : ℝ) + γ - 1)) * (M * Real.sqrt M₄ / a) *
            (1 + ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (1 / 3 : ℝ))) := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hd_pos : (0 : ℝ) < (n : ℝ) + γ - 1 := by linarith
    have hR_eq : R n = fun ω ↦
        (((1 - γ) / ((n : ℝ) + γ - 1)) * Main n ω +
          (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * ((γ - 1) * (x₀ - xStar))) +
          (-(Real.sqrt (n : ℝ) / (a * ((n : ℝ) + γ - 1))) * ∑ k ∈ range n, r k ω) := by
      ext ω
      dsimp [R, Main]
      have hn_ne : (n : ℝ) + γ - 1 ≠ 0 := hd_pos.ne'
      have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have ha_ne : a ≠ 0 := ha.ne'
      have he_eq' : e n ω = ((γ - 1) * (x₀ - xStar) - (1 / a) * ∑ k ∈ range n, r k ω -
          (1 / a) * ∑ k ∈ range n, ξ k ω) / ((n : ℝ) + γ - 1) :=
        eq_div_of_mul_eq hn_ne (by rw [mul_comm]; exact htele n ω)
      rw [he_eq']
      have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      field_simp
      rw [show Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) by exact Real.sq_sqrt hn_pos.le]
      ring
    let T₁ : Ω → ℝ := fun ω ↦ ((1 - γ) / ((n : ℝ) + γ - 1)) * Main n ω
    let T₂ : Ω → ℝ := fun _ ↦ (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * ((γ - 1) * (x₀ - xStar))
    let T₃ : Ω → ℝ := fun ω ↦ -(Real.sqrt (n : ℝ) / (a * ((n : ℝ) + γ - 1))) * ∑ k ∈ range n, r k ω
    have hT₁_lp : MemLp T₁ 2 μ :=
      ((((memLp_finsetSum (range n) fun k _ ↦ hξ_lp2 k).const_mul _).const_mul _).const_mul _)
    have hT₂_lp : MemLp T₂ 2 μ := memLp_const _
    have hT₃_lp : MemLp T₃ 2 μ :=
      (memLp_finsetSum (range n) fun k _ ↦ hr_lp2 k).const_mul _
    have hsplit : Real.sqrt (∫ ω, R n ω ^ 2 ∂μ) ≤
        Real.sqrt (∫ ω, T₁ ω ^ 2 ∂μ) + Real.sqrt (∫ ω, T₂ ω ^ 2 ∂μ) +
          Real.sqrt (∫ ω, T₃ ω ^ 2 ∂μ) := by
      have heq : R n = fun ω ↦ (T₁ ω + T₂ ω) + T₃ ω := hR_eq
      rw [heq]
      exact (l2_add_sqrt_le (hT₁_lp.add hT₂_lp) hT₃_lp).trans
        (add_le_add (l2_add_sqrt_le hT₁_lp hT₂_lp) le_rfl)
    have hM_sq : ∫ ω, Main n ω ^ 2 ∂μ ≤ ((C : ℝ) / a) ^ 2 := by
      have heq : (fun ω ↦ Main n ω ^ 2) =
          fun ω ↦ (-(1 / a) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 * (∑ k ∈ range n, ξ k ω) ^ 2 := by
        ext ω; simp only [Main]; ring
      obtain ⟨_, hms⟩ := martingale_diff_sum_integral_sq_le hξ_m hξ_zero C.coe_nonneg hξ_bd n
      rw [heq, integral_const_mul]
      calc (-(1 / a) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 * ∫ ω, (∑ k ∈ range n, ξ k ω) ^ 2 ∂μ
          ≤ (-(1 / a) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 * ((n : ℝ) * (C : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hms (sq_nonneg _)
        _ = ((C : ℝ) / a) ^ 2 := by
            rw [mul_pow, neg_sq, inv_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne', ha.ne']
    have hT₁_bd : Real.sqrt (∫ ω, T₁ ω ^ 2 ∂μ) ≤ (γ - 1) * (C : ℝ) / a / ((n : ℝ) + γ - 1) := by
      have heq : (fun ω ↦ T₁ ω ^ 2) =
          fun ω ↦ ((1 - γ) / ((n : ℝ) + γ - 1)) ^ 2 * Main n ω ^ 2 := by
        ext ω; simp only [T₁]; ring
      rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        abs_div, abs_of_pos hd_pos, show |1 - γ| = γ - 1 by rw [abs_of_nonpos (by linarith)]; ring]
      have hms := Real.sqrt_le_sqrt hM_sq
      rw [Real.sqrt_sq (by positivity)] at hms
      exact (mul_le_mul_of_nonneg_left hms (div_nonneg (by linarith) hd_pos.le)).trans_eq
        (by ring)
    have hT₂_bd : Real.sqrt (∫ ω, T₂ ω ^ 2 ∂μ) ≤
        (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * (γ - 1) * |x₀ - xStar| := by
      dsimp [T₂]
      rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        Real.sqrt_sq_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hd_pos.le),
        abs_of_nonneg (by linarith : 0 ≤ γ - 1)]
      exact le_of_eq (by ring)
    have hT₃_bd : Real.sqrt (∫ ω, T₃ ω ^ 2 ∂μ) ≤
        (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * (M * Real.sqrt M₄ / a) *
          (1 + ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (1 / 3 : ℝ)) := by
      have hc_nn : 0 ≤ Real.sqrt (n : ℝ) / (a * ((n : ℝ) + γ - 1)) := by positivity
      have heq : (fun ω ↦ T₃ ω ^ 2) =
          fun ω ↦ (-(Real.sqrt (n : ℝ) / (a * ((n : ℝ) + γ - 1)))) ^ 2 *
            (∑ k ∈ range n, r k ω) ^ 2 := by
        ext ω; simp only [T₃]; ring
      rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), neg_sq, Real.sqrt_sq hc_nn]
      have hl2 := l2_sum_sqrt_le (range n) r fun k _ ↦ hr_lp2 k
      have hsum : ∑ k ∈ range n, Real.sqrt (∫ ω, r k ω ^ 2 ∂μ) ≤
          (M * Real.sqrt M₄) * (1 + ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (1 / 3 : ℝ)) := by
        have h1 : ∑ k ∈ range n, Real.sqrt (∫ ω, r k ω ^ 2 ∂μ) ≤
            ∑ k ∈ range n, (M * Real.sqrt M₄) * ((k : ℝ) + 1) ^ (1 / 3 - 1 : ℝ) := by
          refine sum_le_sum fun k _ ↦ (hr_l2_bd k).trans ?_
          rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show (1 / 3 - 1 : ℝ) = -(2 / 3 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
            (by linarith) (by norm_num)
        rw [← mul_sum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (sum_rpow_sub_one_le (by norm_num) (by norm_num) n) (by positivity))
      exact (mul_le_mul_of_nonneg_left (hl2.trans hsum) hc_nn).trans_eq (by field_simp)
    linarith [hsplit, hT₁_bd, hT₂_bd, hT₃_bd]
  have htend_R_rhs : Tendsto (fun n : ℕ ↦
      ((γ - 1) * (C : ℝ) / a / ((n : ℝ) + γ - 1) +
        (Real.sqrt ((n : ℝ)) / ((n : ℝ) + γ - 1)) * (γ - 1) * |x₀ - xStar| +
        (Real.sqrt ((n : ℝ)) / ((n : ℝ) + γ - 1)) * (M * Real.sqrt M₄ / a) *
          (1 + ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (1 / 3 : ℝ)))) atTop (𝓝 0) := by
    have h_inv_n : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ - 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds |>.atTop_add
        tendsto_const_nhds).inv_tendsto_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (γ - 1) * (C : ℝ) / a / ((n : ℝ) + γ - 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h_inv_n
    have h_sqrt_n : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1) =
            (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / ((n : ℝ) + γ - 1)) := by
        refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
        field_simp [(Real.sqrt_pos.mpr hn0).ne']
        rw [Real.sq_sqrt hn0.le]
      have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + γ - 1)) atTop (𝓝 1) := by
        have heq' : ∀ᶠ n : ℕ in atTop,
            (n : ℝ) / ((n : ℝ) + γ - 1) = (1 + (γ - 1) / (n : ℝ))⁻¹ := by
          refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp; ring
        have ht : Tendsto (fun n : ℕ ↦ (1 + (γ - 1) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds (x := γ - 1) |>.div_atTop tendsto_natCast_atTop_atTop)
          simpa using this.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
        exact ht.congr' (EventuallyEq.symm heq')
      have hsq_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
            simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]).inv_tendsto_atTop
      simpa only [zero_mul] using (hsq_inv.mul hrat).congr' (EventuallyEq.symm heq)
    have h2 : Tendsto (fun n : ℕ ↦
        (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * (γ - 1) * |x₀ - xStar|) atTop (𝓝 0) := by
      simpa only [zero_mul] using (h_sqrt_n.mul tendsto_const_nhds).mul tendsto_const_nhds
    have h3_pow : Tendsto (fun n : ℕ ↦
        (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * ((n : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * ((n : ℝ) + 1) ^ (1 / 3 : ℝ) =
            ((n : ℝ) / ((n : ℝ) + γ - 1)) * ((1 + (1 : ℝ) / (n : ℝ)) ^ (1 / 3 : ℝ)) *
              (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
        refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have hn1 : (n : ℝ) + 1 = (n : ℝ) * (1 + (1 : ℝ) / (n : ℝ)) := by field_simp
        rw [hn1, Real.mul_rpow hn0.le (by positivity), Real.sqrt_eq_rpow]
        have hcomb : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) =
            (n : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
          conv_rhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
        calc (n : ℝ) ^ (1 / 2 : ℝ) / ((n : ℝ) + γ - 1) *
              ((n : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ))
            = (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) / ((n : ℝ) + γ - 1)) *
                (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ) := by ring
          _ = (((n : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) / ((n : ℝ) + γ - 1)) *
                (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ) := by rw [hcomb]
          _ = ((n : ℝ) / ((n : ℝ) + γ - 1)) * (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ) *
                (n : ℝ) ^ (-(1 / 6 : ℝ)) := by ring
      have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + γ - 1)) atTop (𝓝 1) := by
        have heq' : ∀ᶠ n : ℕ in atTop,
            (n : ℝ) / ((n : ℝ) + γ - 1) = (1 + (γ - 1) / (n : ℝ))⁻¹ := by
          refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp; ring
        have ht : Tendsto (fun n : ℕ ↦ (1 + (γ - 1) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds (x := γ - 1) |>.div_atTop tendsto_natCast_atTop_atTop)
          simpa using this.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
        exact ht.congr' (EventuallyEq.symm heq')
      have hbase : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (𝓝 1) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
        simpa only [add_zero, Real.one_rpow] using
          h0.rpow_const (p := (1 / 3 : ℝ)) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      have hdec : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_one, mul_zero] using
        ((hrat.mul hbase).mul hdec).congr' (EventuallyEq.symm heq)
    have h3 : Tendsto (fun n : ℕ ↦
        (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * (M * Real.sqrt M₄ / a) *
          (1 + ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (1 / 3 : ℝ))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦
          (Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * (M * Real.sqrt M₄ / a) *
            (1 + ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (1 / 3 : ℝ))) =
          fun n : ℕ ↦ (M * Real.sqrt M₄ / a) *
            ((Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) +
              3 * ((Real.sqrt (n : ℝ) / ((n : ℝ) + γ - 1)) * ((n : ℝ) + 1) ^ (1 / 3 : ℝ))) := by
        ext n; ring
      rw [heq]
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.mul (h_sqrt_n.add (tendsto_const_nhds.mul h3_pow))
    simpa only [add_zero] using (h1.add h2).add h3
  have htend_R_sqrt : Tendsto (fun n ↦ Real.sqrt (∫ ω, R n ω ^ 2 ∂μ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_R_rhs
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (eventually_atTop.mpr ⟨1, hR_bound⟩)
  have htend_R_sq : Tendsto (fun n ↦ ∫ ω, R n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpow := htend_R_sqrt.pow 2
    rw [zero_pow two_ne_zero] at hpow
    exact hpow.congr fun n ↦ Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
  have hR_im : TendstoInMeasure μ R atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_integral_sq_tendsto_zero (fun n ↦ (hR_lp2 n).aestronglyMeasurable)
      (fun n ↦ (hR_lp2 n).integrable_sq) htend_R_sq
  have hslutsky := hclt_scaled.add_of_tendstoInMeasure_const hR_im
    (fun n ↦ (hR_lp2 n).aestronglyMeasurable.aemeasurable)
  refine hslutsky.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp only [Pi.add_apply, R, Main, he_eq]; ring
  · simp only [id_eq, add_zero]

/-- **Polyak–Ruppert averaging CLT for linear stochastic approximation (`8.08`).**
Along `x (k + 1) = x k - η k * (a * (x k - x*) + ξ k)` with `η k = c_η / (k + γ)^α`
(`0 < α < 1`, `γ ≥ 1`, `c_η > 0`), Abel summation eliminates the step-difference and boundary
remainders in `L²`, yielding `√n * ((1/n) ∑_{k < n} x k - x*) →_d N(0, v / a^2)` ([polyak1992]).
This differs from [polyak1992] Theorem 1 by specializing to 1D strongly monotone linear drift with
bounded martingale difference noise whose averaged predictable variance converges in
probability to `v`. -/
@[main_result,
  cite polyak1992 "Theorem 1, asymptotic normality of averaged linear SA" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inDistribution)
    (rate := "Asymptotic normality √n(x̄_n - x*) →_d N(0, v/a^2)")]
theorem polyak_ruppert_linear_asymptotic_normality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {xStar a c_η γ α : ℝ} (C v : ℝ≥0)
    (ha : 0 < a) (hc_η : 0 < c_η) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    {ξ : ℕ → Ω → ℝ} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (hξ_var : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ predictableVariance μ ℱ ξ n ω / (n : ℝ)) atTop (fun _ ↦ (v : ℝ)))
    (x₀ : ℝ) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro (fun z ↦ a * (z - xStar)) η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, x k ω
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (xBar n ω - xStar))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk ((1 / a) ^ 2) (sq_nonneg _) * v)) := by
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let x := robbinsMonro (fun z ↦ a * (z - xStar)) η ξ (fun _ ↦ x₀)
  let xBar : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, x k ω
  let f₀ : ℝ → ℝ := fun z ↦ a * z
  let e := robbinsMonro f₀ η ξ (fun _ ↦ x₀ - xStar)
  have he_eq : ∀ n ω, e n ω = x n ω - xStar := fun n ω ↦ by
    induction n with
    | zero => simp only [e, x, robbinsMonro_zero]
    | succ k ih =>
      simp only [e, x, robbinsMonro_succ, smul_eq_mul]
      change e k ω - η k * (a * e k ω + ξ k ω) =
        x k ω - η k * (a * (x k ω - xStar) + ξ k ω) - xStar
      rw [ih]; ring
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp [η]
    exact div_nonneg hc_η.le (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _)
  have hf₀_cont : Continuous f₀ := continuous_const_mul a
  have hf₀_mono : ∀ z, a * z ^ 2 ≤ z * f₀ z := fun z ↦ by dsimp [f₀]; nlinarith
  have hf₀_lip : ∀ z, |f₀ z| ≤ a * |z| := fun z ↦ by
    dsimp [f₀]; rw [abs_mul, abs_of_pos ha]
  obtain ⟨_, h_quad, _⟩ := scalar_sgd_step_moments hf₀_cont ha ha.le C.coe_nonneg
    hf₀_mono hf₀_lip η hη_nn ξ (x₀ - xStar) hξ_m hξ_zero hξ_bd
  obtain ⟨_, he_lp4⟩ := scalar_sgd_regularity_memLp4 hf₀_cont ha.le
    (fun z ↦ by simpa only [Real.norm_eq_abs] using hf₀_lip z) η ξ (x₀ - xStar)
    hξ_m C.coe_nonneg hξ_bd
  have he_lp2 : ∀ k, MemLp (e k) 2 μ := fun k ↦ (he_lp4 k).mono_exponent (by norm_num)
  have htend_η : Tendsto η atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := c_η)).mul hpow.inv_tendsto_atTop
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by simp only [η, Pi.inv_apply, div_eq_mul_inv]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend_η.eventually_le_const (inv_pos.mpr ha))
  have hrec : ∀ k ≥ K₀, ∫ ω, e (k + 1) ω ^ 2 ∂μ ≤
      (1 - (a * c_η) / ((k : ℝ) + γ) ^ α) * ∫ ω, e k ω ^ 2 ∂μ +
        (c_η ^ 2 * (C : ℝ) ^ 2) / ((k : ℝ) + γ) ^ (α + α) := fun k hk ↦ by
    have hηa : a ^ 2 * η k ^ 2 ≤ a * η k := by
      have h1 : η k ≤ a⁻¹ := hK₀ k hk
      have hmul1 : a * η k ≤ 1 := by
        calc a * η k ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left h1 ha.le
          _ = 1 := mul_inv_cancel₀ ha.ne'
      calc a ^ 2 * η k ^ 2 = (a * η k) * (a * η k) := by ring
        _ ≤ (a * η k) * 1 := mul_le_mul_of_nonneg_left hmul1 (mul_nonneg ha.le (hη_nn k))
        _ = a * η k := mul_one _
    have h2 := h_quad k
    have hc : 1 - 2 * a * η k + a ^ 2 * η k ^ 2 ≤ 1 - a * η k := by linarith
    have hη2 : η k ^ 2 = c_η ^ 2 / ((k : ℝ) + γ) ^ (α + α) := by
      dsimp [η]; rw [div_pow, ← Real.rpow_natCast (((k : ℝ) + γ) ^ α) 2,
        ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      congr 2; ring
    refine h2.trans (add_le_add (mul_le_mul_of_nonneg_right hc
      (integral_nonneg fun ω ↦ sq_nonneg _)) (le_of_eq (by rw [hη2]))) |>.trans_eq (by
        dsimp [η]; ring)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := sa_rpow_moment_bound hα0 hα0 hα1 hγ (mul_pos ha hc_η)
    (by positivity : 0 ≤ c_η ^ 2 * (C : ℝ) ^ 2)
    (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _) K₀ hrec
  obtain ⟨hT_int, htend_T⟩ := abel_summation_remainder_L2 he_lp2 hc_η hγ hα0 hα1 hM₂_nn hM₂
  have hclt_base : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) :=
    bounded_martingale_difference_central_limit_of_variance_average hξ_m hξ_zero C v hξ_bd hξ_var
  have hclt_scaled : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -(1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk ((1 / a) ^ 2) (sq_nonneg _) * v)) := by
    have h := tendstoInDistribution_const_mul_gaussian hclt_base (-(1 / a))
    simpa only [neg_sq] using h
  let Main : ℕ → Ω → ℝ := fun n ω ↦ -(1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω)
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (e k ω - e (k + 1) ω) / η k)
  have hR_lp2 : ∀ n, MemLp (R n) 2 μ := fun n ↦
    ((memLp_finsetSum (range n) fun k _ ↦
      memLp_div_const_real ((he_lp2 k).sub (he_lp2 (k + 1))) (η k)).const_mul _).const_mul _
  have htend_R_sq : Tendsto (fun n ↦ ∫ ω, R n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ ω, R n ω ^ 2 ∂μ) =
        fun n : ℕ ↦ (1 / a) ^ 2 * ∫ ω, ((Real.sqrt (n : ℝ))⁻¹ *
          ∑ k ∈ range n, (e k ω - e (k + 1) ω) / η k) ^ 2 ∂μ := by
      ext n
      rw [← integral_const_mul]
      congr 1; ext ω; dsimp [R]; ring
    rw [heq]
    simpa only [mul_zero] using tendsto_const_nhds.mul htend_T
  have hR_im : TendstoInMeasure μ R atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_integral_sq_tendsto_zero (fun n ↦ (hR_lp2 n).aestronglyMeasurable)
      (fun n ↦ (hR_lp2 n).integrable_sq) htend_R_sq
  have hslutsky := hclt_scaled.add_of_tendstoInMeasure_const hR_im
    (fun n ↦ (hR_lp2 n).aestronglyMeasurable.aemeasurable)
  refine hslutsky.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · cases n with
    | zero => dsimp [Main, R]; simp
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne'
      have hsum_e : ∑ k ∈ range (m + 1), e k ω =
          (1 / a) * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
            (1 / a) * ∑ k ∈ range (m + 1), ξ k ω := by
        have hpt : ∀ k : ℕ, e k ω = (1 / a) * ((e k ω - e (k + 1) ω) / η k) - (1 / a) * ξ k ω :=
          fun k ↦ by
            have hη0 : η k ≠ 0 := by
              dsimp [η]
              exact (div_pos hc_η
                (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) α)).ne'
            have hdef : e (k + 1) ω = e k ω - η k * (a * e k ω + ξ k ω) := by
              simp only [e, f₀, robbinsMonro_succ, smul_eq_mul]
            rw [hdef]; field_simp [ha.ne', hη0]; ring
        calc ∑ k ∈ range (m + 1), e k ω
            = ∑ k ∈ range (m + 1), ((1 / a) * ((e k ω - e (k + 1) ω) / η k) - (1 / a) * ξ k ω) :=
              sum_congr rfl fun k _ ↦ hpt k
          _ = 1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω := by
              rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      have hxbar : xBar (m + 1) ω - xStar = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), e k ω := by
        dsimp [xBar]
        have hsum_eq : ∑ k ∈ range (m + 1), x k ω - ((m + 1 : ℕ) : ℝ) * xStar =
            ∑ k ∈ range (m + 1), e k ω := by
          have : ∑ k ∈ range (m + 1), xStar = ((m + 1 : ℕ) : ℝ) * xStar := by
            simp [nsmul_eq_mul]
          rw [← this, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ ↦ (he_eq k ω).symm
        calc ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), x k ω - xStar
            = ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ range (m + 1), x k ω - ((m + 1 : ℕ) : ℝ) * xStar) := by
              field_simp [hm_pos.ne']
          _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), e k ω := by rw [hsum_eq]
      change -(1 / a) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range (m + 1), ξ k ω) +
          (1 / a) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
            ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * (xBar (m + 1) ω - xStar)
      rw [hxbar, hsum_e]
      have hsr : Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ =
          (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hm1 : ((m + 1 : ℕ) : ℝ) =
            Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          (Real.mul_self_sqrt hm_pos.le).symm
        conv_lhs => rhs; arg 1; rw [hm1]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      calc -(1 / a) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range (m + 1), ξ k ω) +
            1 / a * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k)
          = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              (1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω) := by ring
        _ = (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) *
              (1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω) := by rw [hsr]
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ *
              (1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω)) := by ring
  · simp only [id_eq, add_zero]

/-- **Polyak–Ruppert averaging CLT for nonlinear stochastic approximation (`8.08`).**
Along nonlinear stochastic approximation `x (k + 1) = x k - η k * (f (x k) + ξ k)` with stepsizes
`η k = c_η / (k + γ)^α` (`1 / 2 < α < 1`), continuous strongly monotone drift `f`
(`(x - x*) * f x ≥ μ_f * (x - x*)^2`), linear growth `|f x| ≤ L * |x - x*|`, and local quadratic
remainder `|f x - a * (x - x*)| ≤ M * (x - x*)^2`, fourth-moment control
`E[(x k - x*)^4] = O(k^{-2α})`
makes the quadratic Taylor sum `O(n^{1/2 - α}) → 0` in `L²` while Abel summation eliminates the
step-difference terms (`O(n^{(α-1)/2}) → 0`), yielding
`√n * ((1/n) ∑_{k < n} x k - x*) →_d N(0, v / a^2)` ([polyak1992]). This differs from
[polyak1992] Theorem 2 by treating 1D strongly monotone nonlinear drift with bounded martingale
difference noise whose averaged predictable variance converges in probability to `v`. -/
@[main_result,
  cite polyak1992 "Theorem 2, asymptotic normality of averaged nonlinear SA" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inDistribution)
    (rate := "Asymptotic normality √n(x̄_n - x*) →_d N(0, v/a^2)")]
theorem polyak_ruppert_nonlinear_asymptotic_normality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : ℝ → ℝ} {xStar a μ_f L M c_η γ α : ℝ} (C v : ℝ≥0)
    (hf_cont : Continuous f)
    (ha : 0 < a) (hμ_f : 0 < μ_f) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hc_η : 0 < c_η) (hγ : 1 ≤ γ) (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hf_mono : ∀ x, μ_f * (x - xStar) ^ 2 ≤ (x - xStar) * f x)
    (hf_lip : ∀ x, |f x| ≤ L * |x - xStar|)
    (hf_quad : ∀ x, |f x - a * (x - xStar)| ≤ M * (x - xStar) ^ 2)
    {ξ : ℕ → Ω → ℝ} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (hξ_var : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ predictableVariance μ ℱ ξ n ω / (n : ℝ)) atTop (fun _ ↦ (v : ℝ)))
    (x₀ : ℝ) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro f η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, x k ω
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (xBar n ω - xStar))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk ((1 / a) ^ 2) (sq_nonneg _) * v)) := by
  have hα0 : 0 < α := by linarith
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let x := robbinsMonro f η ξ (fun _ ↦ x₀)
  let xBar : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, x k ω
  let f₀ : ℝ → ℝ := fun z ↦ f (z + xStar)
  have hf₀_cont : Continuous f₀ := hf_cont.comp (continuous_add_const xStar)
  have hf₀_mono : ∀ z, μ_f * z ^ 2 ≤ z * f₀ z := fun z ↦ by
    simpa only [f₀, add_sub_cancel_right] using hf_mono (z + xStar)
  have hf₀_lip : ∀ z, |f₀ z| ≤ L * |z| := fun z ↦ by
    simpa only [f₀, add_sub_cancel_right] using hf_lip (z + xStar)
  let e := robbinsMonro f₀ η ξ (fun _ ↦ x₀ - xStar)
  have he_eq : ∀ n ω, e n ω = x n ω - xStar := fun n ω ↦ by
    induction n with
    | zero => simp only [e, x, robbinsMonro_zero]
    | succ k ih =>
      simp only [e, x, robbinsMonro_succ, smul_eq_mul]
      change e k ω - η k * (f₀ (e k ω) + ξ k ω) = x k ω - η k * (f (x k ω) + ξ k ω) - xStar
      rw [ih]; dsimp [f₀]; rw [sub_add_cancel]; ring
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp [η]
    exact div_nonneg hc_η.le (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _)
  obtain ⟨hint_moms, h_quad, h_four⟩ := scalar_sgd_step_moments hf₀_cont hμ_f hL C.coe_nonneg
    hf₀_mono hf₀_lip η hη_nn ξ (x₀ - xStar) hξ_m hξ_zero hξ_bd
  obtain ⟨he_sm, he_lp4⟩ := scalar_sgd_regularity_memLp4 hf₀_cont hL
    (fun z ↦ by simpa only [Real.norm_eq_abs] using hf₀_lip z) η ξ (x₀ - xStar)
    hξ_m C.coe_nonneg hξ_bd
  have he_lp2 : ∀ k, MemLp (e k) 2 μ := fun k ↦ (he_lp4 k).mono_exponent (by norm_num)
  have htend_η : Tendsto η atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := c_η)).mul hpow.inv_tendsto_atTop
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by simp only [η, Pi.inv_apply, div_eq_mul_inv]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (htend_η.eventually_le_const (div_pos hμ_f (by positivity : 0 < 8 * (L ^ 2 + 1))))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    (htend_η.eventually_le_const (div_pos one_pos (by positivity : 0 < 8 * μ_f)))
  let K₀ := max K₁ K₂
  have h2_rec : ∀ k ≥ K₀, ∫ ω, e (k + 1) ω ^ 2 ∂μ ≤
      (1 - (μ_f * c_η) / ((k : ℝ) + γ) ^ α) * ∫ ω, e k ω ^ 2 ∂μ +
        (c_η ^ 2 * (C : ℝ) ^ 2) / ((k : ℝ) + γ) ^ (α + α) := fun k hk ↦ by
    have hηL : L ^ 2 * η k ≤ μ_f := by
      have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
      have hpos : 0 < 8 * (L ^ 2 + 1) := by positivity
      calc L ^ 2 * η k ≤ 8 * (L ^ 2 + 1) * η k :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) (hη_nn k)
        _ ≤ μ_f := (mul_le_mul_of_nonneg_left h1 hpos.le).trans_eq (mul_div_cancel₀ _ hpos.ne')
    have hc : 1 - 2 * μ_f * η k + L ^ 2 * η k ^ 2 ≤ 1 - μ_f * η k := by
      have : L ^ 2 * η k ^ 2 ≤ μ_f * η k := by
        calc L ^ 2 * η k ^ 2 = (L ^ 2 * η k) * η k := by ring
          _ ≤ μ_f * η k := mul_le_mul_of_nonneg_right hηL (hη_nn k)
      linarith
    have hη2 : η k ^ 2 = c_η ^ 2 / ((k : ℝ) + γ) ^ (α + α) := by
      dsimp [η]; rw [div_pow, ← Real.rpow_natCast (((k : ℝ) + γ) ^ α) 2,
        ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      congr 2; ring
    exact (h_quad k).trans (add_le_add (mul_le_mul_of_nonneg_right hc
      (integral_nonneg fun ω ↦ sq_nonneg _)) (le_of_eq (by rw [hη2]))) |>.trans_eq (by
        dsimp [η]; ring)
  have h4_rec : ∀ k ≥ K₀, ∫ ω, e (k + 1) ω ^ 4 ∂μ ≤
      (1 - (2 * μ_f * c_η) / ((k : ℝ) + γ) ^ α) * ∫ ω, e k ω ^ 4 ∂μ +
        (33 * (C : ℝ) ^ 4 * c_η ^ 3 / μ_f) / ((k : ℝ) + γ) ^ (2 * α + α) := fun k hk ↦ by
    have hηL : 8 * L ^ 2 * η k ≤ μ_f := by
      have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
      have hpos : 0 < 8 * (L ^ 2 + 1) := by positivity
      calc 8 * L ^ 2 * η k ≤ 8 * (L ^ 2 + 1) * η k :=
            mul_le_mul_of_nonneg_right (by linarith) (hη_nn k)
        _ ≤ μ_f := (mul_le_mul_of_nonneg_left h1 hpos.le).trans_eq (mul_div_cancel₀ _ hpos.ne')
    have hημ : 8 * μ_f * η k ≤ 1 := by
      have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
      have hpos : 0 < 8 * μ_f := by positivity
      exact (mul_le_mul_of_nonneg_left h2 hpos.le).trans_eq (mul_div_cancel₀ 1 hpos.ne')
    have hη3 : η k ^ 3 = c_η ^ 3 / ((k : ℝ) + γ) ^ (2 * α + α) := by
      dsimp [η]; rw [div_pow, ← Real.rpow_natCast (((k : ℝ) + γ) ^ α) 3,
        ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      congr 2; ring
    refine (h_four k hηL hημ).trans_eq ?_
    rw [hη3]; dsimp [η]; ring
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := sa_rpow_moment_bound hα0 hα0 hα1 hγ (mul_pos hμ_f hc_η)
    (by positivity : 0 ≤ c_η ^ 2 * (C : ℝ) ^ 2)
    (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _) K₀ h2_rec
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := sa_rpow_moment_bound (s := fun k ↦ ∫ ω, e k ω ^ 4 ∂μ)
    (mul_pos two_pos hα0) hα0 hα1 hγ (mul_pos (mul_pos two_pos hμ_f) hc_η)
    (by positivity : 0 ≤ 33 * (C : ℝ) ^ 4 * c_η ^ 3 / μ_f)
    (fun k ↦ integral_nonneg fun ω ↦ by positivity) K₀ h4_rec
  obtain ⟨_, htend_T⟩ := abel_summation_remainder_L2 he_lp2 hc_η hγ hα0 hα1 hM₂_nn hM₂
  let r : ℕ → Ω → ℝ := fun k ω ↦ f₀ (e k ω) - a * e k ω
  have hr_lp2 : ∀ k, MemLp (r k) 2 μ := fun k ↦ by
    have hrm : StronglyMeasurable[ℱ k] (r k) :=
      (hf₀_cont.comp_stronglyMeasurable (he_sm k)).sub ((he_sm k).const_mul a)
    have hsq : MemLp (fun ω ↦ M * e k ω ^ 2) 2 μ := by
      have he2 : MemLp (fun ω ↦ ‖e k ω‖ ^ 2) 2 μ := by
        have hm : AEStronglyMeasurable (fun ω ↦ ‖e k ω‖ ^ 2) μ :=
          (((he_sm k).mono (ℱ.le k)).aestronglyMeasurable.norm.pow 2).congr
            (ae_of_all _ fun _ ↦ rfl)
        rw [memLp_two_iff_integrable_sq_norm hm]
        exact (hint_moms k).2.congr (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (sq_nonneg _), show (‖e k ω‖ ^ 2) ^ 2 = ‖e k ω‖ ^ 4 by ring,
            Real.norm_eq_abs, show |e k ω| ^ 4 = (|e k ω| ^ 2) ^ 2 by ring, sq_abs]; ring)
      refine (he2.const_mul M).ae_eq (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs, sq_abs])
    refine hsq.of_le (hrm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hM (sq_nonneg _))]
    have hq := hf_quad (x k ω)
    rw [show x k ω - xStar = e k ω from (he_eq k ω).symm,
      show x k ω = e k ω + xStar by linarith [he_eq k ω]] at hq
    exact hq
  have hr_l2_bd : ∀ k, Real.sqrt (∫ ω, r k ω ^ 2 ∂μ) ≤
      (M * Real.sqrt M₄) * ((k : ℝ) + γ) ^ (-α) := fun k ↦ by
    have hr2 : ∫ ω, r k ω ^ 2 ∂μ ≤ M ^ 2 * ∫ ω, e k ω ^ 4 ∂μ := by
      have hpt : ∀ ω, r k ω ^ 2 ≤ M ^ 2 * e k ω ^ 4 := fun ω ↦ by
        have hq := hf_quad (x k ω)
        rw [show f (x k ω) - a * (x k ω - xStar) = r k ω by
          dsimp [r, f₀]; rw [he_eq, sub_add_cancel]] at hq
        rw [← he_eq k ω] at hq
        calc r k ω ^ 2 = |r k ω| ^ 2 := (sq_abs _).symm
          _ ≤ (M * e k ω ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
          _ = M ^ 2 * e k ω ^ 4 := by ring
      exact (integral_mono (hr_lp2 k).integrable_sq ((hint_moms k).2.const_mul (M ^ 2)) hpt)
        |>.trans_eq (integral_const_mul _ _)
    have h1 := Real.sqrt_le_sqrt (hr2.trans (mul_le_mul_of_nonneg_left (hM₄ k) (sq_nonneg M)))
    have htk : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_div hM₄_nn,
      ← mul_div_assoc] at h1
    refine h1.trans_eq ?_
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul htk.le, div_eq_mul_inv, ← Real.rpow_neg htk.le]
    congr 2; ring
  let U : ℕ → Ω → ℝ := fun n ω ↦ -(1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, r k ω)
  have hU_lp2 : ∀ n, MemLp (U n) 2 μ := fun n ↦
    ((memLp_finsetSum (range n) fun k _ ↦ hr_lp2 k).const_mul _).const_mul _
  have hU_bound : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (∫ ω, U n ω ^ 2 ∂μ) ≤
        (M * Real.sqrt M₄ / a) * (1 + ((n : ℝ) + 1) ^ (1 - α) / (1 - α)) / Real.sqrt (n : ℝ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hc_nn : 0 ≤ (1 / a) * (Real.sqrt (n : ℝ))⁻¹ := by positivity
    have heq : (fun ω ↦ U n ω ^ 2) =
        fun ω ↦ ((1 / a) * (Real.sqrt (n : ℝ))⁻¹) ^ 2 * (∑ k ∈ range n, r k ω) ^ 2 := by
      ext ω; simp only [U]; ring
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nn]
    have hl2 := l2_sum_sqrt_le (range n) r fun k _ ↦ hr_lp2 k
    have hsum : ∑ k ∈ range n, Real.sqrt (∫ ω, r k ω ^ 2 ∂μ) ≤
        (M * Real.sqrt M₄) * (1 + ((n : ℝ) + 1) ^ (1 - α) / (1 - α)) := by
      have h1 : ∑ k ∈ range n, Real.sqrt (∫ ω, r k ω ^ 2 ∂μ) ≤
          ∑ k ∈ range n, (M * Real.sqrt M₄) * ((k : ℝ) + 1) ^ ((1 - α) - 1) := by
        refine sum_le_sum fun k _ ↦ (hr_l2_bd k).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show (1 - α) - 1 = -α by ring]
        exact Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by linarith) (neg_nonpos.mpr hα0.le)
      rw [← mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (sum_rpow_sub_one_le (sub_pos.mpr hα1) (by linarith) n) (by positivity))
    exact (mul_le_mul_of_nonneg_left (hl2.trans hsum) hc_nn).trans_eq (by ring)
  have htend_U_rhs : Tendsto (fun n : ℕ ↦
      (M * Real.sqrt M₄ / a) * (1 + ((n : ℝ) + 1) ^ (1 - α) / (1 - α)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have ht_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
          tendsto_natCast_atTop_atTop)).congr fun n ↦ by
            simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]
    have ht_pow : Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - α) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + 1) ^ (1 - α) / Real.sqrt (n : ℝ) =
            (1 + (1 : ℝ) / (n : ℝ)) ^ (1 - α) * (n : ℝ) ^ (1 / 2 - α) := by
        refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have hn1 : (n : ℝ) + 1 = (n : ℝ) * (1 + (1 : ℝ) / (n : ℝ)) := by field_simp
        rw [hn1, Real.mul_rpow hn0.le (by positivity), Real.sqrt_eq_rpow, div_eq_mul_inv,
          ← Real.rpow_neg hn0.le]
        calc (n : ℝ) ^ (1 - α) * (1 + (1 : ℝ) / (n : ℝ)) ^ (1 - α) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            = (1 + (1 : ℝ) / (n : ℝ)) ^ (1 - α) *
                ((n : ℝ) ^ (1 - α) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = (1 + (1 : ℝ) / (n : ℝ)) ^ (1 - α) * (n : ℝ) ^ (1 / 2 - α) := by
              rw [← Real.rpow_add hn0]; ring_nf
      have hbase : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ (1 - α)) atTop (𝓝 1) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
        simpa only [add_zero, Real.one_rpow] using
          h0.rpow_const (p := 1 - α) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      have hdec : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / 2 - α))).comp
          tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
            simp only [Function.comp_apply]; ring_nf
      simpa only [mul_zero] using (hbase.mul hdec).congr' (EventuallyEq.symm heq)
    have hsplit : (fun n : ℕ ↦ (M * Real.sqrt M₄ / a) *
          (1 + ((n : ℝ) + 1) ^ (1 - α) / (1 - α)) / Real.sqrt (n : ℝ)) =
        fun n : ℕ ↦ (M * Real.sqrt M₄ / a) * ((1 / Real.sqrt (n : ℝ)) +
          (1 - α)⁻¹ * (((n : ℝ) + 1) ^ (1 - α) / Real.sqrt (n : ℝ))) := by
      ext n; ring
    rw [hsplit]
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.mul (ht_inv.add (tendsto_const_nhds.mul ht_pow))
  have htend_U_sqrt : Tendsto (fun n ↦ Real.sqrt (∫ ω, U n ω ^ 2 ∂μ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_U_rhs
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) (eventually_atTop.mpr ⟨1, hU_bound⟩)
  have htend_U_sq : Tendsto (fun n ↦ ∫ ω, U n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpow := htend_U_sqrt.pow 2
    rw [zero_pow two_ne_zero] at hpow
    exact hpow.congr fun n ↦ Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
  let T : ℕ → Ω → ℝ := fun n ω ↦
    (1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (e k ω - e (k + 1) ω) / η k)
  let R : ℕ → Ω → ℝ := fun n ω ↦ T n ω + U n ω
  have hT_lp2 : ∀ n, MemLp (T n) 2 μ := fun n ↦
    ((memLp_finsetSum (range n) fun k _ ↦
      memLp_div_const_real ((he_lp2 k).sub (he_lp2 (k + 1))) (η k)).const_mul _).const_mul _
  have hR_lp2 : ∀ n, MemLp (R n) 2 μ := fun n ↦ (hT_lp2 n).add (hU_lp2 n)
  have htend_R_sq : Tendsto (fun n ↦ ∫ ω, R n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have hT_sq : Tendsto (fun n ↦ ∫ ω, T n ω ^ 2 ∂μ) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ∫ ω, T n ω ^ 2 ∂μ) =
          fun n : ℕ ↦ (1 / a) ^ 2 * ∫ ω, ((Real.sqrt (n : ℝ))⁻¹ *
            ∑ k ∈ range n, (e k ω - e (k + 1) ω) / η k) ^ 2 ∂μ := by
        ext n; rw [← integral_const_mul]; congr 1; ext ω; dsimp [T]; ring
      rw [heq]; simpa only [mul_zero] using tendsto_const_nhds.mul htend_T
    have hle : ∀ n, ∫ ω, R n ω ^ 2 ∂μ ≤ 2 * ∫ ω, T n ω ^ 2 ∂μ + 2 * ∫ ω, U n ω ^ 2 ∂μ := fun n ↦ by
      have hpt : ∀ ω, R n ω ^ 2 ≤ 2 * T n ω ^ 2 + 2 * U n ω ^ 2 := fun ω ↦ by
        dsimp [R]; nlinarith [sq_nonneg (T n ω - U n ω)]
      exact (integral_mono (hR_lp2 n).integrable_sq
        (((hT_lp2 n).integrable_sq.const_mul 2).add ((hU_lp2 n).integrable_sq.const_mul 2))
        hpt).trans_eq (by
          simp only [Pi.add_apply]
          rw [integral_add ((hT_lp2 n).integrable_sq.const_mul 2)
            ((hU_lp2 n).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul])
    have htop := (tendsto_const_nhds (x := (2 : ℝ))).mul hT_sq |>.add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul htend_U_sq)
    rw [mul_zero, add_zero] at htop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) hle
  have hclt_base : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) :=
    bounded_martingale_difference_central_limit_of_variance_average hξ_m hξ_zero C v hξ_bd hξ_var
  have hclt_scaled : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -(1 / a) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, ξ k ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (.mk ((1 / a) ^ 2) (sq_nonneg _) * v)) := by
    have h := tendstoInDistribution_const_mul_gaussian hclt_base (-(1 / a))
    simpa only [neg_sq] using h
  have hR_im : TendstoInMeasure μ R atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_integral_sq_tendsto_zero (fun n ↦ (hR_lp2 n).aestronglyMeasurable)
      (fun n ↦ (hR_lp2 n).integrable_sq) htend_R_sq
  have hslutsky := hclt_scaled.add_of_tendstoInMeasure_const hR_im
    (fun n ↦ (hR_lp2 n).aestronglyMeasurable.aemeasurable)
  refine hslutsky.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · cases n with
    | zero => dsimp [R, T, U]; simp
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsum_e : ∑ k ∈ range (m + 1), e k ω =
          (1 / a) * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
            (1 / a) * ∑ k ∈ range (m + 1), r k ω -
            (1 / a) * ∑ k ∈ range (m + 1), ξ k ω := by
        have hpt : ∀ k : ℕ,
            e k ω = (1 / a) * ((e k ω - e (k + 1) ω) / η k) - (1 / a) * r k ω - (1 / a) * ξ k ω :=
          fun k ↦ by
            have hη0 : η k ≠ 0 := by
              dsimp [η]
              exact (div_pos hc_η
                (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) α)).ne'
            have hdef : e (k + 1) ω = e k ω - η k * (f₀ (e k ω) + ξ k ω) := by
              simp only [e, robbinsMonro_succ, smul_eq_mul]
            have hf0 : f₀ (e k ω) = a * e k ω + r k ω := by dsimp [r]; ring
            rw [hdef, hf0]; field_simp [ha.ne', hη0]; ring
        calc ∑ k ∈ range (m + 1), e k ω
            = ∑ k ∈ range (m + 1),
                ((1 / a) * ((e k ω - e (k + 1) ω) / η k) - (1 / a) * r k ω - (1 / a) * ξ k ω) :=
              sum_congr rfl fun k _ ↦ hpt k
          _ = 1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), r k ω -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω := by
              rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      have hxbar : xBar (m + 1) ω - xStar = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), e k ω := by
        dsimp [xBar]
        have hsum_eq : ∑ k ∈ range (m + 1), x k ω - ((m + 1 : ℕ) : ℝ) * xStar =
            ∑ k ∈ range (m + 1), e k ω := by
          have : ∑ k ∈ range (m + 1), xStar = ((m + 1 : ℕ) : ℝ) * xStar := by
            simp [nsmul_eq_mul]
          rw [← this, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ ↦ (he_eq k ω).symm
        calc ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), x k ω - xStar
            = ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ range (m + 1), x k ω - ((m + 1 : ℕ) : ℝ) * xStar) := by
              field_simp [hm_pos.ne']
          _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), e k ω := by rw [hsum_eq]
      dsimp only
      rw [hxbar, hsum_e]
      dsimp [R, T, U]
      have hsr : Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ =
          (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hm1 : ((m + 1 : ℕ) : ℝ) =
            Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          (Real.mul_self_sqrt hm_pos.le).symm
        conv_lhs => rhs; arg 1; rw [hm1]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      calc -(1 / a) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range (m + 1), ξ k ω) +
            (1 / a * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
                ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k) +
              -(1 / a) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range (m + 1), r k ω))
          = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              (1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), r k ω -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω) := by ring
        _ = (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) *
              (1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), r k ω -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω) := by rw [hsr]
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ *
              (1 / a * ∑ k ∈ range (m + 1), (e k ω - e (k + 1) ω) / η k -
                1 / a * ∑ k ∈ range (m + 1), r k ω -
                1 / a * ∑ k ∈ range (m + 1), ξ k ω)) := by ring
  · simp only [id_eq, add_zero]

/-- **Hilbert-space directional Polyak–Ruppert CLT (`8.08`).**
Along `x (k + 1) = x k - η k • (A (x k - x*) + ξ k)` in a real Hilbert space `E` with strongly
monotone linear operator `A : E →L[ℝ] E` (`κ * ‖v‖^2 ≤ ⟪A v, v⟫_ℝ`) and stepsizes
`η k = c_η / (k + γ)^α` (`0 < α < 1`), for any test direction `u : E` and adjoint solution
`w : E` satisfying `∀ z, ⟪w, A z⟫_ℝ = ⟪u, z⟫_ℝ`, if the directional martingale difference noise
`⟪w, ξ k⟫_ℝ` is bounded and its averaged predictable variance converges in probability to `v`,
then `√n * ⟪u, x̄ n - x*⟫_ℝ →_d N(0, v)` ([polyak1992]). This differs from [polyak1992]
Theorem 1 by stating the directional weak convergence along arbitrary Hilbert-space projections
`u = A^* w` via the martingale variance-average CLT. -/
@[main_result,
  cite polyak1992 "Theorem 1, directional asymptotic normality in Hilbert space"
    (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := robbinsMonro) (mode := inDistribution)
    (rate := "Directional asymptotic normality √n⟪u, x̄_n - x*⟫ →_d N(0, v)")]
theorem polyak_ruppert_hilbert_directional_clt
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {A : E →L[ℝ] E} {xStar u w : E} {κ L c_η γ α : ℝ} (C v : ℝ≥0)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hc_η : 0 < c_η) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (hA_mono : ∀ z, κ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (hA_lip : ∀ z, ‖A z‖ ≤ L * ‖z‖)
    (hw : ∀ z, ⟪w, A z⟫_ℝ = ⟪u, z⟫_ℝ)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (hξ_var : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ predictableVariance μ ℱ (fun k ω' ↦ ⟪w, ξ k ω'⟫_ℝ) n ω / (n : ℝ))
      atTop (fun _ ↦ (v : ℝ)))
    (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro (fun z ↦ A (z - xStar)) η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → E := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * ⟪u, xBar n ω - xStar⟫_ℝ)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) := by
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let x := robbinsMonro (fun z ↦ A (z - xStar)) η ξ (fun _ ↦ x₀)
  let xBar : ℕ → Ω → E := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω
  obtain ⟨hreg, M₂, hM₂_nn, hM₂⟩ := hilbert_sgd_moment_two hκ hL C.coe_nonneg hc_η hγ hα0 hα1
    hA_mono hA_lip hξ_m hξ_zero hξ_bd x₀
  let proj : ℕ → Ω → ℝ := fun k ω ↦ ⟪w, x k ω - xStar⟫_ℝ
  have hproj_lp : ∀ k, MemLp (proj k) 2 μ := fun k ↦ by
    have hm : StronglyMeasurable[ℱ k] (proj k) :=
      (continuous_const.inner continuous_id).comp_stronglyMeasurable
        ((hreg k).1.sub stronglyMeasurable_const)
    refine (((hreg k).2.sub (memLp_const xStar)).norm.const_mul ‖w‖).of_le
      (hm.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg _)), Real.norm_eq_abs]
    exact abs_real_inner_le_norm w (x k ω - xStar)
  have hproj_bd : ∀ k, ∫ ω, proj k ω ^ 2 ∂μ ≤ (‖w‖ ^ 2 * M₂) / ((k : ℝ) + γ) ^ α := fun k ↦ by
    have hpt : ∀ ω, proj k ω ^ 2 ≤ ‖w‖ ^ 2 * ‖x k ω - xStar‖ ^ 2 := fun ω ↦ by
      dsimp [proj]
      exact (sq_abs ⟪w, x k ω - xStar⟫_ℝ).symm.le.trans
        ((pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (x k ω - xStar)) 2).trans_eq
          (mul_pow _ _ _))
    have ix : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
      ((hreg k).2.sub (memLp_const xStar)).norm.integrable_sq
    refine (integral_mono (hproj_lp k).integrable_sq (ix.const_mul (‖w‖ ^ 2)) hpt).trans ?_
    rw [integral_const_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hM₂ k) (sq_nonneg _)
  obtain ⟨_, htend_T⟩ := abel_summation_remainder_L2 hproj_lp hc_η hγ hα0 hα1
    (mul_nonneg (sq_nonneg _) hM₂_nn) hproj_bd
  let d : ℕ → Ω → ℝ := fun k ω ↦ ⟪w, ξ k ω⟫_ℝ
  have hd_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦
    (continuous_const.inner continuous_id).comp_stronglyMeasurable (hξ_m k)
  have hd_lp : ∀ k, MemLp (d k) 2 μ := fun k ↦
    ((memLp_const (C : ℝ)).const_mul ‖w‖).of_le
      ((hd_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
        filter_upwards [hξ_bd k] with ω hω
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) C.coe_nonneg), Real.norm_eq_abs]
        exact (abs_real_inner_le_norm w (ξ k ω)).trans
          (mul_le_mul_of_nonneg_left hω (norm_nonneg _)))
  have hd_zero : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0 := fun k ↦
    condExp_inner_zero stronglyMeasurable_const (memLp_const w)
      ((memLp_const (C : ℝ)).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
        filter_upwards [hξ_bd k] with ω hω
        simpa only [Real.norm_of_nonneg C.coe_nonneg] using hω)) (hξ_zero k)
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
    have h := tendstoInDistribution_const_mul_gaussian hclt_base (-1)
    simpa only [neg_sq, one_pow, NNReal.mk_one, one_mul] using h
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, (proj k ω - proj (k + 1) ω) / η k
  have hR_lp2 : ∀ n, MemLp (R n) 2 μ := fun n ↦
    (memLp_finsetSum (range n) fun k _ ↦
      memLp_div_const_real ((hproj_lp k).sub (hproj_lp (k + 1))) (η k)).const_mul _
  have hR_im : TendstoInMeasure μ R atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_integral_sq_tendsto_zero (fun n ↦ (hR_lp2 n).aestronglyMeasurable)
      (fun n ↦ (hR_lp2 n).integrable_sq) htend_T
  have hslutsky := hclt_neg.add_of_tendstoInMeasure_const hR_im
    (fun n ↦ (hR_lp2 n).aestronglyMeasurable.aemeasurable)
  refine hslutsky.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · cases n with
    | zero => simp [R, d]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpt : ∀ k : ℕ, ⟪u, x k ω - xStar⟫_ℝ =
          (proj k ω - proj (k + 1) ω) / η k - d k ω := fun k ↦ by
        have hη0 : η k ≠ 0 := by
          dsimp [η]
          exact (div_pos hc_η
            (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) α)).ne'
        have hstep : x (k + 1) ω - xStar =
            (x k ω - xStar) - η k • (A (x k ω - xStar) + ξ k ω) := by
          simp only [x, robbinsMonro_succ]; abel
        have hinner : proj (k + 1) ω = proj k ω - η k * (⟪u, x k ω - xStar⟫_ℝ + d k ω) := by
          dsimp [proj, d]
          rw [hstep, inner_sub_right, inner_smul_right, inner_add_right, hw (x k ω - xStar)]
        rw [hinner]; field_simp [hη0]; ring
      have hxbar_inner : ⟪u, xBar (m + 1) ω - xStar⟫_ℝ =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (m + 1), ⟪u, x k ω - xStar⟫_ℝ := by
        dsimp [xBar]
        have hsum_eq : ∑ k ∈ range (m + 1), (x k ω - xStar) =
            ∑ k ∈ range (m + 1), x k ω - ((m + 1 : ℕ) : ℝ) • xStar := by
          rw [sum_sub_distrib, sum_const, card_range, Nat.cast_smul_eq_nsmul]
        rw [show ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (m + 1), x k ω - xStar =
            ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (m + 1), (x k ω - xStar) by
          rw [hsum_eq, smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]]
        rw [inner_smul_right, inner_sum]
      change (-1 : ℝ) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range (m + 1), d k ω) +
          (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
            ∑ k ∈ range (m + 1), (proj k ω - proj (k + 1) ω) / η k =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * ⟪u, xBar (m + 1) ω - xStar⟫_ℝ
      rw [hxbar_inner]
      simp_rw [hpt, sum_sub_distrib]
      have hsr : Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ =
          (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hm1 : ((m + 1 : ℕ) : ℝ) =
            Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          (Real.mul_self_sqrt hm_pos.le).symm
        conv_lhs => rhs; arg 1; rw [hm1]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      calc (-1 : ℝ) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range (m + 1), d k ω) +
            (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              ∑ k ∈ range (m + 1), (proj k ω - proj (k + 1) ω) / η k
          = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
              (∑ k ∈ range (m + 1), (proj k ω - proj (k + 1) ω) / η k -
                ∑ k ∈ range (m + 1), d k ω) := by ring
        _ = (Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) *
              (∑ k ∈ range (m + 1), (proj k ω - proj (k + 1) ω) / η k -
                ∑ k ∈ range (m + 1), d k ω) := by rw [hsr]
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ *
              (∑ k ∈ range (m + 1), (proj k ω - proj (k + 1) ω) / η k -
                ∑ k ∈ range (m + 1), d k ω)) := by ring
  · simp only [id_eq, add_zero]

end OptimizationDynamics.StochasticOptimization
