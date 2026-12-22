/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.Martingale.DoobL2
import OptimizationDynamics.Foundations.Probability.Martingale.RobbinsSiegmund
import OptimizationDynamics.Operator.SmoothGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.StochasticOptimization.Basic

/-!
# Unbounded-domain nonconvex almost-sure SGD and composite proximal SGD (`8.01`)

Extends `ExpectedSGD.lean` on arbitrary complete real Hilbert spaces `E` and arbitrary filtered
probability spaces `(Ω, ℱ, μ)` with two core pillars of Section 8.01:

1. **Unbounded-domain nonconvex almost-sure gradient convergence
   (`sgd_nonconvex_almost_sure_grad_tendsto_zero`)**:
   Under `L`-smoothness, lower boundedness `fLow ≤ f`, Robbins–Monro stepsizes
   `∑ η_n = ∞`, `∑ η_n² < ∞`, and general ABC conditional second-moment growth
   `μ[‖ξ_n‖² | ℱ_n] ≤ 2 A (f(x_n) - fLow) + B ‖∇f(x_n)‖² + C` (no bounded domain or bounded
   iterates assumed), proves that a.s. `f(x_n)` converges, `∑ η_n ‖∇f(x_n)‖² < ∞`, and
   `‖∇f(x_n)‖ → 0` via Robbins–Siegmund, a Hilbert-space `L²`-martingale convergence lemma
   (proved directly from `Submartingale.doob_l2_finite`), and the Bertsekas–Tsitsiklis crossing
   argument ([bertsekas2000], [robbins1971]).
2. **Constrained and composite proximal SGD** (`IsProxStep`, `proxSGDIter`):
   - `proximal_sgd_convex_ergodic_le` & `proximal_sgd_convex_inv_sqrt_le`: ergodic expected
     composite objective gap `O(1/√T)` for `L`-smooth convex `f` and proper convex `g` on any
     convex constraint set `s` ([xiao2010], [bottou2018]).
   - `proximal_sgd_strongly_convex_mean_square_le`: constant-step geometric contraction and
     diminishing-step `O(1/T)` mean-square distance rate under `μ`-strong convexity ([xiao2010]).
   - `proximal_sgd_nonconvex_moreau_stationarity_le`: unbatched (batch-size 1) `O(1/√T)`
     Moreau-envelope stationarity rate for nonconvex smooth `f` + convex `g` on any convex `s`
     via the Davis–Drusvyatskiy proximal-point potential (`λ = 1 / (2 L)`).
   - `proximal_sgd_nonconvex_mapping_le`: expected proximal gradient-mapping bound for general
     conditional variance schedules `σ_k²` (subsuming mini-batch `O(1/√T)` rates; [ghadimi2013]).
-/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section HilbertMartingale

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

private lemma integral_inner_eq_zero_of_ce_zero {u v : Ω → E} {k : ℕ}
    (hum : StronglyMeasurable[ℱ k] u) (hu2 : MemLp u 2 μ) (hv2 : MemLp v 2 μ)
    (hvm : StronglyMeasurable[ℱ (k + 1)] v) (hv0 : μ[v | ℱ k] =ᵐ[μ] 0) :
    ∫ ω, ⟪u ω, v ω⟫_ℝ ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ :=
    (hu2.norm.integrable_mul hv2.norm).mono'
      (((hum.mono (ℱ.le k)).aestronglyMeasurable).inner
        ((hvm.mono (ℱ.le (k + 1))).aestronglyMeasurable))
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω))
  rw [← integral_condExp (ℱ.le k)]
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hint
    (hv2.integrable one_le_two)
  have hz : μ[fun ω ↦ ⟪u ω, v ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hv0] with ω h1 h2
    change μ[fun ω ↦ ⟪u ω, v ω⟫_ℝ | ℱ k] ω = _ at h1
    change μ[v | ℱ k] ω = 0 at h2
    rw [h1, h2, map_zero, Pi.zero_apply]
  rw [integral_congr_ae hz]; simp

omit [CompleteSpace E] [IsFiniteMeasure μ] in
private lemma norm_sub_prox_expand (a b c : E) {η : ℝ} (hη : 0 ≤ η) :
    ‖a - (b - η • c)‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * η * ⟪a - b, c⟫_ℝ + η ^ 2 * ‖c‖ ^ 2 := by
  rw [show a - (b - η • c) = (a - b) + η • c by abel,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη, mul_pow]; ring

omit [CompleteSpace E] [IsFiniteMeasure μ] in
private lemma young_two_eta (ξ v : E) {η : ℝ} (hη : 0 ≤ η) :
    2 * η * ⟪ξ, v⟫_ℝ ≤ 2 * η ^ 2 * ‖ξ‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2 := by
  have hcs := real_inner_le_norm ξ v
  have hsq : 0 ≤ (Real.sqrt 2 * η * ‖ξ‖ - (Real.sqrt 2)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
  have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have ha : (Real.sqrt 2 * η * ‖ξ‖) ^ 2 = 2 * η ^ 2 * ‖ξ‖ ^ 2 := by rw [mul_pow, mul_pow, h2]
  have hb : ((Real.sqrt 2)⁻¹ * ‖v‖) ^ 2 = (1 / 2) * ‖v‖ ^ 2 := by rw [mul_pow, inv_pow, h2]; ring
  have hc : 2 * (Real.sqrt 2 * η * ‖ξ‖) * ((Real.sqrt 2)⁻¹ * ‖v‖) = 2 * η * (‖ξ‖ * ‖v‖) := by
    field_simp [hne]
  have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * η)
  linarith [hsq, ha, hb, hc, sub_sq (Real.sqrt 2 * η * ‖ξ‖) ((Real.sqrt 2)⁻¹ * ‖v‖)]

private lemma sum_norm_sq_eq_of_martingale_diff {d : ℕ → Ω → E}
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (hd2 : ∀ k, MemLp (d k) 2 μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) (m K : ℕ) :
    ∫ ω, ‖∑ j ∈ range K, d (m + j) ω‖ ^ 2 ∂μ = ∑ j ∈ range K, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    let S : Ω → E := fun ω ↦ ∑ j ∈ range K, d (m + j) ω
    have hS_m : StronglyMeasurable[ℱ (m + K)] S :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hd (m + j)).mono
        (ℱ.mono (by have := mem_range.mp hj; omega))
    have hS2 : MemLp S 2 μ := memLp_finsetSum _ fun j _ ↦ hd2 (m + j)
    have hdm2 : MemLp (d (m + K)) 2 μ := hd2 (m + K)
    have hcross_int : Integrable (fun ω ↦ ⟪S ω, d (m + K) ω⟫_ℝ) μ :=
      hS2.norm.integrable_mul hdm2.norm |>.mono'
        (hS_m.mono (ℱ.le _) |>.aestronglyMeasurable.inner
          ((hd (m + K)).mono (ℱ.le _) |>.aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
    have hcross_zero : ∫ ω, ⟪S ω, d (m + K) ω⟫_ℝ ∂μ = 0 :=
      integral_inner_eq_zero_of_ce_zero hS_m hS2 hdm2 (hd (m + K)) (hc (m + K))
    have hstep : (fun ω ↦ ‖∑ j ∈ range (K + 1), d (m + j) ω‖ ^ 2) =
        fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, d (m + K) ω⟫_ℝ + ‖d (m + K) ω‖ ^ 2 :=
      funext fun ω ↦ by rw [sum_range_succ, norm_add_sq_real]
    have hi1 := hS2.norm.integrable_sq; have hi2 := hcross_int.const_mul 2
    have ha1 := integral_add (hi1.add hi2) hdm2.norm.integrable_sq; have ha2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [hstep, ha1, ha2, integral_const_mul, hcross_zero, mul_zero, add_zero, ih, sum_range_succ]

/-- Almost-sure convergence of square-integrable martingale series in an arbitrary complete real
Hilbert space `E`, proved directly from `Submartingale.doob_l2_finite`. -/
private lemma ae_tendsto_hilbert_martingale_sum {d : ℕ → Ω → E}
    (hd : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) (hd2 : ∀ k, MemLp (d k) 2 μ)
    (hc : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) (hsum : Summable fun k ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, ∃ l : E, Tendsto (fun n ↦ ∑ k ∈ range n, d k ω) atTop (𝓝 l) := by
  let S : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ range n, d k ω
  let D : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ⨆ K : ℕ, ENNReal.ofReal (‖S (m + K) ω - S m ω‖ ^ 2)
  let B : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ⨆ p : ℕ, ⨆ q : ℕ, edist (S (m + p) ω) (S (m + q) ω)
  have hS_sub (m K : ℕ) (ω : Ω) : S (m + K) ω - S m ω = ∑ j ∈ range K, d (m + j) ω := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show m + (K + 1) = (m + K) + 1 by omega]; dsimp [S] at ih ⊢
      rw [sum_range_succ, sum_range_succ, add_sub_right_comm, ih]
  have hD_lint (m : ℕ) :
      ∫⁻ ω, D m ω ∂μ ≤ ENNReal.ofReal (4 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ) := by
    let 𝒢 : Filtration ℕ mΩ :=
      ⟨fun k ↦ ℱ (m + k), fun i j hij ↦ ℱ.mono (by omega), fun k ↦ ℱ.le (m + k)⟩
    let Y : ℕ → Ω → ℝ := fun k ω ↦ ‖S (m + k) ω - S m ω‖
    have hS_sub_m (k : ℕ) : StronglyMeasurable[𝒢 k] (fun ω ↦ S (m + k) ω - S m ω) := by
      have hsm : StronglyMeasurable[𝒢 k] (fun ω ↦ ∑ j ∈ range k, d (m + j) ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hd (m + j)).mono
          (ℱ.mono (by have := mem_range.mp hj; omega))
      exact (funext fun ω ↦ (hS_sub m k ω).symm) ▸ hsm
    have hY_m : StronglyAdapted 𝒢 Y := fun k ↦ (hS_sub_m k).norm
    have hY2 : ∀ k, MemLp (Y k) 2 μ := fun k ↦
      ((memLp_finsetSum _ fun j _ ↦ hd2 (m + j)).ae_eq
        (ae_of_all _ fun ω ↦ (hS_sub m k ω).symm)).norm
    have hY_sub : Submartingale Y 𝒢 μ := by
      refine submartingale_of_condExp_sub_nonneg_nat hY_m
        (fun k ↦ (hY2 k).integrable one_le_two) fun k ↦ ?_
      have hdiff_eq : (fun ω ↦ S (m + (k + 1)) ω - S m ω) =
          fun ω ↦ (S (m + k) ω - S m ω) + d (m + k) ω := by
        ext ω; rw [hS_sub m (k + 1) ω, hS_sub m k ω, sum_range_succ]
      have hvec_ce : μ[fun ω ↦ S (m + (k + 1)) ω - S m ω | 𝒢 k] =ᵐ[μ]
          fun ω ↦ S (m + k) ω - S m ω := by
        rw [hdiff_eq]
        have hprev_int : Integrable (fun ω ↦ S (m + k) ω - S m ω) μ :=
          (memLp_finsetSum _ fun j _ ↦ hd2 (m + j)).integrable one_le_two |>.congr
            (ae_of_all _ fun ω ↦ (hS_sub m k ω).symm)
        have hadd := condExp_add hprev_int ((hd2 (m + k)).integrable one_le_two) (𝒢 k)
        filter_upwards [hadd, hc (m + k)] with ω h1 h2
        change μ[(fun ω ↦ S (m + k) ω - S m ω) + d (m + k) | 𝒢 k] ω = S (m + k) ω - S m ω
        rw [h1, Pi.add_apply, condExp_of_stronglyMeasurable (𝒢.le k) (hS_sub_m k) hprev_int]
        change (S (m + k) ω - S m ω) + μ[d (m + k) | ℱ (m + k)] ω = S (m + k) ω - S m ω
        rw [h2, Pi.zero_apply, add_zero]
      have hnorm_le : (fun ω ↦ Y k ω) ≤ᵐ[μ] μ[Y (k + 1) | 𝒢 k] := by
        have hj := norm_condExp_le (μ := μ) (m := 𝒢 k)
          (f := fun ω ↦ S (m + (k + 1)) ω - S m ω)
        filter_upwards [hvec_ce, hj] with ω h1 h2
        dsimp [Y] at h2 ⊢; rw [h1] at h2; exact h2
      filter_upwards [condExp_sub ((hY2 (k + 1)).integrable one_le_two)
        ((hY2 k).integrable one_le_two) (𝒢 k), hnorm_le] with ω h1 h2
      change 0 ≤ μ[Y (k + 1) - Y k | 𝒢 k] ω
      rw [h1, Pi.sub_apply,
        condExp_of_stronglyMeasurable (𝒢.le k) (hY_m k) ((hY2 k).integrable one_le_two)]; linarith
    have hK_bd (K : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((partialSups (Y · ω) K) ^ 2) ∂μ ≤
          ENNReal.ofReal (4 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ) := by
      have hdoob := hY_sub.doob_l2_finite (fun k ω ↦ norm_nonneg _) hY2 K
      have hsq_eq : ∫ ω, Y K ω ^ 2 ∂μ = ∑ j ∈ range K, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ := by
        simpa [Y, hS_sub] using sum_norm_sq_eq_of_martingale_diff hd hd2 hc m K
      have hle_tsum : ∫ ω, Y K ω ^ 2 ∂μ ≤ ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ :=
        hsq_eq ▸ (hsum.comp_injective (add_right_injective m)).sum_le_tsum _
          fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hps_int : Integrable (fun ω ↦ (partialSups (Y · ω) K) ^ 2) μ := by
        have h : Integrable (fun ω ↦ (partialSups Y K ω) ^ 2) μ := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (partialSups_memLp_two hY2 K).norm.integrable_sq
        exact h.congr (ae_of_all _ fun ω ↦ by simp [partialSups_apply])
      rw [← ofReal_integral_eq_lintegral_ofReal hps_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hdoob.trans (by linarith))
    have hmono : Monotone (fun K ω ↦ ENNReal.ofReal ((partialSups (Y · ω) K) ^ 2)) :=
      fun i j hij ω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        ((norm_nonneg _).trans (le_partialSups (Y · ω) i))
        (partialSups_le (Y · ω) i _ fun r hr ↦ le_partialSups_of_le (Y · ω) (hr.trans hij)) 2)
    have hD_le (ω : Ω) : D m ω ≤ ⨆ K : ℕ, ENNReal.ofReal ((partialSups (Y · ω) K) ^ 2) :=
      iSup_le fun K ↦ le_iSup_of_le K (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (le_partialSups (Y · ω) K) 2))
    have hmeas (K : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal ((partialSups (Y · ω) K) ^ 2)) := by
      have heq : (fun ω ↦ (partialSups Y K ω) ^ 2) = fun ω ↦ (partialSups (Y · ω) K) ^ 2 := by
        ext ω; congr 1
        induction K with
        | zero => simp
        | succ k ih => simp [ih]
      exact ENNReal.measurable_ofReal.comp
        (heq ▸ (((partialSups_stronglyAdapted hY_m K).mono (𝒢.le K)).pow 2).measurable)
    exact (lintegral_mono hD_le).trans ((lintegral_iSup hmeas hmono).trans_le (iSup_le hK_bd))
  let Binf : Ω → ℝ≥0∞ := fun ω ↦ ⨅ m : ℕ, B m ω
  have hB_sq_le (m : ℕ) (ω : Ω) : Binf ω ^ 2 ≤ 4 * D m ω := by
    have hroot : B m ω ≤ 2 * D m ω ^ ((2 : ℝ)⁻¹) := by
      refine iSup_le fun p ↦ iSup_le fun q ↦ ?_
      have hsq (r : ℕ) : edist (S (m + r) ω) (S m ω) ≤ D m ω ^ ((2 : ℝ)⁻¹) := by
        calc edist (S (m + r) ω) (S m ω)
            = (edist (S (m + r) ω) (S m ω) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ = ENNReal.ofReal (‖S (m + r) ω - S m ω‖ ^ 2) ^ ((2 : ℝ)⁻¹) := by
              rw [ENNReal.rpow_two, edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ D m ω ^ ((2 : ℝ)⁻¹) := ENNReal.rpow_le_rpow
              (le_iSup (fun K ↦ ENNReal.ofReal (‖S (m + K) ω - S m ω‖ ^ 2)) r) (by norm_num)
      calc edist (S (m + p) ω) (S (m + q) ω)
          ≤ edist (S (m + p) ω) (S m ω) + edist (S (m + q) ω) (S m ω) :=
            edist_triangle_right _ _ _
        _ ≤ D m ω ^ ((2 : ℝ)⁻¹) + D m ω ^ ((2 : ℝ)⁻¹) := add_le_add (hsq p) (hsq q)
        _ = 2 * D m ω ^ ((2 : ℝ)⁻¹) := (two_mul _).symm
    calc Binf ω ^ 2 ≤ (2 * D m ω ^ ((2 : ℝ)⁻¹)) ^ 2 :=
          pow_le_pow_left' ((iInf_le _ m).trans hroot) 2
      _ = 4 * (D m ω ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) := by rw [mul_pow, ENNReal.rpow_two]; norm_num
      _ = 4 * D m ω := by rw [← ENNReal.rpow_mul]; norm_num
  have hBinf_meas : Measurable Binf := by
    refine Measurable.iInf fun m ↦ Measurable.iSup fun p ↦ Measurable.iSup fun q ↦ ?_
    have hm (n : ℕ) : StronglyMeasurable (S n) :=
      (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ (hd k).mono
        (ℱ.mono (Nat.succ_le_of_lt (mem_range.mp hk)))).mono (ℱ.le n)
    have heq : (fun ω ↦ edist (S (m + p) ω) (S (m + q) ω)) =
        fun ω ↦ ENNReal.ofReal ‖S (m + p) ω - S (m + q) ω‖ :=
      funext fun ω ↦ by rw [edist_dist, dist_eq_norm]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp ((hm (m + p)).sub (hm (m + q))).norm.measurable
  have hBinf_lint_le (m : ℕ) :
      ∫⁻ ω, Binf ω ^ 2 ∂μ ≤ ENNReal.ofReal (16 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ) := by
    calc ∫⁻ ω, Binf ω ^ 2 ∂μ
        ≤ ∫⁻ ω, 4 * D m ω ∂μ := lintegral_mono (hB_sq_le m)
      _ = 4 * ∫⁻ ω, D m ω ∂μ := lintegral_const_mul' 4 (D m) ENNReal.ofNat_ne_top
      _ ≤ 4 * ENNReal.ofReal (4 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ) := by gcongr; exact hD_lint m
      _ = ENNReal.ofReal (16 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ) := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          ring_nf
  have htail_zero : Tendsto (fun m ↦ ENNReal.ofReal (16 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ))
      atTop (𝓝 0) := by
    have h0 := (tendsto_sum_nat_add (fun k ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ)).const_mul 16
    have h0' : Tendsto (fun m ↦ 16 * ∑' j : ℕ, ∫ ω, ‖d (m + j) ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero, add_comm] using h0
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0'
  have hBinf_lint_zero : ∫⁻ ω, Binf ω ^ 2 ∂μ = 0 :=
    le_antisymm (ge_of_tendsto htail_zero (Eventually.of_forall hBinf_lint_le)) bot_le
  have hBinf_ae : ∀ᵐ ω ∂μ, Binf ω = 0 := by
    have h := (lintegral_eq_zero_iff (hBinf_meas.pow_const 2)).mp hBinf_lint_zero
    filter_upwards [h] with ω hω
    change Binf ω ^ 2 = 0 at hω
    exact eq_zero_of_pow_eq_zero hω
  filter_upwards [hBinf_ae] with ω hω
  have hcauchy : CauchySeq (fun n ↦ S n ω) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have hlt : (⨅ m : ℕ, B m ω) < ε := by
      change Binf ω < ε; rw [hω]; exact hε
    obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
    refine ⟨m, fun p hp q hq ↦ ?_⟩
    have h1 : edist (S p ω) (S q ω) ≤ B m ω := by
      rw [show p = m + (p - m) by omega, show q = m + (q - m) by omega]
      exact le_iSup_of_le (p - m)
        (le_iSup (fun j ↦ edist (S (m + (p - m)) ω) (S (m + j) ω)) (q - m))
    exact h1.trans_lt hm
  exact cauchySeq_tendsto_of_complete hcauchy

end HilbertMartingale

section NonconvexAlmostSure

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Bertsekas–Tsitsiklis deterministic crossing lemma on a normed space.**
If `η_n ≥ 0`, `∑ η_n = ∞`, `F` is `L`-Lipschitz, `∑ η_n ‖F(x_n)‖² < ∞`, and the noise partial sums
`M_n = ∑_{k < n} η_k ξ_k` converge (hence are Cauchy), then `‖F(x_n)‖ → 0` for the recursion
`x_{n+1} = x_n - η_n (F(x_n) + ξ_n)`. No boundedness of `x_n` is required. -/
private lemma norm_grad_tendsto_zero_of_summable_nsum_cauchy
    {F : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u v, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (hη_nsum : ¬ Summable η)
    {x ξ : ℕ → E} (hrec : ∀ n, x (n + 1) = x n - η n • (F (x n) + ξ n))
    (hsum : Summable fun n ↦ η n * ‖F (x n)‖ ^ 2)
    (hM : ∃ l : E, Tendsto (fun n ↦ ∑ k ∈ range n, η k • ξ k) atTop (𝓝 l)) :
    Tendsto (fun n ↦ ‖F (x n)‖) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N, ∃ n ≥ N, ε ≤ ‖F (x n)‖ := fun N ↦ by
    obtain ⟨n, hn, h⟩ := hfreq N
    exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h⟩
  have hlow_freq : ∀ N, ∃ m ≥ N, ‖F (x m)‖ < ε / 2 := by
    intro N; by_contra hall; push Not at hall
    have hle : ∀ n, η (N + n) ≤ (4 / ε ^ 2) * (η (N + n) * ‖F (x (N + n))‖ ^ 2) := fun n ↦ by
      have hg : ε / 2 ≤ ‖F (x (N + n))‖ := hall (N + n) (Nat.le_add_right _ _)
      have hsq : ε ^ 2 / 4 ≤ ‖F (x (N + n))‖ ^ 2 := by nlinarith
      have h1 : 1 ≤ (4 / ε ^ 2) * ‖F (x (N + n))‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      calc η (N + n) = η (N + n) * 1 := (mul_one _).symm
        _ ≤ η (N + n) * ((4 / ε ^ 2) * ‖F (x (N + n))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (hη _)
        _ = (4 / ε ^ 2) * (η (N + n) * ‖F (x (N + n))‖ ^ 2) := by ring
    have htail : Summable fun n ↦ η (N + n) :=
      Summable.of_nonneg_of_le (fun n ↦ hη _) hle
        ((hsum.comp_injective (add_right_injective N)).mul_left (4 / ε ^ 2))
    exact hη_nsum ((summable_nat_add_iff N).mp (by simpa [add_comm] using htail))
  let δ : ℝ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by positivity
  have htail_tend : Tendsto (fun N ↦ ∑' k : ℕ, η (N + k) * ‖F (x (N + k))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [add_comm] using tendsto_sum_nat_add (fun k ↦ η k * ‖F (x k)‖ ^ 2)
  have htail_ev : ∀ᶠ N in atTop,
      ∑' k : ℕ, η (N + k) * ‖F (x (N + k))‖ ^ 2 < (ε / 2) * δ / 2 :=
    htail_tend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨l, hl⟩ := hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail_ev
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (δ / 2) (by positivity)
  let N : ℕ := max N₀ N₁
  obtain ⟨n, hnN, hgn⟩ := hfreq' N
  obtain ⟨m₀, hm₀n, hgm₀⟩ := hlow_freq (n + 1)
  have hex : ∃ k : ℕ, n < k ∧ ‖F (x k)‖ < ε / 2 := ⟨m₀, by omega, hgm₀⟩
  let m : ℕ := Nat.find hex
  have hm_gt : n < m := (Nat.find_spec hex).1
  have hgm : ‖F (x m)‖ < ε / 2 := (Nat.find_spec hex).2
  have hmid : ∀ j ∈ Finset.Ico n m, ε / 2 ≤ ‖F (x j)‖ := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hgt
    · linarith
    · by_contra hlt
      exact absurd (Nat.find_min' hex ⟨hgt, not_le.mp hlt⟩) (not_le.mpr hj.2)
  have htelescope : x m - x n =
      -(∑ j ∈ Finset.Ico n m, η j • F (x j)) - (∑ j ∈ Finset.Ico n m, η j • ξ j) := by
    have hstep (r : ℕ) : x (n + r) - x n =
        -(∑ j ∈ Finset.Ico n (n + r), η j • F (x j)) - (∑ j ∈ Finset.Ico n (n + r), η j • ξ j) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show n + (r + 1) = (n + r) + 1 by omega, hrec (n + r),
          show x (n + r) - η (n + r) • (F (x (n + r)) + ξ (n + r)) - x n =
            (x (n + r) - x n) - η (n + r) • F (x (n + r)) - η (n + r) • ξ (n + r) by
              rw [smul_add]; abel,
          ih, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]; abel
    simpa [show n + (m - n) = m by omega] using hstep (m - n)
  have hdrift_norm : ‖∑ j ∈ Finset.Ico n m, η j • F (x j)‖ ≤ δ / 2 := by
    have h1 : ‖∑ j ∈ Finset.Ico n m, η j • F (x j)‖ ≤ ∑ j ∈ Finset.Ico n m, η j * ‖F (x j)‖ :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hη j)])
    have h2 : ∑ j ∈ Finset.Ico n m, η j * ‖F (x j)‖ ≤
        (2 / ε) * ∑ j ∈ Finset.Ico n m, η j * ‖F (x j)‖ ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun j hj ↦ ?_
      have hfac : ‖F (x j)‖ ≤ (2 / ε) * ‖F (x j)‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith [hmid j hj]
      calc η j * ‖F (x j)‖ ≤ η j * ((2 / ε) * ‖F (x j)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hfac (hη j)
        _ = (2 / ε) * (η j * ‖F (x j)‖ ^ 2) := by ring
    have h3 : ∑ j ∈ Finset.Ico n m, η j * ‖F (x j)‖ ^ 2 ≤
        ∑' k : ℕ, η (N + k) * ‖F (x (N + k))‖ ^ 2 := by
      have hsub : Finset.Ico n m ⊆ (range (m - N)).image (fun k ↦ N + k) := fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; rw [Finset.mem_image]
        exact ⟨j - N, mem_range.mpr (by omega), by omega⟩
      have hnn : ∀ j, 0 ≤ η j * ‖F (x j)‖ ^ 2 := fun j ↦ mul_nonneg (hη j) (sq_nonneg _)
      calc ∑ j ∈ Finset.Ico n m, η j * ‖F (x j)‖ ^ 2
          ≤ ∑ j ∈ (range (m - N)).image (fun k ↦ N + k), η j * ‖F (x j)‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
        _ = ∑ k ∈ range (m - N), η (N + k) * ‖F (x (N + k))‖ ^ 2 :=
            Finset.sum_image fun _ _ _ _ hab ↦ by omega
        _ ≤ ∑' k : ℕ, η (N + k) * ‖F (x (N + k))‖ ^ 2 :=
            (hsum.comp_injective (add_right_injective N)).sum_le_tsum _ fun k _ ↦ hnn _
    have htail_lt := hN₀ N (le_max_left _ _)
    calc ‖∑ j ∈ Finset.Ico n m, η j • F (x j)‖
        ≤ (2 / ε) * ∑' k : ℕ, η (N + k) * ‖F (x (N + k))‖ ^ 2 := h1.trans (h2.trans (by gcongr))
      _ ≤ (2 / ε) * ((ε / 2) * δ / 2) :=
          mul_le_mul_of_nonneg_left htail_lt.le (by positivity)
      _ = δ / 2 := by field_simp [hε.ne']
  have hnoise_norm : ‖∑ j ∈ Finset.Ico n m, η j • ξ j‖ < δ / 2 := by
    have hdiff : ∑ j ∈ Finset.Ico n m, η j • ξ j =
        (∑ k ∈ range m, η k • ξ k) - (∑ k ∈ range n, η k • ξ k) := by
      rw [← sum_range_add_sum_Ico (fun k ↦ η k • ξ k) hm_gt.le]; abel
    rw [hdiff, ← dist_eq_norm]; exact hN₁ m (by omega) n (by omega)
  have hdx : ‖x m - x n‖ < δ := by
    rw [htelescope]
    calc ‖-(∑ j ∈ Finset.Ico n m, η j • F (x j)) - (∑ j ∈ Finset.Ico n m, η j • ξ j)‖
        ≤ ‖∑ j ∈ Finset.Ico n m, η j • F (x j)‖ + ‖∑ j ∈ Finset.Ico n m, η j • ξ j‖ := by
          simpa [norm_neg] using
            norm_sub_le (-(∑ j ∈ Finset.Ico n m, η j • F (x j))) (∑ j ∈ Finset.Ico n m, η j • ξ j)
      _ < δ := by linarith [hdrift_norm, hnoise_norm]
  have hgap : ε / 2 ≤ ‖F (x m) - F (x n)‖ := by
    have h := norm_sub_norm_le (F (x n)) (F (x m)); rw [norm_sub_rev] at h; linarith
  have hlip : ‖F (x m) - F (x n)‖ ≤ L * ‖x m - x n‖ := hLip (x m) (x n)
  have : L * δ ≤ ε / 4 := by
    dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hdx.le hL]

/-- **Unbounded-domain nonconvex almost-sure SGD convergence (`8.01`, `[bertsekas2000]`).**
On an arbitrary complete real Hilbert space `E` and filtered probability space `(Ω, ℱ, μ)`,
for `L`-smooth `f` bounded below by `fLow`, Robbins–Monro stepsizes `η_n > 0` with `∑ η_n = ∞`
and `∑ η_n² < ∞`, centered conditional noise `μ[ξ_n | ℱ_n] = 0`, and full ABC conditional
second-moment growth `μ[‖ξ_n‖² | ℱ_n] ≤ 2 A (f(x_n) - fLow) + B ‖∇f(x_n)‖² + C` (`A, B, C ≥ 0`),
NO boundedness of domain or iterates is assumed, and almost surely:
1. `f(x_n)` converges to a finite limit,
2. `∑ η_n ‖∇f(x_n)‖² < ∞`, and
3. `‖∇f(x_n)‖ → 0`.

This differs from `[bertsekas2000]` Proposition 1 by proving almost-sure gradient convergence
on arbitrary complete real Hilbert spaces under full ABC conditional second-moment growth via
Robbins–Siegmund and Doob `L²` Hilbert martingale convergence. -/
@[main_result, cite bertsekas2000 "Proposition 1 (Gradient convergence with diminishing stepsizes)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := almostSure)]
theorem sgd_nonconvex_almost_sure_grad_tendsto_zero
    [CompleteSpace E] [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E}
    {fLow A B C : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hLow : ∀ x, fLow ≤ f x)
    (hη_pos : ∀ n, 0 < η n) (hη_nsum : ¬ Summable η)
    (hη_sq : Summable fun n ↦ η n ^ 2)
    (hξ_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_zero : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hABC : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ 2 * A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - fLow) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 l)) ∧
      Summable (fun n ↦ η n * ‖F (x n ω)‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖F (x n ω)‖) atTop (𝓝 0) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have facts := mkSGDFacts hF hL η ξ x₀ hξ_m hξ_L2
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n ↦ η n ^ 2) atTop (𝓝 0) := hη_sq.tendsto_atTop_zero
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    refine (by simpa [Function.comp_def, Real.sqrt_sq (hη_pos _).le] using hrt : _)
  -- One-step conditional descent inequality for `V n = f (x n) - fLow`.
  let V : ℕ → Ω → ℝ := fun n ω ↦ f (x n ω) - fLow
  have hVm : StronglyAdapted ℱ V := fun n ↦
    ((continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt).comp_stronglyMeasurable
      (facts.adapted n)).sub stronglyMeasurable_const
  have hV_nn : 0 ≤ V := fun n ω ↦ sub_nonneg.mpr (hLow (x n ω))
  have hVi : ∀ n, Integrable (V n) μ := fun n ↦ (facts.integrable_obj n).sub (integrable_const _)
  have hstep_ae (n : ℕ) :
      μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦
        (1 + 2 * (L : ℝ) * A * η n ^ 2) * V n ω + (L : ℝ) * C * η n ^ 2 -
          η n * (1 - ((L : ℝ) * (1 + B)) * η n) * ‖F (x n ω)‖ ^ 2 := by
    have hpt (ω : Ω) : V (n + 1) ω ≤
        V n ω - η n * ‖F (x n ω)‖ ^ 2 - η n * ⟪F (x n ω), ξ n ω⟫_ℝ +
          (L : ℝ) * η n ^ 2 * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * η n ^ 2 * ‖ξ n ω‖ ^ 2 := by
      have hd := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hdiff : x (n + 1) ω - x n ω = -(η n • (F (x n ω) + ξ n ω)) := by
        change robbinsMonro F η ξ (fun _ ↦ x₀) (n + 1) ω - x n ω = _
        rw [robbinsMonro_succ]; abel
      rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_of_nonneg (hη_pos n).le, mul_pow] at hd
      have hsq : ‖F (x n ω) + ξ n ω‖ ^ 2 ≤ 2 * ‖F (x n ω)‖ ^ 2 + 2 * ‖ξ n ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F (x n ω)) (ξ n ω)) 2
        nlinarith [sq_nonneg (‖F (x n ω)‖ - ‖ξ n ω‖)]
      have hmul : (L : ℝ) * (η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2) / 2 ≤
          (L : ℝ) * η n ^ 2 * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * η n ^ 2 * ‖ξ n ω‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L : ℝ) * η n ^ 2 / 2)
        linarith
      dsimp [V]; linarith
    have hrhs_int : Integrable (fun ω ↦
        V n ω - η n * ‖F (x n ω)‖ ^ 2 - η n * ⟪F (x n ω), ξ n ω⟫_ℝ +
          (L : ℝ) * η n ^ 2 * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * η n ^ 2 * ‖ξ n ω‖ ^ 2) μ :=
      ((((hVi n).sub ((facts.integrable_grad_sq n).const_mul _)).sub
        ((facts.integrable_inner_grad_noise n).const_mul _)).add
        ((facts.integrable_grad_sq n).const_mul _)).add
        ((facts.integrable_noise_sq n).const_mul _)
    have hce_mono : μ[V (n + 1) | ℱ n] ≤ᵐ[μ] μ[fun ω ↦
        V n ω - η n * ‖F (x n ω)‖ ^ 2 - η n * ⟪F (x n ω), ξ n ω⟫_ℝ +
          (L : ℝ) * η n ^ 2 * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * η n ^ 2 * ‖ξ n ω‖ ^ 2 | ℱ n] :=
      condExp_mono (hVi (n + 1)) hrhs_int (ae_of_all _ hpt)
    have hF_m : StronglyMeasurable[ℱ n] (fun ω ↦ F (x n ω)) :=
      hL.continuous.comp_stronglyMeasurable (facts.adapted n)
    have hgradsq_m : StronglyMeasurable[ℱ n] (fun ω ↦ ‖F (x n ω)‖ ^ 2) :=
      hF_m.norm.pow 2
    have hinner_zero : μ[fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
      have hp := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hF_m
        (facts.integrable_inner_grad_noise n) ((hξ_L2 n).integrable one_le_two)
      filter_upwards [hp, hξ_zero n] with ω h1 h2
      change μ[fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] ω = _ at h1
      change μ[ξ n | ℱ n] ω = 0 at h2
      rw [h1, h2, map_zero, Pi.zero_apply]
    have hce_split : μ[fun ω ↦
        V n ω - η n * ‖F (x n ω)‖ ^ 2 - η n * ⟪F (x n ω), ξ n ω⟫_ℝ +
          (L : ℝ) * η n ^ 2 * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * η n ^ 2 * ‖ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ]
        fun ω ↦ V n ω - η n * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * η n ^ 2 * ‖F (x n ω)‖ ^ 2 +
          (L : ℝ) * η n ^ 2 * μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω := by
      have hi1 := (hVi n).sub ((facts.integrable_grad_sq n).const_mul (η n))
      have hi2 := hi1.sub ((facts.integrable_inner_grad_noise n).const_mul (η n))
      have hi3 := hi2.add ((facts.integrable_grad_sq n).const_mul ((L : ℝ) * η n ^ 2))
      have ha1 := condExp_add hi3
        ((facts.integrable_noise_sq n).const_mul ((L : ℝ) * η n ^ 2)) (ℱ n)
      have ha2 := condExp_add hi2
        ((facts.integrable_grad_sq n).const_mul ((L : ℝ) * η n ^ 2)) (ℱ n)
      have hs1 := condExp_sub hi1 ((facts.integrable_inner_grad_noise n).const_mul (η n)) (ℱ n)
      have hs2 := condExp_sub (hVi n) ((facts.integrable_grad_sq n).const_mul (η n)) (ℱ n)
      filter_upwards [ha1, ha2, hs1, hs2, hinner_zero,
        condExp_congr_ae (m := ℱ n) (ae_of_all _ fun ω ↦
          (smul_eq_mul (η n) (‖F (x n ω)‖ ^ 2)).symm),
        condExp_smul (μ := μ) (m := ℱ n) (η n) (fun ω ↦ ‖F (x n ω)‖ ^ 2),
        condExp_congr_ae (m := ℱ n) (ae_of_all _ fun ω ↦
          (smul_eq_mul (η n) ⟪F (x n ω), ξ n ω⟫_ℝ).symm),
        condExp_smul (μ := μ) (m := ℱ n) (η n) (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ),
        condExp_congr_ae (m := ℱ n) (ae_of_all _ fun ω ↦
          (smul_eq_mul ((L : ℝ) * η n ^ 2) (‖F (x n ω)‖ ^ 2)).symm),
        condExp_smul (μ := μ) (m := ℱ n) ((L : ℝ) * η n ^ 2) (fun ω ↦ ‖F (x n ω)‖ ^ 2),
        condExp_congr_ae (m := ℱ n) (ae_of_all _ fun ω ↦
          (smul_eq_mul ((L : ℝ) * η n ^ 2) (‖ξ n ω‖ ^ 2)).symm),
        condExp_smul (μ := μ) (m := ℱ n) ((L : ℝ) * η n ^ 2) (fun ω ↦ ‖ξ n ω‖ ^ 2)]
        with ω hA1 hA2 hS1 hS2 hI hc1 hM1 hc2 hM2 hc3 hM3 hc4 hM4
      have hVce := congrArg (fun f : Ω → ℝ ↦ f ω)
        (condExp_of_stronglyMeasurable (ℱ.le n) (hVm n) (hVi n))
      have hGce := congrArg (fun f : Ω → ℝ ↦ f ω)
        (condExp_of_stronglyMeasurable (ℱ.le n) hgradsq_m (facts.integrable_grad_sq n))
      have hm1 := hc1.trans hM1; have hm2 := hc2.trans hM2
      have hm3 := hc3.trans hM3; have hm4 := hc4.trans hM4
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
      exact hA1.trans (by rw [hA2, hS1, hS2, hVce, hm1, hm2, hm3, hm4, hGce, hI]; ring)
    filter_upwards [hce_mono, hce_split, hABC n] with ω h1 h2 h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (L : ℝ) * η n ^ 2)
    have h5 : (L : ℝ) * η n ^ 2 * (2 * A * (f (x n ω) - fLow) + B * ‖F (x n ω)‖ ^ 2 + C) =
        2 * ((L : ℝ) * A * η n ^ 2) * (f (x n ω) - fLow) +
        (L : ℝ) * B * η n ^ 2 * ‖F (x n ω)‖ ^ 2 + (L : ℝ) * C * η n ^ 2 := by ring
    dsimp [V] at h2 ⊢
    linarith [h1, h2, h4, h5]
  have hev_step1 : ∀ᶠ n in atTop, ((L : ℝ) * (1 + B)) * η n ≤ 1 / 2 := by
    have ht : Tendsto (fun n ↦ ((L : ℝ) * (1 + B)) * η n) atTop (𝓝 0) := by
      simpa using hη_zero.const_mul ((L : ℝ) * (1 + B))
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hev_step1
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (n₁ + k), fun i j hij ↦ ℱ.mono (by omega), fun k ↦ ℱ.le (n₁ + k)⟩
  let Vt : ℕ → Ω → ℝ := fun k ↦ V (n₁ + k)
  let at_ : ℕ → Ω → ℝ := fun k _ ↦ 2 * (L : ℝ) * A * η (n₁ + k) ^ 2
  let bt_ : ℕ → Ω → ℝ := fun k _ ↦ (L : ℝ) * C * η (n₁ + k) ^ 2
  let ct_ : ℕ → Ω → ℝ := fun k ω ↦ (1 / 2) * η (n₁ + k) * ‖F (x (n₁ + k) ω)‖ ^ 2
  have hVt_step (k : ℕ) :
      μ[Vt (k + 1) | 𝒢 k] ≤ᵐ[μ] fun ω ↦ (1 + at_ k ω) * Vt k ω + bt_ k ω - ct_ k ω := by
    filter_upwards [hstep_ae (n₁ + k)] with ω hω
    have hcoeff : (1 / 2 : ℝ) ≤ 1 - ((L : ℝ) * (1 + B)) * η (n₁ + k) := by
      linarith [hn₁ (n₁ + k) (Nat.le_add_right _ _)]
    have hmul : (1 / 2) * η (n₁ + k) * ‖F (x (n₁ + k) ω)‖ ^ 2 ≤
        η (n₁ + k) * (1 - ((L : ℝ) * (1 + B)) * η (n₁ + k)) * ‖F (x (n₁ + k) ω)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hcoeff (hη_pos (n₁ + k)).le
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖F (x (n₁ + k) ω)‖)
      linarith
    dsimp [Vt, at_, bt_, ct_]
    rw [show n₁ + (k + 1) = (n₁ + k) + 1 by omega]; linarith
  have hRS := MeasureTheory.robbinsSiegmund (ℱ := 𝒢) (V := Vt) (a := at_) (b := bt_) (c := ct_)
    (fun k ↦ hVm (n₁ + k)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ ((hL.continuous.comp_stronglyMeasurable
      (facts.adapted (n₁ + k))).norm.pow 2).const_mul _)
    (fun k ω ↦ hV_nn (n₁ + k) ω) (fun k _ ↦ by dsimp [at_]; positivity)
    (fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (fun k ω ↦ mul_nonneg (mul_nonneg (by norm_num) (hη_pos _).le) (sq_nonneg _))
    (fun k ↦ hVi (n₁ + k)) hVt_step
  let α : ℝ := 2 * (L : ℝ) * A; let β : ℝ := (L : ℝ) * C
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (by norm_num) L.coe_nonneg) hA
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  have hE_step (k : ℕ) :
      ∫ ω, Vt (k + 1) ω ∂μ + (1 / 2) * η (n₁ + k) * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ ≤
        (1 + α * η (n₁ + k) ^ 2) * ∫ ω, Vt k ω ∂μ + β * η (n₁ + k) ^ 2 := by
    have hi1 := (hVi (n₁ + k)).const_mul (1 + α * η (n₁ + k) ^ 2)
    have hi2 : Integrable (fun _ : Ω ↦ β * η (n₁ + k) ^ 2) μ := integrable_const _
    have hi12 := hi1.add hi2
    have hi3 := (facts.integrable_grad_sq (n₁ + k)).const_mul ((1 / 2) * η (n₁ + k))
    have h1 : ∫ ω, Vt (k + 1) ω ∂μ ≤
        ∫ ω, ((1 + α * η (n₁ + k) ^ 2) * Vt k ω + β * η (n₁ + k) ^ 2 -
          (1 / 2) * η (n₁ + k) * ‖F (x (n₁ + k) ω)‖ ^ 2) ∂μ := by
      rw [← integral_condExp (𝒢.le k)]
      exact integral_mono_ae integrable_condExp (hi12.sub hi3) (hVt_step k)
    have hrew : ∫ ω, ((1 + α * η (n₁ + k) ^ 2) * Vt k ω + β * η (n₁ + k) ^ 2 -
        (1 / 2) * η (n₁ + k) * ‖F (x (n₁ + k) ω)‖ ^ 2) ∂μ =
        (1 + α * η (n₁ + k) ^ 2) * ∫ ω, Vt k ω ∂μ + β * η (n₁ + k) ^ 2 -
          (1 / 2) * η (n₁ + k) * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ := by
      have hs := integral_sub hi12 hi3; have ha := integral_add hi1 hi2
      have hc := integral_const_mul (μ := μ) ((1 / 2) * η (n₁ + k)) (fun ω ↦ ‖F (x (n₁ + k) ω)‖ ^ 2)
      dsimp only [Pi.sub_apply, Pi.add_apply] at hs ha
      rw [hs, ha, integral_const_mul, hc, integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    rw [hrew] at h1; linarith
  have hηt_sq : Summable fun k ↦ η (n₁ + k) ^ 2 := hη_sq.comp_injective (add_right_injective n₁)
  let Sα : ℝ := ∑' k : ℕ, α * η (n₁ + k) ^ 2; let Sβ : ℝ := ∑' k : ℕ, β * η (n₁ + k) ^ 2
  let Mf : ℝ := (∫ ω, Vt 0 ω ∂μ + Sβ) * Real.exp Sα
  have hEV_bdd (k : ℕ) : ∫ ω, Vt k ω ∂μ ≤ Mf := by
    have hind : ∀ k : ℕ, ∫ ω, Vt k ω ∂μ ≤
        (∫ ω, Vt 0 ω ∂μ + ∑ j ∈ range k, β * η (n₁ + j) ^ 2) *
          Real.exp (∑ j ∈ range k, α * η (n₁ + j) ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hE_step k
        have hgnn : 0 ≤ (1 / 2) * η (n₁ + k) * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ :=
          mul_nonneg (mul_nonneg (by norm_num) (hη_pos _).le) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hle1 : ∫ ω, Vt (k + 1) ω ∂μ ≤
            (1 + α * η (n₁ + k) ^ 2) * ∫ ω, Vt k ω ∂μ + β * η (n₁ + k) ^ 2 := by linarith
        have hexp1 : 1 + α * η (n₁ + k) ^ 2 ≤ Real.exp (α * η (n₁ + k) ^ 2) := by
          linarith [Real.add_one_le_exp (α * η (n₁ + k) ^ 2)]
        have hprod := mul_le_mul hexp1 ih (integral_nonneg fun _ ↦ hV_nn _ _) (Real.exp_pos _).le
        rw [sum_range_succ, sum_range_succ, Real.exp_add]
        have hβ_mul : β * η (n₁ + k) ^ 2 ≤ β * η (n₁ + k) ^ 2 *
            (Real.exp (∑ j ∈ range k, α * η (n₁ + j) ^ 2) * Real.exp (α * η (n₁ + k) ^ 2)) :=
          le_mul_of_one_le_right (mul_nonneg hβ_nn (sq_nonneg _))
            (one_le_mul_of_one_le_of_one_le
              (Real.one_le_exp (sum_nonneg fun _ _ ↦ mul_nonneg hα_nn (sq_nonneg _)))
              (Real.one_le_exp (mul_nonneg hα_nn (sq_nonneg _))))
        linarith [hle1, hprod, hβ_mul]
    have hα_le : ∑ j ∈ range k, α * η (n₁ + j) ^ 2 ≤ Sα :=
      (hηt_sq.mul_left α).sum_le_tsum _ fun _ _ ↦ mul_nonneg hα_nn (sq_nonneg _)
    have hβ_le : ∑ j ∈ range k, β * η (n₁ + j) ^ 2 ≤ Sβ :=
      (hηt_sq.mul_left β).sum_le_tsum _ fun _ _ ↦ mul_nonneg hβ_nn (sq_nonneg _)
    have hV0_nn : 0 ≤ ∫ ω, Vt 0 ω ∂μ := integral_nonneg fun _ ↦ hV_nn _ _
    have hSβ_nn : 0 ≤ Sβ := tsum_nonneg fun _ ↦ mul_nonneg hβ_nn (sq_nonneg _)
    exact (hind k).trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hα_le)
      (Real.exp_pos _).le (by linarith))
  have hEgrad_sum : Summable fun k ↦ η (n₁ + k) * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ := by
    have hMf_nn : 0 ≤ Mf := mul_nonneg
      (add_nonneg (integral_nonneg fun _ ↦ hV_nn _ _)
        (tsum_nonneg fun _ ↦ mul_nonneg hβ_nn (sq_nonneg _))) (Real.exp_pos _).le
    refine summable_of_sum_range_le (c := 2 * (∫ ω, Vt 0 ω ∂μ + α * Mf * (∑' k, η (n₁ + k) ^ 2) +
        Sβ)) (fun _ ↦ mul_nonneg (hη_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)) fun K ↦ ?_
    have htel : ∫ ω, Vt K ω ∂μ +
        (1 / 2) * ∑ k ∈ range K, η (n₁ + k) * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ ≤
        ∫ ω, Vt 0 ω ∂μ + ∑ k ∈ range K, (α * Mf + β) * η (n₁ + k) ^ 2 := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ, sum_range_succ]
        have hvb := mul_le_mul_of_nonneg_left (hEV_bdd K)
          (mul_nonneg hα_nn (sq_nonneg (η (n₁ + K))))
        linarith [hE_step K]
    have hVK_nn : 0 ≤ ∫ ω, Vt K ω ∂μ := integral_nonneg fun _ ↦ hV_nn _ _
    have hsum_le : ∑ k ∈ range K, (α * Mf + β) * η (n₁ + k) ^ 2 ≤
        (α * Mf + β) * ∑' k, η (n₁ + k) ^ 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hηt_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
        (add_nonneg (mul_nonneg hα_nn hMf_nn) hβ_nn)
    linarith [htel, hVK_nn, hsum_le, show Sβ = β * ∑' k, η (n₁ + k) ^ 2 from tsum_mul_left]
  have hEnoise_sum : Summable fun n ↦ ∫ ω, ‖η n • ξ n ω‖ ^ 2 ∂μ := by
    rw [← summable_nat_add_iff n₁]
    have htail_le (k : ℕ) : ∫ ω, ‖η (n₁ + k) • ξ (n₁ + k) ω‖ ^ 2 ∂μ ≤
        (2 * A * Mf + C) * η (n₁ + k) ^ 2 +
          B * (η (n₁ + k) ^ 2 * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ) := by
      have h1 : ∫ ω, ‖ξ (n₁ + k) ω‖ ^ 2 ∂μ ≤
          2 * A * ∫ ω, Vt k ω ∂μ + B * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ + C := by
        rw [← integral_condExp (ℱ.le (n₁ + k))]
        have hi1 := (hVi (n₁ + k)).const_mul (2 * A)
        have hi2 := (facts.integrable_grad_sq (n₁ + k)).const_mul B
        have hi := integral_mono_ae integrable_condExp ((hi1.add hi2).add (integrable_const C))
          (hABC (n₁ + k))
        have hrew : ∫ ω, (2 * A * Vt k ω + B * ‖F (x (n₁ + k) ω)‖ ^ 2 + C) ∂μ =
            2 * A * ∫ ω, Vt k ω ∂μ + B * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ + C := by
          have ha1 := integral_add (hi1.add hi2) (integrable_const C)
          have ha2 := integral_add hi1 hi2
          dsimp only [Pi.add_apply] at ha1 ha2
          rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
            probReal_univ, one_mul]
        exact hi.trans_eq hrew
      have hsc : (fun ω ↦ ‖η (n₁ + k) • ξ (n₁ + k) ω‖ ^ 2) =
          fun ω ↦ η (n₁ + k) ^ 2 * ‖ξ (n₁ + k) ω‖ ^ 2 := by
        ext ω; rw [norm_smul, Real.norm_of_nonneg (hη_pos _).le, mul_pow]
      rw [hsc, integral_const_mul]
      have hvb := mul_le_mul_of_nonneg_left (hEV_bdd k) (by positivity : 0 ≤ 2 * A)
      have h1' : ∫ ω, ‖ξ (n₁ + k) ω‖ ^ 2 ∂μ ≤
          2 * A * Mf + B * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ + C := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1' (sq_nonneg (η (n₁ + k)))
      linarith
    have hgrad_sq_η : Summable fun k ↦ η (n₁ + k) ^ 2 * ∫ ω, ‖F (x (n₁ + k) ω)‖ ^ 2 ∂μ := by
      obtain ⟨Mη, hMη⟩ := hη_zero.bddAbove_range
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (fun k ↦ ?_) (hEgrad_sum.mul_left (max Mη 0))
      have hle : η (n₁ + k) ≤ max Mη 0 := (hMη ⟨n₁ + k, rfl⟩).trans (le_max_left _ _)
      have h1 : η (n₁ + k) ^ 2 ≤ max Mη 0 * η (n₁ + k) := by
        have := mul_le_mul_of_nonneg_right hle (hη_pos (n₁ + k)).le; linarith [sq (η (n₁ + k))]
      have h2 := mul_le_mul_of_nonneg_right h1
        (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖F (x (n₁ + k) ω)‖)
      linarith
    have htail_sum := Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      htail_le ((hηt_sq.mul_left (2 * A * Mf + C)).add (hgrad_sq_η.mul_left B))
    simpa [add_comm] using htail_sum
  have hM_conv : ∀ᵐ ω ∂μ, ∃ l : E, Tendsto (fun n ↦ ∑ k ∈ range n, η k • ξ k ω) atTop (𝓝 l) :=
    ae_tendsto_hilbert_martingale_sum (fun n ↦ (hξ_m n).const_smul (η n))
      (fun n ↦ (hξ_L2 n).const_smul (η n))
      (fun n ↦ by
        filter_upwards [condExp_smul (μ := μ) (η n) (ξ n) (ℱ n), hξ_zero n] with ω h1 h2
        change μ[fun ω ↦ η n • ξ n ω | ℱ n] ω = 0
        have h1' : μ[fun ω ↦ η n • ξ n ω | ℱ n] ω = η n • μ[ξ n | ℱ n] ω := h1
        change μ[ξ n | ℱ n] ω = 0 at h2
        rw [h1', h2, smul_zero])
      hEnoise_sum
  filter_upwards [hRS, hM_conv] with ω hωRS hωM
  have ⟨⟨l, hl⟩, hcsum⟩ := hωRS (hηt_sq.mul_left α) (hηt_sq.mul_left β)
  have hf_lim : ∃ l', Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 l') := by
    refine ⟨l + fLow, ?_⟩
    have ht : Tendsto (fun k ↦ f (x (k + n₁) ω)) atTop (𝓝 (l + fLow)) := by
      have : Tendsto (fun k ↦ f (x (n₁ + k) ω)) atTop (𝓝 (l + fLow)) := by
        simpa [Vt, V] using hl.add_const fLow
      simpa [add_comm] using this
    exact (tendsto_add_atTop_iff_nat n₁).mp ht
  have hg_sum : Summable fun n ↦ η n * ‖F (x n ω)‖ ^ 2 := by
    have htail : Summable fun k ↦ η (k + n₁) * ‖F (x (k + n₁) ω)‖ ^ 2 := by
      have := hcsum.mul_left (2 : ℝ)
      have h' : Summable fun k ↦ η (n₁ + k) * ‖F (x (n₁ + k) ω)‖ ^ 2 :=
        this.congr fun k ↦ by dsimp [ct_]; ring
      simpa [add_comm] using h'
    exact (summable_nat_add_iff n₁).mp htail
  have hg_zero : Tendsto (fun n ↦ ‖F (x n ω)‖) atTop (𝓝 0) :=
    norm_grad_tendsto_zero_of_summable_nsum_cauchy L.coe_nonneg hL.norm_sub_le
      (fun n ↦ (hη_pos n).le) hη_nsum
      (fun n ↦ by change robbinsMonro F η ξ (fun _ ↦ x₀) (n + 1) ω = _; rw [robbinsMonro_succ])
      hg_sum hωM
  exact ⟨hf_lim, hg_sum, hg_zero⟩

end NonconvexAlmostSure

section CompositeProximalSGD

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- Optimality predicate for a proximal step `p ∈ argmin_{z ∈ s} {g z + (2 η)⁻¹ ‖z - y‖²}`.
When `g = 0`, this is exact Euclidean projection onto the convex set `s`. -/
def IsProxStep (g : E → ℝ) (s : Set E) (η : ℝ) (y p : E) : Prop :=
  p ∈ s ∧ ∀ z ∈ s, g p + (2 * η)⁻¹ * ‖p - y‖ ^ 2 ≤ g z + (2 * η)⁻¹ * ‖z - y‖ ^ 2

omit [CompleteSpace E] in
/-- Three-point proximal inequality on any real inner-product space for convex `g` on convex `s`. -/
@[folklore, nolint taxonomy]
lemma IsProxStep.three_point {g : E → ℝ} {s : Set E} {η : ℝ} {y p z : E}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g) (hη : 0 < η)
    (hp : IsProxStep g s η y p) (hz : z ∈ s) :
    g p + (2 * η)⁻¹ * ‖p - y‖ ^ 2 + (2 * η)⁻¹ * ‖p - z‖ ^ 2 ≤
      g z + (2 * η)⁻¹ * ‖z - y‖ ^ 2 := by
  have hdiff (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      g p - g z ≤ (2 * η)⁻¹ * (2 * ⟪p - y, z - p⟫_ℝ + t * ‖z - p‖ ^ 2) := by
    have hmem : (1 - t) • p + t • z ∈ s := hs hp.1 hz (by linarith) ht0.le (by ring)
    have hmin := hp.2 ((1 - t) • p + t • z) hmem
    have hconv : g ((1 - t) • p + t • z) ≤ (1 - t) * g p + t * g z :=
      hg.2 hp.1 hz (by linarith) ht0.le (by ring)
    have hsub : ((1 - t) • p + t • z) - y = (p - y) + t • (z - p) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hsq : ‖((1 - t) • p + t • z) - y‖ ^ 2 =
        ‖p - y‖ ^ 2 + 2 * t * ⟪p - y, z - p⟫_ℝ + t ^ 2 * ‖z - p‖ ^ 2 := by
      rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      ring
    have hstep : t * (g p - g z) ≤
        (2 * η)⁻¹ * (2 * t * ⟪p - y, z - p⟫_ℝ + t ^ 2 * ‖z - p‖ ^ 2) := by
      have : (2 * η)⁻¹ * ‖p - y‖ ^ 2 - (2 * η)⁻¹ * ‖((1 - t) • p + t • z) - y‖ ^ 2 =
          -(2 * η)⁻¹ * (2 * t * ⟪p - y, z - p⟫_ℝ + t ^ 2 * ‖z - p‖ ^ 2) := by
        rw [hsq]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hstep ht0.le
    have hL : t * (g p - g z) / t = g p - g z := mul_div_cancel_left₀ _ ht0.ne'
    have hR : (2 * η)⁻¹ * (2 * t * ⟪p - y, z - p⟫_ℝ + t ^ 2 * ‖z - p‖ ^ 2) / t =
        (2 * η)⁻¹ * (2 * ⟪p - y, z - p⟫_ℝ + t * ‖z - p‖ ^ 2) := by
      field_simp [ht0.ne']
    linarith
  have hlim : g p - g z ≤ (2 * η)⁻¹ * (2 * ⟪p - y, z - p⟫_ℝ) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hR_tend : Tendsto (fun n : ℕ ↦ (2 * η)⁻¹ *
        (2 * ⟪p - y, z - p⟫_ℝ + (1 / (n + 2 : ℝ)) * ‖z - p‖ ^ 2)) atTop
        (𝓝 ((2 * η)⁻¹ * (2 * ⟪p - y, z - p⟫_ℝ))) := by
      simpa using (tendsto_const_nhds (x := (2 * η)⁻¹)).mul
        ((tendsto_const_nhds (x := 2 * ⟪p - y, z - p⟫_ℝ)).add
          (ht.mul (tendsto_const_nhds (x := ‖z - p‖ ^ 2))))
    refine ge_of_tendsto hR_tend (Eventually.of_forall fun n ↦ hdiff (1 / (n + 2 : ℝ))
      (by positivity) (by rw [div_lt_one (by positivity)]; linarith))
  have hpyth : ‖z - y‖ ^ 2 = ‖p - y‖ ^ 2 + 2 * ⟪p - y, z - p⟫_ℝ + ‖p - z‖ ^ 2 := by
    rw [show z - y = (p - y) + (z - p) by abel, norm_add_sq_real, norm_sub_rev z p]
  rw [hpyth]; linarith [mul_nonneg (show 0 ≤ (2 * η)⁻¹ by positivity) (sq_nonneg ‖p - z‖)]

omit [CompleteSpace E] in
/-- Firm nonexpansiveness / 1-Lipschitzness of proximal steps on any real inner-product space. -/
@[folklore, nolint taxonomy]
lemma IsProxStep.norm_sub_le {g : E → ℝ} {s : Set E} {η : ℝ} {y₁ y₂ p₁ p₂ : E}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g) (hη : 0 < η)
    (hp₁ : IsProxStep g s η y₁ p₁) (hp₂ : IsProxStep g s η y₂ p₂) :
    ‖p₁ - p₂‖ ≤ ‖y₁ - y₂‖ := by
  have h1 := hp₁.three_point hs hg hη hp₂.1
  have h2 := hp₂.three_point hs hg hη hp₁.1
  have hsum : ‖p₁ - y₁‖ ^ 2 + ‖p₂ - y₂‖ ^ 2 + 2 * ‖p₁ - p₂‖ ^ 2 ≤
      ‖p₂ - y₁‖ ^ 2 + ‖p₁ - y₂‖ ^ 2 := by
    rw [norm_sub_rev p₂ p₁] at h2
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2 * η)
    have hne : (2 * η : ℝ) ≠ 0 := by positivity
    field_simp [hne] at hmul
    linarith
  have hid : (‖p₂ - y₁‖ ^ 2 + ‖p₁ - y₂‖ ^ 2) - (‖p₁ - y₁‖ ^ 2 + ‖p₂ - y₂‖ ^ 2) =
      2 * ⟪p₁ - p₂, y₁ - y₂⟫_ℝ := by
    have ha : p₂ - y₁ = (p₁ - y₁) - (p₁ - p₂) := by abel
    have hb : p₁ - y₂ = (p₂ - y₂) + (p₁ - p₂) := by abel
    rw [ha, hb, norm_sub_sq_real, norm_add_sq_real]
    have h2_sub : (p₂ - y₂) - (p₁ - y₁) = (y₁ - y₂) - (p₁ - p₂) := by abel
    have h1_sub : 2 * ⟪p₂ - y₂, p₁ - p₂⟫_ℝ - 2 * ⟪p₁ - y₁, p₁ - p₂⟫_ℝ =
        2 * ⟪y₁ - y₂, p₁ - p₂⟫_ℝ - 2 * ‖p₁ - p₂‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, h2_sub, inner_sub_left, real_inner_self_eq_norm_sq, mul_sub]
    rw [real_inner_comm (p₁ - p₂) (y₁ - y₂)] at h1_sub; linarith [h1_sub]
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ⟪p₁ - p₂, y₁ - y₂⟫_ℝ := by linarith
  by_cases h0 : ‖p₁ - p₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact hsq.trans (real_inner_le_norm _ _))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Proximal SGD recursion `x (n + 1) = P n (x n - η n • (F (x n) + ξ n))`. -/
def proxSGDIter (P : ℕ → E → E) (F : E → E) (η : ℕ → ℝ) (ξ : ℕ → Ω → E) (x₀ : E) :
    ℕ → Ω → E
  | 0, _ => x₀
  | n + 1, ω => P n (proxSGDIter P F η ξ x₀ n ω - η n • (F (proxSGDIter P F η ξ x₀ n ω) + ξ n ω))

omit [CompleteSpace E] in
private lemma proxSGDIter_adapted_and_memLp {g : E → ℝ} {F : E → E} {s : Set E}
    {P : ℕ → E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ xStar : E}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g) (hL : LipschitzWith L F)
    (hP : ∀ k y, IsProxStep g s (η k) y (P k y)) (hη_pos : ∀ k, 0 < η k)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ) :
    let x := proxSGDIter P F η ξ x₀
    StronglyAdapted ℱ x ∧ ∀ n, MemLp (fun ω ↦ x n ω - xStar) 2 μ := by
  let x := proxSGDIter P F η ξ x₀
  have hP_lip (k : ℕ) : LipschitzWith 1 (P k) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [dist_eq_norm] using (hP k u).norm_sub_le hs hg (hη_pos k) (hP k v)
  have hadapt : StronglyAdapted ℱ x := by
    intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have hp' := ih.mono (ℱ.mono (Nat.le_succ k))
      exact (hP_lip k).continuous.comp_stronglyMeasurable
        (hp'.sub (((hL.continuous.comp_stronglyMeasurable hp').add (hξ_m k)).const_smul (η k)))
  refine ⟨hadapt, fun n ↦ ?_⟩
  induction n with
  | zero => exact memLp_const (μ := μ) (x₀ - xStar)
  | succ k ih =>
    have hsm : AEStronglyMeasurable (fun ω ↦ x (k + 1) ω - xStar) μ :=
      ((hadapt (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable.sub aestronglyMeasurable_const
    have hdom : MemLp (fun ω ↦ ‖x k ω - xStar‖ + ‖P k xStar - xStar‖ +
        η k * ((L : ℝ) * ‖x k ω - xStar‖ + ‖F xStar‖ + ‖ξ k ω‖)) 2 μ :=
      (ih.norm.add (memLp_const _)).add
        ((((ih.norm.const_mul (L : ℝ)).add (memLp_const _)).add (hξ_L2 k).norm).const_mul (η k))
    refine hdom.of_le hsm (ae_of_all _ fun ω ↦ ?_)
    have hGnn : 0 ≤ ‖x k ω - xStar‖ + ‖P k xStar - xStar‖ +
        η k * ((L : ℝ) * ‖x k ω - xStar‖ + ‖F xStar‖ + ‖ξ k ω‖) := by
      have := hη_pos k; positivity
    rw [Real.norm_of_nonneg hGnn]
    have hlipP : ‖x (k + 1) ω - P k xStar‖ ≤ ‖(x k ω - η k • (F (x k ω) + ξ k ω)) - xStar‖ := by
      simpa [dist_eq_norm, x, proxSGDIter] using
        (hP_lip k).dist_le_mul (x k ω - η k • (F (x k ω) + ξ k ω)) xStar
    have htri : ‖x (k + 1) ω - xStar‖ ≤ ‖x (k + 1) ω - P k xStar‖ + ‖P k xStar - xStar‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (x (k + 1) ω) (P k xStar) xStar
    have harg_bd : ‖(x k ω - η k • (F (x k ω) + ξ k ω)) - xStar‖ ≤
        ‖x k ω - xStar‖ + η k * ((L : ℝ) * ‖x k ω - xStar‖ + ‖F xStar‖ + ‖ξ k ω‖) := by
      rw [show (x k ω - η k • (F (x k ω) + ξ k ω)) - xStar =
          (x k ω - xStar) - η k • (F (x k ω) + ξ k ω) by abel]
      have h2 := norm_sub_le (x k ω - xStar) (η k • (F (x k ω) + ξ k ω))
      rw [norm_smul, Real.norm_of_nonneg (hη_pos k).le] at h2
      have h3 : ‖F (x k ω) + ξ k ω‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ + ‖F xStar‖ + ‖ξ k ω‖ := by
        have ha := norm_add_le (F (x k ω)) (ξ k ω)
        have hb : ‖F (x k ω)‖ ≤ ‖F (x k ω) - F xStar‖ + ‖F xStar‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (F (x k ω)) (F xStar) 0
        linarith [hL.norm_sub_le (x k ω) xStar]
      nlinarith [hη_pos k]
    linarith

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- One-step deterministic proximal-SGD descent inequality for convex (or `μ`-strongly convex)
`L`-smooth `f` plus proper convex `g` on convex `s`, with `L * η ≤ 1 / 2`. -/
private lemma proxStep_convex_one_step {f g : E → ℝ} {F : E → E} {s : Set E} {L : NNReal}
    {μs η : ℝ} {x p xStar ξ : E}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hsc : ∀ u v : E, f u + ⟪F u, v - u⟫_ℝ + (μs / 2) * ‖v - u‖ ^ 2 ≤ f v)
    (hη_pos : 0 < η) (hηL : (L : ℝ) * η ≤ 1 / 2)
    (hp : IsProxStep g s η (x - η • (F x + ξ)) p) (hxStar : xStar ∈ s) :
    2 * η * ((f p + g p) - (f xStar + g xStar)) + ‖p - xStar‖ ^ 2 ≤
      (1 - μs * η) * ‖x - xStar‖ ^ 2 - 2 * η * ⟪ξ, x - xStar⟫_ℝ + 2 * η ^ 2 * ‖ξ‖ ^ 2 := by
  have h3 := hp.three_point hs hg hη_pos hxStar
  have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * η)
  have hne : (2 * η : ℝ) ≠ 0 := by positivity
  field_simp [hne] at hmul
  have hnorm_p := norm_sub_prox_expand p x (F x + ξ) hη_pos.le
  have hnorm_x := norm_sub_prox_expand xStar x (F x + ξ) hη_pos.le
  rw [hnorm_p, hnorm_x, norm_sub_rev xStar x] at hmul
  have hinner_sub : ⟪p - x, F x + ξ⟫_ℝ - ⟪xStar - x, F x + ξ⟫_ℝ =
      ⟪F x, p - xStar⟫_ℝ + ⟪ξ, p - xStar⟫_ℝ := by
    rw [← inner_sub_left, show (p - x) - (xStar - x) = p - xStar by abel,
      inner_add_right, real_inner_comm (p - xStar) (F x), real_inner_comm (p - xStar) ξ]
  have hprox : 2 * η * (g p - g xStar) + ‖p - x‖ ^ 2 + ‖p - xStar‖ ^ 2 +
      2 * η * ⟪F x, p - xStar⟫_ℝ + 2 * η * ⟪ξ, p - xStar⟫_ℝ ≤ ‖x - xStar‖ ^ 2 := by
    have hmul_in := congrArg (2 * η * ·) hinner_sub
    linarith [hmul, hmul_in]
  have hsmooth := descentLemma convex_univ (mem_univ x) (mem_univ p)
    (fun z _ ↦ hF z) hL.lipschitzOnWith
  have hcvx := hsc x xStar
  have hinner_split : ⟪F x, p - xStar⟫_ℝ = ⟪F x, p - x⟫_ℝ - ⟪F x, xStar - x⟫_ℝ := by
    rw [← inner_sub_right, show (p - x) - (xStar - x) = p - xStar by abel]
  have hcomb : 2 * η * ((f p + g p) - (f xStar + g xStar)) + ‖p - xStar‖ ^ 2 ≤
      (1 - μs * η) * ‖x - xStar‖ ^ 2 - (1 - (L : ℝ) * η) * ‖p - x‖ ^ 2 -
        2 * η * ⟪ξ, p - xStar⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hsmooth (by positivity : 0 ≤ 2 * η)
    have h2 := mul_le_mul_of_nonneg_left hcvx (by positivity : 0 ≤ 2 * η)
    rw [norm_sub_rev xStar x] at h2; linarith [hprox, h1, h2, congrArg (2 * η * ·) hinner_split]
  have hnoise_split : -2 * η * ⟪ξ, p - xStar⟫_ℝ =
      -2 * η * ⟪ξ, x - xStar⟫_ℝ + 2 * η * ⟪ξ, x - p⟫_ℝ := by
    have h : ⟪ξ, p - xStar⟫_ℝ = ⟪ξ, x - xStar⟫_ℝ - ⟪ξ, x - p⟫_ℝ := by
      rw [← inner_sub_right, show (x - xStar) - (x - p) = p - xStar by abel]
    rw [h]; ring
  have hyoung := young_two_eta ξ (x - p) hη_pos.le; rw [norm_sub_rev x p] at hyoung
  linarith [mul_nonneg (show 0 ≤ 1 / 2 - (L : ℝ) * η by linarith) (sq_nonneg ‖p - x‖)]

/-- **Constrained / composite proximal SGD convex ergodic rate (`8.01`, `[xiao2010]`).**
On an arbitrary real inner-product space `E` and filtered probability space `(Ω, ℱ, μ)`,
for `L`-smooth convex `f`, convex regularizer `g` on convex `s` (subsuming constrained SGD
when `g = 0` and `s = C`), proximal steps `P k` satisfying `IsProxStep g s (η k)`,
stepsizes `0 < η k` with `L * η k ≤ 1 / 2`, centered `L²` noise `ξ k` with
`μ[‖ξ k‖² | ℱ k] ≤ σ k ^ 2`, and integrable composite objective along the ergodic average,
`E[Φ(x̄_T) - Φ(x*)] ≤ (‖x₀ - x*‖² + 2 ∑_{k<T} η_k² σ_k²) / (2 ∑_{k<T} η_k)`.

This differs from `[xiao2010]` Theorem 1 by establishing the general non-stationary stepsize
and conditional-variance ergodic bound on arbitrary real inner-product spaces without finite
dimension or bounded domain assumptions. -/
@[main_result, cite xiao2010 "Theorem 1 (Dual averaging / proximal stochastic gradient)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := ergodic)]
theorem proximal_sgd_convex_ergodic_le
    {f g : E → ℝ} {F : E → E} {s : Set E} {P : ℕ → E → E} {L : NNReal}
    {η : ℕ → ℝ} {σSq : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ xStar : E} {T : ℕ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g) (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hP : ∀ k y, IsProxStep g s (η k) y (P k y))
    (hx₀ : x₀ ∈ s) (hxStar : xStar ∈ s)
    (hη_pos : ∀ k, 0 < η k) (hηL : ∀ k, (L : ℝ) * η k ≤ 1 / 2)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hσ : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σSq k)
    (hΦ_int : ∀ k, Integrable (fun ω ↦ (f + g) (proxSGDIter P F η ξ x₀ (k + 1) ω)) μ)
    (havg_int : Integrable (fun ω ↦
      (f + g) ((range T).centerMass η (fun k ↦ proxSGDIter P F η ξ x₀ (k + 1) ω))) μ)
    (hT : 0 < T) :
    let x := proxSGDIter P F η ξ x₀
    let xBar := fun ω ↦ (range T).centerMass η (fun k ↦ x (k + 1) ω)
    ∫ ω, ((f + g) (xBar ω) - (f + g) xStar) ∂μ ≤
      (‖x₀ - xStar‖ ^ 2 + 2 * ∑ k ∈ range T, η k ^ 2 * σSq k) /
        (2 * ∑ k ∈ range T, η k) := by
  let x := proxSGDIter P F η ξ x₀
  have hmem (n : ℕ) (ω : Ω) : x n ω ∈ s := match n with | 0 => hx₀ | k + 1 => (hP k _).1
  obtain ⟨hadapt, hdist_L2⟩ :=
    proxSGDIter_adapted_and_memLp (x₀ := x₀) (xStar := xStar) hs hg hL hP hη_pos hξ_m hξ_L2
  have hsc : ∀ u v : E, f u + ⟪F u, v - u⟫_ℝ + ((0 : ℝ) / 2) * ‖v - u‖ ^ 2 ≤ f v := fun u v ↦ by
    have h := hf.fderiv_apply_sub_le (mem_univ u) (mem_univ v) (hF u)
    rw [innerSL_apply_apply] at h; linarith
  have hEstep (k : ℕ) :
      2 * η k * ∫ ω, ((f + g) (x (k + 1) ω) - (f + g) xStar) ∂μ +
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + 2 * η k ^ 2 * σSq k := by
    have hpt (ω : Ω) : 2 * η k * ((f + g) (x (k + 1) ω) - (f + g) xStar) +
        ‖x (k + 1) ω - xStar‖ ^ 2 ≤
        ‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪ξ k ω, x k ω - xStar⟫_ℝ +
          2 * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
      simpa [x, proxSGDIter, Pi.add_apply] using
        proxStep_convex_one_step hs hg hF hL hsc (hη_pos k) (hηL k) (hP k _) hxStar
    have hinner_int : Integrable (fun ω ↦ ⟪ξ k ω, x k ω - xStar⟫_ℝ) μ :=
      (hξ_L2 k).norm.integrable_mul (hdist_L2 k).norm |>.mono'
        (((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable.inner
          (((hadapt k).mono (ℱ.le _)).aestronglyMeasurable.sub aestronglyMeasurable_const))
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (ξ k ω) (x k ω - xStar))
    have hinner_zero : ∫ ω, ⟪ξ k ω, x k ω - xStar⟫_ℝ ∂μ = 0 := by
      rw [show (fun ω ↦ ⟪ξ k ω, x k ω - xStar⟫_ℝ) = fun ω ↦ ⟪x k ω - xStar, ξ k ω⟫_ℝ from
        funext fun _ ↦ real_inner_comm _ _]
      exact integral_inner_eq_zero_of_ce_zero ((hadapt k).sub stronglyMeasurable_const)
        (hdist_L2 k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
    have hnoise_bd : ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σSq k := by
      rw [← integral_condExp (ℱ.le k)]
      simpa [probReal_univ] using integral_mono_ae integrable_condExp (integrable_const _) (hσ k)
    have hI1 : Integrable (fun ω ↦ (f + g) (x (k + 1) ω) - (f + g) xStar) μ :=
      (hΦ_int k).sub (integrable_const _)
    have hiL := (hI1.const_mul (2 * η k)).add (hdist_L2 (k + 1)).norm.integrable_sq
    have hiR := ((hdist_L2 k).norm.integrable_sq.sub (hinner_int.const_mul (2 * η k))).add
      ((hξ_L2 k).norm.integrable_sq.const_mul (2 * η k ^ 2))
    have hi := integral_mono hiL hiR hpt
    have hrewL : ∫ ω, (2 * η k * ((f + g) (x (k + 1) ω) - (f + g) xStar) +
        ‖x (k + 1) ω - xStar‖ ^ 2) ∂μ = 2 * η k * ∫ ω, ((f + g) (x (k + 1) ω) - (f + g) xStar) ∂μ +
          ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ := by
      simpa only [Pi.add_apply, integral_const_mul] using
        integral_add (hI1.const_mul (2 * η k)) (hdist_L2 (k + 1)).norm.integrable_sq
    have hrewR : ∫ ω, (‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪ξ k ω, x k ω - xStar⟫_ℝ +
        2 * η k ^ 2 * ‖ξ k ω‖ ^ 2) ∂μ = ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
          2 * η k ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
      have hr1 := integral_add
        ((hdist_L2 k).norm.integrable_sq.sub (hinner_int.const_mul (2 * η k)))
        ((hξ_L2 k).norm.integrable_sq.const_mul (2 * η k ^ 2))
      have hr2 := integral_sub (hdist_L2 k).norm.integrable_sq (hinner_int.const_mul (2 * η k))
      dsimp only [Pi.add_apply, Pi.sub_apply] at hr1 hr2
      rw [hr1, hr2, integral_const_mul, integral_const_mul, hinner_zero, mul_zero, sub_zero]
    have hi' : ∫ ω, (2 * η k * ((f + g) (x (k + 1) ω) - (f + g) xStar) +
        ‖x (k + 1) ω - xStar‖ ^ 2) ∂μ ≤
        ∫ ω, (‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪ξ k ω, x k ω - xStar⟫_ℝ +
          2 * η k ^ 2 * ‖ξ k ω‖ ^ 2) ∂μ := hi
    rw [hrewL, hrewR] at hi'
    linarith [hi, mul_le_mul_of_nonneg_left hnoise_bd (by positivity : 0 ≤ 2 * η k ^ 2)]
  have htel : ∀ n : ℕ, 2 * ∑ k ∈ range n, η k * ∫ ω, ((f + g) (x (k + 1) ω) - (f + g) xStar) ∂μ +
      ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤ ‖x₀ - xStar‖ ^ 2 + 2 * ∑ k ∈ range n, η k ^ 2 * σSq k := by
    intro n; induction n with
    | zero => simp [x, proxSGDIter, probReal_univ]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, mul_add]
      linarith [hEstep n, ih,
        show 2 * (η n * ∫ ω, ((f + g) (x (n + 1) ω) - (f + g) xStar) ∂μ) =
          2 * η n * ∫ ω, ((f + g) (x (n + 1) ω) - (f + g) xStar) ∂μ by ring]
  have htelT := htel T
  have hΦ_cvx : ConvexOn ℝ s (f + g) := (hf.subset (subset_univ s) hs).add hg
  have hW_pos : 0 < ∑ k ∈ range T, η k :=
    sum_pos (fun k _ ↦ hη_pos k) (nonempty_range_iff.mpr hT.ne')
  have hjensen (ω : Ω) :
      (f + g) ((range T).centerMass η (fun k ↦ x (k + 1) ω)) - (f + g) xStar ≤
        (∑ k ∈ range T, η k)⁻¹ *
          ∑ k ∈ range T, η k * ((f + g) (x (k + 1) ω) - (f + g) xStar) := by
    have hcm := hΦ_cvx.map_centerMass_le (fun k _ ↦ (hη_pos k).le) hW_pos
      (fun k _ ↦ hmem (k + 1) ω)
    simp only [Finset.centerMass, smul_eq_mul] at hcm ⊢
    have hsum_eq : ∑ k ∈ range T, η k * ((f + g) (x (k + 1) ω) - (f + g) xStar) =
        (∑ k ∈ range T, η k * (f + g) (x (k + 1) ω)) - (∑ k ∈ range T, η k) * (f + g) xStar := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hsum_eq, mul_sub, inv_mul_cancel_left₀ hW_pos.ne']
    exact sub_le_sub_right hcm ((f + g) xStar)
  have hj_int : ∫ ω, ((f + g) ((range T).centerMass η (fun k ↦ x (k + 1) ω)) - (f + g) xStar) ∂μ ≤
      (∑ k ∈ range T, η k)⁻¹ *
        ∑ k ∈ range T, η k * ∫ ω, ((f + g) (x (k + 1) ω) - (f + g) xStar) ∂μ := by
    have hi := integral_mono (havg_int.sub (integrable_const _))
      ((integrable_finsetSum _ fun k _ ↦
        ((hΦ_int k).sub (integrable_const _)).const_mul _).const_mul _)
      hjensen
    rw [integral_const_mul,
      integral_finsetSum _ fun k _ ↦ ((hΦ_int k).sub (integrable_const _)).const_mul _] at hi
    exact hi.trans_eq (by congr 1; exact sum_congr rfl fun k _ ↦ integral_const_mul _ _)
  have hTnn : 0 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  have hsum_bd : 2 * ∑ k ∈ range T, η k * ∫ ω, ((f + g) (x (k + 1) ω) - (f + g) xStar) ∂μ ≤
      ‖x₀ - xStar‖ ^ 2 + 2 * ∑ k ∈ range T, η k ^ 2 * σSq k := by linarith [htelT, hTnn]
  have := mul_le_mul_of_nonneg_left hj_int (by positivity : 0 ≤ 2 * ∑ k ∈ range T, η k)
  field_simp [hW_pos.ne'] at this
  linarith

/-- **Constant-step `O(1 / √T)` composite proximal SGD rate (`8.01`, `[xiao2010]`).**
This differs from `[xiao2010]` Theorem 1 by working on arbitrary complete real Hilbert spaces
with general conditional variance `μ[‖ξ_k‖² | ℱ_k] ≤ σ²` and no bounded domain assumption. -/
@[main_result, cite xiao2010 "Theorem 1 (O(1/√T) ergodic proximal stochastic gradient rate)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := ergodic)
    (rate := "O(1/√T)")]
theorem proximal_sgd_convex_inv_sqrt_le
    {f g : E → ℝ} {F : E → E} {s : Set E} {P : ℕ → E → E} {L : NNReal}
    {σ : ℝ} {ξ : ℕ → Ω → E} {x₀ xStar : E} {T : ℕ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g) (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hσ_nn : 0 ≤ σ) (hT : 0 < T)
    (hstep : (L : ℝ) ≤ Real.sqrt T / 2)
    (hP : ∀ k y, IsProxStep g s (Real.sqrt T)⁻¹ y (P k y))
    (hx₀ : x₀ ∈ s) (hxStar : xStar ∈ s)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hσ : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hΦ_int : ∀ k, Integrable (fun ω ↦
      (f + g) (proxSGDIter P F (fun _ ↦ (Real.sqrt T)⁻¹) ξ x₀ (k + 1) ω)) μ)
    (havg_int : Integrable (fun ω ↦
      (f + g) ((range T).centerMass (fun _ ↦ (Real.sqrt T)⁻¹)
        (fun k ↦ proxSGDIter P F (fun _ ↦ (Real.sqrt T)⁻¹) ξ x₀ (k + 1) ω))) μ) :
    let ηc := (Real.sqrt T)⁻¹
    let x := proxSGDIter P F (fun _ ↦ ηc) ξ x₀
    let xBar := fun ω ↦ (range T).centerMass (fun _ ↦ ηc) (fun k ↦ x (k + 1) ω)
    ∫ ω, ((f + g) (xBar ω) - (f + g) xStar) ∂μ ≤
      (‖x₀ - xStar‖ ^ 2 + 2 * σ ^ 2) / (2 * Real.sqrt T) := by
  let _ := hσ_nn
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hηL : ∀ _ : ℕ, (L : ℝ) * (Real.sqrt T)⁻¹ ≤ 1 / 2 := fun _ ↦ by
    rw [mul_inv_le_iff₀ hsqrt_pos]; linarith
  have h := proximal_sgd_convex_ergodic_le (η := fun _ ↦ (Real.sqrt T)⁻¹) (σSq := fun _ ↦ σ ^ 2)
    hs hg hf hF hL hP hx₀ hxStar (fun _ ↦ inv_pos.mpr hsqrt_pos) hηL
    hξ_m hξ_L2 hξ_zero hσ hΦ_int havg_int hT
  have hsq : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
  have hsum1 : ∑ _k ∈ range T, (Real.sqrt T)⁻¹ = Real.sqrt T := calc
    ∑ _k ∈ range T, (Real.sqrt T)⁻¹ = (T : ℝ) * (Real.sqrt T)⁻¹ := by simp
    _ = Real.sqrt T ^ 2 * (Real.sqrt T)⁻¹ := congrArg (· * (Real.sqrt T)⁻¹) hsq.symm
    _ = Real.sqrt T := by rw [sq, mul_inv_cancel_right₀ hsqrt_pos.ne']
  have hsum2 : ∑ _k ∈ range T, (Real.sqrt T)⁻¹ ^ 2 * σ ^ 2 = σ ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul, inv_pow, hsq]; field_simp [Nat.cast_ne_zero.mpr hT.ne']
  rwa [hsum1, hsum2] at h

/-- **Strongly convex composite proximal SGD one-step mean-square contraction
(`8.01`, `[xiao2010]`).**
When `f` is `μs`-strongly convex (`μs > 0`), `L`-smooth, `g` is convex on convex `s`, and
`xStar ∈ s` minimizes `f + g` over `s`, for any stepsizes `0 < η k` with `L * η k ≤ 1 / 2` and
`μs * η k ≤ 1`, centered `L²` noise `ξ k` with `μ[‖ξ k‖² | ℱ k] ≤ σ²`, the composite proximal
SGD iterates satisfy the exact one-step contraction recursion:
`E[‖x_{k+1} - x*‖²] ≤ (1 - μs * η k) E[‖x_k - x*‖²] + 2 η_k² σ²`.

This differs from `[xiao2010]` Theorem 2 by establishing the one-step conditional-variance
mean-square contraction recursion on arbitrary complete real Hilbert spaces with arbitrary
convex regularizer/constraint `(g, s)` and non-stationary stepsizes. -/
@[main_result, cite xiao2010 "Theorem 2 (Strongly convex regularized dual averaging)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient)
    (mode := inExpectation)]
theorem proximal_sgd_strongly_convex_mean_square_le
    {f g : E → ℝ} {F : E → E} {s : Set E} {P : ℕ → E → E} {L : NNReal}
    {μs σ : ℝ} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ xStar : E}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hsc : ∀ u v : E, f u + ⟪F u, v - u⟫_ℝ + (μs / 2) * ‖v - u‖ ^ 2 ≤ f v)
    (hopt : ∀ z ∈ s, (f + g) xStar ≤ (f + g) z)
    (hP : ∀ k y, IsProxStep g s (η k) y (P k y))
    (hx₀ : x₀ ∈ s) (hxStar : xStar ∈ s)
    (hμs : 0 < μs) (hη_pos : ∀ k, 0 < η k) (hηL : ∀ k, (L : ℝ) * η k ≤ 1 / 2)
    (hημ : ∀ k, μs * η k ≤ 1)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hσ : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hΦ_int : ∀ k, Integrable (fun ω ↦ (f + g) (proxSGDIter P F η ξ x₀ (k + 1) ω)) μ)
    (k : ℕ) :
    let x := proxSGDIter P F η ξ x₀
    ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - μs * η k) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + 2 * η k ^ 2 * σ ^ 2 := by
  let x := proxSGDIter P F η ξ x₀
  have hmem (n : ℕ) (ω : Ω) : x n ω ∈ s := match n with | 0 => hx₀ | j + 1 => (hP j _).1
  obtain ⟨hadapt, hdist_L2⟩ :=
    proxSGDIter_adapted_and_memLp (x₀ := x₀) (xStar := xStar) hs hg hL hP hη_pos hξ_m hξ_L2
  let _ := hμs; let _ := hημ; let _ := hΦ_int
  have hpt (ω : Ω) : ‖x (k + 1) ω - xStar‖ ^ 2 ≤
      (1 - μs * η k) * ‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪ξ k ω, x k ω - xStar⟫_ℝ +
        2 * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
    have h1 := proxStep_convex_one_step (x := x k ω) (p := x (k + 1) ω) (ξ := ξ k ω)
      hs hg hF hL hsc (hη_pos k) (hηL k) (hP k _) hxStar
    have hnn : 0 ≤ 2 * η k * ((f (x (k + 1) ω) + g (x (k + 1) ω)) - (f xStar + g xStar)) :=
      mul_nonneg (mul_nonneg (by norm_num) (hη_pos k).le)
        (sub_nonneg.mpr (hopt _ (hmem (k + 1) ω)))
    linarith
  have hinner_int : Integrable (fun ω ↦ ⟪ξ k ω, x k ω - xStar⟫_ℝ) μ :=
    (hξ_L2 k).norm.integrable_mul (hdist_L2 k).norm |>.mono'
      (((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable.inner
        (((hadapt k).mono (ℱ.le _)).aestronglyMeasurable.sub aestronglyMeasurable_const))
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (ξ k ω) (x k ω - xStar))
  have hinner_zero : ∫ ω, ⟪ξ k ω, x k ω - xStar⟫_ℝ ∂μ = 0 := by
    rw [show (fun ω ↦ ⟪ξ k ω, x k ω - xStar⟫_ℝ) = fun ω ↦ ⟪x k ω - xStar, ξ k ω⟫_ℝ from
      funext fun _ ↦ real_inner_comm _ _]
    exact integral_inner_eq_zero_of_ce_zero ((hadapt k).sub stronglyMeasurable_const)
      (hdist_L2 k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
  have hnoise_bd : ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
    rw [← integral_condExp (ℱ.le k)]
    simpa [probReal_univ] using integral_mono_ae integrable_condExp (integrable_const _) (hσ k)
  have hi1 := (hdist_L2 k).norm.integrable_sq.const_mul (1 - μs * η k)
  have hi2 := hinner_int.const_mul (2 * η k)
  have hi3 := (hξ_L2 k).norm.integrable_sq.const_mul (2 * η k ^ 2)
  have hi := integral_mono (hdist_L2 (k + 1)).norm.integrable_sq ((hi1.sub hi2).add hi3) hpt
  have hrew : ∫ ω, ((1 - μs * η k) * ‖x k ω - xStar‖ ^ 2 - 2 * η k * ⟪ξ k ω, x k ω - xStar⟫_ℝ +
      2 * η k ^ 2 * ‖ξ k ω‖ ^ 2) ∂μ =
      (1 - μs * η k) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + 2 * η k ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
    have ha := integral_add (hi1.sub hi2) hi3; have hs := integral_sub hi1 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs
    rw [ha, hs, integral_const_mul, integral_const_mul, integral_const_mul,
      hinner_zero, mul_zero, sub_zero]
  dsimp only [Pi.add_apply, Pi.sub_apply] at hi; rw [hrew] at hi
  linarith [mul_le_mul_of_nonneg_left hnoise_bd (by positivity : 0 ≤ 2 * η k ^ 2)]

/-- **Nonconvex composite proximal SGD Moreau-envelope stationarity (`8.01`, `[ghadimi2013]`).**
Unbatched (batch-size 1!) Davis–Drusvyatskiy proximal-point potential bound for nonconvex
`L`-smooth `f` plus proper convex `g` on convex `s` on an arbitrary real inner-product space `E`.
With `x̂_k = argmin_{z ∈ s} {f(z) + g(z) + L ‖z - x_k‖²}` and `Φ_{1/(2L)}(x) = inf_{z ∈ s}
{Φ(z) + L ‖z - x‖²}`, for any stepsizes `0 < η_k` with `6 L η_k ≤ 1` and conditional variance
`μ[‖ξ_k‖² | ℱ_k] ≤ σ_k²`,
`∑_{k < T} η_k E[‖x_k - x̂_k‖²] ≤ (Φ_{1/(2L)}(x₀) - Φ_low) / L² + (2 / L) ∑_{k < T} η_k² σ_k²`,
giving `O(1 / √T)` Moreau-envelope stationarity `‖∇Φ_{1/(2L)}(x_k)‖ = 2 L ‖x_k - x̂_k‖`
at `η_k = 1 / √T` with ZERO mini-batching!

This differs from `[ghadimi2013]` Corollary 2 by measuring stationarity via the exact `1 / (2 L)`
Moreau envelope on arbitrary real inner-product spaces, eliminating the mini-batch requirement. -/
@[main_result, cite ghadimi2013 "Corollary 2 (Nonconvex stochastic proximal gradient)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := proximalGradient)
    (mode := bestIterate) (rate := "O(1/√T)")]
theorem proximal_sgd_nonconvex_moreau_stationarity_le
    {f g : E → ℝ} {F : E → E} {s : Set E} {P : ℕ → E → E} {Phat : E → E} {L : NNReal}
    {ΦLow : ℝ} {η : ℕ → ℝ} {σSq : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hL_pos : 0 < (L : ℝ))
    (hLow : ∀ z ∈ s, ΦLow ≤ f z + g z)
    (hP : ∀ k y, IsProxStep g s (η k) y (P k y))
    (hPhat_mem : ∀ y, Phat y ∈ s)
    (hPhat_min : ∀ y z, z ∈ s →
      (f (Phat y) + g (Phat y)) + (L : ℝ) * ‖Phat y - y‖ ^ 2 ≤
        (f z + g z) + (L : ℝ) * ‖z - y‖ ^ 2)
    (hPhat_meas : Continuous Phat)
    (_hx₀ : x₀ ∈ s)
    (hη_pos : ∀ k, 0 < η k) (hηL : ∀ k, 6 * (L : ℝ) * η k ≤ 1)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hσ : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σSq k)
    (hΦ_hat_int : ∀ k, Integrable (fun ω ↦
      (f (Phat (proxSGDIter P F η ξ x₀ k ω)) + g (Phat (proxSGDIter P F η ξ x₀ k ω))) +
        (L : ℝ) * ‖Phat (proxSGDIter P F η ξ x₀ k ω) - proxSGDIter P F η ξ x₀ k ω‖ ^ 2) μ)
    (hdist_hat_L2 : ∀ k, MemLp (fun ω ↦
      proxSGDIter P F η ξ x₀ k ω - Phat (proxSGDIter P F η ξ x₀ k ω)) 2 μ)
    (hstep_hat_L2 : ∀ k, MemLp (fun ω ↦
      proxSGDIter P F η ξ x₀ (k + 1) ω - Phat (proxSGDIter P F η ξ x₀ k ω)) 2 μ) :
    let x := proxSGDIter P F η ξ x₀
    let env := fun y ↦ (f (Phat y) + g (Phat y)) + (L : ℝ) * ‖Phat y - y‖ ^ 2
    ∑ k ∈ range T, η k * ∫ ω, ‖x k ω - Phat (x k ω)‖ ^ 2 ∂μ ≤
      (env x₀ - ΦLow) / (L : ℝ) ^ 2 + (2 / (L : ℝ)) * ∑ k ∈ range T, η k ^ 2 * σSq k := by
  let x := proxSGDIter P F η ξ x₀
  let env : E → ℝ := fun y ↦ (f (Phat y) + g (Phat y)) + (L : ℝ) * ‖Phat y - y‖ ^ 2
  have hadapt : StronglyAdapted ℱ x :=
    (proxSGDIter_adapted_and_memLp (x₀ := x₀) (xStar := x₀) hs hg hL hP hη_pos hξ_m hξ_L2).1
  have hEstep (k : ℕ) :
      (L : ℝ) ^ 2 * η k * ∫ ω, ‖x k ω - Phat (x k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, env (x k ω) ∂μ - ∫ ω, env (x (k + 1) ω) ∂μ +
          2 * (L : ℝ) * η k ^ 2 * σSq k := by
    have hpt (ω : Ω) : env (x (k + 1) ω) ≤
        env (x k ω) - (L : ℝ) ^ 2 * η k * ‖x k ω - Phat (x k ω)‖ ^ 2 -
          2 * (L : ℝ) * η k * ⟪ξ k ω, x k ω - Phat (x k ω)⟫_ℝ +
          2 * (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
      let xk := x k ω; let xk1 := x (k + 1) ω; let xh := Phat xk
      have hxk1_mem : xk1 ∈ s := (hP k (xk - η k • (F xk + ξ k ω))).1
      have h1 : env xk1 ≤ (f xh + g xh) + (L : ℝ) * ‖xh - xk1‖ ^ 2 :=
        hPhat_min xk1 xh (hPhat_mem xk)
      have hηk : 0 < η k := hη_pos k
      have h3 := (hP k (xk - η k • (F xk + ξ k ω))).three_point hs hg hηk (hPhat_mem xk)
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * η k)
      have hne : (2 * η k : ℝ) ≠ 0 := by positivity
      field_simp [hne] at hmul
      have hnorm_p := norm_sub_prox_expand xk1 xk (F xk + ξ k ω) hηk.le
      have hnorm_h := norm_sub_prox_expand xh xk (F xk + ξ k ω) hηk.le
      change 2 * η k * g xk1 + ‖xk1 - (xk - η k • (F xk + ξ k ω))‖ ^ 2 + ‖xk1 - xh‖ ^ 2 ≤
        2 * η k * g xh + ‖xh - (xk - η k • (F xk + ξ k ω))‖ ^ 2 at hmul
      rw [hnorm_p, hnorm_h] at hmul
      have hinner_sub : ⟪xk1 - xk, F xk + ξ k ω⟫_ℝ - ⟪xh - xk, F xk + ξ k ω⟫_ℝ =
          ⟪F xk, xk1 - xh⟫_ℝ + ⟪ξ k ω, xk1 - xh⟫_ℝ := by
        rw [← inner_sub_left, show (xk1 - xk) - (xh - xk) = xk1 - xh by abel,
          inner_add_right, real_inner_comm (xk1 - xh) (F xk), real_inner_comm (xk1 - xh) (ξ k ω)]
      have hprox : ‖xk1 - xh‖ ^ 2 ≤ ‖xk - xh‖ ^ 2 - ‖xk1 - xk‖ ^ 2 +
          2 * η k * (g xh - g xk1 - ⟪F xk, xk1 - xh⟫_ℝ - ⟪ξ k ω, xk1 - xh⟫_ℝ) := by
        rw [norm_sub_rev xh xk] at hmul; linarith [hmul, congrArg (2 * η k * ·) hinner_sub]
      have hf_up := descentLemma convex_univ (mem_univ xk) (mem_univ xk1)
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hf_lo : f xk - f xh ≤ ⟪F xk, xk - xh⟫_ℝ + ((L : ℝ) / 2) * ‖xk - xh‖ ^ 2 := by
        have hneg_f : ∀ z, HasFDerivAt (fun w ↦ -f w) (innerSL ℝ (-F z)) z := fun z ↦ by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          simpa [sub_eq_add_neg, add_comm, neg_add, innerSL_apply_apply] using
            (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hF z)).neg_left
        have hd' := descentLemma convex_univ (mem_univ xk) (mem_univ xh)
          (fun z _ ↦ hneg_f z) (by simpa using hL.neg : LipschitzWith L (-F)).lipschitzOnWith
        rw [inner_neg_left, show ⟪F xk, xh - xk⟫_ℝ = -⟪F xk, xk - xh⟫_ℝ by
          rw [← inner_neg_right, neg_sub], norm_sub_rev xh xk] at hd'
        linarith
      have hmin_xk1 : (f xh + g xh) + (L : ℝ) * ‖xh - xk‖ ^ 2 ≤
          (f xk1 + g xk1) + (L : ℝ) * ‖xk1 - xk‖ ^ 2 := hPhat_min xk xk1 hxk1_mem
      have hinner_f : ⟪F xk, xk1 - xh⟫_ℝ = ⟪F xk, xk1 - xk⟫_ℝ + ⟪F xk, xk - xh⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have hcomb_g : g xh - g xk1 - ⟪F xk, xk1 - xh⟫_ℝ ≤
          (3 * (L : ℝ) / 2) * ‖xk1 - xk‖ ^ 2 - ((L : ℝ) / 2) * ‖xk - xh‖ ^ 2 := by
        rw [norm_sub_rev xh xk] at hmin_xk1; linarith
      have hnoise_split : -⟪ξ k ω, xk1 - xh⟫_ℝ = -⟪ξ k ω, xk - xh⟫_ℝ + ⟪ξ k ω, xk - xk1⟫_ℝ := by
        rw [show -⟪ξ k ω, xk1 - xh⟫_ℝ = ⟪ξ k ω, -(xk1 - xh)⟫_ℝ from (inner_neg_right _ _).symm,
          show -⟪ξ k ω, xk - xh⟫_ℝ = ⟪ξ k ω, -(xk - xh)⟫_ℝ from (inner_neg_right _ _).symm,
          ← inner_add_right]; congr 1; abel
      have hyoung := young_two_eta (ξ k ω) (xk - xk1) hηk.le
      rw [norm_sub_rev xk xk1] at hyoung
      have hdrop : 0 ≤ (1 / 2 - 3 * (L : ℝ) * η k) * ‖xk1 - xk‖ ^ 2 :=
        mul_nonneg (by linarith [hηL k]) (sq_nonneg _)
      have hstep : ‖xk1 - xh‖ ^ 2 ≤ (1 - (L : ℝ) * η k) * ‖xk - xh‖ ^ 2 -
          2 * η k * ⟪ξ k ω, xk - xh⟫_ℝ + 2 * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
        linarith [hprox, mul_le_mul_of_nonneg_left hcomb_g (by positivity : 0 ≤ 2 * η k),
          congrArg (2 * η k * ·) hnoise_split, hyoung, hdrop]
      dsimp [env]
      have hr1 : ‖xh - xk1‖ ^ 2 = ‖xk1 - xh‖ ^ 2 := by rw [norm_sub_rev]
      rw [hr1] at h1; rw [show ‖xh - xk‖ ^ 2 = ‖xk - xh‖ ^ 2 by rw [norm_sub_rev]]
      linarith [h1, mul_le_mul_of_nonneg_left hstep hL_pos.le]
    have hinner_int : Integrable (fun ω ↦ ⟪ξ k ω, x k ω - Phat (x k ω)⟫_ℝ) μ :=
      (hξ_L2 k).norm.integrable_mul (hdist_hat_L2 k).norm |>.mono'
        (((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable.inner
          ((((hadapt k).mono (ℱ.le _)).sub
            (hPhat_meas.comp_stronglyMeasurable ((hadapt k).mono (ℱ.le _)))).aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (ξ k ω) (x k ω - Phat (x k ω)))
    have hinner_zero : ∫ ω, ⟪ξ k ω, x k ω - Phat (x k ω)⟫_ℝ ∂μ = 0 := by
      rw [show (fun ω ↦ ⟪ξ k ω, x k ω - Phat (x k ω)⟫_ℝ) =
        fun ω ↦ ⟪x k ω - Phat (x k ω), ξ k ω⟫_ℝ from funext fun _ ↦ real_inner_comm _ _]
      exact integral_inner_eq_zero_of_ce_zero
        ((hadapt k).sub (hPhat_meas.comp_stronglyMeasurable (hadapt k)))
        (hdist_hat_L2 k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
    have hnoise_bd : ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σSq k := by
      rw [← integral_condExp (ℱ.le k)]
      simpa [probReal_univ] using integral_mono_ae integrable_condExp (integrable_const _) (hσ k)
    let _ := hstep_hat_L2 k; have hi1 := hΦ_hat_int k
    have hi2 := (hdist_hat_L2 k).norm.integrable_sq.const_mul ((L : ℝ) ^ 2 * η k)
    have hi3 := hinner_int.const_mul (2 * (L : ℝ) * η k)
    have hi4 := (hξ_L2 k).norm.integrable_sq.const_mul (2 * (L : ℝ) * η k ^ 2)
    have hi := integral_mono (hΦ_hat_int (k + 1)) (((hi1.sub hi2).sub hi3).add hi4) hpt
    have hrew : ∫ ω, (env (x k ω) - (L : ℝ) ^ 2 * η k * ‖x k ω - Phat (x k ω)‖ ^ 2 -
        2 * (L : ℝ) * η k * ⟪ξ k ω, x k ω - Phat (x k ω)⟫_ℝ +
        2 * (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2) ∂μ =
        ∫ ω, env (x k ω) ∂μ - (L : ℝ) ^ 2 * η k * ∫ ω, ‖x k ω - Phat (x k ω)‖ ^ 2 ∂μ +
          2 * (L : ℝ) * η k ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
      have ha := integral_add ((hi1.sub hi2).sub hi3) hi4
      have hs1 := integral_sub (hi1.sub hi2) hi3; have hs2 := integral_sub hi1 hi2
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs1 hs2
      rw [ha, hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul,
        hinner_zero, mul_zero, sub_zero]
    dsimp only [Pi.add_apply, Pi.sub_apply] at hi; rw [hrew] at hi
    linarith [mul_le_mul_of_nonneg_left hnoise_bd (by positivity : 0 ≤ 2 * (L : ℝ) * η k ^ 2)]
  have htel : (L : ℝ) ^ 2 * ∑ k ∈ range T, η k * ∫ ω, ‖x k ω - Phat (x k ω)‖ ^ 2 ∂μ ≤
      env x₀ - ∫ ω, env (x T ω) ∂μ + 2 * (L : ℝ) * ∑ k ∈ range T, η k ^ 2 * σSq k := by
    induction T with
    | zero => simp [x, proxSGDIter, probReal_univ]
    | succ T ih => rw [sum_range_succ, sum_range_succ]; linarith [hEstep T]
  have hLow_T : ΦLow ≤ ∫ ω, env (x T ω) ∂μ := by
    simpa [probReal_univ] using integral_mono (integrable_const ΦLow) (hΦ_hat_int T) fun ω ↦ by
      have h1 := hLow (Phat (x T ω)) (hPhat_mem _)
      have h2 : 0 ≤ (L : ℝ) * ‖Phat (x T ω) - x T ω‖ ^ 2 := by positivity
      dsimp [env]; linarith
  dsimp only
  rw [show (env x₀ - ΦLow) / (L : ℝ) ^ 2 + (2 / (L : ℝ)) * ∑ k ∈ range T, η k ^ 2 * σSq k =
      ((env x₀ - ΦLow) + 2 * (L : ℝ) * ∑ k ∈ range T, η k ^ 2 * σSq k) / (L : ℝ) ^ 2 by
        field_simp [hL_pos.ne'], le_div_iff₀ (by positivity)]
  linarith [htel, hLow_T]
omit [CompleteSpace E] in
/-- **Nonconvex composite proximal gradient-mapping bound (`8.01`, `[ghadimi2013]`).**
Bounds the weighted expected squared deterministic proximal gradient mapping
`G_{η_k}(x_k) = (η_k)⁻¹ • (x_k - P k (x_k - η_k F (x_k)))` for arbitrary conditional variance
schedules `σ_k²` (subsuming mini-batch `σ_k² = σ² / b` giving `O(1 / √T)` rates).
This differs from `[ghadimi2013]` Theorem 1 by allowing non-stationary stepsizes and arbitrary
conditional variance schedules on arbitrary real inner-product spaces. -/
@[main_result, cite ghadimi2013 "Theorem 1 (Nonconvex stochastic proximal gradient)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := proximalGradient)
    (mode := inExpectation)]
theorem proximal_sgd_nonconvex_mapping_le
    {f g : E → ℝ} {F : E → E} {s : Set E} {P : ℕ → E → E} {L : NNReal}
    {ΦLow : ℝ} {η : ℕ → ℝ} {σSq : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLow : ∀ z ∈ s, ΦLow ≤ f z + g z)
    (hP : ∀ k y, IsProxStep g s (η k) y (P k y))
    (hx₀ : x₀ ∈ s)
    (hη_pos : ∀ k, 0 < η k) (hηL : ∀ k, (L : ℝ) * η k ≤ 1)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hσ : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σSq k)
    (hΦ_int : ∀ k, Integrable (fun ω ↦ (f + g) (proxSGDIter P F η ξ x₀ k ω)) μ)
    (hG_int : ∀ k, Integrable (fun ω ↦
      ‖(η k)⁻¹ • (proxSGDIter P F η ξ x₀ k ω -
        P k (proxSGDIter P F η ξ x₀ k ω - η k • F (proxSGDIter P F η ξ x₀ k ω)))‖ ^ 2) μ) :
    let x := proxSGDIter P F η ξ x₀
    let G := fun k y ↦ (η k)⁻¹ • (y - P k (y - η k • F y))
    ∑ k ∈ range T, η k * ∫ ω, ‖G k (x k ω)‖ ^ 2 ∂μ ≤
      8 * ((f + g) x₀ - ΦLow) + 10 * ∑ k ∈ range T, η k * σSq k := by
  let x := proxSGDIter P F η ξ x₀
  let G : ℕ → E → E := fun k y ↦ (η k)⁻¹ • (y - P k (y - η k • F y))
  let _ := hξ_m
  have hmem (n : ℕ) (ω : Ω) : x n ω ∈ s := match n with | 0 => hx₀ | k + 1 => (hP k _).1
  have hEstep (k : ℕ) :
      η k * ∫ ω, ‖G k (x k ω)‖ ^ 2 ∂μ ≤
        8 * (∫ ω, (f + g) (x k ω) ∂μ - ∫ ω, (f + g) (x (k + 1) ω) ∂μ) +
          10 * η k * σSq k := by
    have hpt (ω : Ω) : (η k / 8) * ‖G k (x k ω)‖ ^ 2 ≤
        ((f + g) (x k ω) - (f + g) (x (k + 1) ω)) + (5 / 4) * η k * ‖ξ k ω‖ ^ 2 := by
      let xk := x k ω; let xk1 := x (k + 1) ω; let Gtil := (η k)⁻¹ • (xk - xk1)
      have hηk : 0 < η k := hη_pos k
      have h3 := (hP k (xk - η k • (F xk + ξ k ω))).three_point hs hg hηk (hmem k ω)
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * η k)
      have hne : (2 * η k : ℝ) ≠ 0 := by positivity
      field_simp [hne] at hmul
      have hnorm_p := norm_sub_prox_expand xk1 xk (F xk + ξ k ω) hηk.le
      have hnorm_x : ‖xk - (xk - η k • (F xk + ξ k ω))‖ ^ 2 =
          η k ^ 2 * ‖F xk + ξ k ω‖ ^ 2 := by
        rw [show xk - (xk - η k • (F xk + ξ k ω)) = η k • (F xk + ξ k ω) by abel,
          norm_smul, Real.norm_of_nonneg hηk.le, mul_pow]
      change 2 * η k * g xk1 + ‖xk1 - (xk - η k • (F xk + ξ k ω))‖ ^ 2 + ‖xk1 - xk‖ ^ 2 ≤
        2 * η k * g xk + ‖xk - (xk - η k • (F xk + ξ k ω))‖ ^ 2 at hmul
      rw [hnorm_p, hnorm_x] at hmul
      have hg_step : g xk1 - g xk ≤
          -⟪F xk, xk1 - xk⟫_ℝ - ⟪ξ k ω, xk1 - xk⟫_ℝ - (η k)⁻¹ * ‖xk1 - xk‖ ^ 2 := by
        rw [inner_add_right] at hmul
        have h1 : 2 * η k * (g xk1 - g xk) ≤
            -2 * η k * ⟪F xk, xk1 - xk⟫_ℝ - 2 * η k * ⟪ξ k ω, xk1 - xk⟫_ℝ -
              2 * ‖xk1 - xk‖ ^ 2 := by
          rw [real_inner_comm (F xk) (xk1 - xk), real_inner_comm (ξ k ω) (xk1 - xk)] at hmul
          linarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * η k)
        field_simp [(hη_pos k).ne'] at h2 ⊢; linarith
      have hf_up := descentLemma convex_univ (mem_univ xk) (mem_univ xk1)
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hcomb : (f + g) xk1 - (f + g) xk ≤
          -⟪ξ k ω, xk1 - xk⟫_ℝ - ((η k)⁻¹ - (L : ℝ) / 2) * ‖xk1 - xk‖ ^ 2 := by
        dsimp [Pi.add_apply]; linarith
      have hyoung : -⟪ξ k ω, xk1 - xk⟫_ℝ ≤
          η k * ‖ξ k ω‖ ^ 2 + (4 * η k)⁻¹ * ‖xk1 - xk‖ ^ 2 := by
        have hcs' : -⟪ξ k ω, xk1 - xk⟫_ℝ ≤ ‖ξ k ω‖ * ‖xk1 - xk‖ := by
          simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-ξ k ω) (xk1 - xk)
        have hsq : 0 ≤ (Real.sqrt (η k) * ‖ξ k ω‖ -
            (2 * Real.sqrt (η k))⁻¹ * ‖xk1 - xk‖) ^ 2 := sq_nonneg _
        have hs' : Real.sqrt (η k) ^ 2 = η k := Real.sq_sqrt (hη_pos k).le
        have hne' : Real.sqrt (η k) ≠ 0 := (Real.sqrt_pos.mpr (hη_pos k)).ne'
        have ha : (Real.sqrt (η k) * ‖ξ k ω‖) ^ 2 = η k * ‖ξ k ω‖ ^ 2 := by rw [mul_pow, hs']
        have hb : ((2 * Real.sqrt (η k))⁻¹ * ‖xk1 - xk‖) ^ 2 =
            (4 * η k)⁻¹ * ‖xk1 - xk‖ ^ 2 := by rw [mul_pow, inv_pow, mul_pow, hs']; ring
        have hc : 2 * (Real.sqrt (η k) * ‖ξ k ω‖) * ((2 * Real.sqrt (η k))⁻¹ * ‖xk1 - xk‖) =
            ‖ξ k ω‖ * ‖xk1 - xk‖ := by field_simp [hne']
        linarith [hsq, ha, hb, hc,
          sub_sq (Real.sqrt (η k) * ‖ξ k ω‖) ((2 * Real.sqrt (η k))⁻¹ * ‖xk1 - xk‖)]
      have hcoeff : (4 * η k)⁻¹ ≤ (η k)⁻¹ - (L : ℝ) / 2 - (4 * η k)⁻¹ := by
        have h1 : (L : ℝ) / 2 ≤ (2 * η k)⁻¹ := by
          have := div_le_div_of_nonneg_right (hηL k) (by positivity : 0 ≤ 2 * η k)
          field_simp [(hη_pos k).ne'] at this ⊢; linarith
        have : (η k)⁻¹ - (2 * η k)⁻¹ = (2 * η k)⁻¹ := by field_simp [(hη_pos k).ne']; ring
        linarith [show (4 * η k)⁻¹ + (4 * η k)⁻¹ = (2 * η k)⁻¹ by
          field_simp [(hη_pos k).ne']; ring]
      have hGtil_sq : (η k / 4) * ‖Gtil‖ ^ 2 = (4 * η k)⁻¹ * ‖xk1 - xk‖ ^ 2 := by
        dsimp [Gtil]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hη_pos k).le), mul_pow,
          norm_sub_rev xk xk1]
        field_simp [(hη_pos k).ne']
      have hdec : (η k / 4) * ‖Gtil‖ ^ 2 ≤ (f + g) xk - (f + g) xk1 + η k * ‖ξ k ω‖ ^ 2 := by
        have hdrop := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖xk1 - xk‖)
        linarith
      have hG_diff : ‖G k xk - Gtil‖ ≤ ‖ξ k ω‖ := by
        have hsub : G k xk - Gtil = (η k)⁻¹ • (xk1 - P k (xk - η k • F xk)) := by
          dsimp [G, Gtil]; rw [← smul_sub]; congr 1; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hη_pos k).le)]
        have hlipP := (hP k (xk - η k • (F xk + ξ k ω))).norm_sub_le hs hg (hη_pos k)
          (hP k (xk - η k • F xk))
        rw [show (xk - η k • (F xk + ξ k ω)) - (xk - η k • F xk) = -(η k • ξ k ω) by
          rw [smul_add]; abel, norm_neg, norm_smul, Real.norm_of_nonneg (hη_pos k).le] at hlipP
        exact (mul_le_mul_of_nonneg_left hlipP (inv_nonneg.mpr (hη_pos k).le)).trans_eq
          (inv_mul_cancel_left₀ (hη_pos k).ne' _)
      have hG_sq : ‖G k xk‖ ^ 2 ≤ 2 * ‖Gtil‖ ^ 2 + 2 * ‖ξ k ω‖ ^ 2 := by
        have htri : ‖G k xk‖ ≤ ‖Gtil‖ + ‖G k xk - Gtil‖ := by
          simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub (G k xk) Gtil 0
        have h1 : ‖G k xk‖ ≤ ‖Gtil‖ + ‖ξ k ω‖ := htri.trans (by linarith)
        nlinarith [sq_nonneg (‖Gtil‖ - ‖ξ k ω‖), norm_nonneg (G k xk), norm_nonneg Gtil,
          norm_nonneg (ξ k ω)]
      nlinarith [hη_pos k]
    have hnoise_bd : ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σSq k := by
      rw [← integral_condExp (ℱ.le k)]
      simpa [probReal_univ] using integral_mono_ae integrable_condExp (integrable_const _) (hσ k)
    have hi1 := hΦ_int k; have hi2 := hΦ_int (k + 1)
    have hi3 := (hξ_L2 k).norm.integrable_sq.const_mul ((5 / 4) * η k)
    have hi := integral_mono ((hG_int k).const_mul (η k / 8)) ((hi1.sub hi2).add hi3) hpt
    have ha := integral_add (hi1.sub hi2) hi3; have hs := integral_sub hi1 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs hi
    rw [integral_const_mul, ha, hs, integral_const_mul] at hi
    dsimp only [Pi.add_apply] at hi ⊢
    linarith [hi, mul_le_mul_of_nonneg_left hnoise_bd
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) (hη_pos k).le)]
  have htel : ∑ k ∈ range T, η k * ∫ ω, ‖G k (x k ω)‖ ^ 2 ∂μ ≤
      8 * ((f + g) x₀ - ∫ ω, (f + g) (x T ω) ∂μ) + 10 * ∑ k ∈ range T, η k * σSq k := by
    induction T with
    | zero => simp [x, proxSGDIter, probReal_univ]
    | succ T ih => rw [sum_range_succ, sum_range_succ]; linarith [hEstep T]
  have hLow_T : ΦLow ≤ ∫ ω, (f + g) (x T ω) ∂μ := by
    simpa [probReal_univ] using
      integral_mono (integrable_const ΦLow) (hΦ_int T) fun ω ↦ hLow _ (hmem T ω)
  linarith
end CompositeProximalSGD
end OptimizationDynamics.StochasticOptimization
