/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Convergence.StochasticOptimization.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.Martingale.SharpFreedman
import OptimizationDynamics.Operator.SmoothGradient
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Heavy-tailed clipped SGD with `p ∈ (1, 2]` moments (`8.10`)

Formalizes norm clipping `normClip` on arbitrary real Banach spaces and heavy-tailed clipped
stochastic gradient descent with bounded conditional `p`-th moment `μ[‖ξ_k‖ ^ p | ℱ_k] ≤ σ ^ p`
for `p ∈ (1, 2]` on arbitrary complete real Hilbert spaces `E` and filtered probability spaces
`(Ω, ℱ, μ)` ([zhang2020adaptive]).

Main results:
- `normClip`, `norm_normClip_le`, `norm_normClip_sub_self_le`, `norm_normClip_le_norm`,
  `continuous_normClip`, `norm_normClip_sub_self_le_rpow`, and `norm_normClip_sq_le_rpow` on any
  real normed space `E`.
- Conditional bias and second-moment bounds `heavy_tail_clip_bias_le`,
  `heavy_tail_clip_second_moment_le`, and `heavy_tail_clip_centered_second_moment_le`.
- `heavy_tailed_clipped_sgd_nonconvex_expected_le`: unbounded-gradient expected stationarity bound
  with AM–GM bias absorption.
- `heavy_tailed_clipped_sgd_nonconvex_high_prob_le`: sharp Bernstein high-probability bound
  decomposing both the linear martingale noise and the random clipped norm squared `‖e_k‖²`,
  preserving the exact `L η² M^(2-p) σ^p` leading term rather than `L η² M²`.
- `heavy_tailed_clipped_sgd_nonconvex_optimal_rate`: explicit parameter choice yielding the exact
  minimax `O(T ^ (-(2 p - 2) / (3 p - 2)))` nonconvex expected stationarity rate.
- `heavy_tailed_clipped_sgd_convex_expected_le`: ergodic expected objective-gap bound for
  convex smooth optimization under bounded iterates.
- `heavy_tailed_clipped_sgd_strongly_convex_expected_le`: global, unbounded-domain expected
  squared-distance convergence for `μs`-strongly convex smooth optimization.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section PointwiseHeavyTailClip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm-clipping operator on any real normed space:
`normClip M v = if ‖v‖ ≤ M then v else (M / ‖v‖) • v`. -/
@[expose]
noncomputable def normClip (M : ℝ) (v : E) : E :=
  if ‖v‖ ≤ M then v else (M / ‖v‖) • v

/-- The clipped vector has norm at most `M` when `0 ≤ M`. -/
@[folklore, nolint taxonomy]
lemma norm_normClip_le {M : ℝ} (hM : 0 ≤ M) (v : E) : ‖normClip M v‖ ≤ M := by
  dsimp [normClip]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hM (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Clipping never increases the norm: `‖normClip M v‖ ≤ ‖v‖` when `0 ≤ M`. -/
@[folklore, nolint taxonomy]
lemma norm_normClip_le_norm {M : ℝ} (hM : 0 ≤ M) (v : E) : ‖normClip M v‖ ≤ ‖v‖ := by
  dsimp [normClip]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hM (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hpos.le), div_mul_cancel₀ _ hpos.ne']
    exact (not_le.mp h).le

/-- Clipping error satisfies `‖normClip M v - v‖ ≤ ‖v‖` when `0 ≤ M`. -/
@[folklore, nolint taxonomy]
lemma norm_normClip_sub_self_le {M : ℝ} (hM : 0 ≤ M) (v : E) :
    ‖normClip M v - v‖ ≤ ‖v‖ := by
  dsimp [normClip]
  split_ifs with h
  · simp
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hM (not_le.mp h)
    have hrew : (M / ‖v‖) • v - v = (M / ‖v‖ - 1) • v := by rw [sub_smul, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs]
    have hlt : M / ‖v‖ < 1 := (div_lt_one hpos).mpr (not_le.mp h)
    rw [abs_of_neg (sub_neg.mpr hlt)]
    have : -(M / ‖v‖ - 1) = 1 - M / ‖v‖ := by ring
    rw [this]
    nlinarith [div_nonneg hM hpos.le]

/-- Continuity of `normClip M` on any real normed space when `0 < M`. -/
@[folklore, nolint taxonomy]
lemma continuous_normClip {M : ℝ} (hM : 0 < M) : Continuous (normClip (E := E) M) := by
  have hclip_eq : normClip (E := E) M = fun v ↦ (M / max M ‖v‖) • v := by
    ext v; dsimp [normClip]; split_ifs with h
    · rw [max_eq_left h, div_self hM.ne', one_smul]
    · rw [max_eq_right (le_of_not_ge h)]
  rw [hclip_eq]
  exact (continuous_const.div (continuous_const.max continuous_norm)
    fun v ↦ (lt_of_lt_of_le hM (le_max_left _ _)).ne').smul continuous_id

/-- Pointwise heavy-tail clipping bias inequality in any real normed space:
for `0 < M` and `1 ≤ p`, `‖normClip M v - v‖ ≤ ‖v‖ ^ p / M ^ (p - 1)`. -/
@[folklore, nolint taxonomy]
lemma norm_normClip_sub_self_le_rpow {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p) (v : E) :
    ‖normClip M v - v‖ ≤ ‖v‖ ^ p / M ^ (p - 1) := by
  have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM _
  by_cases h : ‖v‖ ≤ M
  · simp only [normClip, ite_eq_left h, sub_self, norm_zero]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg v) _) hMp_pos.le
  · have hgt : M < ‖v‖ := not_le.mp h
    have h1 : ‖normClip M v - v‖ ≤ ‖v‖ := norm_normClip_sub_self_le hM.le v
    have h2 : ‖v‖ ≤ ‖v‖ ^ p / M ^ (p - 1) := by
      rw [le_div_iff₀ hMp_pos]
      have hmul : ‖v‖ * M ^ (p - 1) ≤ ‖v‖ * ‖v‖ ^ (p - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hM.le hgt.le (sub_nonneg.mpr hp)) (norm_nonneg v)
      have hpow : ‖v‖ * ‖v‖ ^ (p - 1) = ‖v‖ ^ p := by
        have hv_pos : 0 < ‖v‖ := hM.trans hgt
        calc ‖v‖ * ‖v‖ ^ (p - 1)
            = ‖v‖ ^ (1 : ℝ) * ‖v‖ ^ (p - 1) := by rw [Real.rpow_one]
          _ = ‖v‖ ^ (1 + (p - 1)) := (Real.rpow_add hv_pos 1 (p - 1)).symm
          _ = ‖v‖ ^ p := by ring_nf
      exact hmul.trans_eq hpow
    exact h1.trans h2

/-- Pointwise heavy-tail clipped second-moment bound in any real normed space:
for `0 < M` and `1 ≤ p ≤ 2`, `‖normClip M v‖ ^ 2 ≤ M ^ (2 - p) * ‖v‖ ^ p`. -/
@[folklore, nolint taxonomy]
lemma norm_normClip_sq_le_rpow {M p : ℝ} (hM : 0 < M) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (v : E) :
    ‖normClip M v‖ ^ 2 ≤ M ^ (2 - p) * ‖v‖ ^ p := by
  have hle_M : ‖normClip M v‖ ≤ M := norm_normClip_le hM.le v
  have hle_v : ‖normClip M v‖ ≤ ‖v‖ := norm_normClip_le_norm hM.le v
  have hc_nn : 0 ≤ ‖normClip M v‖ := norm_nonneg _
  by_cases hc : ‖normClip M v‖ = 0
  · rw [hc, zero_pow two_ne_zero]
    exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (norm_nonneg v) _)
  · have hc_pos : 0 < ‖normClip M v‖ := lt_of_le_of_ne hc_nn (Ne.symm hc)
    have h1 : ‖normClip M v‖ ^ (2 - p) ≤ M ^ (2 - p) :=
      Real.rpow_le_rpow hc_nn hle_M (sub_nonneg.mpr hp2)
    have h2 : ‖normClip M v‖ ^ p ≤ ‖v‖ ^ p :=
      Real.rpow_le_rpow hc_nn hle_v (by linarith)
    calc ‖normClip M v‖ ^ 2
        = ‖normClip M v‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = ‖normClip M v‖ ^ ((2 - p) + p) := by ring_nf
      _ = ‖normClip M v‖ ^ (2 - p) * ‖normClip M v‖ ^ p := Real.rpow_add hc_pos (2 - p) p
      _ ≤ M ^ (2 - p) * ‖v‖ ^ p :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hc_nn _) (Real.rpow_nonneg hM.le _)

end PointwiseHeavyTailClip

private lemma norm_add_sq_le_two' {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

private lemma robbinsMonro_adapted' {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {F : E → E} {L : NNReal} (hL : LipschitzWith L F)
    (η : ℕ → ℝ) (g : ℕ → Ω → E) (x₀ : E)
    (hgm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) :
    StronglyAdapted ℱ (robbinsMonro F η g (fun _ ↦ x₀)) := by
  intro k
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hprev : StronglyMeasurable[ℱ (k + 1)] (robbinsMonro F η g (fun _ ↦ x₀) k) :=
      ih.mono (ℱ.mono (Nat.le_succ k))
    have hF : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F (robbinsMonro F η g (fun _ ↦ x₀) k ω)) :=
      hL.continuous.comp_stronglyMeasurable hprev
    exact hprev.sub ((hF.add (hgm k)).const_smul (η k))

private lemma condExp_norm_le_const {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → E} {M : ℝ}
    (hf : Integrable f μ) (hbd : ∀ ω, ‖f ω‖ ≤ M) :
    ∀ᵐ ω ∂μ, ‖μ[f | m] ω‖ ≤ M := by
  filter_upwards [norm_condExp_le (μ := μ) (m := m) f,
    condExp_mono (m := m) hf.norm (integrable_const M) (ae_of_all _ hbd)] with ω h1 h2
  exact h1.trans (h2.trans_eq (congrArg (fun g : Ω → ℝ ↦ g ω) (condExp_const hm M)))

section ConditionalHeavyTailClip

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Conditional clipping bias bound under finite conditional `p`-th moment (`1 ≤ p`, `0 < M`):
if `μ[ξ | ℱ k] = 0` a.s. and `μ[‖ξ‖ ^ p | ℱ k] ≤ σ ^ p` a.s., then
`‖μ[normClip M ∘ ξ | ℱ k]‖ ≤ σ ^ p / M ^ (p - 1)` a.s. -/
@[folklore, nolint taxonomy]
lemma heavy_tail_clip_bias_le [IsFiniteMeasure μ]
    {M p σ : ℝ} {ξ : Ω → E} {k : ℕ}
    (hM : 0 < M) (hp : 1 ≤ p)
    (hξ_m : StronglyMeasurable[ℱ (k + 1)] ξ)
    (hξ_int : Integrable ξ μ)
    (hξp_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ p) μ)
    (hξ_zero : μ[ξ | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    ∀ᵐ ω ∂μ, ‖μ[fun ω ↦ normClip M (ξ ω) | ℱ k] ω‖ ≤ σ ^ p / M ^ (p - 1) := by
  let e : Ω → E := fun ω ↦ normClip M (ξ ω)
  have he_m : StronglyMeasurable[ℱ (k + 1)] e :=
    (continuous_normClip hM).comp_stronglyMeasurable hξ_m
  have he_int : Integrable e μ :=
    Integrable.of_bound ((he_m.mono (ℱ.le _)).aestronglyMeasurable) M
      (ae_of_all _ fun ω ↦ norm_normClip_le hM.le (ξ ω))
  have hbeq : μ[e | ℱ k] =ᵐ[μ] μ[fun ω ↦ e ω - ξ ω | ℱ k] := by
    have hsub := condExp_sub he_int hξ_int (ℱ k)
    filter_upwards [hsub, hξ_zero] with ω h1 h2
    have h1' : μ[fun ω ↦ e ω - ξ ω | ℱ k] ω = μ[e | ℱ k] ω - μ[ξ | ℱ k] ω := h1
    rw [h1', h2, Pi.zero_apply, sub_zero]
  have hpt (ω : Ω) : ‖e ω - ξ ω‖ ≤ ‖ξ ω‖ ^ p / M ^ (p - 1) :=
    norm_normClip_sub_self_le_rpow hM hp (ξ ω)
  have hmono := condExp_mono (m := ℱ k) (he_int.sub hξ_int).norm
    (hξp_int.div_const (M ^ (p - 1))) (ae_of_all _ hpt)
  have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM _
  filter_upwards [hbeq, norm_condExp_le (μ := μ) (m := ℱ k) (fun ω ↦ e ω - ξ ω),
    hmono, condExp_smul (μ := μ) (m := ℱ k) (M ^ (p - 1))⁻¹ (fun ω ↦ ‖ξ ω‖ ^ p),
    hξ_pmom] with ω h1 h2 h3 h4 h5
  have hdiv : μ[fun ω ↦ ‖ξ ω‖ ^ p / M ^ (p - 1) | ℱ k] ω =
      (M ^ (p - 1))⁻¹ * μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ω := by
    have h4' : μ[fun ω ↦ (M ^ (p - 1))⁻¹ * ‖ξ ω‖ ^ p | ℱ k] ω =
        (M ^ (p - 1))⁻¹ * μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ω := h4
    simpa only [div_eq_inv_mul] using h4'
  calc ‖μ[e | ℱ k] ω‖
      = ‖μ[fun ω ↦ e ω - ξ ω | ℱ k] ω‖ := by rw [h1]
    _ ≤ μ[fun ω ↦ ‖e ω - ξ ω‖ | ℱ k] ω := h2
    _ ≤ μ[fun ω ↦ ‖ξ ω‖ ^ p / M ^ (p - 1) | ℱ k] ω := h3
    _ = (M ^ (p - 1))⁻¹ * μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ω := hdiv
    _ ≤ (M ^ (p - 1))⁻¹ * σ ^ p := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hMp_pos.le)
    _ = σ ^ p / M ^ (p - 1) := by rw [div_eq_inv_mul]

omit [CompleteSpace E] in
/-- Conditional second-moment bound for clipped heavy-tailed noise (`1 ≤ p ≤ 2`, `0 < M`):
`μ[‖normClip M (ξ ω)‖ ^ 2 | ℱ k] ≤ M ^ (2 - p) * σ ^ p` a.s. -/
@[folklore, nolint taxonomy]
lemma heavy_tail_clip_second_moment_le [IsFiniteMeasure μ]
    {M p σ : ℝ} {ξ : Ω → E} {k : ℕ}
    (hM : 0 < M) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hξ_m : StronglyMeasurable[ℱ (k + 1)] ξ)
    (hξp_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ p) μ)
    (hξ_pmom : μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    ∀ᵐ ω ∂μ, μ[fun ω ↦ ‖normClip M (ξ ω)‖ ^ 2 | ℱ k] ω ≤ M ^ (2 - p) * σ ^ p := by
  let e : Ω → E := fun ω ↦ normClip M (ξ ω)
  have he_m : StronglyMeasurable[ℱ (k + 1)] e :=
    (continuous_normClip hM).comp_stronglyMeasurable hξ_m
  have he_L2 : MemLp e 2 μ :=
    MemLp.of_bound ((he_m.mono (ℱ.le _)).aestronglyMeasurable) M
      (ae_of_all _ fun ω ↦ norm_normClip_le hM.le (ξ ω))
  have hmono := condExp_mono (m := ℱ k) he_L2.norm.integrable_sq
    (hξp_int.const_mul (M ^ (2 - p)))
    (ae_of_all _ fun ω ↦ norm_normClip_sq_le_rpow hM hp1 hp2 (ξ ω))
  filter_upwards [hmono,
    condExp_smul (μ := μ) (m := ℱ k) (M ^ (2 - p)) (fun ω ↦ ‖ξ ω‖ ^ p),
    hξ_pmom] with ω h1 h2 h3
  have h2' : μ[fun ω ↦ M ^ (2 - p) * ‖ξ ω‖ ^ p | ℱ k] ω =
      M ^ (2 - p) * μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ω := h2
  calc μ[fun ω ↦ ‖e ω‖ ^ 2 | ℱ k] ω
      ≤ μ[fun ω ↦ M ^ (2 - p) * ‖ξ ω‖ ^ p | ℱ k] ω := h1
    _ = M ^ (2 - p) * μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ω := h2'
    _ ≤ M ^ (2 - p) * σ ^ p := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hM.le _)

/-- Centered conditional second-moment bound for clipped heavy-tailed noise in any real normed
space: `μ[‖e_k - b_k‖² | ℱ_k] ≤ 2 M^(2-p) σ^p + 2 (σ^p / M^(p-1))²` a.s. -/
@[folklore, nolint taxonomy]
lemma heavy_tail_clip_centered_second_moment_le [IsFiniteMeasure μ]
    {M p σ : ℝ} {ξ : Ω → E} {k : ℕ}
    (hM : 0 < M) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hξ_m : StronglyMeasurable[ℱ (k + 1)] ξ)
    (hξ_int : Integrable ξ μ)
    (hξp_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ p) μ)
    (hξ_zero : μ[ξ | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : μ[fun ω ↦ ‖ξ ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    let e : Ω → E := fun ω ↦ normClip M (ξ ω)
    let b : Ω → E := μ[e | ℱ k]
    ∀ᵐ ω ∂μ, μ[fun ω ↦ ‖e ω - b ω‖ ^ 2 | ℱ k] ω ≤
      2 * M ^ (2 - p) * σ ^ p + 2 * (σ ^ p / M ^ (p - 1)) ^ 2 := by
  let e : Ω → E := fun ω ↦ normClip M (ξ ω)
  let b : Ω → E := μ[e | ℱ k]
  have he_m : StronglyMeasurable[ℱ (k + 1)] e :=
    (continuous_normClip hM).comp_stronglyMeasurable hξ_m
  have he_L2 : MemLp e 2 μ :=
    MemLp.of_bound ((he_m.mono (ℱ.le _)).aestronglyMeasurable) M
      (ae_of_all _ fun ω ↦ norm_normClip_le hM.le (ξ ω))
  have hb_bd : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ σ ^ p / M ^ (p - 1) :=
    heavy_tail_clip_bias_le hM hp1 hξ_m hξ_int hξp_int hξ_zero hξ_pmom
  have hb_M : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ M :=
    condExp_norm_le_const (ℱ.le k) (he_L2.integrable one_le_two)
      (fun ω ↦ norm_normClip_le hM.le (ξ ω))
  have hb_L2 : MemLp b 2 μ :=
    MemLp.of_bound ((stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable) M hb_M
  have hd_L2 : MemLp (fun ω ↦ e ω - b ω) 2 μ := he_L2.sub hb_L2
  have hpt (ω : Ω) : ‖e ω - b ω‖ ^ 2 ≤ 2 * ‖e ω‖ ^ 2 + 2 * ‖b ω‖ ^ 2 := by
    simpa [sub_eq_add_neg] using norm_add_sq_le_two' (e ω) (-b ω)
  have hmono := condExp_mono (m := ℱ k) hd_L2.norm.integrable_sq
    ((he_L2.norm.integrable_sq.const_mul 2).add (hb_L2.norm.integrable_sq.const_mul 2))
    (ae_of_all _ hpt)
  have hadd := condExp_add (he_L2.norm.integrable_sq.const_mul 2)
    (hb_L2.norm.integrable_sq.const_mul 2) (ℱ k)
  have he_sm := heavy_tail_clip_second_moment_le hM hp1 hp2 hξ_m hξp_int hξ_pmom
  have hb_sq_le : ∀ᵐ ω ∂μ, ‖b ω‖ ^ 2 ≤ (σ ^ p / M ^ (p - 1)) ^ 2 :=
    hb_bd.mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hce_b : μ[fun ω ↦ ‖b ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ (σ ^ p / M ^ (p - 1)) ^ 2 := by
    have h1 := condExp_mono (m := ℱ k) hb_L2.norm.integrable_sq
      (integrable_const ((σ ^ p / M ^ (p - 1)) ^ 2)) hb_sq_le
    filter_upwards [h1] with ω hω
    exact hω.trans_eq (congrArg (fun g : Ω → ℝ ↦ g ω)
      (condExp_const (ℱ.le k) ((σ ^ p / M ^ (p - 1)) ^ 2)))
  filter_upwards [hmono, hadd,
    condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ ‖e ω‖ ^ 2),
    condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ ‖b ω‖ ^ 2),
    he_sm, hce_b] with ω h0 ha hs1 hs2 hsm hbm
  have ha' : μ[fun ω ↦ 2 * ‖e ω‖ ^ 2 + 2 * ‖b ω‖ ^ 2 | ℱ k] ω =
      μ[fun ω ↦ 2 * ‖e ω‖ ^ 2 | ℱ k] ω + μ[fun ω ↦ 2 * ‖b ω‖ ^ 2 | ℱ k] ω := ha
  have hs1' : μ[fun ω ↦ 2 * ‖e ω‖ ^ 2 | ℱ k] ω = 2 * μ[fun ω ↦ ‖e ω‖ ^ 2 | ℱ k] ω := hs1
  have hs2' : μ[fun ω ↦ 2 * ‖b ω‖ ^ 2 | ℱ k] ω = 2 * μ[fun ω ↦ ‖b ω‖ ^ 2 | ℱ k] ω := hs2
  have hcomb : μ[fun ω ↦ ‖e ω - b ω‖ ^ 2 | ℱ k] ω ≤
      2 * μ[fun ω ↦ ‖e ω‖ ^ 2 | ℱ k] ω + 2 * μ[fun ω ↦ ‖b ω‖ ^ 2 | ℱ k] ω := by
    have h0' : μ[fun ω ↦ ‖e ω - b ω‖ ^ 2 | ℱ k] ω ≤
        μ[fun ω ↦ 2 * ‖e ω‖ ^ 2 + 2 * ‖b ω‖ ^ 2 | ℱ k] ω := h0
    linarith
  linarith

end ConditionalHeavyTailClip

section HeavyTailedClippedSGD

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

omit [CompleteSpace E] in
private lemma smooth_grad_sq_le_two_L_gap {f : E → ℝ} {F : E → E} {L : NNReal} {xStar : E}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hmin : ∀ z, f xStar ≤ f z) (x : E) :
    ‖F x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f xStar) := by
  by_cases hL0 : (L : ℝ) = 0
  · have hconst : F x = F xStar := by
      have := hL.dist_le_mul x xStar
      rw [hL0, zero_mul] at this
      exact dist_eq_zero.mp (le_antisymm this dist_nonneg)
    have hFx0 : F xStar = 0 := by
      by_contra hne
      let v : E := F xStar
      have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hline : HasDerivAt (fun t : ℝ ↦ f (xStar + t • v)) (‖v‖ ^ 2) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
          simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add xStar
        have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hF xStar) hlin
        exact (by simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq, v] using hc :
          HasDerivAt (f ∘ fun t : ℝ ↦ xStar + t • v) (‖v‖ ^ 2) 0)
      have hge0 : 0 ≤ ‖v‖ ^ 2 := by
        have ht := hline.tendsto_slope_zero_right
        refine ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht' ↦ ?_)
        simp only [zero_smul, add_zero, smul_eq_mul, Set.mem_Ioi] at ht' ⊢
        exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr (hmin _))
      have hle0 : ‖v‖ ^ 2 ≤ 0 := by
        have ht := hline.tendsto_slope_zero_left
        refine le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht' ↦ ?_)
        simp only [zero_smul, add_zero, smul_eq_mul, Set.mem_Iio] at ht' ⊢
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht'.le) (sub_nonneg.mpr (hmin _))
      linarith
    rw [hconst, hFx0, hL0]; simp
  · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
    have hd := descentLemma convex_univ (mem_univ x)
      (mem_univ (x - (L : ℝ)⁻¹ • F x)) (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hsub : x - (L : ℝ)⁻¹ • F x - x = -((L : ℝ)⁻¹ • F x) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hd
    have hm := hmin (x - (L : ℝ)⁻¹ • F x)
    have hsimp : -((L : ℝ)⁻¹ * ‖F x‖ ^ 2) + (L : ℝ) * (((L : ℝ)⁻¹) ^ 2 * ‖F x‖ ^ 2) / 2 =
        -(‖F x‖ ^ 2 / (2 * (L : ℝ))) := by field_simp [hLpos.ne']; ring
    have hle : ‖F x‖ ^ 2 / (2 * (L : ℝ)) ≤ f x - f xStar := by linarith
    exact (div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mp hle |>.trans_eq (by ring)

/-- **Expected stationarity bound for heavy-tailed clipped SGD (`8.10`, `[zhang2020adaptive]`).**
On an arbitrary complete real Hilbert space `E`, assumes only a bounded conditional `p`-th moment
`μ[‖ξ_k‖ ^ p | ℱ_k] ≤ σ ^ p` for `p ∈ (1, 2]` (allowing infinite variance when `p < 2`) and NO
global gradient-norm bound `‖∇f(z)‖ ≤ G`. Under `L`-smoothness, `fLow ≤ f`, and `L η ≤ 1/4`,
AM–GM absorption of the clipping bias gives:
`E[(∑_{k<T} ‖∇f(x_k)‖²) / T] ≤ 4(f(x₀) - fLow)/(T η) + 2(σ^p / M^(p-1))² + 4 L η M^(2-p) σ^p`.

This differs from `[zhang2020adaptive]` by analyzing additive clipped noise with conditional
`p`-th moments on arbitrary complete real Hilbert spaces without requiring bounded gradients. -/
@[main_result,
  cite zhang2020adaptive "Theorem 4 (Heavy-tailed clipped SGD, nonconvex)" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem heavy_tailed_clipped_sgd_nonconvex_expected_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc M p σ fLow : ℝ}
    {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLow : ∀ z, fLow ≤ f z)
    (hM : 0 < M) (hp1 : 1 < p) (hp2 : p ≤ 2) (_hσ : 0 ≤ σ)
    (hη_pos : 0 < ηc) (hηL : (L : ℝ) * ηc ≤ 1 / 4)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξp_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ p) μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p)
    (hT : 0 < T) :
    let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
    let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
    (∫ ω, (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ) ∂μ) ≤
      4 * (f x₀ - fLow) / ((T : ℝ) * ηc) +
        2 * (σ ^ p / M ^ (p - 1)) ^ 2 +
        4 * (L : ℝ) * ηc * M ^ (2 - p) * σ ^ p := by
  let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
  let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
  let b : ℕ → Ω → E := fun k ↦ μ[e k | ℱ k]
  let dvec : ℕ → Ω → E := fun k ω ↦ e k ω - b k ω
  have he_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    (continuous_normClip hM).comp_stronglyMeasurable (hξ_m k)
  have he_bd (k : ℕ) (ω : Ω) : ‖e k ω‖ ≤ M := norm_normClip_le hM.le (ξ k ω)
  have he_L2 (k : ℕ) : MemLp (e k) 2 μ :=
    MemLp.of_bound ((he_m k).mono (ℱ.le _)).aestronglyMeasurable M (ae_of_all _ fun ω ↦ he_bd k ω)
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_adapted' hL (fun _ ↦ ηc) e x₀ he_m
  have hfacts : SGDFacts μ ℱ f F (fun _ ↦ ηc) e x₀ :=
    mkSGDFacts hF hL (fun _ ↦ ηc) e x₀ he_m he_L2
  have hb_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ σ ^ p / M ^ (p - 1) :=
    heavy_tail_clip_bias_le hM hp1.le (hξ_m k) (hξ_int k) (hξp_int k) (hξ_zero k) (hξ_pmom k)
  have he_sm (k : ℕ) : ∀ᵐ ω ∂μ, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ≤ M ^ (2 - p) * σ ^ p :=
    heavy_tail_clip_second_moment_le hM hp1.le hp2 (hξ_m k) (hξp_int k) (hξ_pmom k)
  have hb_M (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ M :=
    condExp_norm_le_const (ℱ.le k) ((he_L2 k).integrable one_le_two) (he_bd k)
  have hb_L2 (k : ℕ) : MemLp (b k) 2 μ :=
    MemLp.of_bound ((stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable) M (hb_M k)
  have hdvec_L2 (k : ℕ) : MemLp (dvec k) 2 μ := (he_L2 k).sub (hb_L2 k)
  have hdvec_zero (k : ℕ) : μ[dvec k | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub ((he_L2 k).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ k) (f := e k)) (ℱ k)
    filter_upwards [hsub] with ω h1
    change μ[e k - b k | ℱ k] ω = 0
    rw [h1, Pi.sub_apply,
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp]
    simp
  have hint_inner_d (k : ℕ) : Integrable (fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ) μ := by
    have hFm := (hL.continuous.comp_stronglyMeasurable (hadapt k)).mono (ℱ.le k)
    exact ((hfacts.memLp_grad k).norm.integrable_mul (hdvec_L2 k).norm).mono'
      (hFm.aestronglyMeasurable.inner ((he_m k).mono (ℱ.le _) |>.sub
        (stronglyMeasurable_condExp.mono (ℱ.le k))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  have hint_d_zero (k : ℕ) : ∫ ω, ⟪F (x k ω), dvec k ω⟫_ℝ ∂μ = 0 := by
    have hFm := hL.continuous.comp_stronglyMeasurable (hadapt k)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hFm
      (hint_inner_d k) ((hdvec_L2 k).integrable one_le_two)
    rw [← integral_condExp (ℱ.le k)]
    have hce_zero : μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hdvec_zero k] with ω h1 h2
      change μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω = _ at h1
      change μ[dvec k | ℱ k] ω = 0 at h2
      rw [h1, h2, map_zero]; rfl
    exact integral_eq_zero_of_ae hce_zero
  have hint_e_sq_le (k : ℕ) : ∫ ω, ‖e k ω‖ ^ 2 ∂μ ≤ M ^ (2 - p) * σ ^ p := by
    rw [← integral_condExp (ℱ.le k)]
    calc ∫ ω, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ∂μ
        ≤ ∫ _ω, M ^ (2 - p) * σ ^ p ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) (he_sm k)
      _ = M ^ (2 - p) * σ ^ p := by simp
  have hstep_int (k : ℕ) :
      ∫ ω, f (x (k + 1) ω) ∂μ + (ηc / 4) * ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, f (x k ω) ∂μ + (ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
          (L : ℝ) * ηc ^ 2 * M ^ (2 - p) * σ ^ p := by
    have hpt : ∀ᵐ ω ∂μ,
        f (x (k + 1) ω) + (ηc / 4) * ‖F (x k ω)‖ ^ 2 ≤
          f (x k ω) - ηc * ⟪F (x k ω), dvec k ω⟫_ℝ +
            (ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 + (L : ℝ) * ηc ^ 2 * ‖e k ω‖ ^ 2 := by
      filter_upwards [hb_bd k] with ω hbb
      have hd := descentLemma convex_univ (mem_univ (x k ω)) (mem_univ (x (k + 1) ω))
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hdiff : x (k + 1) ω - x k ω = -(ηc • (F (x k ω) + e k ω)) := by
        change robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀) (k + 1) ω - x k ω = _
        rw [robbinsMonro_succ]; abel
      rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
      have hsq := norm_add_sq_le_two' (F (x k ω)) (e k ω)
      have he_split : -⟪F (x k ω), e k ω⟫_ℝ =
          -⟪F (x k ω), dvec k ω⟫_ℝ - ⟪F (x k ω), b k ω⟫_ℝ := by
        dsimp [dvec]; rw [inner_sub_right]; ring
      have hb_in : -⟪F (x k ω), b k ω⟫_ℝ ≤
          (1 / 2) * ‖F (x k ω)‖ ^ 2 + (1 / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 := by
        have hcs : -⟪F (x k ω), b k ω⟫_ℝ ≤ ‖F (x k ω)‖ * ‖b k ω‖ := by
          simpa [inner_neg_right, norm_neg] using real_inner_le_norm (F (x k ω)) (-b k ω)
        have ham : ‖F (x k ω)‖ * ‖b k ω‖ ≤ (1 / 2) * ‖F (x k ω)‖ ^ 2 + (1 / 2) * ‖b k ω‖ ^ 2 := by
          nlinarith [sq_nonneg (‖F (x k ω)‖ - ‖b k ω‖)]
        have hbsq : ‖b k ω‖ ^ 2 ≤ (σ ^ p / M ^ (p - 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbb 2
        linarith
      have hL1 : (L : ℝ) * ηc ^ 2 ≤ ηc / 4 := by nlinarith [hηL, hη_pos]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2 / 2)
      have h2 := mul_le_mul_of_nonneg_right hL1 (sq_nonneg ‖F (x k ω)‖)
      have h4 := mul_le_mul_of_nonneg_left hb_in hη_pos.le
      have h5 := congrArg (ηc * ·) he_split
      linarith
    have hint_lhs : Integrable (fun ω ↦ f (x (k + 1) ω) + (ηc / 4) * ‖F (x k ω)‖ ^ 2) μ :=
      (hfacts.integrable_obj (k + 1)).add ((hfacts.integrable_grad_sq k).const_mul (ηc / 4))
    have hint_rhs : Integrable (fun ω ↦
        f (x k ω) - ηc * ⟪F (x k ω), dvec k ω⟫_ℝ +
          (ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 + (L : ℝ) * ηc ^ 2 * ‖e k ω‖ ^ 2) μ :=
      (((hfacts.integrable_obj k).sub ((hint_inner_d k).const_mul ηc)).add
        (integrable_const _)).add ((hfacts.integrable_noise_sq k).const_mul _)
    have hm := integral_mono_ae hint_lhs hint_rhs hpt
    have hrhs_eq : ∫ ω, (f (x k ω) - ηc * ⟪F (x k ω), dvec k ω⟫_ℝ +
        (ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 + (L : ℝ) * ηc ^ 2 * ‖e k ω‖ ^ 2) ∂μ =
        ∫ ω, f (x k ω) ∂μ + (ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
          (L : ℝ) * ηc ^ 2 * ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
      have h1 := integral_add (((hfacts.integrable_obj k).sub ((hint_inner_d k).const_mul ηc)).add
        (integrable_const ((ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2)))
        ((hfacts.integrable_noise_sq k).const_mul ((L : ℝ) * ηc ^ 2))
      have h2 := integral_add ((hfacts.integrable_obj k).sub ((hint_inner_d k).const_mul ηc))
        (integrable_const ((ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2))
      have h3 := integral_sub (hfacts.integrable_obj k) ((hint_inner_d k).const_mul ηc)
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, hint_d_zero k, mul_zero, sub_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hlhs_eq : ∫ ω, (f (x (k + 1) ω) + (ηc / 4) * ‖F (x k ω)‖ ^ 2) ∂μ =
        ∫ ω, f (x (k + 1) ω) ∂μ + (ηc / 4) * ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := by
      rw [integral_add (hfacts.integrable_obj (k + 1)) ((hfacts.integrable_grad_sq k).const_mul _),
        integral_const_mul]
    rw [hlhs_eq, hrhs_eq] at hm
    have hL_nn : 0 ≤ (L : ℝ) * ηc ^ 2 := by positivity
    nlinarith [hint_e_sq_le k]
  have htel : ∀ n : ℕ,
      ∫ ω, f (x n ω) ∂μ + (ηc / 4) * ∑ k ∈ range n, ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ ≤
        f x₀ + (n : ℝ) * ((ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
          (L : ℝ) * ηc ^ 2 * M ^ (2 - p) * σ ^ p) := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [sum_range_succ, mul_add, Nat.cast_succ]
      linarith [hstep_int n]
  have hlow_int : fLow ≤ ∫ ω, f (x T ω) ∂μ := by
    simpa using integral_mono (integrable_const fLow) (hfacts.integrable_obj T)
      (fun ω ↦ hLow (x T ω))
  have hsum_eq : (∫ ω, (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ) ∂μ) =
      (∑ k ∈ range T, ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) / (T : ℝ) := by
    rw [integral_div, integral_finsetSum _ fun k _ ↦ hfacts.integrable_grad_sq k]
  change (∫ ω, (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ) ∂μ) ≤ _
  rw [hsum_eq]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hbound : (ηc / 4) * ∑ k ∈ range T, ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ ≤
      (f x₀ - fLow) + (T : ℝ) * ((ηc / 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
        (L : ℝ) * ηc ^ 2 * M ^ (2 - p) * σ ^ p) := by
    linarith [htel T, hlow_int]
  rw [div_le_iff₀ hTpos]
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4 / ηc)
  have hsimp_lhs : (4 / ηc) * ((ηc / 4) * ∑ k ∈ range T, ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) =
      ∑ k ∈ range T, ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := by field_simp [hη_pos.ne']
  rw [hsimp_lhs] at hmul
  refine hmul.trans_eq ?_
  field_simp [hη_pos.ne', hTpos.ne']
  ring

/-- **Sharp high-probability bound for heavy-tailed clipped SGD (`8.10`, `[zhang2020adaptive]`).**
Assumes only a bounded conditional `p`-th moment `μ[‖ξ_k‖ ^ p | ℱ_k] ≤ σ ^ p` for `p ∈ (1, 2]`
on an arbitrary complete real Hilbert space `E`. Decomposes both the linear noise
`-η ⟪F(x_k), e_k - b_k⟫` and the random quadratic clipping term `L η² (‖e_k‖² - μ[‖e_k‖² | ℱ_k])`
into a single bounded martingale difference and applies `one_sided_bernstein_sharp`, preserving the
sharp `L η² M^(2-p) σ^p` expected variance term instead of the crude `L η² M²` bound.

This differs from `[zhang2020adaptive]` by using sharp conditional Bernstein concentration for
both the linear and quadratic clipped noise terms on arbitrary complete real Hilbert spaces. -/
@[main_result,
  cite zhang2020adaptive "Theorem 4 (High-probability heavy-tailed clipped SGD)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := highProbability)]
theorem heavy_tailed_clipped_sgd_nonconvex_high_prob_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc M p σ G fLow t : ℝ}
    {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLow : ∀ z, fLow ≤ f z)
    (hG_bd : ∀ z, ‖F z‖ ≤ G)
    (hG : 0 ≤ G) (hM : 0 < M) (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hη_pos : 0 < ηc) (hηL : (L : ℝ) * ηc ≤ 1 / 2)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξp_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ p) μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p)
    (hT : 0 < T) :
    let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
    let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
    let bias := G * (σ ^ p / M ^ (p - 1))
    let m2 := M ^ (2 - p) * σ ^ p
    let vStep := 2 * (ηc * G) ^ 2 * (2 * m2 + 2 * (σ ^ p / M ^ (p - 1)) ^ 2) +
      2 * ((L : ℝ) * ηc ^ 2) ^ 2 * M ^ 2 * m2
    let B := 2 * ηc * G * M + 2 * (L : ℝ) * ηc ^ 2 * M ^ 2
    μ.real {ω | 2 * (f x₀ - fLow + (T : ℝ) * (ηc * bias + (L : ℝ) * ηc ^ 2 * m2) + t) /
        ((T : ℝ) * ηc) < (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * ((T : ℝ) * vStep + B * t / 3))) := by
  let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
  let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
  let b : ℕ → Ω → E := fun k ↦ μ[e k | ℱ k]
  let dvec : ℕ → Ω → E := fun k ω ↦ e k ω - b k ω
  let q : ℕ → Ω → ℝ := fun k ω ↦ ‖e k ω‖ ^ 2
  let qb : ℕ → Ω → ℝ := fun k ↦ μ[q k | ℱ k]
  let d1 : ℕ → Ω → ℝ := fun k ω ↦ -ηc * ⟪F (x k ω), dvec k ω⟫_ℝ
  let d2 : ℕ → Ω → ℝ := fun k ω ↦ (L : ℝ) * ηc ^ 2 * (q k ω - qb k ω)
  let d : ℕ → Ω → ℝ := fun k ω ↦ d1 k ω + d2 k ω
  let bias := G * (σ ^ p / M ^ (p - 1))
  let m2 := M ^ (2 - p) * σ ^ p
  let v1 := (ηc * G) ^ 2 * (2 * m2 + 2 * (σ ^ p / M ^ (p - 1)) ^ 2)
  let v2 := ((L : ℝ) * ηc ^ 2) ^ 2 * M ^ 2 * m2
  let vStep := 2 * v1 + 2 * v2
  let B := 2 * ηc * G * M + 2 * (L : ℝ) * ηc ^ 2 * M ^ 2
  have he_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    (continuous_normClip hM).comp_stronglyMeasurable (hξ_m k)
  have he_bd (k : ℕ) (ω : Ω) : ‖e k ω‖ ≤ M := norm_normClip_le hM.le (ξ k ω)
  have he_L2 (k : ℕ) : MemLp (e k) 2 μ :=
    MemLp.of_bound ((he_m k).mono (ℱ.le _)).aestronglyMeasurable M (ae_of_all _ fun ω ↦ he_bd k ω)
  have hb_m (k : ℕ) : StronglyMeasurable[ℱ k] (b k) := stronglyMeasurable_condExp
  have hb_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ σ ^ p / M ^ (p - 1) :=
    heavy_tail_clip_bias_le hM hp1.le (hξ_m k) (hξ_int k) (hξp_int k) (hξ_zero k) (hξ_pmom k)
  have hb_M (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ M :=
    condExp_norm_le_const (ℱ.le k) ((he_L2 k).integrable one_le_two) (he_bd k)
  have hb_L2 (k : ℕ) : MemLp (b k) 2 μ :=
    MemLp.of_bound ((hb_m k).mono (ℱ.le k)).aestronglyMeasurable M (hb_M k)
  have hdvec_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (dvec k) :=
    (he_m k).sub ((hb_m k).mono (ℱ.mono (Nat.le_succ k)))
  have hdvec_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖dvec k ω‖ ≤ 2 * M := by
    filter_upwards [hb_M k] with ω hω
    calc ‖e k ω - b k ω‖ ≤ ‖e k ω‖ + ‖b k ω‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (he_bd k ω) hω
      _ = 2 * M := by ring
  have hdvec_L2 (k : ℕ) : MemLp (dvec k) 2 μ :=
    MemLp.of_bound ((hdvec_m k).mono (ℱ.le _)).aestronglyMeasurable (2 * M) (hdvec_bd k)
  have hdvec_zero (k : ℕ) : μ[dvec k | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub ((he_L2 k).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ k) (f := e k)) (ℱ k)
    filter_upwards [hsub] with ω h1
    change μ[e k - b k | ℱ k] ω = 0
    rw [h1, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) (hb_m k) integrable_condExp]
    exact sub_self (b k ω)
  have hq_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (q k) := (he_m k).norm.pow 2
  have hq_nn (k : ℕ) (ω : Ω) : 0 ≤ q k ω := sq_nonneg _
  have hq_bd (k : ℕ) (ω : Ω) : q k ω ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (he_bd k ω) 2
  have hq_L2 (k : ℕ) : MemLp (q k) 2 μ :=
    MemLp.of_bound ((hq_m k).mono (ℱ.le _)).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hq_nn k ω)]; exact hq_bd k ω)
  have hqb_m (k : ℕ) : StronglyMeasurable[ℱ k] (qb k) := stronglyMeasurable_condExp
  have hqb_nn (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ qb k ω :=
    condExp_nonneg (ae_of_all _ fun ω ↦ hq_nn k ω)
  have hqb_bd_M2 (k : ℕ) : ∀ᵐ ω ∂μ, qb k ω ≤ M ^ 2 := by
    have h1 := condExp_mono (m := ℱ k) ((hq_L2 k).integrable one_le_two)
      (integrable_const (M ^ 2)) (ae_of_all _ fun ω ↦ hq_bd k ω)
    filter_upwards [h1] with ω hω
    exact hω.trans_eq (congrArg (fun g : Ω → ℝ ↦ g ω) (condExp_const (ℱ.le k) (M ^ 2)))
  have hqb_bd_m2 (k : ℕ) : ∀ᵐ ω ∂μ, qb k ω ≤ m2 :=
    heavy_tail_clip_second_moment_le hM hp1.le hp2 (hξ_m k) (hξp_int k) (hξ_pmom k)
  have hqb_L2 (k : ℕ) : MemLp (qb k) 2 μ :=
    MemLp.of_bound ((hqb_m k).mono (ℱ.le k)).aestronglyMeasurable (M ^ 2)
      (by filter_upwards [hqb_nn k, hqb_bd_M2 k] with ω h1 h2
          rwa [Real.norm_of_nonneg h1])
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_adapted' hL (fun _ ↦ ηc) e x₀ he_m
  have hd1_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d1 k) :=
    ((hL.continuous.comp_stronglyMeasurable (hadapt k |>.mono (ℱ.mono (Nat.le_succ k)))).inner
      (hdvec_m k)).const_mul (-ηc)
  have hd2_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d2 k) :=
    ((hq_m k).sub ((hqb_m k).mono (ℱ.mono (Nat.le_succ k)))).const_mul ((L : ℝ) * ηc ^ 2)
  have hd_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d k) := (hd1_m k).add (hd2_m k)
  have hd1_bd (k : ℕ) : ∀ᵐ ω ∂μ, |d1 k ω| ≤ 2 * ηc * G * M := by
    filter_upwards [hdvec_bd k] with ω hω
    dsimp [d1]; rw [abs_mul, abs_neg, abs_of_pos hη_pos]
    have hcs := abs_real_inner_le_norm (F (x k ω)) (dvec k ω)
    have hprod := mul_le_mul (hG_bd (x k ω)) hω (norm_nonneg _) hG
    nlinarith
  have hd2_bd (k : ℕ) : ∀ᵐ ω ∂μ, |d2 k ω| ≤ 2 * (L : ℝ) * ηc ^ 2 * M ^ 2 := by
    filter_upwards [hqb_nn k, hqb_bd_M2 k] with ω h1 h2
    dsimp [d2]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2)]
    have habs : |q k ω - qb k ω| ≤ 2 * M ^ 2 := by
      rw [abs_le]; constructor <;> linarith [hq_nn k ω, hq_bd k ω]
    nlinarith [show 0 ≤ (L : ℝ) * ηc ^ 2 by positivity]
  have hd_bd (k : ℕ) : ∀ᵐ ω ∂μ, |d k ω| ≤ B := by
    filter_upwards [hd1_bd k, hd2_bd k] with ω h1 h2
    exact (abs_add_le _ _).trans (by dsimp [B]; linarith)
  have hd1_L2 (k : ℕ) : MemLp (d1 k) 2 μ :=
    MemLp.of_bound ((hd1_m k).mono (ℱ.le _)).aestronglyMeasurable (2 * ηc * G * M)
      ((hd1_bd k).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hd2_L2 (k : ℕ) : MemLp (d2 k) 2 μ :=
    MemLp.of_bound ((hd2_m k).mono (ℱ.le _)).aestronglyMeasurable (2 * (L : ℝ) * ηc ^ 2 * M ^ 2)
      ((hd2_bd k).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hd_L2 (k : ℕ) : MemLp (d k) 2 μ := by
    change MemLp (d1 k + d2 k) 2 μ
    exact (hd1_L2 k).add (hd2_L2 k)
  have hd1_zero (k : ℕ) : μ[d1 k | ℱ k] =ᵐ[μ] 0 := by
    have hFm := hL.continuous.comp_stronglyMeasurable (hadapt k)
    have hF_L2 : MemLp (fun ω ↦ F (x k ω)) 2 μ :=
      MemLp.of_bound (hFm.mono (ℱ.le k)).aestronglyMeasurable G (ae_of_all _ fun ω ↦ hG_bd _)
    have hint_in : Integrable (fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ) μ :=
      (hF_L2.norm.integrable_mul (hdvec_L2 k).norm).mono'
        ((hFm.mono (ℱ.le k)).aestronglyMeasurable.inner
          ((hdvec_m k).mono (ℱ.le _)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hFm
      hint_in ((hdvec_L2 k).integrable one_le_two)
    filter_upwards [condExp_smul (μ := μ) (m := ℱ k) (-ηc) (fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ),
      hpull, hdvec_zero k] with ω h1 h2 h3
    have h1' : μ[d1 k | ℱ k] ω = -ηc * μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω := h1
    change μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω = _ at h2
    change μ[dvec k | ℱ k] ω = 0 at h3
    rw [h1', h2, h3, map_zero, mul_zero]; rfl
  have hd2_zero (k : ℕ) : μ[d2 k | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub ((hq_L2 k).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ k) (f := q k)) (ℱ k)
    filter_upwards [condExp_smul (μ := μ) (m := ℱ k) ((L : ℝ) * ηc ^ 2)
      (fun ω ↦ q k ω - qb k ω), hsub] with ω h1 h2
    have h1' : μ[d2 k | ℱ k] ω = (L : ℝ) * ηc ^ 2 * μ[fun ω ↦ q k ω - qb k ω | ℱ k] ω := h1
    have h2' : μ[fun ω ↦ q k ω - qb k ω | ℱ k] ω = qb k ω - μ[qb k | ℱ k] ω := h2
    rw [h1', h2', condExp_of_stronglyMeasurable (ℱ.le k) (hqb_m k) integrable_condExp]
    exact mul_eq_zero_of_right _ (sub_self (qb k ω))
  have hd_zero (k : ℕ) : μ[d k | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_add ((hd1_L2 k).integrable one_le_two)
      ((hd2_L2 k).integrable one_le_two) (ℱ k), hd1_zero k, hd2_zero k] with ω ha h1 h2
    have ha' : μ[d k | ℱ k] ω = μ[d1 k | ℱ k] ω + μ[d2 k | ℱ k] ω := ha
    rw [ha', h1, h2]; simp
  have hd1_var (k : ℕ) : ∀ᵐ ω ∂μ, μ[fun ω ↦ (d1 k ω) ^ 2 | ℱ k] ω ≤ v1 := by
    have hpt (ω : Ω) : (d1 k ω) ^ 2 ≤ (ηc * G) ^ 2 * ‖dvec k ω‖ ^ 2 := by
      dsimp [d1]; rw [mul_pow, neg_sq]
      have hcs := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (F (x k ω)) (dvec k ω)) 2
      rw [sq_abs] at hcs
      have hFsq : ‖F (x k ω)‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd _) 2
      have h1 : ⟪F (x k ω), dvec k ω⟫_ℝ ^ 2 ≤ G ^ 2 * ‖dvec k ω‖ ^ 2 :=
        hcs.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hFsq (sq_nonneg _))
      nlinarith [sq_nonneg ηc]
    have hmono := condExp_mono (m := ℱ k) (hd1_L2 k).norm.integrable_sq
      ((hdvec_L2 k).norm.integrable_sq.const_mul ((ηc * G) ^ 2))
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, sq_abs] using hpt ω)
    have hcent := heavy_tail_clip_centered_second_moment_le
      hM hp1.le hp2 (hξ_m k) (hξ_int k) (hξp_int k) (hξ_zero k) (hξ_pmom k)
    filter_upwards [hmono,
      condExp_smul (μ := μ) (m := ℱ k) ((ηc * G) ^ 2) (fun ω ↦ ‖dvec k ω‖ ^ 2),
      hcent] with ω h1 h2 h3
    have h1' : μ[fun ω ↦ (d1 k ω) ^ 2 | ℱ k] ω ≤
        μ[fun ω ↦ (ηc * G) ^ 2 * ‖dvec k ω‖ ^ 2 | ℱ k] ω := by
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have h2' : μ[fun ω ↦ (ηc * G) ^ 2 * ‖dvec k ω‖ ^ 2 | ℱ k] ω =
        (ηc * G) ^ 2 * μ[fun ω ↦ ‖dvec k ω‖ ^ 2 | ℱ k] ω := h2
    rw [h2'] at h1'
    have h3' : μ[fun ω ↦ ‖dvec k ω‖ ^ 2 | ℱ k] ω ≤
        2 * m2 + 2 * (σ ^ p / M ^ (p - 1)) ^ 2 := by
      simpa only [m2, dvec, b, e, mul_assoc] using h3
    dsimp only [v1]
    exact h1'.trans (mul_le_mul_of_nonneg_left h3' (sq_nonneg _))
  have hd2_var (k : ℕ) : ∀ᵐ ω ∂μ, μ[fun ω ↦ (d2 k ω) ^ 2 | ℱ k] ω ≤ v2 := by
    have hq_sq_int : Integrable (fun ω ↦ (q k ω) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hq_L2 k).norm.integrable_sq
    have hqb_sq_int : Integrable (fun ω ↦ (qb k ω) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hqb_L2 k).norm.integrable_sq
    have hsub_sq : μ[fun ω ↦ (q k ω - qb k ω) ^ 2 | ℱ k] ≤ᵐ[μ] μ[fun ω ↦ (q k ω) ^ 2 | ℱ k] := by
      have hexp (ω : Ω) : (q k ω - qb k ω) ^ 2 =
          (q k ω) ^ 2 - 2 * qb k ω * q k ω + (qb k ω) ^ 2 := by ring
      have hint_mid : Integrable (fun ω ↦ 2 * qb k ω * q k ω) μ :=
        (((hqb_L2 k).integrable_mul (hq_L2 k)).const_mul (2 : ℝ)).congr
          (ae_of_all _ fun ω ↦ by change 2 * (qb k ω * q k ω) = 2 * qb k ω * q k ω; ring)
      have hpull := condExp_mul_of_stronglyMeasurable_left (f := fun ω ↦ 2 * qb k ω)
        ((hqb_m k).const_mul 2) hint_mid ((hq_L2 k).integrable one_le_two)
      have hadd := condExp_add (hq_sq_int.sub hint_mid) hqb_sq_int (ℱ k)
      have hsub := condExp_sub hq_sq_int hint_mid (ℱ k)
      have hcongr := condExp_congr_ae (μ := μ) (m := ℱ k) (ae_of_all _ hexp)
      have hqb_sq_ce : μ[fun ω ↦ (qb k ω) ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ (qb k ω) ^ 2 :=
        ae_of_all _ fun ω ↦
          congrArg (fun g : Ω → ℝ ↦ g ω)
            (condExp_of_stronglyMeasurable (ℱ.le k) ((hqb_m k).pow 2) hqb_sq_int)
      filter_upwards [hcongr, hadd, hsub, hpull, hqb_sq_ce] with ω hc ha hs hp hcs
      have hc' : μ[fun ω ↦ (q k ω - qb k ω) ^ 2 | ℱ k] ω =
          μ[fun ω ↦ (q k ω) ^ 2 - 2 * qb k ω * q k ω + (qb k ω) ^ 2 | ℱ k] ω := hc
      have ha' : μ[fun ω ↦ (q k ω) ^ 2 - 2 * qb k ω * q k ω + (qb k ω) ^ 2 | ℱ k] ω =
          μ[fun ω ↦ (q k ω) ^ 2 - 2 * qb k ω * q k ω | ℱ k] ω +
            μ[fun ω ↦ (qb k ω) ^ 2 | ℱ k] ω := ha
      have hs' : μ[fun ω ↦ (q k ω) ^ 2 - 2 * qb k ω * q k ω | ℱ k] ω =
          μ[fun ω ↦ (q k ω) ^ 2 | ℱ k] ω - μ[fun ω ↦ 2 * qb k ω * q k ω | ℱ k] ω := hs
      have hp' : μ[fun ω ↦ 2 * qb k ω * q k ω | ℱ k] ω = 2 * qb k ω * qb k ω := hp
      rw [hc', ha', hs', hp', hcs]
      nlinarith [sq_nonneg (qb k ω)]
    have hq_sq_le : μ[fun ω ↦ (q k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M ^ 2 * m2 := by
      have hmono := condExp_mono (m := ℱ k) hq_sq_int
        (((hq_L2 k).integrable one_le_two).const_mul (M ^ 2))
        (ae_of_all _ fun ω ↦ by nlinarith [hq_nn k ω, hq_bd k ω])
      filter_upwards [hmono, condExp_smul (μ := μ) (m := ℱ k) (M ^ 2) (q k),
        hqb_bd_m2 k] with ω h1 h2 h3
      have h2' : μ[fun ω ↦ M ^ 2 * q k ω | ℱ k] ω = M ^ 2 * qb k ω := h2
      calc μ[fun ω ↦ (q k ω) ^ 2 | ℱ k] ω
          ≤ μ[fun ω ↦ M ^ 2 * q k ω | ℱ k] ω := h1
        _ = M ^ 2 * qb k ω := h2'
        _ ≤ M ^ 2 * m2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
    filter_upwards [condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦
        show (d2 k ω) ^ 2 = ((L : ℝ) * ηc ^ 2) ^ 2 * (q k ω - qb k ω) ^ 2 by dsimp [d2]; ring),
      condExp_smul (μ := μ) (m := ℱ k) (((L : ℝ) * ηc ^ 2) ^ 2) (fun ω ↦ (q k ω - qb k ω) ^ 2),
      hsub_sq, hq_sq_le] with ω hc hs hss hqs
    have hc' : μ[fun ω ↦ (d2 k ω) ^ 2 | ℱ k] ω =
        μ[fun ω ↦ ((L : ℝ) * ηc ^ 2) ^ 2 * (q k ω - qb k ω) ^ 2 | ℱ k] ω := hc
    have hs' : μ[fun ω ↦ ((L : ℝ) * ηc ^ 2) ^ 2 * (q k ω - qb k ω) ^ 2 | ℱ k] ω =
        ((L : ℝ) * ηc ^ 2) ^ 2 * μ[fun ω ↦ (q k ω - qb k ω) ^ 2 | ℱ k] ω := hs
    rw [hc', hs']
    have hfin : μ[fun ω ↦ (q k ω - qb k ω) ^ 2 | ℱ k] ω ≤ M ^ 2 * m2 := hss.trans hqs
    dsimp [v2]
    nlinarith [sq_nonneg ((L : ℝ) * ηc ^ 2)]
  have hd_var (k : ℕ) : μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ vStep := by
    have hd1_sq : Integrable (fun ω ↦ (d1 k ω) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hd1_L2 k).norm.integrable_sq
    have hd2_sq : Integrable (fun ω ↦ (d2 k ω) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hd2_L2 k).norm.integrable_sq
    have hd_sq : Integrable (fun ω ↦ (d k ω) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hd_L2 k).norm.integrable_sq
    have hpt (ω : Ω) : (d k ω) ^ 2 ≤ 2 * (d1 k ω) ^ 2 + 2 * (d2 k ω) ^ 2 := by
      dsimp [d]; nlinarith [sq_nonneg (d1 k ω - d2 k ω)]
    have hmono := condExp_mono (m := ℱ k) hd_sq
      ((hd1_sq.const_mul 2).add (hd2_sq.const_mul 2)) (ae_of_all _ hpt)
    have hadd := condExp_add (hd1_sq.const_mul 2) (hd2_sq.const_mul 2) (ℱ k)
    filter_upwards [hmono, hadd,
      condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ (d1 k ω) ^ 2),
      condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ (d2 k ω) ^ 2),
      hd1_var k, hd2_var k] with ω h0 ha hs1 hs2 hv1 hv2
    have ha' : μ[fun ω ↦ 2 * (d1 k ω) ^ 2 + 2 * (d2 k ω) ^ 2 | ℱ k] ω =
        μ[fun ω ↦ 2 * (d1 k ω) ^ 2 | ℱ k] ω + μ[fun ω ↦ 2 * (d2 k ω) ^ 2 | ℱ k] ω := ha
    have hs1' : μ[fun ω ↦ 2 * (d1 k ω) ^ 2 | ℱ k] ω = 2 * μ[fun ω ↦ (d1 k ω) ^ 2 | ℱ k] ω := hs1
    have hs2' : μ[fun ω ↦ 2 * (d2 k ω) ^ 2 | ℱ k] ω = 2 * μ[fun ω ↦ (d2 k ω) ^ 2 | ℱ k] ω := hs2
    have h0' : μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ω ≤
        μ[fun ω ↦ 2 * (d1 k ω) ^ 2 + 2 * (d2 k ω) ^ 2 | ℱ k] ω := h0
    dsimp [vStep]
    linarith
  have hstep_ae (k : ℕ) : ∀ᵐ ω ∂μ,
      f (x (k + 1) ω) + (ηc / 2) * ‖F (x k ω)‖ ^ 2 ≤
        f (x k ω) + d k ω + (ηc * bias + (L : ℝ) * ηc ^ 2 * m2) := by
    filter_upwards [hb_bd k, hqb_bd_m2 k] with ω hbb hqb
    have hd := descentLemma convex_univ (mem_univ (x k ω)) (mem_univ (x (k + 1) ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hdiff : x (k + 1) ω - x k ω = -(ηc • (F (x k ω) + e k ω)) := by
      change robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀) (k + 1) ω - x k ω = _
      rw [robbinsMonro_succ]; abel
    rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
    have hsq := norm_add_sq_le_two' (F (x k ω)) (e k ω)
    have he_split : -⟪F (x k ω), e k ω⟫_ℝ = -⟪F (x k ω), dvec k ω⟫_ℝ - ⟪F (x k ω), b k ω⟫_ℝ := by
      dsimp [dvec]; rw [inner_sub_right]; ring
    have hb_in : -⟪F (x k ω), b k ω⟫_ℝ ≤ bias := by
      calc -⟪F (x k ω), b k ω⟫_ℝ ≤ ‖F (x k ω)‖ * ‖b k ω‖ := by
            simpa [inner_neg_right, norm_neg] using real_inner_le_norm (F (x k ω)) (-b k ω)
        _ ≤ G * (σ ^ p / M ^ (p - 1)) := mul_le_mul (hG_bd _) hbb (norm_nonneg _) hG
    have hL1 : (L : ℝ) * ηc ^ 2 ≤ ηc / 2 := by nlinarith [hηL, hη_pos]
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2 / 2)
    have h2 := mul_le_mul_of_nonneg_right hL1 (sq_nonneg ‖F (x k ω)‖)
    have h3 := mul_le_mul_of_nonneg_left hqb (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hb_in hη_pos.le
    have h5 := congrArg (ηc * ·) he_split
    have h6 : (ηc / 2) * ‖F (x k ω)‖ ^ 2 ≤ ηc * ‖F (x k ω)‖ ^ 2 := by
      nlinarith [hη_pos, sq_nonneg ‖F (x k ω)‖]
    dsimp [d, d1, d2, q]
    linarith
  have hae_tel : ∀ᵐ ω ∂μ,
      (ηc / 2) * ∑ k ∈ range T, ‖F (x k ω)‖ ^ 2 ≤
        (f x₀ - fLow) + ∑ k ∈ range T, d k ω +
          (T : ℝ) * (ηc * bias + (L : ℝ) * ηc ^ 2 * m2) := by
    filter_upwards [ae_all_iff.mpr hstep_ae] with ω hω
    have haux : ∀ n : ℕ, f (x n ω) + (ηc / 2) * ∑ k ∈ range n, ‖F (x k ω)‖ ^ 2 ≤
        f x₀ + ∑ k ∈ range n, d k ω + (n : ℝ) * (ηc * bias + (L : ℝ) * ηc ^ 2 * m2) := by
      intro n
      induction n with
      | zero => simp [x]
      | succ n ih =>
        rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
        linarith [hω n]
    linarith [haux T, hLow (x T ω)]
  have hsub_ae : ({ω | 2 * (f x₀ - fLow + (T : ℝ) * (ηc * bias + (L : ℝ) * ηc ^ 2 * m2) + t) /
      ((T : ℝ) * ηc) < (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ)} : Set Ω) ≤ᵐ[μ]
      {ω | t ≤ ∑ k ∈ range T, d k ω} := by
    filter_upwards [hae_tel] with ω htel hgap
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hmul := (div_lt_div_iff₀ (mul_pos hTpos hη_pos) hTpos).mp hgap
    nlinarith [htel, hTpos, hη_pos]
  have hprob_le : μ.real {ω | 2 * (f x₀ - fLow + (T : ℝ) *
      (ηc * bias + (L : ℝ) * ηc ^ 2 * m2) + t) / ((T : ℝ) * ηc) <
      (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ)} ≤
      μ.real {ω | t ≤ ∑ k ∈ range T, d k ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hv_nn : 0 ≤ vStep := by dsimp [vStep, v1, v2, m2]; positivity
  have hbern := one_sided_bernstein_sharp hd_m hd_L2 hd_zero hB_nn
    (fun k ↦ (hd_bd k).mono fun ω hω ↦ (abs_le.mp hω).2)
    (fun _ ↦ vStep) (fun _ ↦ hv_nn) hd_var T ht
  have hrew_sum : ∑ _k ∈ range T, vStep = (T : ℝ) * vStep := by
    simp [sum_const, card_range, nsmul_eq_mul]
  have hbern_rw : μ.real {ω | t ≤ ∑ k ∈ range T, d k ω} ≤
      Real.exp (-t ^ 2 / (2 * ((T : ℝ) * vStep + B * t / 3))) := by
    have h := hbern
    rw [hrew_sum] at h
    exact h
  exact hprob_le.trans (by
    dsimp only [vStep, v1, v2, m2, B, bias] at hbern_rw ⊢
    convert hbern_rw using 4
    ring)

/-- **Optimal `O(T ^ (-(2 p - 2) / (3 p - 2)))` rate for heavy-tailed clipped SGD (`8.10`,
`[zhang2020adaptive]`).**
Instantiating the unbounded-gradient `heavy_tailed_clipped_sgd_nonconvex_expected_le` with
`ηc = (4 L)⁻¹ T^(-p/(3p-2))` and `M = σ T^(1/(3p-2))` balances all three terms identically to
the minimax heavy-tailed nonconvex exponent `-(2 p - 2) / (3 p - 2)` (recovering `T^(-1/2)` at
`p = 2` and `T^(-2/5)` at `p = 3/2`) with NO global gradient bound.

This differs from `[zhang2020adaptive]` by specializing the unbounded-gradient additive-noise
Hilbert-space bound to explicit closed-form step-size and clipping schedules. -/
@[main_result,
  cite zhang2020adaptive "Theorem 4 (Optimal heavy-tailed nonconvex rate)" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(T^(-(2p-2)/(3p-2)))")]
theorem heavy_tailed_clipped_sgd_nonconvex_optimal_rate [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {p σ fLow : ℝ}
    {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLpos : 0 < (L : ℝ)) (hLow : ∀ z, fLow ≤ f z)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξp_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ p) μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p)
    (hT : 0 < T) :
    let ηc := (4 * (L : ℝ))⁻¹ * (T : ℝ) ^ (-p / (3 * p - 2))
    let M := σ * (T : ℝ) ^ (1 / (3 * p - 2))
    let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
    let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
    (∫ ω, (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ) ∂μ) ≤
      (16 * (L : ℝ) * (f x₀ - fLow) + 3 * σ ^ 2) *
        (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd_pos : 0 < 3 * p - 2 := by linarith
  let ηc := (4 * (L : ℝ))⁻¹ * (T : ℝ) ^ (-p / (3 * p - 2))
  let M := σ * (T : ℝ) ^ (1 / (3 * p - 2))
  have hη_pos : 0 < ηc := by dsimp [ηc]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hηL : (L : ℝ) * ηc ≤ 1 / 4 := by
    dsimp [ηc]
    have hpow_le : (T : ℝ) ^ (-p / (3 * p - 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT1
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
    have hmul : (L : ℝ) * ((4 * (L : ℝ))⁻¹ * (T : ℝ) ^ (-p / (3 * p - 2))) =
        (1 / 4) * (T : ℝ) ^ (-p / (3 * p - 2)) := by field_simp [hLpos.ne']
    rw [hmul]; linarith
  have hbase := heavy_tailed_clipped_sgd_nonconvex_expected_le (x₀ := x₀)
    hF hL hLow hM_pos hp1 hp2 hσ.le hη_pos hηL
    hξ_m hξ_int hξp_int hξ_zero hξ_pmom hT
  have hT_pow (a b : ℝ) : (T : ℝ) ^ a * (T : ℝ) ^ b = (T : ℝ) ^ (a + b) :=
    (Real.rpow_add hTpos a b).symm
  have hterm1 : 4 * (f x₀ - fLow) / ((T : ℝ) * ηc) =
      16 * (L : ℝ) * (f x₀ - fLow) * (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
    dsimp [ηc]
    have h1 : (T : ℝ) * (T : ℝ) ^ (-p / (3 * p - 2)) = (T : ℝ) ^ ((2 * p - 2) / (3 * p - 2)) := by
      calc (T : ℝ) * (T : ℝ) ^ (-p / (3 * p - 2))
          = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-p / (3 * p - 2)) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ (1 + (-p / (3 * p - 2))) := hT_pow _ _
        _ = (T : ℝ) ^ ((2 * p - 2) / (3 * p - 2)) := by
            rw [show (1 : ℝ) + -p / (3 * p - 2) = (2 * p - 2) / (3 * p - 2) by
              rw [show (1 : ℝ) = (3 * p - 2) / (3 * p - 2) by exact (div_self hd_pos.ne').symm,
                ← add_div]; congr 1; ring]
    have hinv : ((T : ℝ) ^ ((2 * p - 2) / (3 * p - 2)))⁻¹ =
        (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
      rw [← Real.rpow_neg hTpos.le]; congr 1; ring
    have hrew : 4 * (f x₀ - fLow) /
        ((T : ℝ) * ((4 * (L : ℝ))⁻¹ * (T : ℝ) ^ (-p / (3 * p - 2)))) =
        16 * (L : ℝ) * (f x₀ - fLow) * ((T : ℝ) * (T : ℝ) ^ (-p / (3 * p - 2)))⁻¹ := by
      field_simp [hLpos.ne', hTpos.ne', (Real.rpow_pos_of_pos hTpos _).ne']
      ring
    rw [hrew, h1, hinv]
  have hterm2 : 2 * (σ ^ p / M ^ (p - 1)) ^ 2 =
      2 * σ ^ 2 * (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
    dsimp [M]
    rw [Real.mul_rpow hσ.le (Real.rpow_nonneg hTpos.le _), ← Real.rpow_mul hTpos.le]
    have hs : σ ^ p / σ ^ (p - 1) = σ := by
      rw [← Real.rpow_sub hσ]; simp [Real.rpow_one]
    have ht' : ((T : ℝ) ^ (1 / (3 * p - 2) * (p - 1)))⁻¹ ^ 2 =
        (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
      rw [← Real.rpow_neg hTpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
      congr 1; push_cast; field_simp [hd_pos.ne']
    calc 2 * (σ ^ p / (σ ^ (p - 1) * (T : ℝ) ^ (1 / (3 * p - 2) * (p - 1)))) ^ 2
        = 2 * (σ ^ p / σ ^ (p - 1)) ^ 2 * ((T : ℝ) ^ (1 / (3 * p - 2) * (p - 1)))⁻¹ ^ 2 := by
          ring
      _ = 2 * σ ^ 2 * (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by rw [hs, ht']
  have hterm3 : 4 * (L : ℝ) * ηc * M ^ (2 - p) * σ ^ p =
      σ ^ 2 * (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
    dsimp [ηc, M]
    rw [Real.mul_rpow hσ.le (Real.rpow_nonneg hTpos.le _), ← Real.rpow_mul hTpos.le]
    have hs : σ ^ (2 - p) * σ ^ p = σ ^ 2 := by
      rw [← Real.rpow_add hσ]; norm_num
    have ht' : (T : ℝ) ^ (-p / (3 * p - 2)) * (T : ℝ) ^ (1 / (3 * p - 2) * (2 - p)) =
        (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
      rw [hT_pow]; congr 1; field_simp [hd_pos.ne']; ring
    calc 4 * (L : ℝ) * ((4 * (L : ℝ))⁻¹ * (T : ℝ) ^ (-p / (3 * p - 2))) *
          (σ ^ (2 - p) * (T : ℝ) ^ (1 / (3 * p - 2) * (2 - p))) * σ ^ p
        = (4 * (L : ℝ) * (4 * (L : ℝ))⁻¹) * (σ ^ (2 - p) * σ ^ p) *
            ((T : ℝ) ^ (-p / (3 * p - 2)) * (T : ℝ) ^ (1 / (3 * p - 2) * (2 - p))) := by ring
      _ = σ ^ 2 * (T : ℝ) ^ (-(2 * p - 2) / (3 * p - 2)) := by
          rw [mul_inv_cancel₀ (by positivity : (4 * (L : ℝ)) ≠ 0), one_mul, hs, ht']
  exact hbase.trans_eq (by rw [hterm1, hterm2, hterm3]; ring)

/-- **Expected ergodic objective-gap bound for convex heavy-tailed clipped SGD (`8.10`,
`[zhang2020adaptive]`).**
On an arbitrary complete real Hilbert space `E`, for convex `L`-smooth `f` with minimizer `xStar`
and bounded iterate radius `‖x_k - xStar‖ ≤ D` a.s., conditional `p`-th moment
`μ[‖ξ_k‖ ^ p | ℱ_k] ≤ σ ^ p` (`p ∈ (1, 2]`), and `L η ≤ 1/4`, the ergodic average satisfies:
`E[f((∑_{k<T} x_k)/T) - f(xStar)] ≤ D²/(T η) + 2 D σ^p / M^(p-1) + 2 η M^(2-p) σ^p`.

This differs from `[zhang2020adaptive]` by working on arbitrary complete real Hilbert spaces with
additive clipped noise and conditional `p`-th moments. -/
@[main_result,
  cite zhang2020adaptive "Theorem 2 (Heavy-tailed clipped SGD, convex)" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem heavy_tailed_clipped_sgd_convex_expected_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc M p σ D : ℝ}
    {ξ : ℕ → Ω → E} {x₀ xStar : E} {T : ℕ}
    (hconv : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hmin : ∀ z, f xStar ≤ f z)
    (hD : 0 ≤ D)
    (hrad : ∀ k, ∀ᵐ ω ∂μ, ‖robbinsMonro F (fun _ ↦ ηc) (fun j ω' ↦ normClip M (ξ j ω'))
      (fun _ ↦ x₀) k ω - xStar‖ ≤ D)
    (hM : 0 < M) (hp1 : 1 < p) (hp2 : p ≤ 2) (_hσ : 0 ≤ σ)
    (hη_pos : 0 < ηc) (hηL : (L : ℝ) * ηc ≤ 1 / 4)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξp_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ p) μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p)
    (hT : 0 < T) :
    let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
    let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
    (∫ ω, f ((T : ℝ)⁻¹ • ∑ k ∈ range T, x k ω) - f xStar ∂μ) ≤
      D ^ 2 / ((T : ℝ) * ηc) +
        2 * D * (σ ^ p / M ^ (p - 1)) +
        2 * ηc * M ^ (2 - p) * σ ^ p := by
  let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
  let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
  let b : ℕ → Ω → E := fun k ↦ μ[e k | ℱ k]
  let dvec : ℕ → Ω → E := fun k ω ↦ e k ω - b k ω
  have he_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    (continuous_normClip hM).comp_stronglyMeasurable (hξ_m k)
  have he_bd (k : ℕ) (ω : Ω) : ‖e k ω‖ ≤ M := norm_normClip_le hM.le (ξ k ω)
  have he_L2 (k : ℕ) : MemLp (e k) 2 μ :=
    MemLp.of_bound ((he_m k).mono (ℱ.le _)).aestronglyMeasurable M (ae_of_all _ fun ω ↦ he_bd k ω)
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_adapted' hL (fun _ ↦ ηc) e x₀ he_m
  have hfacts : SGDFacts μ ℱ f F (fun _ ↦ ηc) e x₀ :=
    mkSGDFacts hF hL (fun _ ↦ ηc) e x₀ he_m he_L2
  have hb_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ σ ^ p / M ^ (p - 1) :=
    heavy_tail_clip_bias_le hM hp1.le (hξ_m k) (hξ_int k) (hξp_int k) (hξ_zero k) (hξ_pmom k)
  have he_sm (k : ℕ) : ∀ᵐ ω ∂μ, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ≤ M ^ (2 - p) * σ ^ p :=
    heavy_tail_clip_second_moment_le hM hp1.le hp2 (hξ_m k) (hξp_int k) (hξ_pmom k)
  have hb_M (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ M :=
    condExp_norm_le_const (ℱ.le k) ((he_L2 k).integrable one_le_two) (he_bd k)
  have hb_L2 (k : ℕ) : MemLp (b k) 2 μ :=
    MemLp.of_bound ((stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable) M (hb_M k)
  have hdvec_L2 (k : ℕ) : MemLp (dvec k) 2 μ := (he_L2 k).sub (hb_L2 k)
  have hdvec_zero (k : ℕ) : μ[dvec k | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub ((he_L2 k).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ k) (f := e k)) (ℱ k)
    filter_upwards [hsub] with ω h1
    change μ[e k - b k | ℱ k] ω = 0
    rw [h1, Pi.sub_apply,
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp]
    simp
  have hint_inner_d (k : ℕ) : Integrable (fun ω ↦ ⟪x k ω - xStar, dvec k ω⟫_ℝ) μ := by
    have hxm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
      (hadapt k).sub stronglyMeasurable_const
    have hx_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := (hfacts.memLp_two k).sub (memLp_const xStar)
    exact (hx_L2.norm.integrable_mul (hdvec_L2 k).norm).mono'
      ((hxm.mono (ℱ.le k)).aestronglyMeasurable.inner ((he_m k).mono (ℱ.le _) |>.sub
        (stronglyMeasurable_condExp.mono (ℱ.le k))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  have hint_d_zero (k : ℕ) : ∫ ω, ⟪x k ω - xStar, dvec k ω⟫_ℝ ∂μ = 0 := by
    have hxm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
      (hadapt k).sub stronglyMeasurable_const
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hxm
      (hint_inner_d k) ((hdvec_L2 k).integrable one_le_two)
    rw [← integral_condExp (ℱ.le k)]
    have hce_zero : μ[fun ω ↦ ⟪x k ω - xStar, dvec k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hdvec_zero k] with ω h1 h2
      change μ[fun ω ↦ ⟪x k ω - xStar, dvec k ω⟫_ℝ | ℱ k] ω = _ at h1
      change μ[dvec k | ℱ k] ω = 0 at h2
      rw [h1, h2, map_zero]; rfl
    exact integral_eq_zero_of_ae hce_zero
  have hint_e_sq_le (k : ℕ) : ∫ ω, ‖e k ω‖ ^ 2 ∂μ ≤ M ^ (2 - p) * σ ^ p := by
    rw [← integral_condExp (ℱ.le k)]
    calc ∫ ω, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ∂μ
        ≤ ∫ _ω, M ^ (2 - p) * σ ^ p ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) (he_sm k)
      _ = M ^ (2 - p) * σ ^ p := by simp
  have hstep_int (k : ℕ) :
      ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ + ηc * ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
          2 * ηc * D * (σ ^ p / M ^ (p - 1)) +
          2 * ηc ^ 2 * M ^ (2 - p) * σ ^ p := by
    have hpt : ∀ᵐ ω ∂μ,
        ‖x (k + 1) ω - xStar‖ ^ 2 + ηc * (f (x k ω) - f xStar) ≤
          ‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ +
            2 * ηc * D * (σ ^ p / M ^ (p - 1)) + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2 := by
      filter_upwards [hb_bd k, hrad k] with ω hbb hrr
      have hdiff : x (k + 1) ω - xStar = (x k ω - xStar) - ηc • (F (x k ω) + e k ω) := by
        change robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀) (k + 1) ω - xStar = _
        rw [robbinsMonro_succ]; abel
      have hnorm : ‖x (k + 1) ω - xStar‖ ^ 2 =
          ‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, F (x k ω) + e k ω⟫_ℝ +
            ηc ^ 2 * ‖F (x k ω) + e k ω‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
          mul_pow]; ring
      have hconv_in : f (x k ω) - f xStar ≤ ⟪x k ω - xStar, F (x k ω)⟫_ℝ := by
        have hfg := hconv.fderiv_apply_sub_le (mem_univ (x k ω)) (mem_univ xStar) (hF (x k ω))
        have : ⟪F (x k ω), xStar - x k ω⟫_ℝ = -⟪x k ω - xStar, F (x k ω)⟫_ℝ := by
          rw [real_inner_comm, ← inner_neg_left, neg_sub]
        rw [innerSL_apply_apply] at hfg; linarith
      have hgrad_sq := smooth_grad_sq_le_two_L_gap hF hL hmin (x k ω)
      have hsq := norm_add_sq_le_two' (F (x k ω)) (e k ω)
      have hb_in : -⟪x k ω - xStar, b k ω⟫_ℝ ≤ D * (σ ^ p / M ^ (p - 1)) := by
        calc -⟪x k ω - xStar, b k ω⟫_ℝ ≤ ‖x k ω - xStar‖ * ‖b k ω‖ := by
              simpa [inner_neg_right, norm_neg] using real_inner_le_norm (x k ω - xStar) (-b k ω)
          _ ≤ D * (σ ^ p / M ^ (p - 1)) := mul_le_mul hrr hbb (norm_nonneg _) hD
      have he_split : -⟪x k ω - xStar, e k ω⟫_ℝ =
          -⟪x k ω - xStar, dvec k ω⟫_ℝ - ⟪x k ω - xStar, b k ω⟫_ℝ := by
        dsimp [dvec]; rw [inner_sub_right]; ring
      have hinner_add : ⟪x k ω - xStar, F (x k ω) + e k ω⟫_ℝ =
          ⟪x k ω - xStar, F (x k ω)⟫_ℝ + ⟪x k ω - xStar, e k ω⟫_ℝ := inner_add_right _ _ _
      have hf_nn : 0 ≤ f (x k ω) - f xStar := sub_nonneg.mpr (hmin _)
      have hgap_abs : 2 * ηc ^ 2 * ‖F (x k ω)‖ ^ 2 ≤ ηc * (f (x k ω) - f xStar) := by
        calc 2 * ηc ^ 2 * ‖F (x k ω)‖ ^ 2
            ≤ 2 * ηc ^ 2 * (2 * (L : ℝ) * (f (x k ω) - f xStar)) :=
              mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
          _ = (4 * (L : ℝ) * ηc) * (ηc * (f (x k ω) - f xStar)) := by ring
          _ ≤ 1 * (ηc * (f (x k ω) - f xStar)) :=
              mul_le_mul_of_nonneg_right (by linarith : 4 * (L : ℝ) * ηc ≤ 1)
                (mul_nonneg hη_pos.le hf_nn)
          _ = ηc * (f (x k ω) - f xStar) := one_mul _
      have hsc_m : 2 * ηc * (f (x k ω) - f xStar) ≤ 2 * ηc * ⟪x k ω - xStar, F (x k ω)⟫_ℝ :=
        mul_le_mul_of_nonneg_left hconv_in (by positivity : 0 ≤ 2 * ηc)
      have hb_m : 2 * ηc * (-⟪x k ω - xStar, b k ω⟫_ℝ) ≤ 2 * ηc * D * (σ ^ p / M ^ (p - 1)) := by
        have := mul_le_mul_of_nonneg_left hb_in (by positivity : 0 ≤ 2 * ηc)
        linarith
      have hsq_m : ηc ^ 2 * ‖F (x k ω) + e k ω‖ ^ 2 ≤
          2 * ηc ^ 2 * ‖F (x k ω)‖ ^ 2 + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ηc)
        linarith
      have hsplit_e : 2 * ηc * (-⟪x k ω - xStar, e k ω⟫_ℝ) =
          -2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ + 2 * ηc * (-⟪x k ω - xStar, b k ω⟫_ℝ) := by
        rw [he_split]; ring
      have h2in := congrArg (2 * ηc * ·) hinner_add
      linarith [hnorm, h2in, hgap_abs, hsc_m, hb_m, hsq_m, hsplit_e]
    have hint_lhs : Integrable (fun ω ↦
        ‖x (k + 1) ω - xStar‖ ^ 2 + ηc * (f (x k ω) - f xStar)) μ :=
      (hfacts.integrable_dist_sq xStar (k + 1)).add
        (((hfacts.integrable_obj k).sub (integrable_const _)).const_mul _)
    have hint_rhs : Integrable (fun ω ↦
        ‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ +
          2 * ηc * D * (σ ^ p / M ^ (p - 1)) + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2) μ :=
      ((((hfacts.integrable_dist_sq xStar k).sub
        ((hint_inner_d k).const_mul (2 * ηc))).add
        (integrable_const _)).add ((hfacts.integrable_noise_sq k).const_mul _))
    have hm := integral_mono_ae hint_lhs hint_rhs hpt
    have hlhs_eq : ∫ ω, (‖x (k + 1) ω - xStar‖ ^ 2 + ηc * (f (x k ω) - f xStar)) ∂μ =
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ + ηc * ∫ ω, (f (x k ω) - f xStar) ∂μ := by
      have h1 := integral_add (hfacts.integrable_dist_sq xStar (k + 1))
        (((hfacts.integrable_obj k).sub (integrable_const (f xStar))).const_mul ηc)
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1
      rw [h1, integral_const_mul]
    have hrhs_eq : ∫ ω, (‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ +
        2 * ηc * D * (σ ^ p / M ^ (p - 1)) + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2) ∂μ =
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + 2 * ηc * D * (σ ^ p / M ^ (p - 1)) +
          2 * ηc ^ 2 * ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
      have h1 := integral_add (((hfacts.integrable_dist_sq xStar k).sub
        ((hint_inner_d k).const_mul (2 * ηc))).add
        (integrable_const (2 * ηc * D * (σ ^ p / M ^ (p - 1)))))
        ((hfacts.integrable_noise_sq k).const_mul (2 * ηc ^ 2))
      have h2 := integral_add ((hfacts.integrable_dist_sq xStar k).sub
        ((hint_inner_d k).const_mul (2 * ηc)))
        (integrable_const (2 * ηc * D * (σ ^ p / M ^ (p - 1))))
      have h3 := integral_sub (hfacts.integrable_dist_sq xStar k)
        ((hint_inner_d k).const_mul (2 * ηc))
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, hint_d_zero k, mul_zero, sub_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    rw [hlhs_eq, hrhs_eq] at hm
    nlinarith [hint_e_sq_le k, sq_nonneg ηc]
  have htel : ∀ n : ℕ,
      ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ + ηc * ∑ k ∈ range n, ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
        ‖x₀ - xStar‖ ^ 2 + (n : ℝ) * (2 * ηc * D * (σ ^ p / M ^ (p - 1)) +
          2 * ηc ^ 2 * M ^ (2 - p) * σ ^ p) := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [sum_range_succ, mul_add, Nat.cast_succ]
      linarith [hstep_int n]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg_eq (ω : Ω) : (T : ℝ)⁻¹ • ∑ k ∈ range T, x k ω =
      (range T).centerMass (fun _ ↦ (1 : ℝ)) (fun k ↦ x k ω) := by
    simp [Finset.centerMass, sum_const, card_range, nsmul_eq_mul]
  have hjensen (ω : Ω) : f ((T : ℝ)⁻¹ • ∑ k ∈ range T, x k ω) - f xStar ≤
      (∑ k ∈ range T, (f (x k ω) - f xStar)) / (T : ℝ) := by
    rw [havg_eq ω]
    have hj := hconv.map_centerMass_le (t := range T) (w := fun _ ↦ (1 : ℝ))
      (p := fun k ↦ x k ω) (fun _ _ ↦ by norm_num) (by simp [hT]) (fun _ _ ↦ mem_univ _)
    have hrhs : (range T).centerMass (fun _ ↦ (1 : ℝ)) (fun k ↦ f (x k ω)) - f xStar =
        (∑ k ∈ range T, (f (x k ω) - f xStar)) / (T : ℝ) := by
      simp only [Finset.centerMass, sum_const, card_range, nsmul_eq_mul, mul_one,
        smul_eq_mul, sum_sub_distrib, div_eq_inv_mul]
      field_simp [hTpos.ne']
    dsimp only [Function.comp_def] at hj
    linarith
  have hint_avg_obj : Integrable (fun ω ↦ f ((T : ℝ)⁻¹ • ∑ k ∈ range T, x k ω) - f xStar) μ :=
    ((hfacts.integrable_centerMass_obj (fun _ ↦ (1 : ℝ)) T).congr
      (ae_of_all _ fun ω ↦ by
        change f ((range T).centerMass (fun _ ↦ (1 : ℝ)) (fun k ↦ x k ω)) = _
        rw [← havg_eq ω])).sub (integrable_const _)
  have hint_sum_gap : Integrable (fun ω ↦ (∑ k ∈ range T, (f (x k ω) - f xStar)) / (T : ℝ)) μ :=
    (integrable_finsetSum _ fun k _ ↦
      (hfacts.integrable_obj k).sub (integrable_const _)).div_const _
  have hdist0 : ‖x₀ - xStar‖ ^ 2 ≤ D ^ 2 := by
    have h0 : ‖x₀ - xStar‖ ≤ D := by
      obtain ⟨ω, hω⟩ := (hrad 0).exists
      simpa [robbinsMonro] using hω
    exact pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hlast_nn : 0 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : ηc * ∑ k ∈ range T, ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      D ^ 2 + (T : ℝ) * (2 * ηc * D * (σ ^ p / M ^ (p - 1)) +
        2 * ηc ^ 2 * M ^ (2 - p) * σ ^ p) := by
    linarith [htel T, hlast_nn, hdist0]
  change (∫ ω, f ((T : ℝ)⁻¹ • ∑ k ∈ range T, x k ω) - f xStar ∂μ) ≤ _
  calc (∫ ω, f ((T : ℝ)⁻¹ • ∑ k ∈ range T, x k ω) - f xStar ∂μ)
      ≤ ∫ ω, (∑ k ∈ range T, (f (x k ω) - f xStar)) / (T : ℝ) ∂μ :=
        integral_mono hint_avg_obj hint_sum_gap hjensen
    _ = (∑ k ∈ range T, ∫ ω, (f (x k ω) - f xStar) ∂μ) / (T : ℝ) := by
        rw [integral_div]
        congr 1
        exact integral_finsetSum (range T) fun k _ ↦
          (hfacts.integrable_obj k).sub (integrable_const (f xStar))
    _ ≤ D ^ 2 / ((T : ℝ) * ηc) + 2 * D * (σ ^ p / M ^ (p - 1)) + 2 * ηc * M ^ (2 - p) * σ ^ p := by
        rw [div_le_iff₀ hTpos]
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ηc⁻¹)
        have hsimp : ηc⁻¹ * (ηc * ∑ k ∈ range T, ∫ ω, (f (x k ω) - f xStar) ∂μ) =
            ∑ k ∈ range T, ∫ ω, (f (x k ω) - f xStar) ∂μ := by field_simp [hη_pos.ne']
        rw [hsimp] at hmul
        refine hmul.trans_eq ?_
        field_simp [hη_pos.ne', hTpos.ne']
        ring

/-- **Unconditional strongly convex heavy-tailed clipped SGD bound (`8.10`,
`[zhang2020adaptive]`).**
On an arbitrary real Hilbert space `E`, assumes NO bounded domain and NO global gradient bound.
For `μs`-strongly convex, `L`-smooth `f` with global minimizer `xStar`, conditional `p`-th moment
`μ[‖ξ_k‖ ^ p | ℱ_k] ≤ σ ^ p` (`p ∈ (1, 2]`), and `2 L η ≤ 1` (`μs η ≤ 2`), yields:
`E[‖x_T - x*‖²] ≤ (1 - μs η / 2)^T ‖x₀ - x*‖² + (4 / μs²)(σ^p / M^(p-1))² + (4 η / μs) M^(2-p) σ^p`.

This differs from `[zhang2020adaptive]` by proving global unbounded-domain convergence on arbitrary
real Hilbert spaces using AM–GM absorption of the clipping bias. -/
@[main_result,
  cite zhang2020adaptive "Theorem 1 (Heavy-tailed clipped SGD, strongly convex)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem heavy_tailed_clipped_sgd_strongly_convex_expected_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc M p σ μs : ℝ}
    {ξ : ℕ → Ω → E} {x₀ xStar : E} {T : ℕ}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hmin : ∀ z, f xStar ≤ f z)
    (hμs : 0 < μs)
    (hsc : ∀ z, f z - f xStar + (μs / 2) * ‖z - xStar‖ ^ 2 ≤ ⟪z - xStar, F z⟫_ℝ)
    (hM : 0 < M) (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ)
    (hη_pos : 0 < ηc) (hηL : 2 * (L : ℝ) * ηc ≤ 1) (hημ : μs * ηc ≤ 2)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξp_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ p) μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_pmom : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
    let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
    (∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ) ≤
      (1 - μs * ηc / 2) ^ T * ‖x₀ - xStar‖ ^ 2 +
        (4 / μs ^ 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
        (4 * ηc / μs) * M ^ (2 - p) * σ ^ p := by
  let e : ℕ → Ω → E := fun k ω ↦ normClip M (ξ k ω)
  let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
  let b : ℕ → Ω → E := fun k ↦ μ[e k | ℱ k]
  let dvec : ℕ → Ω → E := fun k ω ↦ e k ω - b k ω
  have he_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    (continuous_normClip hM).comp_stronglyMeasurable (hξ_m k)
  have he_bd (k : ℕ) (ω : Ω) : ‖e k ω‖ ≤ M := norm_normClip_le hM.le (ξ k ω)
  have he_L2 (k : ℕ) : MemLp (e k) 2 μ :=
    MemLp.of_bound ((he_m k).mono (ℱ.le _)).aestronglyMeasurable M (ae_of_all _ fun ω ↦ he_bd k ω)
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_adapted' hL (fun _ ↦ ηc) e x₀ he_m
  have hfacts : SGDFacts μ ℱ f F (fun _ ↦ ηc) e x₀ :=
    mkSGDFacts hF hL (fun _ ↦ ηc) e x₀ he_m he_L2
  have hb_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ σ ^ p / M ^ (p - 1) :=
    heavy_tail_clip_bias_le hM hp1.le (hξ_m k) (hξ_int k) (hξp_int k) (hξ_zero k) (hξ_pmom k)
  have he_sm (k : ℕ) : ∀ᵐ ω ∂μ, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ≤ M ^ (2 - p) * σ ^ p :=
    heavy_tail_clip_second_moment_le hM hp1.le hp2 (hξ_m k) (hξp_int k) (hξ_pmom k)
  have hb_M (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ M :=
    condExp_norm_le_const (ℱ.le k) ((he_L2 k).integrable one_le_two) (he_bd k)
  have hb_L2 (k : ℕ) : MemLp (b k) 2 μ :=
    MemLp.of_bound ((stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable) M (hb_M k)
  have hdvec_L2 (k : ℕ) : MemLp (dvec k) 2 μ := (he_L2 k).sub (hb_L2 k)
  have hdvec_zero (k : ℕ) : μ[dvec k | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub ((he_L2 k).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ k) (f := e k)) (ℱ k)
    filter_upwards [hsub] with ω h1
    change μ[e k - b k | ℱ k] ω = 0
    rw [h1, Pi.sub_apply,
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp]
    simp
  have hint_inner_d (k : ℕ) : Integrable (fun ω ↦ ⟪x k ω - xStar, dvec k ω⟫_ℝ) μ := by
    have hxm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
      (hadapt k).sub stronglyMeasurable_const
    have hx_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := (hfacts.memLp_two k).sub (memLp_const xStar)
    exact (hx_L2.norm.integrable_mul (hdvec_L2 k).norm).mono'
      ((hxm.mono (ℱ.le k)).aestronglyMeasurable.inner ((he_m k).mono (ℱ.le _) |>.sub
        (stronglyMeasurable_condExp.mono (ℱ.le k))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  have hint_d_zero (k : ℕ) : ∫ ω, ⟪x k ω - xStar, dvec k ω⟫_ℝ ∂μ = 0 := by
    have hxm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
      (hadapt k).sub stronglyMeasurable_const
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hxm
      (hint_inner_d k) ((hdvec_L2 k).integrable one_le_two)
    rw [← integral_condExp (ℱ.le k)]
    have hce_zero : μ[fun ω ↦ ⟪x k ω - xStar, dvec k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hdvec_zero k] with ω h1 h2
      change μ[fun ω ↦ ⟪x k ω - xStar, dvec k ω⟫_ℝ | ℱ k] ω = _ at h1
      change μ[dvec k | ℱ k] ω = 0 at h2
      rw [h1, h2, map_zero]; rfl
    exact integral_eq_zero_of_ae hce_zero
  have hint_e_sq_le (k : ℕ) : ∫ ω, ‖e k ω‖ ^ 2 ∂μ ≤ M ^ (2 - p) * σ ^ p := by
    rw [← integral_condExp (ℱ.le k)]
    calc ∫ ω, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ∂μ
        ≤ ∫ _ω, M ^ (2 - p) * σ ^ p ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) (he_sm k)
      _ = M ^ (2 - p) * σ ^ p := by simp
  have hstep_int (k : ℕ) :
      ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (1 - μs * ηc / 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
          (2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 +
          2 * ηc ^ 2 * M ^ (2 - p) * σ ^ p := by
    have hpt : ∀ᵐ ω ∂μ,
        ‖x (k + 1) ω - xStar‖ ^ 2 ≤
          (1 - μs * ηc / 2) * ‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ +
            (2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2 := by
      filter_upwards [hb_bd k] with ω hbb
      have hdiff : x (k + 1) ω - xStar = (x k ω - xStar) - ηc • (F (x k ω) + e k ω) := by
        change robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀) (k + 1) ω - xStar = _
        rw [robbinsMonro_succ]; abel
      have hnorm : ‖x (k + 1) ω - xStar‖ ^ 2 =
          ‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, F (x k ω) + e k ω⟫_ℝ +
            ηc ^ 2 * ‖F (x k ω) + e k ω‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
          mul_pow]; ring
      have hgrad_sq := smooth_grad_sq_le_two_L_gap hF hL hmin (x k ω)
      have hsc_in := hsc (x k ω)
      have hsq := norm_add_sq_le_two' (F (x k ω)) (e k ω)
      have hb_in : -2 * ⟪x k ω - xStar, b k ω⟫_ℝ ≤
          (μs / 2) * ‖x k ω - xStar‖ ^ 2 + (2 / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 := by
        have hcs : -⟪x k ω - xStar, b k ω⟫_ℝ ≤ ‖x k ω - xStar‖ * ‖b k ω‖ := by
          simpa [inner_neg_right, norm_neg] using real_inner_le_norm (x k ω - xStar) (-b k ω)
        have hsq_nn : 0 ≤ (μs * ‖x k ω - xStar‖ - 2 * ‖b k ω‖) ^ 2 := sq_nonneg _
        have ham : 2 * ‖x k ω - xStar‖ * ‖b k ω‖ ≤
            (μs / 2) * ‖x k ω - xStar‖ ^ 2 + (2 / μs) * ‖b k ω‖ ^ 2 := by
          field_simp [hμs.ne']; linarith
        have hbsq : ‖b k ω‖ ^ 2 ≤ (σ ^ p / M ^ (p - 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbb 2
        have h2 : (2 / μs) * ‖b k ω‖ ^ 2 ≤ (2 / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hbsq (by positivity)
        linarith
      have he_split : -⟪x k ω - xStar, e k ω⟫_ℝ =
          -⟪x k ω - xStar, dvec k ω⟫_ℝ - ⟪x k ω - xStar, b k ω⟫_ℝ := by
        dsimp [dvec]; rw [inner_sub_right]; ring
      have hinner_add : ⟪x k ω - xStar, F (x k ω) + e k ω⟫_ℝ =
          ⟪x k ω - xStar, F (x k ω)⟫_ℝ + ⟪x k ω - xStar, e k ω⟫_ℝ := inner_add_right _ _ _
      have hf_nn : 0 ≤ f (x k ω) - f xStar := sub_nonneg.mpr (hmin _)
      have hgap_abs : 2 * ηc ^ 2 * ‖F (x k ω)‖ ^ 2 ≤ 2 * ηc * (f (x k ω) - f xStar) := by
        calc 2 * ηc ^ 2 * ‖F (x k ω)‖ ^ 2
            ≤ 2 * ηc ^ 2 * (2 * (L : ℝ) * (f (x k ω) - f xStar)) :=
              mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
          _ = (2 * (L : ℝ) * ηc) * (2 * ηc * (f (x k ω) - f xStar)) := by ring
          _ ≤ 1 * (2 * ηc * (f (x k ω) - f xStar)) :=
              mul_le_mul_of_nonneg_right (by linarith : 2 * (L : ℝ) * ηc ≤ 1)
                (mul_nonneg (by positivity) hf_nn)
          _ = 2 * ηc * (f (x k ω) - f xStar) := one_mul _
      have hsc_m := mul_le_mul_of_nonneg_left hsc_in (by positivity : 0 ≤ 2 * ηc)
      have hb_m := mul_le_mul_of_nonneg_left hb_in hη_pos.le
      have hsq_m := mul_le_mul_of_nonneg_left hsq (sq_nonneg ηc)
      have hrew : ηc * (2 / μs * (σ ^ p / M ^ (p - 1)) ^ 2) =
          (2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 := by ring
      have hsplit_e : 2 * ηc * (-⟪x k ω - xStar, e k ω⟫_ℝ) =
          -2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ + ηc * (-2 * ⟪x k ω - xStar, b k ω⟫_ℝ) := by
        rw [he_split]; ring
      have h2in := congrArg (2 * ηc * ·) hinner_add
      linarith [hnorm, h2in, hgap_abs, hsc_m, hb_m, hsq_m, hrew, hsplit_e]
    have hint_rhs : Integrable (fun ω ↦
        (1 - μs * ηc / 2) * ‖x k ω - xStar‖ ^ 2 - 2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ +
          (2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2) μ :=
      ((((hfacts.integrable_dist_sq xStar k).const_mul _).sub
        ((hint_inner_d k).const_mul (2 * ηc))).add
        (integrable_const _)).add ((hfacts.integrable_noise_sq k).const_mul _)
    have hm := integral_mono_ae (hfacts.integrable_dist_sq xStar (k + 1)) hint_rhs hpt
    have hrhs_eq : ∫ ω, ((1 - μs * ηc / 2) * ‖x k ω - xStar‖ ^ 2 -
        2 * ηc * ⟪x k ω - xStar, dvec k ω⟫_ℝ +
        (2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 + 2 * ηc ^ 2 * ‖e k ω‖ ^ 2) ∂μ =
        (1 - μs * ηc / 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
          (2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 +
          2 * ηc ^ 2 * ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
      have h1 := integral_add ((((hfacts.integrable_dist_sq xStar k).const_mul
        (1 - μs * ηc / 2)).sub ((hint_inner_d k).const_mul (2 * ηc))).add
        (integrable_const ((2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2)))
        ((hfacts.integrable_noise_sq k).const_mul (2 * ηc ^ 2))
      have h2 := integral_add (((hfacts.integrable_dist_sq xStar k).const_mul
        (1 - μs * ηc / 2)).sub ((hint_inner_d k).const_mul (2 * ηc)))
        (integrable_const ((2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2))
      have h3 := integral_sub ((hfacts.integrable_dist_sq xStar k).const_mul (1 - μs * ηc / 2))
        ((hint_inner_d k).const_mul (2 * ηc))
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, integral_const_mul, hint_d_zero k, mul_zero, sub_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    rw [hrhs_eq] at hm
    nlinarith [hint_e_sq_le k, sq_nonneg ηc]
  have hρ_nn : 0 ≤ 1 - μs * ηc / 2 := by linarith
  have hC_nn : 0 ≤ (4 / μs ^ 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
      (4 * ηc / μs) * M ^ (2 - p) * σ ^ p := by positivity
  induction T with
  | zero =>
    simp only [pow_zero, one_mul, robbinsMonro, integral_const, probReal_univ, smul_eq_mul]
    linarith
  | succ k ih =>
    have hstep := hstep_int k
    have hmul := mul_le_mul_of_nonneg_left ih hρ_nn
    have hbal : (1 - μs * ηc / 2) * ((4 / μs ^ 2) * (σ ^ p / M ^ (p - 1)) ^ 2 +
        (4 * ηc / μs) * M ^ (2 - p) * σ ^ p) +
        ((2 * ηc / μs) * (σ ^ p / M ^ (p - 1)) ^ 2 + 2 * ηc ^ 2 * M ^ (2 - p) * σ ^ p) =
        (4 / μs ^ 2) * (σ ^ p / M ^ (p - 1)) ^ 2 + (4 * ηc / μs) * M ^ (2 - p) * σ ^ p := by
      field_simp [hμs.ne']; ring
    rw [pow_succ']
    linarith

end HeavyTailedClippedSGD

attribute [nolint provenance taxonomy] OptimizationDynamics.robbinsMonro.eq_def

end OptimizationDynamics.StochasticOptimization
