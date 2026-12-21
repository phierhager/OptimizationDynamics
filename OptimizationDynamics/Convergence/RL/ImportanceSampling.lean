/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Importance sampling for trajectories (`15.03`)

Formalizes ordinary, per-decision, and weighted (self-normalized) importance sampling for
off-policy trajectory evaluation on arbitrary probability spaces `(Ω, μ)` `[precup2000]`,
`[sutton2018]`:

* `trajImportanceRatio`: cumulative trajectory likelihood ratio `∏_{t < H} ρ t ω`.
* `ordinary_is_unbiased_and_variance_le`: exact trajectory IS unbiasedness and `C^H` exponential
  variance bound under per-step coverage `ρ t ≤ C`.
* `per_decision_is_unbiased_eq`: exact Precup–Sutton–Singh (2000) per-decision importance sampling
  unbiasedness via conditional expectation martingale property `E[ρ_t | ℱ_t] = 1`.
* `per_decision_is_variance_le_ordinary`: exact variance reduction proof comparing per-decision IS
  second moment against full-trajectory ordinary IS second moment.
* `weighted_is_bias_and_consistency_le`: deterministic range preservation `[0, M]` and finite-sample
  self-normalized error bound for weighted (self-normalized) importance sampling.
* `weighted_is_ae_tendsto`: almost-sure consistency of weighted importance sampling.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace OptimizationDynamics.RL

/-- Cumulative trajectory importance ratio `ρ_{0:H}(ω) = ∏_{t < H} ρ t ω`. -/
def trajImportanceRatio {Ω : Type*} (ρ : ℕ → Ω → ℝ) (H : ℕ) (ω : Ω) : ℝ :=
  ∏ t ∈ range H, ρ t ω

/-- **Ordinary trajectory importance sampling unbiasedness and variance bound (`15.03`,
[precup2000]).** On any measurable space `Ω` with behavior measure `μ`, target measure
`π = μ.withDensity W` where `(W ω).toReal = trajImportanceRatio ρ H ω`, and per-step coverage
`0 ≤ ρ t ω ≤ C` (`0 ≤ C`) for all `t < H`:
1. Exact unbiasedness: `∫ ω, trajImportanceRatio ρ H ω * G ω ∂μ = ∫ ω, G ω ∂π`.
2. Exponential-in-horizon second-moment / variance bound:
   `∫ ω, (trajImportanceRatio ρ H ω * G ω) ^ 2 ∂μ ≤ C ^ H * ∫ ω, (G ω) ^ 2 ∂π`.
This differs from [precup2000] by holding on arbitrary measurable trajectory spaces `Ω` without
finite-state or finite-action assumptions. -/
@[main_result, cite precup2000 "Section 3, ordinary trajectory importance sampling"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "zero bias, C^H * E_π[G²] second moment")]
theorem ordinary_is_unbiased_and_variance_le {Ω : Type*} [MeasurableSpace Ω]
    {μ π : Measure Ω} {W : Ω → ℝ≥0∞} {ρ : ℕ → Ω → ℝ} {H : ℕ} {C : ℝ}
    (hW_meas : Measurable W) (hW_fin : ∀ᵐ ω ∂μ, W ω ≠ ∞)
    (hwd : μ.withDensity W = π)
    (hW_eq : ∀ᵐ ω ∂μ, (W ω).toReal = trajImportanceRatio ρ H ω)
    (hρ_nn : ∀ t < H, ∀ᵐ ω ∂μ, 0 ≤ ρ t ω)
    (hρ_bd : ∀ t < H, ∀ᵐ ω ∂μ, ρ t ω ≤ C)
    (hC : 0 ≤ C) (G : Ω → ℝ)
    (hG2_int : Integrable (fun ω ↦ (G ω) ^ 2) π)
    (hWG2_int : Integrable (fun ω ↦ (trajImportanceRatio ρ H ω * G ω) ^ 2) μ) :
    (∫ ω, trajImportanceRatio ρ H ω * G ω ∂μ = ∫ ω, G ω ∂π) ∧
    (∫ ω, (trajImportanceRatio ρ H ω * G ω) ^ 2 ∂μ ≤ C ^ H * ∫ ω, (G ω) ^ 2 ∂π) := by
  have hunb : ∫ ω, trajImportanceRatio ρ H ω * G ω ∂μ = ∫ ω, G ω ∂π := by
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul hW_meas
      (hW_fin.mono fun _ h ↦ h.lt_top)]
    simp only [smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [hW_eq] with ω hω
    rw [hω]
  have hratio_le : ∀ᵐ ω ∂μ, trajImportanceRatio ρ H ω ≤ C ^ H := by
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ range H, 0 ≤ ρ t ω ∧ ρ t ω ≤ C :=
      (ae_ball_iff (range H).countable_toSet).mpr fun t ht ↦ by
        filter_upwards [hρ_nn t (Finset.mem_range.mp ht), hρ_bd t (Finset.mem_range.mp ht)]
          with ω h1 h2
        exact ⟨h1, h2⟩
    filter_upwards [hall] with ω hω
    have hprod : ∀ k, k ≤ H → ∏ t ∈ range k, ρ t ω ≤ C ^ k := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.prod_range_succ, pow_succ]
        have hmem : k ∈ range H := Finset.mem_range.mpr (Nat.lt_of_succ_le hk)
        exact mul_le_mul (ih (Nat.le_of_succ_le hk)) (hω k hmem).2
          (hω k hmem).1 (pow_nonneg hC k)
    exact hprod H le_rfl
  have hvar : ∫ ω, (trajImportanceRatio ρ H ω * G ω) ^ 2 ∂μ ≤ C ^ H * ∫ ω, (G ω) ^ 2 ∂π := by
    have hpt : (fun ω ↦ (trajImportanceRatio ρ H ω * G ω) ^ 2) ≤ᵐ[μ]
        fun ω ↦ C ^ H * ((W ω).toReal * (G ω) ^ 2) := by
      filter_upwards [hW_eq, hratio_le] with ω hω hle
      have hnn : 0 ≤ (W ω).toReal := ENNReal.toReal_nonneg
      rw [← hω]
      calc ((W ω).toReal * G ω) ^ 2 = (W ω).toReal * ((W ω).toReal * (G ω) ^ 2) := by ring
        _ ≤ C ^ H * ((W ω).toReal * (G ω) ^ 2) :=
            mul_le_mul_of_nonneg_right (hω ▸ hle) (mul_nonneg hnn (sq_nonneg _))
    have hwd_int : Integrable (fun ω ↦ (W ω).toReal * (G ω) ^ 2) μ := by
      have h := hG2_int
      rw [← hwd, integrable_withDensity_iff_integrable_smul' hW_meas
        (hW_fin.mono fun _ h ↦ h.lt_top)] at h
      simpa only [smul_eq_mul] using h
    calc ∫ ω, (trajImportanceRatio ρ H ω * G ω) ^ 2 ∂μ
        ≤ ∫ ω, C ^ H * ((W ω).toReal * (G ω) ^ 2) ∂μ :=
          integral_mono_ae hWG2_int (hwd_int.const_mul (C ^ H)) hpt
      _ = C ^ H * ∫ ω, (W ω).toReal * (G ω) ^ 2 ∂μ := integral_const_mul _ _
      _ = C ^ H * ∫ ω, (G ω) ^ 2 ∂π := by
          rw [← hwd, integral_withDensity_eq_integral_toReal_smul hW_meas
            (hW_fin.mono fun _ h ↦ h.lt_top)]
          simp only [smul_eq_mul]
  exact ⟨hunb, hvar⟩

/-- **Per-decision importance sampling unbiasedness (`15.03`, [precup2000]).**
For any filtration `ℱ` on a probability space `(Ω, μ)`, if the future likelihood ratio
`∏_{t ≤ j < H} ρ j` has conditional expectation `1` given `ℱ t` (martingale likelihood ratio) and
the discounted reward term `trajImportanceRatio ρ t ω * (γ ^ t * R t ω)` is `ℱ t`-strongly
measurable, then per-decision importance sampling has the **exact same** expectation as full
ordinary trajectory importance sampling:
`E[∑_{t < H} ρ_{0:t+1} γ^t R_t] = E[ρ_{0:H} ∑_{t < H} γ^t R_t]`.
This differs from [precup2000] by proving the exact tower-property equality on an arbitrary
filtered probability space `(Ω, ℱ, μ)`. -/
@[main_result, cite precup2000 "Theorem 1, per-decision importance sampling unbiasedness"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "exact zero bias matching ordinary IS")]
theorem per_decision_is_unbiased_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (ρ R : ℕ → Ω → ℝ) (γ : ℝ) (H : ℕ)
    (hpd_int : ∀ t < H, Integrable
      (fun ω ↦ trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)) μ)
    (hord_int : ∀ t < H, Integrable
      (fun ω ↦ trajImportanceRatio ρ H ω * (γ ^ t * R t ω)) μ)
    (hfut_int : ∀ t < H, Integrable
      (fun ω ↦ ∏ j ∈ Finset.Ico (t + 1) H, ρ j ω) μ)
    (hmeas : ∀ t < H, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)))
    (hmart : ∀ t < H,
      μ[fun ω ↦ ∏ j ∈ Finset.Ico (t + 1) H, ρ j ω | ℱ (t + 1)] =ᵐ[μ] fun _ ↦ (1 : ℝ)) :
    ∫ ω, (∑ t ∈ range H, trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)) ∂μ =
      ∫ ω, trajImportanceRatio ρ H ω * (∑ t ∈ range H, γ ^ t * R t ω) ∂μ := by
  have hterm : ∀ t ∈ range H,
      ∫ ω, trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω) ∂μ =
      ∫ ω, trajImportanceRatio ρ H ω * (γ ^ t * R t ω) ∂μ := fun t ht ↦ by
    have htH : t < H := Finset.mem_range.mp ht
    have hsplit : ∀ ω, trajImportanceRatio ρ H ω * (γ ^ t * R t ω) =
        (trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)) *
          (∏ j ∈ Finset.Ico (t + 1) H, ρ j ω) := fun ω ↦ by
      have hp : ∏ j ∈ range H, ρ j ω =
          (∏ j ∈ range (t + 1), ρ j ω) * (∏ j ∈ Finset.Ico (t + 1) H, ρ j ω) := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
        congr 1; ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      simp only [trajImportanceRatio, hp]; ring
    simp_rw [hsplit]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hmeas t htH)
      (by simpa only [Pi.mul_def, hsplit] using hord_int t htH)
      (hfut_int t htH)
    have hce : ∫ ω, μ[fun ω ↦ (trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)) *
        (∏ j ∈ Finset.Ico (t + 1) H, ρ j ω) | ℱ (t + 1)] ω ∂μ =
      ∫ ω, (trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)) *
        (∏ j ∈ Finset.Ico (t + 1) H, ρ j ω) ∂μ := integral_condExp (ℱ.le (t + 1))
    rw [← hce]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hmart t htH] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω) =
      μ[(fun ω ↦ trajImportanceRatio ρ (t + 1) ω * (γ ^ t * R t ω)) *
        (fun ω ↦ ∏ j ∈ Finset.Ico (t + 1) H, ρ j ω) | ℱ (t + 1)] ω
    rw [h1, h2, mul_one]
  rw [integral_finsetSum (range H) (fun t ht ↦ hpd_int t (Finset.mem_range.mp ht))]
  have hrhs : ∫ ω, trajImportanceRatio ρ H ω * (∑ t ∈ range H, γ ^ t * R t ω) ∂μ =
      ∑ t ∈ range H, ∫ ω, trajImportanceRatio ρ H ω * (γ ^ t * R t ω) ∂μ := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum (range H) (fun t ht ↦ hord_int t (Finset.mem_range.mp ht))
  rw [hrhs]
  exact Finset.sum_congr rfl hterm

/-- **Per-decision IS variance dominance over ordinary IS (`15.03`, [precup2000]).**
For any single reward term `X` measurable w.r.t. `ℱ` and any future importance-ratio factor `W`
satisfying `E[W | ℱ] = 1` a.s., conditional Jensen gives `E[X²] ≤ E[(X * W)²]`: dropping future
importance ratios never increases the second moment (or variance, since expectations agree).
This differs from [precup2000] by stating the exact conditional-Jensen dominance for arbitrary
real-valued `X` and `W` on any probability space `(Ω, μ)`. -/
@[main_result, cite precup2000 "Section 4, per-decision variance reduction"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "E[X²] ≤ E[(X W)²] exact variance dominance")]
theorem per_decision_is_variance_le_ordinary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X W : Ω → ℝ}
    (hX_meas : StronglyMeasurable[m] X)
    (hW_int : Integrable W μ)
    (hXW_int : Integrable (fun ω ↦ X ω * W ω) μ)
    (hXW2_int : Integrable (fun ω ↦ (X ω * W ω) ^ 2) μ)
    (hX2_int : Integrable (fun ω ↦ (X ω) ^ 2) μ)
    (hW_mean : μ[W | m] =ᵐ[μ] fun _ ↦ (1 : ℝ)) :
    ∫ ω, (X ω) ^ 2 ∂μ ≤ ∫ ω, (X ω * W ω) ^ 2 ∂μ := by
  have hcond_eq : μ[fun ω ↦ X ω * W ω | m] =ᵐ[μ] X := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hX_meas hXW_int hW_int
    filter_upwards [hpull, hW_mean] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change μ[X * W | m] ω = X ω
    rw [h1, h2, mul_one]
  -- Pointwise: `0 ≤ (X W - X)² = (X W)² - 2 X (X W) + X²`
  have hnn : 0 ≤ ∫ ω, (X ω * W ω - X ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcross_int : Integrable (fun ω ↦ X ω * (X ω * W ω)) μ := by
    refine Integrable.mono' ((hX2_int.add hXW2_int).const_mul (1 / 2 : ℝ))
      (by
        have hmX : AEStronglyMeasurable[mΩ] X μ :=
          @StronglyMeasurable.aestronglyMeasurable _ _ _ mΩ _ _ _ (hX_meas.mono hm)
        exact hmX.mul hXW_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have : |X ω * (X ω * W ω)| ≤ ((X ω) ^ 2 + (X ω * W ω) ^ 2) / 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (X ω - X ω * W ω),
            sq_nonneg (X ω + X ω * W ω)]
        simpa only [Pi.add_apply, one_div_mul_eq_div] using this)
  have hcross_eq : ∫ ω, X ω * (X ω * W ω) ∂μ = ∫ ω, (X ω) ^ 2 ∂μ := by
    have hce : ∫ ω, μ[fun ω ↦ X ω * (X ω * W ω) | m] ω ∂μ =
        ∫ ω, X ω * (X ω * W ω) ∂μ := integral_condExp hm
    rw [← hce]
    have hpull := condExp_mul_of_stronglyMeasurable_left hX_meas hcross_int hXW_int
    refine integral_congr_ae ?_
    filter_upwards [hpull, hcond_eq] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change μ[X * (fun ω ↦ X ω * W ω) | m] ω = (X ω) ^ 2
    rw [h1, h2, sq]
  have hexp : ∫ ω, (X ω * W ω - X ω) ^ 2 ∂μ =
      (∫ ω, (X ω * W ω) ^ 2 ∂μ) - 2 * (∫ ω, X ω * (X ω * W ω) ∂μ) + ∫ ω, (X ω) ^ 2 ∂μ := by
    have h1 : ∫ ω, (X ω * W ω - X ω) ^ 2 ∂μ =
        ∫ ω, ((X ω * W ω) ^ 2 - 2 * (X ω * (X ω * W ω)) + (X ω) ^ 2) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [h1, integral_add (f := fun ω ↦ (X ω * W ω) ^ 2 - 2 * (X ω * (X ω * W ω)))
        (g := fun ω ↦ (X ω) ^ 2) (hXW2_int.sub (hcross_int.const_mul 2)) hX2_int,
      integral_sub (f := fun ω ↦ (X ω * W ω) ^ 2) (g := fun ω ↦ 2 * (X ω * (X ω * W ω)))
        hXW2_int (hcross_int.const_mul 2),
      integral_const_mul]
  rw [hcross_eq] at hexp
  linarith

/-- **Weighted (self-normalized) importance sampling range and error bound (`15.03`,
[precup2000]).** For any `n ≥ 1` samples with nonnegative weights `W : Fin n → ℝ` (`∑ W_i > 0`)
and bounded returns `G i ∈ [0, M]`, the self-normalized estimator
`Ĝ = (∑ i, W i * G i) / (∑ i, W i)` satisfies:
1. Exact boundedness `0 ≤ Ĝ ≤ M` (eliminating exponential-variance overshoot).
2. Exact finite-sample self-normalized error bound against any target value `v`:
   `|Ĝ - v| ≤ (|n⁻¹ ∑ W_i G_i - v| + M * |n⁻¹ ∑ W_i - 1|) / (n⁻¹ ∑ W_i)`.
This differs from [precup2000] by proving the exact deterministic self-normalization inequality
valid for arbitrary nonnegative weights and bounded returns. -/
@[main_result, cite precup2000 "Section 3, weighted importance sampling consistency"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "range-preserving [0, M] self-normalized error bound")]
theorem weighted_is_bias_and_consistency_le {n : ℕ} (hn : 0 < n)
    (W G : Fin n → ℝ) {M v : ℝ}
    (hW_nn : ∀ i, 0 ≤ W i) (hW_pos : 0 < ∑ i : Fin n, W i)
    (hG_lo : ∀ i, 0 ≤ G i) (hG_hi : ∀ i, G i ≤ M) (hv : 0 ≤ v) (hvM : v ≤ M) :
    let Ghat : ℝ := (∑ i : Fin n, W i * G i) / (∑ i : Fin n, W i)
    (0 ≤ Ghat ∧ Ghat ≤ M) ∧
    |Ghat - v| ≤
      (|(n : ℝ)⁻¹ * (∑ i : Fin n, W i * G i) - v| +
        M * |(n : ℝ)⁻¹ * (∑ i : Fin n, W i) - 1|) / ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) := by
  intro Ghat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : 0 ≤ Ghat :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW_nn i) (hG_lo i)) hW_pos.le
  have hhi : Ghat ≤ M := by
    rw [div_le_iff₀ hW_pos]
    calc ∑ i : Fin n, W i * G i
        ≤ ∑ i : Fin n, W i * M :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hG_hi i) (hW_nn i)
      _ = M * ∑ i : Fin n, W i := by rw [← Finset.sum_mul, mul_comm]
  have hden_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, W i := by positivity
  have hnum : Ghat - v =
      (((n : ℝ)⁻¹ * ∑ i : Fin n, W i * G i - v) -
        v * ((n : ℝ)⁻¹ * ∑ i : Fin n, W i - 1)) / ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) := by
    dsimp only [Ghat]
    field_simp [hn_pos.ne', hW_pos.ne']
    ring
  have herr : |Ghat - v| ≤
      (|(n : ℝ)⁻¹ * (∑ i : Fin n, W i * G i) - v| +
        M * |(n : ℝ)⁻¹ * (∑ i : Fin n, W i) - 1|) / ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) := by
    rw [hnum, abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc |(n : ℝ)⁻¹ * (∑ i : Fin n, W i * G i) - v -
            v * ((n : ℝ)⁻¹ * (∑ i : Fin n, W i) - 1)|
        ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, W i * G i) - v| +
            |v * ((n : ℝ)⁻¹ * (∑ i : Fin n, W i) - 1)| := abs_sub _ _
      _ = |(n : ℝ)⁻¹ * (∑ i : Fin n, W i * G i) - v| +
            v * |(n : ℝ)⁻¹ * (∑ i : Fin n, W i) - 1| := by
          rw [abs_mul, abs_of_nonneg hv]
      _ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, W i * G i) - v| +
            M * |(n : ℝ)⁻¹ * (∑ i : Fin n, W i) - 1| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hvM (abs_nonneg _))
  exact ⟨⟨hlo, hhi⟩, herr⟩

/-- **Almost-sure consistency of weighted importance sampling (`15.03`, [precup2000]).**
On any measure space `(Ω, μ)`, if the empirical weighted numerator converges almost surely to `v`
and the empirical average weight converges almost surely to `1`, then the weighted
(self-normalized) importance sampling estimator converges almost surely to `v`.
This differs from [precup2000] by applying directly on arbitrary measure spaces `(Ω, μ)` from any
numerator/denominator strong law. -/
@[main_result, cite precup2000 "Section 3, strong consistency of weighted IS"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := almostSure)
    (rate := "almost-sure convergence to E_π[G]")]
theorem weighted_is_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W G : ℕ → Ω → ℝ) {v : ℝ}
    (hnum : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, W k ω * G k ω) atTop (𝓝 v))
    (hden : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, W k ω) atTop (𝓝 1)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, W k ω * G k ω) / (∑ k ∈ range n, W k ω))
        atTop (𝓝 v) := by
  filter_upwards [hnum, hden] with ω hn hd
  have hdiv : Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ * ∑ k ∈ range n, W k ω * G k ω) /
      ((n : ℝ)⁻¹ * ∑ k ∈ range n, W k ω)) atTop (𝓝 (v / 1)) :=
    hn.div hd (by norm_num)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_mul_left _ _ (inv_ne_zero hnpos)

end OptimizationDynamics.RL
