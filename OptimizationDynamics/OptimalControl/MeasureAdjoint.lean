/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Variations

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-!
# Measure-Valued Adjoint Equations and Banach–Riesz Multipliers (`13.15`)

Extends the absolutely continuous backward Hilbert costate theory in
`OptimizationDynamics.OptimalControl.Variations` to state-constrained optimal control problems
whose costates live in the space of right-continuous functions of bounded variation (`BV`) driven
by finite regular Borel (Radon) measures:

- `IsMeasureAdjointCostate`: integral equation
  `p(t) = p_b + ∫_t^b (A(s)* p(s) - g(s)) ds - ∫_{(t, b]} η(s) dμ(s)` on `[a, b]`,
  reducing identically to `Variations.IsAdjointCostate` when `μ = 0`.
- `existsUnique_measure_adjoint_costate`: existence and uniqueness on arbitrary real Hilbert spaces
  via a Bielecki-weighted Banach contraction on bounded measurable functions.
- `boundedVariation_of_isMeasureAdjointCostate` and `rightContinuous_of_isMeasureAdjointCostate`:
  finite total variation (`eVariationOn p (Icc a b) ≠ ⊤`) and càdlàg right-continuity on `[a, b]`.
- `measure_adjoint_duality`: exact Lebesgue–Stieltjes–Fubini duality pairing linearized AC
  trajectories with the backward `BV` measure adjoint.

All proofs are constructive from Fubini's theorem and Bielecki fixed-point theory, matching the
sign convention of `Variations.lean` and `Pontryagin.lean`. See `RadonFritzJohn.lean` for the
Banach-space Riesz–Markov–Kakutani Lagrange and Fritz–John multiplier theorems.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.MeasureAdjoint

section MeasureAdjointCostate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Measure-valued backward adjoint costate predicate** (`BV` / Lebesgue–Stieltjes integral form):
for all `t ∈ [a, b]`,
`p t = p_b + ∫ s in t..b, ((A s).adjoint (p s) - g s) - ∫ s in Ioc t b, η s ∂μ`.
This matches `Variations.IsAdjointCostate` identically when `μ = 0`, and accounts for inward/outward
state-constraint measure impulses `-η(s) dμ(s)` along active state-constraint times. -/
def IsMeasureAdjointCostate (A : ℝ → H →L[ℝ] H) (g : ℝ → H) (p_b : H)
    (μ : Measure ℝ) (η : ℝ → H) (a b : ℝ) (p : ℝ → H) : Prop :=
  AEStronglyMeasurable p (volume.restrict (Icc a b)) ∧
    AEStronglyMeasurable p (μ.restrict (Ioc a b)) ∧
    (∃ M : ℝ, ∀ t ∈ Icc a b, ‖p t‖ ≤ M) ∧
    ∀ t ∈ Icc a b,
      p t = p_b + (∫ s in t..b, ((A s).adjoint (p s) - g s)) - ∫ s in Ioc t b, η s ∂μ

/-- Exact compatibility with `Variations.IsAdjointCostate` when `μ = 0`. -/
@[main_result, folklore]
theorem isMeasureAdjointCostate_zero_iff
    {A : ℝ → H →L[ℝ] H} {g : ℝ → H} {p_b : H} {η : ℝ → H} {a b : ℝ} {p : ℝ → H}
    (hp_cont : ContinuousOn p (Icc a b)) :
    IsMeasureAdjointCostate A g p_b 0 η a b p ↔ IsAdjointCostate A g p_b a b p := by
  constructor
  · intro h
    refine ⟨hp_cont, fun t ht ↦ ?_⟩
    simpa [Measure.restrict_zero] using h.2.2.2 t ht
  · intro h
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
    refine ⟨h.1.aestronglyMeasurable measurableSet_Icc, ?_, ⟨M, hM⟩, fun t ht ↦ ?_⟩
    · simp [Measure.restrict_zero, aestronglyMeasurable_zero_measure]
    · simpa [Measure.restrict_zero] using h.2 t ht

/-- Pointwise norm bound on the Stieltjes integral operator `t ↦ ∫ s in t..b, A(s)* p(s)`. -/
private lemma bielecki_step_bound
    {A : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    {κ : ℝ} (_hκ : 0 < κ) {p q : ℝ → H}
    (hdiff_meas : AEStronglyMeasurable (fun s ↦ (A s).adjoint (p s - q s))
      (volume.restrict (Icc a b)))
    {D : ℝ} (hD : ∀ s ∈ Icc a b, ‖p s - q s‖ ≤ D * Real.exp (κ * (b - s)))
    (hκ_big : ∀ t ∈ Icc a b,
      ∫ s in Ioc t b, ‖A s‖ * Real.exp (κ * (b - s)) ≤ (1 / 2 : ℝ) * Real.exp (κ * (b - t)))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ s in t..b, (A s).adjoint (p s - q s)‖ ≤ (1 / 2 : ℝ) * D * Real.exp (κ * (b - t)) := by
  have hD_nn : 0 ≤ D := by
    have h := hD b ⟨hab, le_rfl⟩
    simpa using (norm_nonneg (p b - q b)).trans h
  rw [intervalIntegral.integral_of_le ht.2]
  have hint_rhs : IntegrableOn (fun s ↦ D * (‖A s‖ * Real.exp (κ * (b - s)))) (Ioc t b) := by
    have hcont_e : ContinuousOn (fun s ↦ Real.exp (κ * (b - s))) (Icc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        ).continuousOn
    obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_e
    refine ((hAnorm.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl))).mul_const
      Ce |>.const_mul D).mono' ?_ ?_
    · exact ((hAnorm.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl))
        ).aestronglyMeasurable.mul (hcont_e.aestronglyMeasurable measurableSet_Icc |>.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)))).const_mul D
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsI : s ∈ Icc a b := ⟨ht.1.trans hs.1.le, hs.2⟩
      have hce : Real.exp (κ * (b - s)) ≤ Ce := by
        have := hCe s hsI
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hce (norm_nonneg _)) hD_nn
  have hle_int : ∫ s in Ioc t b, ‖(A s).adjoint (p s - q s)‖ ≤
      ∫ s in Ioc t b, D * (‖A s‖ * Real.exp (κ * (b - s))) := by
    refine setIntegral_mono_on ?_ hint_rhs measurableSet_Ioc fun s hs ↦ ?_
    · have hs_sub : Ioc t b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)
      exact (hint_rhs.mono' (hdiff_meas.mono_set hs_sub).norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrI : r ∈ Icc a b := ⟨ht.1.trans hr.1.le, hr.2⟩
        rw [norm_norm]
        calc ‖(A r).adjoint (p r - q r)‖
            ≤ ‖(A r).adjoint‖ * ‖p r - q r‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A r‖ * ‖p r - q r‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ ‖A r‖ * (D * Real.exp (κ * (b - r))) :=
              mul_le_mul_of_nonneg_left (hD r hrI) (norm_nonneg _)
          _ = D * (‖A r‖ * Real.exp (κ * (b - r))) := by ring))
    · have hsI : s ∈ Icc a b := ⟨ht.1.trans hs.1.le, hs.2⟩
      calc ‖(A s).adjoint (p s - q s)‖
          ≤ ‖(A s).adjoint‖ * ‖p s - q s‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖A s‖ * ‖p s - q s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖A s‖ * (D * Real.exp (κ * (b - s))) :=
            mul_le_mul_of_nonneg_left (hD s hsI) (norm_nonneg _)
        _ = D * (‖A s‖ * Real.exp (κ * (b - s))) := by ring
  calc ‖∫ s in Ioc t b, (A s).adjoint (p s - q s)‖
      ≤ ∫ s in Ioc t b, ‖(A s).adjoint (p s - q s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc t b, D * (‖A s‖ * Real.exp (κ * (b - s))) := hle_int
    _ = D * ∫ s in Ioc t b, ‖A s‖ * Real.exp (κ * (b - s)) := integral_const_mul _ _
    _ ≤ D * ((1 / 2 : ℝ) * Real.exp (κ * (b - t))) :=
        mul_le_mul_of_nonneg_left (hκ_big t ht) hD_nn
    _ = (1 / 2 : ℝ) * D * Real.exp (κ * (b - t)) := by ring

omit [CompleteSpace H] in
/-- Existence of a Bielecki exponential weight `κ > 0` making `s ↦ ‖A s‖ exp(-κ (s - t))`
have integral at most `1/2` over `(t, b]` uniformly for `t ∈ [a, b]`. -/
private lemma exists_bielecki_weight
    {A : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc a b,
      ∫ s in Ioc t b, ‖A s‖ * Real.exp (κ * (b - s)) ≤ (1 / 2 : ℝ) * Real.exp (κ * (b - t)) := by
  -- Use absolute continuity of the Lebesgue integral of `‖A‖` to pick `δ > 0` with small tails
  -- on intervals of length `≤ δ`, then choose `κ` large enough to crush the remainder.
  let F : ℝ → ℝ := fun x ↦ ∫ s in a..x, ‖A s‖
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hi : IntegrableOn (fun s ↦ ‖A s‖) (uIcc a b) := by rwa [uIcc_of_le hab]
    exact (intervalIntegral.continuousOn_primitive_interval hi).mono (by rw [uIcc_of_le hab])
  have hF_uc : UniformContinuousOn F (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF_cont
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (1 / 4) (by norm_num)
  let I_tot : ℝ := ∫ s in Icc a b, ‖A s‖
  have hI_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  let κ : ℝ := max 1 (2 * Real.log (4 * (I_tot + 1)) / δ)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨κ, hκ_pos, fun t ht ↦ ?_⟩
  have heq : ∫ s in Ioc t b, ‖A s‖ * Real.exp (κ * (b - s)) =
      Real.exp (κ * (b - t)) * ∫ s in Ioc t b, ‖A s‖ * Real.exp (-(κ * (s - t))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hexp : Real.exp (κ * (b - s)) = Real.exp (κ * (b - t)) * Real.exp (-(κ * (s - t))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq, mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  let t1 : ℝ := min b (t + δ / 2)
  have ht_le_t1 : t ≤ t1 := le_min ht.2 (by linarith)
  have ht1_le_b : t1 ≤ b := min_le_left _ _
  have hsplit : ∫ s in Ioc t b, ‖A s‖ * Real.exp (-(κ * (s - t))) =
      (∫ s in Ioc t t1, ‖A s‖ * Real.exp (-(κ * (s - t)))) +
      (∫ s in Ioc t1 b, ‖A s‖ * Real.exp (-(κ * (s - t)))) := by
    have hsub : Ioc t b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)
    have hint : IntegrableOn (fun s ↦ ‖A s‖ * Real.exp (-(κ * (s - t)))) (Ioc t b) := by
      refine (hAnorm.mono_set hsub).mono' ?_ ?_
      · exact (hAnorm.mono_set hsub).aestronglyMeasurable.mul
          ((Real.continuous_exp.comp (continuous_neg.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right ht1_le_b))
      (hint.mono_set (Ioc_subset_Ioc_left ht_le_t1)),
      Ioc_union_Ioc_eq_Ioc ht_le_t1 ht1_le_b]
  have hpart1 : ∫ s in Ioc t t1, ‖A s‖ * Real.exp (-(κ * (s - t))) ≤ 1 / 4 := by
    have hsub1 : Ioc t t1 ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 ht1_le_b)
    have h1 : ∫ s in Ioc t t1, ‖A s‖ * Real.exp (-(κ * (s - t))) ≤ ∫ s in Ioc t t1, ‖A s‖ := by
      refine setIntegral_mono_on ?_ (hAnorm.mono_set hsub1) measurableSet_Ioc fun s hs ↦ ?_
      · refine (hAnorm.mono_set hsub1).mono' ?_ ?_
        · exact (hAnorm.mono_set hsub1).aestronglyMeasurable.mul
            ((Real.continuous_exp.comp (continuous_neg.comp
              (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
      · exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have hF_diff : ∫ s in Ioc t t1, ‖A s‖ = F t1 - F t := by
      have hi1 : IntervalIntegrable (fun s ↦ ‖A s‖) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hAnorm.mono_set (Icc_subset_Icc_right ht.2))
      have hi2 : IntervalIntegrable (fun s ↦ ‖A s‖) volume t t1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht_le_t1).mpr
          (hAnorm.mono_set (Icc_subset_Icc ht.1 ht1_le_b))
      rw [← intervalIntegral.integral_of_le ht_le_t1]
      dsimp only [F]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      ring
    have hdist : dist t1 t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_le_t1)]
      have : t1 ≤ t + δ / 2 := min_le_right _ _
      linarith
    have hlt := hmod t1 ⟨ht.1.trans ht_le_t1, ht1_le_b⟩ t ht hdist
    rw [Real.dist_eq] at hlt
    linarith [le_abs_self (F t1 - F t)]
  have hpart2 : ∫ s in Ioc t1 b, ‖A s‖ * Real.exp (-(κ * (s - t))) ≤ 1 / 4 := by
    by_cases hcase : b ≤ t + δ / 2
    · have ht1_eq : t1 = b := min_eq_left hcase
      simp [ht1_eq]
    · push Not at hcase
      have ht1_eq : t1 = t + δ / 2 := min_eq_right hcase.le
      have hsub2 : Ioc t1 b ⊆ Icc a b :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc (ht.1.trans ht_le_t1) le_rfl)
      have hbound_e : Real.exp (-(κ * (δ / 2))) ≤ 1 / (4 * (I_tot + 1)) := by
        have hκ_ge : 2 * Real.log (4 * (I_tot + 1)) / δ ≤ κ := le_max_right _ _
        have hpos : (0 : ℝ) < 4 * (I_tot + 1) := by positivity
        have h1 : Real.log (4 * (I_tot + 1)) ≤ κ * (δ / 2) := by
          have := mul_le_mul_of_nonneg_right hκ_ge (half_pos hδ).le
          have hsimp : (2 * Real.log (4 * (I_tot + 1)) / δ) * (δ / 2) =
              Real.log (4 * (I_tot + 1)) := by field_simp [hδ.ne']
          linarith
        calc Real.exp (-(κ * (δ / 2)))
            ≤ Real.exp (-Real.log (4 * (I_tot + 1))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (4 * (I_tot + 1))))⁻¹ := Real.exp_neg _
          _ = (4 * (I_tot + 1))⁻¹ := by rw [Real.exp_log hpos]
          _ = 1 / (4 * (I_tot + 1)) := by rw [one_div]
      calc ∫ s in Ioc t1 b, ‖A s‖ * Real.exp (-(κ * (s - t)))
          ≤ ∫ s in Ioc t1 b, ‖A s‖ * Real.exp (-(κ * (δ / 2))) := by
            refine setIntegral_mono_on ?_ ((hAnorm.mono_set hsub2).mul_const _)
              measurableSet_Ioc fun s hs ↦ ?_
            · refine (hAnorm.mono_set hsub2).mono' ?_ ?_
              · exact (hAnorm.mono_set hsub2).aestronglyMeasurable.mul
                  ((Real.continuous_exp.comp (continuous_neg.comp
                    (continuous_const.mul (continuous_id.sub continuous_const)))
                    ).aestronglyMeasurable)
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                rw [Real.norm_of_nonneg (by positivity)]
                exact mul_le_of_le_one_right (norm_nonneg _)
                  (Real.exp_le_one_iff.mpr (by nlinarith [ht_le_t1, hr.1]))
            · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
              have : δ / 2 ≤ s - t := by rw [ht1_eq] at hs; linarith [hs.1]
              nlinarith
        _ = Real.exp (-(κ * (δ / 2))) * ∫ s in Ioc t1 b, ‖A s‖ := by
            rw [integral_mul_const, mul_comm]
        _ ≤ Real.exp (-(κ * (δ / 2))) * I_tot :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hAnorm (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall hsub2)) (Real.exp_pos _).le
        _ ≤ (1 / (4 * (I_tot + 1))) * (I_tot + 1) :=
            mul_le_mul hbound_e (by linarith) hI_nn (by positivity)
        _ = 1 / 4 := by field_simp
  linarith

/-- Helper: a right-continuous function `ℝ → E` into a normed space is strongly measurable
(pointwise limit of dyadic right-endpoint step approximations). -/
private lemma stronglyMeasurable_of_continuousWithinAt_Ici
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hrc : ∀ t : ℝ, ContinuousWithinAt f (Ici t) t) :
    StronglyMeasurable f := by
  let g : ℕ → ℝ → E := fun n t ↦
    ∑ k ∈ Finset.Icc (-((n : ℤ) * 2 ^ n)) ((n : ℤ) * 2 ^ n),
      (Ioc (((k - 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n)).indicator
        (fun _ ↦ f ((k : ℝ) / (2 : ℝ) ^ n)) t
  have hg_meas : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
      stronglyMeasurable_const.indicator measurableSet_Ioc
  refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have ht_arg : Tendsto (fun n : ℕ ↦ (⌈(2 : ℝ) ^ n * t⌉ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ?_)
    · have hpow : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n ↦ by positivity
      have hlim : Tendsto (fun n : ℕ ↦ t + (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [le_div_iff₀ (hpow n), mul_comm]; exact Int.le_ceil _
      · rw [div_le_iff₀ (hpow n)]
        have hceil : (⌈(2 : ℝ) ^ n * t⌉ : ℝ) < (2 : ℝ) ^ n * t + 1 := Int.ceil_lt_add_one _
        have h1 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc (⌈(2 : ℝ) ^ n * t⌉ : ℝ) ≤ (2 : ℝ) ^ n * t + 1 := hceil.le
          _ = (t + (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := by rw [add_mul, h1, mul_comm t]
    · rw [Set.mem_Ici, le_div_iff₀ (by positivity), mul_comm]; exact Int.le_ceil _
  refine ((hrc t).tendsto.comp ht_arg).congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |t| + 1)] with n hn
  let k₀ : ℤ := ⌈(2 : ℝ) ^ n * t⌉
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk₀_mem : k₀ ∈ Finset.Icc (-((n : ℤ) * 2 ^ n)) ((n : ℤ) * 2 ^ n) := by
    rw [Finset.mem_Icc]
    have htabs : |t| + 1 ≤ (n : ℝ) := by
      have : (Nat.ceil |t| : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil |t|]
    have hceil_u : (k₀ : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
      have h1 : (k₀ : ℝ) < (2 : ℝ) ^ n * t + 1 := Int.ceil_lt_add_one _
      have h2 : t ≤ |t| := le_abs_self t
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have hceil_l : -((n : ℝ) * (2 : ℝ) ^ n) ≤ (k₀ : ℝ) := by
      have h1 : (2 : ℝ) ^ n * t ≤ (k₀ : ℝ) := Int.le_ceil _
      have h2 : -|t| ≤ t := neg_abs_le t
      nlinarith
    exact ⟨by exact_mod_cast hceil_l, by exact_mod_cast hceil_u⟩
  have htin : t ∈ Ioc (((k₀ - 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) ((k₀ : ℝ) / (2 : ℝ) ^ n) := by
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hpow, Int.cast_sub, Int.cast_one]
      have := Int.ceil_lt_add_one ((2 : ℝ) ^ n * t)
      linarith
    · rw [le_div_iff₀ hpow, mul_comm]; exact Int.le_ceil _
  change f ((k₀ : ℝ) / (2 : ℝ) ^ n) = g n t
  dsimp only [g]
  symm
  rw [Finset.sum_eq_single k₀]
  · exact indicator_of_mem htin _
  · intro k _ hk_ne
    have hnot : t ∉ Ioc (((k - 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n) := by
      rintro ⟨h1, h2⟩
      rw [div_lt_iff₀ hpow, Int.cast_sub, Int.cast_one] at h1
      rw [le_div_iff₀ hpow] at h2
      have hle : k₀ ≤ k := Int.ceil_le.mpr (by linarith)
      have hlt : k - 1 < k₀ := by
        have : ((k - 1 : ℤ) : ℝ) < (k₀ : ℝ) := by
          have := Int.le_ceil ((2 : ℝ) ^ n * t)
          push_cast; linarith
        exact_mod_cast this
      omega
    exact indicator_of_notMem hnot _
  · intro h; exact absurd hk₀_mem h

private lemma aestronglyMeasurable_clm_app
    {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : α → E →L[ℝ] F} {q : α → E}
    (hL : AEStronglyMeasurable L μ) (hq : AEStronglyMeasurable q μ) :
    AEStronglyMeasurable (fun s ↦ L s (q s)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hL.prodMk hq)

omit [CompleteSpace H] in
private lemma aestronglyMeasurable_inner_app
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → H}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun s ↦ ⟪u s, v s⟫_ℝ) μ :=
  continuous_inner.comp_aestronglyMeasurable (hu.prodMk hv)

omit [CompleteSpace H] in
private lemma continuousOn_integral_tail
    {f : ℝ → H} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in t..b, f s) (Icc a b) := by
  have hi_u : IntegrableOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf
  have h2 : ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) :=
    uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval hi_u
  refine ((continuousOn_const (c := ∫ s in a..b, f s)).sub h2).congr fun t ht ↦ ?_
  have hi1 : IntervalIntegrable f volume a t :=
    hi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hi2 : IntervalIntegrable f volume t b :=
    hi.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hab]; exact Icc_subset_Icc_left ht.1)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  exact eq_sub_of_add_eq' hadd

private lemma inner_integral_left_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → H} (hf : Integrable f μ) (c : H) :
    ∫ x, ⟪f x, c⟫_ℝ ∂μ = ⟪∫ x, f x ∂μ, c⟫_ℝ := by
  simpa only [real_inner_comm c] using integral_inner hf c

private lemma Ioo_inter_Ioc_eq {a s b : ℝ} (hs : s ≤ b) :
    Ioo a s ∩ Ioc a b = Ioo a s := by
  ext t; constructor
  · exact fun h ↦ h.1
  · exact fun h ↦ ⟨h, ⟨h.1, h.2.le.trans hs⟩⟩

/-- **13.15 Existence and uniqueness of the backward `BV` measure-valued adjoint costate.**
Given `A ∈ L¹([a, b], H →L[ℝ] H)`, `g ∈ L¹([a, b], H)`, a finite Borel measure `μ` on `ℝ`, a
bounded `μ`-a.e. measurable outward direction `η : ℝ → H` on `(a, b]`, and terminal costate
`p_b : H`, there exists a unique bounded measurable costate `p` on `[a, b]` solving
`p(t) = p_b + ∫_t^b (A(s)* p(s) - g(s)) ds - ∫_{(t, b]} η(s) dμ(s)`. -/
@[main_result, folklore]
theorem existsUnique_measure_adjoint_costate
    {a b : ℝ} {A : ℝ → H →L[ℝ] H} {g : ℝ → H} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ioc a b))]
    {η : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hg : IntegrableOn g (Icc a b))
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc a b)))
    {Mη : ℝ} (hMη : 0 ≤ Mη) (hη_b : ∀ᵐ s ∂μ.restrict (Ioc a b), ‖η s‖ ≤ Mη)
    (p_b : H) :
    ∃ p : ℝ → H, IsMeasureAdjointCostate A g p_b μ η a b p ∧
      ∀ q : ℝ → H, IsMeasureAdjointCostate A g p_b μ η a b q → EqOn q p (Icc a b) := by
  have hη_int : IntegrableOn η (Ioc a b) μ :=
    Integrable.of_bound hη_m Mη hη_b
  obtain ⟨κ, hκ, hκ_big⟩ := exists_bielecki_weight hab hAnorm
  -- Define the base forcing curve `p₀(t) = p_b - ∫_t^b g - ∫_{(max a t, b]} η dμ`.
  let p0 : ℝ → H := fun t ↦ p_b - (∫ s in t..b, g s) - ∫ s in Ioc (max a t) b, η s ∂μ
  -- Right-continuity of `t ↦ ∫_{(max a t, b]} η dμ` implies strong measurability on `ℝ`.
  have hη_tail_m : StronglyMeasurable (fun t : ℝ ↦ ∫ s in Ioc (max a t) b, η s ∂μ) := by
    have hrc : ∀ t : ℝ,
        ContinuousWithinAt (fun x ↦ ∫ s in Ioc (max a x) b, η s ∂μ) (Ici t) t := by
      intro t
      have htend : Tendsto (fun x : ℝ ↦ ∫ s in Ioc a b, (Ioc (max a x) b).indicator η s ∂μ)
          (𝓝[≥] t) (𝓝 (∫ s in Ioc a b, (Ioc (max a t) b).indicator η s ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖η s‖) ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun x ↦ hη_m.indicator measurableSet_Ioc
        · exact Eventually.of_forall fun x ↦
            Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _
        · exact hη_int.norm
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
          by_cases hmem : s ∈ Ioc (max a t) b
          · refine tendsto_const_nhds.congr' ?_
            have hlt : max a t < s := hmem.1
            have hmax_cont : ContinuousWithinAt (fun x : ℝ ↦ max a x) (Ici t) t :=
              (continuous_const.max continuous_id).continuousWithinAt
            have hev : ∀ᶠ x in 𝓝[≥] t, max a x < s :=
              hmax_cont.eventually (gt_mem_nhds hlt)
            filter_upwards [hev] with x hx
            rw [indicator_of_mem hmem,
              indicator_of_mem (show s ∈ Ioc (max a x) b from ⟨hx, hmem.2⟩)]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hnot : s ∉ Ioc (max a x) b := fun hxmem ↦
              hmem ⟨lt_of_le_of_lt (max_le_max_left a hx) hxmem.1, hxmem.2⟩
            rw [indicator_of_notMem hmem, indicator_of_notMem hnot]
      have heq : ∀ x : ℝ, ∫ s in Ioc a b, (Ioc (max a x) b).indicator η s ∂μ =
          ∫ s in Ioc (max a x) b, η s ∂μ := fun x ↦ by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioc_left (le_max_left a x))]
      change Tendsto (fun x ↦ ∫ s in Ioc (max a x) b, η s ∂μ) (𝓝[≥] t)
        (𝓝 (∫ s in Ioc (max a t) b, η s ∂μ))
      simpa only [heq] using htend
    exact stronglyMeasurable_of_continuousWithinAt_Ici hrc
  -- Define Picard iterates `p_k` via `p_{k+1}(t) = p0(t) + ∫_t^b A(s)* p_k(s) ds`.
  let T_op : (ℝ → H) → (ℝ → H) := fun q t ↦ p0 t + ∫ s in t..b, (A s).adjoint (q s)
  let p_seq : ℕ → ℝ → H := fun k ↦ Nat.rec (fun _ ↦ 0) (fun _ q ↦ T_op q) k
  have hp0_bd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ t ∈ Icc a b, ‖p0 t‖ ≤ M0 := by
    refine ⟨‖p_b‖ + (∫ s in Icc a b, ‖g s‖) + Mη * (μ (Ioc a b)).toReal, by positivity,
      fun t ht ↦ ?_⟩
    have h1 : ‖∫ s in t..b, g s‖ ≤ ∫ s in Icc a b, ‖g s‖ := by
      rw [intervalIntegral.integral_of_le ht.2]
      calc ‖∫ s in Ioc t b, g s‖ ≤ ∫ s in Ioc t b, ‖g s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Icc a b, ‖g s‖ := setIntegral_mono_set hg.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)))
    have h2 : ‖∫ s in Ioc (max a t) b, η s ∂μ‖ ≤ Mη * (μ (Ioc a b)).toReal := by
      rw [max_eq_right ht.1]
      have hsub_t : Ioc t b ⊆ Ioc a b := Ioc_subset_Ioc_left ht.1
      have hlt_a : μ (Ioc a b) < ∞ := by
        have hlt : (μ.restrict (Ioc a b)) univ < ∞ := measure_lt_top _ _
        rwa [Measure.restrict_apply_univ] at hlt
      have hfin_t : μ (Ioc t b) < ∞ := (measure_mono hsub_t).trans_lt hlt_a
      have hne_top_a : μ (Ioc a b) ≠ ∞ := hlt_a.ne
      calc ‖∫ s in Ioc t b, η s ∂μ‖
          ≤ ∫ s in Ioc t b, ‖η s‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc t b, Mη ∂μ :=
            setIntegral_mono_ae_restrict (hη_int.mono_set hsub_t).norm
              (integrableOn_const (hs := hfin_t.ne))
              (ae_restrict_of_ae_restrict_of_subset hsub_t hη_b)
        _ = Mη * (μ (Ioc t b)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ Mη * (μ (Ioc a b)).toReal := mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono hne_top_a (measure_mono hsub_t)) hMη
    calc ‖p0 t‖ ≤ ‖p_b - ∫ s in t..b, g s‖ + ‖∫ s in Ioc (max a t) b, η s ∂μ‖ := norm_sub_le _ _
      _ ≤ (‖p_b‖ + ‖∫ s in t..b, g s‖) + ‖∫ s in Ioc (max a t) b, η s ∂μ‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ ‖p_b‖ + (∫ s in Icc a b, ‖g s‖) + Mη * (μ (Ioc a b)).toReal := by linarith
  obtain ⟨M0, hM0_nn, hM0⟩ := hp0_bd
  have hmeas_Ap : ∀ {q : ℝ → H}, AEStronglyMeasurable q (volume.restrict (Icc a b)) →
      AEStronglyMeasurable (fun s ↦ (A s).adjoint (q s)) (volume.restrict (Icc a b)) :=
    fun hq ↦ aestronglyMeasurable_clm_app
      (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA) hq
  have hp_meas : ∀ k : ℕ, AEStronglyMeasurable (p_seq k) (volume.restrict (Icc a b)) ∧
      AEStronglyMeasurable (p_seq k) (μ.restrict (Ioc a b)) ∧
      (∃ Mk : ℝ, ∀ t ∈ Icc a b, ‖p_seq k t‖ ≤ Mk) := by
    intro k
    induction k with
    | zero => exact ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ⟨0, fun _ _ ↦ by
        change ‖(0 : H)‖ ≤ 0; simp⟩⟩
    | succ k ih =>
      obtain ⟨hmk_v, _, ⟨Mk, hMk⟩⟩ := ih
      have hAp_m := hmeas_Ap hmk_v
      have hAp_int : IntegrableOn (fun s ↦ (A s).adjoint (p_seq k s)) (Icc a b) := by
        refine (hAnorm.mul_const (max Mk 0)).mono' hAp_m ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        calc ‖(A s).adjoint (p_seq k s)‖
            ≤ ‖(A s).adjoint‖ * ‖p_seq k s‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A s‖ * ‖p_seq k s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ ‖A s‖ * max Mk 0 :=
              mul_le_mul_of_nonneg_left ((hMk s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have hcont_int : ContinuousOn (fun t ↦ ∫ s in t..b, (A s).adjoint (p_seq k s)) (Icc a b) :=
        continuousOn_integral_tail hab hAp_int
      have hcg_cont : ContinuousOn (fun t ↦ ∫ s in t..b, g s) (Icc a b) :=
        continuousOn_integral_tail hab hg
      have hp0_v : AEStronglyMeasurable p0 (volume.restrict (Icc a b)) :=
        ((continuousOn_const.sub hcg_cont).aestronglyMeasurable measurableSet_Icc).sub
          hη_tail_m.aestronglyMeasurable
      have hp0_mu : AEStronglyMeasurable p0 (μ.restrict (Ioc a b)) :=
        ((continuousOn_const.sub hcg_cont).aestronglyMeasurable measurableSet_Icc |>.mono_set
          Ioc_subset_Icc_self).sub hη_tail_m.aestronglyMeasurable
      refine ⟨hp0_v.add (hcont_int.aestronglyMeasurable measurableSet_Icc),
        hp0_mu.add (hcont_int.aestronglyMeasurable measurableSet_Icc |>.mono_set
          Ioc_subset_Icc_self), ?_⟩
      refine ⟨M0 + max Mk 0 * ∫ s in Icc a b, ‖A s‖, fun t ht ↦ ?_⟩
      calc ‖T_op (p_seq k) t‖
          ≤ ‖p0 t‖ + ‖∫ s in t..b, (A s).adjoint (p_seq k s)‖ := norm_add_le _ _
        _ ≤ M0 + ∫ s in Ioc t b, ‖(A s).adjoint (p_seq k s)‖ := by
            rw [intervalIntegral.integral_of_le ht.2]
            exact add_le_add (hM0 t ht) (norm_integral_le_integral_norm _)
        _ ≤ M0 + ∫ s in Icc a b, ‖A s‖ * max Mk 0 := by
            have hsub : Ioc t b ⊆ Icc a b :=
              Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)
            refine add_le_add le_rfl ?_
            have h1 : ∫ s in Ioc t b, ‖(A s).adjoint (p_seq k s)‖ ≤
                ∫ s in Ioc t b, ‖A s‖ * max Mk 0 :=
              setIntegral_mono_on (hAp_int.mono_set hsub).norm
                ((hAnorm.mono_set hsub).mul_const _) measurableSet_Ioc fun s hs ↦
                  calc ‖(A s).adjoint (p_seq k s)‖
                      ≤ ‖(A s).adjoint‖ * ‖p_seq k s‖ := ContinuousLinearMap.le_opNorm _ _
                    _ = ‖A s‖ * ‖p_seq k s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
                    _ ≤ ‖A s‖ * max Mk 0 :=
                        mul_le_mul_of_nonneg_left ((hMk s (hsub hs)).trans (le_max_left _ _))
                          (norm_nonneg _)
            exact h1.trans (setIntegral_mono_set (hAnorm.mul_const _)
              (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub))
        _ = M0 + max Mk 0 * ∫ s in Icc a b, ‖A s‖ := by rw [integral_mul_const, mul_comm]
  -- Contraction estimate on consecutive iterates:
  -- `‖p_{k+1}(t) - p_k(t)‖ ≤ (1/2)^k * M0 * exp(κ (b - t))`.
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc a b,
      ‖p_seq (k + 1) t - p_seq k t‖ ≤ ((1 / 2 : ℝ) ^ k * M0) * Real.exp (κ * (b - t)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      change ‖p0 t + (∫ s in t..b, (A s).adjoint 0) - 0‖ ≤ _
      simp only [map_zero, intervalIntegral.integral_zero, add_zero, sub_zero, pow_zero, one_mul]
      exact (hM0 t ht).trans (le_mul_of_one_le_right hM0_nn
        (Real.one_le_exp (by nlinarith [ht.2])))
    | succ k ih =>
      intro t ht
      have hdiff_eq : p_seq (k + 2) t - p_seq (k + 1) t =
          ∫ s in t..b, (A s).adjoint (p_seq (k + 1) s - p_seq k s) := by
        have hi_k1 : IntegrableOn (fun s ↦ (A s).adjoint (p_seq (k + 1) s)) (Icc a b) := by
          obtain ⟨hmk, _, ⟨Mk, hMk⟩⟩ := hp_meas (k + 1)
          refine (hAnorm.mul_const (max Mk 0)).mono' (hmeas_Ap hmk) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          calc ‖(A s).adjoint (p_seq (k + 1) s)‖
              ≤ ‖(A s).adjoint‖ * ‖p_seq (k + 1) s‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖A s‖ * ‖p_seq (k + 1) s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ ‖A s‖ * max Mk 0 :=
                mul_le_mul_of_nonneg_left ((hMk s hs).trans (le_max_left _ _)) (norm_nonneg _)
        have hi_k : IntegrableOn (fun s ↦ (A s).adjoint (p_seq k s)) (Icc a b) := by
          obtain ⟨hmk, _, ⟨Mk, hMk⟩⟩ := hp_meas k
          refine (hAnorm.mul_const (max Mk 0)).mono' (hmeas_Ap hmk) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          calc ‖(A s).adjoint (p_seq k s)‖
              ≤ ‖(A s).adjoint‖ * ‖p_seq k s‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖A s‖ * ‖p_seq k s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ ‖A s‖ * max Mk 0 :=
                mul_le_mul_of_nonneg_left ((hMk s hs).trans (le_max_left _ _)) (norm_nonneg _)
        have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
        change (p0 t + ∫ s in t..b, (A s).adjoint (p_seq (k + 1) s)) -
            (p0 t + ∫ s in t..b, (A s).adjoint (p_seq k s)) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hi_k1.mono_set hsub))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hi_k.mono_set hsub))]
        refine intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
      rw [hdiff_eq]
      have hdm : AEStronglyMeasurable (fun s ↦ (A s).adjoint (p_seq (k + 1) s - p_seq k s))
          (volume.restrict (Icc a b)) :=
        hmeas_Ap ((hp_meas (k + 1)).1.sub (hp_meas k).1)
      have hb := bielecki_step_bound hab hAnorm hκ hdm ih hκ_big ht
      simpa only [pow_succ', mul_assoc] using hb
  -- Uniform Cauchy convergence on `[a, b]` since `exp(κ (b - t)) ≤ exp(κ (b - a))`.
  let E_max : ℝ := Real.exp (κ * (b - a))
  have hcauchy : ∀ t ∈ Icc a b, CauchySeq (fun k ↦ p_seq k t) := by
    intro t ht
    refine cauchySeq_of_le_geometric (1 / 2) (M0 * E_max) (by norm_num) fun k ↦ ?_
    calc dist (p_seq k t) (p_seq (k + 1) t)
        = ‖p_seq (k + 1) t - p_seq k t‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ ((1 / 2 : ℝ) ^ k * M0) * Real.exp (κ * (b - t)) := hstep k t ht
      _ ≤ ((1 / 2 : ℝ) ^ k * M0) * E_max :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1])) (by positivity)
      _ = M0 * E_max * (1 / 2) ^ k := by ring
  let p : ℝ → H := fun t ↦ limUnder atTop (fun k ↦ p_seq k t)
  have hlim_pt : ∀ t ∈ Icc a b, Tendsto (fun k ↦ p_seq k t) atTop (𝓝 (p t)) :=
    fun t ht ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy t ht))
  have hp_bd : ∀ t ∈ Icc a b, ‖p t‖ ≤ 2 * M0 * E_max := by
    intro t ht
    refine le_of_tendsto (hlim_pt t ht).norm (Eventually.of_forall fun k ↦ ?_)
    have htele : p_seq k t = ∑ j ∈ Finset.range k, (p_seq (j + 1) t - p_seq j t) := by
      induction k with
      | zero => simp [p_seq]
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; abel
    rw [htele]
    calc ‖∑ j ∈ Finset.range k, (p_seq (j + 1) t - p_seq j t)‖
        ≤ ∑ j ∈ Finset.range k, ‖p_seq (j + 1) t - p_seq j t‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j * (M0 * E_max) :=
          Finset.sum_le_sum fun j _ ↦ by
            calc ‖p_seq (j + 1) t - p_seq j t‖
                ≤ ((1 / 2 : ℝ) ^ j * M0) * Real.exp (κ * (b - t)) := hstep j t ht
              _ ≤ ((1 / 2 : ℝ) ^ j * M0) * E_max :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
                    (by positivity)
              _ = (1 / 2 : ℝ) ^ j * (M0 * E_max) := by ring
      _ = (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * (M0 * E_max) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (M0 * E_max) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ k) := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
          rw [hgeom]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      _ = 2 * M0 * E_max := by ring
  have hp_meas_v : AEStronglyMeasurable p (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hp_meas k).1)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hlim_pt t ht)
  have hp_meas_mu : AEStronglyMeasurable p (μ.restrict (Ioc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hp_meas k).2.1)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hlim_pt t (Ioc_subset_Icc_self ht))
  have hp_eq : ∀ t ∈ Icc a b,
      p t = p_b + (∫ s in t..b, ((A s).adjoint (p s) - g s)) - ∫ s in Ioc t b, η s ∂μ := by
    intro t ht
    have ht_int : Tendsto (fun k ↦ ∫ s in t..b, (A s).adjoint (p_seq k s)) atTop
        (𝓝 (∫ s in t..b, (A s).adjoint (p s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      have hsub : Ioc t b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)
      refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖A s‖ * (2 * M0 * E_max))
        (fun k ↦ (hmeas_Ap (hp_meas k).1).mono_set hsub)
        ((hAnorm.mono_set hsub).mul_const _) ?_ ?_
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsI : s ∈ Icc a b := hsub hs
        have hpk_bd : ‖p_seq k s‖ ≤ 2 * M0 * E_max := by
          have htele : p_seq k s = ∑ j ∈ Finset.range k, (p_seq (j + 1) s - p_seq j s) := by
            induction k with
            | zero => simp [p_seq]
            | succ k ih => rw [Finset.sum_range_succ, ← ih]; abel
          rw [htele]
          calc ‖∑ j ∈ Finset.range k, (p_seq (j + 1) s - p_seq j s)‖
              ≤ ∑ j ∈ Finset.range k, ‖p_seq (j + 1) s - p_seq j s‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j * (M0 * E_max) :=
                Finset.sum_le_sum fun j _ ↦ by
                  calc ‖p_seq (j + 1) s - p_seq j s‖
                      ≤ ((1 / 2 : ℝ) ^ j * M0) * Real.exp (κ * (b - s)) := hstep j s hsI
                    _ ≤ ((1 / 2 : ℝ) ^ j * M0) * E_max :=
                        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hsI.1]))
                          (by positivity)
                    _ = (1 / 2 : ℝ) ^ j * (M0 * E_max) := by ring
            _ = (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * (M0 * E_max) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ 2 * (M0 * E_max) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j =
                    2 * (1 - (1 / 2 : ℝ) ^ k) := by
                  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
                rw [hgeom]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
            _ = 2 * M0 * E_max := by ring
        calc ‖(A s).adjoint (p_seq k s)‖
            ≤ ‖(A s).adjoint‖ * ‖p_seq k s‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A s‖ * ‖p_seq k s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ ‖A s‖ * (2 * M0 * E_max) := mul_le_mul_of_nonneg_left hpk_bd (norm_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (A s).adjoint.continuous.tendsto (p s) |>.comp (hlim_pt s (hsub hs))
    have hlhs := hlim_pt t ht
    have hrhs : Tendsto (fun k ↦ p_seq (k + 1) t) atTop
        (𝓝 (p0 t + ∫ s in t..b, (A s).adjoint (p s))) := ht_int.const_add (p0 t)
    have hfixed : p t = p0 t + ∫ s in t..b, (A s).adjoint (p s) :=
      tendsto_nhds_unique (hlhs.comp (tendsto_add_atTop_nat 1)) hrhs
    have hAp_int : IntervalIntegrable (fun s ↦ (A s).adjoint (p s)) volume t b := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr ?_
      have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
      refine ((hAnorm.mono_set hsub).mul_const (2 * M0 * E_max)).mono'
        ((hmeas_Ap hp_meas_v).mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      calc ‖(A s).adjoint (p s)‖
          ≤ ‖(A s).adjoint‖ * ‖p s‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖A s‖ * ‖p s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖A s‖ * (2 * M0 * E_max) :=
            mul_le_mul_of_nonneg_left (hp_bd s (hsub hs)) (norm_nonneg _)
    have hg_int : IntervalIntegrable g volume t b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hg.mono_set (Icc_subset_Icc ht.1 le_rfl))
    rw [hfixed, intervalIntegral.integral_sub hAp_int hg_int]
    dsimp only [p0]; rw [max_eq_right ht.1]; abel
  refine ⟨p, ⟨hp_meas_v, hp_meas_mu, ⟨2 * M0 * E_max, hp_bd⟩, hp_eq⟩, fun q hq ↦ ?_⟩
  obtain ⟨Mq, hMq⟩ := hq.2.2.1
  let D : ℝ := max (Mq + 2 * M0 * E_max) 0
  have hD_init : ∀ s ∈ Icc a b, ‖q s - p s‖ ≤ D * Real.exp (κ * (b - s)) := fun s hs ↦ by
    have h1 : ‖q s - p s‖ ≤ D := by
      calc ‖q s - p s‖ ≤ ‖q s‖ + ‖p s‖ := norm_sub_le _ _
        _ ≤ Mq + 2 * M0 * E_max := add_le_add (hMq s hs) (hp_bd s hs)
        _ ≤ D := le_max_left _ _
    exact h1.trans (le_mul_of_one_le_right (le_max_right _ _)
      (Real.one_le_exp (by nlinarith [hs.2])))
  have hD_iter : ∀ k : ℕ, ∀ s ∈ Icc a b,
      ‖q s - p s‖ ≤ ((1 / 2 : ℝ) ^ k * D) * Real.exp (κ * (b - s)) := by
    intro k
    induction k with
    | zero => simpa using hD_init
    | succ k ih =>
      intro t ht
      have hdiff_eq : q t - p t = ∫ s in t..b, (A s).adjoint (q s - p s) := by
        have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
        have hiq : IntervalIntegrable (fun s ↦ (A s).adjoint (q s) - g s) volume t b := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr ?_
          refine (((hAnorm.mono_set hsub).mul_const (max Mq 0)).mono'
            ((hmeas_Ap hq.1).mono_set hsub) ?_).sub (hg.mono_set hsub)
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          calc ‖(A s).adjoint (q s)‖
              ≤ ‖(A s).adjoint‖ * ‖q s‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖A s‖ * ‖q s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ ‖A s‖ * max Mq 0 :=
                mul_le_mul_of_nonneg_left ((hMq s (hsub hs)).trans (le_max_left _ _))
                  (norm_nonneg _)
        have hip : IntervalIntegrable (fun s ↦ (A s).adjoint (p s) - g s) volume t b := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr ?_
          refine (((hAnorm.mono_set hsub).mul_const (2 * M0 * E_max)).mono'
            ((hmeas_Ap hp_meas_v).mono_set hsub) ?_).sub (hg.mono_set hsub)
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          calc ‖(A s).adjoint (p s)‖
              ≤ ‖(A s).adjoint‖ * ‖p s‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖A s‖ * ‖p s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ ‖A s‖ * (2 * M0 * E_max) :=
                mul_le_mul_of_nonneg_left (hp_bd s (hsub hs)) (norm_nonneg _)
        rw [hq.2.2.2 t ht, hp_eq t ht, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hiq hip]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [sub_sub_sub_cancel_right, ← map_sub]
      rw [hdiff_eq]
      have hb := bielecki_step_bound hab hAnorm hκ (hmeas_Ap (hq.1.sub hp_meas_v)) ih hκ_big ht
      simpa only [pow_succ', mul_assoc] using hb
  intro t ht
  have hle : ‖q t - p t‖ ≤ 0 := by
    have htend :
        Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k * D) * Real.exp (κ * (b - t))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.mul_const D).mul_const (Real.exp (κ * (b - t)))
    exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hD_iter k t ht)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Right-continuity (càdlàg property) of measure-valued adjoint costates** on `[a, b]`. -/
@[main_result, folklore]
theorem rightContinuous_of_isMeasureAdjointCostate
    {a b : ℝ} {A : ℝ → H →L[ℝ] H} {g : ℝ → H} {p_b : H} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ioc a b))] {η : ℝ → H} (hab : a ≤ b)
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hg : IntegrableOn g (Icc a b))
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc a b)))
    {Mη : ℝ} (hη_b : ∀ᵐ s ∂μ.restrict (Ioc a b), ‖η s‖ ≤ Mη)
    {p : ℝ → H} (hp : IsMeasureAdjointCostate A g p_b μ η a b p) :
    ∀ t ∈ Icc a b, ContinuousWithinAt p (Icc a b ∩ Ici t) t := by
  obtain ⟨Mp, hMp⟩ := hp.2.2.1
  have hη_int : IntegrableOn η (Ioc a b) μ := Integrable.of_bound hη_m Mη hη_b
  have hApg_int : IntegrableOn (fun s ↦ (A s).adjoint (p s) - g s) (Icc a b) := by
    refine (((hAnorm.mul_const (max Mp 0)).mono'
      (aestronglyMeasurable_clm_app
        (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA) hp.1)
      ?_).sub hg)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖(A s).adjoint (p s)‖
        ≤ ‖(A s).adjoint‖ * ‖p s‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A s‖ * ‖p s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A s‖ * max Mp 0 :=
          mul_le_mul_of_nonneg_left ((hMp s hs).trans (le_max_left _ _)) (norm_nonneg _)
  intro t ht
  have hcont_ac : ContinuousWithinAt (fun x ↦ p_b + ∫ s in x..b, ((A s).adjoint (p s) - g s))
      (Icc a b ∩ Ici t) t :=
    ((continuousOn_const.add (continuousOn_integral_tail hab hApg_int)).continuousWithinAt ht).mono
      inter_subset_left
  have hcont_mu : ContinuousWithinAt (fun x ↦ ∫ s in Ioc x b, η s ∂μ) (Icc a b ∩ Ici t) t := by
    have htend : Tendsto (fun x : ℝ ↦ ∫ s in Ioc t b, (Ioc x b).indicator η s ∂μ)
        (𝓝[Icc a b ∩ Ici t] t) (𝓝 (∫ s in Ioc t b, η s ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖η s‖) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun x ↦
          ((hη_m.mono_set (Ioc_subset_Ioc_left ht.1)).indicator measurableSet_Ioc)
      · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun s ↦
          norm_indicator_le_norm_self _ _
      · exact (hη_int.mono_set (Ioc_subset_Ioc_left ht.1)).norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs.1)] with x hx
        exact (indicator_of_mem (show s ∈ Ioc x b from ⟨hx, hs.2⟩) η).symm
    have hcongr : (fun x : ℝ ↦ ∫ s in Ioc t b, (Ioc x b).indicator η s ∂μ) =ᶠ[
        𝓝[Icc a b ∩ Ici t] t] fun x ↦ ∫ s in Ioc x b, η s ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioc, max_eq_left hx.2, min_self]
    exact (htend.congr' hcongr)
  exact (hcont_ac.sub hcont_mu).congr (fun x hx ↦ hp.2.2.2 x hx.1) (hp.2.2.2 t ht)

/-- **Bounded variation of measure-valued adjoint costates** (`eVariationOn p (Icc a b) ≠ ⊤`). -/
@[main_result, folklore]
theorem boundedVariation_of_isMeasureAdjointCostate
    {a b : ℝ} {A : ℝ → H →L[ℝ] H} {g : ℝ → H} {p_b : H} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ioc a b))] {η : ℝ → H} (hab : a ≤ b)
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hg : IntegrableOn g (Icc a b))
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc a b)))
    {Mη : ℝ} (_hMη : 0 ≤ Mη) (hη_b : ∀ᵐ s ∂μ.restrict (Ioc a b), ‖η s‖ ≤ Mη)
    {p : ℝ → H} (hp : IsMeasureAdjointCostate A g p_b μ η a b p) :
    BoundedVariationOn p (Icc a b) := by
  obtain ⟨Mp, hMp⟩ := hp.2.2.1
  have hη_int : IntegrableOn η (Ioc a b) μ := Integrable.of_bound hη_m Mη hη_b
  have hApg_int : IntegrableOn (fun s ↦ (A s).adjoint (p s) - g s) (Icc a b) := by
    refine (((hAnorm.mul_const (max Mp 0)).mono'
      (aestronglyMeasurable_clm_app
        (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA) hp.1)
      ?_).sub hg)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖(A s).adjoint (p s)‖
        ≤ ‖(A s).adjoint‖ * ‖p s‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A s‖ * ‖p s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A s‖ * max Mp 0 :=
          mul_le_mul_of_nonneg_left ((hMp s hs).trans (le_max_left _ _)) (norm_nonneg _)
  let V : ℝ → ℝ := fun t ↦
    (∫ s in Ioc a t, ‖(A s).adjoint (p s) - g s‖) + ∫ s in Ioc a t, ‖η s‖ ∂μ
  have hstep_le : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → ‖p t - p s‖ ≤ V t - V s := by
    intro s t hs ht hst
    have h1_int := hApg_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2))
    have h2_int := hη_int.mono_set (Ioc_subset_Ioc hs.1 ht.2)
    have hdiff : p t - p s =
        -(∫ r in Ioc s t, ((A r).adjoint (p r) - g r)) + ∫ r in Ioc s t, η r ∂μ := by
      rw [hp.2.2.2 t ht, hp.2.2.2 s hs]
      have hsub1 : ∫ r in s..b, ((A r).adjoint (p r) - g r) =
          (∫ r in s..t, ((A r).adjoint (p r) - g r)) +
          ∫ r in t..b, ((A r).adjoint (p r) - g r) := by
        have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hApg_int
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (by rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2))
          (hi.mono_set (by
            rw [uIcc_of_le ht.2, uIcc_of_le hab]; exact Icc_subset_Icc_left ht.1))).symm
      have hsub2 : ∫ r in Ioc s b, η r ∂μ =
          (∫ r in Ioc s t, η r ∂μ) + ∫ r in Ioc t b, η r ∂μ := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h2_int
          (hη_int.mono_set (Ioc_subset_Ioc_left ht.1)), Ioc_union_Ioc_eq_Ioc hst ht.2]
      rw [hsub1, hsub2, intervalIntegral.integral_of_le hst]; abel
    have hV_diff : V t - V s =
        (∫ r in Ioc s t, ‖(A r).adjoint (p r) - g r‖) + ∫ r in Ioc s t, ‖η r‖ ∂μ := by
      have ha1 : ∫ r in Ioc a t, ‖(A r).adjoint (p r) - g r‖ =
          (∫ r in Ioc a s, ‖(A r).adjoint (p r) - g r‖) +
          ∫ r in Ioc s t, ‖(A r).adjoint (p r) - g r‖ := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hApg_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))).norm
          h1_int.norm, Ioc_union_Ioc_eq_Ioc hs.1 hst]
      have ha2 : ∫ r in Ioc a t, ‖η r‖ ∂μ =
          (∫ r in Ioc a s, ‖η r‖ ∂μ) + ∫ r in Ioc s t, ‖η r‖ ∂μ := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hη_int.mono_set (Ioc_subset_Ioc_right hs.2)).norm h2_int.norm,
          Ioc_union_Ioc_eq_Ioc hs.1 hst]
      dsimp only [V]; rw [ha1, ha2]; ring
    rw [hdiff, hV_diff]
    calc ‖-(∫ r in Ioc s t, ((A r).adjoint (p r) - g r)) + ∫ r in Ioc s t, η r ∂μ‖
        ≤ ‖∫ r in Ioc s t, ((A r).adjoint (p r) - g r)‖ + ‖∫ r in Ioc s t, η r ∂μ‖ := by
          simpa [norm_neg] using norm_add_le (-(∫ r in Ioc s t, ((A r).adjoint (p r) - g r))) _
      _ ≤ (∫ r in Ioc s t, ‖(A r).adjoint (p r) - g r‖) + ∫ r in Ioc s t, ‖η r‖ ∂μ :=
          add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := V b)) ?_
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hmono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (p (u (i + 1))) (p (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (V (u (i + 1)) - V (u i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (hstep_le (hu_mem i) (hu_mem (i + 1))
          (hmono (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (V (u (i + 1)) - V (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact (norm_nonneg _).trans (hstep_le (hu_mem i) (hu_mem (i + 1)) (hmono (Nat.le_succ i)))
    _ = ENNReal.ofReal (V (u n) - V (u 0)) := by rw [Finset.sum_range_sub (fun i ↦ V (u i)) n]
    _ ≤ ENNReal.ofReal (V b) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hV0 : 0 ≤ V (u 0) :=
          add_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
        have hVub : V (u n) ≤ V b := by
          have := (norm_nonneg _).trans (hstep_le (hu_mem n) ⟨hab, le_rfl⟩ (hu_mem n).2)
          linarith
        linarith

/-- **13.15 Exact Lebesgue–Stieltjes–Fubini duality** between any linearized AC trajectory
`z(t) = z_a + ∫_a^t (A(s) z(s) + w(s)) ds` and any backward `BV` measure adjoint costate `p`
solving `IsMeasureAdjointCostate A g p_b μ η a b p`. -/
@[main_result, folklore]
theorem measure_adjoint_duality
    {a b : ℝ} {A : ℝ → H →L[ℝ] H} {g w : ℝ → H} {p_b : H} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Ioc a b))] {η : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hg : IntegrableOn g (Icc a b)) (hw : IntegrableOn w (Icc a b))
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc a b)))
    {Mη : ℝ} (hη_b : ∀ᵐ s ∂μ.restrict (Ioc a b), ‖η s‖ ≤ Mη)
    {p z : ℝ → H} (hp : IsMeasureAdjointCostate A g p_b μ η a b p)
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_eq : ∀ t ∈ Icc a b, z t = z a + ∫ s in a..t, (A s (z s) + w s)) :
    ∫ t in a..b, ⟪p t, w t⟫_ℝ =
      ⟪p_b, z b⟫_ℝ - ⟪p a, z a⟫_ℝ - (∫ t in a..b, ⟪g t, z t⟫_ℝ) -
        ∫ s in Ioc a b, ⟪η s, z s⟫_ℝ ∂μ := by
  obtain ⟨Mp, hMp⟩ := hp.2.2.1
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hη_int : IntegrableOn η (Ioc a b) μ := Integrable.of_bound hη_m Mη hη_b
  let dz : ℝ → H := fun s ↦ A s (z s) + w s
  have hdz_int : IntegrableOn dz (Icc a b) := by
    refine (((hAnorm.mul_const (max Mz 0)).mono'
      (aestronglyMeasurable_clm_app hA (hz_cont.aestronglyMeasurable measurableSet_Icc)) ?_).add hw)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hMz s hs).trans (le_max_left _ _)) (norm_nonneg _))
  let h_pg : ℝ → H := fun s ↦ (A s).adjoint (p s) - g s
  have hpg_int : IntegrableOn h_pg (Icc a b) := by
    refine (((hAnorm.mul_const (max Mp 0)).mono'
      (aestronglyMeasurable_clm_app
        (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA) hp.1)
      ?_).sub hg)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖(A s).adjoint (p s)‖
        ≤ ‖(A s).adjoint‖ * ‖p s‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A s‖ * ‖p s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A s‖ * max Mp 0 :=
          mul_le_mul_of_nonneg_left ((hMp s hs).trans (le_max_left _ _)) (norm_nonneg _)
  -- Fubini 1: `∫_a^b ⟪∫_t^b h_pg, dz t⟫ dt = ∫_a^b ⟪h_pg s, z s - z a⟫ ds`.
  have hfub1 : ∫ t in Ioc a b, ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ =
      ∫ s in Ioc a b, ⟪h_pg s, z s - z a⟫_ℝ := by
    let F1 : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then ⟪h_pg q.2, dz q.1⟫_ℝ else 0
    have hF1_int : Integrable F1
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have hprod_int : Integrable (fun q : ℝ × ℝ ↦ ‖h_pg q.2‖ * ‖dz q.1‖)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        (hdz_int.mono_set Ioc_subset_Icc_self).norm.mul_prod
          (hpg_int.mono_set Ioc_subset_Icc_self).norm |>.congr (Eventually.of_forall fun q ↦ by
            simp [mul_comm])
      refine hprod_int.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · exact (aestronglyMeasurable_inner_app
          (hpg_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_snd
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_fst).indicator
          (measurableSet_lt measurable_fst measurable_snd) |>.congr
          (Eventually.of_forall fun q ↦ by simp [F1, Set.indicator])
      · by_cases hlt : q.1 < q.2
        · simpa [F1, hlt] using abs_real_inner_le_norm (h_pg q.2) (dz q.1)
        · simp [F1, hlt, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    have hL : ∫ t in Ioc a b, ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ =
        ∫ t in Ioc a b, ∫ s in Ioc a b, F1 (t, s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [intervalIntegral.integral_of_le ht.2, ← inner_integral_left_eq
        (hpg_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl)))]
      have hind : (fun s ↦ F1 (t, s)) =ᵐ[volume.restrict (Ioc a b)]
          (Ioc t b).indicator (fun s ↦ ⟪h_pg s, dz t⟫_ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hst : t < s
        · simp [F1, hst, indicator_of_mem (show s ∈ Ioc t b from ⟨hst, hs.2⟩)]
        · simp [F1, hst]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc,
        max_eq_left ht.1.le, min_self]
    have hR : ∫ s in Ioc a b, ∫ t in Ioc a b, F1 (t, s) =
        ∫ s in Ioc a b, ⟪h_pg s, z s - z a⟫_ℝ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hind : (fun t ↦ F1 (t, s)) =ᵐ[volume.restrict (Ioc a b)]
          (Ioo a s).indicator (fun t ↦ ⟪h_pg s, dz t⟫_ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t < s
        · simp [F1, hts, indicator_of_mem (show t ∈ Ioo a s from ⟨ht.1, hts⟩)]
        · simp [F1, hts]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioc_eq hs.2,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        integral_inner (hdz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))),
        ← intervalIntegral.integral_of_le hs.1.le,
        show z s - z a = ∫ t in a..s, dz t by rw [hz_eq s (Ioc_subset_Icc_self hs)]; abel]
    rw [hL, MeasureTheory.integral_integral_swap hF1_int, hR]
  -- Fubini 2: `∫_a^b ⟪∫_{(t,b]} η dμ, dz t⟫ dt = ∫_{(a,b]} ⟪η s, z s - z a⟫ dμ`.
  have hfub2 : ∫ t in Ioc a b, ⟪∫ s in Ioc t b, η s ∂μ, dz t⟫_ℝ =
      ∫ s in Ioc a b, ⟪η s, z s - z a⟫_ℝ ∂μ := by
    let F2 : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then ⟪η q.2, dz q.1⟫_ℝ else 0
    have hF2_int : Integrable F2 ((volume.restrict (Ioc a b)).prod (μ.restrict (Ioc a b))) := by
      have hprod_int : Integrable (fun q : ℝ × ℝ ↦ ‖η q.2‖ * ‖dz q.1‖)
          ((volume.restrict (Ioc a b)).prod (μ.restrict (Ioc a b))) :=
        (hdz_int.mono_set Ioc_subset_Icc_self).norm.mul_prod hη_int.norm
          |>.congr (Eventually.of_forall fun q ↦ by simp [mul_comm])
      refine hprod_int.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · exact (aestronglyMeasurable_inner_app hη_m.comp_snd
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_fst).indicator
          (measurableSet_lt measurable_fst measurable_snd) |>.congr
          (Eventually.of_forall fun q ↦ by simp [F2, Set.indicator])
      · by_cases hlt : q.1 < q.2
        · simpa [F2, hlt] using abs_real_inner_le_norm (η q.2) (dz q.1)
        · simp [F2, hlt, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    have hL : ∫ t in Ioc a b, ⟪∫ s in Ioc t b, η s ∂μ, dz t⟫_ℝ =
        ∫ t in Ioc a b, ∫ s in Ioc a b, F2 (t, s) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [← inner_integral_left_eq (hη_int.mono_set (Ioc_subset_Ioc_left ht.1.le))]
      have hind : (fun s ↦ F2 (t, s)) =ᵐ[μ.restrict (Ioc a b)]
          (Ioc t b).indicator (fun s ↦ ⟪η s, dz t⟫_ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hst : t < s
        · simp [F2, hst, indicator_of_mem (show s ∈ Ioc t b from ⟨hst, hs.2⟩)]
        · simp [F2, hst]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc,
        max_eq_left ht.1.le, min_self]
    have hR : ∫ s in Ioc a b, (∫ t in Ioc a b, F2 (t, s)) ∂μ =
        ∫ s in Ioc a b, ⟪η s, z s - z a⟫_ℝ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hind : (fun t ↦ F2 (t, s)) =ᵐ[volume.restrict (Ioc a b)]
          (Ioo a s).indicator (fun t ↦ ⟪η s, dz t⟫_ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t < s
        · simp [F2, hts, indicator_of_mem (show t ∈ Ioo a s from ⟨ht.1, hts⟩)]
        · simp [F2, hts]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioc_eq hs.2,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        integral_inner (hdz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))),
        ← intervalIntegral.integral_of_le hs.1.le,
        show z s - z a = ∫ t in a..s, dz t by rw [hz_eq s (Ioc_subset_Icc_self hs)]; abel]
    rw [hL, MeasureTheory.integral_integral_swap hF2_int, hR]
  -- Combine `∫ ⟪p, dz⟫ = ∫ ⟪p, A z⟫ + ∫ ⟪p, w⟫` with Fubini 1 & 2.
  have hp_dz_int : IntegrableOn (fun t ↦ ⟪p t, dz t⟫_ℝ) (Ioc a b) :=
    ((hdz_int.mono_set Ioc_subset_Icc_self).norm.const_mul (max Mp 0)).mono'
      (aestronglyMeasurable_inner_app (hp.1.mono_set Ioc_subset_Icc_self)
        (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hp_Az_int : IntegrableOn (fun t ↦ ⟪p t, A t (z t)⟫_ℝ) (Ioc a b) :=
    (((hAnorm.mono_set Ioc_subset_Icc_self).mul_const (max Mp 0 * max Mz 0))).mono'
      (aestronglyMeasurable_inner_app (hp.1.mono_set Ioc_subset_Icc_self)
        (aestronglyMeasurable_clm_app (hA.mono_set Ioc_subset_Icc_self)
          ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htI := Ioc_subset_Icc_self ht
          calc |⟪p t, A t (z t)⟫_ℝ| ≤ ‖p t‖ * ‖A t (z t)‖ := abs_real_inner_le_norm _ _
            _ ≤ max Mp 0 * (‖A t‖ * max Mz 0) :=
                mul_le_mul ((hMp t htI).trans (le_max_left _ _))
                  ((ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_left ((hMz t htI).trans (le_max_left _ _))
                      (norm_nonneg _))) (norm_nonneg _) (le_max_right _ _)
            _ = ‖A t‖ * (max Mp 0 * max Mz 0) := by ring)
  have hp_w_int : IntegrableOn (fun t ↦ ⟪p t, w t⟫_ℝ) (Ioc a b) :=
    ((hw.mono_set Ioc_subset_Icc_self).norm.const_mul (max Mp 0)).mono'
      (aestronglyMeasurable_inner_app (hp.1.mono_set Ioc_subset_Icc_self)
        (hw.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hsplit_lhs : ∫ t in Ioc a b, ⟪p t, dz t⟫_ℝ =
      (∫ t in Ioc a b, ⟪p t, A t (z t)⟫_ℝ) + ∫ t in Ioc a b, ⟪p t, w t⟫_ℝ := by
    rw [← integral_add hp_Az_int hp_w_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ inner_add_right _ _ _
  have hterm0 : ∫ t in Ioc a b, ⟪p_b, dz t⟫_ℝ = ⟪p_b, z b - z a⟫_ℝ := by
    rw [integral_inner (hdz_int.mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le hab,
      show z b - z a = ∫ t in a..b, dz t by rw [hz_eq b ⟨hab, le_rfl⟩]; abel]
  have hp_expand : ∫ t in Ioc a b, ⟪p t, dz t⟫_ℝ =
      ⟪p_b, z b - z a⟫_ℝ + (∫ s in Ioc a b, ⟪h_pg s, z s - z a⟫_ℝ) -
        ∫ s in Ioc a b, ⟪η s, z s - z a⟫_ℝ ∂μ := by
    have h0i : IntegrableOn (fun t ↦ ⟪p_b, dz t⟫_ℝ) (Ioc a b) :=
      ((hdz_int.mono_set Ioc_subset_Icc_self).norm.const_mul ‖p_b‖).mono'
        (aestronglyMeasurable_inner_app aestronglyMeasurable_const
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ abs_real_inner_le_norm _ _)
    have h1i : IntegrableOn (fun t ↦ ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ) (Ioc a b) :=
      ((hdz_int.mono_set Ioc_subset_Icc_self).norm.const_mul (∫ s in Icc a b, ‖h_pg s‖)).mono'
        (aestronglyMeasurable_inner_app
          (((continuousOn_integral_tail hab hpg_int).aestronglyMeasurable
            measurableSet_Icc).mono_set Ioc_subset_Icc_self)
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              refine (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
              rw [intervalIntegral.integral_of_le ht.2]
              exact (norm_integral_le_integral_norm _).trans
                (setIntegral_mono_set hpg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (Eventually.of_forall
                    (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl)))))
    have hcongr_p : ∫ t in Ioc a b, ⟪p t, dz t⟫_ℝ =
        ∫ t in Ioc a b, ((⟪p_b, dz t⟫_ℝ + ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ) -
          ⟪∫ s in Ioc t b, η s ∂μ, dz t⟫_ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hp.2.2.2 t (Ioc_subset_Icc_self ht), inner_sub_left, inner_add_left]
    have h2i' : IntegrableOn (fun t ↦ ⟪∫ s in Ioc t b, η s ∂μ, dz t⟫_ℝ) (Ioc a b) := by
      have heq_f : ∀ t ∈ Ioc a b, ⟪∫ s in Ioc t b, η s ∂μ, dz t⟫_ℝ =
          (⟪p_b, dz t⟫_ℝ + ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ) - ⟪p t, dz t⟫_ℝ := fun t ht ↦ by
        rw [hp.2.2.2 t (Ioc_subset_Icc_self ht), inner_sub_left, inner_add_left]; ring
      exact ((h0i.add h1i).sub hp_dz_int).congr_fun (fun t ht ↦ (heq_f t ht).symm) measurableSet_Ioc
    rw [hcongr_p, integral_sub (f := fun t ↦ ⟪p_b, dz t⟫_ℝ + ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ)
      (g := fun t ↦ ⟪∫ s in Ioc t b, η s ∂μ, dz t⟫_ℝ) (h0i.add h1i) h2i',
      integral_add (f := fun t ↦ ⟪p_b, dz t⟫_ℝ)
        (g := fun t ↦ ⟪∫ s in t..b, h_pg s, dz t⟫_ℝ) h0i h1i, hterm0, hfub1, hfub2]
  have hpg_split : ∫ s in Ioc a b, ⟪h_pg s, z s - z a⟫_ℝ =
      (∫ s in Ioc a b, ⟪p s, A s (z s)⟫_ℝ) - (∫ s in Ioc a b, ⟪g s, z s⟫_ℝ) -
        ⟪∫ s in a..b, h_pg s, z a⟫_ℝ := by
    have hsub1 : ∫ s in Ioc a b, ⟪h_pg s, z s - z a⟫_ℝ =
        (∫ s in Ioc a b, ⟪h_pg s, z s⟫_ℝ) - ∫ s in Ioc a b, ⟪h_pg s, z a⟫_ℝ := by
      rw [← integral_sub
        ((hpg_int.mono_set Ioc_subset_Icc_self).norm.mul_const (max Mz 0) |>.mono'
          (aestronglyMeasurable_inner_app
            (hpg_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
            ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left
                  ((hMz s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
                  (norm_nonneg _))))
        ((hpg_int.mono_set Ioc_subset_Icc_self).norm.mul_const ‖z a‖ |>.mono'
          (aestronglyMeasurable_inner_app
            (hpg_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
            aestronglyMeasurable_const)
          (Eventually.of_forall fun s ↦ abs_real_inner_le_norm _ _))]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ inner_sub_right _ _ _
    have hsub2 : ∫ s in Ioc a b, ⟪h_pg s, z s⟫_ℝ =
        (∫ s in Ioc a b, ⟪p s, A s (z s)⟫_ℝ) - ∫ s in Ioc a b, ⟪g s, z s⟫_ℝ := by
      rw [← integral_sub hp_Az_int
        ((hg.mono_set Ioc_subset_Icc_self).norm.mul_const (max Mz 0) |>.mono'
          (aestronglyMeasurable_inner_app (hg.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
            ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left
                  ((hMz s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
                  (norm_nonneg _))))]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [h_pg]
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
    have hsub3 : ∫ s in Ioc a b, ⟪h_pg s, z a⟫_ℝ = ⟪∫ s in a..b, h_pg s, z a⟫_ℝ := by
      rw [intervalIntegral.integral_of_le hab,
        inner_integral_left_eq (hpg_int.mono_set Ioc_subset_Icc_self)]
    rw [hsub1, hsub2, hsub3]
  have hη_split : ∫ s in Ioc a b, ⟪η s, z s - z a⟫_ℝ ∂μ =
      (∫ s in Ioc a b, ⟪η s, z s⟫_ℝ ∂μ) - ⟪∫ s in Ioc a b, η s ∂μ, z a⟫_ℝ := by
    have hi_z : IntegrableOn (fun s ↦ ⟪η s, z s⟫_ℝ) (Ioc a b) μ :=
      (hη_int.norm.mul_const (max Mz 0)).mono'
        (aestronglyMeasurable_inner_app hη_m
          ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ((hMz s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
                (norm_nonneg _)))
    have hi_a : IntegrableOn (fun s ↦ ⟪η s, z a⟫_ℝ) (Ioc a b) μ :=
      (hη_int.norm.mul_const ‖z a‖).mono'
        (aestronglyMeasurable_inner_app hη_m aestronglyMeasurable_const)
        (Eventually.of_forall fun s ↦ abs_real_inner_le_norm _ _)
    rw [← inner_integral_left_eq hη_int, ← integral_sub hi_z hi_a]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ inner_sub_right _ _ _
  have hpa : ⟪p a, z a⟫_ℝ = ⟪p_b, z a⟫_ℝ + ⟪∫ s in a..b, h_pg s, z a⟫_ℝ -
      ⟪∫ s in Ioc a b, η s ∂μ, z a⟫_ℝ := by
    rw [hp.2.2.2 a ⟨le_rfl, hab⟩, inner_sub_left, inner_add_left]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  rw [hpg_split, hη_split, inner_sub_right] at hp_expand
  linarith [hsplit_lhs, hp_expand, hpa]

end MeasureAdjointCostate

end OptimizationDynamics.OptimalControl.MeasureAdjoint
