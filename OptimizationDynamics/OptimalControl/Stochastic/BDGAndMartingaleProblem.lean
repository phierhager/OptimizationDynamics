/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Martingale.DoobL2
public import OptimizationDynamics.Probability.ItoFormula
public import OptimizationDynamics.Probability.WienerItoProcess
public import Mathlib.Probability.Distributions.Gaussian.Real
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Doob `Lᵖ` Maximal Inequality, BDG Inequalities, and Stroock–Varadhan Martingale Problem

Formalizes three pillars of continuous-time martingale and diffusion theory
([karatzasshreve1991], Sections 1.3, 3.3, and 5.4; Revuz–Yor Chapters II, IV, and VII):

1. **Doob's `Lᵖ` maximal inequality (`1 < p < ∞`)** for nonnegative discrete-time submartingales
   `doob_lp_finite` and martingales `doob_lp_martingale_finite`, proved by truncating
   `min M_n R`, integrating Doob's weak-type maximal inequality `maximal_ineq` against
   `p λ^{p-2} dλ` via Tonelli's theorem, applying Hölder's inequality, and passing `R → ∞`
   by monotone convergence.
2. **Burkholder–Davis–Gundy (BDG) upper moment inequalities:**
   - Discrete-time `p = 2`: exact orthogonality isometry `bdg_discrete_p2_isometry` and sharp
     constant `C₂ = 4` bound `bdg_discrete_p2`.
   - Discrete-time `p = 4`: explicit rational constant bound `bdg_discrete_p4` via fourth-power
     martingale expansion, AM–GM, Cauchy–Schwarz, and `doob_lp_finite` at `p = 4`.
   - Higher even orders `p = 2m` (`m ≥ 1`): exact closed-form Hölder–Doob reduction
     `bdg_even_moment_of_ito_bound`.
   - Continuous-time `p = 2`: `bdg_continuous_p2` for the Wiener Itô integral
     `wienerItoIntegralProcess` (`C₂ = 4`).
3. **Stroock–Varadhan martingale problem and constant-coefficient uniqueness:**
   - `IsC2Bounded` and `IsMartingaleProblemSolution`.
   - `wiener_ito_solves_martingale_problem`: every `wienerItoProcess` satisfies the
     compensated
     zero-mean martingale-problem identity for every `C²_b` test function
     (via `wiener_ito_formula`).
   - `martingale_problem_const_coeff_charFun`: test functions `cos(ξ x)` and `sin(ξ x)` pin down
     `E[exp(i ξ X_t)] = exp(i ξ (x₀ + b t) - ½ ξ² σ² t)`.
   - `martingale_problem_const_coeff_law_unique`: `Measure.ext_of_charFun` uniquely identifies
     the marginal law of `X_t` as `gaussianReal (x₀ + b t) ⟨σ² * t, _⟩`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.BDGAndMartingaleProblem

/-! ### 1. Doob's `Lᵖ` maximal inequality (`1 < p < ∞`) -/

/-- Exact layer-cake integral identity for `x ≥ 0` and `p > 1`:
`∫⁻ λ in Ioi 0, ofReal (p * λ^(p-1)) * 1_{λ ≤ x} dλ = ofReal (x^p)`. -/
private lemma lintegral_layer_cake_rpow {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * if t ≤ x then 1 else 0) =
      ENNReal.ofReal (x ^ p) := by
  have hp0 : 0 < p := by linarith
  have hrew : (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - 1) * if t ≤ x then 1 else 0)) =
      (Set.Iic x).indicator (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - 1))) := by
    ext t; by_cases h : t ≤ x <;> simp [h]
  rw [hrew, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi]
  by_cases hx0 : x = 0
  · subst hx0; simp [Real.zero_rpow hp0.ne']
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hcont : ContinuousOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.Icc 0 x) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    have hint : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.Ioc 0 x) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hval : ∫ t in Set.Ioc (0 : ℝ) x, p * t ^ (p - 1) = x ^ p := by
      rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul]
      have h1 := integral_rpow (a := (0 : ℝ)) (b := x) (r := p - 1) (Or.inl (by linarith))
      rw [h1]
      have hpeq : p - 1 + 1 = p := by ring
      rw [hpeq, Real.zero_rpow hp0.ne', sub_zero]
      field_simp [hp0.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mul_nonneg hp0.le (Real.rpow_nonneg ht.1.le _)),
      hval]

/-- Exact truncated Doob weak-type → `Lᵖ` identity:
for `M ≥ 0`, `f ≥ 0`, `p > 1`, `R > 0`, and weak-type bound
`∀ λ > 0, lam * μ.real {λ ≤ M} ≤ ∫_{λ ≤ M} f`:
`∫ (min M R)^p ≤ (p / (p - 1)) * ∫ f * (min M R)^(p - 1)`. -/
lemma lp_trunc_le_of_weak_type {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M f : Ω → ℝ} {p R : ℝ}
    (hp : 1 < p) (hR : 0 < R)
    (hM_meas : Measurable M) (hf_int : Integrable f μ)
    (hM_nn : ∀ ω, 0 ≤ M ω) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hweak : ∀ t : ℝ, 0 < t →
      t * μ.real {ω | t ≤ M ω} ≤ ∫ ω in {ω | t ≤ M ω}, f ω ∂μ) :
    ∫ ω, (min (M ω) R) ^ p ∂μ ≤
      (p / (p - 1)) * ∫ ω, f ω * (min (M ω) R) ^ (p - 1) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  let MR : Ω → ℝ := fun ω ↦ min (M ω) R
  have hMR_nn : ∀ ω, 0 ≤ MR ω := fun ω ↦ le_min (hM_nn ω) hR.le
  have hMR_le : ∀ ω, MR ω ≤ R := fun ω ↦ min_le_right _ _
  have hMR_meas : Measurable MR := hM_meas.min measurable_const
  have hlhs_int : Integrable (fun ω ↦ (MR ω) ^ p) μ :=
    Integrable.of_bound
      ((hMR_meas.pow_const p).aestronglyMeasurable) (R ^ p)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hMR_nn ω) p)]
        exact Real.rpow_le_rpow (hMR_nn ω) (hMR_le ω) hp0.le)
  have hrhs_int : Integrable (fun ω ↦ f ω * (MR ω) ^ (p - 1)) μ :=
    (hf_int.mul_const (R ^ (p - 1))).mono'
      (hf_int.aestronglyMeasurable.mul (hMR_meas.pow_const (p - 1)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (hf_nn ω) (Real.rpow_nonneg (hMR_nn ω) _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hMR_nn ω) (hMR_le ω) hpm1.le) (hf_nn ω))
  have hlhs_eq : ∫⁻ ω, ENNReal.ofReal ((MR ω) ^ p) ∂μ =
      ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | t ≤ M ω} := by
    have hstep1 : ∀ ω, ENNReal.ofReal ((MR ω) ^ p) =
        ∫⁻ t in Set.Ioc (0 : ℝ) R,
          ENNReal.ofReal (p * t ^ (p - 1)) *
            (if t ≤ M ω then (1 : ℝ≥0∞) else 0) := fun ω ↦ by
      have h1 := lintegral_layer_cake_rpow hp (hMR_nn ω)
      rw [← h1]
      have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 R ∪ Set.Ioi R :=
        (Set.Ioc_union_Ioi_eq_Ioi hR.le).symm
      rw [hsplit, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi_same)]
      have htail : ∫⁻ t in Set.Ioi R,
          ENNReal.ofReal (p * t ^ (p - 1) * if t ≤ MR ω then 1 else 0) = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
        have hnot : ¬ t ≤ MR ω := not_le.mpr (lt_of_le_of_lt (hMR_le ω) ht)
        simp [hnot]
      rw [htail, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hiff : t ≤ MR ω ↔ t ≤ M ω := ⟨fun h ↦ h.trans (min_le_left _ _),
        fun h ↦ le_min h ht.2⟩
      by_cases htm : t ≤ M ω <;> simp [hiff, htm]
    simp_rw [hstep1]
    have hmeas_prod : Measurable (fun p' : Ω × ℝ ↦
        ENNReal.ofReal (p * p'.2 ^ (p - 1)) *
          (if p'.2 ≤ M p'.1 then (1 : ℝ≥0∞) else 0)) := by
      refine Measurable.mul ?_ ?_
      · exact ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_snd.pow_const (p - 1)))
      · exact Measurable.ite (measurableSet_le measurable_snd (hM_meas.comp measurable_fst))
          measurable_const measurable_const
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_le measurable_const hM_meas)
      measurable_const measurable_const)]
    congr 1
    have hrew : (fun ω : Ω ↦ if t ≤ M ω then (1 : ℝ≥0∞) else 0) =
        {ω | t ≤ M ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; by_cases h : t ≤ M ω <;> simp [h]
    rw [hrew, lintegral_indicator (measurableSet_le measurable_const hM_meas),
      setLIntegral_one]
  have hrhs_eq : ENNReal.ofReal ((p / (p - 1)) * ∫ ω, f ω * (MR ω) ^ (p - 1) ∂μ) =
      ∫⁻ t in Set.Ioc (0 : ℝ) R,
        ENNReal.ofReal (p * t ^ (p - 2)) * ∫⁻ ω in {ω | t ≤ M ω}, ENNReal.ofReal (f ω) ∂μ := by
    have h1 : ∀ ω, ENNReal.ofReal (p / (p - 1) * (f ω * (MR ω) ^ (p - 1))) =
        ∫⁻ t in Set.Ioc (0 : ℝ) R,
          ENNReal.ofReal (p * t ^ (p - 2)) *
            ((if t ≤ M ω then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f ω)) := fun ω ↦ by
      have hfactor : ENNReal.ofReal (p / (p - 1) * (f ω * (MR ω) ^ (p - 1))) =
          ENNReal.ofReal (f ω) *
            ENNReal.ofReal (p / (p - 1) * (MR ω) ^ (p - 1)) := by
        rw [← ENNReal.ofReal_mul (hf_nn ω)]; congr 1; ring
      rw [hfactor]
      have hsub : ∫⁻ t in Set.Ioc (0 : ℝ) R,
          ENNReal.ofReal (p * t ^ (p - 2)) *
            ((if t ≤ M ω then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f ω)) =
          ENNReal.ofReal (f ω) *
            ∫⁻ t in Set.Ioc (0 : ℝ) (MR ω), ENNReal.ofReal (p * t ^ (p - 2)) := by
        have hrew : (fun t : ℝ ↦
            ENNReal.ofReal (p * t ^ (p - 2)) *
              ((if t ≤ M ω then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f ω))) =
            fun t : ℝ ↦ ENNReal.ofReal (f ω) *
              ((Set.Iic (M ω)).indicator (fun s : ℝ ↦ ENNReal.ofReal (p * s ^ (p - 2))) t) := by
          ext t; by_cases h : t ≤ M ω <;> simp [h, mul_comm]
        have hmi : Measurable ((Set.Iic (M ω)).indicator
            (fun s : ℝ ↦ ENNReal.ofReal (p * s ^ (p - 2)))) :=
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_id.pow_const (p - 2)))).indicator measurableSet_Iic
        rw [hrew, lintegral_const_mul _ hmi]
        congr 1
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have hset : Set.Iic (M ω) ∩ Set.Ioc (0 : ℝ) R = Set.Ioc (0 : ℝ) (MR ω) := by
          ext t; simp [MR, and_left_comm, and_comm, and_assoc]
        rw [hset]
      rw [hsub]; congr 1
      by_cases hm0 : MR ω = 0
      · simp [hm0, Real.zero_rpow hpm1.ne']
      · have hmpos : 0 < MR ω := lt_of_le_of_ne (hMR_nn ω) (Ne.symm hm0)
        have hival : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 2)) volume 0 (MR ω) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2)).const_mul p
        have hint : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 2)) (Set.Ioc 0 (MR ω)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hmpos.le).mp hival
        have hval : ∫ t in Set.Ioc (0 : ℝ) (MR ω), p * t ^ (p - 2) =
            p / (p - 1) * (MR ω) ^ (p - 1) := by
          rw [← intervalIntegral.integral_of_le hmpos.le, intervalIntegral.integral_const_mul,
            integral_rpow (a := (0 : ℝ)) (b := MR ω) (r := p - 2) (Or.inl (by linarith))]
          have heq : p - 2 + 1 = p - 1 := by ring
          rw [heq, Real.zero_rpow hpm1.ne', sub_zero]; ring
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
            mul_nonneg hp0.le (Real.rpow_nonneg ht.1.le _)), hval]
    have hmul_int : Integrable (fun ω ↦ p / (p - 1) * (f ω * (MR ω) ^ (p - 1))) μ :=
      hrhs_int.const_mul (p / (p - 1))
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hmul_int
      (ae_of_all _ fun ω ↦ mul_nonneg (div_nonneg hp0.le hpm1.le)
        (mul_nonneg (hf_nn ω) (Real.rpow_nonneg (hMR_nn ω) _)))]
    simp_rw [h1]
    have hmeas_p : AEMeasurable (fun p' : Ω × ℝ ↦
        ENNReal.ofReal (p * p'.2 ^ (p - 2)) *
          ((if p'.2 ≤ M p'.1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f p'.1)))
        (μ.prod (volume.restrict (Set.Ioc 0 R))) := by
      refine AEMeasurable.mul ?_ (AEMeasurable.mul ?_ ?_)
      · exact (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_snd.pow_const (p - 2)))).aemeasurable
      · exact (Measurable.ite (measurableSet_le measurable_snd (hM_meas.comp measurable_fst))
          measurable_const measurable_const).aemeasurable
      · exact (hf_int.aestronglyMeasurable.aemeasurable.comp_fst).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas_p]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hmf : AEMeasurable
        (fun ω ↦ (if t ≤ M ω then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f ω)) μ :=
      ((Measurable.ite (measurableSet_le measurable_const hM_meas)
        measurable_const measurable_const).aemeasurable).mul
        hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [lintegral_const_mul'' _ hmf]
    congr 1
    have hrew : (fun ω : Ω ↦ (if t ≤ M ω then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f ω)) =
        {ω | t ≤ M ω}.indicator (fun ω ↦ ENNReal.ofReal (f ω)) := by
      ext ω; by_cases h : t ≤ M ω <;> simp [h]
    rw [hrew, lintegral_indicator (measurableSet_le measurable_const hM_meas)]
  have hle_enn : ∫⁻ ω, ENNReal.ofReal ((MR ω) ^ p) ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) * ∫ ω, f ω * (MR ω) ^ (p - 1) ∂μ) := by
    rw [hlhs_eq, hrhs_eq]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have hw := hweak t ht.1
    have hfac : ENNReal.ofReal (p * t ^ (p - 1)) =
        ENNReal.ofReal (p * t ^ (p - 2)) * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hp0.le (Real.rpow_nonneg ht.1.le _))]
      congr 1
      calc p * t ^ (p - 1) = p * (t ^ (p - 2) * t ^ (1 : ℝ)) := by
              rw [← Real.rpow_add ht.1]; congr 2; ring
        _ = p * t ^ (p - 2) * t := by rw [Real.rpow_one]; ring
    rw [hfac, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hlhs_t : ENNReal.ofReal t * μ {ω | t ≤ M ω} =
        ENNReal.ofReal (t * μ.real {ω | t ≤ M ω}) := by
      rw [ENNReal.ofReal_mul ht.1.le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hrhs_t : ∫⁻ ω in {ω | t ≤ M ω}, ENNReal.ofReal (f ω) ∂μ =
        ENNReal.ofReal (∫ ω in {ω | t ≤ M ω}, f ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hf_int.restrict (ae_of_all _ hf_nn)).symm
    rw [hlhs_t, hrhs_t]
    exact ENNReal.ofReal_le_ofReal hw
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hMR_nn ω) p)] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hp0.le hpm1.le)
    (integral_nonneg fun ω ↦ mul_nonneg (hf_nn ω) (Real.rpow_nonneg (hMR_nn ω) _)))).mp hle_enn

/-- **Doob's `Lᵖ` maximal inequality (`1 < p < ∞`)** for finite-horizon nonnegative
submartingales ([karatzasshreve1991], Theorem 1.3.8(iv)):
`∫ (sup_{k ≤ n} f_k)^p ≤ (p / (p - 1))^p * ∫ (f_n)^p`.
Adapted; differs from [karatzasshreve1991] in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 1.3.8(iv) (Doob's Lᵖ maximal inequality)" (relation := adapted)]
theorem doob_lp_finite {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 < p) (hsub : Submartingale f ℱ μ) (hnn : ∀ k ω, 0 ≤ f k ω)
    (hmeas : ∀ k, Measurable (f k))
    (n : ℕ) (hfp : Integrable (fun ω ↦ (f n ω) ^ p) μ) :
    let M : Ω → ℝ := fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ f k ω
    Integrable (fun ω ↦ (M ω) ^ p) μ ∧
      ∫ ω, (M ω) ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, (f n ω) ^ p ∂μ := by
  intro M
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hM_meas : Measurable M :=
    by
    have h := Finset.measurable_sup' (s := Finset.range (n + 1)) (f := fun k ω ↦ f k ω)
      Finset.nonempty_range_add_one fun k _ ↦ hmeas k
    have heq : M = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ω ↦ f k ω) := by
      ext ω; exact (Finset.sup'_apply Finset.nonempty_range_add_one (fun k ω ↦ f k ω) ω).symm
    exact heq.symm ▸ h
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦
    le_trans (hnn 0 ω) (Finset.le_sup' (fun k ↦ f k ω) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hweak : ∀ t : ℝ, 0 < t →
      t * μ.real {ω | t ≤ M ω} ≤ ∫ ω in {ω | t ≤ M ω}, f n ω ∂μ := fun t ht ↦ by
    have h1 := maximal_ineq hsub (fun k ω ↦ hnn k ω) (ε := ⟨t, ht.le⟩) n
    have h2 : ENNReal.ofReal (t * μ.real {ω | t ≤ M ω}) ≤
        ENNReal.ofReal (∫ ω in {ω | t ≤ M ω}, f n ω ∂μ) := by
      have hl : ENNReal.ofReal (t * μ.real {ω | t ≤ M ω}) =
          ((NNReal.mk t ht.le : ℝ≥0) : ℝ≥0∞) * μ {ω | t ≤ M ω} := by
        rw [ENNReal.ofReal_mul ht.le, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
        congr 1; exact ENNReal.ofReal_eq_coe_nnreal ht.le
      rw [hl]
      change ((NNReal.mk t ht.le : ℝ≥0) : ℝ≥0∞) *
          μ {ω | ((NNReal.mk t ht.le : ℝ≥0) : ℝ) ≤
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ f k ω} ≤
        ENNReal.ofReal (∫ ω in
          {ω | ((NNReal.mk t ht.le : ℝ≥0) : ℝ) ≤
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ f k ω},
          f n ω ∂μ)
      exact h1
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg
      (measurableSet_le measurable_const hM_meas) fun ω _ ↦ hnn n ω)).mp h2
  have htrunc_lp : ∀ R : ℝ, 0 < R →
      ∫ ω, (min (M ω) R) ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, (f n ω) ^ p ∂μ := fun R hR ↦ by
    let MR : Ω → ℝ := fun ω ↦ min (M ω) R
    have hMR_nn : ∀ ω, 0 ≤ MR ω := fun ω ↦ le_min (hM_nn ω) hR.le
    have hMR_le : ∀ ω, MR ω ≤ R := fun ω ↦ min_le_right _ _
    have hMR_meas : Measurable MR := hM_meas.min measurable_const
    have hstep1 := lp_trunc_le_of_weak_type hp hR hM_meas (hsub.integrable n) hM_nn (hnn n) hweak
    let q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hpq : p.HolderConjugate q :=
      Real.holderConjugate_iff.mpr ⟨hp, by dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring⟩
    have hf_mem : MemLp (f n) (ENNReal.ofReal p) μ := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        (hsub.integrable n).aestronglyMeasurable]
      rw [ENNReal.toReal_ofReal hp0.le]
      have hli : ∫⁻ ω, ‖f n ω‖ₑ ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal ((f n ω) ^ p) ∂μ :=
        lintegral_congr fun ω ↦ by
          rw [Real.enorm_eq_ofReal (hnn n ω), ENNReal.ofReal_rpow_of_nonneg (hnn n ω) hp0.le]
      rw [hli, ← ofReal_integral_eq_lintegral_ofReal hfp
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hnn n ω) p)]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hMR_mem : MemLp (fun ω ↦ (MR ω) ^ (p - 1)) (ENNReal.ofReal q) μ := by
      have hsm : AEStronglyMeasurable (fun ω ↦ (MR ω) ^ (p - 1)) μ :=
        (hMR_meas.pow_const (p - 1)).aestronglyMeasurable
      have hbd : ∀ ω, ‖(MR ω) ^ (p - 1)‖ ≤ R ^ (p - 1) := fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hMR_nn ω) _)]
        exact Real.rpow_le_rpow (hMR_nn ω) (hMR_le ω) hpm1.le
      exact MemLp.of_bound hsm (R ^ (p - 1)) (ae_of_all _ hbd)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ (hnn n)) (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hMR_nn ω) _)
      hf_mem hMR_mem
    have hpow_eq : ∀ ω, ((MR ω) ^ (p - 1)) ^ q = (MR ω) ^ p := fun ω ↦ by
      rw [← Real.rpow_mul (hMR_nn ω)]; congr 1
      dsimp only [q]; field_simp [hpm1.ne']
    have hcomb : ∫ ω, (MR ω) ^ p ∂μ ≤
        q * (∫ ω, (f n ω) ^ p ∂μ) ^ (1 / p) * (∫ ω, (MR ω) ^ p ∂μ) ^ (1 / q) := by
      calc ∫ ω, (MR ω) ^ p ∂μ
          ≤ q * ∫ ω, f n ω * (MR ω) ^ (p - 1) ∂μ := hstep1
        _ ≤ q * ((∫ ω, (f n ω) ^ p ∂μ) ^ (1 / p) *
              (∫ ω, ((MR ω) ^ (p - 1)) ^ q ∂μ) ^ (1 / q)) :=
            mul_le_mul_of_nonneg_left hholder hq_pos.le
        _ = q * (∫ ω, (f n ω) ^ p ∂μ) ^ (1 / p) * (∫ ω, (MR ω) ^ p ∂μ) ^ (1 / q) := by
            simp_rw [hpow_eq]; ring
    set IR := ∫ ω, (MR ω) ^ p ∂μ
    set IF := ∫ ω, (f n ω) ^ p ∂μ
    have hIR_nn : 0 ≤ IR := integral_nonneg fun ω ↦ Real.rpow_nonneg (hMR_nn ω) p
    have hIF_nn : 0 ≤ IF := integral_nonneg fun ω ↦ Real.rpow_nonneg (hnn n ω) p
    by_cases hIR0 : IR = 0
    · rw [hIR0]; positivity
    · have hIR_pos : 0 < IR := lt_of_le_of_ne hIR_nn (Ne.symm hIR0)
      have hdiv : IR ^ (1 / p) ≤ q * IF ^ (1 / p) := by
        have hfac : IR = IR ^ (1 / p) * IR ^ (1 / q) := by
          rw [← Real.rpow_add hIR_pos]
          have : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
          rw [this, Real.rpow_one]
        have hpos_q : 0 < IR ^ (1 / q) := Real.rpow_pos_of_pos hIR_pos _
        nlinarith [hcomb, hfac]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIR_nn _) hdiv hp0.le
      rw [← Real.rpow_mul hIR_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow hq_pos.le (Real.rpow_nonneg hIF_nn _),
        ← Real.rpow_mul hIF_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
      exact hpow
  have hmono_lim : ∫⁻ ω, ENNReal.ofReal ((M ω) ^ p) ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, (f n ω) ^ p ∂μ) := by
    have hsup : ∀ ω, ENNReal.ofReal ((M ω) ^ p) =
        ⨆ k : ℕ, ENNReal.ofReal ((min (M ω) ((k : ℝ) + 1)) ^ p) := fun ω ↦ by
      refine le_antisymm ?_ (iSup_le fun k ↦
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (hM_nn ω) (by positivity))
          (min_le_left _ _) hp0.le))
      obtain ⟨k, hk⟩ := exists_nat_ge (M ω)
      exact le_iSup_of_le k (by rw [min_eq_left (by linarith)])
    simp_rw [hsup]
    rw [lintegral_iSup (f := fun k ω ↦ ENNReal.ofReal ((min (M ω) ((k : ℝ) + 1)) ^ p))
      (fun k ↦ (ENNReal.measurable_ofReal.comp
        ((hM_meas.min measurable_const).pow_const p)))
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (le_min (hM_nn ω) (by positivity))
        (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hij 1)) hp0.le))]
    refine iSup_le fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hki : Integrable (fun ω ↦ (min (M ω) ((k : ℝ) + 1)) ^ p) μ :=
      Integrable.of_bound ((hM_meas.min measurable_const).pow_const p).aestronglyMeasurable
        (((k : ℝ) + 1) ^ p) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
            (le_min (hM_nn ω) hk_pos.le) p)]
          exact Real.rpow_le_rpow (le_min (hM_nn ω) hk_pos.le) (min_le_right _ _) hp0.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hki
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (le_min (hM_nn ω) hk_pos.le) p)]
    exact ENNReal.ofReal_le_ofReal (htrunc_lp ((k : ℝ) + 1) hk_pos)
  have hM_int : Integrable (fun ω ↦ (M ω) ^ p) μ := by
    refine ⟨(hM_meas.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (∫⁻ ω, ‖(M ω) ^ p‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal ((M ω) ^ p) ∂μ :=
      lintegral_congr fun ω ↦ Real.enorm_eq_ofReal (Real.rpow_nonneg (hM_nn ω) p)
    rw [heq]; exact hmono_lim.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hM_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hM_int
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hM_nn ω) p)] at hmono_lim
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg
    (div_nonneg hp0.le hpm1.le) p)
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hnn n ω) p))).mp hmono_lim

/-- **Doob's `Lᵖ` maximal inequality for martingales** (`1 < p < ∞`):
applied to the nonnegative submartingale `k ↦ |M_k|`. -/
theorem doob_lp_martingale_finite {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 < p) (hM : Martingale M ℱ μ) (hmeas : ∀ k, Measurable (M k))
    (n : ℕ) (hMp : Integrable (fun ω ↦ |M n ω| ^ p) μ) :
    let S : Ω → ℝ := fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ |M k ω|
    Integrable (fun ω ↦ (S ω) ^ p) μ ∧
      ∫ ω, (S ω) ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, |M n ω| ^ p ∂μ := by
  have habs : Submartingale (fun k ω ↦ |M k ω|) ℱ μ := by
    convert hM.submartingale.sup hM.neg.submartingale using 1
    funext k ω; exact abs_eq_max_neg
  exact doob_lp_finite hp habs (fun _ _ ↦ abs_nonneg _)
    (fun k ↦ continuous_abs.measurable.comp (hmeas k)) n hMp

/-! ### 2. Burkholder–Davis–Gundy (BDG) upper moment inequalities -/

/-- Discrete quadratic variation `[M]_n(ω) = ∑_{k=0}^{n-1} (M_{k+1}(ω) - M_k(ω))²`. -/
def discreteQV {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) ^ 2

lemma discreteQV_nonneg {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ discreteQV M n ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Orthogonality of a martingale and its future increment in `L²`. -/
private lemma martingale_mul_increment_integral_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {k : ℕ} {g : Ω → ℝ} (hg_sm : StronglyMeasurable[ℱ k] g)
    (hprod_int : Integrable (fun ω ↦ g ω * (M (k + 1) ω - M k ω)) μ) :
    ∫ ω, g ω * (M (k + 1) ω - M k ω) ∂μ = 0 := by
  have hcond : μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    have h1 := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
    have h2 : μ[M (k + 1) | ℱ k] =ᵐ[μ] M k := hM.condExp_ae_eq (Nat.le_succ k)
    have h3 : μ[M k | ℱ k] =ᵐ[μ] M k :=
      ae_of_all _ fun ω ↦ congrFun
        (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)) ω
    filter_upwards [h1, h2, h3] with ω hs ha hb
    change (μ[M (k + 1) - M k | ℱ k]) ω = 0
    rw [hs, Pi.sub_apply, ha, hb, sub_self]
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int
    ((hM.integrable (k + 1)).sub (hM.integrable k))
  have h0 : μ[fun ω ↦ g ω * (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hpull, hcond] with ω hp hc
    change (μ[g * fun ω ↦ M (k + 1) ω - M k ω | ℱ k]) ω = 0
    rw [hp, Pi.mul_apply, hc, mul_zero]
  rw [← integral_condExp (ℱ.le k), integral_congr_ae h0]; simp

/-- **Discrete-time BDG `p = 2` exact isometry:** `E[M_n²] = E[[M]_n]` for `M_0 = 0`. -/
theorem bdg_discrete_p2_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (hL2 : ∀ k, MemLp (M k) 2 μ) (n : ℕ) :
    ∫ ω, (M n ω) ^ 2 ∂μ = ∫ ω, discreteQV M n ω ∂μ := by
  induction n with
  | zero => simp [discreteQV, hM0]
  | succ k ih =>
    have hsq_k : Integrable (fun ω ↦ (M k ω) ^ 2) μ := (hL2 k).integrable_sq
    have hsq_k1 : Integrable (fun ω ↦ (M (k + 1) ω) ^ 2) μ := (hL2 (k + 1)).integrable_sq
    have hd_l2 : MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 μ := (hL2 (k + 1)).sub (hL2 k)
    have hcross_int : Integrable (fun ω ↦ M k ω * (M (k + 1) ω - M k ω)) μ :=
      (hL2 k).integrable_mul hd_l2
    have hcross0 : ∫ ω, M k ω * (M (k + 1) ω - M k ω) ∂μ = 0 :=
      martingale_mul_increment_integral_zero hM (hM.stronglyAdapted k) hcross_int
    have hpt : ∀ ω, (M (k + 1) ω) ^ 2 =
        (M k ω) ^ 2 + 2 * (M k ω * (M (k + 1) ω - M k ω)) + (M (k + 1) ω - M k ω) ^ 2 :=
      fun ω ↦ by ring
    have hstep : ∫ ω, (M (k + 1) ω) ^ 2 ∂μ =
        (∫ ω, (M k ω) ^ 2 ∂μ) + ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := by
      simp_rw [hpt]
      rw [integral_add (f := fun ω ↦ (M k ω) ^ 2 + 2 * (M k ω * (M (k + 1) ω - M k ω)))
          (hsq_k.add (hcross_int.const_mul 2)) hd_l2.integrable_sq,
        integral_add hsq_k (hcross_int.const_mul 2), integral_const_mul, hcross0, mul_zero,
        add_zero]
    rw [hstep, ih]
    have hqv_int : Integrable (discreteQV M k) μ :=
      integrable_finsetSum _ fun j _ ↦ ((hL2 (j + 1)).sub (hL2 j)).integrable_sq
    rw [← integral_add hqv_int hd_l2.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp [discreteQV, Finset.sum_range_succ])

/-- **Discrete-time BDG `p = 2` inequality** (sharp constant `C₂ = 4`):
`E[(sup_{k ≤ n} |M_k|)²] ≤ 4 E[[M]_n]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.28 (Burkholder–Davis–Gundy inequality, p = 2)" (relation := adapted)]
theorem bdg_discrete_p2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (hL2 : ∀ k, MemLp (M k) 2 μ) (hmeas : ∀ k, Measurable (M k)) (n : ℕ) :
    let S : Ω → ℝ := fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ |M k ω|
    ∫ ω, (S ω) ^ 2 ∂μ ≤ 4 * ∫ ω, discreteQV M n ω ∂μ := by
  intro S
  have hMp : Integrable (fun ω ↦ |M n ω| ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_two, sq_abs] using (hL2 n).integrable_sq
  have ⟨_, hdoob⟩ := doob_lp_martingale_finite (by norm_num : (1 : ℝ) < 2) hM hmeas n hMp
  have hdoob' : ∫ ω, (S ω) ^ 2 ∂μ ≤ 4 * ∫ ω, (M n ω) ^ 2 ∂μ := by
    simpa [Real.rpow_two, sq_abs] using hdoob.trans_eq (by norm_num)
  exact hdoob'.trans_eq (by rw [bdg_discrete_p2_isometry hM hM0 hL2 n])

/-- **Higher even-order BDG algebraic reduction (`p = 2 m`, `m ≥ 1`):**
Given Doob's `L^{2m}` bound `∫ S^{2m} ≤ (2m / (2m - 1))^{2m} ∫ M^{2m}` and Itô's power-moment
bound `∫ M^{2m} ≤ m (2m - 1) ∫ S^{2m - 2} A`, Hölder's inequality with conjugate exponents
`(m / (m - 1), m)` gives the explicit closed-form BDG bound
`∫ S^{2m} ≤ ((2m / (2m - 1))^{2m} * m (2m - 1))^m * ∫ A^m`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.28 (Burkholder–Davis–Gundy inequality, even orders p = 2m)"
  (relation := adapted)]
theorem bdg_even_moment_of_ito_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 2 ≤ m) {S M A : Ω → ℝ}
    (hS_nn : ∀ ω, 0 ≤ S ω) (hA_nn : ∀ ω, 0 ≤ A ω)
    (hS_int : Integrable (fun ω ↦ (S ω) ^ (2 * m)) μ)
    (hA_int : Integrable (fun ω ↦ (A ω) ^ m) μ)
    (hS_sm : AEStronglyMeasurable S μ)
    (hA_sm : AEStronglyMeasurable A μ)
    (hdoob : ∫ ω, (S ω) ^ (2 * m) ∂μ ≤
      ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) ^ (2 * m) * ∫ ω, (M ω) ^ (2 * m) ∂μ)
    (hito : ∫ ω, (M ω) ^ (2 * m) ∂μ ≤
      (m : ℝ) * (2 * (m : ℝ) - 1) * ∫ ω, (S ω) ^ (2 * m - 2) * A ω ∂μ) :
    ∫ ω, (S ω) ^ (2 * m) ∂μ ≤
      (((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) ^ (2 * m) *
        ((m : ℝ) * (2 * (m : ℝ) - 1))) ^ m * ∫ ω, (A ω) ^ m ∂μ := by
  let C : ℝ := ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) ^ (2 * m) * ((m : ℝ) * (2 * (m : ℝ) - 1))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let p : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  let q : ℝ := (m : ℝ)
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨by dsimp only [p]; rw [one_lt_div hm1_pos]; linarith,
      by dsimp only [p, q]; field_simp [hm_pos.ne', hm1_pos.ne']; ring⟩
  have hSp_eq : ∀ ω, ((S ω) ^ (2 * m - 2)) ^ p = (S ω) ^ (2 * m) := fun ω ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hS_nn ω), ← Real.rpow_natCast]
    congr 1
    have hnat : ((2 * m - 2 : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
      have : 2 ≤ 2 * m := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hnat]; dsimp only [p]; field_simp [hm1_pos.ne']; push_cast; ring
  have hAq_eq : ∀ ω, (A ω) ^ q = (A ω) ^ m := fun ω ↦ by dsimp only [q]; exact Real.rpow_natCast _ _
  have hS_mem : MemLp (fun ω ↦ (S ω) ^ (2 * m - 2)) (ENNReal.ofReal p) μ := by
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hsm : AEStronglyMeasurable (fun ω ↦ (S ω) ^ (2 * m - 2)) μ := hS_sm.pow _
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hsm,
      ENNReal.toReal_ofReal hp_pos.le]
    have hli : ∫⁻ ω, ‖(S ω) ^ (2 * m - 2)‖ₑ ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal ((S ω) ^ (2 * m)) ∂μ :=
      lintegral_congr fun ω ↦ by
        rw [Real.enorm_eq_ofReal (pow_nonneg (hS_nn ω) _),
          ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hS_nn ω) _) hp_pos.le, hSp_eq ω]
    rw [hli, ← ofReal_integral_eq_lintegral_ofReal hS_int
      (ae_of_all _ fun ω ↦ pow_nonneg (hS_nn ω) _)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hA_mem : MemLp A (ENNReal.ofReal q) μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top hA_sm,
      ENNReal.toReal_ofReal hm_pos.le]
    have hli : ∫⁻ ω, ‖A ω‖ₑ ^ q ∂μ = ∫⁻ ω, ENNReal.ofReal ((A ω) ^ m) ∂μ :=
      lintegral_congr fun ω ↦ by
        rw [Real.enorm_eq_ofReal (hA_nn ω),
          ENNReal.ofReal_rpow_of_nonneg (hA_nn ω) hm_pos.le, hAq_eq ω]
    rw [hli, ← ofReal_integral_eq_lintegral_ofReal hA_int
      (ae_of_all _ fun ω ↦ pow_nonneg (hA_nn ω) _)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω ↦ pow_nonneg (hS_nn ω) _) (ae_of_all _ hA_nn) hS_mem hA_mem
  have hcomb : ∫ ω, (S ω) ^ (2 * m) ∂μ ≤
      C * (∫ ω, (S ω) ^ (2 * m) ∂μ) ^ (1 / p) * (∫ ω, (A ω) ^ m ∂μ) ^ (1 / q) := by
    calc ∫ ω, (S ω) ^ (2 * m) ∂μ
        ≤ ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) ^ (2 * m) *
            ((m : ℝ) * (2 * (m : ℝ) - 1) * ∫ ω, (S ω) ^ (2 * m - 2) * A ω ∂μ) :=
          hdoob.trans (mul_le_mul_of_nonneg_left hito (by positivity))
      _ = C * ∫ ω, (S ω) ^ (2 * m - 2) * A ω ∂μ := by dsimp only [C]; ring
      _ ≤ C * ((∫ ω, ((S ω) ^ (2 * m - 2)) ^ p ∂μ) ^ (1 / p) *
            (∫ ω, (A ω) ^ q ∂μ) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hh hC_pos.le
      _ = C * (∫ ω, (S ω) ^ (2 * m) ∂μ) ^ (1 / p) * (∫ ω, (A ω) ^ m ∂μ) ^ (1 / q) := by
          simp_rw [hSp_eq, hAq_eq]; ring
  set IS := ∫ ω, (S ω) ^ (2 * m) ∂μ
  set IA := ∫ ω, (A ω) ^ m ∂μ
  have hIS_nn : 0 ≤ IS := integral_nonneg fun ω ↦ pow_nonneg (hS_nn ω) _
  have hIA_nn : 0 ≤ IA := integral_nonneg fun ω ↦ pow_nonneg (hA_nn ω) _
  by_cases hIS0 : IS = 0
  · rw [hIS0]; positivity
  · have hIS_pos : 0 < IS := lt_of_le_of_ne hIS_nn (Ne.symm hIS0)
    have hdiv : IS ^ (1 / q) ≤ C * IA ^ (1 / q) := by
      have hfac : IS = IS ^ (1 / p) * IS ^ (1 / q) := by
        have h1pq : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
        rw [← Real.rpow_add hIS_pos, h1pq, Real.rpow_one]
      have hpos_p : 0 < IS ^ (1 / p) := Real.rpow_pos_of_pos hIS_pos _
      nlinarith [hcomb, hfac]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIS_nn _) hdiv hm_pos.le
    rw [← Real.rpow_mul hIS_nn, show (1 / q) * (m : ℝ) = 1 from one_div_mul_cancel hm_pos.ne',
      Real.rpow_one, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hIA_nn _),
      ← Real.rpow_mul hIA_nn, show (1 / q) * (m : ℝ) = 1 from one_div_mul_cancel hm_pos.ne',
      Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow

/-- **Continuous-time BDG `p = 2` inequality** for the Wiener Itô integral process
(`wienerItoIntegralProcess`):
`∫ (sup_{t ∈ [0, T]} |I_t(Z)|)² ≤ 4 * ∫_{Ioc 0 T × univ} Z²`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.28 (Continuous-time Burkholder–Davis–Gundy inequality, p = 2)"
  (relation := adapted)]
theorem bdg_continuous_p2 (T : ℝ≥0) (Z : PredictableL2 wienerMeasure wienerFiltration T)
    (hL2 : ∀ t : Set.Iic T, MemLp (wienerItoIntegralProcess T Z t.1) 2 wienerMeasure) :
    ∫ ω, (⨆ t : Set.Iic T, |wienerItoIntegralProcess T Z t.1 ω|) ^ 2 ∂wienerMeasure ≤
      4 * ‖Z‖ ^ 2 := by
  have hmart := wienerItoIntegralProcess_martingale T Z
  have : CompactSpace ↑(Set.Iic T) :=
    isCompact_iff_compactSpace.mp (by rw [← Set.Icc_bot]; exact isCompact_Icc)
  have hdoob := Martingale.doob_l2_continuous hmart hL2
    ((wienerItoIntegralProcess_continuousOn T Z).mono fun ω hω ↦
      hω.comp_continuous continuous_subtype_val fun t ↦ ⟨bot_le, t.2⟩)
  have hterm : ∫ ω, (wienerItoIntegralProcess T Z (⊤ : Set.Iic T).1 ω) ^ 2 ∂wienerMeasure =
      ‖Z‖ ^ 2 := by
    have hnorm := wienerItoIntegral_norm T Z
    change ∫ ω, (wienerItoIntegralProcess T Z T ω) ^ 2 ∂wienerMeasure = ‖Z‖ ^ 2
    rw [integral_congr_ae ((wienerItoIntegralProcess_terminal T Z).mono fun ω hω ↦
      congrArg (· ^ 2) hω)]
    have hsq : ∫ ω, (wienerItoIntegral T Z ω) ^ 2 ∂wienerMeasure = ‖wienerItoIntegral T Z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        simp [sq_abs])
    rw [hsq, hnorm]
  exact hdoob.2.trans_eq (by rw [hterm])

/-! ### 3. Stroock–Varadhan martingale problem and constant-coefficient uniqueness -/

/-- Test-function class `C²_b(ℝ)` for the 1D Stroock–Varadhan martingale problem. -/
structure IsC2Bounded (φ φ' φ'' : ℝ → ℝ) : Prop where
  hasDerivAt_phi : ∀ x, HasDerivAt φ (φ' x) x
  hasDerivAt_phi' : ∀ x, HasDerivAt φ' (φ'' x) x
  continuous_phi'' : Continuous φ''
  bound_phi' : ∃ C₁ : ℝ, ∀ x, |φ' x| ≤ C₁
  bound_phi'' : ∃ C₂ : ℝ, ∀ x, |φ'' x| ≤ C₂

/-- **Stroock–Varadhan martingale problem (terminal zero-mean formulation)** for a
second-order generator `L(φ', φ'')(s, ω)`:
for every `C²_b` test function `φ`, the compensated process has zero mean:
`E[φ(X_T) - φ(x₀) - ∫₀ᵀ L(φ', φ'')(s, ω) ds] = 0`. -/
def SolvesMartingaleProblemAt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ≥0) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (L : (ℝ → ℝ) → (ℝ → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (φ φ' φ'' : ℝ → ℝ), IsC2Bounded φ φ' φ'' →
    ∫ ω, (φ (X T ω) - φ x₀ -
      ∫ s in Set.Ioc (0 : ℝ≥0) T, L φ' φ'' s ω ∂brownianTimeMeasure) ∂μ = 0

/-- **Every Wiener Itô process solves the Stroock–Varadhan martingale problem**
for `L(φ', φ'')(s, ω) = φ'(X_s(ω)) β(s, ω) + ½ φ''(X_s(ω)) γ(s, ω)²`
(via `wiener_ito_formula`).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 5.4.6 (Strong Itô solutions solve the Stroock–Varadhan martingale problem)"
  (relation := adapted)]
theorem wiener_ito_solves_martingale_problem (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    SolvesMartingaleProblemAt wienerMeasure T x₀ (wienerItoProcess T x₀ β γ)
      (fun φ' φ'' (s : ℝ≥0) ω ↦
        φ' (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
          (1 / 2 : ℝ) * (φ'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2)) := by
  intro φ φ' φ'' hφ
  obtain ⟨C₁, hC₁⟩ := hφ.bound_phi'
  obtain ⟨C₂, hC₂⟩ := hφ.bound_phi''
  obtain ⟨Γ, _, hito⟩ := wiener_ito_formula T x₀ β γ
    hφ.hasDerivAt_phi hφ.hasDerivAt_phi' hφ.continuous_phi'' hC₁ hC₂
  have hrew : (fun ω ↦ φ (wienerItoProcess T x₀ β γ T ω) - φ x₀ -
        ∫ s in Set.Ioc (0 : ℝ≥0) T,
          (φ' (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
            (1 / 2 : ℝ) * (φ'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
          ∂brownianTimeMeasure) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegral T Γ ω :=
    hito.mono fun ω hω ↦ by linarith
  rw [integral_congr_ae hrew]
  have hmart := wienerItoIntegralProcess_martingale T Γ
  have hterm := integral_congr_ae (wienerItoIntegralProcess_terminal T Γ)
  have h0_eq : ∫ ω, wienerItoIntegralProcess T Γ T ω ∂wienerMeasure =
      ∫ ω, wienerItoIntegralProcess T Γ 0 ω ∂wienerMeasure := by
    have h := hmart.setIntegral_eq (bot_le : (⊥ : Set.Iic T) ≤ ⊤) MeasurableSet.univ
    simpa [Measure.restrict_univ] using h.symm
  have hzero : ∫ ω, wienerItoIntegralProcess T Γ 0 ω ∂wienerMeasure = 0 := by
    have hmod : wienerItoIntegralProcess T Γ 0 =ᵐ[wienerMeasure] wienerItoIntegralAt T 0 Γ :=
      wienerItoIntegralProcess_modification T Γ (bot_le : (0 : ℝ≥0) ≤ T)
    have hz : wienerItoIntegralAt T 0 Γ = 0 :=
      MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM_zero_time
        isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval Γ
    rw [integral_congr_ae hmod, hz]
    exact (integral_congr_ae (Lp.coeFn_zero ℝ 2 wienerMeasure)).trans (by simp)
  calc ∫ ω, wienerItoIntegral T Γ ω ∂wienerMeasure
      = ∫ ω, wienerItoIntegralProcess T Γ T ω ∂wienerMeasure := hterm.symm
    _ = ∫ ω, wienerItoIntegralProcess T Γ 0 ω ∂wienerMeasure := h0_eq
    _ = 0 := hzero

/-- **Constant-coefficient Stroock–Varadhan characteristic function ODE solution:**
If `g : ℝ → ℂ` satisfies the exact constant-coefficient martingale-problem integral equation
`g(t) = exp(i ξ x₀) + (i ξ b - ½ ξ² σ²) ∫₀ᵗ g(s) ds` for all `t ≥ 0` and is continuous on
`[0, ∞)`, then `g(t) = exp(i ξ (x₀ + b t) - ½ ξ² σ² t)` for all `t ≥ 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.4 (Constant-coefficient martingale problem pins down the Gaussian charFun)"
  (relation := adapted)]
theorem martingale_problem_const_coeff_charFun {g : ℝ → ℂ} {x₀ b σ ξ : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_eq : ∀ t : ℝ, 0 ≤ t →
      g t = Complex.exp (Complex.I * (ξ * x₀ : ℝ)) +
        (Complex.I * (ξ * b : ℝ) - ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 : ℝ)) *
          ∫ s in (0 : ℝ)..t, g s) :
    ∀ t : ℝ, 0 ≤ t →
      g t = Complex.exp (Complex.I * (ξ * (x₀ + b * t) : ℝ) -
        ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 * t : ℝ)) := by
  let lam : ℂ := Complex.I * (ξ * b : ℝ) - ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 : ℝ)
  let h : ℝ → ℂ := fun t ↦ Complex.exp (-lam * (t : ℂ)) * g t
  have hderiv_g : ∀ t : ℝ, 0 < t → HasDerivAt g (lam * g t) t := fun t ht ↦ by
    have hi : IntervalIntegrable g volume 0 t :=
      (hg_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.le
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hsr : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      ⟨Set.Ici 0, hnhds, hg_cont.aestronglyMeasurable measurableSet_Ici⟩
    have hci : ContinuousAt g t := (hg_cont t ht.le).continuousAt hnhds
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right hi hsr hci
    have h1 := ((hasDerivAt_const t
      (Complex.exp (Complex.I * (ξ * x₀ : ℝ)))).add (hftc.const_mul lam))
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun u hu ↦ hg_eq u hu)
  have hderiv_h : ∀ t : ℝ, 0 < t → HasDerivAt h 0 t := fun t ht ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
        (Complex.exp (-lam * (t : ℂ)) * (-lam)) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ -lam * (u : ℂ)) (-lam) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-lam)
      exact hc.cexp
    have hprod := hexp.mul (hderiv_g t ht)
    convert hprod using 1; ring
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hg_cont
  have hconst_pos : ∀ s t : ℝ, 0 < s → 0 < t → h s = h t := fun s t hs ht ↦
    Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi 0)
      (fun u hu ↦ (hderiv_h u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hderiv_h u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hu)]
        ext; simp)
      hs ht
  have hconst : ∀ t : ℝ, 0 ≤ t → h t = h 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rfl
    · have hseq : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
            simpa [div_eq_mul_inv] using h1)
          (Eventually.of_forall fun n ↦ div_nonneg htpos.le (by positivity))
      have hl : Tendsto (fun n : ℕ ↦ h (t / ((n : ℝ) + 1))) atTop (𝓝 (h 0)) :=
        (hh_cont 0 (le_refl 0)).tendsto.comp hseq
      have hr : Tendsto (fun n : ℕ ↦ h (t / ((n : ℝ) + 1))) atTop (𝓝 (h t)) :=
        tendsto_const_nhds.congr fun n ↦
          (hconst_pos (t / ((n : ℝ) + 1)) t (by positivity) htpos).symm
      exact tendsto_nhds_unique hr hl
  intro t ht
  have heq := hconst t ht
  dsimp only [h] at heq
  have hg0 : g 0 = Complex.exp (Complex.I * (ξ * x₀ : ℝ)) := by
    have := hg_eq 0 le_rfl; simp only [intervalIntegral.integral_same, mul_zero, add_zero] at this
    exact this
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hg0] at heq
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp (lam * (t : ℂ)) * z) heq
  rw [← mul_assoc, ← Complex.exp_add] at hmul
  have hzero : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul, ← Complex.exp_add] at hmul
  rw [hmul]; congr 1; dsimp only [lam]; push_cast; ring

/-- **Stroock–Varadhan marginal law uniqueness for constant-coefficient diffusions:**
If the characteristic function of `X_t` under `μ` equals
`exp(i ξ (x₀ + b t) - ½ ξ² σ² t)` for every `ξ : ℝ`, then the pushforward law `μ.map (X t)`
equals **`gaussianReal (x₀ + b t) ⟨σ² * t, _⟩`**.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 5.4.1 / Corollary 5.4.2 (Uniqueness in law of constant-coefficient martingale problem)"
  (relation := adapted)]
theorem martingale_problem_const_coeff_law_unique {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_t : Ω → ℝ} {x₀ b σ t : ℝ} (ht : 0 ≤ t)
    (hX_meas : AEMeasurable X_t μ)
    (hcf : ∀ ξ : ℝ, ∫ ω, Complex.exp (Complex.I * (ξ * X_t ω : ℝ)) ∂μ =
      Complex.exp (Complex.I * (ξ * (x₀ + b * t) : ℝ) -
        ((1 / 2 : ℝ) * ξ ^ 2 * σ ^ 2 * t : ℝ))) :
    μ.map X_t = gaussianReal (x₀ + b * t) (Real.toNNReal (σ ^ 2 * t)) := by
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply_real, charFun_gaussianReal]
  have hmap : ∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂(μ.map X_t) =
      ∫ ω, Complex.exp (Complex.I * (ξ * X_t ω : ℝ)) ∂μ := by
    have hc : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) (μ.map X_t) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
    rw [integral_map hX_meas hc]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Complex.exp (by push_cast; ring))
  rw [hmap, hcf ξ, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) ht)]
  exact congrArg Complex.exp (by push_cast; ring)

end OptimizationDynamics.OptimalControl.Stochastic.BDGAndMartingaleProblem
