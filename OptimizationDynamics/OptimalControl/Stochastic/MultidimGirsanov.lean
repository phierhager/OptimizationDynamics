/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovStep
import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovMartingale

/-! # Multidimensional Cameron–Martin–Girsanov Theorem (`16.08`)

This module proves `multidim_girsanov_brownian`: for uniformly bounded strongly predictable `θ`,
`girsanovMeasure` is a probability measure equivalent to `μ`, and there is an `m`-dimensional
independent filtered Brownian motion `Wt` under `girsanovMeasure` matching `girsanovDriftW`
almost surely uniformly in time. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonL2
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section GirsanovCore

variable {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

private lemma sum_grid_dt {N : ℕ} {T : ℝ≥0} (g : Fin (N + 1) → ℝ≥0)
    (hmono : Monotone g) (h0 : g 0 = 0) (hlast : g (Fin.last N) = T) :
    ∑ k : Fin N, ((g k.succ - g k.castSucc : ℝ≥0) : ℝ) = (T : ℝ) := by
  have h : ∀ d : ℕ, (hd : d ≤ N) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < d),
        ((g k.succ - g k.castSucc : ℝ≥0) : ℝ) = (g ⟨d, by omega⟩ : ℝ) := by
    intro d hd; induction d with
    | zero => simp [h0]
    | succ r ih =>
      let idx : Fin N := ⟨r, hd⟩
      have hf : Finset.univ.filter (fun k : Fin N ↦ k.val < r + 1) =
          insert idx (Finset.univ.filter (fun k : Fin N ↦ k.val < r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hk ↦ if h : k.val = r then Or.inl (Fin.ext h) else Or.inr (by omega),
          fun h ↦ by
            rcases h with rfl | hk <;> [exact Nat.lt_succ_self r; exact Nat.lt_succ_of_lt hk]⟩
      rw [hf, Finset.sum_insert (by simp [idx]), ih (by omega),
        NNReal.coe_sub (hmono idx.castSucc_le_succ)]
      change (g ⟨r + 1, _⟩ : ℝ) - (g ⟨r, _⟩ : ℝ) + (g ⟨r, _⟩ : ℝ) = _; ring
  have hfin : Finset.univ.filter (fun k : Fin N ↦ k.val < N) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ ↦ k.isLt
  exact (hfin ▸ h N le_rfl).trans (congrArg NNReal.toReal hlast)

set_option maxHeartbeats 800000 in
-- needed to assemble the L²-limit complex-exponential Girsanov proof in one theorem
/-- **Multidimensional Cameron–Martin–Girsanov theorem (`16.08`):**
Under `girsanovMeasure hW T θ` (for uniformly bounded strongly predictable `θ` on `[0, T]`),
`ℚ` is a probability measure mutually absolutely continuous with `μ`, and the shifted process
`Wt^j_t = W^j_t - ∫₀^{t ∧ T} θ_j(s) ds` is an `m`-dimensional independent filtered Brownian motion
on `[0, ∞)`.

Adapted from [karatzasshreve1991]: differs from the scalar statement by establishing joint
multivariate Gaussian increment independence on `[0, ∞)` via the complex exponential identity and
`isIndepFilteredBrownian_of_cexp`. -/
@[main_result, cite karatzasshreve1991 "Cameron–Martin–Girsanov theorem" (relation := adapted)]
theorem multidim_girsanov_brownian (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) {M : ℝ} (hM : 0 ≤ M)
    (hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∑ j : Fin m, (θ j z) ^ 2 ≤ M ^ 2) :
    IsProbabilityMeasure (girsanovMeasure hW T θ) ∧
    girsanovMeasure hW T θ ≪ μ ∧
    μ ≪ girsanovMeasure hW T θ ∧
    ∃ Wt : Fin m → ℝ≥0 → Ω → ℝ,
      IsIndepCexpFilteredBrownian Wt ℱ (girsanovMeasure hW T θ) ∧
      (∀ j : Fin m, ∀ᵐ ω ∂(girsanovMeasure hW T θ), ∀ t : ℝ≥0,
        Wt j t ω = girsanovDriftW W T (fun j s ω ↦ θ j (s, ω)) j t ω) := by
  have ⟨hZ_int, hZ_one, _, _⟩ := multidim_doleans_dade_martingale hW T θ hM hθ_bd
  have hQ_prob : IsProbabilityMeasure (girsanovMeasure hW T θ) := by
    refine ⟨?_⟩
    rw [girsanovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hZ_one, ENNReal.ofReal_one]
  have hZ_sm_T : StronglyMeasurable[ℱ T] (doleansDadeExp hW T θ T) := by
    unfold doleansDadeExp; simp only [min_self]
    refine Real.continuous_exp.comp_stronglyMeasurable ?_
    exact (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (θ j)).stronglyAdapted T).sub
      (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        stronglyMeasurable_integral_Ioc_of_predictable (w := fun s ω ↦ (θ j (s, ω)) ^ 2)
          ((continuous_pow 2).comp_stronglyMeasurable (Lp.stronglyMeasurable (θ j)))))
  have hZ_sm : StronglyMeasurable (doleansDadeExp hW T θ T) := hZ_sm_T.mono (ℱ.le T)
  have hQ_ac : girsanovMeasure hW T θ ≪ μ := withDensity_absolutelyContinuous _ _
  have hμ_ac : μ ≪ girsanovMeasure hW T θ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    have hZm : Measurable (fun ω ↦ ENNReal.ofReal (doleansDadeExp hW T θ T ω)) :=
      ENNReal.measurable_ofReal.comp hZ_sm.measurable
    rw [girsanovMeasure, withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hZm] at hQs
    have hnull : μ {ω | ω ∈ s ∧ ENNReal.ofReal (doleansDadeExp hW T θ T ω) ≠ 0} = 0 := by
      have h_ae : ∀ᵐ ω ∂μ, ¬ (ω ∈ s ∧ ENNReal.ofReal (doleansDadeExp hW T θ T ω) ≠ 0) :=
        hQs.mono fun ω hω ⟨hωs, hne⟩ ↦ hne (hω hωs)
      simpa only [not_not] using ae_iff.mp h_ae
    exact measure_mono_null (s := s)
      (t := {ω | ω ∈ s ∧ ENNReal.ofReal (doleansDadeExp hW T θ T ω) ≠ 0})
      (fun ω hωs ↦ ⟨hωs, (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'⟩) hnull
  let θ_cl (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := clampBall M (fun k ↦ θ k (s, ω)) j
  let Wt := girsanovDriftW W T θ_cl
  have hθ_cl_bd (j : Fin m) (s : ℝ≥0) (ω : Ω) : |θ_cl j s ω| ≤ M := by
    have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ_cl i s ω))
      (Finset.mem_univ j)).trans (clampBall_sq_le (fun k ↦ θ k (s, ω)))
    nlinarith [abs_nonneg (θ_cl j s ω), sq_abs (θ_cl j s ω)]
  have hθ_cl_sm (j : Fin m) : StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ θ_cl j z.1 z.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((measurable_pi_apply j).comp ((measurable_clampBall M).comp
      (Measurable.of_eval fun k ↦ (Lp.stronglyMeasurable (θ k)).measurable))).stronglyMeasurable
  have hθ_cl_eq_ae (j : Fin m) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      ∫ s in Ioc 0 (min t T), θ_cl j s ω ∂timeMeasure =
        ∫ s in Ioc 0 (min t T), θ j (s, ω) ∂timeMeasure := by
    have hprod_eq : ∀ᵐ z ∂((timeMeasureT T).prod μ), θ_cl j z.1 z.2 = θ j z := by
      have hν : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), θ_cl j z.1 z.2 = θ j z :=
        hθ_bd.mono fun z hz ↦ by
          dsimp only [θ_cl, clampBall]; rw [dite_eq_left hz]
      rw [ae_iff] at hν ⊢
      have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | θ_cl j z.1 z.2 ≠ θ j z} := by
        have h_eq : {z : ℝ≥0 × Ω | θ_cl j z.1 z.2 ≠ θ j z} =
            (fun z ↦ θ_cl j z.1 z.2 - θ j z) ⁻¹' ({0}ᶜ) := by ext z; simp [sub_eq_zero]
        have hsm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ θ_cl j z.1 z.2 - θ j z) :=
          (hθ_cl_sm j).sub (Lp.stronglyMeasurable (θ j))
        exact h_eq ▸ hsm.measurable (measurableSet_singleton (0 : ℝ)).compl
      exact (trim_measurableSet_eq (μ := (timeMeasureT T).prod μ)
        ℱ.predictable_le_prod hm).symm.trans hν
    have hslice := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_eq)
    filter_upwards [hslice] with ω hω t
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (min_le_right t T)) hω)
  refine ⟨hQ_prob, hQ_ac, hμ_ac, Wt, ?_, fun j ↦
    ae_iff.mpr (hQ_ac (ae_iff.mp ((hθ_cl_eq_ae j).mono fun ω hω t ↦ by
      change W j t ω - ∫ s in Ioc 0 (min t T), θ_cl j s ω ∂timeMeasure =
        W j t ω - ∫ s in Ioc 0 (min t T), θ j (s, ω) ∂timeMeasure
      rw [hω t])))⟩
  have hQ_eq_int {f : Ω → ℂ} (hf : Integrable f (girsanovMeasure hW T θ)) :
      ∫ ω, f ω ∂(girsanovMeasure hW T θ) =
        ∫ ω, (doleansDadeExp hW T θ T ω : ℂ) * f ω ∂μ := by
    rw [show girsanovMeasure hW T θ =
        μ.withDensity (ENNReal.ofReal ∘ doleansDadeExp hW T θ T) from rfl,
      integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp hZ_sm.measurable)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (by unfold doleansDadeExp; exact (Real.exp_pos _).le),
        Complex.real_smul])
  -- Complex exponential increment identity on `[0, T]` via `exists_girsanov_step_seq`
  have h_cexp_le_T_full {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T)
      {A : Set Ω} (hA : MeasurableSet[ℱ u] A) (c : Fin m → ℂ) :
      Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω : ℂ) *
          Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))) μ ∧
      ∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) *
          Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ)) ∂μ =
        (∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ) *
          Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) := by
    by_cases huv_eq : u = v
    · subst huv_eq
      refine ⟨?_, ?_⟩
      · simpa [sub_self] using (Complex.ofRealCLM.integrable_comp hZ_int)
      · simp [sub_self]
    obtain ⟨S, hSb, hSE, _, h_lin_ae, h_ae_t⟩ :=
      exists_girsanov_step_seq hW T θ hM hθ_bd {u, v} (fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact huv.trans hvT
        · exact hvT)
    have hmem_T (n : ℕ) : T ∈ Set.range (S n).grid := ⟨Fin.last _, (S n).grid_last⟩
    have hmem_u (n : ℕ) : u ∈ Set.range (S n).grid := hSE n u (by simp)
    have hmem_v (n : ℕ) : v ∈ Set.range (S n).grid := hSE n v (by simp)
    let L_c : ℝ := Real.sqrt (∑ j : Fin m, (c j).im ^ 2)
    let R_c : ℝ := Real.sqrt (∑ j : Fin m, (c j).re ^ 2)
    have hLc_nn : 0 ≤ L_c := Real.sqrt_nonneg _
    have hRc_nn : 0 ≤ R_c := Real.sqrt_nonneg _
    let M_tot : ℝ := M + R_c
    have hMtot_nn : 0 ≤ M_tot := add_nonneg hM hRc_nn
    let Z_n (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
      Real.exp ((∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ s then
        ∑ j : Fin m, (S n).coeff k ω j *
          (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0) -
        (1 / 2 : ℝ) * ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ s then
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
            ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 else 0)
    have hZ_n_int (s : ℝ≥0) (n : ℕ) : Integrable (fun ω ↦ (Z_n s n ω : ℂ)) μ := by
      have h_s := (S n).setIntegral_cexp_eq hW
        (fun k ω j ↦ if (S n).grid k.succ ≤ s then ((S n).coeff k ω j : ℂ) else 0)
        (fun k j ↦ by
          split_ifs
          · exact Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j)
          · exact measurable_const)
        hM le_rfl (fun k ω ↦ by
          split_ifs
          · simpa [hSb n] using (S n).coeff_bound k ω
          · simp only [Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              Finset.sum_const_zero]; positivity)
        (fun _ _ ↦ by split_ifs <;> simp) 0 (Nat.zero_le _) MeasurableSet.univ
      have heq : (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps, if 0 ≤ k.val then
          (∑ j : Fin m, (if (S n).grid k.succ ≤ s then ((S n).coeff k ω j : ℂ) else 0) *
            ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
              (∑ j : Fin m, (if (S n).grid k.succ ≤ s then
                ((S n).coeff k ω j : ℂ) else 0) ^ 2) / 2 else 0)) =
          fun ω ↦ (Z_n s n ω : ℂ) := by
        ext ω; dsimp only [Z_n]; rw [Complex.ofReal_exp]; congr 1
        simp only [Nat.zero_le, ite_true, Complex.ofReal_sub, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
          Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          (Finset.sum_congr rfl fun k _ ↦ ?_)
        · by_cases h : (S n).grid k.succ ≤ s <;> simp [h]
        · by_cases h : (S n).grid k.succ ≤ s
          · simp only [h, ite_true, Complex.ofReal_sum, Complex.ofReal_mul]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
          · simp [h]
      rw [setIntegral_univ, heq, probReal_univ] at h_s
      by_contra hni; exact absurd (integral_undef hni) (by rw [h_s]; norm_num)
    let Wt_inc (n : ℕ) (ω : Ω) (j : Fin m) : ℝ :=
      (W j v ω - W j u ω) -
        ∑ k : Fin (S n).steps,
          if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) * (S n).coeff k ω j
          else 0
    let F_n (n : ℕ) (ω : Ω) : ℂ :=
      (Z_n T n ω : ℂ) * Complex.exp (∑ j : Fin m, c j * ((Wt_inc n ω j : ℝ) : ℂ))
    let F_lim (ω : Ω) : ℂ :=
      (doleansDadeExp hW T θ T ω : ℂ) *
        Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))
    -- Step identity for `F_n n` via `S n`'s `setIntegral_cexp_eq`
    let c_aug (n : ℕ) (k : Fin (S n).steps) (ω : Ω) (j : Fin m) : ℂ :=
      ((S n).coeff k ω j : ℂ) +
        if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then c j else 0
    have hc_aug_re (n : ℕ) (k : Fin (S n).steps) (ω : Ω) :
        ∑ j : Fin m, (c_aug n k ω j).re ^ 2 ≤ M_tot ^ 2 := by
      have h1 : ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 ≤ M ^ 2 := by
        rw [← hSb n]; exact (S n).coeff_bound k ω
      by_cases hk : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
      · simp only [c_aug, ite_eq_left hk, Complex.add_re, Complex.ofReal_re]
        have hcs : ∑ j : Fin m, (S n).coeff k ω j * (c j).re ≤ M * R_c := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j ↦ (S n).coeff k ω j) (fun j ↦ (c j).re)
          have h2 : (∑ j : Fin m, (S n).coeff k ω j * (c j).re) ^ 2 ≤ M ^ 2 * R_c ^ 2 :=
            h.trans (by rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
                        exact mul_le_mul_of_nonneg_right h1
                          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          nlinarith [mul_nonneg hM hRc_nn]
        have hexp : ∑ j : Fin m, ((S n).coeff k ω j + (c j).re) ^ 2 =
            ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 + 2 * ∑ j : Fin m, (S n).coeff k ω j * (c j).re +
            ∑ j : Fin m, (c j).re ^ 2 := by
          simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
        rw [hexp, show ∑ j : Fin m, (c j).re ^ 2 = R_c ^ 2 from
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm]
        dsimp only [M_tot]; nlinarith
      · simp only [c_aug, ite_eq_right hk, add_zero, Complex.ofReal_re]
        dsimp only [M_tot]; nlinarith [hRc_nn, hM]
    have hc_aug_im (n : ℕ) (k : Fin (S n).steps) (ω : Ω) :
        ∑ j : Fin m, (c_aug n k ω j).im ^ 2 ≤ L_c ^ 2 := by
      by_cases hk : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
      · simp only [c_aug, ite_eq_left hk, Complex.add_im, Complex.ofReal_im, zero_add]
        exact le_of_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      · simp only [c_aug, ite_eq_right hk, add_zero, Complex.ofReal_im,
          zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
        exact sq_nonneg L_c
    have hFn_eq (n : ℕ) :
        F_n n = fun ω ↦
          Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) *
          Complex.exp (∑ k : Fin (S n).steps,
            ((∑ j : Fin m, c_aug n k ω j *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
              (∑ j : Fin m, (c_aug n k ω j) ^ 2) / 2)) := by
      ext ω; dsimp only [F_n, Z_n, Wt_inc, c_aug]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      obtain ⟨Ku, hKu⟩ := hmem_u n
      obtain ⟨Kv, hKv⟩ := hmem_v n
      have htel_W : ∀ j : Fin m, W j v ω - W j u ω =
          ∑ k : Fin (S n).steps,
            if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
              W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω else 0 := by
        intro j
        have hsum_range : ∀ d : ℕ, (hd : d ≤ (S n).steps) →
            ∑ k ∈ Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < d),
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) =
            W j ((S n).grid ⟨d, by omega⟩) ω - W j ((S n).grid ⟨0, by omega⟩) ω := by
          intro d hd; induction d with
          | zero => simp
          | succ r ih =>
            let idx : Fin (S n).steps := ⟨r, hd⟩
            have hf : Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < r + 1) =
                insert idx (Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < r)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              exact ⟨fun hk ↦ if h : k.val = r then Or.inl (Fin.ext h) else Or.inr (by omega),
                fun h ↦ by
            rcases h with rfl | hk <;> [exact Nat.lt_succ_self r; exact Nat.lt_succ_of_lt hk]⟩
            rw [hf, Finset.sum_insert (by simp [idx]), ih (by omega)]
            change (W j ((S n).grid ⟨r + 1, _⟩) ω - W j ((S n).grid ⟨r, _⟩) ω) +
              (W j ((S n).grid ⟨r, _⟩) ω - W j ((S n).grid ⟨0, _⟩) ω) = _; ring
        have h1 := hsum_range Kv.val (Nat.le_of_lt_succ Kv.isLt)
        have h2 := hsum_range Ku.val (Nat.le_of_lt_succ Ku.isLt)
        have hKuv : Ku.val ≤ Kv.val := by
          by_contra hlt; push Not at hlt
          have := (S n).grid_mono hlt.le
          rw [hKu, hKv] at this
          exact absurd (le_antisymm huv this) huv_eq
        have heq_f : ∑ k : Fin (S n).steps,
            (if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
              W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < Kv.val),
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) -
            ∑ k ∈ Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < Ku.val),
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h1k : k.val < Kv.val
          · by_cases h2k : k.val < Ku.val
            · rw [ite_eq_left h1k, ite_eq_left h2k, sub_self]
              by_cases hcond : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
              · rw [ite_eq_left hcond]
                have he1 : (S n).grid k.castSucc = u :=
                  le_antisymm (hKu ▸ (S n).grid_mono h2k.le) hcond.1
                have he2 : (S n).grid k.succ = u :=
                  le_antisymm (hKu ▸ (S n).grid_mono (show k.val + 1 ≤ Ku.val by omega))
                    (hcond.1.trans ((S n).grid_mono k.castSucc_le_succ))
                rw [he1, he2, sub_self]
              · rw [ite_eq_right hcond]
            · rw [ite_eq_left h1k, ite_eq_right h2k, sub_zero,
                ite_eq_left ⟨hKu ▸ (S n).grid_mono (Nat.le_of_not_lt h2k),
                  hKv ▸ (S n).grid_mono (show k.val + 1 ≤ Kv.val by omega)⟩]
          · rw [ite_eq_right h1k, ite_eq_right (by omega : ¬ k.val < Ku.val), sub_self]
            by_cases hcond : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
            · rw [ite_eq_left hcond]
              have he1 : (S n).grid k.succ = v :=
                le_antisymm hcond.2 (hKv ▸ (S n).grid_mono (by omega : Kv.val ≤ k.val + 1))
              have he2 : (S n).grid k.castSucc = v :=
                le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hcond.2)
                  (hKv ▸ (S n).grid_mono (Nat.le_of_not_lt h1k))
              rw [he1, he2, sub_self]
            · rw [ite_eq_right hcond]
        rw [heq_f, h1, h2]
        change W j v ω - W j u ω = (W j ((S n).grid Kv) ω - _) - (W j ((S n).grid Ku) ω - _)
        rw [hKv, hKu]; ring
      have htel_dt : (v - u : ℝ≥0) =
          ∑ k : Fin (S n).steps,
            if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) else 0 := by
        have hsum_range : ∀ d : ℕ, (hd : d ≤ (S n).steps) →
            ∑ k ∈ Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < d),
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) =
            ((S n).grid ⟨d, by omega⟩ : ℝ) := by
          intro d hd; induction d with
          | zero => simp [(S n).grid_zero]
          | succ r ih =>
            let idx : Fin (S n).steps := ⟨r, hd⟩
            have hf : Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < r + 1) =
                insert idx (Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < r)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              exact ⟨fun hk ↦ if h : k.val = r then Or.inl (Fin.ext h) else Or.inr (by omega),
                fun h ↦ by
            rcases h with rfl | hk <;> [exact Nat.lt_succ_self r; exact Nat.lt_succ_of_lt hk]⟩
            rw [hf, Finset.sum_insert (by simp [idx]), ih (by omega),
              NNReal.coe_sub ((S n).grid_mono idx.castSucc_le_succ)]
            change ((S n).grid ⟨r + 1, _⟩ : ℝ) - ((S n).grid ⟨r, _⟩ : ℝ) +
              ((S n).grid ⟨r, _⟩ : ℝ) = _; ring
        have h1 := hsum_range Kv.val (Nat.le_of_lt_succ Kv.isLt)
        have h2 := hsum_range Ku.val (Nat.le_of_lt_succ Ku.isLt)
        have hKuv : Ku.val ≤ Kv.val := by
          by_contra hlt; push Not at hlt
          have := (S n).grid_mono hlt.le; rw [hKu, hKv] at this
          exact absurd (le_antisymm huv this) huv_eq
        rw [NNReal.coe_sub huv, show (v : ℝ) - (u : ℝ) = ((S n).grid Kv : ℝ) - ((S n).grid Ku : ℝ)
          by rw [hKv, hKu]]
        rw [← h1, ← h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1k : k.val < Kv.val
        · by_cases h2k : k.val < Ku.val
          · rw [ite_eq_left h1k, ite_eq_left h2k, sub_self]
            by_cases hcond : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
            · rw [ite_eq_left hcond]
              have he1 : (S n).grid k.castSucc = u :=
                le_antisymm (hKu ▸ (S n).grid_mono h2k.le) hcond.1
              have he2 : (S n).grid k.succ = u :=
                le_antisymm (hKu ▸ (S n).grid_mono (show k.val + 1 ≤ Ku.val by omega))
                  (hcond.1.trans ((S n).grid_mono k.castSucc_le_succ))
              rw [he1, he2, tsub_self, NNReal.coe_zero]
            · rw [ite_eq_right hcond]
          · rw [ite_eq_left h1k, ite_eq_right h2k, sub_zero,
              ite_eq_left ⟨hKu ▸ (S n).grid_mono (Nat.le_of_not_lt h2k),
                hKv ▸ (S n).grid_mono (show k.val + 1 ≤ Kv.val by omega)⟩]
        · rw [ite_eq_right h1k, ite_eq_right (by omega : ¬ k.val < Ku.val), sub_self]
          by_cases hcond : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
          · rw [ite_eq_left hcond]
            have he1 : (S n).grid k.succ = v :=
              le_antisymm hcond.2 (hKv ▸ (S n).grid_mono (by omega : Kv.val ≤ k.val + 1))
            have he2 : (S n).grid k.castSucc = v :=
              le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hcond.2)
                (hKv ▸ (S n).grid_mono (Nat.le_of_not_lt h1k))
            rw [he1, he2, tsub_self, NNReal.coe_zero]
          · rw [ite_eq_right hcond]
      have hT_le (k : Fin (S n).steps) : (S n).grid k.succ ≤ T :=
        ((S n).grid_mono (Fin.le_last _)).trans_eq (S n).grid_last
      simp_rw [ite_eq_left (hT_le _), htel_W]
      have hdt_c : ((v - u : ℝ≥0) : ℂ) =
          ∑ k : Fin (S n).steps,
            if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) else 0 := by
        have h1 : (((v - u : ℝ≥0) : ℝ) : ℂ) =
            ((∑ k : Fin (S n).steps,
              if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
                (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) else 0 : ℝ) : ℂ) :=
          congrArg Complex.ofReal htel_dt
        rw [Complex.ofReal_sum] at h1
        refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        split_ifs <;> simp
      rw [hdt_c, Finset.sum_mul, Finset.sum_div]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      have h_lhs_rw :
          ∑ x : Fin m, ∑ x_1 : Fin (S n).steps,
              ((S n).coeff x_1 ω x : ℂ) *
                ((W x ((S n).grid x_1.succ) ω : ℂ) - (W x ((S n).grid x_1.castSucc) ω : ℂ)) -
            ∑ x : Fin (S n).steps, ∑ x_1 : Fin m,
              (1 / 2 : ℂ) * ((((S n).grid x.succ - (S n).grid x.castSucc : ℝ≥0) : ℂ) *
                ((S n).coeff x ω x_1 : ℂ) ^ 2) +
            ∑ x : Fin m, c x *
              (∑ i : Fin (S n).steps,
                (if u ≤ (S n).grid i.castSucc ∧ (S n).grid i.succ ≤ v then
                  ((W x ((S n).grid i.succ) ω - W x ((S n).grid i.castSucc) ω : ℝ) : ℂ)
                else 0) -
              ∑ i : Fin (S n).steps,
                (if u ≤ (S n).grid i.castSucc ∧ (S n).grid i.succ ≤ v then
                  ((((S n).grid i.succ - (S n).grid i.castSucc : ℝ≥0) : ℝ) *
                    (S n).coeff i ω x : ℝ)
                else 0)) =
          ∑ k : Fin (S n).steps, ∑ j : Fin m,
            (((S n).coeff k ω j : ℂ) *
                ((W j ((S n).grid k.succ) ω : ℂ) - (W j ((S n).grid k.castSucc) ω : ℂ)) -
              (1 / 2 : ℂ) * ((((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                ((S n).coeff k ω j : ℂ) ^ 2) +
              c j * ((if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
                  ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)
                else 0) -
                (if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
                  ((((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                    (S n).coeff k ω j : ℝ)
                else 0))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.ofReal_sum,
          Finset.mul_sum, mul_sub]
        have h1 : ∑ x : Fin m, ∑ x_1 : Fin (S n).steps,
            ((S n).coeff x_1 ω x : ℂ) * (W x ((S n).grid x_1.succ) ω : ℂ) =
            ∑ x_1, ∑ x, ((S n).coeff x_1 ω x : ℂ) * (W x ((S n).grid x_1.succ) ω : ℂ) :=
          Finset.sum_comm
        have h2 : ∑ x : Fin m, ∑ x_1 : Fin (S n).steps,
            ((S n).coeff x_1 ω x : ℂ) * (W x ((S n).grid x_1.castSucc) ω : ℂ) =
            ∑ x_1, ∑ x, ((S n).coeff x_1 ω x : ℂ) * (W x ((S n).grid x_1.castSucc) ω : ℂ) :=
          Finset.sum_comm
        have h3 : ∑ x : Fin m, ∑ i : Fin (S n).steps,
            c x * (if u ≤ (S n).grid i.castSucc ∧ (S n).grid i.succ ≤ v then
              ((W x ((S n).grid i.succ) ω - W x ((S n).grid i.castSucc) ω : ℝ) : ℂ) else 0) =
            ∑ i : Fin (S n).steps, ∑ x : Fin m,
              c x * (if u ≤ (S n).grid i.castSucc ∧ (S n).grid i.succ ≤ v then
                ((W x ((S n).grid i.succ) ω - W x ((S n).grid i.castSucc) ω : ℝ) : ℂ) else 0) :=
          Finset.sum_comm
        have h4 : ∑ x : Fin m, ∑ i : Fin (S n).steps,
            c x * ((if u ≤ (S n).grid i.castSucc ∧ (S n).grid i.succ ≤ v then
              (((S n).grid i.succ - (S n).grid i.castSucc : ℝ≥0) : ℝ) * (S n).coeff i ω x
            else 0 : ℝ) : ℂ) =
            ∑ i : Fin (S n).steps, ∑ x : Fin m,
              c x * ((if u ≤ (S n).grid i.castSucc ∧ (S n).grid i.succ ≤ v then
                (((S n).grid i.succ - (S n).grid i.castSucc : ℝ≥0) : ℝ) * (S n).coeff i ω x
              else 0 : ℝ) : ℂ) :=
          Finset.sum_comm
        rw [h1, h2, h3, h4]
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] at h_lhs_rw ⊢
      simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero] at h_lhs_rw ⊢
      simp only [Complex.ofReal_sub] at h_lhs_rw ⊢
      rw [h_lhs_rw]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hc : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v <;>
        simp [hc, add_sq] <;> ring
    -- Uniform `L²` bound on `F_n` via `setIntegral_cexp_eq` on `2 * Re(c_aug n)`
    have hFn_l2 (n : ℕ) :
        Integrable (fun ω ↦ ‖F_n n ω‖ ^ 2) μ ∧
        ∫ ω, ‖F_n n ω‖ ^ 2 ∂μ ≤ Real.exp ((M_tot ^ 2 + L_c ^ 2 + 2 * R_c ^ 2) * (T : ℝ)) := by
      have hnorm_sq (ω : Ω) : ‖F_n n ω‖ ^ 2 ≤
          Real.exp ((M_tot ^ 2 + L_c ^ 2 + 2 * R_c ^ 2) * (T : ℝ)) *
          Real.exp (∑ k : Fin (S n).steps,
            ((∑ j : Fin m, (2 * (c_aug n k ω j).re) *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, (2 * (c_aug n k ω j).re) ^ 2) / 2)) := by
        rw [hFn_eq n, norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add,
          ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hre_c : (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2).re =
            ((v - u : ℝ≥0) : ℝ) * (∑ j : Fin m, ((c j).re ^ 2 - (c j).im ^ 2)) / 2 := by
          rw [show ((v - u : ℝ≥0) : ℂ) = (((v - u : ℝ≥0) : ℝ) : ℂ) from rfl]
          simp [Complex.mul_re, Complex.re_sum, sq]
        have hre_k (k : Fin (S n).steps) :
            ((∑ j : Fin m, c_aug n k ω j *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
              (∑ j : Fin m, (c_aug n k ω j) ^ 2) / 2).re =
            (∑ j : Fin m, (c_aug n k ω j).re *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, ((c_aug n k ω j).re ^ 2 - (c_aug n k ω j).im ^ 2)) / 2 := by
          simp [Complex.sub_re, Complex.mul_re, Complex.re_sum, sq]
        rw [Complex.re_sum]; simp_rw [hre_k, hre_c]
        have htel := sum_grid_dt (S n).grid (S n).grid_mono (S n).grid_zero (S n).grid_last
        have hsum_re : ∑ k : Fin (S n).steps,
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, (c_aug n k ω j).re ^ 2) ≤ M_tot ^ 2 * (T : ℝ) :=
          (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hc_aug_re n k ω) (NNReal.coe_nonneg _)).trans_eq
            (by rw [← Finset.sum_mul, htel, mul_comm])
        have hsum_im : ∑ k : Fin (S n).steps,
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, (c_aug n k ω j).im ^ 2) ≤ L_c ^ 2 * (T : ℝ) :=
          (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hc_aug_im n k ω) (NNReal.coe_nonneg _)).trans_eq
            (by rw [← Finset.sum_mul, htel, mul_comm])
        have hvu_le : ((v - u : ℝ≥0) : ℝ) ≤ (T : ℝ) := by
          have : (v : ℝ) ≤ (T : ℝ) := hvT
          rw [NNReal.coe_sub huv]; linarith [NNReal.coe_nonneg u]
        have hc_le : ((v - u : ℝ≥0) : ℝ) * (∑ j : Fin m, ((c j).re ^ 2 - (c j).im ^ 2)) ≤
            R_c ^ 2 * (T : ℝ) := by
          calc _ ≤ ((v - u : ℝ≥0) : ℝ) * R_c ^ 2 :=
                mul_le_mul_of_nonneg_left (by
                  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
                  exact Finset.sum_le_sum fun j _ ↦ by linarith [sq_nonneg (c j).im])
                  (NNReal.coe_nonneg _)
            _ ≤ (T : ℝ) * R_c ^ 2 := mul_le_mul_of_nonneg_right hvu_le (sq_nonneg R_c)
            _ = R_c ^ 2 * (T : ℝ) := mul_comm _ _
        have h2r (k : Fin (S n).steps) :
            ∑ j : Fin m, (2 * (c_aug n k ω j).re) ^ 2 =
              4 * ∑ j : Fin m, (c_aug n k ω j).re ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2w (k : Fin (S n).steps) :
            ∑ j : Fin m, (2 * (c_aug n k ω j).re) *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) =
            2 * ∑ j : Fin m, (c_aug n k ω j).re *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [h2r, h2w, Finset.sum_sub_distrib]
        have hsimp1 : ∑ k : Fin (S n).steps,
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (4 * ∑ j : Fin m, (c_aug n k ω j).re ^ 2) / 2 =
            2 * ∑ k : Fin (S n).steps,
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                ∑ j : Fin m, (c_aug n k ω j).re ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsimp1]
        have hsimp2 (k : Fin (S n).steps) :
            ∑ j : Fin m, ((c_aug n k ω j).re ^ 2 - (c_aug n k ω j).im ^ 2) =
              ∑ j : Fin m, (c_aug n k ω j).re ^ 2 - ∑ j : Fin m, (c_aug n k ω j).im ^ 2 :=
          Finset.sum_sub_distrib _ _
        have h_eq1 : ∑ k : Fin (S n).steps,
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, (c_aug n k ω j).re ^ 2 - ∑ j : Fin m, (c_aug n k ω j).im ^ 2) / 2 =
            (∑ k : Fin (S n).steps,
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                ∑ j : Fin m, (c_aug n k ω j).re ^ 2 -
            ∑ k : Fin (S n).steps,
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                ∑ j : Fin m, (c_aug n k ω j).im ^ 2) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
          exact congrArg (· / 2) (Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _)
        have hRnn : 0 ≤ R_c ^ 2 * (T : ℝ) := mul_nonneg (sq_nonneg R_c) T.coe_nonneg
        have h_wsum :
            2 * (∑ k : Fin (S n).steps, ∑ j : Fin m, (c_aug n k ω j).re *
                (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) -
              ∑ k : Fin (S n).steps, (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                (∑ j : Fin m, (c_aug n k ω j).re ^ 2 - ∑ j : Fin m, (c_aug n k ω j).im ^ 2) / 2) =
            2 * ∑ k : Fin (S n).steps, ∑ j : Fin m, (c_aug n k ω j).re *
                (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) -
              ∑ k : Fin (S n).steps, (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                ∑ j : Fin m, (c_aug n k ω j).re ^ 2 +
              ∑ k : Fin (S n).steps, (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                ∑ j : Fin m, (c_aug n k ω j).im ^ 2 := by
          rw [h_eq1]; ring
        rw [← Finset.mul_sum]
        have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2c, mul_add, h_wsum, add_mul, add_mul, mul_assoc (2 : ℝ)]
        have hcancel : 2 * (((v - u : ℝ≥0) : ℝ) *
            (∑ x : Fin m, (c x).re ^ 2 - ∑ x : Fin m, (c x).im ^ 2) / 2) =
            ((v - u : ℝ≥0) : ℝ) * ∑ j : Fin m, ((c j).re ^ 2 - (c j).im ^ 2) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hcancel]
        linarith [hsum_re, hsum_im, hc_le, hRnn]
      let W_n (ω : Ω) : ℝ := Real.exp (∑ k : Fin (S n).steps,
        ((∑ j : Fin m, (2 * (c_aug n k ω j).re) *
          (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)) -
        (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
          (∑ j : Fin m, (2 * (c_aug n k ω j).re) ^ 2) / 2))
      have hW_one : ∫ ω, W_n ω ∂μ = 1 := by
        have h := (S n).setIntegral_cexp_eq hW
          (fun k ω j ↦ ((2 * (c_aug n k ω j).re : ℝ) : ℂ))
          (fun k j ↦ Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul (Complex.continuous_re.measurable.comp
              ((Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j)).add
                measurable_const))))
          (show 0 ≤ 2 * M_tot by linarith) le_rfl
          (fun k ω ↦ by
            simp only [Complex.ofReal_re]
            calc ∑ j : Fin m, (2 * (c_aug n k ω j).re) ^ 2
                = 4 * ∑ j : Fin m, (c_aug n k ω j).re ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ 4 * M_tot ^ 2 := mul_le_mul_of_nonneg_left (hc_aug_re n k ω) (by norm_num)
              _ = (2 * M_tot) ^ 2 := by ring)
          (fun _ _ ↦ by simp) 0 (Nat.zero_le _) MeasurableSet.univ
        have heq : (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps, if 0 ≤ k.val then
            (∑ j : Fin m, ((2 * (c_aug n k ω j).re : ℝ) : ℂ) *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                (∑ j : Fin m, ((2 * (c_aug n k ω j).re : ℝ) : ℂ) ^ 2) / 2 else 0)) =
            fun ω ↦ (W_n ω : ℂ) := by
          ext ω; rw [Complex.ofReal_exp]; congr 1
          simp only [Nat.zero_le, ite_true]; push_cast; rfl
        rw [setIntegral_univ, heq, probReal_univ] at h
        have hW_c_i : Integrable (fun ω ↦ (W_n ω : ℂ)) μ := by
          by_contra hni; exact absurd (integral_undef hni) (by rw [h]; norm_num)
        have hW_r_i : Integrable W_n μ :=
          (Complex.reCLM.integrable_comp hW_c_i).congr (ae_of_all _ fun _ ↦ rfl)
        have h1 := congrArg Complex.re (show ((∫ ω, W_n ω ∂μ : ℝ) : ℂ) = 1 by
          rw [← Complex.ofRealCLM_apply,
            ← Complex.ofRealCLM.integral_comp_comm hW_r_i]; exact h)
        simpa using h1
      have hW_i : Integrable W_n μ := by
        by_contra hni; exact absurd (integral_undef hni) (by rw [hW_one]; norm_num)
      have hFn_sm : StronglyMeasurable (F_n n) := by
        refine (Complex.continuous_ofReal.comp_stronglyMeasurable ?_).mul
          (Complex.continuous_exp.comp_stronglyMeasurable ?_)
        · exact (Real.continuous_exp.measurable.comp
            ((Finset.measurable_sum _ fun k _ ↦ by
              split_ifs
              · exact Finset.measurable_sum _ fun j _ ↦
                  (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).mul
                    ((hW.measurable j ((S n).grid k.succ)).sub
                      (hW.measurable j ((S n).grid k.castSucc)))
              · exact measurable_const).sub
              (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
                split_ifs
                · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                    (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)
                · exact measurable_const)))).stronglyMeasurable
        · exact (Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (((hW.measurable j v).sub (hW.measurable j u)).sub
                (Finset.measurable_sum _ fun k _ ↦ by
                  split_ifs
                  · exact measurable_const.mul (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl)
                  · exact measurable_const)))).stronglyMeasurable
      have hFi : Integrable (fun ω ↦ ‖F_n n ω‖ ^ 2) μ :=
        (hW_i.const_mul _).mono' (hFn_sm.norm.pow 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hnorm_sq ω)
      refine ⟨hFi, ?_⟩
      calc ∫ ω, ‖F_n n ω‖ ^ 2 ∂μ
          ≤ ∫ ω, Real.exp ((M_tot ^ 2 + L_c ^ 2 + 2 * R_c ^ 2) * (T : ℝ)) * W_n ω ∂μ :=
            integral_mono hFi (hW_i.const_mul _) hnorm_sq
        _ = _ := by rw [integral_const_mul, hW_one, mul_one]
    -- Step-integral identity: `∫ in A, F_n n = (∫ in A, Z_n T n) * cexp((v - u) ∑ c² / 2)`
    have hstep_id (n : ℕ) :
        ∫ ω in A, F_n n ω ∂μ =
          (∫ ω in A, (Z_n T n ω : ℂ) ∂μ) *
            Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) := by
      obtain ⟨Ku, hKu⟩ := hmem_u n
      rw [hFn_eq n, integral_const_mul, mul_comm]
      congr 1
      have h1 := (S n).setIntegral_cexp_eq hW (c_aug n)
        (fun k j ↦ (Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j)).add
          measurable_const)
        hMtot_nn hLc_nn (hc_aug_re n) (hc_aug_im n)
        Ku.val (Nat.le_of_lt_succ Ku.isLt) (hKu.symm ▸ hA)
      -- Split `exp(∑_{k} Δ_k)` at `Ku`, matching `Z_n u n` on `k < Ku`!
      have h_Z_id : ∫ ω in A, (Z_n T n ω : ℂ) ∂μ = ∫ ω in A, (Z_n u n ω : ℂ) ∂μ := by
        let past (ω : Ω) : ℂ := A.indicator (fun ω ↦ (Z_n u n ω : ℂ)) ω
        let curr (ω : Ω) : ℂ := Complex.exp (∑ k : Fin (S n).steps, if Ku.val ≤ k.val then
          (∑ j : Fin m, ((S n).coeff k ω j : ℂ) *
            ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
            (∑ j : Fin m, ((S n).coeff k ω j : ℂ) ^ 2) / 2 else 0)
        have hsplit (ω : Ω) : A.indicator (fun ω ↦ (Z_n T n ω : ℂ)) ω = past ω * curr ω := by
          by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω, past, curr, Z_n, Complex.ofReal_exp,
              ← Complex.exp_add]; congr 1
            have hT_le (k : Fin (S n).steps) : (S n).grid k.succ ≤ T :=
              ((S n).grid_mono (Fin.le_last _)).trans_eq (S n).grid_last
            simp only [ite_eq_left (hT_le _), Finset.mul_sum, Complex.ofReal_sub,
              Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
              Complex.ofReal_one, Complex.ofReal_ofNat]
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hlt : k.val < Ku.val
            · have hle_u : (S n).grid k.succ ≤ u :=
                hKu ▸ (S n).grid_mono (show k.val + 1 ≤ Ku.val by omega)
              simp only [ite_eq_left hle_u, ite_eq_right (not_le.mpr hlt), Complex.ofReal_sum,
                Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
                Finset.sum_sub_distrib, Finset.mul_sum]; ring
            · have hge : Ku.val ≤ k.val := Nat.le_of_not_lt hlt
              rw [ite_eq_left hge]
              by_cases hle : (S n).grid k.succ ≤ u
              · have e1 : (S n).grid k.succ = u :=
                  le_antisymm hle (hKu ▸ (S n).grid_mono (by omega : Ku.val ≤ k.val + 1))
                have e2 : (S n).grid k.castSucc = u :=
                  le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hle)
                    (hKu ▸ (S n).grid_mono hge)
                simp [e1, e2]
              · simp only [ite_eq_right hle, Finset.sum_div, Complex.ofReal_zero, mul_zero,
                  sub_zero, zero_add, Finset.sum_sub_distrib]
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · simp [past, hω]
        have hpast_sm : StronglyMeasurable[ℱ ((S n).grid Ku)] past := by
          rw [hKu]
          refine (Complex.continuous_ofReal.comp_stronglyMeasurable
            (Real.continuous_exp.comp_stronglyMeasurable ?_)).indicator hA
          refine (Measurable.sub ?_ (measurable_const.mul ?_)).stronglyMeasurable
          · exact Finset.measurable_sum Finset.univ fun k _ ↦ by
              split_ifs with hle
              · exact Finset.measurable_sum Finset.univ fun j _ ↦
                  (((S n).coeff_meas k j).mono
                    (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle)) le_rfl).mul
                    ((((hW.brownian j).stronglyAdapted ((S n).grid k.succ)).mono
                      (ℱ.mono hle)).measurable.sub
                      (((hW.brownian j).stronglyAdapted ((S n).grid k.castSucc)).mono
                        (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle))).measurable)
              · exact measurable_const
          · exact Finset.measurable_sum Finset.univ fun k _ ↦ by
              split_ifs with hle
              · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
                  (((S n).coeff_meas k j).mono
                    (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle)) le_rfl).pow_const 2)
              · exact measurable_const
        have hcurr_one (B : Set Ω) (hB : MeasurableSet[ℱ ((S n).grid Ku)] B) :=
          (S n).setIntegral_cexp_eq hW (fun k ω j ↦ ((S n).coeff k ω j : ℂ))
            (fun k j ↦ Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j))
            hM le_rfl (fun k ω ↦ by simpa [hSb n] using (S n).coeff_bound k ω)
            (fun _ _ ↦ by simp) Ku.val (Nat.le_of_lt_succ Ku.isLt) hB
        have hcurr_i : Integrable curr μ := by
          have h1 := hcurr_one Set.univ MeasurableSet.univ
          rw [setIntegral_univ, probReal_univ] at h1
          by_contra hni; exact absurd (integral_undef hni) (by rw [h1]; norm_num)
        have hprod_i : Integrable (fun ω ↦ past ω * curr ω) μ :=
          ((hZ_n_int T n).indicator (ℱ.le u A hA)).congr (ae_of_all _ hsplit)
        have hpast_i : Integrable past μ := (hZ_n_int u n).indicator (ℱ.le u A hA)
        rw [← integral_indicator (ℱ.le u A hA), ← integral_indicator (ℱ.le u A hA)]
        exact (integral_congr_ae (ae_of_all _ hsplit)).trans
          (integral_mul_eq_of_setIntegral_one (ℱ.le _) hpast_sm hpast_i hcurr_i hprod_i hcurr_one)
      -- Same pull-out for `c_aug n`!
      rw [h_Z_id]
      let past (ω : Ω) : ℂ := A.indicator (fun ω ↦ (Z_n u n ω : ℂ)) ω
      let curr (ω : Ω) : ℂ := Complex.exp (∑ k : Fin (S n).steps, if Ku.val ≤ k.val then
        (∑ j : Fin m, c_aug n k ω j *
          ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
        (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
          (∑ j : Fin m, (c_aug n k ω j) ^ 2) / 2 else 0)
      have hsplit (ω : Ω) : A.indicator (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps,
          ((∑ j : Fin m, c_aug n k ω j *
            ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
            (∑ j : Fin m, (c_aug n k ω j) ^ 2) / 2))) ω = past ω * curr ω := by
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω, past, curr, Z_n, Complex.ofReal_exp,
            ← Complex.exp_add]; congr 1
          simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
            Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
            Finset.sum_sub_distrib, Finset.mul_sum]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hlt : k.val < Ku.val
          · by_cases hzero : (S n).grid k.castSucc = u
            · have he2 : (S n).grid k.succ = u :=
                le_antisymm (hKu ▸ (S n).grid_mono (show k.val + 1 ≤ Ku.val by omega))
                  (hzero.symm.le.trans ((S n).grid_mono k.castSucc_le_succ))
              simp only [hzero, he2, c_aug, sub_self, mul_zero, Finset.sum_const_zero]
              simp [huv]
            · have hnot' : ¬ (u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v) := fun hc ↦
                hzero (le_antisymm (hKu ▸ (S n).grid_mono hlt.le) hc.1)
              have hle_u : (S n).grid k.succ ≤ u :=
                hKu ▸ (S n).grid_mono (show k.val + 1 ≤ Ku.val by omega)
              simp only [c_aug, hnot', not_le.mpr hlt, hle_u, ite_true, ite_false, add_zero]
              push_cast; rw [div_eq_mul_inv, mul_comm, one_div]
          · have hge : Ku.val ≤ k.val := Nat.le_of_not_lt hlt
            rw [ite_eq_left hge]
            by_cases hle : (S n).grid k.succ ≤ u
            · have e1 : (S n).grid k.succ = u :=
                le_antisymm hle (hKu ▸ (S n).grid_mono (by omega : Ku.val ≤ k.val + 1))
              have e2 : (S n).grid k.castSucc = u :=
                le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hle)
                  (hKu ▸ (S n).grid_mono hge)
              simp [e1, e2]
            · simp [hle, Finset.sum_div]
        · simp [past, hω]
      have hpast_sm : StronglyMeasurable[ℱ ((S n).grid Ku)] past := by
        rw [hKu]
        refine (Complex.continuous_ofReal.comp_stronglyMeasurable
          (Real.continuous_exp.comp_stronglyMeasurable ?_)).indicator hA
        exact ((Finset.measurable_sum _ fun k _ ↦ by
          split_ifs with hle
          · exact Finset.measurable_sum _ fun j _ ↦
              (((S n).coeff_meas k j).mono
                (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle)) le_rfl).mul
                (((hW.brownian j).stronglyAdapted ((S n).grid k.succ) |>.mono
                    (ℱ.mono hle)).measurable.sub
                  (((hW.brownian j).stronglyAdapted ((S n).grid k.castSucc)).mono
                    (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle))).measurable)
          · exact measurable_const).sub
          (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
            split_ifs with hle
            · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                (((S n).coeff_meas k j).mono
                  (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle)) le_rfl).pow_const 2)
            · exact measurable_const))).stronglyMeasurable
      have hcurr_one (B : Set Ω) (hB : MeasurableSet[ℱ ((S n).grid Ku)] B) :=
        (S n).setIntegral_cexp_eq hW (c_aug n)
          (fun k j ↦ (Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j)).add
            measurable_const)
          hMtot_nn hLc_nn (hc_aug_re n) (hc_aug_im n) Ku.val (Nat.le_of_lt_succ Ku.isLt) hB
      have hcurr_i : Integrable curr μ := by
        have h1 := hcurr_one Set.univ MeasurableSet.univ
        rw [setIntegral_univ, probReal_univ] at h1
        by_contra hni; exact absurd (integral_undef hni) (by rw [h1]; norm_num)
      have hprod_i : Integrable (fun ω ↦ past ω * curr ω) μ := by
        have h1 := (S n).setIntegral_cexp_eq hW (c_aug n)
          (fun k j ↦ (Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j)).add
            measurable_const)
          hMtot_nn hLc_nn (hc_aug_re n) (hc_aug_im n) 0 (Nat.zero_le _) MeasurableSet.univ
        rw [setIntegral_univ, probReal_univ] at h1
        simp only [Nat.zero_le, ite_true] at h1
        have hFi : Integrable (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps,
            ((∑ j : Fin m, c_aug n k ω j *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
              (∑ j : Fin m, (c_aug n k ω j) ^ 2) / 2))) μ := by
          by_contra hni; exact absurd (integral_undef hni) (by rw [h1]; norm_num)
        exact (hFi.indicator (ℱ.le u A hA)).congr (ae_of_all _ hsplit)
      have hpast_i : Integrable past μ := (hZ_n_int u n).indicator (ℱ.le u A hA)
      rw [← integral_indicator (ℱ.le u A hA), ← integral_indicator (ℱ.le u A hA)]
      exact (integral_congr_ae (ae_of_all _ hsplit)).trans
        (integral_mul_eq_of_setIntegral_one (ℱ.le _) hpast_sm hpast_i hcurr_i hprod_i hcurr_one)
    -- Pass to the limit via `tendsto_integral_norm_sub_of_l2_bound`
    have h_ae_F : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F_n n ω) atTop (𝓝 (F_lim ω)) := by
      filter_upwards [h_ae_t T le_rfl hmem_T,
        ae_all_iff.mpr fun j ↦ h_lin_ae u (huv.trans hvT) j,
        ae_all_iff.mpr fun j ↦ h_lin_ae v hvT j,
        ae_all_iff.mpr hθ_cl_eq_ae] with ω hZω hlu hlv hcl
      have hWt_tend (j : Fin m) : Tendsto (fun n ↦ Wt_inc n ω j) atTop
          (𝓝 (Wt j v ω - Wt j u ω)) := by
        have hdiff_tend := (hlv j).sub (hlu j)
        have h_rew (n : ℕ) :
            ∑ k : Fin (S n).steps,
              (if u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v then
                (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) * (S n).coeff k ω j
              else 0) =
            (∫ s in Ioc (0 : ℝ≥0) v, (S n).eval j s ω ∂timeMeasure) -
            (∫ s in Ioc (0 : ℝ≥0) u, (S n).eval j s ω ∂timeMeasure) := by
          obtain ⟨Ku, hKu⟩ := hmem_u n
          obtain ⟨Kv, hKv⟩ := hmem_v n
          rw [← hKv, ← hKu, (S n).integral_eval_eq j Kv ω, (S n).integral_eval_eq j Ku ω,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h1k : k.val < Kv.val
          · by_cases h2k : k.val < Ku.val
            · rw [ite_eq_left h1k, ite_eq_left h2k, sub_self]
              by_cases hc : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
              · have he1 : (S n).grid k.castSucc = u :=
                  le_antisymm (hKu ▸ (S n).grid_mono h2k.le) hc.1
                have he2 : (S n).grid k.succ = u :=
                  le_antisymm (hKu ▸ (S n).grid_mono (show k.val + 1 ≤ Ku.val by omega))
                    (hc.1.trans ((S n).grid_mono k.castSucc_le_succ))
                have hc' : (S n).grid Ku ≤ (S n).grid k.castSucc ∧
                    (S n).grid k.succ ≤ (S n).grid Kv := by rwa [hKu, hKv]
                rw [ite_eq_left hc', he1, he2, tsub_self, NNReal.coe_zero, zero_mul]
              · have hc' : ¬((S n).grid Ku ≤ (S n).grid k.castSucc ∧
                    (S n).grid k.succ ≤ (S n).grid Kv) := by rwa [hKu, hKv]
                rw [ite_eq_right hc']
            · have h_ge_u : (S n).grid Ku ≤ (S n).grid k.castSucc :=
                (S n).grid_mono (Nat.le_of_not_lt h2k)
              have h_le_v : (S n).grid k.succ ≤ (S n).grid Kv :=
                (S n).grid_mono (show k.val + 1 ≤ Kv.val by omega)
              rw [ite_eq_left h1k, ite_eq_right h2k, sub_zero, ite_eq_left ⟨h_ge_u, h_le_v⟩]
          · have h2k : ¬ k.val < Ku.val := fun hlt ↦ by
              have h1 : (S n).grid Kv ≤ (S n).grid k.castSucc :=
                (S n).grid_mono (show Kv.val ≤ k.val by omega)
              rw [hKv] at h1
              have h2 : (S n).grid k.castSucc ≤ u :=
                hKu ▸ (S n).grid_mono hlt.le
              exact absurd (le_antisymm huv (h1.trans h2)) huv_eq
            rw [ite_eq_right h1k, ite_eq_right h2k, sub_self]
            by_cases hc : u ≤ (S n).grid k.castSucc ∧ (S n).grid k.succ ≤ v
            · have he1 : (S n).grid k.succ = v :=
                le_antisymm hc.2 (hKv ▸ (S n).grid_mono (by omega : Kv.val ≤ k.val + 1))
              have he2 : (S n).grid k.castSucc = v :=
                le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hc.2)
                  (hKv ▸ (S n).grid_mono (Nat.le_of_not_lt h1k))
              have hc' : (S n).grid Ku ≤ (S n).grid k.castSucc ∧
                  (S n).grid k.succ ≤ (S n).grid Kv := by rwa [hKu, hKv]
              rw [ite_eq_left hc', he1, he2, tsub_self, NNReal.coe_zero, zero_mul]
            · have hc' : ¬((S n).grid Ku ≤ (S n).grid k.castSucc ∧
                  (S n).grid k.succ ≤ (S n).grid Kv) := by rwa [hKu, hKv]
              rw [ite_eq_right hc']
        have h_lim_eq : Wt j v ω - Wt j u ω =
            (W j v ω - W j u ω) -
              ((∫ s in Ioc (0 : ℝ≥0) v, θ j (s, ω) ∂timeMeasure) -
               (∫ s in Ioc (0 : ℝ≥0) u, θ j (s, ω) ∂timeMeasure)) := by
          dsimp only [Wt, girsanovDriftW]
          rw [hcl j v, hcl j u, min_eq_left hvT, min_eq_left (huv.trans hvT)]; ring
        rw [h_lim_eq]
        exact (tendsto_const_nhds.sub hdiff_tend).congr fun n ↦ by rw [← h_rew n]
      refine ((Complex.continuous_ofReal.tendsto _).comp hZω).mul
        ((Complex.continuous_exp.tendsto _).comp (tendsto_finsetSum Finset.univ fun j _ ↦
          tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hWt_tend j))))
    have hF_lim_sm : StronglyMeasurable F_lim := by
      have hWt_sm (j : Fin m) (s : ℝ≥0) : StronglyMeasurable (Wt j s) :=
        (((hW.brownian j).stronglyAdapted s).mono (ℱ.le s)).sub
          ((stronglyMeasurable_integral_Ioc_of_predictable (w := θ_cl j) (a := 0) (b := min s T)
            (hθ_cl_sm j)).mono ((ℱ.mono (min_le_left s T)).trans (ℱ.le s)))
      refine (Complex.continuous_ofReal.comp_stronglyMeasurable hZ_sm).mul
        (Complex.continuous_exp.comp_stronglyMeasurable
          (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
            stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
              ((hWt_sm j v).sub (hWt_sm j u)))))
    have h_L1_F := tendsto_integral_norm_sub_of_l2_bound (Real.exp_pos _).le
      (f := F_n) (g := F_lim)
      (fun n ↦ ((Complex.continuous_ofReal.comp_stronglyMeasurable (by
        refine Real.continuous_exp.comp_stronglyMeasurable ?_
        exact ((Finset.measurable_sum _ fun k _ ↦ by
          split_ifs
          · exact Finset.measurable_sum _ fun j _ ↦
              (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).mul
                ((hW.measurable j ((S n).grid k.succ)).sub
                  (hW.measurable j ((S n).grid k.castSucc)))
          · exact measurable_const).sub
          (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
            split_ifs
            · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)
            · exact measurable_const))).stronglyMeasurable)).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _
          fun j _ ↦ stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
            ((((hW.brownian j).stronglyAdapted v).mono (ℱ.le v)).sub
              (((hW.brownian j).stronglyAdapted u).mono (ℱ.le u))
              |>.sub (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ by
                split_ifs
                · exact stronglyMeasurable_const.mul
                    (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).stronglyMeasurable
                · exact stronglyMeasurable_const))))).aestronglyMeasurable))
      hF_lim_sm.aestronglyMeasurable (fun n ↦ (hFn_l2 n).1) (fun n ↦ (hFn_l2 n).2) h_ae_F
    have hZn_exp_l2 (n : ℕ) :
        Integrable (fun ω ↦ ‖(Z_n T n ω : ℂ)‖ ^ 2) μ ∧
        ∫ ω, ‖(Z_n T n ω : ℂ)‖ ^ 2 ∂μ ≤
          Real.exp ((M_tot ^ 2 + L_c ^ 2 + 2 * R_c ^ 2) * (T : ℝ)) := by
      let W_n (ω : Ω) : ℂ := Complex.exp (∑ k : Fin (S n).steps, if 0 ≤ k.val then
        (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) *
          ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
            (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) ^ 2) / 2 else 0)
      have h1 := (S n).setIntegral_cexp_eq hW (fun k ω j ↦ ((2 * (S n).coeff k ω j : ℝ) : ℂ))
        (fun k j ↦ Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul ((S n).coeff_meas k j)))
        (show 0 ≤ 2 * M by linarith) le_rfl
        (fun k ω ↦ by
          simp only [Complex.ofReal_re]
          have h4 : ∑ j : Fin m, (2 * (S n).coeff k ω j) ^ 2 =
              4 * ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h4]; nlinarith [hSb n, (S n).coeff_bound k ω])
        (fun _ _ ↦ by simp) 0 (Nat.zero_le _) MeasurableSet.univ
      rw [setIntegral_univ, probReal_univ, Complex.ofReal_one] at h1
      have hWi : Integrable W_n μ := by
        by_contra hni; exact absurd (integral_undef hni) (by rw [h1]; norm_num)
      have hpt (ω : Ω) : ‖(Z_n T n ω : ℂ)‖ ^ 2 ≤ Real.exp (M ^ 2 * (T : ℝ)) * (W_n ω).re := by
        have hW_re : (W_n ω).re = Real.exp (∑ k : Fin (S n).steps, if 0 ≤ k.val then
            (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) ^ 2) / 2 else 0).re := by
          dsimp only [W_n]; rw [Complex.exp_re]
          have him : (∑ k : Fin (S n).steps, if 0 ≤ k.val then
              (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) *
                ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
                (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                  (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) ^ 2) / 2 else 0).im = 0 := by
            rw [Complex.im_sum]; refine Finset.sum_eq_zero fun k _ ↦ by
              simp [Complex.sub_im, Complex.mul_im, Complex.im_sum, sq]
          rw [him, Real.cos_zero, mul_one]
        rw [hW_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hT_le (k : Fin (S n).steps) : (S n).grid k.succ ≤ T :=
          ((S n).grid_mono (Fin.le_last _)).trans_eq (S n).grid_last
        simp_rw [Nat.zero_le, ite_true, ite_eq_left (hT_le _)]
        have htel := sum_grid_dt (S n).grid (S n).grid_mono (S n).grid_zero (S n).grid_last
        have hsum_bd : ∑ k : Fin (S n).steps,
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 ≤ M ^ 2 * (T : ℝ) :=
          (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (show ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 ≤ M ^ 2 from by
                rw [← hSb n]; exact (S n).coeff_bound k ω)
              (NNReal.coe_nonneg _)).trans_eq (by rw [← Finset.sum_mul, htel, mul_comm])
        rw [Complex.re_sum]
        have hre_k (k : Fin (S n).steps) :
            ((∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
              (∑ j : Fin m, ((2 * (S n).coeff k ω j : ℝ) : ℂ) ^ 2) / 2).re =
            2 * (∑ j : Fin m, (S n).coeff k ω j *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)) -
            2 * (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, ((S n).coeff k ω j) ^ 2) := by
          simp only [Complex.sub_re, Complex.mul_re, Complex.re_sum, sq, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.div_ofNat_re,
            Finset.mul_sum, Finset.sum_div]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hre_k, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        push_cast; linarith [hsum_bd]
      have hre_one : ∫ ω, (W_n ω).re ∂μ = 1 := by
        have := congrArg Complex.re h1
        rwa [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hWi] at this
      have hsm : StronglyMeasurable (fun ω ↦ ‖(Z_n T n ω : ℂ)‖ ^ 2) :=
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (Real.continuous_exp.comp_stronglyMeasurable
            ((Finset.measurable_sum _ fun k _ ↦ by
              split_ifs
              · exact Finset.measurable_sum _ fun j _ ↦
                  (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).mul
                    ((hW.measurable j ((S n).grid k.succ)).sub
                      (hW.measurable j ((S n).grid k.castSucc)))
              · exact measurable_const).sub
              (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
                split_ifs
                · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                    (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)
                · exact measurable_const))).stronglyMeasurable)).norm.pow 2
      refine ⟨((Complex.reCLM.integrable_comp hWi).const_mul _).mono' hsm.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω), ?_⟩
      refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show M ^ 2 ≤ M_tot ^ 2 + L_c ^ 2 + 2 * R_c ^ 2 by
          dsimp only [M_tot]; nlinarith [sq_nonneg L_c, sq_nonneg R_c, mul_nonneg hM hRc_nn])
        T.coe_nonneg))
      calc ∫ ω, ‖(Z_n T n ω : ℂ)‖ ^ 2 ∂μ
          ≤ ∫ ω, Real.exp (M ^ 2 * (T : ℝ)) * (W_n ω).re ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              ((Complex.reCLM.integrable_comp hWi).const_mul _) (ae_of_all _ hpt)
        _ = Real.exp (M ^ 2 * (T : ℝ)) := by rw [integral_const_mul, hre_one, mul_one]
    have h_L1_Z := tendsto_integral_norm_sub_of_l2_bound (Real.exp_pos _).le
      (f := fun n ω ↦ (Z_n T n ω : ℂ)) (g := fun ω ↦ (doleansDadeExp hW T θ T ω : ℂ))
      (fun n ↦ (Complex.continuous_ofReal.comp_stronglyMeasurable
        (Real.continuous_exp.comp_stronglyMeasurable
          ((Finset.measurable_sum _ fun k _ ↦ by
            split_ifs
            · exact Finset.measurable_sum _ fun j _ ↦
                (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).mul
                  ((hW.measurable j ((S n).grid k.succ)).sub
                    (hW.measurable j ((S n).grid k.castSucc)))
            · exact measurable_const).sub
            (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
              split_ifs
              · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                  (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)
              · exact measurable_const))).stronglyMeasurable)).aestronglyMeasurable)
      (Complex.continuous_ofReal.comp_stronglyMeasurable hZ_sm).aestronglyMeasurable
      (fun n ↦ (hZn_exp_l2 n).1) (fun n ↦ (hZn_exp_l2 n).2)
      ((h_ae_t T le_rfl hmem_T).mono fun ω hω ↦ (Complex.continuous_ofReal.tendsto _).comp hω)
    have hFni_sm (n : ℕ) : StronglyMeasurable (F_n n) :=
      (Complex.continuous_ofReal.comp_stronglyMeasurable
        (Real.continuous_exp.comp_stronglyMeasurable
        ((Finset.measurable_sum _ fun k _ ↦ by
          split_ifs
          · exact Finset.measurable_sum _ fun j _ ↦
              (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).mul
                ((hW.measurable j ((S n).grid k.succ)).sub
                  (hW.measurable j ((S n).grid k.castSucc)))
          · exact measurable_const).sub
          (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
            split_ifs
            · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)
            · exact measurable_const))).stronglyMeasurable)).mul
        (Complex.continuous_exp.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _
          fun j _ ↦ stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
            ((((hW.brownian j).stronglyAdapted v).mono (ℱ.le v)).sub
              (((hW.brownian j).stronglyAdapted u).mono (ℱ.le u))
              |>.sub (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ by
                split_ifs
                · exact stronglyMeasurable_const.mul
                    (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).stronglyMeasurable
                · exact stronglyMeasurable_const)))))
    have ht_F : Tendsto (fun n ↦ ∫ ω in A, F_n n ω ∂μ) atTop (𝓝 (∫ ω in A, F_lim ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_L1_F.2.2.2
      have hFni : Integrable (F_n n) μ :=
        ((hFn_l2 n).1.add (integrable_const (1 : ℝ))).mono'
          (hFni_sm n).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖F_n n ω‖ - 1), norm_nonneg (F_n n ω)])
      rw [← integral_sub hFni.integrableOn h_L1_F.1.integrableOn]
      have h_sub_i : Integrable (fun ω ↦ ‖F_n n ω - F_lim ω‖) μ :=
        (hFni.sub h_L1_F.1).norm
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set h_sub_i.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Set.subset_univ A))).trans_eq setIntegral_univ)
    have ht_Z : Tendsto (fun n ↦ (∫ ω in A, (Z_n T n ω : ℂ) ∂μ) *
          Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)) atTop
        (𝓝 ((∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ) *
          Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2))) := by
      refine Tendsto.mul_const _ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_L1_Z.2.2.2
      have hZni : Integrable (fun ω ↦ (Z_n T n ω : ℂ)) μ := hZ_n_int T n
      rw [← integral_sub hZni.integrableOn h_L1_Z.1.integrableOn]
      have h_sub_i : Integrable (fun ω ↦ ‖(Z_n T n ω : ℂ) - (doleansDadeExp hW T θ T ω : ℂ)‖) μ :=
        (hZni.sub h_L1_Z.1).norm
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set h_sub_i.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Set.subset_univ A))).trans_eq setIntegral_univ)
    exact ⟨h_L1_F.1, tendsto_nhds_unique ht_F (ht_Z.congr fun n ↦ (hstep_id n).symm)⟩
  have h_cexp_le_T {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T)
      {A : Set Ω} (hA : MeasurableSet[ℱ u] A) (c : Fin m → ℂ) :=
    (h_cexp_le_T_full huv hvT hA c).2
  have h_cexp_le_T_int {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) (c : Fin m → ℂ) :=
    (h_cexp_le_T_full huv hvT (A := Set.univ) MeasurableSet.univ c).1
  -- General `u ≤ v` via splitting at `u₁ = max u T`, `v₁ = max v T`
  -- and `isIndepFilteredBrownian_of_cexp`
  refine isIndepFilteredBrownian_of_cexp ?_ ?_ ?_ ?_
  · intro j ω
    have h1 := hW.continuous_eval j ω
    have h2 : Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 (min t T), θ_cl j s ω ∂timeMeasure) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun a b ↦ ?_).continuous
      rw [Real.dist_eq]
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm, dist_comm]; exact this b a (le_of_not_ge hab)
      have hma : min a T ≤ min b T := min_le_min_right T hab
      have hsplit : Ioc (0 : ℝ≥0) (min b T) = Ioc 0 (min a T) ∪ Ioc (min a T) (min b T) :=
        (Set.Ioc_union_Ioc_eq_Ioc bot_le hma).symm
      have hdisj : Disjoint (Ioc (0 : ℝ≥0) (min a T)) (Ioc (min a T) (min b T)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hm : Measurable (fun s ↦ θ_cl j s ω) :=
        ((hθ_cl_sm j).mono ℱ.predictable_le_prod).measurable.comp (measurable_prodMk_right (y := ω))
      have hi (c : ℝ≥0) : IntegrableOn (fun s ↦ θ_cl j s ω) (Ioc 0 c) timeMeasure :=
        have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) c)) :=
          ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
        Integrable.of_bound hm.aestronglyMeasurable M
          (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hθ_cl_bd j s ω)
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc (hi _)
        ((hi (min b T)).mono_set (Ioc_subset_Ioc_left bot_le)), sub_add_cancel_left, abs_neg]
      calc |∫ s in Ioc (min a T) (min b T), θ_cl j s ω ∂timeMeasure|
          ≤ ∫ s in Ioc (min a T) (min b T), |θ_cl j s ω| ∂timeMeasure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s in Ioc (min a T) (min b T), M ∂timeMeasure :=
            integral_mono ((hi (min b T)).mono_set (Ioc_subset_Ioc_left bot_le)).abs
              (integrableOn_const (by rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
                                      exact ENNReal.ofReal_lt_top.ne))
              (fun s ↦ hθ_cl_bd j s ω)
        _ = M * ((min b T : ℝ) - (min a T : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real,
              MathFin.ItoIntegralL2.timeMeasure_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hma))]
            simp
        _ ≤ M * dist a b := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab)), neg_sub]
            by_cases ha : a ≤ T
            · by_cases hb : b ≤ T
              · simp [ha, hb]
              · push Not at hb; simp [ha, hb.le]
            · push Not at ha
              simp only [tsub_le_iff_right, min_le_iff]
              exact Or.inr (by
                rw [min_eq_right (by exact_mod_cast ha.le)]
                linarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab])
    exact h1.sub h2
  · intro j t
    exact ((hW.brownian j).stronglyAdapted t).sub
      ((stronglyMeasurable_integral_Ioc_of_predictable (w := θ_cl j) (a := 0) (b := min t T)
        (hθ_cl_sm j)).mono (ℱ.mono (min_le_left t T)))
  · intro j; refine ae_iff.mpr (hQ_ac (ae_iff.mp ?_))
    have h0 : ∀ᵐ ω ∂μ, W j 0 ω = 0 := by
      have hl := (hW.brownian j).toIsPreBrownianReal.hasLaw_eval 0
      have : μ (W j 0 ⁻¹' {0}ᶜ) = 0 := by
        rw [← Measure.map_apply (hW.measurable j 0) (measurableSet_singleton (0 : ℝ)).compl,
          hl.map_eq]
        simp [gaussianReal_zero_var]
      exact ae_iff.mpr this
    filter_upwards [h0] with ω hω
    simp [Wt, girsanovDriftW, hω]
  · intro u v huv A hA c
    let u₀ := min u T; let v₀ := min v T; let u₁ := max u T; let v₁ := max v T
    have h_split_t : (v - u : ℝ≥0) = (v₀ - u₀) + (v₁ - u₁) := by
      dsimp only [u₀, v₀, u₁, v₁]
      by_cases hu : u ≤ T
      · by_cases hv : v ≤ T
        · simp [min_eq_left hu, min_eq_left hv, max_eq_right hu, max_eq_right hv]
        · push Not at hv
          simp only [min_eq_left hu, min_eq_right hv.le, max_eq_right hu, max_eq_left hv.le]
          rw [← NNReal.coe_inj]
          push_cast [NNReal.coe_sub hv.le, NNReal.coe_sub hu, NNReal.coe_sub (hu.trans hv.le)]
          ring
      · push Not at hu
        have hv : T ≤ v := hu.le.trans huv
        simp [min_eq_right hu.le, min_eq_right hv, max_eq_left hu.le, max_eq_left hv]
    have h_inc_eq (j : Fin m) (ω : Ω) :
        Wt j v ω - Wt j u ω = (Wt j v₀ ω - Wt j u₀ ω) + (W j v₁ ω - W j u₁ ω) := by
      dsimp only [Wt, girsanovDriftW, u₀, v₀, u₁, v₁]
      by_cases hu : u ≤ T
      · by_cases hv : v ≤ T
        · simp [min_eq_left hu, min_eq_left hv, max_eq_right hu, max_eq_right hv]
        · push Not at hv
          simp [min_eq_left hu, min_eq_right hv.le, max_eq_right hu, max_eq_left hv.le]; ring
      · push Not at hu
        have hv : T ≤ v := hu.le.trans huv
        simp [min_eq_right hu.le, min_eq_right hv, max_eq_left hu.le, max_eq_left hv]
    have hQ_meas_A : (girsanovMeasure hW T θ).real A =
        (∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ).re := by
      have hc := Complex.ofRealCLM.integral_comp_comm (hZ_int.integrableOn (s := A))
      have hnn : ∀ ω : Ω, 0 ≤ doleansDadeExp hW T θ T ω := fun _ ↦ by
        unfold doleansDadeExp; exact (Real.exp_pos _).le
      rw [Measure.real, girsanovMeasure, withDensity_apply _ (ℱ.le u A hA),
        ← ofReal_integral_eq_lintegral_ofReal hZ_int.integrableOn (ae_of_all _ hnn),
        ENNReal.toReal_ofReal (integral_nonneg hnn)]
      have heq : (∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ) =
          ((∫ ω in A, doleansDadeExp hW T θ T ω ∂μ : ℝ) : ℂ) := by
        simpa only [Complex.ofRealCLM_apply] using hc
      rw [heq, Complex.ofReal_re]
    have hQ_A_c : (((girsanovMeasure hW T θ).real A : ℝ) : ℂ) =
        ∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ := by
      have hc := Complex.ofRealCLM.integral_comp_comm (hZ_int.integrableOn (s := A))
      have heq : (∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ) =
          ((∫ ω in A, doleansDadeExp hW T θ T ω ∂μ : ℝ) : ℂ) := by
        simpa only [Complex.ofRealCLM_apply] using hc
      rw [hQ_meas_A, heq, Complex.ofReal_re]
    have h_pull_tail :
        Integrable (A.indicator fun ω ↦ (doleansDadeExp hW T θ T ω : ℂ) *
          Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))) μ ∧
        ∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) *
            Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ)) ∂μ =
          (∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) *
            Complex.exp (∑ j : Fin m, c j * ((Wt j v₀ ω - Wt j u₀ ω : ℝ) : ℂ)) ∂μ) *
          Complex.exp (((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) := by
      let past (ω : Ω) : ℂ := A.indicator (fun ω ↦ (doleansDadeExp hW T θ T ω : ℂ) *
        Complex.exp (∑ j : Fin m, c j * ((Wt j v₀ ω - Wt j u₀ ω : ℝ) : ℂ))) ω
      let tail (ω : Ω) : ℂ :=
        Complex.exp (∑ j : Fin m, c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
          ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)
      have h_eq (ω : Ω) :
          A.indicator (fun ω ↦ (doleansDadeExp hW T θ T ω : ℂ) *
            Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))) ω =
          (past ω * tail ω) *
            Complex.exp (((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) := by
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω, past, tail, mul_assoc, ← Complex.exp_add]
          congr 2; simp_rw [h_inc_eq]; push_cast
          simp [mul_add, Finset.sum_add_distrib]
          ring
        · simp [past, hω]
      have htail_one (B : Set Ω) (hB : MeasurableSet[ℱ u₁] B) :
          ∫ ω in B, tail ω ∂μ = ((μ.real B : ℝ) : ℂ) := by
        have hrew : tail = fun ω ↦ Complex.exp (∑ j : Fin m, c j *
            ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ)) *
            Complex.exp (-(((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2)) := by
          ext ω; dsimp only [tail]; rw [sub_eq_add_neg, Complex.exp_add]
        rw [hrew, integral_mul_const,
          hW.setIntegral_cexp_increment (max_le_max_right T huv) hB c,
          mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have hpast_sm : StronglyMeasurable[ℱ u₁] past := by
        refine (StronglyMeasurable.mul ?_ ?_).indicator (ℱ.mono (le_max_left u T) A hA)
        · exact (Complex.continuous_ofReal.comp_stronglyMeasurable hZ_sm_T).mono
            (ℱ.mono (le_max_right u T))
        · have hWt_ad (j : Fin m) (s : ℝ≥0) : StronglyMeasurable[ℱ s] (Wt j s) :=
            ((hW.brownian j).stronglyAdapted s).sub
              ((stronglyMeasurable_integral_Ioc_of_predictable (w := θ_cl j) (a := 0) (b := min s T)
                (hθ_cl_sm j)).mono (ℱ.mono (min_le_left s T)))
          exact Complex.continuous_exp.comp_stronglyMeasurable
            (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
              stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
                (((hWt_ad j v₀).mono (ℱ.mono ((min_le_right v T).trans (le_max_right u T)))).sub
                  ((hWt_ad j u₀).mono (ℱ.mono ((min_le_right u T).trans (le_max_right u T)))))))
      have hpast_int : Integrable past μ := by
        have h_low_int := h_cexp_le_T_int (min_le_min_right T huv) (min_le_right v T) c
        exact h_low_int.indicator (ℱ.le u A hA)
      have htail_int : Integrable tail μ := by
        have h1 := htail_one Set.univ MeasurableSet.univ
        rw [setIntegral_univ, probReal_univ] at h1
        by_contra hni; exact absurd (integral_undef hni) (by rw [h1]; norm_num)
      have hprod_int : Integrable (fun ω ↦ past ω * tail ω) μ := by
        have htail_norm_set (B : Set Ω) (hB : MeasurableSet[ℱ u₁] B) :
            ∫⁻ ω in B, ‖tail ω‖ₑ ∂μ =
              ENNReal.ofReal (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) *
                (∑ j : Fin m, (c j).im ^ 2) / 2)) * μ B := by
          let re_c : Fin m → ℂ := fun j ↦ ((c j).re : ℂ)
          have hnorm_eq (ω : Ω) : ‖tail ω‖ =
              Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) * (∑ j : Fin m, (c j).im ^ 2) / 2) *
              (Complex.exp (∑ j : Fin m, re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)).re := by
            dsimp only [tail, re_c]
            rw [Complex.norm_exp, Complex.exp_re]
            have him : (∑ j : Fin m, ((c j).re : ℂ) * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, ((c j).re : ℂ) ^ 2) / 2).im = 0 := by
              simp [Complex.sub_im, Complex.mul_im, Complex.im_sum, sq]
            rw [him, Real.cos_zero, mul_one, ← Real.exp_add]; congr 1
            rw [show ((v₁ - u₁ : ℝ≥0) : ℂ) = (((v₁ - u₁ : ℝ≥0) : ℝ) : ℂ) from rfl]
            simp [Complex.sub_re, Complex.mul_re, Complex.re_sum, sq, Finset.sum_sub_distrib,
              sub_div, mul_sub]; ring
          have hre_set (E : Set Ω) (hE : MeasurableSet[ℱ u₁] E) :
              Integrable (fun ω ↦ Complex.exp (∑ j : Fin m,
                re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)) μ ∧
              ∫ ω in E, Complex.exp (∑ j : Fin m,
                re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2) ∂μ = (μ.real E : ℂ) := by
            have hrew : (fun ω ↦ Complex.exp (∑ j : Fin m,
                re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)) =
                fun ω ↦ Complex.exp (∑ j : Fin m, re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ)) *
                  Complex.exp (-(((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)) := by
              ext ω; rw [sub_eq_add_neg, Complex.exp_add]
            have hE_eq : ∫ ω in E, Complex.exp (∑ j : Fin m,
                re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2) ∂μ = (μ.real E : ℂ) := by
              rw [hrew, integral_mul_const,
                hW.setIntegral_cexp_increment (max_le_max_right T huv) hE re_c,
                mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
            refine ⟨?_, hE_eq⟩
            have h_all : ∫ ω, Complex.exp (∑ j : Fin m,
                re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2) ∂μ = 1 := by
              rw [hrew, integral_mul_const]
              have ha := hW.setIntegral_cexp_increment (max_le_max_right T huv)
                MeasurableSet.univ re_c
              rw [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at ha
              rw [ha, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
            by_contra hni; exact absurd (integral_undef hni) (by rw [h_all]; norm_num)
          obtain ⟨hre_ci, hre_ceq⟩ := hre_set B hB
          have hre_int : ∫ ω in B,
              (Complex.exp (∑ j : Fin m, re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)).re ∂μ = μ.real B := by
            have hre := congrArg Complex.re hre_ceq
            rw [Complex.ofReal_re] at hre
            rwa [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hre_ci.integrableOn]
              at hre
          have hnn (ω : Ω) : 0 ≤ (Complex.exp (∑ j : Fin m,
              re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
              ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)).re := by
            rw [Complex.exp_re]
            have him : (∑ j : Fin m, re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2).im = 0 := by
              simp [re_c, Complex.sub_im, Complex.mul_im, Complex.im_sum, sq]
            rw [him, Real.cos_zero, mul_one]; exact (Real.exp_pos _).le
          have hre_i : IntegrableOn (fun ω ↦
              (Complex.exp (∑ j : Fin m, re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)).re) B μ :=
            (Complex.reCLM.integrable_comp hre_ci).integrableOn
          calc ∫⁻ ω in B, ‖tail ω‖ₑ ∂μ
              = ∫⁻ ω in B, ENNReal.ofReal
                  (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) * (∑ j : Fin m, (c j).im ^ 2) / 2)) *
                ENNReal.ofReal (Complex.exp (∑ j : Fin m,
                  re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                  ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)).re ∂μ :=
                setLIntegral_congr_fun (ℱ.le u₁ B hB) fun ω _ ↦ by
                  rw [← ofReal_norm, hnorm_eq ω, ENNReal.ofReal_mul (Real.exp_pos _).le]
            _ = ENNReal.ofReal
                  (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) * (∑ j : Fin m, (c j).im ^ 2) / 2)) *
                ENNReal.ofReal (∫ ω in B, (Complex.exp (∑ j : Fin m,
                  re_c j * ((W j v₁ ω - W j u₁ ω : ℝ) : ℂ) -
                  ((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (re_c j) ^ 2) / 2)).re ∂μ) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  ofReal_integral_eq_lintegral_ofReal hre_i (ae_of_all _ hnn)]
            _ = ENNReal.ofReal
                  (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) * (∑ j : Fin m, (c j).im ^ 2) / 2)) * μ B := by
                rw [hre_int, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ B)]
        have hlt : ∫⁻ ω, ‖past ω * tail ω‖ₑ ∂μ < ⊤ := by
          have hmul_eq : ∫⁻ ω, ‖past ω‖ₑ * ‖tail ω‖ₑ ∂μ =
              ENNReal.ofReal (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) *
                (∑ j : Fin m, (c j).im ^ 2) / 2)) * ∫⁻ ω, ‖past ω‖ₑ ∂μ := by
            let c0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) *
              (∑ j : Fin m, (c j).im ^ 2) / 2))
            have hc0_pos : c0 ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            have hc0_top : c0 ≠ ⊤ := ENNReal.ofReal_ne_top
            have htail_m : Measurable (fun ω ↦ c0⁻¹ * ‖tail ω‖ₑ) := by
              refine measurable_const.mul (Complex.continuous_exp.measurable.comp ?_).enorm
              exact (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp
                  ((hW.measurable j v₁).sub (hW.measurable j u₁)))).sub measurable_const
            have h1 : ∫⁻ ω, ‖past ω‖ₑ * (c0⁻¹ * ‖tail ω‖ₑ) ∂μ = ∫⁻ ω, ‖past ω‖ₑ ∂μ :=
              GridPredictableStep.lintegral_mul_eq_of_setLIntegral_eq (ℱ.le u₁)
                hpast_sm.enorm htail_m (fun {B} hB ↦ by
                  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc0_pos),
                    htail_norm_set B hB, ← mul_assoc, ENNReal.inv_mul_cancel hc0_pos hc0_top,
                    one_mul])
            have h2 : c0 * ∫⁻ ω, ‖past ω‖ₑ * (c0⁻¹ * ‖tail ω‖ₑ) ∂μ =
                ∫⁻ ω, ‖past ω‖ₑ * ‖tail ω‖ₑ ∂μ := by
              rw [← lintegral_const_mul' _ _ hc0_top]
              refine lintegral_congr fun ω ↦ ?_
              rw [← mul_assoc, mul_comm c0, mul_assoc, ← mul_assoc c0,
                ENNReal.mul_inv_cancel hc0_pos hc0_top, one_mul]
            exact h2.symm.trans (congrArg (c0 * ·) h1)
          calc ∫⁻ ω, ‖past ω * tail ω‖ₑ ∂μ
              = ∫⁻ ω, ‖past ω‖ₑ * ‖tail ω‖ₑ ∂μ := by simp_rw [enorm_mul]
            _ = ENNReal.ofReal (Real.exp (((v₁ - u₁ : ℝ≥0) : ℝ) *
                  (∑ j : Fin m, (c j).im ^ 2) / 2)) * ∫⁻ ω, ‖past ω‖ₑ ∂μ := hmul_eq
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpast_int.hasFiniteIntegral
        exact ⟨((hpast_sm.mono (ℱ.le u₁)).aestronglyMeasurable.mul
          htail_int.aestronglyMeasurable), hlt⟩
      refine ⟨((hprod_int.mul_const _).congr (ae_of_all _ fun ω ↦ (h_eq ω).symm)), ?_⟩
      rw [← integral_indicator (ℱ.le u A hA), integral_congr_ae (ae_of_all _ h_eq),
        integral_mul_const,
        integral_mul_eq_of_setIntegral_one (ℱ.le u₁) hpast_sm hpast_int htail_int hprod_int
          htail_one,
        integral_indicator (ℱ.le u A hA)]
    have h_low : ∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) *
          Complex.exp (∑ j : Fin m, c j * ((Wt j v₀ ω - Wt j u₀ ω : ℝ) : ℂ)) ∂μ =
        (∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) ∂μ) *
          Complex.exp (((v₀ - u₀ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) := by
      by_cases huT : u ≤ T
      · exact h_cexp_le_T (min_le_min_right T huv) (min_le_right v T)
          (by rwa [min_eq_left huT]) c
      · push Not at huT
        have hvT : T ≤ v := huT.le.trans huv
        simp [u₀, v₀, min_eq_right huT.le, min_eq_right hvT]
    have h_comb : Complex.exp (((v₀ - u₀ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) *
        Complex.exp (((v₁ - u₁ : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) =
        Complex.exp (((v - u : ℝ≥0) : ℂ) * (∑ j : Fin m, (c j) ^ 2) / 2) := by
      rw [← Complex.exp_add]; congr 1
      have : ((v - u : ℝ≥0) : ℂ) = ((v₀ - u₀ : ℝ≥0) : ℂ) + ((v₁ - u₁ : ℝ≥0) : ℂ) := by
        exact_mod_cast h_split_t
      rw [this]; ring
    have hQ_lhs : ∫ ω in A, Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))
        ∂(girsanovMeasure hW T θ) =
        ∫ ω in A, (doleansDadeExp hW T θ T ω : ℂ) *
          Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ)) ∂μ := by
      have hQ_int : Integrable (A.indicator fun ω ↦
          Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ)))
          (girsanovMeasure hW T θ) := by
        have hWt_sm (j : Fin m) (s : ℝ≥0) : StronglyMeasurable (Wt j s) :=
          (((hW.brownian j).stronglyAdapted s).mono (ℱ.le s)).sub
            ((stronglyMeasurable_integral_Ioc_of_predictable (w := θ_cl j) (a := 0) (b := min s T)
              (hθ_cl_sm j)).mono ((ℱ.mono (min_le_left s T)).trans (ℱ.le s)))
        have hexp_sm : StronglyMeasurable (fun ω ↦
            Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp_stronglyMeasurable
            (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
              stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
                ((hWt_sm j v).sub (hWt_sm j u))))
        refine ⟨(hexp_sm.indicator (ℱ.le u A hA)).aestronglyMeasurable, ?_⟩
        change ∫⁻ ω, ‖A.indicator (fun ω ↦
            Complex.exp (∑ j : Fin m, c j * ((Wt j v ω - Wt j u ω : ℝ) : ℂ))) ω‖ₑ
            ∂(μ.withDensity (ENNReal.ofReal ∘ doleansDadeExp hW T θ T)) < ⊤
        rw [lintegral_withDensity_eq_lintegral_mul _
          (ENNReal.measurable_ofReal.comp hZ_sm.measurable)
          (hexp_sm.indicator (ℱ.le u A hA)).enorm]
        refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) h_pull_tail.1.hasFiniteIntegral
        by_cases hω : ω ∈ A
        · simp only [Pi.mul_apply, Function.comp_apply, Set.indicator_of_mem hω, enorm_mul]
          gcongr
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        · simp [Set.indicator_of_notMem hω]
      rw [← integral_indicator (ℱ.le u A hA), ← integral_indicator (ℱ.le u A hA), hQ_eq_int hQ_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
    rw [hQ_lhs, h_pull_tail.2, h_low, mul_assoc, h_comb, hQ_A_c]

end GirsanovCore

end OptimizationDynamics.OptimalControl.Stochastic
