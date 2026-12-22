/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimIndepBrownian
import Mathlib.Analysis.PSeries
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
public import OptimizationDynamics.Probability.Multidim.ItoIntegral

/-! # Multidimensional Wiener Law Uniqueness and Itô Pullback (`16.08`)

This module proves two foundational transfer lemmas for multidimensional independent filtered
Brownian motions `(W, ℱ, Q)` on arbitrary probability spaces:

* `map_brownian_eq_multiWienerMeasure`: the continuous-path pushforward
  `Q.map (brownianMultiPath W)` equals the canonical `d`-dimensional product Wiener measure
  `multiWienerMeasure d`.
* `itoContinuousMod_comp_brownianPath_ae`: pulling back a canonical predictable `L²` integrand
  `h : PredictableL2 (multiWienerMeasure d) (multiWienerFiltration d) T` along
  `brownianMultiPath W` commutes with the continuous modification of the Itô integral `Q`-a.s.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-- The continuous-path map `ω ↦ (j ↦ (t ↦ W j t ω))` into `MultiWienerPath d`. -/
def brownianMultiPath {d : ℕ} {Ω : Type*} (W : Fin d → ℝ≥0 → Ω → ℝ)
    (hcont : ∀ (j : Fin d) (ω : Ω), Continuous (fun t : ℝ≥0 ↦ W j t ω))
    (ω : Ω) : MultiWienerPath d :=
  fun j ↦ ⟨fun t ↦ W j t ω, hcont j ω⟩

/-- `brownianMultiPath` is measurable whenever each coordinate process is measurable. -/
theorem measurable_brownianMultiPath {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ (j : Fin d) (t : ℝ≥0), Measurable (W j t))
    (hcont : ∀ (j : Fin d) (ω : Ω), Continuous (fun t : ℝ≥0 ↦ W j t ω)) :
    Measurable (brownianMultiPath W hcont) :=
  measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_iff_eval.mpr (hmeas j)

/-- `brownianMultiPath` is adapted as a map `(Ω, ℱ t) → (MultiWienerPath d, ℱ^W_t)`. -/
theorem measurable_brownianMultiPath_filtration {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ Q) (t : ℝ≥0) :
    Measurable[ℱ t, multiWienerFiltration d t] (brownianMultiPath W hW.continuous_eval) := by
  change Measurable[ℱ t, ⨆ j : Fin d,
    (wienerFiltration t).comap (fun w : MultiWienerPath d ↦ w j)] _
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_le fun j ↦ ?_
  rw [MeasurableSpace.comap_comp]
  change (Filtration.natural (fun u (w : C(ℝ≥0, ℝ)) ↦ w u) _ t).comap
    (fun ω : Ω ↦ (⟨fun u ↦ W j u ω, hW.continuous_eval j ω⟩ : C(ℝ≥0, ℝ))) ≤ ℱ t
  change (⨆ u ≤ t, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) ↦ w u) inferInstance).comap
    (fun ω : Ω ↦ (⟨fun u ↦ W j u ω, hW.continuous_eval j ω⟩ : C(ℝ≥0, ℝ))) ≤ ℱ t
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun u ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hut ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (((hW.brownian j).stronglyAdapted u).mono (ℱ.mono hut)).measurable.comap_le

/-- `id × brownianMultiPath` is predictable-measurable from `ℱ.predictable` to
`(multiWienerFiltration d).predictable`. -/
theorem measurable_prod_brownianMultiPath_predictable {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ Q) :
    Measurable[ℱ.predictable, (multiWienerFiltration d).predictable]
      (fun z : ℝ≥0 × Ω ↦ (z.1, brownianMultiPath W hW.continuous_eval z.2)) := by
  let Φ := brownianMultiPath W hW.continuous_eval
  have h0 : Measurable[ℱ 0, multiWienerFiltration d 0] Φ :=
    measurable_brownianMultiPath_filtration hW 0
  rw [measurable_iff_comap_le]
  refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
  refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
  change MeasurableSet[ℱ.predictable] ((fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) ⁻¹' S)
  rcases hS with ⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩
  · have hpre : (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ (Φ ⁻¹' A) := by
      ext z; simp
    rw [hpre]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨Φ ⁻¹' A, h0 hA, rfl⟩)
  · have hpre : (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) ⁻¹' (Ioi t ×ˢ A) = Ioi t ×ˢ (Φ ⁻¹' A) := by
      ext z; simp
    rw [hpre]
    exact MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨t, Φ ⁻¹' A, measurable_brownianMultiPath_filtration hW t hA, rfl⟩)

private lemma integral_mul_eq_mul_of_setIntegral_cexp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ)
    {past curr : Ω → ℂ} {c : ℂ}
    (hpast_m : StronglyMeasurable[𝒢] past) (hcurr_m : StronglyMeasurable[mΩ] curr)
    (hpast_bd : ∀ ω, ‖past ω‖ ≤ 1) (hcurr_bd : ∀ ω, ‖curr ω‖ ≤ 1)
    (hce : ∀ {A : Set Ω}, MeasurableSet[𝒢] A → ∫ ω in A, curr ω ∂μ = (μ.real A : ℂ) * c) :
    ∫ ω, past ω * curr ω ∂μ = (∫ ω, past ω ∂μ) * c := by
  let : MeasurableSpace Ω := mΩ
  have hpast_int : Integrable past μ :=
    Integrable.of_bound (hpast_m.mono h𝒢).aestronglyMeasurable 1 (ae_of_all _ hpast_bd)
  have hcurr_int : Integrable curr μ :=
    Integrable.of_bound hcurr_m.aestronglyMeasurable 1 (ae_of_all _ hcurr_bd)
  have hprod_int : Integrable (fun ω ↦ past ω * curr ω) μ :=
    Integrable.of_bound ((hpast_m.mono h𝒢).mul hcurr_m).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        simpa [norm_mul] using mul_le_mul (hpast_bd ω) (hcurr_bd ω) (norm_nonneg _) zero_le_one)
  have h_real_pull (p q : Ω → ℝ) (hp_m : StronglyMeasurable[𝒢] p) (hq_m : StronglyMeasurable[mΩ] q)
      (hp_bd : ∀ ω, |p ω| ≤ 1) (hq_bd : ∀ ω, |q ω| ≤ 1) :
      ∫ ω, p ω * q ω ∂μ = ∫ ω, p ω * μ[q | 𝒢] ω ∂μ := by
    have hpq : Integrable (fun ω ↦ p ω * q ω) μ :=
      Integrable.of_bound ((hp_m.mono h𝒢).mul hq_m).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_mul] using
            mul_le_mul (hp_bd ω) (hq_bd ω) (abs_nonneg _) zero_le_one)
    have hq_i : Integrable q μ :=
      Integrable.of_bound hq_m.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using hq_bd ω)
    have hpm : AEStronglyMeasurable[𝒢] p μ := hp_m.aestronglyMeasurable
    have hce_int : Integrable (fun ω ↦ p ω * μ[q | 𝒢] ω) μ := by
      have hce_bd : ∀ᵐ ω ∂μ, ‖μ[q | 𝒢] ω‖ ≤ 1 := by
        have hlo : (fun _ : Ω ↦ (-1 : ℝ)) ≤ᵐ[μ] μ[q | 𝒢] := by
          have := condExp_mono (m := 𝒢) (integrable_const (-1 : ℝ)) hq_i
            (ae_of_all _ fun ω ↦ (abs_le.mp (hq_bd ω)).1)
          rwa [condExp_const h𝒢 (-1 : ℝ)] at this
        have hhi : μ[q | 𝒢] ≤ᵐ[μ] (fun _ : Ω ↦ (1 : ℝ)) := by
          have := condExp_mono (m := 𝒢) hq_i (integrable_const (1 : ℝ))
            (ae_of_all _ fun ω ↦ (abs_le.mp (hq_bd ω)).2)
          rwa [condExp_const h𝒢 (1 : ℝ)] at this
        filter_upwards [hlo, hhi] with ω h1 h2
        exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨h1, h2⟩)
      exact Integrable.of_bound
        ((hp_m.mono h𝒢).mul (stronglyMeasurable_condExp.mono h𝒢)).aestronglyMeasurable 1
        (hce_bd.mono fun ω hω ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul (hp_bd ω) hω (norm_nonneg _) zero_le_one).trans (by norm_num))
    calc ∫ ω, p ω * q ω ∂μ
        = ∫ ω, μ[fun ω ↦ p ω * q ω | 𝒢] ω ∂μ := (integral_condExp h𝒢).symm
      _ = ∫ ω, p ω * μ[q | 𝒢] ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hp_m hpq hq_i)
  have hre_ce : μ[fun ω ↦ (curr ω).re | 𝒢] =ᵐ[μ] fun _ ↦ c.re := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢
      (Complex.reCLM.integrable_comp hcurr_int)
      (fun _ _ _ ↦ (integrable_const c.re).integrableOn) (fun A hA _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have h1 := congrArg Complex.re (hce hA)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    rw [setIntegral_const, smul_eq_mul, ← h1]
    exact (Complex.reCLM.integral_comp_comm hcurr_int.integrableOn).symm
  have him_ce : μ[fun ω ↦ (curr ω).im | 𝒢] =ᵐ[μ] fun _ ↦ c.im := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢
      (Complex.imCLM.integrable_comp hcurr_int)
      (fun _ _ _ ↦ (integrable_const c.im).integrableOn) (fun A hA _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have h1 := congrArg Complex.im (hce hA)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1
    rw [setIntegral_const, smul_eq_mul, ← h1]
    exact (Complex.imCLM.integral_comp_comm hcurr_int.integrableOn).symm
  have hpr_m := Complex.continuous_re.comp_stronglyMeasurable hpast_m
  have hpi_m := Complex.continuous_im.comp_stronglyMeasurable hpast_m
  have hcr_m := Complex.continuous_re.comp_stronglyMeasurable hcurr_m
  have hci_m := Complex.continuous_im.comp_stronglyMeasurable hcurr_m
  have hpr_b (ω : Ω) : |(past ω).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hpast_bd ω)
  have hpi_b (ω : Ω) : |(past ω).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hpast_bd ω)
  have hcr_b (ω : Ω) : |(curr ω).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hcurr_bd ω)
  have hci_b (ω : Ω) : |(curr ω).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hcurr_bd ω)
  have hbi (p q : Ω → ℝ) (hpm : StronglyMeasurable[mΩ] p) (hqm : StronglyMeasurable[mΩ] q)
      (hpb : ∀ ω, |p ω| ≤ 1) (hqb : ∀ ω, |q ω| ≤ 1) : Integrable (fun ω ↦ p ω * q ω) μ :=
    Integrable.of_bound (hpm.mul hqm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_mul (hpb ω) (hqb ω) (abs_nonneg _) zero_le_one)
  have hre : (∫ ω, past ω * curr ω ∂μ).re =
      (∫ ω, (past ω).re ∂μ) * c.re - (∫ ω, (past ω).im ∂μ) * c.im := by
    have h1 : (∫ ω, past ω * curr ω ∂μ).re =
        ∫ ω, ((past ω).re * (curr ω).re - (past ω).im * (curr ω).im) ∂μ := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hprod_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_re _ _)
    rw [h1, integral_sub (hbi _ _ (hpr_m.mono h𝒢) hcr_m hpr_b hcr_b)
      (hbi _ _ (hpi_m.mono h𝒢) hci_m hpi_b hci_b),
      h_real_pull _ _ hpr_m hcr_m hpr_b hcr_b,
      h_real_pull _ _ hpi_m hci_m hpi_b hci_b,
      integral_congr_ae (hre_ce.mono fun ω hω ↦ congrArg ((past ω).re * ·) hω),
      integral_congr_ae (him_ce.mono fun ω hω ↦ congrArg ((past ω).im * ·) hω),
      integral_mul_const, integral_mul_const]
  have him : (∫ ω, past ω * curr ω ∂μ).im =
      (∫ ω, (past ω).re ∂μ) * c.im + (∫ ω, (past ω).im ∂μ) * c.re := by
    have h1 : (∫ ω, past ω * curr ω ∂μ).im =
        ∫ ω, ((past ω).re * (curr ω).im + (past ω).im * (curr ω).re) ∂μ := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hprod_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_im _ _)
    rw [h1, integral_add (hbi _ _ (hpr_m.mono h𝒢) hci_m hpr_b hci_b)
      (hbi _ _ (hpi_m.mono h𝒢) hcr_m hpi_b hcr_b),
      h_real_pull _ _ hpr_m hci_m hpr_b hci_b,
      h_real_pull _ _ hpi_m hcr_m hpi_b hcr_b,
      integral_congr_ae (him_ce.mono fun ω hω ↦ congrArg ((past ω).re * ·) hω),
      integral_congr_ae (hre_ce.mono fun ω hω ↦ congrArg ((past ω).im * ·) hω),
      integral_mul_const, integral_mul_const]
  apply Complex.ext
  · rw [hre, Complex.mul_re]
    have h1 : ∫ ω, (past ω).re ∂μ = (∫ ω, past ω ∂μ).re :=
      (Complex.reCLM.integral_comp_comm hpast_int)
    have h2 : ∫ ω, (past ω).im ∂μ = (∫ ω, past ω ∂μ).im :=
      (Complex.imCLM.integral_comp_comm hpast_int)
    rw [h1, h2]
  · rw [him, Complex.mul_im]
    have h1 : ∫ ω, (past ω).re ∂μ = (∫ ω, past ω ∂μ).re :=
      (Complex.reCLM.integral_comp_comm hpast_int)
    have h2 : ∫ ω, (past ω).im ∂μ = (∫ ω, past ω ∂μ).im :=
      (Complex.imCLM.integral_comp_comm hpast_int)
    rw [h1, h2]

/-- Exact joint characteristic function of increments of an `IsIndepCexpFilteredBrownian` along any
monotone finite grid `s : Fin n → ℝ≥0`. -/
private theorem integral_cexp_brownian_grid {d n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ μ)
    (s : Fin n → ℝ≥0) (hs : Monotone s) (t : Fin n → Fin d → ℝ) :
    let sPrev (r : Fin n) : ℝ≥0 :=
      if _h : r.val = 0 then 0 else s ⟨r.val - 1, by omega⟩
    let a (r : Fin n) (j : Fin d) : ℝ :=
      ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ r ≤ q), t q j
    ∫ ω, Complex.exp (((∑ r : Fin n, ∑ j : Fin d, t r j * W j (s r) ω : ℝ) : ℂ) * Complex.I) ∂μ =
      ∏ r : Fin n, Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) *
        (∑ j : Fin d, (a r j) ^ 2) / 2 : ℝ) : ℂ) := by
  intro sPrev a
  have hzero : ∀ᵐ ω ∂μ, ∀ j : Fin d, W j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ by
      have hl := (hW.brownian j).toIsPreBrownianReal.hasLaw_eval 0
      refine ae_iff.mpr ?_
      change μ ((W j 0) ⁻¹' {0}ᶜ) = 0
      rw [← Measure.map_apply (hW.measurable j 0) (measurableSet_singleton (0 : ℝ)).compl,
        hl.map_eq, gaussianReal_zero_var,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
      simp
  have htele (j : Fin d) (ω : Ω) (h0 : W j 0 ω = 0) :
      ∑ r : Fin n, t r j * W j (s r) ω =
        ∑ r : Fin n, a r j * (W j (s r) ω - W j (sPrev r) ω) := by
    have hsum_eq (q : Fin n) :
        W j (s q) ω =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ q),
            (W j (s r) ω - W j (sPrev r) ω) := by
      induction hk : q.val generalizing q with
      | zero =>
        have hf : Finset.univ.filter (fun r : Fin n ↦ r ≤ q) = {q} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hr ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
        rw [hf, Finset.sum_singleton, show sPrev q = 0 from dite_eq_left hk, h0, sub_zero]
      | succ k ih =>
        let prev : Fin n := ⟨k, by omega⟩
        have hprev_lt : prev < q := by change k < q.val; omega
        have hf : Finset.univ.filter (fun r : Fin n ↦ r ≤ q) =
            insert q (Finset.univ.filter (fun r : Fin n ↦ r ≤ prev)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun hr ↦ if heq : r = q then Or.inl heq
            else Or.inr (show r.val ≤ k by
              have hlt : r.val < q.val := lt_of_le_of_ne hr (fun h ↦ heq (Fin.ext h))
              omega),
            fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) (fun hr ↦ hr.trans hprev_lt.le)⟩
        have hnot : q ∉ Finset.univ.filter (fun r : Fin n ↦ r ≤ prev) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hprev_lt
        have hih := ih prev rfl
        rw [hf, Finset.sum_insert hnot, ← hih,
          show sPrev q = s prev by
            dsimp only [sPrev]; rw [dite_eq_right (by omega)]
            exact congrArg s (Fin.ext (show q.val - 1 = k by omega))]
        ring
    calc ∑ q : Fin n, t q j * W j (s q) ω
        = ∑ q : Fin n, t q j * ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ q),
            (W j (s r) ω - W j (sPrev r) ω) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [hsum_eq q]
      _ = ∑ q : Fin n, ∑ r : Fin n,
            if r ≤ q then t q j * (W j (s r) ω - W j (sPrev r) ω) else 0 :=
          Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ r : Fin n, ∑ q : Fin n,
            if r ≤ q then t q j * (W j (s r) ω - W j (sPrev r) ω) else 0 := Finset.sum_comm
      _ = ∑ r : Fin n, a r j * (W j (s r) ω - W j (sPrev r) ω) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hpeel (k : ℕ) (hk : k ≤ n) :
      ∫ ω, Complex.exp (((∑ r : Fin n, if r.val < k then
          ∑ j : Fin d, a r j * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I) ∂μ =
        ∏ r : Fin n, if r.val < k then
          Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) *
            (∑ j : Fin d, (a r j) ^ 2) / 2 : ℝ) : ℂ)
        else 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      let u : ℝ≥0 := sPrev idx
      have huv : u ≤ s idx := by
        dsimp only [u, sPrev]; split_ifs with h
        · exact bot_le
        · exact hs (by change idx.val - 1 ≤ idx.val; omega)
      let past (ω : Ω) : ℂ :=
        Complex.exp (((∑ r : Fin n, if r.val < k then
          ∑ j : Fin d, a r j * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I)
      let curr (ω : Ω) : ℂ :=
        Complex.exp (∑ j : Fin d,
          (Complex.I * (a idx j : ℂ)) * ((W j (s idx) ω - W j u ω : ℝ) : ℂ))
      let cval : ℂ :=
        Complex.exp (- (((s idx - u : ℝ≥0) : ℝ) *
          (∑ j : Fin d, (a idx j) ^ 2) / 2 : ℝ) : ℂ)
      have hpast_m : StronglyMeasurable[ℱ u] past := by
        refine Complex.continuous_exp.comp_stronglyMeasurable ?_
        refine (Complex.continuous_ofReal.comp_stronglyMeasurable ?_).mul stronglyMeasurable_const
        refine Finset.stronglyMeasurable_fun_sum _ fun r _ ↦ ?_
        split_ifs with hlt
        · refine Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_
          have hsr_le : s r ≤ u := by
            dsimp only [u, sPrev]
            rw [dite_eq_right (show idx.val ≠ 0 by change k ≠ 0; omega)]
            exact hs (show r.val ≤ k - 1 by omega)
          have hsp_le : sPrev r ≤ u := by
            refine le_trans ?_ hsr_le
            dsimp only [sPrev]; split_ifs with hr0
            · exact bot_le
            · exact hs (by change r.val - 1 ≤ r.val; omega)
          exact stronglyMeasurable_const.mul
            (((hW.brownian j).stronglyAdapted (s r) |>.mono (ℱ.mono hsr_le)).sub
              ((hW.brownian j).stronglyAdapted (sPrev r) |>.mono (ℱ.mono hsp_le)))
        · exact stronglyMeasurable_const
      have hcurr_m : StronglyMeasurable[mΩ] curr :=
        Complex.continuous_exp.comp_stronglyMeasurable
          (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
            stronglyMeasurable_const.mul
              (Complex.continuous_ofReal.comp_stronglyMeasurable
                ((hW.measurable j (s idx)).sub (hW.measurable j u)).stronglyMeasurable))
      have hpast_bd (ω : Ω) : ‖past ω‖ ≤ 1 := by
        dsimp only [past]; rw [Complex.norm_exp_ofReal_mul_I]
      have hcurr_bd (ω : Ω) : ‖curr ω‖ ≤ 1 := by
        dsimp only [curr]; rw [Complex.norm_exp]
        have hre : (∑ j : Fin d, (Complex.I * (a idx j : ℂ)) *
            ((W j (s idx) ω - W j u ω : ℝ) : ℂ)).re = 0 := by
          simp
        rw [hre, Real.exp_zero]
      have hce {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
          ∫ ω in A, curr ω ∂μ = (μ.real A : ℂ) * cval := by
        have h := hW.setIntegral_cexp_increment huv hA (fun j ↦ Complex.I * (a idx j : ℂ))
        convert h using 2
        dsimp only [cval]; congr 1
        have hsum : ∑ j : Fin d, (Complex.I * (a idx j : ℂ)) ^ 2 =
            - ((∑ j : Fin d, (a idx j) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Complex.I_sq]; push_cast; ring
        rw [hsum]; push_cast; ring
      have hsplit (ω : Ω) :
          Complex.exp (((∑ r : Fin n, if r.val < k + 1 then
            ∑ j : Fin d, a r j * (W j (s r) ω - W j (sPrev r) ω) else 0 : ℝ) : ℂ) * Complex.I) =
            past ω * curr ω := by
        dsimp only [past, curr]; rw [← Complex.exp_add]; congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
        simp only [show idx.val < k + 1 by change k < k + 1; omega, ite_true,
          show ¬ idx.val < k by change ¬ k < k; omega, ite_false, zero_add]
        have hrest : ∑ r ∈ Finset.univ.erase idx, (if r.val < k + 1 then
              ∑ j : Fin d, a r j * (W j (s r) ω - W j (sPrev r) ω) else 0) =
            ∑ r ∈ Finset.univ.erase idx, (if r.val < k then
              ∑ j : Fin d, a r j * (W j (s r) ω - W j (sPrev r) ω) else 0) :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hne : r.val ≠ k := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
            simp only [show r.val < k + 1 ↔ r.val < k by omega]
        rw [hrest, Complex.ofReal_add, add_mul, add_comm]
        congr 1; rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      calc _ = ∫ ω, past ω * curr ω ∂μ := integral_congr_ae (ae_of_all _ hsplit)
        _ = (∫ ω, past ω ∂μ) * cval :=
            integral_mul_eq_mul_of_setIntegral_cexp (ℱ u) (ℱ.le u)
              hpast_m hcurr_m hpast_bd hcurr_bd hce
        _ = ∏ r : Fin n, if r.val < k + 1 then
              Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) *
                (∑ j : Fin d, (a r j) ^ 2) / 2 : ℝ) : ℂ) else 1 := by
            rw [ih (by omega),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
            simp only [show ¬ idx.val < k by change ¬ k < k; omega, ite_false, one_mul,
              show idx.val < k + 1 by change k < k + 1; omega, ite_true]
            have hrest :
                ∏ r ∈ Finset.univ.erase idx, (if r.val < k then
                  Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) *
                    (∑ j : Fin d, (a r j) ^ 2) / 2 : ℝ) : ℂ) else 1) =
                ∏ r ∈ Finset.univ.erase idx, (if r.val < k + 1 then
                  Complex.exp (- (((s r - sPrev r : ℝ≥0) : ℝ) *
                    (∑ j : Fin d, (a r j) ^ 2) / 2 : ℝ) : ℂ) else 1) :=
              Finset.prod_congr rfl fun r hr ↦ by
                have hne : r.val ≠ k := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
                simp only [show r.val < k ↔ r.val < k + 1 by omega]
            rw [hrest, mul_comm]
  have h1 : ∫ ω, Complex.exp (((∑ r : Fin n, ∑ j : Fin d,
        t r j * W j (s r) ω : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ ω, Complex.exp (((∑ r : Fin n, ∑ j : Fin d,
        a r j * (W j (s r) ω - W j (sPrev r) ω) : ℝ) : ℂ) * Complex.I) ∂μ :=
    integral_congr_ae (hzero.mono fun ω hω ↦ by
      refine congrArg (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) ?_
      rw [Finset.sum_comm]
      calc ∑ j : Fin d, ∑ r : Fin n, t r j * W j (s r) ω
          = ∑ j : Fin d, ∑ r : Fin n, a r j * (W j (s r) ω - W j (sPrev r) ω) :=
            Finset.sum_congr rfl fun j _ ↦ htele j ω (hω j)
        _ = ∑ r : Fin n, ∑ j : Fin d, a r j * (W j (s r) ω - W j (sPrev r) ω) := Finset.sum_comm)
  have h2 := hpeel n le_rfl
  simp only [Fin.is_lt, ite_true] at h2
  exact h1.trans h2

/-- Coordinate equivalence identifying the marginal coordinates `I × Fin d → ℝ` of a path with
Euclidean space, ordering `I` increasingly. -/
noncomputable def gridCoordEquiv (d : ℕ) (I : Finset ℝ≥0) :
    (I × Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin I.card × Fin d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin I.card × Fin d ↦ ℝ)
    (Equiv.prodCongr (I.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin d))).symm).trans
    (EuclideanSpace.equiv (Fin I.card × Fin d) ℝ).symm.toHomeomorph.toMeasurableEquiv

/-- Characteristic function of the finite-dimensional marginal of `brownianMultiPath B` along
`I`, expressed as an expectation over the underlying probability space. -/
private lemma charFun_grid_marginal {d : ℕ} (I : Finset ℝ≥0)
    (t : EuclideanSpace ℝ (Fin I.card × Fin d))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
    {ν : Measure Ω'} {B : Fin d → ℝ≥0 → Ω' → ℝ}
    (hB : IsIndepCexpFilteredBrownian B ℱ' ν) (hc : ∀ j ω, Continuous (fun u ↦ B j u ω)) :
    charFun (((ν.map (brownianMultiPath B hc)).map
        (fun (w : MultiWienerPath d) (p : I × Fin d) ↦ w p.2 p.1.val)).map
          (gridCoordEquiv d I)) t =
      ∫ ω, Complex.exp (((∑ r : Fin I.card, ∑ j : Fin d,
        t.ofLp (r, j) * B j ((I.orderIsoOfFin rfl) r).val ω : ℝ) : ℂ) * Complex.I) ∂ν := by
  have hmp : Measurable (fun (w : MultiWienerPath d) (p : I × Fin d) ↦ w p.2 p.1.val) :=
    measurable_pi_iff.mpr fun p ↦ (ContinuousMap.measurable_eval p.1.val).comp
      (measurable_pi_apply p.2)
  have h_cexp_cont : Continuous (fun v : EuclideanSpace ℝ (Fin I.card × Fin d) ↦
      Complex.exp ((⟪v, t⟫ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [charFun_apply, integral_map (gridCoordEquiv d I).measurable.aemeasurable
      h_cexp_cont.aestronglyMeasurable,
    integral_map (f := fun y ↦ Complex.exp ((⟪gridCoordEquiv d I y, t⟫ : ℂ) * Complex.I))
      hmp.aemeasurable
      (h_cexp_cont.measurable.comp (gridCoordEquiv d I).measurable).aestronglyMeasurable,
    integral_map (f := fun w ↦
        Complex.exp ((⟪gridCoordEquiv d I (fun p ↦ w p.2 p.1.val), t⟫ : ℂ) * Complex.I))
      (measurable_brownianMultiPath hB.measurable hc).aemeasurable
      (h_cexp_cont.measurable.comp
        ((gridCoordEquiv d I).measurable.comp hmp)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  refine congrArg (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h_eq : (MeasurableEquiv.piCongrLeft (fun _ : Fin I.card × Fin d ↦ ℝ)
      (Equiv.prodCongr (I.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin d))).symm)
      (fun p : I × Fin d ↦ B p.2 p.1.val ω) (r, j) = B j ((I.orderIsoOfFin rfl) r).val ω := by
    have h_idx : (r, j) =
        (Equiv.prodCongr (I.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin d))).symm
          ((I.orderIsoOfFin rfl) r, j) := by simp [Equiv.prodCongr_symm]
    rw [h_idx, MeasurableEquiv.piCongrLeft_apply_apply]
  change star (t.ofLp (r, j)) * (MeasurableEquiv.piCongrLeft (fun _ : Fin I.card × Fin d ↦ ℝ)
      (Equiv.prodCongr (I.orderIsoOfFin rfl).toEquiv (Equiv.refl (Fin d))).symm)
      (fun p : I × Fin d ↦ B p.2 p.1.val ω) (r, j) = _
  rw [h_eq, star_trivial]

/-- **Uniqueness of canonical multidimensional Wiener law (`16.08`):**
for any `d`-dimensional independent filtered Brownian motion `(W, ℱ, Q)` on a probability space,
the pushforward of `Q` along `brownianMultiPath W` equals `multiWienerMeasure d`. -/
theorem map_brownian_eq_multiWienerMeasure {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ Q) :
    Q.map (brownianMultiPath W hW.continuous_eval) = multiWienerMeasure d := by
  let Φ := brownianMultiPath W hW.continuous_eval
  have hΦ_m : Measurable Φ := measurable_brownianMultiPath hW.measurable hW.continuous_eval
  let μ₁ : Measure (MultiWienerPath d) := Q.map Φ
  let μ₂ : Measure (MultiWienerPath d) := multiWienerMeasure d
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hW₂ := isIndepFilteredBrownian_multiWiener d
  -- Equality of finite-dimensional marginals on any finite set `I : Finset ℝ≥0`
  have h_fin_eq (I : Finset ℝ≥0) :
      μ₁.map (fun (w : MultiWienerPath d) (p : I × Fin d) ↦ w p.2 p.1.val) =
        μ₂.map (fun (w : MultiWienerPath d) (p : I × Fin d) ↦ w p.2 p.1.val) := by
    let n : ℕ := I.card
    let eI : Fin n ≃o I := I.orderIsoOfFin rfl
    let s (r : Fin n) : ℝ≥0 := (eI r).val
    have hs : Monotone s := fun _ _ h ↦ eI.monotone h
    let ψ : (I × Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n × Fin d) := gridCoordEquiv d I
    suffices hE : (μ₁.map (fun w (p : I × Fin d) ↦ w p.2 p.1.val)).map ψ =
        (μ₂.map (fun w (p : I × Fin d) ↦ w p.2 p.1.val)).map ψ by
      have := congrArg (Measure.map ψ.symm) hE
      simpa [Measure.map_map ψ.symm.measurable ψ.measurable] using this
    have : IsFiniteMeasure ((μ₁.map (fun w (p : I × Fin d) ↦ w p.2 p.1.val)).map ψ) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((μ₂.map (fun w (p : I × Fin d) ↦ w p.2 p.1.val)).map ψ) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have h1 : charFun ((μ₁.map (fun w (p : I × Fin d) ↦ w p.2 p.1.val)).map ψ) t =
        ∫ ω, Complex.exp (((∑ r : Fin n, ∑ j : Fin d,
          t.ofLp (r, j) * W j (s r) ω : ℝ) : ℂ) * Complex.I) ∂Q :=
      charFun_grid_marginal I t hW hW.continuous_eval
    have hμ₂_eq : (multiWienerMeasure d).map
        (brownianMultiPath (multiWienerCoord d) hW₂.continuous_eval) = multiWienerMeasure d := by
      have : brownianMultiPath (multiWienerCoord d) hW₂.continuous_eval = id := by
        ext w j t; rfl
      rw [this, Measure.map_id]
    have h2' : charFun ((μ₂.map (fun w (p : I × Fin d) ↦ w p.2 p.1.val)).map ψ) t =
        ∫ ω, Complex.exp (((∑ r : Fin n, ∑ j : Fin d,
          t.ofLp (r, j) * multiWienerCoord d j (s r) ω : ℝ) : ℂ) * Complex.I) ∂μ₂ := by
      have h := charFun_grid_marginal I t hW₂ hW₂.continuous_eval
      rw [hμ₂_eq] at h
      exact h
    have hA := integral_cexp_brownian_grid hW s hs (fun r j ↦ t.ofLp (r, j))
    have hB := integral_cexp_brownian_grid hW₂ s hs (fun r j ↦ t.ofLp (r, j))
    dsimp only at hA hB
    rw [h1, h2', hA]
    exact hB.symm
  -- Extend from finite-dimensional cylinder π-system to `MeasurableSpace (MultiWienerPath d)`
  let cyl : Set (Set (MultiWienerPath d)) :=
    {S | ∃ (I : Finset ℝ≥0) (B : I × Fin d → Set ℝ),
      (∀ p, MeasurableSet (B p)) ∧
      S = {w | ∀ p : I × Fin d, w p.2 p.1.val ∈ B p}}
  have hpi : IsPiSystem cyl := by
    rintro S₁ ⟨I₁, B₁, hB₁, rfl⟩ S₂ ⟨I₂, B₂, hB₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, fun p ↦
      (if h : p.1.val ∈ I₁ then B₁ (⟨p.1.val, h⟩, p.2) else univ) ∩
      (if h : p.1.val ∈ I₂ then B₂ (⟨p.1.val, h⟩, p.2) else univ),
      fun p ↦ MeasurableSet.inter
        (by split_ifs <;> [exact hB₁ _; exact MeasurableSet.univ])
        (by split_ifs <;> [exact hB₂ _; exact MeasurableSet.univ]), ?_⟩
    ext w; simp only [mem_inter_iff, mem_ofPred_eq, forall_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun p ↦ by split_ifs with hp <;> [exact h1 (⟨p.1.val, hp⟩, p.2); trivial],
             fun p ↦ by split_ifs with hp <;> [exact h2 (⟨p.1.val, hp⟩, p.2); trivial]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun p ↦ by
        simpa [p.1.2] using h1 (⟨p.1.val, Finset.mem_union_left _ p.1.2⟩, p.2),
        fun p ↦ by
        simpa [p.1.2] using h2 (⟨p.1.val, Finset.mem_union_right _ p.1.2⟩, p.2)⟩
  have hgen : MeasurableSpace.generateFrom cyl =
      (inferInstance : MeasurableSpace (MultiWienerPath d)) := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨I, B, hB, rfl⟩
      have h_eq : {w : MultiWienerPath d | ∀ p : I × Fin d, w p.2 p.1.val ∈ B p} =
          ⋂ p : I × Fin d, (fun w : MultiWienerPath d ↦ w p.2 p.1.val) ⁻¹' B p := by
        ext w; simp
      rw [h_eq]
      exact MeasurableSet.iInter fun p ↦
        (ContinuousMap.measurable_eval p.1.val).comp (measurable_pi_apply p.2) (hB p)
    · change ⨆ j : Fin d, MeasurableSpace.comap (fun w : MultiWienerPath d ↦ w j) inferInstance ≤ _
      refine iSup_le fun j ↦ ?_
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rintro S ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{t}, fun p ↦ if p.2 = j then A else univ,
          fun p ↦ by by_cases hp : p.2 = j <;> simp [hp, hA], ?_⟩
      ext w
      simp only [mem_preimage, mem_ofPred_eq, Prod.forall, Finset.mem_singleton, Subtype.forall,
        Function.comp_apply]
      constructor
      · intro hw t' ht' k; subst ht'
        by_cases hk : k = j
        · rw [ite_eq_left hk]; exact hk ▸ hw
        · rw [ite_eq_right hk]; trivial
      · intro hw; simpa using hw t rfl j
  ext S hS
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ ↦ μ₁ U = μ₂ U) (h_eq := hgen.symm) (h_inter := hpi)
    (empty := by simp) (basic := ?_) (compl := ?_) (iUnion := ?_) S hS
  · rintro U ⟨I, B, hB, rfl⟩
    have hm : Measurable (fun (w : MultiWienerPath d) (p : I × Fin d) ↦ w p.2 p.1.val) :=
      measurable_pi_iff.mpr fun p ↦ (ContinuousMap.measurable_eval p.1.val).comp
        (measurable_pi_apply p.2)
    have hpre : {w : MultiWienerPath d | ∀ p : I × Fin d, w p.2 p.1.val ∈ B p} =
        (fun w (p : I × Fin d) ↦ w p.2 p.1.val) ⁻¹' (Set.univ.pi B) := by
      ext w; simp [Set.mem_pi]
    rw [hpre, ← Measure.map_apply hm (MeasurableSet.univ_pi hB),
      ← Measure.map_apply hm (MeasurableSet.univ_pi hB), h_fin_eq I]
  · intro U hU hU_eq
    rw [measure_compl hU (measure_ne_top _ _), measure_compl hU (measure_ne_top _ _),
      measure_univ, measure_univ, hU_eq]
  · intro f hf_disj hfm hf_eq
    rw [measure_iUnion hf_disj hfm, measure_iUnion hf_disj hfm]
    exact tsum_congr hf_eq

/-- Pull back a horizon-bounded simple process along a filtration-adapted map `Φ`. -/
def pullTBoundedSP {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (Φ : Ω → MultiWienerPath d)
    (hΦ : ∀ t, Measurable[ℱ t, multiWienerFiltration d t] Φ)
    (V : TBoundedSP T (multiWienerFiltration d)) : TBoundedSP T ℱ :=
  let vMap : (ℝ≥0 × ℝ≥0) →₀ Ω → ℝ :=
    Finsupp.onFinset V.val.value.support (fun p ω ↦ V.val.value p (Φ ω)) (fun p hp ↦ by
      by_contra hnot
      exact hp (funext fun ω ↦ by
        simp [Finsupp.notMem_support_iff.mp hnot]))
  ⟨{ valueBot := V.val.valueBot ∘ Φ
     value := vMap
     le_of_mem_support_value := fun p hp ↦
       V.val.le_of_mem_support_value p (Finsupp.support_onFinset_subset hp)
     measurable_valueBot := V.val.measurable_valueBot.comp (hΦ 0)
     measurable_value' := fun p hp ↦ by
       have hp' := Finsupp.support_onFinset_subset hp
       change Measurable[ℱ p.1] (vMap p)
       rw [show vMap p = V.val.value p ∘ Φ by
         ext ω; simp [vMap, Finsupp.onFinset_apply]]
       exact (V.val.measurable_value' p hp').comp (hΦ p.1)
     bounded_valueBot := let ⟨B, hB⟩ := V.val.bounded_valueBot; ⟨B, fun ω ↦ hB (Φ ω)⟩
     bounded_value := let ⟨B, hB⟩ := V.val.bounded_value
       ⟨B, fun p hp ω ↦ by
         have hp' := Finsupp.support_onFinset_subset hp
         simpa [vMap, Finsupp.onFinset_apply] using hB p hp' (Φ ω)⟩ },
   fun p hp ↦ V.property p (Finsupp.support_onFinset_subset (hf := fun p hp ↦ by
     by_contra hnot
     exact hp (funext fun ω ↦ by
       simp [Finsupp.notMem_support_iff.mp hnot])) hp)⟩

/-- Pointwise pullback equality for `pullTBoundedSP`. -/
lemma pullTBoundedSP_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (Φ : Ω → MultiWienerPath d)
    (hΦ : ∀ t, Measurable[ℱ t, multiWienerFiltration d t] Φ)
    (V : TBoundedSP T (multiWienerFiltration d)) (t : ℝ≥0) (ω : Ω) :
    (pullTBoundedSP Φ hΦ V).val t ω = V.val t (Φ ω) := by
  simp only [SimpleProcess.apply_eq, pullTBoundedSP, Function.comp_apply]
  congr 1
  rw [Finsupp.sum, Finsupp.sum]
  rw [Finset.sum_subset (Finsupp.support_onFinset_subset)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Finsupp.onFinset_apply]
  · intro p hp hnot
    have h0 : (fun ω ↦ V.val.value p (Φ ω)) = 0 := by
      have := Finsupp.notMem_support_iff.mp hnot
      simpa [pullTBoundedSP, Finsupp.onFinset_apply] using this
    have : V.val.value p (Φ ω) = 0 := congrFun h0 ω
    simp [this]

/-- Pulling back a `TBoundedSP` commutes pointwise with `itoSimpleProcess`. -/
lemma itoSimpleProcess_pullTBoundedSP {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ Q)
    {T : ℝ≥0} (j : Fin d) (V : TBoundedSP T (multiWienerFiltration d))
    (t : ℝ≥0) (ω : Ω) :
    itoSimpleProcess (hW.measurable j)
        (pullTBoundedSP (brownianMultiPath W hW.continuous_eval)
          (measurable_brownianMultiPath_filtration hW) V).val t ω =
      itoSimpleProcess ((isIndepFilteredBrownian_multiWiener d).measurable j) V.val t
        (brownianMultiPath W hW.continuous_eval ω) := by
  rw [itoSimpleProcess_apply, itoSimpleProcess_apply, Finsupp.sum, Finsupp.sum]
  simp only [pullTBoundedSP]
  rw [Finset.sum_subset Finsupp.support_onFinset_subset]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Finsupp.onFinset_apply, brownianMultiPath, multiWienerCoord]
  · intro p hp hnot
    have h0 : (fun ω' ↦ V.val.value p (brownianMultiPath W hW.continuous_eval ω')) = 0 := by
      simpa [Finsupp.onFinset_apply] using Finsupp.notMem_support_iff.mp hnot
    have : V.val.value p (brownianMultiPath W hW.continuous_eval ω) = 0 := congrFun h0 ω
    simp [this]

private lemma lp_two_norm_sq_eq_integral {α : Type*} {mα : MeasurableSpace α}
    {ν : Measure α} (g : Lp ℝ 2 ν) : ‖g‖ ^ 2 = ∫ z, (g z) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])

private lemma ito_bc_tendsto {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω' → ℝ}
    (hBm : IsFilteredPreBrownian B ℱ' ν) (hBmeas : ∀ u, Measurable (B u))
    (hBcont : ∀ ω, Continuous (fun u ↦ B u ω)) (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T)
    (Vn : ℕ → TBoundedSP T ℱ') (φ : PredictableL2 ν ℱ' T)
    (hbd : ∀ n, ‖simpleAssemblyT (μ := ν) T ℱ' (Vn n) - φ‖ < 1 / ((n : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂ν, Tendsto (fun n ↦ itoSimpleProcess hBmeas (Vn n).val t ω)
      atTop (𝓝 (itoContinuousMod T hBmeas φ t ω)) := by
  have hsum_inv4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
    have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)
    exact ((summable_nat_add_iff 1).mpr h0).congr fun n ↦ by push_cast; rw [one_div]
  let err (n : ℕ) (ω : Ω') : ℝ :=
    itoSimpleProcess hBmeas (Vn n).val t ω - itoContinuousMod T hBmeas φ t ω
  let clmErr (n : ℕ) :=
    itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := ν) T ℱ' (Vn n) - φ)
  have h_ae_eq (n : ℕ) : err n =ᵐ[ν] fun ω ↦ clmErr n ω := by
    have h1 : itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := ν) T ℱ' (Vn n)) =ᵐ[ν]
        itoSimpleProcess hBmeas (Vn n).val t := by
      rw [itoProcessCLM_simpleAssemblyT hBm T t hBmeas (Vn n)]
      exact (memLp_itoSimpleProcess hBm hBmeas (Vn n).val t).coeFn_toLp
    have h2 := itoContinuousMod_modification hBm T hBmeas hBcont φ ht
    have h3 := (itoProcessCLM hBm T t hBmeas).map_sub (simpleAssemblyT (μ := ν) T ℱ' (Vn n)) φ
    filter_upwards [h1, h2, Lp.coeFn_sub
      (itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := ν) T ℱ' (Vn n)))
      (itoProcessCLM hBm T t hBmeas φ)] with ω h1ω h2ω hsubω
    dsimp only [err, clmErr]; rw [← h1ω, h2ω, ← Pi.sub_apply, ← hsubω, ← h3]
  have h_err_am (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((err n ω) ^ 2)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((Lp.stronglyMeasurable (clmErr n)).aemeasurable.congr (h_ae_eq n).symm).pow_const 2)
  have hts : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((err n ω) ^ 2) ∂ν < ⊤ := by
    rw [lintegral_tsum (f := fun n ω ↦ ENNReal.ofReal ((err n ω) ^ 2)) h_err_am]
    have hterm (n : ℕ) : ∫⁻ ω, ENNReal.ofReal ((err n ω) ^ 2) ∂ν ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 4) := by
      have hi : Integrable (fun ω ↦ (err n ω) ^ 2) ν :=
        (Lp.memLp (clmErr n)).norm.integrable_sq.congr ((h_ae_eq n).mono fun ω hω ↦ by
          dsimp only; rw [hω, Real.norm_eq_abs, sq_abs])
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h_eq : ∫ ω, (err n ω) ^ 2 ∂ν = ‖clmErr n‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((h_ae_eq n).mono fun ω hω ↦ by
          dsimp only; rw [hω]; simp only [RCLike.inner_apply, conj_trivial]; ring)
      rw [h_eq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (itoProcessCLM_norm_le hBm T t hBmeas _) 2).trans
        ((pow_le_pow_left₀ (norm_nonneg _) (hbd n).le 2).trans_eq (by
          rw [div_pow, one_pow, ← pow_mul]))
    calc ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((err n ω) ^ 2) ∂ν
        ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 4) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 4) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_inv4).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum h_err_am) hts.ne] with ω hω
  have htend0 : Tendsto (fun n ↦ (err n ω) ^ 2) atTop (𝓝 0) :=
    ((ENNReal.summable_toReal hω.ne).congr fun n ↦
      ENNReal.toReal_ofReal (sq_nonneg _)).tendsto_atTop_zero
  have h0 := (Real.continuous_sqrt.tendsto 0).comp htend0
  rw [Real.sqrt_zero] at h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h0.congr fun n ↦ by dsimp only [err, Function.comp_def]; rw [Real.sqrt_sq_eq_abs]; rfl

/-- **Pullback invariance of the Itô integral (`16.08`):**
for any canonical predictable integrand
`h : PredictableL2 (multiWienerMeasure d) (multiWienerFiltration d) T`, its pullback `h_pull`
along `brownianMultiPath W` satisfies
`∫₀ᵗ h_pull dW^j = (∫₀ᵗ h dB^j) ∘ brownianMultiPath W` `Q`-a.s. -/
theorem itoContinuousMod_comp_brownianPath_ae {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ Q)
    (T : ℝ≥0) (j : Fin d)
    (h : PredictableL2 (multiWienerMeasure d) (multiWienerFiltration d) T)
    (h_pull : PredictableL2 Q ℱ T)
    (hh_pull_ae : ⇑h_pull =ᵐ[trimMeasureT (μ := Q) T ℱ]
      fun z ↦ h (z.1, brownianMultiPath W hW.continuous_eval z.2))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂Q,
      itoContinuousMod T (hW.measurable j) h_pull t ω =
        itoContinuousMod T ((isIndepFilteredBrownian_multiWiener d).measurable j) h t
          (brownianMultiPath W hW.continuous_eval ω) := by
  let Φ := brownianMultiPath W hW.continuous_eval
  have hΦ_m : Measurable Φ := measurable_brownianMultiPath hW.measurable hW.continuous_eval
  have hΦ_f := measurable_brownianMultiPath_filtration hW
  have hΦ_p := measurable_prod_brownianMultiPath_predictable hW
  have hlaw : Q.map Φ = multiWienerMeasure d := map_brownian_eq_multiWienerMeasure hW
  have hprod_law : ((timeMeasureT T).prod Q).map (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) =
      (timeMeasureT T).prod (multiWienerMeasure d) := by
    have h1 : (timeMeasureT T).prod (Q.map Φ) =
        ((timeMeasureT T).prod Q).map (Prod.map id Φ) := by
      have hm := Measure.map_prod_map (timeMeasureT T) Q measurable_id hΦ_m
      rwa [Measure.map_id] at hm
    rw [show (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) = Prod.map id Φ from rfl, ← h1, hlaw]
  have htrim_law : @Measure.map _ _ ℱ.predictable (multiWienerFiltration d).predictable
      (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) (trimMeasureT (μ := Q) T ℱ) =
      trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d) := by
    refine @Measure.ext _ (multiWienerFiltration d).predictable _ _ fun S hS ↦ ?_
    have hf_m : Measurable (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) :=
      measurable_fst.prodMk (hΦ_m.comp measurable_snd)
    rw [Measure.map_apply hΦ_p hS, trimMeasureT, trimMeasureT,
      trim_measurableSet_eq ℱ.predictable_le_prod (hΦ_p hS),
      trim_measurableSet_eq (multiWienerFiltration d).predictable_le_prod hS,
      ← Measure.map_apply hf_m ((multiWienerFiltration d).predictable_le_prod S hS), hprod_law]
  have h_approx (n : ℕ) : ∃ V : TBoundedSP T (multiWienerFiltration d),
      ‖simpleAssemblyT (μ := multiWienerMeasure d) T (multiWienerFiltration d) V - h‖ <
        1 / ((n : ℝ) + 1) ^ 2 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨V, hV⟩ := (simpleAssemblyT_denseRange (μ := multiWienerMeasure d)
      T (multiWienerFiltration d)).exists_dist_lt h hpos
    rw [dist_comm, dist_eq_norm] at hV; exact ⟨V, hV⟩
  choose V hV using h_approx
  have hnorm_pull (n : ℕ) :
      ‖simpleAssemblyT (μ := Q) T ℱ (pullTBoundedSP Φ hΦ_f (V n)) - h_pull‖ =
        ‖simpleAssemblyT (μ := multiWienerMeasure d) T (multiWienerFiltration d) (V n) - h‖ := by
    have hsq : ‖simpleAssemblyT (μ := Q) T ℱ (pullTBoundedSP Φ hΦ_f (V n)) - h_pull‖ ^ 2 =
        ‖simpleAssemblyT (μ := multiWienerMeasure d)
          T (multiWienerFiltration d) (V n) - h‖ ^ 2 := by
      rw [lp_two_norm_sq_eq_integral, lp_two_norm_sq_eq_integral]
      have h1 : (fun z : ℝ≥0 × Ω ↦
            ((simpleAssemblyT (μ := Q) T ℱ (pullTBoundedSP Φ hΦ_f (V n)) - h_pull) z) ^ 2)
          =ᵐ[trimMeasureT (μ := Q) T ℱ]
          fun z ↦ ((V n).val z.1 (Φ z.2) - h (z.1, Φ z.2)) ^ 2 := by
        filter_upwards [Lp.coeFn_sub _ h_pull,
          coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := Q) T ℱ)
            (pullTBoundedSP Φ hΦ_f (V n)), hh_pull_ae] with z hs h2 h3
        rw [hs, Pi.sub_apply]
        have h2' : simpleAssemblyT (μ := Q) T ℱ (pullTBoundedSP Φ hΦ_f (V n)) z =
            (pullTBoundedSP Φ hΦ_f (V n)).val z.1 z.2 := h2
        rw [h2', h3, pullTBoundedSP_apply]
      have h2 : (fun z : ℝ≥0 × MultiWienerPath d ↦
            ((simpleAssemblyT (μ := multiWienerMeasure d) T (multiWienerFiltration d) (V n) - h) z)
              ^ 2)
          =ᵐ[trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d)]
          fun z ↦ ((V n).val z.1 z.2 - h z) ^ 2 := by
        filter_upwards [Lp.coeFn_sub _ h,
          coeFn_simpleAssemblyOfMeasure T (multiWienerFiltration d)
            (trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d)) (V n)]
          with z hs h2
        rw [hs, Pi.sub_apply]
        have h2' : simpleAssemblyT (μ := multiWienerMeasure d) T (multiWienerFiltration d)
            (V n) z = (V n).val z.1 z.2 := h2
        rw [h2']
      have h_int_eq1 : ∫ z, ((simpleAssemblyT (μ := Q) T ℱ
            (pullTBoundedSP Φ hΦ_f (V n)) - h_pull) z) ^ 2 ∂trimMeasureT (μ := Q) T ℱ =
          ∫ z, ((V n).val z.1 (Φ z.2) - h (z.1, Φ z.2)) ^ 2 ∂trimMeasureT (μ := Q) T ℱ :=
        integral_congr_ae h1
      have h_int_eq2 : ∫ z, ((simpleAssemblyT (μ := multiWienerMeasure d)
            T (multiWienerFiltration d) (V n) - h) z) ^ 2
            ∂trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d) =
          ∫ z, ((V n).val z.1 z.2 - h z) ^ 2
            ∂trimMeasureT (μ := multiWienerMeasure d) T (multiWienerFiltration d) :=
        integral_congr_ae h2
      let fn : ℝ≥0 × MultiWienerPath d → ℝ := fun z ↦ ((V n).val z.1 z.2 - h z) ^ 2
      have hfn_sm : StronglyMeasurable[(multiWienerFiltration d).predictable] fn := by
        let : MeasurableSpace (ℝ≥0 × MultiWienerPath d) := (multiWienerFiltration d).predictable
        exact (StronglyMeasurable.sub (V n).val.isStronglyPredictable
          (Lp.stronglyMeasurable h)).pow 2
      have h_map :
          ∫ z, fn z ∂(@Measure.map _ _ ℱ.predictable (multiWienerFiltration d).predictable
            (fun z : ℝ≥0 × Ω ↦ (z.1, Φ z.2)) (trimMeasureT (μ := Q) T ℱ)) =
          ∫ z, fn (z.1, Φ z.2) ∂trimMeasureT (μ := Q) T ℱ := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        let : MeasurableSpace (ℝ≥0 × MultiWienerPath d) := (multiWienerFiltration d).predictable
        exact integral_map hΦ_p.aemeasurable hfn_sm.aestronglyMeasurable
      rw [h_int_eq1, h_int_eq2]
      exact h_map.symm.trans (congrArg (fun ν ↦ ∫ z, fn z ∂ν) htrim_law)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h1 := ito_bc_tendsto (hW.brownian j) (hW.measurable j) (hW.continuous_eval j) T ht
    (fun n ↦ pullTBoundedSP Φ hΦ_f (V n)) h_pull (fun n ↦ (hnorm_pull n).symm ▸ hV n)
  have hW_can := isIndepFilteredBrownian_multiWiener d
  have h2_can := ito_bc_tendsto (hW_can.brownian j) (hW_can.measurable j) (hW_can.continuous_eval j)
    T ht V h hV
  have h2 : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ itoSimpleProcess (hW_can.measurable j) (V n).val t (Φ ω))
      atTop (𝓝 (itoContinuousMod T (hW_can.measurable j) h t (Φ ω))) := by
    rw [ae_iff] at h2_can ⊢
    have hsm_lhs (n : ℕ) : Measurable (itoSimpleProcess (hW_can.measurable j) (V n).val t) := by
      have h_eq : itoSimpleProcess (hW_can.measurable j) (V n).val t = fun w ↦
          ∑ p ∈ (V n).val.value.support, (V n).val.value p w *
            (w j (min p.2 t) - w j (min p.1 t)) := by
        ext w; rw [itoSimpleProcess_apply, Finsupp.sum]; rfl
      rw [h_eq]
      exact Finset.measurable_sum _ fun p hp ↦
        (((V n).val.measurable_value' p hp).mono ((multiWienerFiltration d).le p.1) le_rfl).mul
          ((hW_can.measurable j (min p.2 t)).sub (hW_can.measurable j (min p.1 t)))
    have hsm_rhs : Measurable (itoContinuousMod T (hW_can.measurable j) h t) :=
      (((itoContinuousMod_isStronglyPredictable (hW_can.brownian j) T (hW_can.measurable j)
        (hW_can.continuous_eval j) h).stronglyAdapted t).mono
        ((multiWienerFiltration d).le t)).measurable
    have hmeas_set : MeasurableSet {w : MultiWienerPath d |
        ¬ Tendsto (fun n ↦ itoSimpleProcess (hW_can.measurable j) (V n).val t w)
            atTop (𝓝 (itoContinuousMod T (hW_can.measurable j) h t w))} := by
      have : {w : MultiWienerPath d |
          Tendsto (fun n ↦ itoSimpleProcess (hW_can.measurable j) (V n).val t w)
            atTop (𝓝 (itoContinuousMod T (hW_can.measurable j) h t w))} =
          ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
            {w | |itoSimpleProcess (hW_can.measurable j) (V n).val t w -
              itoContinuousMod T (hW_can.measurable j) h t w| < 1 / ((k : ℝ) + 1)} := by
        ext w; simp only [Metric.tendsto_atTop, Real.dist_eq, mem_ofPred_eq, mem_iInter, mem_iUnion]
        exact ⟨fun hw k ↦ hw _ (by positivity), fun hw ε hε ↦ by
          obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
          obtain ⟨N, hN⟩ := hw k
          exact ⟨N, fun n hn ↦ (hN n hn).trans (by
            rw [div_lt_iff₀ (by positivity)]
            have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
            nlinarith)⟩⟩
      exact (this ▸ MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (continuous_abs.measurable.comp ((hsm_lhs n).sub hsm_rhs))
            measurable_const).compl
    change Q (Φ ⁻¹' {w : MultiWienerPath d |
        ¬ Tendsto (fun n ↦ itoSimpleProcess (hW_can.measurable j) (V n).val t w)
            atTop (𝓝 (itoContinuousMod T (hW_can.measurable j) h t w))}) = 0
    rw [← Measure.map_apply hΦ_m hmeas_set, hlaw]
    exact h2_can
  filter_upwards [h1, h2] with ω h1ω h2ω
  exact tendsto_nhds_unique h1ω
    (h2ω.congr fun n ↦ (itoSimpleProcess_pullTBoundedSP hW j (V n) t ω).symm)

end OptimizationDynamics.OptimalControl.Stochastic
