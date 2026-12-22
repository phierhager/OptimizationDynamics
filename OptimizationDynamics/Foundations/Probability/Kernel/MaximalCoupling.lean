/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.RadonNikodym
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Kernel.Feller
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling

/-! # Maximal Total-Variation Couplings and Measurable Coupling Selection (`4.13`)

This module constructs exact Dobrushin/Thorisson maximal total-variation couplings for probability
measures on arbitrary measurable spaces and for Markov kernels on countably generated spaces, and
proves measurable optimal Wasserstein-1 coupling kernel selection on compact metric spaces via
measurable Berge minimization.

## Main definitions and results

* `tvEDist`: total-variation extended distance `sup_A (μ A - ν A)` between probability measures.
* `maximalCoupling`: explicit Radon–Nikodym maximal coupling of two probability measures on an
  arbitrary measurable space, with exact marginals and Dobrushin off-diagonal equality
  `maximalCoupling μ ν {p | p.1 ≠ p.2} = tvEDist μ ν` (`maximalCoupling_offdiag_eq_tvEDist`).
* `tvEDist_le_coupling_offdiag`: coupling lower bound showing maximality over all couplings.
* `maximalCouplingKernel`, `maximalPairCouplingKernel`: measurable Markov kernel version built
  from Mathlib's `Kernel.rnDerivAux` under `[MeasurableSpace.CountableOrCountablyGenerated α γ]`.
* `dobrushin_tvEDist_comp_le`, `dobrushin_tvEDist_iterate_le`: Dobrushin total-variation
  contraction under uniform minorization / row-TV bounds.
* `exists_measurable_optimal_coupling_kernel`: measurable optimal Wasserstein-1 coupling selector
  for weakly continuous Markov kernels on compact metric spaces via `exists_measurable_minimizer`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

section TVDistance

variable {S : Type*} [MeasurableSpace S]

/-- Total-variation extended distance `sup_{A measurable} ENNReal.ofReal (μ.real A - ν.real A)`.
For probability measures this lies in `[0, 1]` and equals `(1/2) ∫⁻ |dμ/dλ - dν/dλ| dλ`. -/
noncomputable def tvEDist (μ ν : Measure S) : ℝ≥0∞ :=
  ⨆ (A : Set S) (_ : MeasurableSet A), ENNReal.ofReal (μ.real A - ν.real A)

lemma tvEDist_le_one (μ ν : Measure S) [IsProbabilityMeasure μ] : tvEDist μ ν ≤ 1 := by
  refine iSup₂_le fun A _ ↦ ?_
  calc ENNReal.ofReal (μ.real A - ν.real A)
      ≤ ENNReal.ofReal (μ.real A) := ENNReal.ofReal_le_ofReal (sub_le_self _ measureReal_nonneg)
    _ ≤ ENNReal.ofReal (μ.real Set.univ) :=
        ENNReal.ofReal_le_ofReal (measureReal_mono (Set.subset_univ A))
    _ = 1 := by simp [measureReal_def, measure_univ]

lemma tvEDist_self (μ : Measure S) : tvEDist μ μ = 0 := by
  simp [tvEDist]

lemma tvEDist_symm (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvEDist μ ν = tvEDist ν μ := by
  have hle : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      tvEDist μ₁ μ₂ ≤ tvEDist μ₂ μ₁ := fun μ₁ μ₂ _ _ ↦
    iSup₂_le fun A hA ↦ by
      have heq : μ₁.real A - μ₂.real A = μ₂.real Aᶜ - μ₁.real Aᶜ := by
        rw [measureReal_compl hA, measureReal_compl hA]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
        ring
      rw [heq]
      exact le_iSup₂ (f := fun B (_ : MeasurableSet B) ↦
        ENNReal.ofReal (μ₂.real B - μ₁.real B)) Aᶜ hA.compl
  exact le_antisymm (hle μ ν) (hle ν μ)

lemma measureReal_sub_le_tvEDist_toReal (μ ν : Measure S) [IsProbabilityMeasure μ]
    {A : Set S} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ (tvEDist μ ν).toReal := by
  have h1 : ENNReal.ofReal (μ.real A - ν.real A) ≤ tvEDist μ ν :=
    le_iSup₂ (f := fun B (_ : MeasurableSet B) ↦ ENNReal.ofReal (μ.real B - ν.real B)) A hA
  have hfin : tvEDist μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tvEDist_le_one μ ν)
  by_cases hnn : 0 ≤ μ.real A - ν.real A
  · rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
  · linarith [ENNReal.toReal_nonneg (a := tvEDist μ ν)]

lemma abs_measureReal_sub_le_tvEDist (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set S} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ (tvEDist μ ν).toReal := by
  rw [abs_le]
  refine ⟨?_, measureReal_sub_le_tvEDist_toReal μ ν hA⟩
  have := measureReal_sub_le_tvEDist_toReal ν μ hA
  rw [tvEDist_symm ν μ] at this
  linarith

/-- **Coupling lower bound (Dobrushin / Thorisson, `4.13`):** for every coupling `π` of two
probability measures `μ, ν`, `tvEDist μ ν ≤ π {p | p.1 ≠ p.2}`.

Adapted from [thorisson2000]: differs from the source inequality by stating it directly for the
extended total-variation distance `tvEDist` on arbitrary measurable spaces without assuming a
measurable diagonal. -/
@[main_result, cite thorisson2000 "Maximal coupling inequality" (relation := adapted)]
theorem tvEDist_le_coupling_offdiag {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (S × S)} (hπ : IsCoupling π μ ν) :
    tvEDist μ ν ≤ π {p : S × S | p.1 ≠ p.2} := by
  refine iSup₂_le fun A hA ↦ ?_
  have hsub : (Prod.fst ⁻¹' A : Set (S × S)) ⊆
      (Prod.snd ⁻¹' A) ∪ {p : S × S | p.1 ≠ p.2} := by
    rintro ⟨x, y⟩ hx
    by_cases hxy : x = y
    · exact Or.inl (hxy ▸ hx)
    · exact Or.inr hxy
  have h_le : μ A ≤ ν A + π {p : S × S | p.1 ≠ p.2} := by
    calc μ A = π (Prod.fst ⁻¹' A) := by rw [← hπ.map_fst, Measure.map_apply measurable_fst hA]
      _ ≤ π ((Prod.snd ⁻¹' A) ∪ {p : S × S | p.1 ≠ p.2}) := measure_mono hsub
      _ ≤ π (Prod.snd ⁻¹' A) + π {p : S × S | p.1 ≠ p.2} := measure_union_le _ _
      _ = ν A + π {p : S × S | p.1 ≠ p.2} := by
            rw [← hπ.map_snd, Measure.map_apply measurable_snd hA]
  by_cases hnn : 0 ≤ μ.real A - ν.real A
  · have hsub_eq : ENNReal.ofReal (μ.real A - ν.real A) = μ A - ν A := by
      rw [measureReal_def, measureReal_def,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top μ A),
        ENNReal.ofReal_toReal (measure_ne_top ν A)]
    rw [hsub_eq]
    exact tsub_le_iff_left.mpr h_le
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hnn)]
    exact bot_le

/-- Overlap measure `μ ∧ ν := (μ + ν).withDensity (fun x ↦ min (dμ/d(μ+ν)) (dν/d(μ+ν)))`. -/
noncomputable def measureOverlap (μ ν : Measure S) : Measure S :=
  let lam := μ + ν
  lam.withDensity (fun x ↦ min (μ.rnDeriv lam x) (ν.rnDeriv lam x))

/-- Exact total-variation identity `tvEDist μ ν = 1 - (μ ∧ ν) Set.univ` on any measurable space. -/
lemma tvEDist_eq_one_sub_overlap (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvEDist μ ν = 1 - measureOverlap μ ν Set.univ := by
  let lam := μ + ν
  let p := μ.rnDeriv lam
  let q := ν.rnDeriv lam
  let m : S → ℝ≥0∞ := fun x ↦ min (p x) (q x)
  have hp_m : Measurable p := Measure.measurable_rnDeriv μ lam
  have hq_m : Measurable q := Measure.measurable_rnDeriv ν lam
  have hm_m : Measurable m := hp_m.min hq_m
  have hμ_ac : μ ≪ lam := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hν_ac : ν ≪ lam := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  have hμ_eq : ∀ A, MeasurableSet A → μ A = ∫⁻ x in A, p x ∂lam := fun A hA ↦
    (Measure.setLIntegral_rnDeriv hμ_ac A).symm
  have hν_eq : ∀ A, MeasurableSet A → ν A = ∫⁻ x in A, q x ∂lam := fun A hA ↦
    (Measure.setLIntegral_rnDeriv hν_ac A).symm
  have hov_le : measureOverlap μ ν Set.univ ≤ 1 := by
    calc measureOverlap μ ν Set.univ = ∫⁻ x, m x ∂lam := by
            rw [measureOverlap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ ∫⁻ x, p x ∂lam := lintegral_mono fun x ↦ min_le_left _ _
      _ = μ Set.univ := by
            simpa [Measure.restrict_univ] using (hμ_eq Set.univ MeasurableSet.univ).symm
      _ = 1 := measure_univ
  have hp_sub_int : ∀ A, MeasurableSet A →
      ∫⁻ x in A, (p x - m x) ∂lam = μ A - measureOverlap μ ν A := fun A hA ↦ by
    have hfin : ∫⁻ x in A, m x ∂lam ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((setLIntegral_mono' hA fun x _ ↦ le_rfl).trans
          (by
            have h1 : ∫⁻ x in A, m x ∂lam ≤ ∫⁻ x, m x ∂lam := setLIntegral_le_lintegral _ _
            have h2 : ∫⁻ x, m x ∂lam = measureOverlap μ ν Set.univ := by
              rw [measureOverlap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            exact (h1.trans h2.le).trans hov_le))
    rw [lintegral_sub hm_m hfin (ae_of_all _ fun x ↦ min_le_left _ _),
      ← hμ_eq A hA, measureOverlap, withDensity_apply _ hA]
  have h_pos_set : MeasurableSet {x : S | q x ≤ p x} := measurableSet_le hq_m hp_m
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun A hA ↦ ?_
    have h_diff : μ A - ν A ≤ ∫⁻ x in A, (p x - m x) ∂lam := by
      have hm_le_ν : measureOverlap μ ν A ≤ ν A := by
        rw [measureOverlap, withDensity_apply _ hA, hν_eq A hA]
        exact lintegral_mono fun x ↦ min_le_right _ _
      rw [hp_sub_int A hA]
      exact tsub_le_tsub_left hm_le_ν (μ A)
    have h_mono : ∫⁻ x in A, (p x - m x) ∂lam ≤ ∫⁻ x, (p x - m x) ∂lam :=
      setLIntegral_le_lintegral _ _
    have h_tot : ∫⁻ x, (p x - m x) ∂lam = 1 - measureOverlap μ ν Set.univ := by
      simpa [Measure.restrict_univ, measure_univ] using hp_sub_int Set.univ MeasurableSet.univ
    by_cases hnn : 0 ≤ μ.real A - ν.real A
    · have hsub_eq : ENNReal.ofReal (μ.real A - ν.real A) = μ A - ν A := by
        rw [measureReal_def, measureReal_def,
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top μ A),
          ENNReal.ofReal_toReal (measure_ne_top ν A)]
      rw [hsub_eq]; exact h_diff.trans (h_mono.trans h_tot.le)
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hnn)]; exact bot_le
  · let B := {x : S | q x ≤ p x}
    have h_compl : ∀ x ∈ Bᶜ, p x - m x = 0 := fun x hx ↦ by
      have hlt : p x < q x := lt_of_not_ge hx
      simp [m, min_eq_left hlt.le]
    have h_on_B : ∀ x ∈ B, m x = q x := fun x hx ↦ min_eq_right hx
    have h_μB : μ B - ν B = 1 - measureOverlap μ ν Set.univ := by
      have h1 : ∫⁻ x in B, (p x - m x) ∂lam = ∫⁻ x, (p x - m x) ∂lam := by
        have hzero : ∫⁻ x in Bᶜ, (p x - m x) ∂lam = 0 :=
          (lintegral_eq_zero_iff (hp_m.sub hm_m)).mpr
            (ae_restrict_of_forall_mem h_pos_set.compl fun x hx ↦ h_compl x hx)
        have h_add := lintegral_add_compl (μ := lam) (f := fun x ↦ p x - m x) h_pos_set
        rw [hzero, add_zero] at h_add
        exact h_add
      have h2 : measureOverlap μ ν B = ν B := by
        rw [measureOverlap, withDensity_apply _ h_pos_set, hν_eq B h_pos_set]
        exact setLIntegral_congr_fun h_pos_set fun x hx ↦ h_on_B x hx
      have h3 : ∫⁻ x, (p x - m x) ∂lam = 1 - measureOverlap μ ν Set.univ := by
        simpa [Measure.restrict_univ, measure_univ] using hp_sub_int Set.univ MeasurableSet.univ
      rw [← h2, ← hp_sub_int B h_pos_set, h1, h3]
    have h_le : ν B ≤ μ B := by
      rw [hμ_eq B h_pos_set, hν_eq B h_pos_set]
      exact setLIntegral_mono' h_pos_set fun x hx ↦ hx
    have hsub_eq : ENNReal.ofReal (μ.real B - ν.real B) = μ B - ν B := by
      rw [measureReal_def, measureReal_def,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top μ B),
        ENNReal.ofReal_toReal (measure_ne_top ν B)]
    rw [← h_μB, ← hsub_eq]
    exact le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦
      ENNReal.ofReal (μ.real A - ν.real A)) B h_pos_set

/-- **Explicit maximal total-variation coupling (`4.13`)** of any two probability measures `μ, ν`
on an arbitrary measurable space `(S, 𝒮)` (no topology or standard-Borel assumption needed). -/
noncomputable def maximalCoupling (μ ν : Measure S) : Measure (S × S) :=
  let ov := measureOverlap μ ν
  let rL := μ - ov
  let rR := ν - ov
  ov.map (fun x ↦ (x, x)) + (rL Set.univ)⁻¹ • (rL.prod rR)

private lemma overlap_le_left (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureOverlap μ ν ≤ μ := Measure.le_iff.mpr fun A hA ↦ by
  let lam := μ + ν
  have hμ_ac : μ ≪ lam := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  calc measureOverlap μ ν A = ∫⁻ x in A, min (μ.rnDeriv lam x) (ν.rnDeriv lam x) ∂lam :=
        withDensity_apply _ hA
    _ ≤ ∫⁻ x in A, μ.rnDeriv lam x ∂lam := lintegral_mono fun x ↦ min_le_left _ _
    _ = μ A := Measure.setLIntegral_rnDeriv hμ_ac A

private lemma overlap_le_right (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureOverlap μ ν ≤ ν := Measure.le_iff.mpr fun A hA ↦ by
  let lam := μ + ν
  have hν_ac : ν ≪ lam := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  calc measureOverlap μ ν A = ∫⁻ x in A, min (μ.rnDeriv lam x) (ν.rnDeriv lam x) ∂lam :=
        withDensity_apply _ hA
    _ ≤ ∫⁻ x in A, ν.rnDeriv lam x ∂lam := lintegral_mono fun x ↦ min_le_right _ _
    _ = ν A := Measure.setLIntegral_rnDeriv hν_ac A

/-- `maximalCoupling μ ν` is a genuine coupling of `μ` and `ν`. -/
theorem isCoupling_maximalCoupling (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling (maximalCoupling μ ν) μ ν := by
  let ov := measureOverlap μ ν
  let rL := μ - ov
  let rR := ν - ov
  have hovL : ov ≤ μ := overlap_le_left μ ν
  have hovR : ov ≤ ν := overlap_le_right μ ν
  have : IsFiniteMeasure ov := isFiniteMeasure_of_le μ hovL
  have h_rL_univ : rL Set.univ = 1 - ov Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ hovL, measure_univ]
  have h_rR_univ : rR Set.univ = 1 - ov Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ hovR, measure_univ]
  have h_fin_L : rL Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [h_rL_univ]; exact tsub_le_self)
  have h_eq_R : rR Set.univ = rL Set.univ := h_rR_univ.trans h_rL_univ.symm
  have h_diag_m : Measurable (fun x : S ↦ (x, x)) := measurable_id.prodMk measurable_id
  constructor
  · ext A hA
    rw [Measure.map_apply measurable_fst hA, maximalCoupling, Measure.add_apply,
      Measure.map_apply h_diag_m (measurable_fst hA), Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : S ↦ (x, x)) ⁻¹' (Prod.fst ⁻¹' A) = A := rfl
    have hprod : rL.prod rR (Prod.fst ⁻¹' A) = rL A * rR Set.univ := by
      have : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set S) := by ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod]
    rw [hpre, hprod, h_eq_R]
    by_cases hz : rL Set.univ = 0
    · have hA0 : rL A = 0 := measure_mono_null (Set.subset_univ A) hz
      have h_eq : ov A = μ A := by
        have := Measure.sub_apply hA hovL
        rw [hA0] at this
        have hle : ov A ≤ μ A := Measure.le_iff.mp hovL A hA
        exact le_antisymm hle (tsub_eq_zero_iff_le.mp this.symm)
      simp only [hz, hA0, mul_zero, add_zero]
      exact h_eq
    · rw [mul_comm (rL A), ← mul_assoc, ENNReal.inv_mul_cancel hz h_fin_L, one_mul,
        Measure.sub_apply hA hovL, add_tsub_cancel_of_le (Measure.le_iff.mp hovL A hA)]
  · ext A hA
    rw [Measure.map_apply measurable_snd hA, maximalCoupling, Measure.add_apply,
      Measure.map_apply h_diag_m (measurable_snd hA), Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : S ↦ (x, x)) ⁻¹' (Prod.snd ⁻¹' A) = A := rfl
    have hprod : rL.prod rR (Prod.snd ⁻¹' A) = rL Set.univ * rR A := by
      have : Prod.snd ⁻¹' A = (Set.univ : Set S) ×ˢ A := by ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod]
    rw [hpre, hprod]
    by_cases hz : rL Set.univ = 0
    · have hR0 : rR A = 0 := measure_mono_null (Set.subset_univ A) (h_eq_R.trans hz)
      have h_eq : ov A = ν A := by
        have := Measure.sub_apply hA hovR
        rw [hR0] at this
        have hle : ov A ≤ ν A := Measure.le_iff.mp hovR A hA
        exact le_antisymm hle (tsub_eq_zero_iff_le.mp this.symm)
      simp only [hz, hR0, mul_zero, add_zero]
      exact h_eq
    · rw [← mul_assoc, ENNReal.inv_mul_cancel hz h_fin_L, one_mul,
        Measure.sub_apply hA hovR, add_tsub_cancel_of_le (Measure.le_iff.mp hovR A hA)]

/-- **Exact Dobrushin–Thorisson maximal coupling theorem (`4.13`):** whenever the diagonal of
`S × S` is measurable (e.g. any second-countable T₂ / Polish / standard Borel / countable space),
`maximalCoupling μ ν` attains the exact total-variation lower bound on `{p | p.1 ≠ p.2}`.

Adapted from [thorisson2000]: differs from the source construction by building the overlap and
residual components via Mathlib Radon–Nikodym derivatives against `μ + ν` and exposing the bound
directly for `tvEDist`. -/
@[main_result, cite thorisson2000 "Exact maximal coupling attainment" (relation := adapted)]
theorem maximalCoupling_offdiag_eq_tvEDist (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdiag : MeasurableSet (Set.diagonal S)) :
    maximalCoupling μ ν {p : S × S | p.1 ≠ p.2} = tvEDist μ ν := by
  have hc := isCoupling_maximalCoupling μ ν
  have : IsProbabilityMeasure (maximalCoupling μ ν) := hc.isProbabilityMeasure
  have hge : tvEDist μ ν ≤ maximalCoupling μ ν {p : S × S | p.1 ≠ p.2} :=
    tvEDist_le_coupling_offdiag hc
  have hle_diag : measureOverlap μ ν Set.univ ≤ maximalCoupling μ ν (Set.diagonal S) := by
    have hd_m : Measurable (fun x : S ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [maximalCoupling, Measure.add_apply, Measure.map_apply hd_m hdiag]
    have hpre : (fun x : S ↦ (x, x)) ⁻¹' Set.diagonal S = Set.univ := by ext x; simp
    rw [hpre]
    exact le_add_of_nonneg_right bot_le
  have hcompl : {p : S × S | p.1 ≠ p.2} = (Set.diagonal S)ᶜ := by ext ⟨x, y⟩; simp [Set.diagonal]
  have hle : maximalCoupling μ ν {p : S × S | p.1 ≠ p.2} ≤ tvEDist μ ν := by
    rw [hcompl, measure_compl hdiag (measure_ne_top _ _), measure_univ,
      tvEDist_eq_one_sub_overlap]
    exact tsub_le_tsub_left hle_diag 1
  exact le_antisymm hle hge

end TVDistance

section MaximalCouplingKernel

variable {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
  [MeasurableSpace.CountableOrCountablyGenerated α γ]

/-- Overlap sub-Markov kernel `(κ ∧ η)(a) = (κ a + η a).withDensity (min (p a) (q a))` built from
Mathlib's jointly measurable `Kernel.rnDerivAux`. -/
noncomputable def kernelOverlap (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Kernel α γ :=
  (κ + η).withDensity (fun a x ↦
    min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x))
      (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x)))

/-- Left residual sub-Markov kernel `κ - (κ ∧ η)`. -/
noncomputable def kernelResL (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Kernel α γ :=
  (κ + η).withDensity (fun a x ↦
    Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) -
      min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x))
        (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x)))

/-- Right residual sub-Markov kernel `η - (κ ∧ η)`. -/
noncomputable def kernelResR (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Kernel α γ :=
  (κ + η).withDensity (fun a x ↦
    Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) -
      min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x))
        (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x)))

private lemma measurable_ov_density (κ η : Kernel α γ) :
    Measurable (fun p : α × γ ↦
      ((min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) p.1 p.2))
        (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) p.1 p.2)) : ℝ≥0) : ℝ≥0∞)) := by
  fun_prop

private lemma measurable_resL_density (κ η : Kernel α γ) :
    Measurable (fun p : α × γ ↦
      ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) p.1 p.2) -
        min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) p.1 p.2))
          (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) p.1 p.2)) : ℝ≥0) : ℝ≥0∞)) := by
  fun_prop

private lemma measurable_resR_density (κ η : Kernel α γ) :
    Measurable (fun p : α × γ ↦
      ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) p.1 p.2) -
        min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) p.1 p.2))
          (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) p.1 p.2)) : ℝ≥0) : ℝ≥0∞)) := by
  fun_prop

lemma kernelOverlap_add_resL (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    kernelOverlap κ η + kernelResL κ η = κ := by
  rw [kernelOverlap, kernelResL,
    ← Kernel.withDensity_add_right (measurable_ov_density κ η) (measurable_resL_density κ η)]
  have h_eq :
      (fun a x ↦
        min ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞)
          ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞)) +
      (fun a x ↦
        ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞) -
          ((min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x))
            (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x)) : ℝ≥0) : ℝ≥0∞)) =
      fun a x ↦ ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞) := by
    ext a x
    simp only [Pi.add_apply, ← ENNReal.coe_min, ← ENNReal.coe_sub, ← ENNReal.coe_add,
      add_tsub_cancel_of_le (min_le_left _ _)]
  rw [h_eq]
  exact Kernel.withDensity_rnDerivAux κ η

lemma kernelOverlap_add_resR (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    kernelOverlap κ η + kernelResR κ η = η := by
  rw [kernelOverlap, kernelResR,
    ← Kernel.withDensity_add_right (measurable_ov_density κ η) (measurable_resR_density κ η)]
  have h_eq :
      (fun a x ↦
        min ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞)
          ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞)) +
      (fun a x ↦
        ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞) -
          ((min (Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x))
            (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x)) : ℝ≥0) : ℝ≥0∞)) =
      fun a x ↦ ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞) := by
    ext a x
    simp only [Pi.add_apply, ← ENNReal.coe_min, ← ENNReal.coe_sub, ← ENNReal.coe_add,
      add_tsub_cancel_of_le (min_le_right _ _)]
  rw [h_eq]
  exact Kernel.withDensity_one_sub_rnDerivAux κ η

instance isFiniteKernel_kernelOverlap (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    IsFiniteKernel (kernelOverlap κ η) :=
  let ⟨C, hC, hbd⟩ := IsFiniteKernel.exists_univ_le (κ := κ)
  ⟨⟨C, hC, fun a ↦ by
    have h := congrArg (fun k : Kernel α γ ↦ k a Set.univ) (kernelOverlap_add_resL κ η)
    have hle : kernelOverlap κ η a Set.univ ≤ κ a Set.univ := by
      rw [← h, add_apply, Measure.add_apply]; exact le_add_of_nonneg_right bot_le
    exact hle.trans (hbd a)⟩⟩

instance isFiniteKernel_kernelResL (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    IsFiniteKernel (kernelResL κ η) :=
  let ⟨C, hC, hbd⟩ := IsFiniteKernel.exists_univ_le (κ := κ)
  ⟨⟨C, hC, fun a ↦ by
    have h := congrArg (fun k : Kernel α γ ↦ k a Set.univ) (kernelOverlap_add_resL κ η)
    have hle : kernelResL κ η a Set.univ ≤ κ a Set.univ := by
      rw [← h, add_apply, Measure.add_apply]; exact le_add_of_nonneg_left bot_le
    exact hle.trans (hbd a)⟩⟩

instance isFiniteKernel_kernelResR (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    IsFiniteKernel (kernelResR κ η) :=
  let ⟨C, hC, hbd⟩ := IsFiniteKernel.exists_univ_le (κ := η)
  ⟨⟨C, hC, fun a ↦ by
    have h := congrArg (fun k : Kernel α γ ↦ k a Set.univ) (kernelOverlap_add_resR κ η)
    have hle : kernelResR κ η a Set.univ ≤ η a Set.univ := by
      rw [← h, add_apply, Measure.add_apply]; exact le_add_of_nonneg_left bot_le
    exact hle.trans (hbd a)⟩⟩

/-- **Measurable maximal total-variation coupling kernel (`4.13`)** for any two Markov kernels
`κ, η : Kernel α γ` under `[MeasurableSpace.CountableOrCountablyGenerated α γ]`.
Every row `a` is an exact maximal coupling of `κ a` and `η a`. -/
noncomputable def maximalCouplingKernel (κ η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Kernel α (γ × γ) :=
  (kernelOverlap κ η).map (fun x ↦ (x, x)) +
    Kernel.withDensity (kernelResL κ η ×ₖ kernelResR κ η) (fun a _ ↦ (kernelResL κ η a Set.univ)⁻¹)

private lemma kernelRes_univ_eq (κ η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] (a : α) :
    kernelResR κ η a Set.univ = kernelResL κ η a Set.univ := by
  have h1 : kernelOverlap κ η a Set.univ + kernelResL κ η a Set.univ = 1 := by
    have := congrArg (fun k : Kernel α γ ↦ k a Set.univ) (kernelOverlap_add_resL κ η)
    simpa [add_apply, Measure.add_apply, measure_univ] using this
  have h2 : kernelOverlap κ η a Set.univ + kernelResR κ η a Set.univ = 1 := by
    have := congrArg (fun k : Kernel α γ ↦ k a Set.univ) (kernelOverlap_add_resR κ η)
    simpa [add_apply, Measure.add_apply, measure_univ] using this
  have hfin : kernelOverlap κ η a Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← h1]; exact le_add_of_nonneg_right bot_le)
  exact (ENNReal.add_right_inj hfin).mp (h2.trans h1.symm)

private lemma measurable_resL_inv (κ η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun p : α × (γ × γ) ↦ (kernelResL κ η p.1 Set.univ)⁻¹) :=
  measurable_inv.comp ((Kernel.measurable_coe (kernelResL κ η) MeasurableSet.univ).comp
    measurable_fst)

theorem isCoupling_maximalCouplingKernel (κ η : Kernel α γ)
    [IsMarkovKernel κ] [IsMarkovKernel η] (a : α) :
    IsCoupling (maximalCouplingKernel κ η a) (κ a) (η a) := by
  have hdiag_m : Measurable (fun x : γ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hfin_L : kernelResL κ η a Set.univ ≠ ⊤ := measure_ne_top _ _
  have hEq : kernelResR κ η a Set.univ = kernelResL κ η a Set.univ := kernelRes_univ_eq κ η a
  have hL_sum : ∀ A, MeasurableSet A →
      kernelOverlap κ η a A + kernelResL κ η a A = κ a A := fun A hA ↦ by
    have := congrArg (fun k : Kernel α γ ↦ k a A) (kernelOverlap_add_resL κ η)
    simpa [add_apply, Measure.add_apply] using this
  have hR_sum : ∀ A, MeasurableSet A →
      kernelOverlap κ η a A + kernelResR κ η a A = η a A := fun A hA ↦ by
    have := congrArg (fun k : Kernel α γ ↦ k a A) (kernelOverlap_add_resR κ η)
    simpa [add_apply, Measure.add_apply] using this
  constructor
  · ext A hA
    rw [Measure.map_apply measurable_fst hA, maximalCouplingKernel, add_apply,
      Measure.add_apply, Kernel.map_apply _ hdiag_m, Measure.map_apply hdiag_m (measurable_fst hA),
      Kernel.withDensity_apply' _ (measurable_resL_inv κ η) a (Prod.fst ⁻¹' A),
      lintegral_const, Measure.restrict_apply_univ, Kernel.prod_apply,
      Measure.prod_apply (measurable_fst hA)]
    have hpre : (fun x : γ ↦ (x, x)) ⁻¹' (Prod.fst ⁻¹' A) = A := rfl
    have hprod : ∫⁻ x, kernelResR κ η a (Prod.mk x ⁻¹' (Prod.fst ⁻¹' A)) ∂kernelResL κ η a =
        kernelResL κ η a A * kernelResR κ η a Set.univ := by
      have h_eq : ∫⁻ x, kernelResR κ η a (Prod.mk x ⁻¹' (Prod.fst ⁻¹' A)) ∂kernelResL κ η a =
          ∫⁻ x, A.indicator (fun _ ↦ kernelResR κ η a Set.univ) x ∂kernelResL κ η a :=
        lintegral_congr fun x ↦ by
          by_cases hx : x ∈ A
          · have : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A) = (Set.univ : Set γ) := by
              ext y; simp [hx]
            rw [this, Set.indicator_of_mem hx]
          · have : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A) = (∅ : Set γ) := by
              ext y; simp [hx]
            rw [this, measure_empty, Set.indicator_of_notMem hx]
      rw [h_eq, lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    rw [hpre, hprod, hEq]
    by_cases hz : kernelResL κ η a Set.univ = 0
    · have hA0 : kernelResL κ η a A = 0 := measure_mono_null (Set.subset_univ A) hz
      have h_eq : kernelOverlap κ η a A = κ a A := by
        have h := hL_sum A hA
        rw [hA0, add_zero] at h
        exact h
      simp only [hz, hA0, mul_zero, add_zero]
      exact h_eq
    · rw [mul_comm (kernelResL κ η a A), ← mul_assoc, ENNReal.inv_mul_cancel hz hfin_L,
        one_mul, hL_sum A hA]
  · ext A hA
    rw [Measure.map_apply measurable_snd hA, maximalCouplingKernel, add_apply,
      Measure.add_apply, Kernel.map_apply _ hdiag_m, Measure.map_apply hdiag_m (measurable_snd hA),
      Kernel.withDensity_apply' _ (measurable_resL_inv κ η) a (Prod.snd ⁻¹' A),
      lintegral_const, Measure.restrict_apply_univ, Kernel.prod_apply,
      Measure.prod_apply (measurable_snd hA)]
    have hpre : (fun x : γ ↦ (x, x)) ⁻¹' (Prod.snd ⁻¹' A) = A := rfl
    have hprod : ∫⁻ x, kernelResR κ η a (Prod.mk x ⁻¹' (Prod.snd ⁻¹' A)) ∂kernelResL κ η a =
        kernelResL κ η a Set.univ * kernelResR κ η a A := by
      have : ∀ x : γ, Prod.mk x ⁻¹' (Prod.snd ⁻¹' A) = A := fun _ ↦ rfl
      simp_rw [this, lintegral_const, mul_comm]
    rw [hpre, hprod]
    by_cases hz : kernelResL κ η a Set.univ = 0
    · have hR0 : kernelResR κ η a A = 0 := measure_mono_null (Set.subset_univ A) (hEq.trans hz)
      have h_eq : kernelOverlap κ η a A = η a A := by
        have h := hR_sum A hA
        rw [hR0, add_zero] at h
        exact h
      simp only [hz, hR0, mul_zero, add_zero]
      exact h_eq
    · rw [← mul_assoc, ENNReal.inv_mul_cancel hz hfin_L, one_mul, hR_sum A hA]

instance isMarkovKernel_maximalCouplingKernel (κ η : Kernel α γ)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (maximalCouplingKernel κ η) :=
  ⟨fun a ↦ (isCoupling_maximalCouplingKernel κ η a).isProbabilityMeasure⟩

/-- Every row of `maximalCouplingKernel κ η` attains the exact total-variation distance
`tvEDist (κ a) (η a)` on `{p | p.1 ≠ p.2}` whenever the diagonal of `γ × γ` is measurable. -/
theorem maximalCouplingKernel_offdiag_eq_tvEDist (κ η : Kernel α γ)
    [IsMarkovKernel κ] [IsMarkovKernel η]
    (hdiag : MeasurableSet (Set.diagonal γ)) (a : α) :
    maximalCouplingKernel κ η a {p : γ × γ | p.1 ≠ p.2} = tvEDist (κ a) (η a) := by
  have hc := isCoupling_maximalCouplingKernel κ η a
  have : IsProbabilityMeasure (maximalCouplingKernel κ η a) := hc.isProbabilityMeasure
  have hge := tvEDist_le_coupling_offdiag hc
  have h_ov_eq : kernelOverlap κ η a Set.univ = measureOverlap (κ a) (η a) Set.univ := by
    let lam := κ a + η a
    have h_ac_k : κ a ≪ lam := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
    have h_ac_n : η a ≪ lam := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
    have hp_ae : (fun x ↦ ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞))
        =ᵐ[lam] (κ a).rnDeriv lam := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (by fun_prop)
        (Measure.measurable_rnDeriv _ _) fun A hA _ ↦ ?_
      have h_rn := congrArg (fun k : Kernel α γ ↦ k a A) (Kernel.withDensity_rnDerivAux κ η)
      rw [Kernel.withDensity_apply' _ (by fun_prop) a A] at h_rn
      exact h_rn.trans (Measure.setLIntegral_rnDeriv h_ac_k A).symm
    have hq_ae : (fun x ↦ ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞))
        =ᵐ[lam] (η a).rnDeriv lam := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (by fun_prop)
        (Measure.measurable_rnDeriv _ _) fun A hA _ ↦ ?_
      have h_rn := congrArg (fun k : Kernel α γ ↦ k a A) (Kernel.withDensity_one_sub_rnDerivAux κ η)
      rw [Kernel.withDensity_apply' _ (by fun_prop) a A] at h_rn
      exact h_rn.trans (Measure.setLIntegral_rnDeriv h_ac_n A).symm
    rw [kernelOverlap, Kernel.withDensity_apply' _ (measurable_ov_density κ η) a Set.univ,
      measureOverlap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.restrict_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [hp_ae, hq_ae] with x hpx hqx
    change min ((Real.toNNReal (Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞)
        ((Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a x) : ℝ≥0) : ℝ≥0∞) =
      min ((κ a).rnDeriv lam x) ((η a).rnDeriv lam x)
    rw [hpx, hqx]
  have hle_diag : measureOverlap (κ a) (η a) Set.univ ≤
      maximalCouplingKernel κ η a (Set.diagonal γ) := by
    have hd_m : Measurable (fun x : γ ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [← h_ov_eq, maximalCouplingKernel, add_apply, Measure.add_apply,
      Kernel.map_apply _ hd_m, Measure.map_apply hd_m hdiag]
    have hpre : (fun x : γ ↦ (x, x)) ⁻¹' Set.diagonal γ = Set.univ := by ext x; simp
    rw [hpre]
    exact le_add_of_nonneg_right bot_le
  have hcompl : {p : γ × γ | p.1 ≠ p.2} = (Set.diagonal γ)ᶜ := by ext ⟨x, y⟩; simp [Set.diagonal]
  have hle : maximalCouplingKernel κ η a {p : γ × γ | p.1 ≠ p.2} ≤ tvEDist (κ a) (η a) := by
    rw [hcompl, measure_compl hdiag (measure_ne_top _ _), measure_univ,
      tvEDist_eq_one_sub_overlap]
    exact tsub_le_tsub_left hle_diag 1
  exact le_antisymm hle hge

/-- Symmetric pair coupling kernel `(x, y) ↦ maximalCoupling (K x) (K y)` for a Markov kernel `K`
on a countably generated measurable space. -/
noncomputable def maximalPairCouplingKernel {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (K : Kernel S S) [IsMarkovKernel K] :
    Kernel (S × S) (S × S) :=
  maximalCouplingKernel (K.comap Prod.fst measurable_fst) (K.comap Prod.snd measurable_snd)

instance isMarkovKernel_maximalPairCouplingKernel {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (K : Kernel S S) [IsMarkovKernel K] :
    IsMarkovKernel (maximalPairCouplingKernel K) := by
  unfold maximalPairCouplingKernel; infer_instance

lemma isCoupling_maximalPairCouplingKernel {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (K : Kernel S S) [IsMarkovKernel K] (p : S × S) :
    IsCoupling (maximalPairCouplingKernel K p) (K p.1) (K p.2) := by
  simpa [maximalPairCouplingKernel, Kernel.comap_apply] using
    isCoupling_maximalCouplingKernel (K.comap Prod.fst measurable_fst)
      (K.comap Prod.snd measurable_snd) p

lemma maximalPairCouplingKernel_offdiag_eq_tvEDist {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (K : Kernel S S) [IsMarkovKernel K]
    (hdiag : MeasurableSet (Set.diagonal S)) (p : S × S) :
    maximalPairCouplingKernel K p {q : S × S | q.1 ≠ q.2} = tvEDist (K p.1) (K p.2) := by
  simpa [maximalPairCouplingKernel, Kernel.comap_apply] using
    maximalCouplingKernel_offdiag_eq_tvEDist (K.comap Prod.fst measurable_fst)
      (K.comap Prod.snd measurable_snd) hdiag p

/-- **Dobrushin total-variation contraction (`4.13`):** if `tvEDist (K x) (K y) ≤ ρ` for all
`x, y ∈ S`, then `tvEDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ ρ * tvEDist μ ν`.

Adapted from [thorisson2000]: differs from the source proof by composing `maximalCoupling μ ν`
with the measurable Radon–Nikodym `maximalPairCouplingKernel K` on countably generated spaces. -/
@[main_result, cite thorisson2000 "Dobrushin total-variation contraction" (relation := adapted)]
theorem dobrushin_tvEDist_comp_le {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (K : Kernel S S) [IsMarkovKernel K]
    (hdiag : MeasurableSet (Set.diagonal S)) {ρ : ℝ≥0∞}
    (hρ : ∀ x y : S, tvEDist (K x) (K y) ≤ ρ)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvEDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ ρ * tvEDist μ ν := by
  let π := maximalCoupling μ ν
  let C := maximalPairCouplingKernel K
  have hπ : IsCoupling π μ ν := isCoupling_maximalCoupling μ ν
  have hc' : IsCoupling (C ∘ₘ π) (K ∘ₘ μ) (K ∘ₘ ν) :=
    hπ.comp_kernel K K C (isCoupling_maximalPairCouplingKernel K)
  have : IsProbabilityMeasure (K ∘ₘ μ) := by
    refine ⟨?_⟩; rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp
  have : IsProbabilityMeasure (K ∘ₘ ν) := by
    refine ⟨?_⟩; rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp
  have hoff_m : MeasurableSet {p : S × S | p.1 ≠ p.2} := by
    have : {p : S × S | p.1 ≠ p.2} = (Set.diagonal S)ᶜ := by ext ⟨x, y⟩; simp [Set.diagonal]
    rw [this]; exact hdiag.compl
  calc tvEDist (K ∘ₘ μ) (K ∘ₘ ν)
      ≤ (C ∘ₘ π) {p : S × S | p.1 ≠ p.2} := tvEDist_le_coupling_offdiag hc'
    _ = ∫⁻ p, C p {q : S × S | q.1 ≠ q.2} ∂π := Measure.bind_apply hoff_m C.aemeasurable
    _ = ∫⁻ p, tvEDist (K p.1) (K p.2) ∂π := by
          refine lintegral_congr fun p ↦ maximalPairCouplingKernel_offdiag_eq_tvEDist K hdiag p
    _ ≤ ∫⁻ p, ({q : S × S | q.1 ≠ q.2}).indicator (fun _ ↦ ρ) p ∂π := by
          refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
          by_cases hxy : x = y
          · subst hxy; simp [tvEDist_self]
          · simp [hxy, hρ x y]
    _ = ρ * π {p : S × S | p.1 ≠ p.2} := by
          rw [lintegral_indicator hoff_m, lintegral_const, Measure.restrict_apply_univ]
    _ = ρ * tvEDist μ ν := by rw [maximalCoupling_offdiag_eq_tvEDist μ ν hdiag]

/-- Iterated Dobrushin total-variation contraction `tvEDist (Kⁿ μ) (Kⁿ ν) ≤ ρⁿ * tvEDist μ ν`. -/
theorem dobrushin_tvEDist_iterate_le {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (K : Kernel S S) [IsMarkovKernel K]
    (hdiag : MeasurableSet (Set.diagonal S)) {ρ : ℝ≥0∞}
    (hρ : ∀ x y : S, tvEDist (K x) (K y) ≤ ρ)
    (μ ν : ProbabilityMeasure S) (n : ℕ) :
    tvEDist ((Kernel.probabilityPush K)^[n] μ : Measure S)
      ((Kernel.probabilityPush K)^[n] ν : Measure S) ≤
      ρ ^ n * tvEDist (μ : Measure S) (ν : Measure S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (dobrushin_tvEDist_comp_le K hdiag hρ _ _).trans (mul_le_mul_right ih ρ)

end MaximalCouplingKernel

section OptimalCouplingSelection

/-- On a separable metric Borel space, the Giry σ-algebra on `ProbabilityMeasure X`
is contained in the Borel σ-algebra of convergence in distribution. -/
private lemma probabilityMeasure_giry_le_borel {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) ≤ borel (ProbabilityMeasure X) := by
  let mB : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
  let : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  have h_eval : ∀ A : Set X, MeasurableSet A →
      Measurable[mB] (fun η : ProbabilityMeasure X ↦ (η : Measure X) A) := fun A hA ↦ by
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ ↦ Measurable[mB] (fun η : ProbabilityMeasure X ↦ (η : Measure X) A))
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ A hA
    · simp only [measure_empty]; exact measurable_const
    · intro U hU
      refine measurable_of_Ioi fun c ↦ ?_
      have hcl : IsClosed {η : ProbabilityMeasure X | (η : Measure X) U ≤ c} :=
        IsSeqClosed.isClosed fun u η hu hlim ↦
          (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU).trans
            (liminf_le_of_frequently_le' (Eventually.of_forall hu).frequently)
      have heq : (fun η : ProbabilityMeasure X ↦ (η : Measure X) U) ⁻¹' Set.Ioi c =
          {η : ProbabilityMeasure X | (η : Measure X) U ≤ c}ᶜ := by
        ext η; simp [not_le]
      rw [heq]
      exact (isOpen_compl_iff.mpr hcl).measurableSet
    · intro t ht iht
      have heq : (fun η : ProbabilityMeasure X ↦ (η : Measure X) tᶜ) =
          fun η : ProbabilityMeasure X ↦ 1 - (η : Measure X) t := by
        ext η; rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      rw [heq]
      exact measurable_const.sub iht
    · intro f hd hf ihf
      have heq : (fun η : ProbabilityMeasure X ↦ (η : Measure X) (⋃ n, f n)) =
          fun η : ProbabilityMeasure X ↦ ∑' n, (η : Measure X) (f n) := by
        ext η; exact measure_iUnion hd hf
      rw [heq]
      exact Measurable.tsum ihf
  change MeasurableSpace.comap (fun η : ProbabilityMeasure X ↦ (η : Measure X))
      Measure.instMeasurableSpace ≤ mB
  exact MeasurableSpace.comap_le_iff_le_map.mpr (iSup₂_le fun A hA ↦ by
    rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    exact (h_eval A hA).comap_le)

/-- **Measurable optimal Wasserstein-1 coupling kernel selection (`4.13`):**
For any measurable space `Ω` with a compact metric Borel space `S` and any measurable families of
probability laws `μ, ν : Ω → ProbabilityMeasure S`, there exists a measurable coupling selector
`γ : Ω → ProbabilityMeasure (S × S)` such that for every `ω`, `γ ω` is a coupling of `μ ω` and
`ν ω` attaining `wassersteinOneEDist (μ ω) (ν ω)`.

Adapted from [thorisson2000]: differs from the source selection statement by proving Effros
measurability of the coupling correspondence via countable dense test functions in `C(S, ℝ)` and
invoking `exists_measurable_minimizer` together with `probabilityMeasure_giry_le_borel`. -/
@[main_result, cite thorisson2000 "Measurable optimal coupling selection" (relation := adapted)]
theorem exists_measurable_optimal_coupling_kernel
    {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (μ ν : Ω → ProbabilityMeasure S)
    (hμ_m : ∀ f : S →ᵇ ℝ, Measurable (fun ω ↦ ∫ x, f x ∂(μ ω : Measure S)))
    (hν_m : ∀ f : S →ᵇ ℝ, Measurable (fun ω ↦ ∫ x, f x ∂(ν ω : Measure S))) :
    ∃ γ : Ω → ProbabilityMeasure (S × S),
      Measurable γ ∧
      ∀ ω, IsCoupling (γ ω : Measure (S × S)) (μ ω : Measure S) (ν ω : Measure S) ∧
        ∫⁻ p, edist p.1 p.2 ∂(γ ω : Measure (S × S)) =
          wassersteinOneEDist (μ ω : Measure S) (ν ω : Measure S) := by
  classical
  -- Work in the compact metrizable space `ProbabilityMeasure (S × S)` with its Borel σ-algebra.
  let : MetricSpace (ProbabilityMeasure (S × S)) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (S × S))
  have h_giry_le : (inferInstance : MeasurableSpace (ProbabilityMeasure (S × S))) ≤
      borel (ProbabilityMeasure (S × S)) :=
    probabilityMeasure_giry_le_borel (X := S × S)
  let M : Ω → Set (ProbabilityMeasure (S × S)) :=
    fun ω ↦ {γ | IsCoupling (γ : Measure (S × S)) (μ ω : Measure S) (ν ω : Measure S)}
  let F : Ω → ProbabilityMeasure (S × S) → ℝ :=
    fun _ γ ↦ ∫ p, dist p.1 p.2 ∂(γ : Measure (S × S))
  have hM_ne : ∀ ω, (M ω).Nonempty := fun ω ↦
    ⟨((μ ω : Measure S).prod (ν ω : Measure S)).toProbabilityMeasure, by
      simpa [M] using isCoupling_prod (μ ω : Measure S) (ν ω : Measure S)⟩
  have hM_closed : ∀ ω, IsClosed (M ω) := fun ω ↦ by
    have h_eq : M ω =
        {γ : ProbabilityMeasure (S × S) | γ.map Prod.fst = μ ω} ∩
        {γ : ProbabilityMeasure (S × S) | γ.map Prod.snd = ν ω} := by
      ext γ; constructor
      · rintro ⟨h1, h2⟩
        exact ⟨ProbabilityMeasure.toMeasure_injective (by simpa using h1),
          ProbabilityMeasure.toMeasure_injective (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa using congrArg ProbabilityMeasure.toMeasure h1,
          by simpa using congrArg ProbabilityMeasure.toMeasure h2⟩
    rw [h_eq]
    have hc1 : Continuous (fun γ : ProbabilityMeasure (S × S) ↦ γ.map Prod.fst) :=
      ProbabilityMeasure.continuous_map continuous_fst
    have hc2 : Continuous (fun γ : ProbabilityMeasure (S × S) ↦ γ.map Prod.snd) :=
      ProbabilityMeasure.continuous_map continuous_snd
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  have hM_comp : ∀ ω, IsCompact (M ω) := fun ω ↦ (hM_closed ω).isCompact
  have hF_cont : ∀ ω, Continuous (F ω) := fun _ ↦ by
    let d_bcf : (S × S) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun p : S × S ↦ dist p.1 p.2, continuous_dist⟩
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction d_bcf
  have hF_meas : ∀ γ, Measurable (fun ω ↦ F ω γ) := fun _ ↦ measurable_const
  -- Show `M` is Effros-measurable? Note: `M` is closed-valued in a compact space, and for
  -- `K : Set (ProbabilityMeasure (S × S))` closed, `{ω | (M ω ∩ K).Nonempty}` is measurable!
  -- Actually `exists_measurable_minimizer` requires `IsEffrosMeasurable M`; we verify it directly
  -- using the countable separating family of `S →ᵇ ℝ` functions (since `S` is compact metric).
  have h_prod_sep : ∀ (γ : ProbabilityMeasure (S × S)) (ω : Ω),
      γ ∈ M ω ↔
        (∀ f : S →ᵇ ℝ, ∫ p, f p.1 ∂(γ : Measure (S × S)) = ∫ x, f x ∂(μ ω : Measure S)) ∧
        (∀ g : S →ᵇ ℝ, ∫ p, g p.2 ∂(γ : Measure (S × S)) = ∫ y, g y ∂(ν ω : Measure S)) := by
    intro γ ω
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun f ↦ ?_, fun g ↦ ?_⟩
      · rw [← h1, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
      · rw [← h2, integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
    · rintro ⟨h1, h2⟩
      constructor
      · have heq := FiniteMeasure.ext_of_forall_integral_eq
          (μ := (γ.map Prod.fst).toFiniteMeasure) (ν := (μ ω).toFiniteMeasure) fun f ↦ by
          change ∫ x, f x ∂((γ : Measure (S × S)).map Prod.fst) = ∫ x, f x ∂(μ ω : Measure S)
          rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
          exact h1 f
        simpa [ProbabilityMeasure.toFiniteMeasure] using congrArg FiniteMeasure.toMeasure heq
      · have heq := FiniteMeasure.ext_of_forall_integral_eq
          (μ := (γ.map Prod.snd).toFiniteMeasure) (ν := (ν ω).toFiniteMeasure) fun g ↦ by
          change ∫ y, g y ∂((γ : Measure (S × S)).map Prod.snd) = ∫ y, g y ∂(ν ω : Measure S)
          rw [integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
          exact h2 g
        simpa [ProbabilityMeasure.toFiniteMeasure] using congrArg FiniteMeasure.toMeasure heq
  -- Use countable dense subset of `C(S, ℝ)` (separable since `S` is compact metric).
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense C(S, ℝ)
  let mkBCF : C(S, ℝ) → (S →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact
  let D : Set (S →ᵇ ℝ) := mkBCF '' D₀
  have hD_cnt : D.Countable := hD₀_cnt.image mkBCF
  have hD_dense : Dense D := by
    have h_surj : Function.Surjective mkBCF := fun f ↦ ⟨f.toContinuousMap, by ext x; rfl⟩
    have h_cont : Continuous mkBCF :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
        rw [NNReal.coe_one, one_mul]
        exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦
          ContinuousMap.dist_apply_le_dist x).continuous
    exact h_surj.denseRange.dense_image h_cont hD₀_dense
  have : Countable D := hD_cnt.to_subtype
  have : Encodable D := Encodable.ofCountable D
  let term : D → Ω → ProbabilityMeasure (S × S) → ℝ := fun d ω γ ↦
    (2 : ℝ)⁻¹ ^ (Encodable.encode d) *
      (min |∫ p, d.1 p.1 ∂(γ : Measure (S × S)) - ∫ x, d.1 x ∂(μ ω : Measure S)| 1 +
       min |∫ p, d.1 p.2 ∂(γ : Measure (S × S)) - ∫ y, d.1 y ∂(ν ω : Measure S)| 1)
  have hterm_nn : ∀ d ω γ, 0 ≤ term d ω γ := fun d ω γ ↦ by
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;>
      exact le_min (abs_nonneg _) zero_le_one
  have hterm_le : ∀ d ω γ, ‖term d ω γ‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (Encodable.encode d) := fun d ω γ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn d ω γ)]
    have h1 : min |∫ p, d.1 p.1 ∂(γ : Measure (S × S)) - ∫ x, d.1 x ∂(μ ω : Measure S)| 1 ≤ 1 :=
      min_le_right _ _
    have h2 : min |∫ p, d.1 p.2 ∂(γ : Measure (S × S)) - ∫ y, d.1 y ∂(ν ω : Measure S)| 1 ≤ 1 :=
      min_le_right _ _
    have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (Encodable.encode d) := by positivity
    dsimp only [term]
    nlinarith
  have hbound_summ : Summable (fun d : D ↦ 2 * (2 : ℝ)⁻¹ ^ (Encodable.encode d)) := by
    have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hgeom.comp_injective Encodable.encode_injective).mul_left 2
  let err : Ω → ProbabilityMeasure (S × S) → ℝ := fun ω γ ↦ ∑' d : D, term d ω γ
  have herr_nn : ∀ ω γ, 0 ≤ err ω γ := fun ω γ ↦ tsum_nonneg fun d ↦ hterm_nn d ω γ
  have herr_summ : ∀ ω γ, Summable (fun d : D ↦ term d ω γ) := fun ω γ ↦
    Summable.of_norm_bounded hbound_summ fun d ↦ hterm_le d ω γ
  have herr_cont : ∀ ω, Continuous (err ω) := fun ω ↦
    continuous_tsum (fun d ↦ by
      have hc1 : Continuous (fun γ : ProbabilityMeasure (S × S) ↦
          ∫ p, d.1 p.1 ∂(γ : Measure (S × S))) := by
        let f1 : (S × S) →ᵇ ℝ := d.1.compContinuous ⟨Prod.fst, continuous_fst⟩
        exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f1
      have hc2 : Continuous (fun γ : ProbabilityMeasure (S × S) ↦
          ∫ p, d.1 p.2 ∂(γ : Measure (S × S))) := by
        let f2 : (S × S) →ᵇ ℝ := d.1.compContinuous ⟨Prod.snd, continuous_snd⟩
        exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f2
      exact continuous_const.mul
        (((hc1.sub continuous_const).abs.min continuous_const).add
         ((hc2.sub continuous_const).abs.min continuous_const)))
      hbound_summ (fun d γ ↦ hterm_le d ω γ)
  have herr_meas : ∀ γ, Measurable (fun ω ↦ err ω γ) := fun γ ↦ by
    refine Measurable.tsum fun d ↦ ?_
    have hm1 : Measurable (fun ω ↦
        |∫ p, d.1 p.1 ∂(γ : Measure (S × S)) - ∫ x, d.1 x ∂(μ ω : Measure S)|) :=
      continuous_abs.measurable.comp (measurable_const.sub (hμ_m d.1))
    have hm2 : Measurable (fun ω ↦
        |∫ p, d.1 p.2 ∂(γ : Measure (S × S)) - ∫ y, d.1 y ∂(ν ω : Measure S)|) :=
      continuous_abs.measurable.comp (measurable_const.sub (hν_m d.1))
    exact measurable_const.mul ((hm1.min measurable_const).add (hm2.min measurable_const))
  have herr_zero_iff : ∀ ω γ, err ω γ = 0 ↔ γ ∈ M ω := fun ω γ ↦ by
    constructor
    · intro h0
      have hterm0 : ∀ d : D, term d ω γ = 0 := fun d ↦
        le_antisymm ((herr_summ ω γ).le_tsum d (fun e _ ↦ hterm_nn e ω γ) |>.trans h0.le)
          (hterm_nn d ω γ)
      have hD_eq : ∀ d : D,
          (∫ p, d.1 p.1 ∂(γ : Measure (S × S)) = ∫ x, d.1 x ∂(μ ω : Measure S)) ∧
          (∫ p, d.1 p.2 ∂(γ : Measure (S × S)) = ∫ y, d.1 y ∂(ν ω : Measure S)) := fun d ↦ by
        have ht := hterm0 d
        have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (Encodable.encode d) := by positivity
        have hsum0 := (mul_eq_zero.mp ht).resolve_left hp.ne'
        have h10 : min |∫ p, d.1 p.1 ∂(γ : Measure (S × S)) -
            ∫ x, d.1 x ∂(μ ω : Measure S)| 1 = 0 :=
          by linarith [le_min (abs_nonneg (∫ p, d.1 p.1 ∂(γ : Measure (S × S)) -
              ∫ x, d.1 x ∂(μ ω : Measure S))) zero_le_one,
            le_min (abs_nonneg (∫ p, d.1 p.2 ∂(γ : Measure (S × S)) -
              ∫ y, d.1 y ∂(ν ω : Measure S))) zero_le_one]
        have h20 : min |∫ p, d.1 p.2 ∂(γ : Measure (S × S)) -
            ∫ y, d.1 y ∂(ν ω : Measure S)| 1 = 0 :=
          by linarith
        refine ⟨?_, ?_⟩
        · have : |∫ p, d.1 p.1 ∂(γ : Measure (S × S)) - ∫ x, d.1 x ∂(μ ω : Measure S)| = 0 := by
            rcases min_eq_iff.mp h10 with ⟨he, _⟩ | ⟨he, _⟩ <;> [exact he; norm_num at he]
          exact sub_eq_zero.mp (abs_eq_zero.mp this)
        · have : |∫ p, d.1 p.2 ∂(γ : Measure (S × S)) - ∫ y, d.1 y ∂(ν ω : Measure S)| = 0 := by
            rcases min_eq_iff.mp h20 with ⟨he, _⟩ | ⟨he, _⟩ <;> [exact he; norm_num at he]
          exact sub_eq_zero.mp (abs_eq_zero.mp this)
      have h_int_cont : ∀ (η : ProbabilityMeasure S),
          Continuous (fun f : S →ᵇ ℝ ↦ ∫ x, f x ∂(η : Measure S)) := fun η ↦
        (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
          rw [Real.dist_eq, NNReal.coe_one, one_mul,
            ← integral_sub (f.integrable _) (g.integrable _)]
          calc |∫ x, (f x - g x) ∂(η : Measure S)|
              ≤ ∫ x, |f x - g x| ∂(η : Measure S) := abs_integral_le_integral_abs
            _ ≤ ∫ _, dist f g ∂(η : Measure S) :=
                integral_mono ((f.integrable _).sub (g.integrable _)).abs (integrable_const _)
                  fun x ↦ by
                    simpa [Real.dist_eq] using
                      BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x
            _ = dist f g := by simp [measureReal_def, measure_univ]).continuous
      have h_int_fst : Continuous (fun f : S →ᵇ ℝ ↦ ∫ p, f p.1 ∂(γ : Measure (S × S))) := by
        simpa [integral_map measurable_fst.aemeasurable
          (Continuous.aestronglyMeasurable (BoundedContinuousFunction.continuous _))] using
          h_int_cont (γ.map Prod.fst)
      have h_int_snd : Continuous (fun g : S →ᵇ ℝ ↦ ∫ p, g p.2 ∂(γ : Measure (S × S))) := by
        simpa [integral_map measurable_snd.aemeasurable
          (Continuous.aestronglyMeasurable (BoundedContinuousFunction.continuous _))] using
          h_int_cont (γ.map Prod.snd)
      refine (h_prod_sep γ ω).mpr ⟨fun f ↦ ?_, fun g ↦ ?_⟩
      · exact congrFun (Continuous.ext_on hD_dense h_int_fst (h_int_cont (μ ω)) fun d hd ↦
          (hD_eq ⟨d, hd⟩).1) f
      · exact congrFun (Continuous.ext_on hD_dense h_int_snd (h_int_cont (ν ω)) fun d hd ↦
          (hD_eq ⟨d, hd⟩).2) g
    · intro hmem
      obtain ⟨h1, h2⟩ := (h_prod_sep γ ω).mp hmem
      change ∑' d : D, term d ω γ = 0
      have h0 : ∀ d : D, term d ω γ = 0 := fun d ↦ by simp [term, h1 d.1, h2 d.1]
      simp_rw [h0, tsum_zero]
  have hM_eff : OptimizationDynamics.Correspondence.IsEffrosMeasurable M := by
    intro U hU
    obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ :=
      TopologicalSpace.exists_countable_basis (ProbabilityMeasure (S × S))
    let ℬU : Set (Set (ProbabilityMeasure (S × S))) := {B ∈ ℬ | closure B ⊆ U}
    have hℬU_cnt : ℬU.Countable := hℬ_cnt.mono fun _ h ↦ h.1
    have hU_eq : U = ⋃ B ∈ ℬU, closure B := by
      ext γ; constructor
      · intro hγ
        obtain ⟨V, hγV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hγ)
        obtain ⟨B, hBℬ, hγB, hBV⟩ := hℬ_basis.mem_nhds_iff.mp hγV
        have hcl : closure B ⊆ U := (closure_minimal hBV hVc).trans hVU
        exact Set.mem_biUnion ⟨hBℬ, hcl⟩ (subset_closure hγB)
      · intro hγ
        obtain ⟨B, hB, hγcl⟩ := Set.mem_iUnion₂.mp hγ
        exact hB.2 hγcl
    have hhit_eq : {ω | (M ω ∩ U).Nonempty} = ⋃ B ∈ ℬU, {ω | (M ω ∩ closure B).Nonempty} := by
      ext ω; simp only [Set.mem_ofPred_eq, hU_eq, Set.inter_iUnion, Set.nonempty_iUnion,
        Set.mem_iUnion]
    rw [hhit_eq]
    refine MeasurableSet.biUnion hℬU_cnt fun B _ ↦ ?_
    have hK_comp : IsCompact (closure B) := isClosed_closure.isCompact
    by_cases hKm : (closure B).Nonempty
    · have h_iff : {ω | (M ω ∩ closure B).Nonempty} =
          {ω | OptimizationDynamics.ParametricOptimization.minimumValue
            (fun _ : Ω ↦ closure B) (Function.uncurry err) ω = 0} := by
        ext ω; constructor
        · rintro ⟨γ₀, hγM, hγK⟩
          have hbdd : BddBelow ((fun γ ↦ err ω γ) '' closure B) :=
            ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact herr_nn ω γ⟩
          have hmin_le : OptimizationDynamics.ParametricOptimization.minimumValue
              (fun _ : Ω ↦ closure B) (Function.uncurry err) ω ≤ err ω γ₀ :=
            csInf_le hbdd ⟨γ₀, hγK, rfl⟩
          have h0 : err ω γ₀ = 0 := (herr_zero_iff ω γ₀).mpr hγM
          have hge0 : 0 ≤ OptimizationDynamics.ParametricOptimization.minimumValue
              (fun _ : Ω ↦ closure B) (Function.uncurry err) ω :=
            le_csInf (hKm.image _) (by rintro _ ⟨γ, _, rfl⟩; exact herr_nn ω γ)
          exact le_antisymm (h0 ▸ hmin_le) hge0
        · intro hmin0
          obtain ⟨γ₀, hγK, hγval⟩ := hK_comp.exists_isMinOn hKm (herr_cont ω).continuousOn
          have hbdd : BddBelow ((fun γ ↦ err ω γ) '' closure B) :=
            ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact herr_nn ω γ⟩
          have h_eq : err ω γ₀ = OptimizationDynamics.ParametricOptimization.minimumValue
              (fun _ : Ω ↦ closure B) (Function.uncurry err) ω :=
            le_antisymm
              (le_csInf (hKm.image _) (by rintro _ ⟨γ, hγ, rfl⟩; exact hγval hγ))
              (csInf_le hbdd ⟨γ₀, hγK, rfl⟩)
          exact ⟨γ₀, (herr_zero_iff ω γ₀).mp (h_eq.trans hmin0), hγK⟩
      rw [h_iff]
      let : MeasurableSpace (ProbabilityMeasure (S × S)) := borel (ProbabilityMeasure (S × S))
      have : BorelSpace (ProbabilityMeasure (S × S)) := ⟨rfl⟩
      have hm_val := OptimizationDynamics.ParametricOptimization.measurable_minimumValue
        (fun _ : Ω ↦ hK_comp) (fun _ : Ω ↦ hKm)
        (OptimizationDynamics.Correspondence.isEffrosMeasurable_const _)
        herr_meas herr_cont
      exact hm_val (measurableSet_singleton 0)
    · have hemp : {ω | (M ω ∩ closure B).Nonempty} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨γ₀, _, hγK⟩; exact hKm ⟨γ₀, hγK⟩
      rw [hemp]; exact MeasurableSet.empty
  obtain ⟨γ, hγ_m, hγ_min⟩ :
      ∃ γ : Ω → ProbabilityMeasure (S × S),
        Measurable[inferInstance, borel (ProbabilityMeasure (S × S))] γ ∧
        ∀ ω, γ ω ∈ M ω ∧ ∀ π ∈ M ω, F ω (γ ω) ≤ F ω π := by
    let : MeasurableSpace (ProbabilityMeasure (S × S)) := borel (ProbabilityMeasure (S × S))
    have : BorelSpace (ProbabilityMeasure (S × S)) := ⟨rfl⟩
    obtain ⟨σ, hσ_m, hσ_min⟩ :=
      OptimizationDynamics.ParametricOptimization.exists_measurable_minimizer
        hM_comp hM_ne hM_eff hF_meas hF_cont
    refine ⟨σ, hσ_m, fun ω ↦ ⟨(hσ_min ω).1, fun π hπ ↦ ?_⟩⟩
    have hbdd : BddBelow ((fun η ↦ F ω η) '' M ω) :=
      ((hM_comp ω).image_of_continuousOn (hF_cont ω).continuousOn).bddBelow
    exact (hσ_min ω).2.le.trans (csInf_le hbdd ⟨π, hπ, rfl⟩)
  refine ⟨γ, hγ_m.mono le_rfl h_giry_le, fun ω ↦ ?_⟩
  have hmem : γ ω ∈ M ω := (hγ_min ω).1
  refine ⟨hmem, le_antisymm ?_ (wassersteinOneEDist_le_lintegral hmem)⟩
  refine le_wassersteinOneEDist fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let πp : ProbabilityMeasure (S × S) := π.toProbabilityMeasure
  have hπ_mem : πp ∈ M ω := hπ
  have h_le_real : F ω (γ ω) ≤ F ω πp := (hγ_min ω).2 πp hπ_mem
  have h_eq_ofReal : ∀ η : ProbabilityMeasure (S × S),
      ∫⁻ p, edist p.1 p.2 ∂(η : Measure (S × S)) = ENNReal.ofReal (F ω η) := fun η ↦ by
    have hi : Integrable (fun p : S × S ↦ dist p.1 p.2) (η : Measure (S × S)) := by
      let d_bcf : (S × S) →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun p : S × S ↦ dist p.1 p.2, continuous_dist⟩
      exact d_bcf.integrable _
    have h_of := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ dist_nonneg)
    rw [show F ω η = ∫ p : S × S, dist p.1 p.2 ∂(η : Measure (S × S)) from rfl, h_of]
    exact lintegral_congr fun p ↦ edist_dist p.1 p.2
  rw [h_eq_ofReal (γ ω), show π = (πp : Measure (S × S)) from rfl, h_eq_ofReal πp]
  exact ENNReal.ofReal_le_ofReal h_le_real

end OptimalCouplingSelection

end ProbabilityTheory
