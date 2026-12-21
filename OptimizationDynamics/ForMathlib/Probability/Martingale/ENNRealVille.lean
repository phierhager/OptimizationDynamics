/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration

/-! # Ville's inequality for nonnegative extended-real supermartingales

A nonnegative `ℝ≥0∞`-valued process adapted to a filtration `ℱ` is an *`ENNReal` supermartingale*
if `∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ` for every `n` and every `ℱ n`-measurable
set `A`. This requires no global integrability or finiteness hypothesis and pairs directly with
Tonelli's theorem for Laplace mixture supermartingales and predictable variance stopping.

## Main results

* `MeasureTheory.lintegral_set_mul_le_of_set_le`: multiplying a set-`lintegral` inequality by any
  nonnegative `m`-measurable function preserves the inequality on every `m`-measurable set.
* `MeasureTheory.lintegral_set_exp_step_le`: one-step multiplicative exponential supermartingale
  inequality in `ℝ≥0∞`.
* `MeasureTheory.ennreal_supermartingale_ville_finite_horizon`: finite-horizon crossing bound.
* `MeasureTheory.ennreal_supermartingale_ville`: time-uniform crossing bound.
* `MeasureTheory.ennreal_supermartingale_ville_real`: real-measure probability form.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Finset
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `φ, ψ : Ω → ℝ≥0∞` are a.e. measurable and satisfy `∫⁻ in B, φ ≤ ∫⁻ in B, ψ` for every
`m`-measurable set `B`, then multiplying by any `m`-measurable `H : Ω → ℝ≥0∞` preserves the
inequality on every `m`-measurable set `A`. No integrability or finiteness hypothesis is needed. -/
theorem lintegral_set_mul_le_of_set_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {φ ψ H : Ω → ℝ≥0∞}
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ μ)
    (hH : Measurable[m] H)
    (hle : ∀ {B : Set Ω}, MeasurableSet[m] B →
      ∫⁻ ω in B, φ ω ∂μ ≤ ∫⁻ ω in B, ψ ω ∂μ)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, H ω * φ ω ∂μ ≤ ∫⁻ ω in A, H ω * ψ ω ∂μ := by
  let HA : Ω → ℝ≥0∞ := A.indicator H
  have hHA_m : Measurable[m] HA := hH.indicator hA
  let seq : ℕ → @SimpleFunc Ω m ℝ≥0∞ := @SimpleFunc.eapprox Ω m HA
  have hmono : Monotone seq := @SimpleFunc.monotone_eapprox Ω m HA
  have hstep (k : ℕ) :
      ∫⁻ ω, seq k ω * φ ω ∂μ ≤ ∫⁻ ω, seq k ω * ψ ω ∂μ := by
    let s : @SimpleFunc Ω m ℝ≥0∞ := seq k
    have hdecomp (χ : Ω → ℝ≥0∞) (hχ : AEMeasurable χ μ) :
        ∫⁻ ω, s ω * χ ω ∂μ = ∑ r ∈ s.range, r * ∫⁻ ω in s ⁻¹' {r}, χ ω ∂μ := by
      have hpw : ∀ ω, s ω * χ ω =
          ∑ r ∈ s.range, (s ⁻¹' {r}).indicator (fun ω' ↦ r * χ ω') ω := by
        intro ω
        rw [Finset.sum_eq_single (s ω)]
        · simp
        · intro r _ hr
          simp [Set.indicator_of_notMem, hr.symm]
        · intro h
          exact absurd (s.mem_range_self ω) h
      simp_rw [hpw]
      rw [lintegral_finsetSum']
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        obtain ⟨ω₀, rfl⟩ := SimpleFunc.mem_range.mp hr
        have hSc_m : MeasurableSet[m] (s ⁻¹' {s ω₀}) := s.measurableSet_fiber (s ω₀)
        have hSc : MeasurableSet[mΩ] (s ⁻¹' {s ω₀}) := hm _ hSc_m
        rw [lintegral_indicator hSc,
            lintegral_const_mul'' (s ω₀) hχ.restrict]
      · intro r _
        have hSr : MeasurableSet[mΩ] (s ⁻¹' {r}) := hm _ (s.measurableSet_fiber r)
        exact (hχ.const_mul r).indicator hSr
    rw [hdecomp φ hφ, hdecomp ψ hψ]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hSr : MeasurableSet[m] (s ⁻¹' {r}) := s.measurableSet_fiber r
    exact mul_le_mul_right (hle hSr) r
  have hseq_am (χ : Ω → ℝ≥0∞) (hχ : AEMeasurable χ μ) (k : ℕ) :
      AEMeasurable (fun ω ↦ seq k ω * χ ω) μ :=
    (((seq k).measurable.mono hm le_rfl).aemeasurable).mul hχ
  have hsup_eq (χ : Ω → ℝ≥0∞) (hχ : AEMeasurable χ μ) :
      ∫⁻ ω in A, H ω * χ ω ∂μ = ⨆ k, ∫⁻ ω, seq k ω * χ ω ∂μ := by
    rw [← lintegral_iSup' (hseq_am χ hχ)
        (.of_forall fun ω i j hij ↦ mul_le_mul_left (hmono hij ω) _)]
    rw [← lintegral_indicator (hm A hA)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.iSup_mul, @SimpleFunc.iSup_eapprox_apply Ω m HA hHA_m ω]
    by_cases hω : ω ∈ A
    · simp [HA, hω]
    · simp [HA, hω]
  rw [hsup_eq φ hφ, hsup_eq ψ hψ]
  exact iSup_mono hstep

/-- One-step `ENNReal` supermartingale inequality in the multiplicative exponential form:
if `Z n` is nonnegative and `ℱ n`-measurable, `d n` has `μ[exp(θ d n) | ℱ n] ≤ exp(w n)` a.e.
with `w n` `ℱ n`-measurable, and `Z (n + 1) = Z n * exp(θ d n - w n)`,
then `∫⁻ ω in A, Z (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z n ω ∂μ` for every `ℱ n`-measurable set `A`. -/
theorem lintegral_set_exp_step_le [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ≥0∞} {d w : ℕ → Ω → ℝ} {θ : ℝ} {n : ℕ}
    (hZ_m : Measurable[ℱ n] (Z n))
    (hZ_succ : ∀ ω, Z (n + 1) ω = Z n ω * ENNReal.ofReal (Real.exp (θ * d n ω - w n ω)))
    (hw_m : Measurable[ℱ n] (w n))
    (hexp_int : Integrable (fun ω ↦ Real.exp (θ * d n ω)) μ)
    (hce : μ[fun ω ↦ Real.exp (θ * d n ω) | ℱ n] ≤ᵐ[μ] fun ω ↦ Real.exp (w n ω))
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, Z (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z n ω ∂μ := by
  let φ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (θ * d n ω))
  let ψ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (w n ω))
  let H : Ω → ℝ≥0∞ := fun ω ↦ Z n ω * ENNReal.ofReal (Real.exp (-w n ω))
  have hH_m : Measurable[ℱ n] H :=
    hZ_m.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hw_m.neg))
  have hfac : ∀ ω, Z (n + 1) ω = H ω * φ ω := by
    intro ω
    rw [hZ_succ ω]
    dsimp only [H, φ]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hcancel : ∀ ω, H ω * ψ ω = Z n ω := by
    intro ω
    dsimp only [H, ψ]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have hset : ∀ {B : Set Ω}, MeasurableSet[ℱ n] B →
      ∫⁻ ω in B, φ ω ∂μ ≤ ∫⁻ ω in B, ψ ω ∂μ := by
    intro B hB
    have h1 : ∫⁻ ω in B, φ ω ∂μ =
        ∫⁻ ω in B, ENNReal.ofReal (μ[fun ω' ↦ Real.exp (θ * d n ω') | ℱ n] ω) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_int.integrableOn
            (.of_forall fun _ ↦ (Real.exp_pos _).le),
          ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
            (ae_restrict_of_ae (condExp_nonneg (.of_forall fun _ ↦ (Real.exp_pos _).le))),
          setIntegral_condExp (ℱ.le n) hexp_int hB]
    rw [h1]
    exact lintegral_mono_ae (ae_restrict_of_ae (hce.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω))
  have hφ_am : AEMeasurable φ μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hexp_int.aemeasurable
  have hψ_am : AEMeasurable ψ μ :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (hw_m.mono (ℱ.le n) le_rfl))).aemeasurable
  simpa only [hfac, hcancel] using lintegral_set_mul_le_of_set_le (ℱ.le n) hφ_am hψ_am hH_m hset hA

/-- **Finite-horizon Ville's inequality for nonnegative `ℝ≥0∞` supermartingales.**
No integrability or finiteness assumption on `M` is required. -/
theorem ennreal_supermartingale_ville_finite_horizon
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞}
    (hM_m : ∀ n, Measurable[ℱ n] (M n))
    (hM_super : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ)
    (a : ℝ≥0∞) (N : ℕ) :
    a * μ {ω | ∃ n ≤ N, a ≤ M n ω} ≤ ∫⁻ ω, M 0 ω ∂μ := by
  let R : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range (k + 1), {ω | M j ω < a}
  let B : ℕ → Set Ω := fun k ↦
    if k = 0 then {ω | a ≤ M 0 ω}
    else {ω | a ≤ M k ω} ∩ R (k - 1)
  have hM_lt (j : ℕ) : MeasurableSet[ℱ j] {ω | M j ω < a} :=
    measurableSet_lt (hM_m j) measurable_const
  have hM_ge (j : ℕ) : MeasurableSet[ℱ j] {ω | a ≤ M j ω} :=
    measurableSet_le measurable_const (hM_m j)
  have hR_m (k : ℕ) : MeasurableSet[ℱ k] (R k) := by
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦ ?_
    exact ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _ (hM_lt j)
  have hB_m (k : ℕ) : MeasurableSet[ℱ k] (B k) := by
    cases k with
    | zero => simpa [B] using hM_ge 0
    | succ k =>
      simpa [B] using (hM_ge (k + 1)).inter (ℱ.mono (Nat.le_succ k) _ (hR_m k))
  have hR_succ (k : ℕ) : R (k + 1) = R k ∩ {ω | M (k + 1) ω < a} := by
    ext ω
    simp only [R, Set.mem_inter_iff, mem_iInter, Finset.mem_range, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun j hj ↦ h j (by omega), h (k + 1) (by omega)⟩,
           fun ⟨h1, h2⟩ j hj ↦ if hjk : j < k + 1 then h1 j hjk else by
             have : j = k + 1 := by omega
             simpa [this] using h2⟩
  have hdisj_BR (k : ℕ) : Disjoint (B (k + 1)) (R (k + 1)) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_inter_iff,
      mem_ofPred_eq] at h1
    rw [hR_succ] at h2
    exact not_le_of_gt h2.2 h1.1
  have hunion_BR (k : ℕ) : B (k + 1) ∪ R (k + 1) = R k := by
    ext ω
    simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hR_succ, Set.mem_union,
      Set.mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨_, hR⟩ | ⟨hR, _⟩) <;> exact hR
    · intro hR
      by_cases h : a ≤ M (k + 1) ω
      · exact Or.inl ⟨h, hR⟩
      · exact Or.inr ⟨hR, lt_of_not_ge h⟩
  have hdisj_B (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) := by
    rw [Set.disjoint_left]
    intro ω hi hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_inter_iff,
        mem_ofPred_eq] at hj
      have hi_lt : M i ω < a := by
        have := hj.2
        simp only [R, mem_iInter, Finset.mem_range, mem_ofPred_eq] at this
        exact this i (by omega)
      cases i with
      | zero =>
        simp only [B, ↓reduceIte, mem_ofPred_eq] at hi
        exact not_le_of_gt hi_lt hi
      | succ i =>
        simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_inter_iff,
          mem_ofPred_eq] at hi
        exact not_le_of_gt hi_lt hi.1
  have hmarkov (k : ℕ) : a * μ (B k) ≤ ∫⁻ ω in B k, M k ω ∂μ := by
    calc
      a * μ (B k) = ∫⁻ _ in B k, a ∂μ := (setLIntegral_const (B k) a).symm
      _ ≤ ∫⁻ ω in B k, M k ω ∂μ := by
        refine setLIntegral_mono' (ℱ.le k _ (hB_m k)) fun ω hω ↦ ?_
        cases k with
        | zero => simpa [B] using hω
        | succ k =>
          simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_inter_iff,
            mem_ofPred_eq] at hω
          exact hω.1
  have hind (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), a * μ (B k)) + ∫⁻ ω in R n, M n ω ∂μ ≤
        ∫⁻ ω, M 0 ω ∂μ := by
    induction n with
    | zero =>
      have hBR0 : Disjoint (B 0) (R 0) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [B, ↓reduceIte, mem_ofPred_eq] at h1
        simp only [R, zero_add, Finset.range_one, mem_iInter, Finset.mem_singleton,
          forall_eq, mem_ofPred_eq] at h2
        exact not_le_of_gt h2 h1
      have hU0 : B 0 ∪ R 0 = Set.univ := by
        ext ω
        simp only [B, ↓reduceIte, R, zero_add, Finset.range_one, Set.mem_union,
          mem_iInter, Finset.mem_singleton, forall_eq, Set.mem_univ, iff_true, mem_ofPred_eq]
        exact le_or_gt a (M 0 ω)
      rw [Finset.range_one, Finset.sum_singleton]
      calc
        a * μ (B 0) + ∫⁻ ω in R 0, M 0 ω ∂μ
            ≤ (∫⁻ ω in B 0, M 0 ω ∂μ) + ∫⁻ ω in R 0, M 0 ω ∂μ :=
              add_le_add_left (hmarkov 0) _
        _ = ∫⁻ ω in B 0 ∪ R 0, M 0 ω ∂μ :=
              (lintegral_union (ℱ.le 0 _ (hR_m 0)) hBR0).symm
        _ = ∫⁻ ω, M 0 ω ∂μ := by rw [hU0, Measure.restrict_univ]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      refine le_trans ?_ ih
      refine add_le_add_right ?_ _
      calc
        a * μ (B (n + 1)) + ∫⁻ ω in R (n + 1), M (n + 1) ω ∂μ
            ≤ (∫⁻ ω in B (n + 1), M (n + 1) ω ∂μ) + ∫⁻ ω in R (n + 1), M (n + 1) ω ∂μ :=
              add_le_add_left (hmarkov (n + 1)) _
        _ = ∫⁻ ω in B (n + 1) ∪ R (n + 1), M (n + 1) ω ∂μ :=
              (lintegral_union (ℱ.le (n + 1) _ (hR_m (n + 1))) (hdisj_BR n)).symm
        _ = ∫⁻ ω in R n, M (n + 1) ω ∂μ := by rw [hunion_BR n]
        _ ≤ ∫⁻ ω in R n, M n ω ∂μ := hM_super n (R n) (hR_m n)
  have hEq : {ω | ∃ n ≤ N, a ≤ M n ω} = ⋃ k ∈ Finset.range (N + 1), B k := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro ⟨n, hn, hMn⟩
      classical
      have hex : ∃ m : ℕ, a ≤ M m ω := ⟨n, hMn⟩
      let k := Nat.find hex
      have hk_spec : a ≤ M k ω := Nat.find_spec hex
      have hk_le : k ≤ N := (Nat.find_min' hex hMn).trans hn
      refine ⟨k, hk_le, ?_⟩
      cases hk : k with
      | zero => simpa [B, hk] using hk_spec
      | succ k' =>
        simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_inter_iff,
          mem_ofPred_eq]
        refine ⟨by simpa [hk] using hk_spec, ?_⟩
        simp only [R, mem_iInter, Finset.mem_range, mem_ofPred_eq]
        intro j hj
        exact lt_of_not_ge (Nat.find_min hex (by omega))
    · intro ⟨k, hk, hBk⟩
      refine ⟨k, hk, ?_⟩
      cases k with
      | zero => simpa [B] using hBk
      | succ k' =>
        simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_inter_iff,
          mem_ofPred_eq] at hBk
        exact hBk.1
  have hmeas_union : μ (⋃ k ∈ Finset.range (N + 1), B k) =
      ∑ k ∈ Finset.range (N + 1), μ (B k) := by
    refine measure_biUnion_finset ?_ (fun k _ ↦ ℱ.le k _ (hB_m k))
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj_B i j h
    · exact (hdisj_B j i h).symm
  rw [hEq, hmeas_union, Finset.mul_sum]
  exact le_trans le_self_add (hind N)

/-- **Time-uniform Ville's inequality for nonnegative `ℝ≥0∞` supermartingales.** -/
theorem ennreal_supermartingale_ville
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞}
    (hM_m : ∀ n, Measurable[ℱ n] (M n))
    (hM_super : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ)
    (a : ℝ≥0∞) :
    a * μ {ω | ∃ n, a ≤ M n ω} ≤ ∫⁻ ω, M 0 ω ∂μ := by
  let E : ℕ → Set Ω := fun N ↦ {ω | ∃ n ≤ N, a ≤ M n ω}
  have hmono : Monotone E := fun _ _ hNM _ ⟨n, hn, hω⟩ ↦ ⟨n, hn.trans hNM, hω⟩
  have hUnion : (⋃ N, E N) = {ω | ∃ n, a ≤ M n ω} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq]
    exact ⟨fun ⟨_, n, _, hω⟩ ↦ ⟨n, hω⟩, fun ⟨n, hω⟩ ↦ ⟨n, n, le_rfl, hω⟩⟩
  have hsup : μ {ω | ∃ n, a ≤ M n ω} = ⨆ N, μ (E N) := by
    rw [← hUnion, hmono.measure_iUnion]
  rw [hsup, ENNReal.mul_iSup]
  exact iSup_le fun N ↦ ennreal_supermartingale_ville_finite_horizon hM_m hM_super a N

/-- Real-measure probability form of `ennreal_supermartingale_ville` for `∫⁻ M 0 ≤ 1`. -/
theorem ennreal_supermartingale_ville_real
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞}
    (hM_m : ∀ n, Measurable[ℱ n] (M n))
    (hM_super : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ)
    (hinit : ∫⁻ ω, M 0 ω ∂μ ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ n, ENNReal.ofReal a ≤ M n ω} ≤ a⁻¹ := by
  have h := (ennreal_supermartingale_ville hM_m hM_super (ENNReal.ofReal a)).trans hinit
  have h1 : μ {ω | ∃ n, ENNReal.ofReal a ≤ M n ω} ≤ ENNReal.ofReal a⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos ha]
    have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    have hatop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    calc
      μ {ω | ∃ n, ENNReal.ofReal a ≤ M n ω}
          = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * μ {ω | ∃ n, ENNReal.ofReal a ≤ M n ω}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]
      _ ≤ (ENNReal.ofReal a)⁻¹ * 1 := mul_le_mul_right h _
      _ = (ENNReal.ofReal a)⁻¹ := mul_one _
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)] at h2
  simpa only [measureReal_def] using h2

end MeasureTheory
