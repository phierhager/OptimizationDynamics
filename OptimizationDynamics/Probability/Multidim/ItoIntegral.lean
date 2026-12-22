/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.BrownianSystem
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonContinuous
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry

/-! # Multidimensional Itô Integrals and Continuous Itô Processes (`4.20`)

This module builds vector-valued stochastic integrals and multidimensional Itô processes over an
arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional orthogonal
filtered Brownian system `W : Fin m → ℝ≥0 → Ω → ℝ`.

## Main definitions

* `MultiState d`: Euclidean state space `EuclideanSpace ℝ (Fin d)`.
* `PredictableL2 μ ℱ T`: `Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)`.
* `multiItoIntegralAt`: coordinate-wise continuous Itô integral `(∑ j, H a j ● W j)_t` in
  `EuclideanSpace ℝ (Fin d)`.
* `scalarDriftMod` / `multiDriftProcess`: continuous `ℱ`-predictable Lebesgue integral drift on an
  arbitrary filtration `ℱ`.
* `multiItoProcess`: `X_t = X₀ + ∫₀ᵗ b_s ds + ∑_j ∫₀ᵗ σ_{·,j}(s) dW^j_s` starting from an
  `ℱ_0`-measurable `L²` random vector `X₀`.

## Main results

* `cross_itoProcessCLM_integral_eq_zero`: distinct Brownian coordinates have orthogonal Itô
  integrals (`𝔼[(φ ● W^i)_t (ψ ● W^j)_t] = 0` for `i ≠ j`).
* `itoProcessCLM_inner_eq`: polarized Itô isometry for a single Brownian coordinate.
* `multiItoIntegralAt_isometry` & `multiItoIntegralAt_inner_eq`: multidimensional Itô isometry and
  cross-inner-product identity.
* `multiItoIntegralAt_orthogonal_past`: martingale increment orthogonality against `ℱ_s`-measurable
  `L²` test vectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

/-- `d`-dimensional Euclidean state space for multidimensional stochastic calculus and SDEs. -/
abbrev MultiState (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Space of predictable square-integrable scalar kernels on `[0, T]`. -/
abbrev PredictableL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) : Type _ :=
  Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)

private instance isFiniteMeasure_timeMeasure_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (timeMeasure.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩

section OrthogonalCrossIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Finite sorted time partition containing `0`, `t`, and all clamped endpoints of two simple
processes. -/
def commonTimeGrid (V₁ V₂ : SimpleProcess ℝ ℱ) (t : ℝ≥0) :
    Σ N : ℕ, {ts : Fin (N + 1) → ℝ≥0 //
      StrictMono ts ∧ ts 0 = 0 ∧ ts (Fin.last N) = t ∧
        (∀ p ∈ V₁.value.support ∪ V₂.value.support,
          (∃ k, ts k = min p.1 t) ∧ (∃ k, ts k = min p.2 t))} := by
  let supp := V₁.value.support ∪ V₂.value.support
  let S : Finset ℝ≥0 :=
    insert 0 (insert t (supp.image (fun p ↦ min p.1 t) ∪ supp.image (fun p ↦ min p.2 t)))
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let N := S.card - 1
  have hcard : S.card = N + 1 := (Nat.sub_add_cancel hS_pos).symm
  let e : Fin (N + 1) ↪o ℝ≥0 :=
    (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans (S.orderEmbOfFin rfl)
  refine ⟨N, e, e.strictMono, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
    have hk0 : (0 : ℝ≥0) ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]; exact h0
    obtain ⟨k, hk⟩ := hk0
    have hle : e 0 ≤ e ⟨k.1, hcard ▸ k.2⟩ := e.monotone (Fin.zero_le _)
    have hval : e ⟨k.1, hcard ▸ k.2⟩ = 0 := by simpa [e] using hk
    exact le_antisymm (hval ▸ hle) bot_le
  · have ht : t ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have het : e (Fin.last N) ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have h_le_t : ∀ x ∈ S, x ≤ t := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
      · exact bot_le
      · exact le_rfl
      · exact min_le_right _ _
      · exact min_le_right _ _
    have h1 : e (Fin.last N) ≤ t := h_le_t _ het
    have hkt : t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]; exact ht
    obtain ⟨k, hk⟩ := hkt
    have h2 : t ≤ e (Fin.last N) := by
      have hk_le : (⟨k.1, hcard ▸ k.2⟩ : Fin (N + 1)) ≤ Fin.last N := Fin.le_last _
      have hval : e ⟨k.1, hcard ▸ k.2⟩ = t := by simpa [e] using hk
      exact hval ▸ e.monotone hk_le
    exact le_antisymm h1 h2
  · intro p hp
    have h1 : min p.1 t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
    have h2 : min p.2 t ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    exact ⟨⟨⟨k₁.1, hcard ▸ k₁.2⟩, by simpa [e] using hk₁⟩,
      ⟨⟨k₂.1, hcard ▸ k₂.2⟩, by simpa [e] using hk₂⟩⟩

/-- Coefficient of a simple process on interval `[ts k.castSucc, ts k.succ]` up to time `t`. -/
noncomputable def stepCoeff (V : SimpleProcess ℝ ℱ) {N : ℕ} (ts : Fin (N + 1) → ℝ≥0)
    (t : ℝ≥0) (k : Fin N) (ω : Ω) : ℝ :=
  ∑ p ∈ V.value.support,
    if min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t then V.value p ω else 0

lemma stepCoeff_stronglyMeasurable (V : SimpleProcess ℝ ℱ) {N : ℕ} (ts : Fin (N + 1) → ℝ≥0)
    (hts : StrictMono ts) (t : ℝ≥0) (k : Fin N) :
    StronglyMeasurable[ℱ (ts k.castSucc)] (stepCoeff V ts t k) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_
  by_cases hcond : min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t
  · simp only [hcond]
    have hklt : ts k.castSucc < ts k.succ := hts k.castSucc_lt_succ
    have hp1t : min p.1 t < min p.2 t := hcond.1.trans_lt (hklt.trans_le hcond.2)
    have hp1_le : p.1 ≤ ts k.castSucc := by
      by_cases hpt : p.1 ≤ t
      · rw [min_eq_left hpt] at hcond; exact hcond.1
      · exfalso
        have htp : t < p.1 := lt_of_not_ge hpt
        have hmin1 : min p.1 t = t := min_eq_right htp.le
        have hmin2 : min p.2 t ≤ t := min_le_right _ _
        exact absurd hp1t (not_lt_of_ge (hmin2.trans_eq hmin1.symm))
    exact ((V.measurable_value p).mono (ℱ.mono hp1_le) le_rfl).stronglyMeasurable
  · simp only [hcond, ↓reduceIte]
    exact stronglyMeasurable_const

lemma stepCoeff_bounded (V : SimpleProcess ℝ ℱ) {N : ℕ} (ts : Fin (N + 1) → ℝ≥0)
    (t : ℝ≥0) (k : Fin N) :
    ∃ C : ℝ, ∀ ω, |stepCoeff V ts t k ω| ≤ C := by
  refine ⟨(V.value.support.card : ℝ) * max 0 V.valueBound, fun ω ↦ ?_⟩
  unfold stepCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ V.value.support,
        |if min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t then V.value p ω else 0|
      ≤ ∑ _ ∈ V.value.support, max 0 V.valueBound := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs
        · have hle : |V.value p ω| ≤ V.valueBound := by
            simpa [Real.norm_eq_abs] using V.value_le_valueBound p ω
          exact hle.trans (le_max_right _ _)
        · exact (by simp : |(0 : ℝ)| ≤ 0).trans (le_max_left 0 V.valueBound)
    _ = (V.value.support.card : ℝ) * max 0 V.valueBound := by
        simp [Finset.sum_const, nsmul_eq_mul]

lemma stepCoeff_memLp (V : SimpleProcess ℝ ℱ) {N : ℕ} (ts : Fin (N + 1) → ℝ≥0)
    (hts : StrictMono ts) (t : ℝ≥0) (k : Fin N) (p : ℝ≥0∞) :
    MemLp (stepCoeff V ts t k) p μ := by
  obtain ⟨C, hC⟩ := stepCoeff_bounded V ts t k
  have hsm := (stepCoeff_stronglyMeasurable V ts hts t k).mono (ℱ.le _)
  exact MemLp.of_bound hsm.aestronglyMeasurable C (ae_of_all _ hC)

lemma itoSimpleProcess_eq_gridSum {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ u, Measurable (B u))
    (V : SimpleProcess ℝ ℱ) {t : ℝ≥0} {N : ℕ} {ts : Fin (N + 1) → ℝ≥0} (hts : StrictMono ts)
    (h_grid : ∀ p ∈ V.value.support,
      (∃ k, ts k = min p.1 t) ∧ (∃ k, ts k = min p.2 t)) (ω : Ω) :
    itoSimpleProcess hBmeas V t ω =
      ∑ k : Fin N, stepCoeff V ts t k ω * (B (ts k.succ) ω - B (ts k.castSucc) ω) := by
  rw [itoSimpleProcess_apply, Finsupp.sum]
  have htel : ∀ p ∈ V.value.support,
      V.value p ω * (B (min p.2 t) ω - B (min p.1 t) ω) =
        ∑ k : Fin N, (if min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t
          then V.value p ω else 0) * (B (ts k.succ) ω - B (ts k.castSucc) ω) := by
    intro p hp
    by_cases hp12 : min p.1 t ≤ min p.2 t
    · obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := h_grid p hp
      have hkab : ka ≤ kb := hts.le_iff_le.mp (by rw [hka, hkb]; exact hp12)
      let g : ℕ → ℝ := fun r ↦ if hr : r ≤ N then B (ts ⟨r, Nat.lt_succ_of_le hr⟩) ω else 0
      let term : ℕ → ℝ :=
        fun r ↦ if ka.1 ≤ r ∧ r + 1 ≤ kb.1 then V.value p ω * (g (r + 1) - g r) else 0
      have h_ind : ∀ k : Fin N,
          (if min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t
            then V.value p ω else 0) * (B (ts k.succ) ω - B (ts k.castSucc) ω) =
          term k.1 := by
        intro k
        have h1 : min p.1 t ≤ ts k.castSucc ↔ ka.1 ≤ k.1 := by
          rw [← hka, hts.le_iff_le]; rfl
        have h2 : ts k.succ ≤ min p.2 t ↔ k.1 + 1 ≤ kb.1 := by
          rw [← hkb, hts.le_iff_le]; rfl
        dsimp [term]
        by_cases hA : min p.1 t ≤ ts k.castSucc
        · by_cases hB : ts k.succ ≤ min p.2 t
          · have h1' : ka.1 ≤ k.1 := h1.mp hA
            have h2' : k.1 + 1 ≤ kb.1 := h2.mp hB
            simp only [hA, hB, h1', h2', and_self, ↓reduceIte]
            dsimp [g]
            have hk1 : k.1 + 1 ≤ N := k.isLt
            have hk0 : k.1 ≤ N := Nat.le_of_lt k.isLt
            simp only [hk1, hk0, ↓reduceDIte]
            rfl
          · have h2' : ¬ k.1 + 1 ≤ kb.1 := mt h2.mpr hB
            simp [hB, h2']
        · have h1' : ¬ ka.1 ≤ k.1 := mt h1.mpr hA
          simp [hA, h1']
      simp_rw [h_ind]
      have h_range : (∑ k : Fin N, term k.1) = ∑ r ∈ Finset.range N, term r :=
        Fin.sum_univ_eq_sum_range term N
      have h_filter : (∑ r ∈ Finset.range N, term r) =
          ∑ r ∈ Finset.Ico ka.1 kb.1, V.value p ω * (g (r + 1) - g r) := by
        dsimp [term]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        have hkbN : kb.1 ≤ N := Nat.lt_succ_iff.mp kb.2
        omega
      rw [h_range, h_filter, ← Finset.mul_sum, Finset.sum_Ico_sub g (Fin.le_def.mp hkab)]
      have hkaN : ↑ka ≤ N := Nat.lt_succ_iff.mp ka.2
      have hkbN : ↑kb ≤ N := Nat.lt_succ_iff.mp kb.2
      simp only [g, hkbN, hkaN, ↓reduceDIte]
      have hka' : (⟨ka.1, Nat.lt_succ_of_le hkaN⟩ : Fin (N + 1)) = ka := Fin.ext rfl
      have hkb' : (⟨kb.1, Nat.lt_succ_of_le hkbN⟩ : Fin (N + 1)) = kb := Fin.ext rfl
      rw [hka', hkb', hka, hkb]
    · have hp21 : min p.2 t < min p.1 t := lt_of_not_ge hp12
      exact absurd hp21 (not_lt_of_ge
        (le_min (min_le_of_left_le (V.le_of_mem_support_value p hp)) (min_le_right _ _)))
  rw [Finset.sum_congr rfl htel]
  simp_rw [stepCoeff, Finset.sum_mul]
  exact Finset.sum_comm

/-- Distinct orthogonal Brownian coordinates have orthogonal elementary Itô integrals. -/
theorem cross_itoSimpleProcess_integral_eq_zero {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {i j : Fin m} (hij : i ≠ j)
    (V₁ V₂ : SimpleProcess ℝ ℱ) (t : ℝ≥0) :
    ∫ ω, itoSimpleProcess (hW.measurable i) V₁ t ω *
      itoSimpleProcess (hW.measurable j) V₂ t ω ∂μ = 0 := by
  obtain ⟨N, ts, hts, _, _, hgrid⟩ := commonTimeGrid V₁ V₂ t
  have h1 : ∀ ω, itoSimpleProcess (hW.measurable i) V₁ t ω =
      ∑ k : Fin N, stepCoeff V₁ ts t k ω * (W i (ts k.succ) ω - W i (ts k.castSucc) ω) :=
    fun ω ↦ itoSimpleProcess_eq_gridSum (hW.measurable i) V₁ hts
      (fun p hp ↦ hgrid p (Finset.mem_union_left _ hp)) ω
  have h2 : ∀ ω, itoSimpleProcess (hW.measurable j) V₂ t ω =
      ∑ l : Fin N, stepCoeff V₂ ts t l ω * (W j (ts l.succ) ω - W j (ts l.castSucc) ω) :=
    fun ω ↦ itoSimpleProcess_eq_gridSum (hW.measurable j) V₂ hts
      (fun p hp ↦ hgrid p (Finset.mem_union_right _ hp)) ω
  have hterm_mem : ∀ (q : Fin m) (V : SimpleProcess ℝ ℱ) (k : Fin N),
      MemLp (fun ω ↦ stepCoeff V ts t k ω * (W q (ts k.succ) ω - W q (ts k.castSucc) ω)) 2 μ := by
    intro q V k
    have h42 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    let _ : ENNReal.HolderTriple 4 4 2 := ⟨h42⟩
    exact (stepCoeff_memLp V ts hts t k 4).mul
      (hW.increment_memLp_four q (hts.monotone (Fin.castSucc_le_succ k)))
  have hprod_int : ∀ k l : Fin N, Integrable (fun ω ↦
      (stepCoeff V₁ ts t k ω * (W i (ts k.succ) ω - W i (ts k.castSucc) ω)) *
      (stepCoeff V₂ ts t l ω * (W j (ts l.succ) ω - W j (ts l.castSucc) ω))) μ :=
    fun k l ↦ (hterm_mem i V₁ k).integrable_mul (hterm_mem j V₂ l)
  have h_eq : (fun ω ↦ itoSimpleProcess (hW.measurable i) V₁ t ω *
      itoSimpleProcess (hW.measurable j) V₂ t ω) = fun ω ↦
      ∑ k : Fin N, ∑ l : Fin N,
        (stepCoeff V₁ ts t k ω * (W i (ts k.succ) ω - W i (ts k.castSucc) ω)) *
        (stepCoeff V₂ ts t l ω * (W j (ts l.succ) ω - W j (ts l.castSucc) ω)) := by
    ext ω
    rw [h1 ω, h2 ω, Finset.sum_mul_sum]
  rw [h_eq, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hprod_int k l]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hprod_int k l]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have h_orth_lt : ∀ {a b : Fin m} {Vₐ V_b : SimpleProcess ℝ ℱ} {u v : Fin N}, u < v →
      ∫ ω, (stepCoeff Vₐ ts t u ω * (W a (ts u.succ) ω - W a (ts u.castSucc) ω)) *
        (stepCoeff V_b ts t v ω * (W b (ts v.succ) ω - W b (ts v.castSucc) ω)) ∂μ = 0 := by
    intro a b Vₐ V_b u v huv
    let g : Ω → ℝ := fun ω ↦
      stepCoeff Vₐ ts t u ω * (W a (ts u.succ) ω - W a (ts u.castSucc) ω) *
        stepCoeff V_b ts t v ω
    have hu_le_v : ts u.succ ≤ ts v.castSucc :=
      hts.monotone (Fin.succ_le_castSucc_iff.mpr huv)
    have hu0_le_v : ts u.castSucc ≤ ts v.castSucc :=
      (hts.monotone (Fin.castSucc_le_succ u)).trans hu_le_v
    have hg_sm : StronglyMeasurable[ℱ (ts v.castSucc)] g := by
      have ha_sm : StronglyMeasurable[ℱ (ts v.castSucc)]
          (fun ω ↦ W a (ts u.succ) ω - W a (ts u.castSucc) ω) :=
        (((hW.brownian a).stronglyAdapted (ts u.succ)).mono (ℱ.mono hu_le_v)).sub
          (((hW.brownian a).stronglyAdapted (ts u.castSucc)).mono (ℱ.mono hu0_le_v))
      exact (((stepCoeff_stronglyMeasurable Vₐ ts hts t u).mono (ℱ.mono hu0_le_v)).mul
        ha_sm).mul (stepCoeff_stronglyMeasurable V_b ts hts t v)
    have hg_mem : MemLp g 2 μ := by
      obtain ⟨C, hC⟩ := stepCoeff_bounded V_b ts t v
      have hterm_mem' := hterm_mem a Vₐ u
      refine (hterm_mem'.const_mul C).mono (hg_sm.mono (ℱ.le _)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      dsimp [g]
      change ‖stepCoeff Vₐ ts t u ω * (W a (ts u.succ) ω - W a (ts u.castSucc) ω) *
          stepCoeff V_b ts t v ω‖ ≤
        ‖C * (stepCoeff Vₐ ts t u ω * (W a (ts u.succ) ω - W a (ts u.castSucc) ω))‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul C _]
      exact (mul_le_mul_of_nonneg_left ((hC ω).trans (le_abs_self C)) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
    have hincr_int : Integrable (fun ω ↦ W b (ts v.succ) ω - W b (ts v.castSucc) ω) μ :=
      (hW.increment_memLp_four b (hts.monotone (Fin.castSucc_le_succ v))).integrable
        (by norm_num)
    have hce_zero : μ[fun ω ↦ W b (ts v.succ) ω - W b (ts v.castSucc) ω | ℱ (ts v.castSucc)]
        =ᵐ[μ] (0 : Ω → ℝ) := by
      have hm := (hW.martingale b).2 (ts v.castSucc) (ts v.succ)
        (hts.monotone (Fin.castSucc_le_succ v))
      have h_sub := condExp_sub ((hW.martingale b).integrable (ts v.succ))
        ((hW.martingale b).integrable (ts v.castSucc)) (ℱ (ts v.castSucc))
      have h_self : μ[W b (ts v.castSucc) | ℱ (ts v.castSucc)] =ᵐ[μ] W b (ts v.castSucc) :=
        EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le _)
          ((hW.brownian b).stronglyAdapted _) ((hW.martingale b).integrable (ts v.castSucc)))
      filter_upwards [h_sub, hm, h_self] with ω h1 h2 h3
      simp only [Pi.zero_apply] at *
      rw [show (fun ω ↦ W b (ts v.succ) ω - W b (ts v.castSucc) ω) =
        W b (ts v.succ) - W b (ts v.castSucc) from rfl, h1]
      simp only [Pi.sub_apply] at h2 h3 ⊢
      rw [h2, h3, sub_self]
    have hprod_int' : Integrable
        (fun ω ↦ g ω * (W b (ts v.succ) ω - W b (ts v.castSucc) ω)) μ :=
      hg_mem.integrable_mul ((hW.increment_memLp_four b
        (hts.monotone (Fin.castSucc_le_succ v))).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    have h_rew : (fun ω ↦ (stepCoeff Vₐ ts t u ω * (W a (ts u.succ) ω - W a (ts u.castSucc) ω)) *
        (stepCoeff V_b ts t v ω * (W b (ts v.succ) ω - W b (ts v.castSucc) ω))) =
        fun ω ↦ g ω * (W b (ts v.succ) ω - W b (ts v.castSucc) ω) := by
      ext ω; simp only [g]; ring
    rw [h_rew, ← integral_condExp (ℱ.le (ts v.castSucc))]
    have h_pull := condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int' hincr_int
    change ∫ ω, μ[g * (fun ω ↦ W b (ts v.succ) ω - W b (ts v.castSucc) ω) | ℱ (ts v.castSucc)] ω
      ∂μ = 0
    rw [integral_congr_ae h_pull]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hce_zero] with ω hω
    simp [hω]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · exact h_orth_lt hkl
  · have hg_sm : StronglyMeasurable[ℱ (ts k.castSucc)]
        (fun ω ↦ stepCoeff V₁ ts t k ω * stepCoeff V₂ ts t k ω) :=
      (stepCoeff_stronglyMeasurable V₁ ts hts t k).mul
        (stepCoeff_stronglyMeasurable V₂ ts hts t k)
    have hg_mem : MemLp (fun ω ↦ stepCoeff V₁ ts t k ω * stepCoeff V₂ ts t k ω) 2 μ := by
      have h42 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
        rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      let _ : ENNReal.HolderTriple 4 4 2 := ⟨h42⟩
      exact (stepCoeff_memLp V₁ ts hts t k 4).mul (stepCoeff_memLp V₂ ts hts t k 4)
    have h_rew : (fun ω ↦
        (stepCoeff V₁ ts t k ω * (W i (ts k.succ) ω - W i (ts k.castSucc) ω)) *
        (stepCoeff V₂ ts t k ω * (W j (ts k.succ) ω - W j (ts k.castSucc) ω))) =
        fun ω ↦ (stepCoeff V₁ ts t k ω * stepCoeff V₂ ts t k ω) *
          ((W i (ts k.succ) ω - W i (ts k.castSucc) ω) *
           (W j (ts k.succ) ω - W j (ts k.castSucc) ω)) := by
      ext ω; ring
    rw [h_rew]
    exact hW.cross_orthog_mul hij (hts.monotone (Fin.castSucc_le_succ k)) hg_sm hg_mem
  · have h_comm : (fun ω ↦
        (stepCoeff V₁ ts t k ω * (W i (ts k.succ) ω - W i (ts k.castSucc) ω)) *
        (stepCoeff V₂ ts t l ω * (W j (ts l.succ) ω - W j (ts l.castSucc) ω))) =
        fun ω ↦ (stepCoeff V₂ ts t l ω * (W j (ts l.succ) ω - W j (ts l.castSucc) ω)) *
          (stepCoeff V₁ ts t k ω * (W i (ts k.succ) ω - W i (ts k.castSucc) ω)) := by
      ext ω; ring
    rw [h_comm]
    exact h_orth_lt hlk

/-- Orthogonal Brownian coordinates have orthogonal `L²` Itô integrals at every horizon `t ≤ T`. -/
theorem cross_itoProcessCLM_integral_eq_zero {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {i j : Fin m} (hij : i ≠ j)
    (T t : ℝ≥0) (φ ψ : PredictableL2 μ ℱ T) :
    ∫ ω, (itoProcessCLM (hW.brownian i) T t (hW.measurable i) φ ω) *
      (itoProcessCLM (hW.brownian j) T t (hW.measurable j) ψ ω) ∂μ = 0 := by
  let Ti := itoProcessCLM (hW.brownian i) T t (hW.measurable i)
  let Tj := itoProcessCLM (hW.brownian j) T t (hW.measurable j)
  have h_inner_eq : ∀ f g : Lp ℝ 2 μ, ⟪f, g⟫ = ∫ ω, f ω * g ω ∂μ := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [mul_comm]
  rw [← h_inner_eq (Ti φ) (Tj ψ)]
  have h_simple : ∀ V₁ V₂ : TBoundedSP T ℱ,
      ⟪Ti (simpleAssemblyT T ℱ V₁), Tj (simpleAssemblyT T ℱ V₂)⟫ = 0 := by
    intro V₁ V₂
    rw [h_inner_eq]
    have h1 := itoProcessCLM_simpleAssemblyT (hW.brownian i) T t (hW.measurable i) V₁
    have h2 := itoProcessCLM_simpleAssemblyT (hW.brownian j) T t (hW.measurable j) V₂
    have hae1 : (Ti (simpleAssemblyT T ℱ V₁) : Ω → ℝ) =ᵐ[μ]
        itoSimpleProcess (hW.measurable i) V₁.val t := by
      rw [h1]
      exact (memLp_itoSimpleProcess (hW.brownian i) (hW.measurable i) V₁.val t).coeFn_toLp
    have hae2 : (Tj (simpleAssemblyT T ℱ V₂) : Ω → ℝ) =ᵐ[μ]
        itoSimpleProcess (hW.measurable j) V₂.val t := by
      rw [h2]
      exact (memLp_itoSimpleProcess (hW.brownian j) (hW.measurable j) V₂.val t).coeFn_toLp
    have hae_mul : (fun ω ↦ Ti (simpleAssemblyT T ℱ V₁) ω * Tj (simpleAssemblyT T ℱ V₂) ω) =ᵐ[μ]
        fun ω ↦ itoSimpleProcess (hW.measurable i) V₁.val t ω *
          itoSimpleProcess (hW.measurable j) V₂.val t ω := by
      filter_upwards [hae1, hae2] with ω hω1 hω2
      rw [hω1, hω2]
    rw [integral_congr_ae hae_mul]
    exact cross_itoSimpleProcess_integral_eq_zero hW hij V₁.val V₂.val t
  have h_left : ∀ V₁ : TBoundedSP T ℱ, ⟪Ti (simpleAssemblyT T ℱ V₁), Tj ψ⟫ = 0 := by
    intro V₁
    let F : PredictableL2 μ ℱ T → ℝ := fun x ↦ ⟪Ti (simpleAssemblyT T ℱ V₁), Tj x⟫
    have hF_cont : Continuous F := Continuous.inner continuous_const Tj.continuous
    exact congrFun (DenseRange.equalizer (simpleAssemblyT_denseRange (μ := μ) T ℱ)
      hF_cont continuous_const (funext fun V₂ ↦ h_simple V₁ V₂)) ψ
  let G : PredictableL2 μ ℱ T → ℝ := fun x ↦ ⟪Ti x, Tj ψ⟫
  have hG_cont : Continuous G := Continuous.inner Ti.continuous continuous_const
  exact congrFun (DenseRange.equalizer (simpleAssemblyT_denseRange (μ := μ) T ℱ)
    hG_cont continuous_const (funext h_left)) φ

/-- Polarized Itô isometry for two integrands against the same Brownian coordinate. -/
theorem itoProcessCLM_inner_eq {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (j : Fin m)
    {t T : ℝ≥0} (htT : t ≤ T) (φ ψ : PredictableL2 μ ℱ T) :
    ∫ ω, (itoProcessCLM (hW.brownian j) T t (hW.measurable j) φ ω) *
      (itoProcessCLM (hW.brownian j) T t (hW.measurable j) ψ ω) ∂μ =
      ∫ z in Set.Ioc 0 t ×ˢ Set.univ, φ z * ψ z ∂(trimMeasureT (μ := μ) T ℱ) := by
  let Tj := itoProcessCLM (hW.brownian j) T t (hW.measurable j)
  have h_pol_L : ∫ ω, Tj φ ω * Tj ψ ω ∂μ =
      (‖Tj (φ + ψ)‖ ^ 2 - ‖Tj (φ - ψ)‖ ^ 2) / 4 := by
    have hadd : Tj (φ + ψ) = Tj φ + Tj ψ := map_add Tj φ ψ
    have hsub : Tj (φ - ψ) = Tj φ - Tj ψ := map_sub Tj φ ψ
    have h_inner : ⟪Tj φ, Tj ψ⟫ = ∫ ω, Tj φ ω * Tj ψ ω ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [mul_comm])
    have hpa := norm_add_sq_real (Tj φ) (Tj ψ)
    have hps := norm_sub_sq_real (Tj φ) (Tj ψ)
    rw [← h_inner, hadd, hsub]
    linarith
  have h_pol_R : ∫ z in Set.Ioc 0 t ×ˢ Set.univ, φ z * ψ z ∂(trimMeasureT (μ := μ) T ℱ) =
      (∫ z in Set.Ioc 0 t ×ˢ Set.univ, ((φ + ψ : PredictableL2 μ ℱ T) z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) -
       ∫ z in Set.Ioc 0 t ×ˢ Set.univ, ((φ - ψ : PredictableL2 μ ℱ T) z) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ)) / 4 := by
    let ν := (trimMeasureT (μ := μ) T ℱ).restrict (Set.Ioc 0 t ×ˢ Set.univ)
    have h1 : (fun z ↦ ((φ + ψ : PredictableL2 μ ℱ T) z) ^ 2) =ᵐ[ν]
        fun z ↦ (φ z + ψ z) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add φ ψ)] with z hz
      rw [hz, Pi.add_apply]
    have h2 : (fun z ↦ ((φ - ψ : PredictableL2 μ ℱ T) z) ^ 2) =ᵐ[ν]
        fun z ↦ (φ z - ψ z) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub φ ψ)] with z hz
      rw [hz, Pi.sub_apply]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    have h_diff : (fun z ↦ (φ z + ψ z) ^ 2 - (φ z - ψ z) ^ 2) = fun z ↦ 4 * (φ z * ψ z) := by
      ext z; ring
    have ha1 : Integrable (fun z ↦ (φ z + ψ z) ^ 2) ν :=
      ((Lp.memLp φ).add (Lp.memLp ψ)).integrable_sq.integrableOn
    have ha2 : Integrable (fun z ↦ (φ z - ψ z) ^ 2) ν :=
      ((Lp.memLp φ).sub (Lp.memLp ψ)).integrable_sq.integrableOn
    rw [← integral_sub ha1 ha2, integral_congr_ae (ae_of_all _ fun z ↦ congrFun h_diff z),
      integral_const_mul]
    ring
  rw [h_pol_L, h_pol_R,
    itoProcessCLM_norm_sq (hW.brownian j) htT (hW.measurable j) (φ + ψ),
    itoProcessCLM_norm_sq (hW.brownian j) htT (hW.measurable j) (φ - ψ)]

end OrthogonalCrossIntegral

section VectorItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Continuous version of the `d`-dimensional Itô integral `∑_j ∫₀ᵗ H_{·,j}(s) dW^j_s`. -/
noncomputable def multiItoIntegralAt (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) : MultiState d :=
  WithLp.toLp 2 fun a : Fin d ↦ ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (H a j) t ω

lemma multiItoIntegralAt_apply (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) (a : Fin d) :
    multiItoIntegralAt hW T H t ω a =
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (H a j) t ω := rfl

lemma itoContinuousMod_zero {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hBmeas : ∀ u, Measurable (B u))
    (φ : PredictableL2 μ ℱ T) (ω : Ω) :
    itoContinuousMod T hBmeas φ 0 ω = 0 := by
  unfold itoContinuousMod
  have h0 : ∀ n, itoSimpleProcess hBmeas ((approxSeq T hBmeas φ).choose n).val 0 ω = 0 := by
    intro n
    rw [itoSimpleProcess_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun p _ ↦ by simp
  simp_rw [h0]
  exact tendsto_const_nhds.limUnder_eq

lemma multiItoIntegralAt_zero (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) (ω : Ω) :
    multiItoIntegralAt hW T H 0 ω = 0 := by
  ext a
  simp [multiItoIntegralAt_apply, itoContinuousMod_zero]

lemma multiItoIntegralAt_continuousOn (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ multiItoIntegralAt hW T H t ω) (Set.Icc 0 T) := by
  have hcoord : ∀ a : Fin d, ∀ᵐ ω ∂μ, ∀ j : Fin m,
      ContinuousOn (fun t : ℝ≥0 ↦ itoContinuousMod T (hW.measurable j) (H a j) t ω)
        (Set.Icc 0 T) :=
    fun a ↦ ae_all_iff.mpr fun j ↦ itoContinuousMod_continuousOn (hW.brownian j) T
      (hW.measurable j) (hW.continuous_eval j) (H a j)
  have hcoord' : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ j : Fin m,
      ContinuousOn (fun t : ℝ≥0 ↦ itoContinuousMod T (hW.measurable j) (H a j) t ω)
        (Set.Icc 0 T) :=
    ae_all_iff.mpr hcoord
  filter_upwards [hcoord'] with ω hω
  have hfun : ContinuousOn (fun t : ℝ≥0 ↦ fun a : Fin d ↦
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (H a j) t ω) (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun a ↦ continuousOn_finsetSum _ fun j _ ↦ hω a j
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn hfun

lemma multiItoIntegralAt_stronglyAdapted (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    StronglyAdapted ℱ (multiItoIntegralAt hW T H) := by
  intro t
  have hcoord : ∀ a : Fin d, StronglyMeasurable[ℱ t] (fun ω ↦
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (H a j) t ω) :=
    fun a ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (H a j)).stronglyAdapted t
  let _ : MeasurableSpace Ω := (ℱ t : MeasurableSpace Ω)
  have hpi : StronglyMeasurable[ℱ t] (fun ω (a : Fin d) ↦
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (H a j) t ω) :=
    (measurable_pi_iff.mpr fun a ↦ (hcoord a).measurable).stronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi

lemma multiItoIntegralAt_coord_ae_eq (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) {t : ℝ≥0} (htT : t ≤ T) (a : Fin d) :
    (fun ω ↦ multiItoIntegralAt hW T H t ω a) =ᵐ[μ]
      fun ω ↦ ∑ j : Fin m, itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω := by
  have hj : ∀ᵐ ω ∂μ, ∀ j : Fin m,
      itoContinuousMod T (hW.measurable j) (H a j) t ω =
        itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω :=
    ae_all_iff.mpr fun j ↦ itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (H a j) htT
  filter_upwards [hj] with ω hω
  simp only [multiItoIntegralAt_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω j

lemma multiItoIntegralAt_coord_memLp (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) {t : ℝ≥0} (htT : t ≤ T) (a : Fin d) :
    MemLp (fun ω ↦ multiItoIntegralAt hW T H t ω a) 2 μ := by
  have hsum : MemLp (∑ j ∈ Finset.univ, fun ω ↦
      itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω) 2 μ :=
    memLp_finsetSum' Finset.univ fun j _ ↦
      Lp.memLp (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j))
  refine hsum.ae_eq ?_
  filter_upwards [multiItoIntegralAt_coord_ae_eq hW T H htT a] with ω hω
  simpa [Finset.sum_apply] using hω.symm

lemma multiItoIntegralAt_memLp (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) {t : ℝ≥0} (htT : t ≤ T) :
    MemLp (multiItoIntegralAt hW T H t) 2 μ := by
  have hsm : StronglyMeasurable (multiItoIntegralAt hW T H t) :=
    (multiItoIntegralAt_stronglyAdapted hW T H t).mono (ℱ.le t)
  have hnorm : (fun ω ↦ ‖multiItoIntegralAt hW T H t ω‖ ^ 2) = fun ω ↦
      ∑ a : Fin d, (multiItoIntegralAt hW T H t ω a) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]
  have hint : Integrable (fun ω ↦ ‖multiItoIntegralAt hW T H t ω‖ ^ 2) μ := by
    rw [hnorm]
    exact integrable_finsetSum _ fun a _ ↦
      (multiItoIntegralAt_coord_memLp hW T H htT a).integrable_sq
  have h_norm_mem : MemLp (fun ω ↦ ‖multiItoIntegralAt hW T H t ω‖) 2 μ :=
    (memLp_two_iff_integrable_sq hsm.norm.aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hint)
  exact memLp_iff.mpr
    (by rw [← eLpNorm_norm _ hsm.aestronglyMeasurable]; exact h_norm_mem.eLpNorm_lt_top)

/-- **Multidimensional Itô isometry** for `d`-dimensional integrals driven by `m` orthogonal
filtered Brownian motions: `𝔼[‖∫₀ᵗ H dW‖²] = ∑_{a,j} ∫_{(0,t]×Ω} H_{a,j}² d(dt ⊗ μ)`. -/
theorem multiItoIntegralAt_isometry (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) {t : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, ‖multiItoIntegralAt hW T H t ω‖ ^ 2 ∂μ =
      ∑ a : Fin d, ∑ j : Fin m,
        ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (H a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  have hnorm : (fun ω ↦ ‖multiItoIntegralAt hW T H t ω‖ ^ 2) = fun ω ↦
      ∑ a : Fin d, (multiItoIntegralAt hW T H t ω a) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]
  have hint_a : ∀ a : Fin d,
      Integrable (fun ω ↦ (multiItoIntegralAt hW T H t ω a) ^ 2) μ :=
    fun a ↦ (multiItoIntegralAt_coord_memLp hW T H htT a).integrable_sq
  rw [hnorm, integral_finsetSum _ fun a _ ↦ hint_a a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hae : (fun ω ↦ (multiItoIntegralAt hW T H t ω a) ^ 2) =ᵐ[μ] fun ω ↦
      ∑ j : Fin m, ∑ k : Fin m,
        itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω *
        itoProcessCLM (hW.brownian k) T t (hW.measurable k) (H a k) ω := by
    filter_upwards [multiItoIntegralAt_coord_ae_eq hW T H htT a] with ω hω
    rw [hω, sq, Finset.sum_mul_sum]
  have hjk_int : ∀ j k : Fin m, Integrable (fun ω ↦
      itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω *
      itoProcessCLM (hW.brownian k) T t (hW.measurable k) (H a k) ω) μ :=
    fun j k ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk_int j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hjk_int j k, Finset.sum_eq_single j]
  · simp_rw [← sq]
    have hnorm_sq : ∫ ω, (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω) ^ 2 ∂μ =
        ‖itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j)‖ ^ 2 := by
      have h_inner : ⟪itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j),
          itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j)⟫ =
          ∫ ω, (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) ω) ^ 2 ∂μ := by
        rw [L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
      rw [← h_inner, real_inner_self_eq_norm_sq]
    rw [hnorm_sq, itoProcessCLM_norm_sq (hW.brownian j) htT (hW.measurable j) (H a j)]
  · intro k _ hkj
    exact cross_itoProcessCLM_integral_eq_zero hW hkj.symm T t (H a j) (H a k)
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Multidimensional Itô inner-product identity** for two vector integrands. -/
theorem multiItoIntegralAt_inner_eq (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T) {t : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, ⟪multiItoIntegralAt hW T H₁ t ω, multiItoIntegralAt hW T H₂ t ω⟫ ∂μ =
      ∑ a : Fin d, ∑ j : Fin m,
        ∫ z in Set.Ioc 0 t ×ˢ Set.univ, H₁ a j z * H₂ a j z ∂(trimMeasureT (μ := μ) T ℱ) := by
  have h_eq : (fun ω ↦ ⟪multiItoIntegralAt hW T H₁ t ω, multiItoIntegralAt hW T H₂ t ω⟫) =
      fun ω ↦ ∑ a : Fin d, multiItoIntegralAt hW T H₁ t ω a *
        multiItoIntegralAt hW T H₂ t ω a := by
    ext ω
    rw [PiLp.inner_apply]
    simp [mul_comm]
  have hint_a : ∀ a : Fin d, Integrable
      (fun ω ↦ multiItoIntegralAt hW T H₁ t ω a * multiItoIntegralAt hW T H₂ t ω a) μ :=
    fun a ↦ (multiItoIntegralAt_coord_memLp hW T H₁ htT a).integrable_mul
      (multiItoIntegralAt_coord_memLp hW T H₂ htT a)
  rw [h_eq, integral_finsetSum _ fun a _ ↦ hint_a a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hae : (fun ω ↦ multiItoIntegralAt hW T H₁ t ω a * multiItoIntegralAt hW T H₂ t ω a) =ᵐ[μ]
      fun ω ↦ ∑ j : Fin m, ∑ k : Fin m,
        itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H₁ a j) ω *
        itoProcessCLM (hW.brownian k) T t (hW.measurable k) (H₂ a k) ω := by
    filter_upwards [multiItoIntegralAt_coord_ae_eq hW T H₁ htT a,
      multiItoIntegralAt_coord_ae_eq hW T H₂ htT a] with ω h1 h2
    rw [h1, h2, Finset.sum_mul_sum]
  have hjk_int : ∀ j k : Fin m, Integrable (fun ω ↦
      itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H₁ a j) ω *
      itoProcessCLM (hW.brownian k) T t (hW.measurable k) (H₂ a k) ω) μ :=
    fun j k ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk_int j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hjk_int j k, Finset.sum_eq_single j]
  · exact itoProcessCLM_inner_eq hW j htT (H₁ a j) (H₂ a j)
  · intro k _ hkj
    exact cross_itoProcessCLM_integral_eq_zero hW hkj.symm T t (H₁ a j) (H₂ a k)
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Martingale increment orthogonality: any `ℱ s`-measurable `L²` vector is orthogonal in `L²(μ)`
to the increment of a continuous multidimensional Itô integral over `[s, t]`. -/
theorem multiItoIntegralAt_orthogonal_past (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {ξ : Ω → MultiState d} (hξ_sm : StronglyMeasurable[ℱ s] ξ) (hξ_mem : MemLp ξ 2 μ) :
    ∫ ω, ⟪ξ ω, multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω⟫ ∂μ = 0 := by
  have hsT : s ≤ T := hst.trans htT
  have h_eq : (fun ω ↦ ⟪ξ ω, multiItoIntegralAt hW T H t ω - multiItoIntegralAt hW T H s ω⟫) =
      fun ω ↦ ∑ a : Fin d, ∑ j : Fin m, ξ ω a *
        (itoContinuousMod T (hW.measurable j) (H a j) t ω -
          itoContinuousMod T (hW.measurable j) (H a j) s ω) := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [PiLp.sub_apply, multiItoIntegralAt_apply, RCLike.inner_apply, RCLike.conj_to_real]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hξ_coord_mem : ∀ a : Fin d, MemLp (fun ω ↦ ξ ω a) 2 μ := fun a ↦
    hξ_mem.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
        (hξ_sm.mono (ℱ.le s))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ ω) a)
  have hint : ∀ (a : Fin d) (j : Fin m), Integrable (fun ω ↦ ξ ω a *
      (itoContinuousMod T (hW.measurable j) (H a j) t ω -
        itoContinuousMod T (hW.measurable j) (H a j) s ω)) μ := by
    intro a j
    have hm1 : MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) (H a j) t ω) 2 μ :=
      (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (H a j) htT).symm
    have hm2 : MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) (H a j) s ω) 2 μ :=
      (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (H a j) hsT).symm
    exact (hξ_coord_mem a).integrable_mul (hm1.sub hm2)
  rw [h_eq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun j _ ↦ hint a j]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint a j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hm_t : MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) (H a j) t ω) 2 μ :=
    (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (H a j) htT).symm
  have hm_s : MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) (H a j) s ω) 2 μ :=
    (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (H a j) hsT).symm
  have hce := itoIntegralProcessGen_isMartingale (hW.brownian j) T (hW.measurable j) (H a j) hst
  have hae_t := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
    (hW.continuous_eval j) (H a j) htT
  have hae_s := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
    (hW.continuous_eval j) (H a j) hsT
  have h_int_eq : ∫ ω, ξ ω a *
      (itoContinuousMod T (hW.measurable j) (H a j) t ω -
        itoContinuousMod T (hW.measurable j) (H a j) s ω) ∂μ =
      ∫ ω, ξ ω a *
        ((itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
          (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_t, hae_s] with ω ht hs
    rw [ht, hs]
  rw [h_int_eq]
  have hξa_sm : StronglyMeasurable[ℱ s] (fun ω ↦ ξ ω a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable hξ_sm
  have hg_diff_int : Integrable (fun ω ↦
      (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
        (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω) μ :=
    ((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp _).integrable one_le_two)
  have hprod_int : Integrable (fun ω ↦ ξ ω a *
      ((itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
        (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω)) μ :=
    (hξ_coord_mem a).integrable_mul ((Lp.memLp _).sub (Lp.memLp _))
  have hce_zero : μ[fun ω ↦
      (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
        (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω | ℱ s]
      =ᵐ[μ] (0 : Ω → ℝ) := by
    have h_sub := condExp_sub ((Lp.memLp (itoProcessCLM (hW.brownian j) T t
        (hW.measurable j) (H a j))).integrable one_le_two)
      ((Lp.memLp (itoProcessCLM (hW.brownian j) T s
        (hW.measurable j) (H a j))).integrable one_le_two) (ℱ s)
    have h_self_mod : μ[fun ω ↦ itoContinuousMod T (hW.measurable j) (H a j) s ω | ℱ s]
        =ᵐ[μ] fun ω ↦ itoContinuousMod T (hW.measurable j) (H a j) s ω :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
        ((itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H a j)).stronglyAdapted s)
        (hm_s.integrable one_le_two))
    have h_self : μ[(itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) | ℱ s]
        =ᵐ[μ] (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) :=
      (condExp_congr_ae hae_s.symm).trans (h_self_mod.trans hae_s)
    filter_upwards [h_sub, hce, h_self] with ω h1 h2 h3
    change μ[(itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) -
      (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) | ℱ s] ω = 0
    rw [h1]
    simp only [Pi.sub_apply] at h2 h3 ⊢
    rw [h2, h3, sub_self]
  have h_pull := condExp_mul_of_stronglyMeasurable_left hξa_sm hprod_int hg_diff_int
  change ∫ ω, ξ ω a *
      ((itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
        (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω) ∂μ = 0
  rw [← integral_condExp (ℱ.le s)]
  have h_eq_ce : ∫ ω, μ[fun ω ↦ ξ ω a *
      ((itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
        (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω) | ℱ s] ω ∂μ =
      ∫ ω, ((fun ω ↦ ξ ω a) * μ[fun ω ↦
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
          (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω | ℱ s]) ω ∂μ :=
    integral_congr_ae h_pull
  change ∫ ω, μ[fun ω ↦ ξ ω a *
      ((itoProcessCLM (hW.brownian j) T t (hW.measurable j) (H a j) : Ω → ℝ) ω -
        (itoProcessCLM (hW.brownian j) T s (hW.measurable j) (H a j) : Ω → ℝ) ω) | ℱ s] ω ∂μ = 0
  rw [h_eq_ce]
  exact integral_eq_zero_of_ae (hce_zero.mono fun ω hω ↦ by simp [hω])

end VectorItoIntegral

section ContinuousDriftAndProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Elementary Lebesgue drift integral of a simple process on an arbitrary filtration `ℱ`. -/
noncomputable def scalarDriftSimple (V : SimpleProcess ℝ ℱ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  V.value.sum fun p v ↦ v ω * (((min p.2 t : ℝ≥0) : ℝ) - ((min p.1 t : ℝ≥0) : ℝ))

lemma scalarDriftSimple_zero (V : SimpleProcess ℝ ℱ) (ω : Ω) :
    scalarDriftSimple V 0 ω = 0 := by
  simp [scalarDriftSimple]

lemma scalarDriftSimple_continuous (V : SimpleProcess ℝ ℱ) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ scalarDriftSimple V t ω) := by
  simp only [scalarDriftSimple, Finsupp.sum]
  fun_prop

lemma scalarDriftSimple_stronglyAdapted (V : SimpleProcess ℝ ℱ) :
    StronglyAdapted ℱ (scalarDriftSimple V) := by
  intro t
  refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
  by_cases ht : p.1 ≤ t
  · exact ((V.measurable_value p).mono (ℱ.mono ht) le_rfl).stronglyMeasurable.mul
      stronglyMeasurable_const
  · rw [not_le] at ht
    have h1 : min p.1 t = t := min_eq_right ht.le
    have h2 : min p.2 t = t := min_eq_right (ht.le.trans (V.le_of_mem_support_value p hp))
    simp only [h1, h2, sub_self, mul_zero]
    exact stronglyMeasurable_const

lemma scalarDriftSimple_isStronglyPredictable (V : SimpleProcess ℝ ℱ) :
    IsStronglyPredictable ℱ (scalarDriftSimple V) :=
  (scalarDriftSimple_stronglyAdapted V).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (scalarDriftSimple_continuous V ω).continuousWithinAt

lemma scalarDriftSimple_eq_setIntegral (V : SimpleProcess ℝ ℱ) (t : ℝ≥0) (ω : Ω) :
    scalarDriftSimple V t ω = ∫ s in Set.Ioc (0 : ℝ≥0) t, ⇑V s ω ∂timeMeasure := by
  have htoReal : ∀ p : ℝ≥0 × ℝ≥0, p.1 ≤ p.2 →
      (timeMeasure (Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioc p.1 p.2)).toReal =
        ((min p.2 t : ℝ≥0) : ℝ) - ((min p.1 t : ℝ≥0) : ℝ) := by
    intro p hp12
    rw [Set.inter_comm, timeMeasure_Ioc_inter, NNReal.coe_zero, max_eq_left p.1.coe_nonneg,
      NNReal.coe_min, NNReal.coe_min]
    by_cases ht : p.1 ≤ t
    · rw [ENNReal.toReal_ofReal (by
          have : (p.1 : ℝ) ≤ min (p.2 : ℝ) t :=
            le_min (by exact_mod_cast hp12) (by exact_mod_cast ht)
          linarith), min_eq_left (by exact_mod_cast ht : (p.1 : ℝ) ≤ t)]
    · rw [not_le] at ht
      have htp1 : (t : ℝ) ≤ p.1 := le_of_lt (by exact_mod_cast ht)
      have htp2 : (t : ℝ) ≤ p.2 := htp1.trans (by exact_mod_cast hp12)
      rw [min_eq_right htp2, min_eq_right htp1, sub_self, ENNReal.ofReal_eq_zero.mpr (by linarith),
        ENNReal.toReal_zero]
  have hV_eq : Set.EqOn (fun s ↦ ⇑V s ω)
      (fun s ↦ ∑ p ∈ V.value.support, (Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) s)
      (Set.Ioc (0 : ℝ≥0) t) := by
    intro s hs
    have hs0 : s ∉ ({⊥} : Set ℝ≥0) := by
      simp only [Set.mem_singleton_iff]
      rintro rfl
      exact absurd hs.1 not_lt_bot
    simp only [SimpleProcess.apply_eq, Set.indicator_of_notMem hs0, zero_add, Finsupp.sum]
  have hint : ∀ p ∈ V.value.support,
      Integrable (fun s ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) s)
        (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    fun p _ ↦ (integrable_const (V.value p ω)).indicator measurableSet_Ioc
  rw [scalarDriftSimple, Finsupp.sum, setIntegral_congr_fun measurableSet_Ioc hV_eq,
    integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm,
    Measure.real_def, htoReal p (V.le_of_mem_support_value p hp)]

/-- Canonical `L²(trimMeasureT T ℱ)` approximating sequence for a predictable kernel `g`. -/
noncomputable def driftApproxSeq (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) : ℕ → TBoundedSP T ℱ :=
  (approxSeq (B := fun _ _ ↦ (0 : ℝ)) T (fun _ ↦ measurable_const) g).choose

lemma driftApproxSeq_spec (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) (g : PredictableL2 μ ℱ T) :
    ∀ n, ‖simpleAssemblyT (μ := μ) T ℱ (driftApproxSeq T ℱ g n) - g‖ ≤ (2⁻¹ : ℝ) ^ n :=
  (approxSeq (B := fun _ _ ↦ (0 : ℝ)) T (fun _ ↦ measurable_const) g).choose_spec

/-- Continuous `ℱ`-predictable modification of `t ↦ ∫₀ᵗ g(s, ω) ds` on `[0, T]` for arbitrary
filtration `ℱ`. -/
noncomputable def scalarDriftMod (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop fun n ↦ scalarDriftSimple (driftApproxSeq T ℱ g n).val t ω

lemma scalarDriftMod_zero (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) (g : PredictableL2 μ ℱ T) (ω : Ω) :
    scalarDriftMod T ℱ g 0 ω = 0 := by
  simp [scalarDriftMod, scalarDriftSimple_zero, tendsto_const_nhds.limUnder_eq]

lemma scalarDriftMod_stronglyAdapted (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) :
    StronglyAdapted ℱ (scalarDriftMod T ℱ g) := by
  intro t
  let : MeasurableSpace Ω := (ℱ t : MeasurableSpace Ω)
  exact StronglyMeasurable.limUnder fun n ↦
    scalarDriftSimple_stronglyAdapted (driftApproxSeq T ℱ g n).val t

lemma scalarDriftMod_isStronglyPredictable (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) :
    IsStronglyPredictable ℱ (scalarDriftMod T ℱ g) := by
  rw [IsStronglyPredictable]
  have hrw : Function.uncurry (scalarDriftMod T ℱ g) = fun z : ℝ≥0 × Ω ↦
      limUnder atTop fun n ↦ Function.uncurry (scalarDriftSimple (driftApproxSeq T ℱ g n).val) z :=
    rfl
  rw [hrw]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact StronglyMeasurable.limUnder fun n ↦
    scalarDriftSimple_isStronglyPredictable (driftApproxSeq T ℱ g n).val

private lemma simple_slice_memLp (T : ℝ≥0) (V : SimpleProcess ℝ ℱ) (ω : Ω) :
    MemLp (fun s ↦ ⇑V s ω) 2 (timeMeasure.restrict (Set.Ioc 0 T)) := by
  obtain ⟨C, hC⟩ := V.coe_bounded
  have hsm : StronglyMeasurable (fun s ↦ ⇑V s ω) :=
    (V.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk measurable_const)
  exact MemLp.of_bound hsm.aestronglyMeasurable C (ae_of_all _ fun s ↦ hC s ω)

private lemma simple_slice_energy_eq (T : ℝ≥0) (V W : TBoundedSP T ℱ) :
    (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V - W).val s ω) ^ 2 ∂timeMeasure ∂μ) =
      ‖simpleAssemblyT (μ := μ) T ℱ (V - W)‖ ^ 2 := by
  let f : ℝ≥0 × Ω → ℝ := fun z ↦ (Function.uncurry ⇑(V - W).val z) ^ 2
  have hf_sm : StronglyMeasurable[ℱ.predictable] f :=
    ((V - W).val.isStronglyPredictable).pow 2
  have hf_int_prod : Integrable f ((timeMeasureT T).prod μ) := by
    obtain ⟨C, hC⟩ := (V - W).val.coe_bounded
    have hsm := ((V - W).val.isStronglyPredictable).mono ℱ.predictable_le_prod
    exact (MemLp.of_bound hsm.aestronglyMeasurable C
      (ae_of_all _ fun z ↦ hC z.1 z.2)).integrable_sq
  have hL : ‖simpleAssemblyT (μ := μ) T ℱ (V - W)‖ ^ 2 =
      ∫ z, f z ∂(trimMeasureT (μ := μ) T ℱ) := by
    have h_inner : ⟪simpleAssemblyT (μ := μ) T ℱ (V - W),
        simpleAssemblyT (μ := μ) T ℱ (V - W)⟫ =
        ∫ z, (simpleAssemblyT (μ := μ) T ℱ (V - W) z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [sq])
    rw [← real_inner_self_eq_norm_sq, h_inner]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_simpleAssemblyOfMeasure T ℱ _ (V - W)] with z hz
    simp only [f, simpleAssemblyT, hz]
  rw [hL]
  have h_lhs : (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V - W).val s ω) ^ 2 ∂timeMeasure ∂μ) =
      ∫ z, f z ∂((timeMeasureT T).prod μ) := by
    change (∫ ω, ∫ s, f (s, ω) ∂timeMeasureT T ∂μ) = ∫ z, f z ∂((timeMeasureT T).prod μ)
    exact (integral_prod_symm _ hf_int_prod).symm
  rw [h_lhs]
  change ∫ z, f z ∂((timeMeasureT T).prod μ) =
      ∫ z, f z ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
  exact integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod hf_sm

private lemma scalarDriftMod_sub_bound (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      Real.sqrt ((T : ℝ) *
        ∫ s in Set.Ioc (0 : ℝ≥0) T,
          (⇑(driftApproxSeq T ℱ g n - driftApproxSeq T ℱ g (n + 1)).val s ω) ^ 2
            ∂timeMeasure) < (3 / 4 : ℝ) ^ n := by
  let V := driftApproxSeq T ℱ g
  have hV := driftApproxSeq_spec T ℱ g
  let D : ℕ → Ω → ℝ := fun n ω ↦
    (T : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V n - V (n + 1)).val s ω) ^ 2 ∂timeMeasure
  have hD_nn : ∀ n ω, 0 ≤ D n ω :=
    fun n ω ↦ mul_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hD_int : ∀ n, Integrable (D n) μ := by
    intro n
    have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ⇑(V n - V (n + 1)).val z.1 z.2) :=
      (V n - V (n + 1)).val.isStronglyPredictable.mono ℱ.predictable_le_prod
    obtain ⟨C, hC⟩ := (V n - V (n + 1)).val.coe_bounded
    have hint_prod : Integrable (fun z : ℝ≥0 × Ω ↦ (⇑(V n - V (n + 1)).val z.1 z.2) ^ 2)
        ((timeMeasureT T).prod μ) :=
      (MemLp.of_bound hsm.aestronglyMeasurable C (ae_of_all _ fun z ↦ hC z.1 z.2)).integrable_sq
    exact hint_prod.integral_prod_right.const_mul _
  have hD_integral_le : ∀ n, ∫ ω, D n ω ∂μ ≤ 4 * (T : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    have h_eq : ∫ ω, D n ω ∂μ = (T : ℝ) * ‖simpleAssemblyT (μ := μ) T ℱ (V n - V (n + 1))‖ ^ 2 := by
      simp only [D, integral_const_mul, simple_slice_energy_eq]
    have hnorm : ‖simpleAssemblyT (μ := μ) T ℱ (V n - V (n + 1))‖ ≤ 2 * (2⁻¹ : ℝ) ^ n := by
      rw [map_sub]
      calc ‖simpleAssemblyT (μ := μ) T ℱ (V n) - simpleAssemblyT (μ := μ) T ℱ (V (n + 1))‖
          ≤ ‖simpleAssemblyT (μ := μ) T ℱ (V n) - g‖ +
              ‖g - simpleAssemblyT (μ := μ) T ℱ (V (n + 1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ g _
        _ ≤ (2⁻¹ : ℝ) ^ n + (2⁻¹ : ℝ) ^ (n + 1) := by
            rw [norm_sub_rev g _]; exact add_le_add (hV n) (hV (n + 1))
        _ ≤ (2⁻¹ : ℝ) ^ n + (2⁻¹ : ℝ) ^ n :=
            add_le_add le_rfl (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
        _ = 2 * (2⁻¹ : ℝ) ^ n := by ring
    have hsq : ‖simpleAssemblyT (μ := μ) T ℱ (V n - V (n + 1))‖ ^ 2 ≤ 4 * (1 / 4 : ℝ) ^ n := by
      calc ‖simpleAssemblyT (μ := μ) T ℱ (V n - V (n + 1))‖ ^ 2
          ≤ (2 * (2⁻¹ : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = 4 * ((2⁻¹ : ℝ) ^ 2) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
        _ = 4 * (1 / 4 : ℝ) ^ n := by norm_num
    rw [h_eq]
    calc (T : ℝ) * ‖simpleAssemblyT (μ := μ) T ℱ (V n - V (n + 1))‖ ^ 2
        ≤ (T : ℝ) * (4 * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hsq T.coe_nonneg
      _ = 4 * (T : ℝ) * (1 / 4 : ℝ) ^ n := by ring
  let S : ℕ → Set Ω := fun n ↦ {ω | ((3 / 4 : ℝ) ^ n) ^ 2 ≤ D n ω}
  have h_le : ∀ n, μ (S n) ≤ ENNReal.ofReal ((4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n) := by
    intro n
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hD_nn n)) (hD_int n)
      (((3 / 4 : ℝ) ^ n) ^ 2)
    have hε : 0 < ((3 / 4 : ℝ) ^ n) ^ 2 := by positivity
    have hreal : μ.real (S n) ≤ (4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n := by
      calc μ.real (S n)
          = (((3 / 4 : ℝ) ^ n) ^ 2)⁻¹ * ((((3 / 4 : ℝ) ^ n) ^ 2) * μ.real (S n)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
        _ ≤ (((3 / 4 : ℝ) ^ n) ^ 2)⁻¹ * ∫ ω, D n ω ∂μ :=
            mul_le_mul_of_nonneg_left hmark (inv_nonneg.mpr hε.le)
        _ ≤ (((3 / 4 : ℝ) ^ n) ^ 2)⁻¹ * (4 * (T : ℝ) * (1 / 4 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hD_integral_le n) (inv_nonneg.mpr hε.le)
        _ = (4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm n 2, pow_mul, ← inv_pow]
            rw [show (((3 / 4 : ℝ) ^ 2)⁻¹) = (16 / 9 : ℝ) by norm_num]
            calc (16 / 9 : ℝ) ^ n * (4 * (T : ℝ) * (1 / 4 : ℝ) ^ n)
                = (4 * (T : ℝ)) * ((16 / 9 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
              _ = (4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n := by norm_num
    calc μ (S n) = ENNReal.ofReal (μ.real (S n)) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ENNReal.ofReal ((4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hreal
  have hsum_real : Summable (fun n ↦ (4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (r := 4 / 9) (by norm_num) (by norm_num)).mul_left _
  have htsum_lt : ∑' n, μ (S n) < ⊤ := by
    calc ∑' n, μ (S n)
        ≤ ∑' n, ENNReal.ofReal ((4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n) := ENNReal.tsum_le_tsum h_le
      _ = ENNReal.ofReal (∑' n, (4 * (T : ℝ)) * (4 / 9 : ℝ) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hbc := ae_eventually_notMem htsum_lt.ne
  filter_upwards [hbc] with ω hω
  filter_upwards [hω] with n hn
  have h_not : D n ω < ((3 / 4 : ℝ) ^ n) ^ 2 := not_le.mp hn
  exact (Real.sqrt_lt' (by positivity)).mpr h_not

private lemma scalarDriftSimple_dist_bound (T : ℝ≥0) (V₁ V₂ : TBoundedSP T ℱ) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    dist (scalarDriftSimple V₁.val t ω) (scalarDriftSimple V₂.val t ω) ≤
      Real.sqrt ((T : ℝ) *
        ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V₁ - V₂).val s ω) ^ 2 ∂timeMeasure) := by
  have hdiff : scalarDriftSimple V₁.val t ω - scalarDriftSimple V₂.val t ω =
      scalarDriftSimple (V₁ - V₂).val t ω := by
    rw [scalarDriftSimple_eq_setIntegral, scalarDriftSimple_eq_setIntegral,
      scalarDriftSimple_eq_setIntegral]
    have h1 := ((simple_slice_memLp T V₁.val ω).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)).integrable (by norm_num)
    have h2 := ((simple_slice_memLp T V₂.val ω).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)).integrable (by norm_num)
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    change ⇑V₁.val s ω - ⇑V₂.val s ω = ⇑(V₁.val - V₂.val) s ω
    rw [SimpleProcess.coe_sub]; rfl
  rw [Real.dist_eq, hdiff, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [scalarDriftSimple_eq_setIntegral]
  have hmem_t : MemLp (fun s ↦ ⇑(V₁ - V₂).val s ω) 2 (timeMeasure.restrict (Set.Ioc 0 t)) :=
    (simple_slice_memLp T (V₁ - V₂).val ω).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
  have hmem_T := simple_slice_memLp T (V₁ - V₂).val ω
  calc (∫ s in Set.Ioc (0 : ℝ≥0) t, ⇑(V₁ - V₂).val s ω ∂timeMeasure) ^ 2
      ≤ (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).real Set.univ *
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (⇑(V₁ - V₂).val s ω) ^ 2 ∂timeMeasure :=
        MathFin.sq_integral_le_measureReal_mul hmem_t
    _ ≤ (T : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V₁ - V₂).val s ω) ^ 2 ∂timeMeasure := by
        rw [measureReal_def, Measure.restrict_apply_univ, timeMeasure_Ioc,
          ENNReal.toReal_ofReal (by simp), NNReal.coe_zero, sub_zero]
        exact mul_le_mul (by exact_mod_cast ht)
          (setIntegral_mono_set hmem_T.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hs ↦ Set.Ioc_subset_Ioc_right ht hs))
          (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg

/-- Almost every path of `scalarDriftMod T ℱ g` is continuous on `[0, T]`. -/
theorem scalarDriftMod_continuousOn (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ scalarDriftMod T ℱ g t ω) (Set.Icc 0 T) := by
  let V := driftApproxSeq T ℱ g
  have hbound : ∀ ω {t : ℝ≥0}, t ≤ T → ∀ n,
      dist (scalarDriftSimple (V n).val t ω) (scalarDriftSimple (V (n + 1)).val t ω) ≤
        Real.sqrt ((T : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) T,
          (⇑(V n - V (n + 1)).val s ω) ^ 2 ∂timeMeasure) :=
    fun ω _ ht n ↦ scalarDriftSimple_dist_bound T (V n) (V (n + 1)) ω ht
  have hgeom : ∀ k : ℕ, ∑ r ∈ Finset.range k, (3 / 4 : ℝ) ^ r ≤ 4 := by
    intro k
    have hstrong : ∑ r ∈ Finset.range k, (3 / 4 : ℝ) ^ r = 4 * (1 - (3 / 4 : ℝ) ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hstrong]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k]
  filter_upwards [scalarDriftMod_sub_bound T ℱ g] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  have h_cauchy : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ scalarDriftSimple (V n).val t ω) atTop (𝓝 (scalarDriftMod T ℱ g t ω)) := by
    intro t ht
    have hc : CauchySeq (fun n ↦ scalarDriftSimple (V n).val t ω) := by
      refine cauchySeq_of_summable_dist ?_
      rw [← summable_nat_add_iff N]
      refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦
        (hbound ω ht.2 (n + N)).trans (hN (n + N) (Nat.le_add_left N n)).le) ?_
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    simpa only [scalarDriftMod, V] using hc.tendsto_limUnder
  have hunif : TendstoUniformlyOn (fun n t ↦ scalarDriftSimple (V n).val t ω)
      (fun t ↦ scalarDriftMod T ℱ g t ω) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht0 : Tendsto (fun n ↦ 4 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 4 * 0 by ring]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 4
    filter_upwards [eventually_ge_atTop N, ht0.eventually_lt_const hε] with n hn hnε
    intro t ht
    rw [dist_comm]
    have hsum : ∀ k, dist (scalarDriftSimple (V (n + k)).val t ω)
        (scalarDriftSimple (V (n + k + 1)).val t ω) ≤ (3 / 4 : ℝ) ^ n * (3 / 4 : ℝ) ^ k := by
      intro k
      rw [← pow_add]
      exact (hbound ω ht.2 (n + k)).trans (hN (n + k) (hn.trans (Nat.le_add_right n k))).le
    have hdist_le : dist (scalarDriftSimple (V n).val t ω) (scalarDriftMod T ℱ g t ω) ≤
        4 * (3 / 4 : ℝ) ^ n := by
      have h_sub : Tendsto (fun k ↦ scalarDriftSimple (V (k + n)).val t ω) atTop
          (𝓝 (scalarDriftMod T ℱ g t ω)) :=
        (h_cauchy t ht).comp (Filter.tendsto_add_atTop_nat n)
      have h_tri : ∀ k, dist (scalarDriftSimple (V n).val t ω)
          (scalarDriftSimple (V (k + n)).val t ω) ≤
          ∑ r ∈ Finset.range k, (3 / 4 : ℝ) ^ n * (3 / 4 : ℝ) ^ r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          refine (dist_triangle _ (scalarDriftSimple (V (k + n)).val t ω) _).trans ?_
          rw [Finset.sum_range_succ]
          refine add_le_add ih ?_
          rw [show k + 1 + n = (n + k) + 1 by ring, show k + n = n + k by ring]
          exact hsum k
      have h_bound_k : ∀ k, dist (scalarDriftSimple (V n).val t ω)
          (scalarDriftSimple (V (k + n)).val t ω) ≤ 4 * (3 / 4 : ℝ) ^ n := by
        intro k
        refine (h_tri k).trans ?_
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hgeom k) (pow_nonneg (by norm_num) n)).trans_eq
          (mul_comm _ _)
      exact le_of_tendsto (tendsto_const_nhds.dist h_sub) (Eventually.of_forall h_bound_k)
    exact hdist_le.trans_lt hnε
  exact hunif.continuousOn (Eventually.of_forall fun n ↦
    (scalarDriftSimple_continuous (V n).val ω).continuousOn).frequently

/-- `scalarDriftMod T ℱ g t ω = ∫_{(0, t]} g(s, ω) ds` simultaneously for all `t ≤ T`, a.e. `ω`. -/
theorem scalarDriftMod_eq_setIntegral_all (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (g : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      scalarDriftMod T ℱ g t ω = ∫ s in Set.Ioc (0 : ℝ≥0) t, ⇑g (s, ω) ∂timeMeasure := by
  let V := driftApproxSeq T ℱ g
  have hV := driftApproxSeq_spec T ℱ g
  have hg_prod : MemLp (⇑g) 2 ((timeMeasureT T).prod μ) := memLp_prod_of_lp T ℱ g
  have hg_slice : ∀ᵐ ω ∂μ, MemLp (fun s ↦ ⇑g (s, ω)) 2 (timeMeasureT T) := by
    filter_upwards [hg_prod.aestronglyMeasurable.prodMk_right,
      hg_prod.integrable_sq.prod_left_ae] with ω hω1 hω2
    exact (memLp_two_iff_integrable_sq hω1).mpr hω2
  let D : ℕ → Ω → ℝ := fun n ω ↦
    ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V n).val s ω - ⇑g (s, ω)) ^ 2 ∂timeMeasure
  have hDnn : ∀ n, 0 ≤ᵐ[μ] D n := fun _ ↦ ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hDint : ∀ n, Integrable (D n) μ := by
    intro n
    have hV_mem : MemLp (Function.uncurry ⇑(V n).val) 2 ((timeMeasureT T).prod μ) := by
      obtain ⟨C, hC⟩ := (V n).val.coe_bounded
      exact MemLp.of_bound
        ((V n).val.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
        C (ae_of_all _ fun z ↦ hC z.1 z.2)
    exact (hV_mem.sub hg_prod).integrable_sq.integral_prod_right
  have hD0 : Tendsto (fun n ↦ ∫ ω, D n ω ∂μ) atTop (𝓝 0) := by
    have heq : ∀ n, ∫ ω, D n ω ∂μ = ‖simpleAssemblyT (μ := μ) T ℱ (V n) - g‖ ^ 2 := by
      intro n
      have h_int : Integrable (fun z ↦ (⇑(V n).val z.1 z.2 - ⇑g z) ^ 2)
          ((timeMeasureT T).prod μ) := by
        obtain ⟨C, hC⟩ := (V n).val.coe_bounded
        exact (MemLp.of_bound ((V n).val.isStronglyPredictable.mono
          ℱ.predictable_le_prod).aestronglyMeasurable C
          (ae_of_all _ fun z ↦ hC z.1 z.2) |>.sub hg_prod).integrable_sq
      have h_lhs_eq : ∫ ω, D n ω ∂μ =
          ∫ ω, ∫ s, (⇑(V n).val s ω - ⇑g (s, ω)) ^ 2 ∂(timeMeasureT T) ∂μ := rfl
      rw [h_lhs_eq, ← integral_prod_symm _ h_int]
      have h_trim : ∫ z : ℝ≥0 × Ω, (⇑(V n).val z.1 z.2 - ⇑g z) ^ 2 ∂((timeMeasureT T).prod μ) =
          ∫ z, (simpleAssemblyT (μ := μ) T ℱ (V n) z - g z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
        let g0 := (Lp.aestronglyMeasurable g).mk (⇑g)
        have hg_ae : (⇑g : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ] g0 :=
          (Lp.aestronglyMeasurable g).ae_eq_mk
        have hg_sm : StronglyMeasurable[ℱ.predictable] g0 :=
          (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
        have h_prod_ae : (⇑g : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ] g0 :=
          ae_eq_of_ae_eq_trim hg_ae
        have hV_sm : StronglyMeasurable[ℱ.predictable] (Function.uncurry ⇑(V n).val) :=
          (V n).val.isStronglyPredictable
        have h_diff_sm : StronglyMeasurable[ℱ.predictable]
            (fun z ↦ (Function.uncurry ⇑(V n).val z - g0 z) ^ 2) :=
          (hV_sm.sub hg_sm).pow 2
        have h_eq1 : (fun z ↦ (⇑(V n).val z.1 z.2 - ⇑g z) ^ 2) =ᵐ[(timeMeasureT T).prod μ]
            fun z ↦ (Function.uncurry ⇑(V n).val z - g0 z) ^ 2 :=
          h_prod_ae.mono fun z hz ↦ by simp [hz]; rfl
        have h_eq2 : (fun z ↦ (simpleAssemblyT (μ := μ) T ℱ (V n) z - g z) ^ 2)
            =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun z ↦ (Function.uncurry ⇑(V n).val z - g0 z) ^ 2 := by
          filter_upwards [coeFn_simpleAssemblyOfMeasure T ℱ _ (V n), hg_ae] with z h1 h2
          simp only [simpleAssemblyT] at h1 ⊢
          rw [h1, h2]
        rw [integral_congr_ae h_eq1, integral_congr_ae h_eq2]
        unfold trimMeasureT
        exact integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod h_diff_sm
      have h_norm : ‖simpleAssemblyT (μ := μ) T ℱ (V n) - g‖ ^ 2 =
          ∫ z, (simpleAssemblyT (μ := μ) T ℱ (V n) z - g z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
        have h_inner : ⟪simpleAssemblyT (μ := μ) T ℱ (V n) - g,
            simpleAssemblyT (μ := μ) T ℱ (V n) - g⟫ =
            ∫ z, ((simpleAssemblyT (μ := μ) T ℱ (V n) - g) z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) := by
          rw [L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [sq])
        rw [← real_inner_self_eq_norm_sq, h_inner]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ (V n)) g] with z hz
        rw [hz, Pi.sub_apply]
      rw [h_trim, h_norm]
    simp_rw [heq]
    have h0 : Tendsto (fun n ↦ ‖simpleAssemblyT (μ := μ) T ℱ (V n) - g‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hV
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa using h0.pow 2
  have hDeLp : Tendsto (fun n ↦ eLpNorm (D n - fun _ ↦ (0 : ℝ)) 1 μ) atTop (𝓝 0) := by
    have hrw : ∀ n, eLpNorm (D n - fun _ ↦ (0 : ℝ)) 1 μ = ENNReal.ofReal (∫ ω, D n ω ∂μ) := by
      intro n
      have hsub : (D n - fun _ ↦ (0 : ℝ)) = D n := by funext ω; simp
      have hlint : (∫⁻ ω, ‖D n ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (D n ω) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hDnn n] with ω hω
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
      rw [hsub, eLpNorm_one_eq_lintegral_enorm (hDint n).aestronglyMeasurable, hlint,
        ← ofReal_integral_eq_lintegral_ofReal (hDint n) (hDnn n)]
    rw [tendsto_congr hrw, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hD0
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hDeLp).exists_seq_tendsto_ae
  have h_tend_V : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      Tendsto (fun n ↦ scalarDriftSimple (V n).val t ω) atTop (𝓝 (scalarDriftMod T ℱ g t ω)) := by
    filter_upwards [scalarDriftMod_sub_bound T ℱ g] with ω hω
    intro t ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have hc : CauchySeq (fun n ↦ scalarDriftSimple (V n).val t ω) := by
      refine cauchySeq_of_summable_dist ?_
      rw [← summable_nat_add_iff N]
      refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_right
          ((3 / 4 : ℝ) ^ N))
      refine (scalarDriftSimple_dist_bound T (V (n + N)) (V (n + N + 1)) ω ht).trans ?_
      have hN_le := (hN (n + N) (Nat.le_add_left N n)).le
      simpa [pow_add] using hN_le
    simpa only [scalarDriftMod, V] using hc.tendsto_limUnder
  filter_upwards [hns_ae, hg_slice, h_tend_V] with ω hωD hωg hωlim
  intro t ht
  have hlim_sub : Tendsto (fun k ↦ scalarDriftSimple (V (ns k)).val t ω) atTop
      (𝓝 (scalarDriftMod T ℱ g t ω)) := (hωlim t ht).comp hns_mono.tendsto_atTop
  have hlim_int : Tendsto (fun k ↦ scalarDriftSimple (V (ns k)).val t ω) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) t, ⇑g (s, ω) ∂timeMeasure)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (g := fun k ↦ Real.sqrt ((T : ℝ) * D (ns k) ω)) ?_
    · have hVt : MemLp (fun s ↦ ⇑(V (ns k)).val s ω) 2
          (timeMeasure.restrict (Set.Ioc 0 t)) :=
        (simple_slice_memLp T (V (ns k)).val ω).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
      have hgt : MemLp (fun s ↦ ⇑g (s, ω)) 2 (timeMeasure.restrict (Set.Ioc 0 t)) :=
        hωg.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
      have hfT : MemLp (fun s ↦ ⇑(V (ns k)).val s ω - ⇑g (s, ω)) 2
          (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
        (simple_slice_memLp T (V (ns k)).val ω).sub hωg
      rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [scalarDriftSimple_eq_setIntegral,
        ← integral_sub (hVt.integrable (by norm_num)) (hgt.integrable (by norm_num))]
      calc (∫ s in Set.Ioc (0 : ℝ≥0) t, (⇑(V (ns k)).val s ω - ⇑g (s, ω)) ∂timeMeasure) ^ 2
          ≤ (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).real Set.univ *
              ∫ s in Set.Ioc (0 : ℝ≥0) t, (⇑(V (ns k)).val s ω - ⇑g (s, ω)) ^ 2 ∂timeMeasure :=
            MathFin.sq_integral_le_measureReal_mul (hVt.sub hgt)
        _ ≤ (T : ℝ) * D (ns k) ω := by
            rw [measureReal_def, Measure.restrict_apply_univ, timeMeasure_Ioc,
              ENNReal.toReal_ofReal (by simp), NNReal.coe_zero, sub_zero]
            refine mul_le_mul (by exact_mod_cast ht) ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
              T.coe_nonneg
            exact setIntegral_mono_set hfT.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun _ hs ↦ Set.Ioc_subset_Ioc_right ht hs)
    · rw [← Real.sqrt_zero, ← mul_zero (T : ℝ)]
      exact (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hωD)
  exact tendsto_nhds_unique hlim_sub hlim_int

lemma scalarDriftMod_memLp_and_sq_le (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) (g : PredictableL2 μ ℱ T)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    MemLp (fun ω ↦ scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) 2 μ ∧
      ∫ ω, (scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) ^ 2 ∂μ ≤
        ((t : ℝ) - s) * ∫ z in Set.Ioc s t ×ˢ Set.univ, (g z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  have hsT : s ≤ T := hst.trans htT
  have hg_prod : MemLp (⇑g) 2 ((timeMeasureT T).prod μ) := memLp_prod_of_lp T ℱ g
  have h_ae : (fun ω ↦ scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) =ᵐ[μ]
      fun ω ↦ ∫ u in Set.Ioc s t, ⇑g (u, ω) ∂timeMeasure := by
    filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ g,
      hg_prod.aestronglyMeasurable.prodMk_right, hg_prod.integrable_sq.prod_left_ae]
      with ω hω hm hi
    have hmem : MemLp (fun u ↦ ⇑g (u, ω)) 2 (timeMeasure.restrict (Set.Ioc 0 T)) :=
      (memLp_two_iff_integrable_sq hm).mpr hi
    have h_it : IntegrableOn (fun u ↦ ⇑g (u, ω)) (Set.Ioc 0 t) timeMeasure :=
      (hmem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)).integrable
        (by norm_num)
    have h_is : IntegrableOn (fun u ↦ ⇑g (u, ω)) (Set.Ioc 0 s) timeMeasure :=
      (hmem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl)).integrable
        (by norm_num)
    rw [hω t htT, hω s hsT]
    have h_split : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 s ∪ Set.Ioc s t :=
      (Set.Ioc_union_Ioc_eq_Ioc bot_le hst).symm
    have h_disj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) :=
      Set.Ioc_disjoint_Ioc_of_le (le_refl s)
    have h_ist : IntegrableOn (fun u ↦ ⇑g (u, ω)) (Set.Ioc s t) timeMeasure :=
      h_it.mono_set (Set.Ioc_subset_Ioc_left bot_le)
    rw [h_split, setIntegral_union h_disj measurableSet_Ioc h_is h_ist]
    ring
  have hsm_diff : StronglyMeasurable
      (fun ω ↦ scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) :=
    (((scalarDriftMod_stronglyAdapted T ℱ g t).mono (ℱ.le t)).sub
      ((scalarDriftMod_stronglyAdapted T ℱ g s).mono (ℱ.le s)))
  have h_ptwise : ∀ᵐ ω ∂μ, (scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) ^ 2 ≤
      ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑g (u, ω)) ^ 2 ∂timeMeasure := by
    filter_upwards [h_ae, hg_prod.aestronglyMeasurable.prodMk_right,
      hg_prod.integrable_sq.prod_left_ae] with ω hω hm hi
    have hmem : MemLp (fun u ↦ ⇑g (u, ω)) 2 (timeMeasure.restrict (Set.Ioc s t)) :=
      ((memLp_two_iff_integrable_sq hm).mpr hi).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc bot_le htT) le_rfl)
    rw [hω]
    calc (∫ u in Set.Ioc s t, ⇑g (u, ω) ∂timeMeasure) ^ 2
        ≤ (timeMeasure.restrict (Set.Ioc s t)).real Set.univ *
            ∫ u in Set.Ioc s t, (⇑g (u, ω)) ^ 2 ∂timeMeasure :=
          MathFin.sq_integral_le_measureReal_mul hmem
      _ = ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑g (u, ω)) ^ 2 ∂timeMeasure := by
          rw [measureReal_def, Measure.restrict_apply_univ, timeMeasure_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst))]
  have h_band_int : Integrable (fun z ↦ (⇑g z) ^ 2)
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ) :=
    hg_prod.integrable_sq.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc bot_le htT) le_rfl) le_rfl)
  have h_rhs_int : Integrable
      (fun ω ↦ ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑g (u, ω)) ^ 2 ∂timeMeasure) μ :=
    h_band_int.integral_prod_right.const_mul _
  have hmem : MemLp (fun ω ↦ scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) 2 μ := by
    rw [memLp_two_iff_integrable_sq hsm_diff.aestronglyMeasurable]
    refine h_rhs_int.mono' (hsm_diff.pow 2).aestronglyMeasurable ?_
    filter_upwards [h_ptwise] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨hmem, ?_⟩
  have h_trim_eq : (∫ ω, ∫ u in Set.Ioc s t, (⇑g (u, ω)) ^ 2 ∂timeMeasure ∂μ) =
      ∫ z in Set.Ioc s t ×ˢ Set.univ, (g z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
    let g0 := (Lp.aestronglyMeasurable g).mk (⇑g)
    have hg_ae : (⇑g : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ] g0 :=
      (Lp.aestronglyMeasurable g).ae_eq_mk
    have hg_sm : StronglyMeasurable[ℱ.predictable] g0 :=
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
    have h_prod_ae : (⇑g : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ] g0 :=
      ae_eq_of_ae_eq_trim hg_ae
    have h_sub_ae : (⇑g : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure.restrict (Set.Ioc s t)).prod μ] g0 :=
      ae_mono (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc bot_le htT)
        le_rfl) le_rfl) h_prod_ae
    have hS_pred : MeasurableSet[ℱ.predictable] (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) :=
      MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := ℱ) s t MeasurableSet.univ
    have h_trim_restrict : (trimMeasureT (μ := μ) T ℱ).restrict (Set.Ioc s t ×ˢ Set.univ) =
        ((timeMeasure.restrict (Set.Ioc s t)).prod μ).trim ℱ.predictable_le_prod := by
      have hsub_st : Set.Ioc s t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc bot_le htT
      rw [trimMeasureT_eq_restrict, Measure.restrict_restrict hS_pred,
        Set.prod_inter_prod, Set.univ_inter, Set.inter_eq_left.mpr hsub_st,
        MeasureTheory.restrict_trim ℱ.predictable_le_prod _ hS_pred,
        ← Measure.restrict_prod_eq_prod_univ]
    have h_eq_band : ∫ z, (⇑g z) ^ 2 ∂((timeMeasure.restrict (Set.Ioc s t)).prod μ) =
        ∫ z, (g0 z) ^ 2 ∂((timeMeasure.restrict (Set.Ioc s t)).prod μ) :=
      integral_congr_ae (h_sub_ae.mono fun z hz ↦ by dsimp; rw [hz])
    have h_eq_trim : ∫ z in Set.Ioc s t ×ˢ Set.univ, (⇑g z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, (g0 z) ^ 2 ∂((trimMeasureT (μ := μ) T ℱ).restrict (Set.Ioc s t ×ˢ Set.univ)) :=
      integral_congr_ae (ae_restrict_of_ae (hg_ae.mono fun z hz ↦ by dsimp; rw [hz]))
    rw [← integral_prod_symm _ h_band_int, h_eq_band, h_eq_trim, h_trim_restrict]
    exact integral_trim (μ := (timeMeasure.restrict (Set.Ioc s t)).prod μ)
      ℱ.predictable_le_prod (StronglyMeasurable.pow hg_sm 2)
  calc ∫ ω, (scalarDriftMod T ℱ g t ω - scalarDriftMod T ℱ g s ω) ^ 2 ∂μ
      ≤ ∫ ω, ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑g (u, ω)) ^ 2 ∂timeMeasure ∂μ :=
        integral_mono_ae hmem.integrable_sq h_rhs_int h_ptwise
    _ = ((t : ℝ) - s) * ∫ z in Set.Ioc s t ×ˢ Set.univ, (g z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
        rw [integral_const_mul, h_trim_eq]

/-- Multidimensional continuous `ℱ`-predictable drift process `t ↦ ∫₀ᵗ b(s) ds`. -/
noncomputable def multiDriftProcess (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (b : Fin d → PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) : MultiState d :=
  WithLp.toLp 2 fun a : Fin d ↦ scalarDriftMod T ℱ (b a) t ω

lemma multiDriftProcess_zero (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (b : Fin d → PredictableL2 μ ℱ T) (ω : Ω) :
    multiDriftProcess T ℱ b 0 ω = 0 := by
  ext a
  exact scalarDriftMod_zero T ℱ (b a) ω

lemma multiDriftProcess_continuousOn (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (b : Fin d → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ multiDriftProcess T ℱ b t ω) (Set.Icc 0 T) := by
  have hc : ∀ᵐ ω ∂μ, ∀ a : Fin d,
      ContinuousOn (fun t : ℝ≥0 ↦ scalarDriftMod T ℱ (b a) t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun a ↦ scalarDriftMod_continuousOn T ℱ (b a)
  filter_upwards [hc] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hω)

lemma multiDriftProcess_stronglyAdapted (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (b : Fin d → PredictableL2 μ ℱ T) :
    StronglyAdapted ℱ (multiDriftProcess T ℱ b) := by
  intro t
  let _ : MeasurableSpace Ω := (ℱ t : MeasurableSpace Ω)
  have hpi : StronglyMeasurable[ℱ t] (fun ω (a : Fin d) ↦ scalarDriftMod T ℱ (b a) t ω) :=
    (measurable_pi_iff.mpr fun a ↦
      (scalarDriftMod_stronglyAdapted T ℱ (b a) t).measurable).stronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi

lemma multiDriftProcess_memLp_sub (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (b : Fin d → PredictableL2 μ ℱ T) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    MemLp (fun ω ↦ multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω) 2 μ := by
  have hsm : StronglyMeasurable
      (fun ω ↦ multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω) :=
    ((multiDriftProcess_stronglyAdapted T ℱ b t).mono (ℱ.le t)).sub
      ((multiDriftProcess_stronglyAdapted T ℱ b s).mono (ℱ.le s))
  have hnorm : (fun ω ↦ ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2) =
      fun ω ↦ ∑ a : Fin d, (scalarDriftMod T ℱ (b a) t ω - scalarDriftMod T ℱ (b a) s ω) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hint : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2)
      μ := by
    rw [hnorm]
    exact integrable_finsetSum _ fun a _ ↦
      (scalarDriftMod_memLp_and_sq_le T ℱ (b a) hst htT).1.integrable_sq
  have h_norm_mem : MemLp (fun ω ↦ ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖)
      2 μ :=
    (memLp_two_iff_integrable_sq hsm.norm.aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hint)
  exact memLp_iff.mpr
    (by rw [← eLpNorm_norm _ hsm.aestronglyMeasurable]; exact h_norm_mem.eLpNorm_lt_top)

lemma multiDriftProcess_norm_sq_sub_le (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (b : Fin d → PredictableL2 μ ℱ T) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ ω, ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2 ∂μ ≤
      ((t : ℝ) - s) * ∑ a : Fin d,
        ∫ z in Set.Ioc s t ×ˢ Set.univ, (b a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  have hnorm : (fun ω ↦ ‖multiDriftProcess T ℱ b t ω - multiDriftProcess T ℱ b s ω‖ ^ 2) =
      fun ω ↦ ∑ a : Fin d, (scalarDriftMod T ℱ (b a) t ω - scalarDriftMod T ℱ (b a) s ω) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hint : ∀ a : Fin d, Integrable
      (fun ω ↦ (scalarDriftMod T ℱ (b a) t ω - scalarDriftMod T ℱ (b a) s ω) ^ 2) μ :=
    fun a ↦ (scalarDriftMod_memLp_and_sq_le T ℱ (b a) hst htT).1.integrable_sq
  rw [hnorm, integral_finsetSum _ fun a _ ↦ hint a, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ (scalarDriftMod_memLp_and_sq_le T ℱ (b a) hst htT).2

/-- Full `d`-dimensional continuous Itô process starting at random initial state `X₀`:
`X_t = X₀ + ∫₀ᵗ b(s) ds + ∑_j ∫₀ᵗ H_{·,j}(s) dW^j_s`. -/
noncomputable def multiItoProcess {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (X₀ : Ω → MultiState d) (b : Fin d → PredictableL2 μ ℱ T)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) : MultiState d :=
  X₀ ω + multiDriftProcess T ℱ b t ω + multiItoIntegralAt hW T H t ω

lemma multiItoProcess_zero {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (X₀ : Ω → MultiState d) (b : Fin d → PredictableL2 μ ℱ T)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) (ω : Ω) :
    multiItoProcess hW T X₀ b H 0 ω = X₀ ω := by
  simp [multiItoProcess, multiDriftProcess_zero, multiItoIntegralAt_zero]

lemma multiItoProcess_continuousOn {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (X₀ : Ω → MultiState d) (b : Fin d → PredictableL2 μ ℱ T)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ multiItoProcess hW T X₀ b H t ω) (Set.Icc 0 T) := by
  filter_upwards [multiDriftProcess_continuousOn T ℱ b,
    multiItoIntegralAt_continuousOn hW T H] with ω hb hH
  exact (continuousOn_const.add hb).add hH

lemma multiItoProcess_stronglyAdapted {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    StronglyAdapted ℱ (multiItoProcess hW T X₀ b H) := by
  intro t
  exact ((hX₀.mono (ℱ.mono bot_le)).add (multiDriftProcess_stronglyAdapted T ℱ b t)).add
    (multiItoIntegralAt_stronglyAdapted hW T H t)

lemma multiItoProcess_memLp {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {X₀ : Ω → MultiState d} (hX₀ : MemLp X₀ 2 μ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T)
    {t : ℝ≥0} (htT : t ≤ T) :
    MemLp (multiItoProcess hW T X₀ b H t) 2 μ := by
  have hb : MemLp (multiDriftProcess T ℱ b t) 2 μ := by
    have h0 := multiDriftProcess_memLp_sub T ℱ b bot_le htT
    simpa [multiDriftProcess_zero] using h0
  exact (hX₀.add hb).add (multiItoIntegralAt_memLp hW T H htT)

end ContinuousDriftAndProcess

end OptimizationDynamics.Probability.Multidim
